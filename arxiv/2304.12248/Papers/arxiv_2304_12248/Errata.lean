module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, and János Tóth, "MAC, a novel stochastic
optimization method", arXiv:2304.12248 (v1), https://arxiv.org/abs/2304.12248v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_12248/README.md. -/

public import Papers.arxiv_2304_12248.ErrataSetup
public import Papers.arxiv_2304_12248.ProbabilisticSetup

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Moments.Variance

/-!
# Source Discrepancies and Formal Counterexamples for MAC (Errata 6–7, Exporting All 7)

Re-exports `Papers.arxiv_2304_12248.ErrataSetup` (Errata 1–5) and formalizes the remaining two
mathematical discrepancies in `arXiv:2304.12248v1` ("MAC, a novel stochastic optimization method"):

6. **Cumulative MAC proof discrepancies**: `‖U * U‖ < ‖U‖ ^ 2` for `U = 1` in dimension `2`;
   `w̄ᵢ = ξᵢ - wᵢ ξᵢ` fails `∑ i, wᵢ w̄ᵢ = 0`; and under all standing domain, ambient-measure,
   schedule, and unique-minimizer hypotheses, variance contraction and the step-`2` linear update
   formula fail with positive probability under i.i.d. sampling.
7. **Softmax concentration false implication**: under all standing domain, ambient-measure, and
   unique-minimizer hypotheses, `N_m * exp (-γ_m) → 0` does not imply `∑ i, wᵢ² → 1`; for
   `uniformOnBallMeasure 1 (1 / 3)` and `Q x = x₀²`, `∑ i, wᵢ² → 0` almost surely.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2304_12248

section PrivateHelpers

private lemma smul_unitVec1_apply_zero (a : ℝ) : (a • unitVec1) 0 = a := by simp

private lemma eq_smul_unitVec1 (x : EuclideanSpace ℝ (Fin 1)) : x = (x 0) • unitVec1 := by
  ext i; rw [Fin.eq_zero i, PiLp.smul_apply, smul_eq_mul]
  change x 0 = x 0 * unitVec1 0; rw [unitVec1_apply_zero, mul_one]

private lemma norm_sq_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_fin_one, Real.sqrt_sq_eq_abs]

private lemma toEuclideanCLM_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
  ext i; rw [Matrix.toEuclideanCLM_apply_apply]; simp [Matrix.one_apply]

private lemma continuous_sum_finset {X M ι : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}

private lemma isCompact_unitInterval1D : IsCompact unitInterval1D :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)) fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one]; exact abs_le.mpr ⟨hx.1, hx.2⟩

private lemma convex_unitInterval1D : Convex ℝ unitInterval1D := by
  intro x hx y hy u v hu hv huv
  have hx1 : -1 ≤ x.ofLp 0 := hx.1; have hx2 : x.ofLp 0 ≤ 1 := hx.2
  have hy1 : -1 ≤ y.ofLp 0 := hy.1; have hy2 : y.ofLp 0 ≤ 1 := hy.2
  refine ⟨?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · linarith [mul_le_mul_of_nonneg_left hx1 hu, mul_le_mul_of_nonneg_left hy1 hv]
  · linarith [mul_le_mul_of_nonneg_left hx2 hu, mul_le_mul_of_nonneg_left hy2 hv]

private lemma macGlobalMins_eq_singleton_of_sq_sub {S : Set (EuclideanSpace ℝ (Fin 1))}
    {Q : EuclideanSpace ℝ (Fin 1) → ℝ} {c : ℝ}
    (hQ : ∀ x, Q x = (x 0 - c) ^ 2) (hc : c • unitVec1 ∈ S) :
    macGlobalMins S Q = {c • unitVec1} := by
  ext x; rw [mem_macGlobalMins_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hx_min⟩ ↦ ?_, ?_⟩
  · have hle := hx_min (c • unitVec1) hc
    rw [hQ x, hQ (c • unitVec1), smul_unitVec1_apply_zero, sub_self,
      zero_pow (by norm_num)] at hle
    rw [eq_smul_unitVec1 x, (by nlinarith : x 0 = c)]
  · rintro rfl; refine ⟨hc, fun y _ ↦ ?_⟩
    rw [hQ (c • unitVec1), hQ y, smul_unitVec1_apply_zero, sub_self, zero_pow (by norm_num)]
    exact sq_nonneg _

private lemma unitInterval1D_quad_setup {Q : EuclideanSpace ℝ (Fin 1) → ℝ} {r T c : ℝ}
    (hr : 0 < r) (hr_half : r < 1 / 2) (hT : T = r ^ 2)
    (hc : |c| ≤ r) (hQ : ∀ x, Q x = (x 0 - c) ^ 2) :
    unitInterval1D.Nonempty ∧ IsCompact unitInterval1D ∧ Convex ℝ unitInterval1D ∧
    Continuous Q ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitInterval1D ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧ 0 < T ∧ T < 1 / 4 ∧
    IsMACAmbientMeasure (uniformOnBallMeasure 1 r) T ∧
    ((fun x ↦ (0 : EuclideanSpace ℝ (Fin 1)) + Matrix.toEuclideanCLM (𝕜 := ℝ) 1 x) ''
      macBall 1 T ⊆ unitInterval1D) ∧
    macGlobalMins (macRestrictedSet unitInterval1D 0 1 T)
      (fun x ↦ Q (0 + Matrix.toEuclideanCLM (𝕜 := ℝ) 1 x)) = {c • unitVec1} ∧
    macGlobalMins unitInterval1D Q =
      {0 + Matrix.toEuclideanCLM (𝕜 := ℝ) 1 (c • unitVec1)} ∧
    c • unitVec1 ∈ (uniformOnBallMeasure 1 r).support := by
  have hcont : Continuous Q := (funext hQ) ▸
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const).pow 2
  have himg : ((fun x ↦ (0 : EuclideanSpace ℝ (Fin 1)) + Matrix.toEuclideanCLM (𝕜 := ℝ) 1 x) ''
      macBall 1 T ⊆ unitInterval1D) := by
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [zero_add, toEuclideanCLM_one]
    rw [mem_macBall_iff, hT, norm_sq_fin_one] at hx
    have habs : |x 0| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq hr.le)
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hc_ball : c • unitVec1 ∈ macBall 1 T := by
    rw [mem_macBall_iff, hT, norm_sq_fin_one, smul_unitVec1_apply_zero, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hc_D : c • unitVec1 ∈ unitInterval1D := by
    simpa [toEuclideanCLM_one] using himg ⟨c • unitVec1, hc_ball, rfl⟩
  have hc_res : c • unitVec1 ∈ macRestrictedSet unitInterval1D 0 1 T :=
    mem_macRestrictedSet_iff.mpr ⟨mem_macBall_iff.mp hc_ball,
      by simpa [toEuclideanCLM_one] using hc_D⟩
  have hc_supp : c • unitVec1 ∈ (uniformOnBallMeasure 1 r).support := by
    rw [support_uniformOnBallMeasure 1 hr, Metric.mem_closedBall, dist_zero_right,
      norm_fin_one, smul_unitVec1_apply_zero]; exact hc
  refine ⟨⟨0, by simp [unitInterval1D]⟩, isCompact_unitInterval1D, convex_unitInterval1D, hcont,
    by simp [unitInterval1D], Matrix.PosDef.one, by rw [hT]; positivity, by rw [hT]; nlinarith,
    isMACAmbientMeasure_uniformOnBallMeasure_of_sq_le hr hT.symm.le, himg, ?_, ?_, hc_supp⟩
  · have hQ_aff : (fun x ↦ Q (0 + Matrix.toEuclideanCLM (𝕜 := ℝ) 1 x)) = Q := by
      funext x; rw [zero_add, toEuclideanCLM_one]
    rw [hQ_aff]; exact macGlobalMins_eq_singleton_of_sq_sub hQ hc_res
  · rw [zero_add, toEuclideanCLM_one]; exact macGlobalMins_eq_singleton_of_sq_sub hQ hc_D

private lemma exp_neg_two_le_quarter : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  rw [Real.exp_neg]
  calc (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    _ = 1 / 4 := by norm_num

private lemma two_mul_le_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | _ | _ | k
    · omega
    · omega
    · norm_num
    · have ihk := ih (by omega)
      have hpow : 2 ≤ 2 ^ (k + 3) :=
        (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right zero_lt_two (by omega)
      calc 2 * (k + 3 + 1) = 2 * (k + 3) + 2 := by ring
        _ ≤ 2 ^ (k + 3) + 2 ^ (k + 3) := add_le_add ihk hpow
        _ = 2 ^ (k + 3 + 1) := by ring

private lemma sqrt_two_pow (m : ℕ) : (Real.sqrt 2) ^ m = Real.sqrt ((2 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg zero_le_two k)]

end PrivateHelpers

/-! ### Erratum 6: Proof discrepancies and failure of contraction and linear update at `n = 2` -/

section Erratum6

private def alpha6 (m M : ℕ) : ℕ :=
  if m = 0 ∧ M = 0 then 0 else if m ≤ 1 ∧ M ≤ 1 then 1 + min m M
  else if m ≤ 2 ∧ M ≤ 2 then 3 else m + M

private lemma isMACDoubleSeq_alpha6 : IsMACDoubleSeq alpha6 :=
  ⟨fun _ _ _ _ hm hM ↦ by dsimp only [alpha6]; split_ifs <;> omega,
   fun M K ↦ ⟨max K 3, by dsimp only [alpha6]; split_ifs <;> omega⟩,
   fun m K ↦ ⟨max K 3, by dsimp only [alpha6]; split_ifs <;> omega⟩⟩

private def gamma6a (m M : ℕ) : ℕ :=
  if m = 0 ∧ M = 0 then 0 else if m ≤ 2 ∧ M ≤ 2 then 1 else m + M

private lemma isMACDoubleSeq_gamma6a : IsMACDoubleSeq gamma6a :=
  ⟨fun _ _ _ _ hm hM ↦ by dsimp only [gamma6a]; split_ifs <;> omega,
   fun M K ↦ ⟨max K 3, by dsimp only [gamma6a]; split_ifs <;> omega⟩,
   fun m K ↦ ⟨max K 3, by dsimp only [gamma6a]; split_ifs <;> omega⟩⟩

private def gamma6b (m M : ℕ) : ℕ :=
  if m = 0 ∧ M = 0 then 0 else if m ≤ 1 ∧ M ≤ 1 then 1 else 96 + m + M

private lemma isMACDoubleSeq_gamma6b : IsMACDoubleSeq gamma6b :=
  ⟨fun _ _ _ _ hm hM ↦ by dsimp only [gamma6b]; split_ifs <;> omega,
   fun M K ↦ ⟨max K 2, by dsimp only [gamma6b]; split_ifs <;> omega⟩,
   fun m K ↦ ⟨max K 2, by dsimp only [gamma6b]; split_ifs <;> omega⟩⟩

private noncomputable def xi6 (i : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if i = 0 then (-1 / 6 : ℝ) • unitVec1 else if i = 1 then (1 / 6 : ℝ) • unitVec1 else 0

private lemma xi6_mem_macBall (i : ℕ) : xi6 i ∈ macBall 1 (1 / 36) := by
  rw [mem_macBall_iff, norm_sq_fin_one]; dsimp only [xi6]
  split_ifs <;> simp [unitVec1_apply_zero] <;> norm_num

private lemma macSamplePoints_xi6_step1 (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
    (γ' : ℕ → ℝ) (i : Fin 2) :
    macSamplePoints Q (macAlpha alpha6 id 1) γ' 0 1 xi6 1 i = xi6 i := by
  rw [macSamplePoints_step1 Q (by simp [macAlpha_apply, alpha6]), zero_add, toEuclideanCLM_one]

private lemma xi6_mem_support (i : ℕ) :
    xi6 i ∈ (uniformOnBallMeasure 1 (1 / 6)).support := by
  rw [support_uniformOnBallMeasure 1 (by norm_num), Metric.mem_closedBall, dist_zero_right,
    norm_fin_one, ← Real.sqrt_sq_eq_abs]
  have hsq := (mem_macBall_iff.mp (xi6_mem_macBall i)).trans_eq
    (by norm_num : (1 / 36 : ℝ) = (1 / 6) ^ 2)
  rw [norm_sq_fin_one] at hsq
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))

private lemma toEuclideanCLM_posSemidef_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M x = ‖M‖ • x := by
  have hsq : ‖M‖ ^ 2 = (M 0 0) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp [sq]
  have hentry : M 0 0 = ‖M‖ := by
    rw [← Real.sqrt_sq hM.diag_nonneg, ← hsq, Real.sqrt_sq (norm_nonneg M)]
  ext i; rw [Fin.eq_zero i, Matrix.toEuclideanCLM_apply_apply]; simp [hentry]

private lemma continuous_softmax_pts {X : Type*} [TopologicalSpace X]
    {N : ℕ} [NeZero N] {Q : EuclideanSpace ℝ (Fin 1) → ℝ} (hQ : Continuous Q) (g : ℝ)
    {pts : X → Fin N → EuclideanSpace ℝ (Fin 1)}
    (hpts : ∀ i : Fin N, Continuous (fun x ↦ pts x i)) (k : Fin N) :
    Continuous (fun x ↦ Finset.univ.softmax (fun j : Fin N ↦ -(g * Q (pts x j))) k) := by
  simp_rw [Finset.softmax_apply]
  refine Continuous.div
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (hQ.comp (hpts k)))))
    (continuous_sum_finset Finset.univ fun j _ ↦
      Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (hQ.comp (hpts j)))))
    fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma continuous_softminPoint_of_continuous {X : Type*} [TopologicalSpace X]
    {N : ℕ} [NeZero N] {Q : EuclideanSpace ℝ (Fin 1) → ℝ} (hQ : Continuous Q) (g : ℝ)
    {pts : X → Fin N → EuclideanSpace ℝ (Fin 1)}
    (hpts : ∀ i : Fin N, Continuous (fun x ↦ pts x i)) :
    Continuous (fun x ↦ ConsensusBased.softminPoint Q g (pts x)) := by
  have heq : (fun x ↦ ConsensusBased.softminPoint Q g (pts x)) = fun x ↦ ∑ k : Fin N,
      Finset.univ.softmax (fun j : Fin N ↦ -(g * Q (pts x j))) k • pts x k := by
    funext x
    rw [← WeightedCovariance.weightedMean_softmax_eq_softminPoint,
      WeightedCovariance.weightedMean_def]
  rw [heq]
  exact continuous_sum_finset Finset.univ fun k _ ↦
    (continuous_softmax_pts hQ g hpts k).smul (hpts k)

private lemma continuous_sqrt_trace_softmaxCovariance {X : Type*} [TopologicalSpace X]
    {N : ℕ} [NeZero N] {Q : EuclideanSpace ℝ (Fin 1) → ℝ} (hQ : Continuous Q) (g : ℝ)
    {pts : X → Fin N → EuclideanSpace ℝ (Fin 1)}
    (hpts : ∀ i : Fin N, Continuous (fun x ↦ pts x i)) :
    Continuous (fun x ↦
      Real.sqrt ((WeightedCovariance.softmaxCovariance Q g (pts x)).trace)) := by
  have hmean : Continuous (fun x ↦ WeightedCovariance.weightedMean
      (fun k : Fin N ↦ Finset.univ.softmax (fun j : Fin N ↦ -(g * Q (pts x j))) k) (pts x)) := by
    have heq : (fun x ↦ WeightedCovariance.weightedMean
        (fun k : Fin N ↦ Finset.univ.softmax (fun j : Fin N ↦ -(g * Q (pts x j))) k) (pts x)) =
        fun x ↦ ConsensusBased.softminPoint Q g (pts x) :=
      funext fun x ↦ WeightedCovariance.weightedMean_softmax_eq_softminPoint Q g (pts x)
    rw [heq]; exact continuous_softminPoint_of_continuous hQ g hpts
  have htr : (fun x ↦ (WeightedCovariance.softmaxCovariance Q g (pts x)).trace) =
      fun x ↦ ∑ k : Fin N, Finset.univ.softmax (fun j : Fin N ↦ -(g * Q (pts x j))) k *
        ‖pts x k - WeightedCovariance.weightedMean
          (fun i : Fin N ↦ Finset.univ.softmax (fun j : Fin N ↦ -(g * Q (pts x j))) i)
          (pts x)‖ ^ 2 := by
    funext x
    rw [WeightedCovariance.softmaxCovariance_def, WeightedCovariance.trace_weightedCovariance]
  refine Real.continuous_sqrt.comp ?_; rw [htr]
  exact continuous_sum_finset Finset.univ fun k _ ↦
    (continuous_softmax_pts hQ g hpts k).mul (((hpts k).sub hmean).norm.pow 2)

private noncomputable def step1Pts (v : Fin 3 → EuclideanSpace ℝ (Fin 1)) :
    Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ v ⟨i.1, by omega⟩

private noncomputable def step1Mean (Q : EuclideanSpace ℝ (Fin 1) → ℝ) (g₁ : ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ConsensusBased.softminPoint Q g₁ (step1Pts v)

private noncomputable def step1CovNorm (Q : EuclideanSpace ℝ (Fin 1) → ℝ) (g₁ : ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt ((WeightedCovariance.softmaxCovariance Q g₁ (step1Pts v)).trace)

private noncomputable def step2Pts (Q : EuclideanSpace ℝ (Fin 1) → ℝ) (g₁ : ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 1)) : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ if i = 0 then v 0 else if i = 1 then v 1
    else step1Mean Q g₁ v + step1CovNorm Q g₁ v • v 2

private noncomputable def step2Mean (Q : EuclideanSpace ℝ (Fin 1) → ℝ) (g₁ g₂ : ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ConsensusBased.softminPoint Q g₂ (step2Pts Q g₁ v)

private noncomputable def step2CovNorm (Q : EuclideanSpace ℝ (Fin 1) → ℝ) (g₁ g₂ : ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt ((WeightedCovariance.softmaxCovariance Q g₂ (step2Pts Q g₁ v)).trace)

private lemma continuous_step_stats {Q : EuclideanSpace ℝ (Fin 1) → ℝ} (hQ : Continuous Q)
    (g₁ g₂ : ℝ) :
    Continuous (step1Mean Q g₁) ∧ Continuous (step1CovNorm Q g₁) ∧
      Continuous (step2Mean Q g₁ g₂) ∧ Continuous (step2CovNorm Q g₁ g₂) := by
  have hm1 : Continuous (step1Mean Q g₁) :=
    continuous_softminPoint_of_continuous hQ g₁ fun i ↦
      continuous_apply (⟨i.1, by omega⟩ : Fin 3)
  have hc1 : Continuous (step1CovNorm Q g₁) :=
    continuous_sqrt_trace_softmaxCovariance hQ g₁ fun i ↦
      continuous_apply (⟨i.1, by omega⟩ : Fin 3)
  have hp2 : ∀ i : Fin 3, Continuous (fun v ↦ step2Pts Q g₁ v i) := fun i ↦ by
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact hm1.add (hc1.smul (continuous_apply 2))
  exact ⟨hm1, hc1, continuous_softminPoint_of_continuous hQ g₂ hp2,
    continuous_sqrt_trace_softmaxCovariance hQ g₂ hp2⟩

private lemma alpha6_two_step_eq (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
    {γ : ℕ → ℕ → ℕ} {g₁ g₂ : ℝ}
    (hγ1 : macGamma γ id 1 1 = g₁) (hγ2 : macGamma γ id 1 2 = g₂)
    (ξ : ℕ → EuclideanSpace ℝ (Fin 1)) :
    macMean Q (macAlpha alpha6 id 1) (macGamma γ id 1) 0 1 ξ 1 =
        step1Mean Q g₁ (fun k : Fin 3 ↦ ξ k.1) ∧
      ‖macCovSqrt Q (macAlpha alpha6 id 1) (macGamma γ id 1) 0 1 ξ 1‖ =
        step1CovNorm Q g₁ (fun k : Fin 3 ↦ ξ k.1) ∧
      macMean Q (macAlpha alpha6 id 1) (macGamma γ id 1) 0 1 ξ 2 =
        step2Mean Q g₁ g₂ (fun k : Fin 3 ↦ ξ k.1) ∧
      ‖macCovSqrt Q (macAlpha alpha6 id 1) (macGamma γ id 1) 0 1 ξ 2‖ =
        step2CovNorm Q g₁ g₂ (fun k : Fin 3 ↦ ξ k.1) := by
  let α' := macAlpha alpha6 id 1
  let γ' := macGamma γ id 1
  let v : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun k ↦ ξ k.1
  have hα0 : α' 0 = 0 := by simp [α', macAlpha_apply, alpha6]
  have hα1 : α' 1 = 2 := by simp [α', macAlpha_apply, alpha6]
  have hα2 : α' 2 = 3 := by simp [α', macAlpha_apply, alpha6]
  have hp1 : (fun i : Fin 2 ↦ macSamplePoints Q α' γ' 0 1 ξ 1 i.1) = step1Pts v := by
    funext i; rw [macSamplePoints_step1 Q hα0, zero_add, toEuclideanCLM_one]; rfl
  have hm1 : macMean Q α' γ' 0 1 ξ 1 = step1Mean Q g₁ v := by
    rw [macMean_succ_of_eq hα1 hγ1, hp1]; rfl
  have hc1 : ‖macCovSqrt Q α' γ' 0 1 ξ 1‖ = step1CovNorm Q g₁ v := by
    rw [← Real.sqrt_sq (norm_nonneg _), macCovSqrt_succ_of_eq hα1 hγ1, hp1,
      WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt]; rfl
  have hp2 : (fun i : Fin 3 ↦ macSamplePoints Q α' γ' 0 1 ξ 2 i.1) = step2Pts Q g₁ v := by
    funext i; rw [macSamplePoints_succ Q α' γ' 0 1 ξ 1 i.1]; fin_cases i
    · rw [ite_eq_left_iff.mpr (by simp [hα1]), macSamplePoints_step1 Q hα0,
        zero_add, toEuclideanCLM_one]; simp [step2Pts, v]
    · rw [ite_eq_left_iff.mpr (by simp [hα1]), macSamplePoints_step1 Q hα0,
        zero_add, toEuclideanCLM_one]; simp [step2Pts, v]
    · rw [ite_eq_right_iff.mpr (by simp [hα1]), hm1,
        toEuclideanCLM_posSemidef_fin_one (macCovSqrt_posSemidef Q α' γ' 0 1 ξ 0), hc1]
      simp [step2Pts, v]
  refine ⟨hm1, hc1, by rw [macMean_succ_of_eq hα2 hγ2, hp2]; rfl, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), macCovSqrt_succ_of_eq hα2 hγ2, hp2,
    WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt]; rfl

private lemma not_ae_le_zero_of_continuous_pos_at_xi6.{u}
    {F : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → ℝ}
    (hF_cont : Continuous F) (hF_pos : 0 < F (fun k : Fin 3 ↦ xi6 k.1))
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (h_indep : iIndepFun ξ P)
    (h_law : ∀ i, HasLaw (ξ i) (uniformOnBallMeasure 1 (1 / 6)) P) :
    ¬ (∀ᵐ ω ∂P, F (fun k : Fin 3 ↦ ξ k.1 ω) ≤ 0) := by
  intro h_ae
  let v₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun k ↦ xi6 k.1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt (F v₀) hF_pos
  let S : Finset ℕ := {0, 1, 2}
  let A : Set Ω := ⋂ i ∈ S, ξ i ⁻¹' Metric.ball (xi6 i) δ
  have hA_sub : A ⊆ {ω | ¬ F (fun k : Fin 3 ↦ ξ k.1 ω) ≤ 0} := fun ω hω hle ↦ by
    have hdist : dist (fun k : Fin 3 ↦ ξ k.1 ω) v₀ < δ :=
      (dist_pi_lt_iff hδ_pos).mpr fun k ↦ by
        have hkS : k.1 ∈ S := by fin_cases k <;> simp [S]
        have hmem : ω ∈ ξ k.1 ⁻¹' Metric.ball (xi6 k.1) δ := by
          simp only [A, Set.mem_iInter] at hω; exact hω k.1 hkS
        simpa only [Set.mem_preimage, Metric.mem_ball, v₀] using hmem
    have hlt := hδ hdist; rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]
  have hA_zero : P A = 0 := measure_mono_null hA_sub (ae_iff.mp h_ae)
  have hA_ne : P A ≠ 0 := by
    rw [h_indep.measure_inter_preimage_eq_mul S (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have heq : P (ξ i ⁻¹' Metric.ball (xi6 i) δ) =
        uniformOnBallMeasure 1 (1 / 6) (Metric.ball (xi6 i) δ) :=
      (h_law i).measure_eq Metric.isOpen_ball.measurableSet
    rw [heq]
    exact ((Measure.mem_support_iff_forall (xi6 i)).mp (xi6_mem_support i) _
      (Metric.ball_mem_nhds (xi6 i) hδ_pos)).ne'
  exact hA_ne hA_zero

/-- The Frobenius norm identity `‖U * U‖ = ‖U‖ ^ 2` fails even for `U = 1` in dimension `2`. -/
theorem exists_frobenius_norm_sq_strict_lt :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ, U.PosDef ∧ ‖U * U‖ < ‖U‖ ^ 2 := by
  refine ⟨1, Matrix.PosDef.one, ?_⟩
  have hsq : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Matrix.one_apply]
  rw [mul_one, hsq]
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The paper's typo `w̄ᵢ = ξᵢ - wᵢ ξᵢ` fails to satisfy `∑ i, wᵢ w̄ᵢ = 0` on simplex weights. -/
theorem exists_paper_wbar_weights_sum_ne_zero :
    ∃ (ξ w : Fin 2 → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∑ i, w i * (ξ i - ∑ j, w j * ξ j) = 0) ∧
      (∑ i, w i * (ξ i - w i * ξ i) ≠ 0) := by
  refine ⟨![1, 2], ![1 / 2, 1 / 2], fun i ↦ by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_two]; norm_num, by simp [Fin.sum_univ_two]; ring,
    by simp [Fin.sum_univ_two]; norm_num⟩

/-- Under all standing domain, ambient-measure, schedule, and unique-minimizer assumptions,
both cumulative MAC covariance-contraction bounds `c * ‖U₁‖ ≥ ‖U₂‖` and `c ^ 2 * ‖U₀‖ ≥ ‖U₂‖`
(`c = √(4 * T)`) fail with positive probability at step `n = 2`. -/
theorem exists_cumulative_macCovSqrt_not_contractive.{u} :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
      (α γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ)
      (u₀ : EuclideanSpace ℝ (Fin 1)) (U₀ : Matrix (Fin 1) (Fin 1) ℝ) (T : ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin 1))) (xBar : EuclideanSpace ℝ (Fin 1)),
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧ Continuous Q ∧
      u₀ ∈ D ∧ U₀.PosDef ∧ 0 < T ∧ T < 1 / 4 ∧
      IsMACAmbientMeasure ν T ∧ IsMACSchedule α γ β ∧
      0 < α 1 (β 1) ∧ 0 < γ 1 (β 1) ∧
      ((fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall 1 T ⊆ D) ∧
      macGlobalMins (macRestrictedSet D u₀ U₀ T)
        (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} ∧
      macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} ∧
      xBar ∈ ν.support ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun ξ P → (∀ i, HasLaw (ξ i) ν P) →
        ¬ (∀ᵐ ω ∂P,
          ‖macCovSqrt Q (macAlpha α β 1) (macGamma γ β 1) u₀ U₀ (fun i ↦ ξ i ω) 2‖ ≤
            Real.sqrt (4 * T) *
              ‖macCovSqrt Q (macAlpha α β 1) (macGamma γ β 1) u₀ U₀ (fun i ↦ ξ i ω) 1‖ ∨
          ‖macCovSqrt Q (macAlpha α β 1) (macGamma γ β 1) u₀ U₀ (fun i ↦ ξ i ω) 2‖ ≤
            (Real.sqrt (4 * T)) ^ 2 * ‖U₀‖) := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := unitInterval1D
  let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 2
  let α := alpha6; let γ := gamma6a; let β : ℕ → ℕ := id
  let u₀ : EuclideanSpace ℝ (Fin 1) := 0; let U₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let T : ℝ := 1 / 36; let ν := uniformOnBallMeasure 1 (1 / 6)
  let xBar : EuclideanSpace ℝ (Fin 1) := (0 : ℝ) • unitVec1
  let α' := macAlpha α β 1; let γ' := macGamma γ β 1
  obtain ⟨hD_ne, hD_comp, hD_conv, hQ_cont, hu0_D, hU0_pd, hT_pos, hT_lt,
    hamb, himg, hmin_res, hmin_D, hxBar_supp⟩ :=
    unitInterval1D_quad_setup (Q := Q) (r := 1 / 6) (T := T) (c := 0)
      (by norm_num) (by norm_num) (by norm_num [T]) (by norm_num) (fun x ↦ by simp [Q])
  have hsched : IsMACSchedule α γ β :=
    ⟨isMACDoubleSeq_alpha6, isMACDoubleSeq_gamma6a, rfl, monotone_id, rfl⟩
  have hα1 : α' 1 = 2 := by simp [α', macAlpha_apply, α, β, id_eq, alpha6]
  have hα2 : α' 2 = 3 := by simp [α', macAlpha_apply, α, β, id_eq, alpha6]
  have hγ1 : γ' 1 = 1 := by simp [γ', macGamma_apply, γ, β, id_eq, gamma6a]
  have hγ2 : γ' 2 = 1 := by simp [γ', macGamma_apply, γ, β, id_eq, gamma6a]
  have hp1 : ∀ i : Fin 2, macSamplePoints Q α' γ' u₀ U₀ xi6 1 i = xi6 i :=
    macSamplePoints_xi6_step1 Q γ'
  have hQ1 : ∀ i : Fin 2, Q (xi6 i) = 1 / 36 :=
    fun i ↦ by fin_cases i <;> simp [xi6, Q, unitVec1_apply_zero] <;> norm_num
  have hw_const : ∀ k : Fin 2, Finset.univ.softmax (fun _ : Fin 2 ↦ -(1 * (1 / 36 : ℝ))) k =
      (2 : ℝ)⁻¹ := fun k ↦ by
    simpa [Fintype.card_fin] using
      Finset.softmax_const (ι := Fin 2) Finset.univ_nonempty (-(1 * (1 / 36 : ℝ))) k
  have hwm1 : WeightedCovariance.weightedMean (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹)
      (fun i : Fin 2 ↦ xi6 i.1) = 0 := by
    rw [WeightedCovariance.weightedMean_def]; ext j; fin_cases j
    simp [Fin.sum_univ_two, xi6, unitVec1_apply_zero]; norm_num
  have hu1 : macMean Q α' γ' u₀ U₀ xi6 1 = 0 := by
    rw [macMean_succ_of_eq hα1 hγ1,
      show (fun i : Fin 2 ↦ macSamplePoints Q α' γ' u₀ U₀ xi6 1 i.1) =
        fun i : Fin 2 ↦ xi6 i.1 from funext hp1,
      ← WeightedCovariance.weightedMean_softmax_eq_softminPoint]
    simp_rw [hQ1, hw_const]; exact hwm1
  have hU1_sq : ‖macCovSqrt Q α' γ' u₀ U₀ xi6 1‖ ^ 2 = 1 / 36 := by
    rw [macCovSqrt_succ_of_eq hα1 hγ1,
      show (fun i : Fin 2 ↦ macSamplePoints Q α' γ' u₀ U₀ xi6 1 i.1) =
        fun i : Fin 2 ↦ xi6 i.1 from funext hp1,
      WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt,
      WeightedCovariance.softmaxCovariance_def, WeightedCovariance.trace_weightedCovariance]
    simp_rw [hQ1, hw_const, hwm1]
    simp [Fin.sum_univ_two, xi6, norm_sq_fin_one, unitVec1_apply_zero]; norm_num
  have hU1 : ‖macCovSqrt Q α' γ' u₀ U₀ xi6 1‖ = 1 / 6 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hU1_sq,
      show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp2 : ∀ i : Fin 3, macSamplePoints Q α' γ' u₀ U₀ xi6 2 i = xi6 i := fun i ↦ by
    rw [macSamplePoints_succ Q α' γ' u₀ U₀ xi6 1 i]; fin_cases i
    · rw [ite_eq_left_iff.mpr (by simp [hα1])]; exact hp1 0
    · rw [ite_eq_left_iff.mpr (by simp [hα1])]; exact hp1 1
    · rw [ite_eq_right_iff.mpr (by simp [hα1]), hu1, zero_add]; simp [xi6]
  let e : ℝ := Real.exp (-1 / 36)
  have he_ge : 35 / 36 ≤ e := by dsimp only [e]; linarith [Real.add_one_le_exp (-1 / 36 : ℝ)]
  have hQ2_0 : Q (xi6 0) = 1 / 36 := by simp [xi6, Q, unitVec1_apply_zero]; norm_num
  have hQ2_1 : Q (xi6 1) = 1 / 36 := by simp [xi6, Q, unitVec1_apply_zero]; norm_num
  have hQ2_2 : Q (xi6 2) = 0 := by simp [xi6, Q]
  have hw2 : ∀ i : Fin 3, Finset.univ.softmax (fun j : Fin 3 ↦ -(1 * Q (xi6 j.1))) i =
      if (i : ℕ) = 2 then 1 / (2 * e + 1) else e / (2 * e + 1) := fun i ↦ by
    rw [Finset.softmax_apply]
    have hsum : ∑ j : Fin 3, Real.exp (-(1 * Q (xi6 j.1))) = 2 * e + 1 := by
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hQ2_0, hQ2_1,
        hQ2_2, one_mul, neg_zero, Real.exp_zero, show -(1 / 36 : ℝ) = -1 / 36 by ring]
      dsimp only [e]; ring
    rw [hsum]; fin_cases i <;> simp [hQ2_0, hQ2_1, hQ2_2, e] <;> norm_num
  have hU2_sq : ‖macCovSqrt Q α' γ' u₀ U₀ xi6 2‖ ^ 2 = (2 * e / (2 * e + 1)) * (1 / 36) := by
    rw [macCovSqrt_succ_of_eq hα2 hγ2,
      show (fun i : Fin 3 ↦ macSamplePoints Q α' γ' u₀ U₀ xi6 2 i.1) =
        fun i : Fin 3 ↦ xi6 i.1 from funext hp2,
      WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt,
      WeightedCovariance.softmaxCovariance_def, WeightedCovariance.trace_weightedCovariance]
    simp_rw [hw2]
    have hwm : WeightedCovariance.weightedMean
        (fun i : Fin 3 ↦ if (i : ℕ) = 2 then 1 / (2 * e + 1) else e / (2 * e + 1))
        (fun i : Fin 3 ↦ xi6 i.1) = 0 := by
      rw [WeightedCovariance.weightedMean_def]; ext j; fin_cases j
      simp [Fin.sum_univ_three, xi6, unitVec1_apply_zero]; ring
    rw [hwm]; simp [Fin.sum_univ_three, xi6, norm_sq_fin_one, unitVec1_apply_zero]; ring
  have hU2_gt_sq : 1 / 81 < ‖macCovSqrt Q α' γ' u₀ U₀ xi6 2‖ ^ 2 := by
    rw [hU2_sq]
    have hfrac : 35 / 53 ≤ 2 * e / (2 * e + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [Real.exp_pos (-1 / 36 : ℝ)])]; linarith
    linarith [mul_le_mul_of_nonneg_right hfrac (by norm_num : (0 : ℝ) ≤ 1 / 36)]
  have hc_val : Real.sqrt (4 * T) = 1 / 3 := by
    rw [show 4 * T = (1 / 3 : ℝ) ^ 2 by norm_num [T], Real.sqrt_sq (by norm_num)]
  have hU0_norm : ‖U₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]; simp [U₀]
  have hgt1 : (1 / 3) * ‖macCovSqrt Q α' γ' u₀ U₀ xi6 1‖ <
      ‖macCovSqrt Q α' γ' u₀ U₀ xi6 2‖ := by
    rw [hU1]; exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hgt2 : (1 / 3) ^ 2 * ‖U₀‖ < ‖macCovSqrt Q α' γ' u₀ U₀ xi6 2‖ := by
    rw [hU0_norm]; exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  refine ⟨D, Q, α, γ, β, u₀, U₀, T, ν, xBar, hD_ne, hD_comp, hD_conv, hQ_cont,
    hu0_D, hU0_pd, hT_pos, hT_lt, hamb, hsched, by simp [α, β, alpha6],
    by simp [γ, β, gamma6a], himg, hmin_res, hmin_D, hxBar_supp, ?_⟩
  intro Ω _ P _ ξ h_indep h_law h_ae
  obtain ⟨_, hc1, _, hc2⟩ := continuous_step_stats hQ_cont 1 1
  let F : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun v ↦
    min (step2CovNorm Q 1 1 v - (1 / 3) * step1CovNorm Q 1 v)
      (step2CovNorm Q 1 1 v - (1 / 3) ^ 2 * ‖U₀‖)
  have hF_cont : Continuous F :=
    (hc2.sub (continuous_const.mul hc1)).min (hc2.sub continuous_const)
  have hxi6_eq := alpha6_two_step_eq Q hγ1 hγ2 xi6
  have hF_pos : 0 < F (fun k : Fin 3 ↦ xi6 k.1) := by
    dsimp only [F]; rw [← hxi6_eq.2.1, ← hxi6_eq.2.2.2]
    exact lt_min (sub_pos.mpr hgt1) (sub_pos.mpr hgt2)
  refine not_ae_le_zero_of_continuous_pos_at_xi6 hF_cont hF_pos Ω P ξ h_indep h_law ?_
  refine h_ae.mono fun ω hω ↦ ?_
  have hω_eq := alpha6_two_step_eq Q hγ1 hγ2 (fun i ↦ ξ i ω)
  dsimp only [F]; rw [← hω_eq.2.1, ← hω_eq.2.2.2]; rw [hc_val] at hω
  rcases hω with h1 | h2
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- Under all standing domain, ambient-measure, schedule, and unique-minimizer assumptions,
the cumulative MAC empirical mean `u₂` fails with positive probability to equal
`u₁ + U₁ (∑ i, wᵢ ξᵢ)` for any simplex weight vector `w : Fin (α 2) → ℝ`. -/
theorem exists_cumulative_macMean_ne_expiter2.{u} :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
      (α γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ)
      (u₀ : EuclideanSpace ℝ (Fin 1)) (U₀ : Matrix (Fin 1) (Fin 1) ℝ) (T : ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin 1))) (xBar : EuclideanSpace ℝ (Fin 1)),
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧ Continuous Q ∧
      u₀ ∈ D ∧ U₀.PosDef ∧ 0 < T ∧ T < 1 / 4 ∧
      IsMACAmbientMeasure ν T ∧ IsMACSchedule α γ β ∧
      0 < α 1 (β 1) ∧ 0 < γ 1 (β 1) ∧
      ((fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall 1 T ⊆ D) ∧
      macGlobalMins (macRestrictedSet D u₀ U₀ T)
        (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} ∧
      macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} ∧
      xBar ∈ ν.support ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun ξ P → (∀ i, HasLaw (ξ i) ν P) →
        ¬ (∀ᵐ ω ∂P,
          ∃ (w : Fin (macAlpha α β 1 2) → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
            macMean Q (macAlpha α β 1) (macGamma γ β 1) u₀ U₀ (fun i ↦ ξ i ω) 2 =
              macMean Q (macAlpha α β 1) (macGamma γ β 1) u₀ U₀ (fun i ↦ ξ i ω) 1 +
                Matrix.toEuclideanCLM (𝕜 := ℝ)
                  (macCovSqrt Q (macAlpha α β 1) (macGamma γ β 1) u₀ U₀ (fun i ↦ ξ i ω) 1)
                  (∑ i, w i • ξ i.1 ω)) := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := unitInterval1D
  let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0 - 1 / 6) ^ 2
  let α := alpha6; let γ := gamma6b; let β : ℕ → ℕ := id
  let u₀ : EuclideanSpace ℝ (Fin 1) := 0; let U₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let T : ℝ := 1 / 36; let ν := uniformOnBallMeasure 1 (1 / 6)
  let xBar : EuclideanSpace ℝ (Fin 1) := (1 / 6 : ℝ) • unitVec1
  let α' := macAlpha α β 1; let γ' := macGamma γ β 1
  obtain ⟨hD_ne, hD_comp, hD_conv, hQ_cont, hu0_D, hU0_pd, hT_pos, hT_lt,
    hamb, himg, hmin_res, hmin_D, hxBar_supp⟩ :=
    unitInterval1D_quad_setup (Q := Q) (r := 1 / 6) (T := T) (c := 1 / 6)
      (by norm_num) (by norm_num) (by norm_num [T]) (by norm_num) (fun _ ↦ rfl)
  have hsched : IsMACSchedule α γ β :=
    ⟨isMACDoubleSeq_alpha6, isMACDoubleSeq_gamma6b, rfl, monotone_id, rfl⟩
  have hα1 : α' 1 = 2 := by simp [α', macAlpha_apply, α, β, id_eq, alpha6]
  have hα2 : α' 2 = 3 := by simp [α', macAlpha_apply, α, β, id_eq, alpha6]
  have hγ1 : γ' 1 = 1 := by simp [γ', macGamma_apply, γ, β, id_eq, gamma6b]
  have hγ2 : γ' 2 = 100 := by simp [γ', macGamma_apply, γ, β, id_eq, gamma6b]
  have hp1 : ∀ i : Fin 2, macSamplePoints Q α' γ' u₀ U₀ xi6 1 i = xi6 i :=
    macSamplePoints_xi6_step1 Q γ'
  have hQ1_0 : Q ((-1 / 6 : ℝ) • unitVec1) = 1 / 9 := by simp [Q, unitVec1_apply_zero]; norm_num
  have hQ1_1 : Q ((1 / 6 : ℝ) • unitVec1) = 0 := by simp [Q, unitVec1_apply_zero]
  let e1 : ℝ := Real.exp (-1 / 9)
  have he1_ge : 8 / 9 ≤ e1 := by dsimp only [e1]; linarith [Real.add_one_le_exp (-1 / 9 : ℝ)]
  have he1_pos : 0 < e1 := Real.exp_pos _
  have hu1_coord : (macMean Q α' γ' u₀ U₀ xi6 1) 0 = (1 - e1) / (6 * (e1 + 1)) := by
    rw [macMean_succ_of_eq hα1 hγ1,
      show (fun i : Fin 2 ↦ macSamplePoints Q α' γ' u₀ U₀ xi6 1 i.1) =
        fun i : Fin 2 ↦ xi6 i.1 from funext hp1,
      ← WeightedCovariance.weightedMean_softmax_eq_softminPoint,
      WeightedCovariance.weightedMean_apply]
    simp only [Fin.sum_univ_two, Finset.softmax_apply, Fin.val_zero, Fin.val_one,
      show xi6 0 = (-1 / 6 : ℝ) • unitVec1 by simp [xi6],
      show xi6 1 = (1 / 6 : ℝ) • unitVec1 by simp [xi6], hQ1_0, hQ1_1,
      one_mul, neg_zero, Real.exp_zero, PiLp.smul_apply, smul_eq_mul]
    rw [unitVec1_apply_zero, mul_one,
      show Real.exp (-(1 / 9 : ℝ)) = e1 by dsimp only [e1]; ring_nf]
    field_simp [show e1 + 1 ≠ 0 by linarith]; ring
  have hu1_nn : 0 ≤ (macMean Q α' γ' u₀ U₀ xi6 1) 0 := by
    have he1_le : e1 ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [hu1_coord]; exact div_nonneg (by linarith) (by linarith)
  have hu1_le : (macMean Q α' γ' u₀ U₀ xi6 1) 0 ≤ 1 / 102 := by
    rw [hu1_coord, div_le_iff₀ (by linarith)]; linarith
  have hU1_le : ‖macCovSqrt Q α' γ' u₀ U₀ xi6 1‖ ≤ 1 / 6 := by
    have hU1_sq : ‖macCovSqrt Q α' γ' u₀ U₀ xi6 1‖ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
      rw [macCovSqrt_succ_of_eq hα1 hγ1,
        show (fun i : Fin 2 ↦ macSamplePoints Q α' γ' u₀ U₀ xi6 1 i.1) =
          fun i : Fin 2 ↦ xi6 i.1 from funext hp1,
        WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt,
        WeightedCovariance.softmaxCovariance_def]
      let w1 : Fin 2 → ℝ := fun k ↦ Finset.univ.softmax (fun j : Fin 2 ↦ -(1 * Q (xi6 j.1))) k
      have hw_sum : ∑ i : Fin 2, w1 i = 1 := Finset.sum_softmax Finset.univ_nonempty _
      have hpa := WeightedCovariance.norm_sq_weightedMean_sub_add_trace_weightedCovariance
        hw_sum (fun i : Fin 2 ↦ xi6 i.1) 0
      have htr : (WeightedCovariance.weightedCovariance w1 (fun i : Fin 2 ↦ xi6 i.1)).trace ≤
          ∑ i : Fin 2, w1 i * ‖xi6 i.1 - 0‖ ^ 2 := by
        linarith [sq_nonneg ‖WeightedCovariance.weightedMean w1 (fun i : Fin 2 ↦ xi6 i.1) - 0‖]
      refine htr.trans ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
        (Finset.univ.softmax_nonneg _ i)).trans_eq (by rw [← Finset.sum_mul, hw_sum, one_mul]))
      rw [sub_zero, norm_sq_fin_one]; fin_cases i <;> simp [xi6, unitVec1_apply_zero]; norm_num
    exact le_of_sq_le_sq hU1_sq (by norm_num)
  let p₂ : ℕ → EuclideanSpace ℝ (Fin 1) := fun i ↦
    if i = 0 then (-1 / 6 : ℝ) • unitVec1 else if i = 1 then (1 / 6 : ℝ) • unitVec1
      else macMean Q α' γ' u₀ U₀ xi6 1
  have hp2 : ∀ i : Fin 3, macSamplePoints Q α' γ' u₀ U₀ xi6 2 i = p₂ i := fun i ↦ by
    rw [macSamplePoints_succ Q α' γ' u₀ U₀ xi6 1 i]; fin_cases i
    · rw [ite_eq_left_iff.mpr (by simp [hα1])]; exact hp1 0
    · rw [ite_eq_left_iff.mpr (by simp [hα1])]; exact hp1 1
    · rw [ite_eq_right_iff.mpr (by simp [hα1]), show xi6 2 = 0 by simp [xi6], map_zero, add_zero]
      rfl
  have hu2_gt : 1 / 24 ≤ (macMean Q α' γ' u₀ U₀ xi6 2) 0 := by
    rw [macMean_succ_of_eq hα2 hγ2,
      show (fun i : Fin 3 ↦ macSamplePoints Q α' γ' u₀ U₀ xi6 2 i.1) =
        fun i : Fin 3 ↦ p₂ i.1 from funext hp2,
      ← WeightedCovariance.weightedMean_softmax_eq_softminPoint,
      WeightedCovariance.weightedMean_apply]
    let w2 : Fin 3 → ℝ := fun k ↦ Finset.univ.softmax (fun j : Fin 3 ↦ -(100 * Q (p₂ j.1))) k
    have hZ_ge : (1 : ℝ) ≤ ∑ j : Fin 3, Real.exp (-(100 * Q (p₂ j.1))) := by
      rw [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
      have h1 : Real.exp (-(100 * Q (p₂ 1))) = 1 := by simp [p₂, Q, unitVec1_apply_zero]
      linarith [Real.exp_nonneg (-(100 * Q (p₂ 0))), Real.exp_nonneg (-(100 * Q (p₂ 2))), h1]
    have hw_ub : ∀ j : Fin 3, 2 ≤ 100 * Q (p₂ j.1) → w2 j ≤ 1 / 4 := fun j hj ↦ by
      dsimp only [w2]; rw [Finset.softmax_apply]
      refine ((div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one hZ_ge).trans_eq
        (div_one _)).trans ((Real.exp_le_exp.mpr (by linarith only [hj])).trans
          exp_neg_two_le_quarter)
    have hw2_0 : w2 0 ≤ 1 / 4 := hw_ub 0 (by simp [p₂, hQ1_0]; norm_num)
    have hw2_2 : w2 2 ≤ 1 / 4 := hw_ub 2 (by
      have hsq : (1 / 6 - 1 / 102 : ℝ) ^ 2 ≤ ((macMean Q α' γ' u₀ U₀ xi6 1) 0 - 1 / 6) ^ 2 := by
        nlinarith [hu1_le]
      simp [p₂, Q]; linarith)
    have hw2_sum : w2 0 + w2 1 + w2 2 = 1 := by
      have h := Finset.sum_softmax Finset.univ_nonempty (fun j : Fin 3 ↦ -(100 * Q (p₂ j.1)))
      rwa [Fin.sum_univ_three] at h
    have hw2_2_nn : 0 ≤ w2 2 := Finset.univ.softmax_nonneg _ 2
    change 1 / 24 ≤ ∑ k : Fin 3, w2 k * (p₂ k.1) 0
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    generalize w2 0 = a0, w2 1 = a1, w2 2 = a2 at hw2_0 hw2_2 hw2_sum hw2_2_nn ⊢
    rw [show (p₂ 0) 0 = -1 / 6 by simp [p₂, unitVec1_apply_zero],
      show (p₂ 1) 0 = 1 / 6 by simp [p₂, unitVec1_apply_zero],
      show (p₂ 2) 0 = (macMean Q α' γ' u₀ U₀ xi6 1) 0 by simp [p₂]]
    linarith only [hw2_0, hw2_2, hw2_sum, mul_nonneg hw2_2_nn hu1_nn]
  refine ⟨D, Q, α, γ, β, u₀, U₀, T, ν, xBar, hD_ne, hD_comp, hD_conv, hQ_cont,
    hu0_D, hU0_pd, hT_pos, hT_lt, hamb, hsched, by simp [α, β, alpha6],
    by simp [γ, β, gamma6b], himg, hmin_res, hmin_D, hxBar_supp, ?_⟩
  intro Ω _ P _ ξ h_indep h_law h_ae
  have : IsProbabilityMeasure ν := hamb.isProbabilityMeasure
  obtain ⟨hm1_c, hc1_c, hm2_c, _⟩ := continuous_step_stats hQ_cont 1 100
  let F : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun v ↦
    (step2Mean Q 1 100 v) 0 - (step1Mean Q 1 v) 0 - step1CovNorm Q 1 v * (1 / 6)
  have hcoord0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hF_cont : Continuous F :=
    ((hcoord0.comp hm2_c).sub (hcoord0.comp hm1_c)).sub (hc1_c.mul continuous_const)
  have hxi6_eq := alpha6_two_step_eq Q hγ1 hγ2 xi6
  have hF_pos : 0 < F (fun k : Fin 3 ↦ xi6 k.1) := by
    dsimp only [F]; rw [← hxi6_eq.1, ← hxi6_eq.2.1, ← hxi6_eq.2.2.1]; linarith
  have h_ball : ∀ᵐ ω ∂P, ∀ i : ℕ, ξ i ω ∈ macBall 1 T :=
    ae_forall_mem_macBall_of_hasLaw hamb.measure_macBall ξ h_law
  refine not_ae_le_zero_of_continuous_pos_at_xi6 hF_cont hF_pos Ω P ξ h_indep h_law ?_
  refine (h_ae.and h_ball).mono fun ω ⟨⟨w, hw_nn, hw_sum, heq⟩, hball⟩ ↦ ?_
  let ξ_ω : ℕ → EuclideanSpace ℝ (Fin 1) := fun i ↦ ξ i ω
  have hω_eq := alpha6_two_step_eq Q hγ1 hγ2 ξ_ω
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  rw [PiLp.add_apply] at hcoord
  have hsum_norm : ‖∑ i : Fin (α' 2), w i • ξ_ω i.1‖ ≤ 1 / 6 := by
    calc ‖∑ i : Fin (α' 2), w i • ξ_ω i.1‖
        ≤ ∑ i : Fin (α' 2), ‖w i • ξ_ω i.1‖ := norm_sum_le _ _
      _ = ∑ i : Fin (α' 2), w i * ‖ξ_ω i.1‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn i)]
      _ ≤ ∑ i : Fin (α' 2), w i * (1 / 6) := Finset.sum_le_sum fun i _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
          have hsq : ‖ξ_ω i.1‖ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
            have h := mem_macBall_iff.mp (hball i.1)
            dsimp only [T, ξ_ω] at h ⊢; norm_num at h ⊢; exact h
          exact le_of_sq_le_sq hsq (by norm_num)
      _ = 1 / 6 := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hclm_bound :
      |(Matrix.toEuclideanCLM (𝕜 := ℝ)
          (macCovSqrt Q α' γ' u₀ U₀ ξ_ω 1) (∑ i, w i • ξ_ω i.1)) 0| ≤
        ‖macCovSqrt Q α' γ' u₀ U₀ ξ_ω 1‖ * (1 / 6) := by
    rw [← norm_fin_one]
    exact (WeightedCovariance.norm_toEuclideanCLM_le_frobenius _ _).trans
      (mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg _))
  have hle_abs := (abs_le.mp hclm_bound).2
  change (macMean Q α' γ' u₀ U₀ ξ_ω 2) 0 =
      (macMean Q α' γ' u₀ U₀ ξ_ω 1) 0 +
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrt Q α' γ' u₀ U₀ ξ_ω 1)
        (∑ i, w i • ξ_ω i.1)) 0 at hcoord
  dsimp only [F]; rw [← hω_eq.1, ← hω_eq.2.1, ← hω_eq.2.2.1]; linarith

end Erratum6

/-! ### Erratum 7: `N * exp (-γ) → 0` does not imply `∑ wᵢ² → 1` -/

section Erratum7

/-- Under all standing domain, ambient-measure, and unique-minimizer assumptions, even when
`N_m = 2 ^ m → ∞`, `γ_m = 2 * m → ∞`, and `N_m * exp (-γ_m) → 0`, for
`uniformOnBallMeasure 1 (1 / 3)` and `Q x = x₀²` we have `∑ i, wᵢ² → 0` almost surely. -/
theorem exists_sum_softmax_sq_tendsto_zero.{u} :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin 1)) (U₀ : Matrix (Fin 1) (Fin 1) ℝ) (T : ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin 1))) (xBar : EuclideanSpace ℝ (Fin 1))
      (Nseq : ℕ → ℕ) (γseq : ℕ → ℝ),
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧ Continuous Q ∧
      u₀ ∈ D ∧ U₀.PosDef ∧ 0 < T ∧ T < 1 / 4 ∧ IsMACAmbientMeasure ν T ∧
      ((fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall 1 T ⊆ D) ∧
      macGlobalMins (macRestrictedSet D u₀ U₀ T)
        (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} ∧
      macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} ∧
      xBar ∈ ν.support ∧
      Tendsto Nseq atTop atTop ∧ Tendsto γseq atTop atTop ∧
      Tendsto (fun m ↦ (Nseq m : ℝ) * Real.exp (-(γseq m))) atTop (𝓝 0) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun ξ P → (∀ i, HasLaw (ξ i) ν P) →
        ∀ᵐ ω ∂P,
          Tendsto
            (fun m ↦ ∑ i : Fin (Nseq m),
              (Finset.univ.softmax (fun j : Fin (Nseq m) ↦
                -(γseq m * Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ j.1 ω)))) i) ^ 2)
            atTop (𝓝 0) ∧
          ¬ Tendsto
            (fun m ↦ ∑ i : Fin (Nseq m),
              (Finset.univ.softmax (fun j : Fin (Nseq m) ↦
                -(γseq m * Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ j.1 ω)))) i) ^ 2)
            atTop (𝓝 1) := by
  classical
  let D : Set (EuclideanSpace ℝ (Fin 1)) := unitInterval1D
  let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 2
  let u₀ : EuclideanSpace ℝ (Fin 1) := 0; let U₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let T : ℝ := 1 / 9; let ν := uniformOnBallMeasure 1 (1 / 3)
  let xBar : EuclideanSpace ℝ (Fin 1) := (0 : ℝ) • unitVec1
  let Nseq : ℕ → ℕ := fun m ↦ 2 ^ m; let γseq : ℕ → ℝ := fun m ↦ (2 * m : ℝ)
  obtain ⟨hD_ne, hD_comp, hD_conv, hQ_cont, hu0_D, hU0_pd, hT_pos, hT_lt,
    hamb, himg, hmin_res, hmin_D, hxBar_supp⟩ :=
    unitInterval1D_quad_setup (Q := Q) (r := 1 / 3) (T := T) (c := 0)
      (by norm_num) (by norm_num) (by norm_num [T]) (by norm_num) (fun x ↦ by simp [Q])
  have hN_top : Tendsto Nseq atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun _ hn ↦ hn.trans Nat.lt_two_pow_self.le⟩
  have hγ_top : Tendsto γseq atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  have hNexp : Tendsto (fun m ↦ (Nseq m : ℝ) * Real.exp (-(γseq m))) atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ (Nseq m : ℝ) * Real.exp (-(γseq m))) =
        fun m ↦ (2 * Real.exp (-2 : ℝ)) ^ m := by
      funext m; dsimp only [Nseq, γseq]
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by linarith [exp_neg_two_le_quarter])
  refine ⟨D, Q, u₀, U₀, T, ν, xBar, Nseq, γseq, hD_ne, hD_comp, hD_conv, hQ_cont,
    hu0_D, hU0_pd, hT_pos, hT_lt, hamb, himg, hmin_res, hmin_D, hxBar_supp,
    hN_top, hγ_top, hNexp, ?_⟩
  intro Ω _ P _ ξ h_indep h_law
  simp_rw [show u₀ = 0 from rfl, show U₀ = 1 from rfl, zero_add, toEuclideanCLM_one]
  have : IsProbabilityMeasure ν := hamb.isProbabilityMeasure
  let r : ℕ → ℝ := fun m ↦ 1 / Real.sqrt (2 * m : ℝ)
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun m ↦ Metric.ball 0 (r m)
  let p : ℕ → ℝ := fun m ↦ ν.real (B m)
  let Y : ℕ → ℕ → Ω → ℝ := fun m i ω ↦
    (B m).indicator (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) (ξ i ω)
  let M : ℕ → Ω → ℝ := fun m ω ↦ ∑ i ∈ Finset.range (Nseq m), Y m i ω
  have hr_pos : ∀ m, 1 ≤ m → 0 < r m := fun m _ ↦
    div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hr_le : ∀ m, 10 ≤ m → r m ≤ 1 / 3 := fun m hm ↦ by
    have h9 : (9 : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : 9 ≤ 2 * m)
    have h3 : (3 : ℝ) ≤ Real.sqrt (2 * m : ℝ) := by
      calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * m : ℝ) := Real.sqrt_le_sqrt (by linarith)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]; linarith
  have hp_eq : ∀ m, 10 ≤ m → p m = 3 * r m := fun m hm ↦ by
    have hv := uniformOnBallMeasure_fin_one_ball (c := 0) (hr_pos m (by omega)) (by norm_num)
      (Metric.ball_subset_ball (hr_le m hm))
    simpa [p, B, ν, div_eq_mul_inv] using hv.trans (by ring)
  have hY_meas : ∀ m, Measurable ((B m).indicator (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))) :=
    fun _ ↦ measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hY_memLp : ∀ m i, MemLp (Y m i) 2 P := fun m i ↦
    MemLp.of_bound ((hY_meas m).aestronglyMeasurable.comp_aemeasurable (h_law i).aemeasurable) 1
      (ae_of_all P fun ω ↦ by
        simp only [Y, Set.indicator, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hY_exp : ∀ m i, P[Y m i] = p m := fun m i ↦ by
    change ∫ ω, ((B m).indicator (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) ∘ ξ i) ω ∂P =
      ν.real (B m)
    rw [(h_law i).integral_comp (hY_meas m).aestronglyMeasurable]
    exact integral_indicator_one Metric.isOpen_ball.measurableSet
  have hY_var : ∀ m i, Var[Y m i; P] ≤ p m := fun m i ↦ by
    have hle := ProbabilityTheory.variance_le_expectation_sq (hY_memLp m i).aestronglyMeasurable
    have hsq : (fun ω ↦ (Y m i ω) ^ 2) = Y m i := by
      funext ω; simp only [Y, Set.indicator]; split_ifs <;> norm_num
    change Var[Y m i; P] ≤ p m; rw [← hY_exp m i]; simpa [hsq] using hle
  have hM_exp : ∀ m, P[M m] = (Nseq m : ℝ) * p m := fun m ↦ by
    have hint : ∀ s : Finset ℕ,
        Integrable (fun ω ↦ ∑ i ∈ s, Y m i ω) P ∧ ∫ ω, ∑ i ∈ s, Y m i ω ∂P = ∑ i ∈ s, P[Y m i] := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨((hY_memLp m a).integrable one_le_two).add ih.1,
          (MeasureTheory.integral_add ((hY_memLp m a).integrable one_le_two) ih.1).trans
            (by rw [ih.2])⟩
    change ∫ ω, ∑ i ∈ Finset.range (Nseq m), Y m i ω ∂P = (Nseq m : ℝ) * p m
    rw [(hint _).2, Finset.sum_congr rfl fun i _ ↦ hY_exp m i, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hM_memLp : ∀ m, MemLp (M m) 2 P := fun m ↦ by
    have hsum : M m = ∑ i ∈ Finset.range (Nseq m), Y m i := by funext ω; simp [M]
    rw [hsum]; exact memLp_finsetSum' _ fun i _ ↦ hY_memLp m i
  have hM_var : ∀ m, Var[M m; P] ≤ (Nseq m : ℝ) * p m := fun m ↦ by
    have hsum : M m = ∑ i ∈ Finset.range (Nseq m), Y m i := by funext ω; simp [M]
    rw [hsum, IndepFun.variance_sum (fun i _ ↦ hY_memLp m i)
      (fun i _ j _ hij ↦ (h_indep.indepFun hij).comp (hY_meas m) (hY_meas m))]
    calc ∑ i ∈ Finset.range (Nseq m), Var[Y m i; P]
        ≤ ∑ _i ∈ Finset.range (Nseq m), p m := Finset.sum_le_sum fun i _ ↦ hY_var m i
      _ = (Nseq m : ℝ) * p m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let c : ℕ → ℝ := fun m ↦ ((Nseq m : ℝ) * p m) / 2
  let E : ℕ → Set Ω := fun m ↦ {ω | M m ω ≤ c m}
  have hrt2_lt2 : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hE_meas : ∀ m, P (E m) ≤
      if 10 ≤ m then ENNReal.ofReal ((4 / 3 : ℝ) * (Real.sqrt 2 / 2) ^ m) else 1 := fun m ↦ by
    split_ifs with hm
    · have hp_m : p m = 3 / Real.sqrt (2 * m : ℝ) := by rw [hp_eq m hm]; dsimp only [r]; ring
      have hNp_pos : 0 < (Nseq m : ℝ) * p m := mul_pos (by positivity)
        (by rw [hp_m]; exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
      have hc_pos : 0 < c m := div_pos hNp_pos zero_lt_two
      have hsub : E m ⊆ {ω | c m ≤ |M m ω - P[M m]|} := fun ω hω ↦ by
        rw [Set.mem_ofPred_eq, hM_exp m]; have hMω : M m ω ≤ c m := hω
        dsimp only [c] at hMω ⊢
        have h1 : ((Nseq m : ℝ) * p m) / 2 ≤ (Nseq m : ℝ) * p m - M m ω := by linarith
        have h2 : (Nseq m : ℝ) * p m - M m ω ≤ |(Nseq m : ℝ) * p m - M m ω| := le_abs_self _
        rw [abs_sub_comm] at h2; exact h1.trans h2
      have hdiv : Var[M m; P] / (c m) ^ 2 ≤ (4 / 3 : ℝ) * (Real.sqrt 2 / 2) ^ m := by
        have h1 : Var[M m; P] / (c m) ^ 2 ≤ ((Nseq m : ℝ) * p m) / (c m) ^ 2 :=
          div_le_div_of_nonneg_right (hM_var m) (sq_nonneg _)
        have h2 : ((Nseq m : ℝ) * p m) / (c m) ^ 2 = 4 / ((Nseq m : ℝ) * p m) := by
          dsimp only [c]; field_simp [hNp_pos.ne']; norm_num
        have h3 :
            4 / ((Nseq m : ℝ) * p m) = (4 / 3 : ℝ) * (Real.sqrt (2 * m : ℝ) / (2 : ℝ) ^ m) := by
          rw [hp_m]; dsimp only [Nseq]; push_cast; field_simp
        have hsqrt : Real.sqrt (2 * m : ℝ) ≤ (Real.sqrt 2) ^ m := by
          rw [sqrt_two_pow]
          exact Real.sqrt_le_sqrt (by exact_mod_cast two_mul_le_two_pow (by omega))
        have h4 : (4 / 3 : ℝ) * (Real.sqrt (2 * m : ℝ) / (2 : ℝ) ^ m) ≤
            (4 / 3 : ℝ) * (Real.sqrt 2 / 2) ^ m := by
          rw [div_pow]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hsqrt (by positivity)) (by norm_num)
        exact h1.trans (h2.symm ▸ h3.symm ▸ h4)
      exact (measure_mono hsub).trans ((ProbabilityTheory.meas_ge_le_variance_div_sq
        (hM_memLp m) hc_pos).trans (ENNReal.ofReal_le_ofReal hdiv))
    · exact prob_le_one
  have hgeom : Summable (fun m : ℕ ↦ (4 / 3 : ℝ) * (Real.sqrt 2 / 2) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left (4 / 3)
  have htsum_ne : (∑' m : ℕ, P (E (m + 10))) ≠ ⊤ := by
    have hle : ∀ m : ℕ, P (E (m + 10)) ≤ ENNReal.ofReal ((4 / 3 : ℝ) * (Real.sqrt 2 / 2) ^ m) :=
      fun m ↦ by
        have hbase := hE_meas (m + 10)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h] at hbase
        exact hbase.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)) (by norm_num)))
    exact ne_top_of_le_ne_top hgeom.tsum_ofReal_ne_top
      (Summable.tsum_le_tsum hle CompleteLattice.summable CompleteLattice.summable)
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne] with ω hω
  have hω_ev : ∀ᶠ m in atTop, 10 ≤ m ∧ c m < M m ω := by
    rw [eventually_atTop] at hω ⊢; obtain ⟨K, hK⟩ := hω
    refine ⟨K + 10, fun m hm ↦ ⟨by omega, ?_⟩⟩
    have hnot : ω ∉ E ((m - 10) + 10) := hK (m - 10) (by omega)
    rw [show (m - 10) + 10 = m from by omega] at hnot; exact not_le.mp hnot
  have hc_top : Tendsto c atTop atTop := by
    have hlow : ∀ᶠ m in atTop, (3 / 2 : ℝ) * (Real.sqrt 2) ^ m ≤ c m := by
      refine eventually_atTop.mpr ⟨10, fun m hm ↦ ?_⟩
      have hsqrt : Real.sqrt (2 * m : ℝ) ≤ (Real.sqrt 2) ^ m := by
        rw [sqrt_two_pow]; exact Real.sqrt_le_sqrt (by exact_mod_cast two_mul_le_two_pow (by omega))
      have h2_eq : (2 : ℝ) ^ m = (Real.sqrt 2) ^ m * (Real.sqrt 2) ^ m := by
        rw [← mul_pow, Real.mul_self_sqrt zero_le_two]
      have hdiv_ge : (Real.sqrt 2) ^ m ≤ (2 : ℝ) ^ m / Real.sqrt (2 * m : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), h2_eq]
        exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
      calc (3 / 2 : ℝ) * (Real.sqrt 2) ^ m
          ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ m / Real.sqrt (2 * m : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)
        _ = c m := by dsimp only [c, Nseq]; rw [hp_eq m hm]; dsimp only [r]; push_cast; ring
    exact tendsto_atTop_mono' atTop hlow ((tendsto_pow_atTop_atTop_of_one_lt
      (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two)).const_mul_atTop
      (by norm_num))
  have hM_top : Tendsto (fun m ↦ M m ω) atTop atTop :=
    tendsto_atTop_mono' atTop (hω_ev.mono fun _ h ↦ h.2.le) hc_top
  have hbound_ev : ∀ᶠ m in atTop,
      0 ≤ ∑ i : Fin (Nseq m),
        (Finset.univ.softmax (fun j : Fin (Nseq m) ↦ -(γseq m * Q (ξ j.1 ω))) i) ^ 2 ∧
      ∑ i : Fin (Nseq m),
        (Finset.univ.softmax (fun j : Fin (Nseq m) ↦ -(γseq m * Q (ξ j.1 ω))) i) ^ 2 ≤
        Real.exp 1 / M m ω := by
    filter_upwards [hω_ev, (tendsto_atTop.mp hM_top) 1] with m hm hM_ge1
    refine ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
    let w : Fin (Nseq m) → ℝ := fun i ↦
      Finset.univ.softmax (fun j : Fin (Nseq m) ↦ -(γseq m * Q (ξ j.1 ω))) i
    let Z : ℝ := ∑ j : Fin (Nseq m), Real.exp (-(γseq m * Q (ξ j.1 ω)))
    let S : Finset (Fin (Nseq m)) := Finset.univ.filter fun j ↦ ξ j.1 ω ∈ B m
    have hS_card : (S.card : ℝ) = M m ω := by
      dsimp only [M, Y]
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦
            (B m).indicator (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) (ξ i ω)),
        Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦
        (Set.indicator_apply (B m) (fun _ ↦ (1 : ℝ)) (ξ i ω)).symm
    have hS_lower : M m ω * Real.exp (-1 : ℝ) ≤ Z := by
      rw [← hS_card]
      calc (S.card : ℝ) * Real.exp (-1 : ℝ) = ∑ _j ∈ S, Real.exp (-1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S, Real.exp (-(γseq m * Q (ξ j.1 ω))) := by
            refine Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.mpr ?_
            have hjB := (Finset.mem_filter.mp hj).2
            rw [Metric.mem_ball, dist_zero_right, norm_fin_one] at hjB
            have hsq_lt : (ξ j.1 ω 0) ^ 2 ≤ (r m) ^ 2 :=
              sq_le_sq' (by linarith [(abs_lt.mp hjB).1]) (abs_lt.mp hjB).2.le
            have hr_sq : (r m) ^ 2 = 1 / (2 * m : ℝ) := by
              dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
            have hγQ : γseq m * Q (ξ j.1 ω) ≤ 1 := by
              dsimp only [γseq, Q]
              calc (2 * m : ℝ) * (ξ j.1 ω 0) ^ 2
                  ≤ (2 * m : ℝ) * (r m) ^ 2 := mul_le_mul_of_nonneg_left hsq_lt (by positivity)
                _ = 1 := by rw [hr_sq]; field_simp [show (2 * m : ℝ) ≠ 0 by positivity]
            linarith
        _ ≤ Z := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.exp_nonneg _
    have hw_le : ∀ i : Fin (Nseq m), w i ≤ Real.exp 1 / M m ω := fun i ↦ by
      have hnum : Real.exp (-(γseq m * Q (ξ i.1 ω))) ≤ 1 := Real.exp_le_one_iff.mpr
        (by have := mul_nonneg (by positivity : 0 ≤ γseq m) (sq_nonneg (ξ i.1 ω 0)); linarith)
      dsimp only [w]; rw [Finset.softmax_apply]
      calc Real.exp (-(γseq m * Q (ξ i.1 ω))) / Z
          ≤ 1 / (M m ω * Real.exp (-1 : ℝ)) :=
            div_le_div₀ zero_le_one hnum (mul_pos (by linarith) (Real.exp_pos _)) hS_lower
        _ = Real.exp 1 / M m ω := by
            rw [Real.exp_neg]; field_simp [show Real.exp 1 ≠ 0 by exact (Real.exp_pos 1).ne',
              show M m ω ≠ 0 by linarith]
    calc ∑ i : Fin (Nseq m), (w i) ^ 2 = ∑ i : Fin (Nseq m), w i * w i := by simp_rw [sq]
      _ ≤ ∑ i : Fin (Nseq m), (Real.exp 1 / M m ω) * w i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hw_le i) (Finset.univ.softmax_nonneg _ i)
      _ = Real.exp 1 / M m ω := by
          rw [← Finset.mul_sum, Finset.sum_softmax Finset.univ_nonempty _, mul_one]
  have hzero :
      Tendsto
        (fun m ↦ ∑ i : Fin (Nseq m),
          (Finset.univ.softmax (fun j : Fin (Nseq m) ↦ -(γseq m * Q (ξ j.1 ω))) i) ^ 2)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hM_top)
      (hbound_ev.mono fun _ h ↦ h.1) (hbound_ev.mono fun _ h ↦ h.2)
  exact ⟨hzero, fun hone ↦ zero_ne_one (tendsto_nhds_unique hzero hone)⟩

end Erratum7

end Papers.arxiv_2304_12248
