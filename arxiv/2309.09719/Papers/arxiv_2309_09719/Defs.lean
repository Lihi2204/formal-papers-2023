module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Shixiang Chen, Jingwei
   Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "FedLALR: Client-Specific Adaptive Learning Rates
   Achieve Linear Speedup for Non-IID Data", arXiv:2309.09719 (v1),
   https://arxiv.org/abs/2309.09719. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# FedLALR Problem Formulation, Euclidean Norms, Smoothness Bridges, and Rollouts

Formalizes the finite-sum federated optimization setup, coordinatewise operations and
`L¹`/`L²`/`L^∞` norm helpers (`sup_apply`, `abs_apply_le_norm_ofLp`, `norm_ofLp_le_iff`,
`norm_ofLp_sq_le_norm_sq`, `norm_sq_le_card_mul_sq`, `norm_toLp_one_eq_sum`,
`norm_sq_le_norm_toLp_one_sq`, `norm_toLp_one_sub_comm`, `norm_toLp_one_sub_le`), Appendix 1.2
vector and expectation lemmas (`norm_sum_sq_le`, `norm_avg_sq_le`, `sum_norm_sub_avg_sq_le`,
`integral_norm_sum_sq_eq`, `norm_hadamard_sq_le_mul_norm_ofLp_sq`, `norm_hadamard_sq_le_mul`,
`norm_hadamard_sq_le_of_abs_le`, `inner_le_add_div`, `norm_add_sq_le`, `norm_add_sq_le_two`,
`norm_sub_sq_le_two`, `inner_eq_half_norm_sq`), `TauCeti.HasLipschitzGrad` gradient bridges,
unbiased sample-gradient bounds (`integral_eval_euclidean`), Remark 2 (`data_heterogeneity_bound`),
deterministic and closed-loop stochastic FedLALR rollouts, and unified adaptive-interval flattened
trajectories for Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, and Dacheng
Tao, *"FedLALR: Client-Specific Adaptive Learning Rates Achieve Linear Speedup for Non-IID Data"*
(`arXiv:2309.09719v1`), under standard Lean axioms.

## Source correspondence

- `3-Localamsgrad.tex:7-99`,
  `6-Appendix-2.tex:4-37, 75-109`: `globalObj`, `hadamard`, `vecSq`, `vecSqrt`, `vecInvSqrt`,
  `constVec`, `MomentumStrategy`, `SecondMomentSync`, `LocalState`, `ServerState`, `localStep`,
  `localRollout`, `serverUpdate`, `roundState`, `localTrace`, `closedLocalRollout`,
  `closedRoundState`, `realizedGrad`.
- `4-Analysis.tex:5-31` (Assumptions 1–4, Remark 2): `toDual_eq_innerSL`,
  `hasLipschitzGrad_gradient_iff`, `hasLipschitzGrad_globalObj`,
  `norm_ofLp_gradient_le_of_unbiased`, `data_heterogeneity_bound`.
- `6-Appendix.tex:154-160, 677-753` (Lemmas 6–11), `6-Appendix-3.tex:73-86`: `cumSteps`,
  `locateAux`, `adapRound`, `adapLocalStep`, `flatX`, `flatG`, `flatM`, `flatV`, `flatVHat`,
  `flatTheta`, `flatXBar`, `flatVHatBar`, `flatThetaBar`, `flatZ`, `sum_Icc_cumSteps_eq`.
-/

public section

namespace Papers.arxiv_2309_09719

open MeasureTheory
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### 1. Coordinatewise Operations and Norms on `EuclideanSpace ℝ (Fin d)` -/

section EuclideanOps
variable {d : ℕ}

@[scoped simp, scoped grind =] theorem sup_apply (u v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (u ⊔ v) j = max (u j) (v j) := rfl
/-- Every coordinate of `x` is bounded in absolute value by the `L^∞` norm `‖x.ofLp‖`. -/
theorem abs_apply_le_norm_ofLp (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : |x j| ≤ ‖x.ofLp‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp j
/-- For `0 ≤ G`, `‖x.ofLp‖ ≤ G` holds iff every coordinate satisfies `|x j| ≤ G`. -/
theorem norm_ofLp_le_iff {x : EuclideanSpace ℝ (Fin d)} {G : ℝ} (hG : 0 ≤ G) :
    ‖x.ofLp‖ ≤ G ↔ ∀ j : Fin d, |x j| ≤ G := by
  simpa only [Real.norm_eq_abs] using pi_norm_le_iff_of_nonneg (x := x.ofLp) hG
/-- Squared `L^∞` norm is bounded above by squared Euclidean `L²` norm. -/
theorem norm_ofLp_sq_le_norm_sq (x : EuclideanSpace ℝ (Fin d)) : ‖x.ofLp‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hle : ‖x.ofLp‖ ≤ ‖x‖ := (norm_ofLp_le_iff (norm_nonneg x)).mpr fun j ↦ by
    have hsq : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ j)
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt hsq
  exact pow_le_pow_left₀ (norm_nonneg x.ofLp) hle 2
/-- Coordinatewise bound `|x j| ≤ G` implies `‖x‖ ^ 2 ≤ d * G ^ 2`. -/
theorem norm_sq_le_card_mul_sq {x : EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hx : ∀ j : Fin d, |x j| ≤ G) : ‖x‖ ^ 2 ≤ (d : ℝ) * G ^ 2 := by
  calc
    ‖x‖ ^ 2 = ∑ j : Fin d, |x j| ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, sq_abs]
    _ ≤ ∑ _j : Fin d, G ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg (x j)) (hx j) 2
    _ = (d : ℝ) * G ^ 2 := by simp
/-- Explicit sum formula for the `L¹` norm `‖WithLp.toLp 1 x.ofLp‖`. -/
theorem norm_toLp_one_eq_sum (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 1 x.ofLp‖ = ∑ j : Fin d, |x j| := by
  rw [PiLp.norm_eq_sum (p := 1) (by simp)]; simp [Real.rpow_one]
/-- Squared Euclidean `L²` norm is bounded above by squared `L¹` norm. -/
theorem norm_sq_le_norm_toLp_one_sq (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 ≤ ‖WithLp.toLp 1 x.ofLp‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, norm_toLp_one_eq_sum,
    Finset.sum_congr rfl fun j _ ↦ (sq_abs (x j)).symm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg (x j)
/-- Symmetry of the `L¹` distance between two Euclidean vectors. -/
theorem norm_toLp_one_sub_comm (a b : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 1 (a - b).ofLp‖ = ‖WithLp.toLp 1 (b - a).ofLp‖ := by
  simp only [norm_toLp_one_eq_sum, PiLp.sub_apply]
  exact Finset.sum_congr rfl fun j _ ↦ abs_sub_comm (a j) (b j)
/-- Triangle inequality for `L¹` differences of Euclidean vectors. -/
theorem norm_toLp_one_sub_le (a b c : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 1 (a - c).ofLp‖ ≤
      ‖WithLp.toLp 1 (a - b).ofLp‖ + ‖WithLp.toLp 1 (b - c).ofLp‖ := by
  simp only [norm_toLp_one_eq_sum, PiLp.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_sub_le (a j) (b j) (c j)

/-- Hadamard (coordinatewise) product on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def hadamard (a b : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ a j * b j)
theorem hadamard_def (a b : EuclideanSpace ℝ (Fin d)) :
    hadamard a b = WithLp.toLp 2 (fun j ↦ a j * b j) := rfl
@[simp, grind =] theorem hadamard_apply (a b : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    hadamard a b j = a j * b j := rfl
/-- Continuity of the Hadamard product on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_hadamard :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ hadamard p.1 p.2) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp <| continuous_pi fun j ↦
    ((EuclideanSpace.proj j).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj j).continuous.comp continuous_snd)
/-- Borel measurability of the Hadamard product on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_hadamard :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ hadamard p.1 p.2) :=
  continuous_hadamard.measurable

/-- Coordinatewise square on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def vecSq (a : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (a j) ^ 2)
theorem vecSq_def (a : EuclideanSpace ℝ (Fin d)) :
    vecSq a = WithLp.toLp 2 (fun j ↦ (a j) ^ 2) := rfl
@[simp, grind =] theorem vecSq_apply (a : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    vecSq a j = (a j) ^ 2 := rfl
/-- Continuity of `vecSq`. -/
theorem continuous_vecSq : Continuous (vecSq (d := d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp <|
    continuous_pi fun j ↦ (EuclideanSpace.proj j).continuous.pow 2
/-- Borel measurability of `vecSq`. -/
theorem measurable_vecSq : Measurable (vecSq (d := d)) := continuous_vecSq.measurable

/-- Coordinatewise square root on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def vecSqrt (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ Real.sqrt (v j))
theorem vecSqrt_def (v : EuclideanSpace ℝ (Fin d)) :
    vecSqrt v = WithLp.toLp 2 (fun j ↦ Real.sqrt (v j)) := rfl
@[simp, grind =] theorem vecSqrt_apply (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    vecSqrt v j = Real.sqrt (v j) := rfl
/-- Continuity of `vecSqrt`. -/
theorem continuous_vecSqrt : Continuous (vecSqrt (d := d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp <|
    continuous_pi fun j ↦ Real.continuous_sqrt.comp (EuclideanSpace.proj j).continuous
/-- Borel measurability of `vecSqrt`. -/
theorem measurable_vecSqrt : Measurable (vecSqrt (d := d)) := continuous_vecSqrt.measurable

/-- Coordinatewise reciprocal square root on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def vecInvSqrt (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ 1 / Real.sqrt (v j))
theorem vecInvSqrt_def (v : EuclideanSpace ℝ (Fin d)) :
    vecInvSqrt v = WithLp.toLp 2 (fun j ↦ 1 / Real.sqrt (v j)) := rfl
@[simp, grind =] theorem vecInvSqrt_apply (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    vecInvSqrt v j = 1 / Real.sqrt (v j) := rfl
/-- Continuity of `vecInvSqrt` on vectors with strictly positive coordinates. -/
theorem continuousOn_vecInvSqrt :
    ContinuousOn (vecInvSqrt (d := d)) {v : EuclideanSpace ℝ (Fin d) | ∀ j, 0 < v j} := by
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn ?_
  refine continuousOn_pi.mpr fun j ↦ continuousOn_const.div
    (Real.continuous_sqrt.comp_continuousOn (EuclideanSpace.proj j).continuous.continuousOn) ?_
  exact fun v hv ↦ (Real.sqrt_pos.mpr (hv j)).ne'
/-- Global Borel measurability of `vecInvSqrt`. -/
theorem measurable_vecInvSqrt : Measurable (vecInvSqrt (d := d)) := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  exact measurable_const.div
    (Real.continuous_sqrt.measurable.comp (EuclideanSpace.proj j).continuous.measurable)
end EuclideanOps

/-- Constant vector with all coordinates equal to `c` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def constVec (d : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ c)
theorem constVec_def (d : ℕ) (c : ℝ) : constVec d c = WithLp.toLp 2 (fun _ ↦ c) := rfl
@[simp, grind =] theorem constVec_apply (d : ℕ) (c : ℝ) (j : Fin d) : constVec d c j = c := rfl
@[simp, grind =] theorem constVec_zero (d : ℕ) : constVec d 0 = 0 := by ext j; simp

/-! ### 2. Appendix 1.2 Basic Vector and Expectation Lemmas

Covers Lemmas 6–11 (`6-Appendix.tex:677-753`)
and the exact finite-sample variance inequality `sum_norm_sub_avg_sq_le`. -/

section VectorLemmas
variable {d N : ℕ}

/-- Squared norm of a finite sum is at most the cardinality times the sum of squared norms. -/
theorem norm_sum_sq_le {ι : Type*} (s : Finset ι) (z : ι → EuclideanSpace ℝ (Fin d)) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  calc
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (∑ i ∈ s, ‖z i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s z) 2
    _ = (∑ i ∈ s, ‖z i‖ * 1) ^ 2 := by simp
    _ ≤ (∑ i ∈ s, ‖z i‖ ^ 2) * (∑ _i ∈ s, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖z i‖) (fun _ ↦ 1)
    _ = (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by simp [mul_comm]
/-- Squared norm of an average of `N` vectors is at most the average of their squared norms. -/
theorem norm_avg_sq_le (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖(1 / (N : ℝ)) • ∑ i : Fin N, z i‖ ^ 2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ‖z i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    have hsum := norm_sum_sq_le (Finset.univ : Finset (Fin N)) z
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    calc
      (1 / (N : ℝ)) ^ 2 * ‖∑ i : Fin N, z i‖ ^ 2
          ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * ∑ i : Fin N, ‖z i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, ‖z i‖ ^ 2 := by field_simp [hNpos.ne']
/-- Sum of squared deviations from the empirical mean is bounded by the sum of squared norms. -/
theorem sum_norm_sub_avg_sq_le (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, ‖z i - (1 / (N : ℝ)) • ∑ i' : Fin N, z i'‖ ^ 2 ≤ ∑ i : Fin N, ‖z i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set zBar : EuclideanSpace ℝ (Fin d) := (1 / (N : ℝ)) • ∑ i' : Fin N, z i'
    have hsum_z : ∑ i : Fin N, z i = (N : ℝ) • zBar := by simp [zBar, smul_smul, hNpos.ne']
    have hexp : ∑ i : Fin N, ‖z i - zBar‖ ^ 2 =
        (∑ i : Fin N, ‖z i‖ ^ 2) - (N : ℝ) * ‖zBar‖ ^ 2 := by
      have hterm : ∀ i : Fin N, ‖z i - zBar‖ ^ 2 = ‖z i‖ ^ 2 - 2 * ⟪z i, zBar⟫ + ‖zBar‖ ^ 2 :=
        fun i ↦ norm_sub_sq_real (z i) zBar
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← sum_inner, hsum_z, real_inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith [mul_nonneg hNpos.le (sq_nonneg ‖zBar‖)]

private theorem integrable_and_integral_finset_sum_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hint_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hint_s, hsum_s⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact ⟨hint_a.add hint_s, by rw [integral_add hint_a hint_s, hsum_s]⟩

/-- Expected squared norm of a sum of pairwise orthogonal random vectors equals the sum of their
expected squared norms. -/
theorem integral_norm_sum_sq_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (z : ι → Ω → EuclideanSpace ℝ (Fin d))
    (hint : ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω ↦ ⟪z a ω, z b ω⟫) μ)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (∫ ω, ⟪z a ω, z b ω⟫ ∂μ) = 0) :
    (∫ ω, ‖∑ i ∈ s, z i ω‖ ^ 2 ∂μ) = ∑ i ∈ s, ∫ ω, ‖z i ω‖ ^ 2 ∂μ := by
  classical
  have hpt : ∀ ω : Ω, ‖∑ i ∈ s, z i ω‖ ^ 2 = ∑ a ∈ s, ∑ b ∈ s, ⟪z a ω, z b ω⟫ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun a _ ↦ inner_sum s (fun b ↦ z b ω) (z a ω)
  simp_rw [hpt]
  rw [(integrable_and_integral_finset_sum_real μ s _ fun a ha ↦
    (integrable_and_integral_finset_sum_real μ s _ fun b hb ↦ hint a ha b hb).1).2]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [(integrable_and_integral_finset_sum_real μ s _ fun b hb ↦ hint a ha b hb).2]
  rw [Finset.sum_eq_single a]
  · simp_rw [real_inner_self_eq_norm_sq]
  · exact fun b hb hba ↦ horth a ha b hb hba.symm
  · exact fun ha' ↦ (ha' ha).elim
/-- Squared Euclidean norm of `hadamard x y` is bounded by `‖x‖ ^ 2 * ‖y.ofLp‖ ^ 2`. -/
theorem norm_hadamard_sq_le_mul_norm_ofLp_sq (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard x y‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y.ofLp‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, hadamard_apply, mul_pow, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg (x j))
  rw [← sq_abs (y j)]; exact pow_le_pow_left₀ (abs_nonneg (y j)) (abs_apply_le_norm_ofLp y j) 2
/-- Squared Euclidean norm of `hadamard x y` is bounded by `‖x‖ ^ 2 * ‖y‖ ^ 2`. -/
theorem norm_hadamard_sq_le_mul (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard x y‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
  (norm_hadamard_sq_le_mul_norm_ofLp_sq x y).trans
    (mul_le_mul_of_nonneg_left (norm_ofLp_sq_le_norm_sq y) (sq_nonneg ‖x‖))
/-- Coordinatewise bound `|y j| ≤ B` with `0 ≤ B` implies `‖hadamard x y‖ ^ 2 ≤ B ^ 2 * ‖x‖ ^ 2`. -/
theorem norm_hadamard_sq_le_of_abs_le (x y : EuclideanSpace ℝ (Fin d)) {B : ℝ}
    (hB : 0 ≤ B) (hy : ∀ j : Fin d, |y j| ≤ B) : ‖hadamard x y‖ ^ 2 ≤ B ^ 2 * ‖x‖ ^ 2 := by
  have h1 := norm_hadamard_sq_le_mul_norm_ofLp_sq x y
  have h2 := pow_le_pow_left₀ (norm_nonneg y.ofLp) ((norm_ofLp_le_iff hB).mpr hy) 2
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖x‖)]
/-- Young inequality for the Euclidean inner product with nonzero parameter `lam`. -/
theorem inner_le_add_div (a b : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : lam ≠ 0) :
    ⟪a, b⟫ ≤ (lam ^ 2 / 2) * ‖a‖ ^ 2 + (1 / (2 * lam ^ 2)) * ‖b‖ ^ 2 := by
  have h0 : 0 ≤ ‖lam • a - (1 / lam) • b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h0
  have hcancel : lam * ((1 / lam) * ⟪a, b⟫) = ⟪a, b⟫ := by field_simp [hlam]
  have hpow : (1 / lam) ^ 2 * ‖b‖ ^ 2 = 2 * ((1 / (2 * lam ^ 2)) * ‖b‖ ^ 2) := by ring
  rw [hcancel, hpow] at h0; linarith
/-- Weighted squared-norm inequality `(1 + mu) ‖a‖ ^ 2 + (1 + 1 / mu) ‖b‖ ^ 2` for `0 < mu`. -/
theorem norm_add_sq_le (a b : EuclideanSpace ℝ (Fin d)) {mu : ℝ} (hmu : 0 < mu) :
    ‖a + b‖ ^ 2 ≤ (1 + mu) * ‖a‖ ^ 2 + (1 + 1 / mu) * ‖b‖ ^ 2 := by
  have hexp := norm_add_sq_real a b
  have hin := inner_le_add_div a b (Real.sqrt_pos.mpr hmu).ne'
  rw [Real.sq_sqrt hmu.le] at hin
  have hdiv : (1 / (2 * mu)) * ‖b‖ ^ 2 = (1 / mu) * ‖b‖ ^ 2 / 2 := by ring
  linarith
/-- Squared Euclidean norm of `a + b` is at most `2 ‖a‖ ^ 2 + 2 ‖b‖ ^ 2`. -/
theorem norm_add_sq_le_two (a b : EuclideanSpace ℝ (Fin d)) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by linarith [norm_add_sq_le a b zero_lt_one]
/-- Squared Euclidean norm of `a - b` is at most `2 ‖a‖ ^ 2 + 2 ‖b‖ ^ 2`. -/
theorem norm_sub_sq_le_two (a b : EuclideanSpace ℝ (Fin d)) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa [sub_eq_add_neg] using norm_add_sq_le_two a (-b)
/-- Polarization identity expressing `⟪a, b⟫` in terms of squared Euclidean norms. -/
theorem inner_eq_half_norm_sq (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪a, b⟫ = (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2) := by
  linarith [norm_sub_sq_real a b]
end VectorLemmas

/-! ### 3. Federated Objective, `TauCeti.HasLipschitzGrad` Bridge, Unbiased Bound & Remark 2

Connects `TauCeti.HasLipschitzGrad` with Mathlib's `∇` (`gradient`), proves smoothness of the
finite-sum global objective, establishes boundedness of unbiased stochastic-gradient expectations,
and proves Remark 2 (`4-Analysis.tex:23-31`). -/

section SmoothnessAndBounds
variable {d N : ℕ}

/-- Empirical finite-sum federated objective `(1 / N) ∑ i, f i x` across `N` clients. -/
@[expose] noncomputable def globalObj (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, f i x
theorem globalObj_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    globalObj f x = (1 / (N : ℝ)) * ∑ i : Fin N, f i x := rfl
/-- Identification of `InnerProductSpace.toDual` with `innerSL ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
theorem toDual_eq_innerSL (g : EuclideanSpace ℝ (Fin d)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g = innerSL ℝ g := by ext v; rfl
/-- Characterization of `TauCeti.HasLipschitzGrad L h (∇ h)` via `Differentiable` and `∇ h`. -/
theorem hasLipschitzGrad_gradient_iff {L : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    TauCeti.HasLipschitzGrad L h (∇ h) ↔
      0 ≤ L ∧ Differentiable ℝ h ∧ ∀ x y, ‖∇ h x - ∇ h y‖ ≤ L * ‖x - y‖ := by
  refine ⟨fun hs ↦ ⟨hs.nonneg, fun x ↦ (hs.hasFDerivAt x).differentiableAt, hs.lipschitz⟩, ?_⟩
  rintro ⟨hL, hdiff, hlip⟩
  refine ⟨hL, fun x ↦ ?_, hlip⟩
  rw [← toDual_eq_innerSL]; exact (hdiff x).hasGradientAt.hasFDerivAt
/-- Gradient of the federated objective `globalObj f` as the client-averaged gradient. -/
theorem gradient_globalObj {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i, Differentiable ℝ (f i)) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (globalObj f) x = (1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) x := by
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin N))) (A := fun i y ↦ f i y)
    fun i _ ↦ (hdiff i x).hasGradientAt.hasFDerivAt
  have hsum' : HasFDerivAt (fun y ↦ ∑ i : Fin N, f i y)
      (∑ i : Fin N, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ (f i) x)) x :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)
  have hgrad : HasGradientAt (globalObj f) ((1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]; exact hsum'.const_smul (1 / (N : ℝ))
  exact hgrad.gradient
/-- If each client objective `f i` has `L`-Lipschitz gradient (`0 < N`), so does `globalObj f`. -/
theorem hasLipschitzGrad_globalObj (hN : 0 < N) {L : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i))) :
    TauCeti.HasLipschitzGrad L (globalObj f) (∇ (globalObj f)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff : ∀ i : Fin N, Differentiable ℝ (f i) :=
    fun i ↦ (hasLipschitzGrad_gradient_iff.mp (hs i)).2.1
  rw [hasLipschitzGrad_gradient_iff]
  refine ⟨(hs ⟨0, hN⟩).nonneg,
    fun x ↦ (DifferentiableAt.fun_sum fun i _ ↦ hdiff i x).const_smul (1 / (N : ℝ)), fun x y ↦ ?_⟩
  rw [gradient_globalObj hdiff x, gradient_globalObj hdiff y, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (1 / (N : ℝ)) * ‖∑ i : Fin N, (∇ (f i) x - ∇ (f i) y)‖
        ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ‖∇ (f i) x - ∇ (f i) y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (L * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hs i).lipschitz x y) (by positivity)
    _ = L * ‖x - y‖ := by simp [hNpos.ne']
/-- Measurable maps with bounded `L^∞` norm on finite measure spaces are Bochner integrable. -/
theorem integrable_of_measurable_of_norm_ofLp_le {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsFiniteMeasure ν] {g : Ξ → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
    (hG : 0 ≤ G_inf) (hg_meas : Measurable g) (hg_bound : ∀ s, ‖(g s).ofLp‖ ≤ G_inf) :
    Integrable g ν := by
  refine Integrable.of_bound hg_meas.aestronglyMeasurable (Real.sqrt d * G_inf)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hsq : ‖g s‖ ^ 2 ≤ (Real.sqrt d * G_inf) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact norm_sq_le_card_mul_sq ((norm_ofLp_le_iff hG).mp (hg_bound s))
  rw [← Real.sqrt_sq (norm_nonneg (g s)), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hG)]
  exact Real.sqrt_le_sqrt hsq
/-- Coordinate evaluation commutes with Bochner integration in `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_eval_euclidean {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {g : Ξ → EuclideanSpace ℝ (Fin d)} (hg : Integrable g ν) (j : Fin d) :
    (∫ s, g s ∂ν) j = ∫ s, g s j ∂ν :=
  ((EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integral_comp_comm hg).symm
/-- Unbiased sample-gradient estimator bounded in `L^∞` by `G_inf` implies `‖v.ofLp‖ ≤ G_inf`. -/
theorem norm_ofLp_gradient_le_of_unbiased {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {g : Ξ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {G_inf : ℝ} (hG : 0 ≤ G_inf) (hg_meas : Measurable g)
    (hg_bound : ∀ s, ‖(g s).ofLp‖ ≤ G_inf) (hunb : (∫ s, g s ∂ν) = v) : ‖v.ofLp‖ ≤ G_inf := by
  have hint : Integrable g ν := integrable_of_measurable_of_norm_ofLp_le hG hg_meas hg_bound
  refine (norm_ofLp_le_iff hG).mpr fun j ↦ ?_
  rw [← hunb, integral_eval_euclidean hint j]
  have hint_j : Integrable (fun s ↦ g s j) ν :=
    (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp hint
  calc
    |∫ s, g s j ∂ν| ≤ ∫ s, |g s j| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ g s j)
    _ ≤ ∫ _s, G_inf ∂ν :=
      integral_mono hint_j.abs (integrable_const G_inf)
        fun s ↦ (norm_ofLp_le_iff hG).mp (hg_bound s) j
    _ = G_inf := by simp
/-- Uniform `L^∞` boundedness of local gradients implies `L^∞` boundedness of `∇ (globalObj f)`. -/
theorem norm_ofLp_globalObj_gradient_le (hN : 0 < N) {G_inf : ℝ} (hG : 0 ≤ G_inf)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hdiff : ∀ i, Differentiable ℝ (f i))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)), ‖(∇ (f i) x).ofLp‖ ≤ G_inf)
    (x : EuclideanSpace ℝ (Fin d)) : ‖(∇ (globalObj f) x).ofLp‖ ≤ G_inf := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (norm_ofLp_le_iff hG).mpr fun j ↦ ?_
  have hj : (∇ (globalObj f) x) j = (1 / (N : ℝ)) * ∑ i : Fin N, ∇ (f i) x j := by
    rw [gradient_globalObj hdiff x, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply]
  rw [hj, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
  have hsum : |∑ i : Fin N, ∇ (f i) x j| ≤ ∑ _i : Fin N, G_inf :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (norm_ofLp_le_iff hG).mp (hbound i x) j)
  calc
    (1 / (N : ℝ)) * |∑ i : Fin N, ∇ (f i) x j| ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, G_inf :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = G_inf := by simp [hNpos.ne']
/-- Local `L^∞` gradient bound `G_inf` implies global-to-local heterogeneity `4 * d * G_inf ^ 2`. -/
theorem data_heterogeneity_bound (hN : 0 < N) {G_inf : ℝ} (hG : 0 ≤ G_inf)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hdiff : ∀ i, Differentiable ℝ (f i))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)), ‖(∇ (f i) x).ofLp‖ ≤ G_inf)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ (globalObj f) x - ∇ (f i) x‖ ^ 2 ≤
      2 * ‖∇ (globalObj f) x‖ ^ 2 + 2 * ‖∇ (f i) x‖ ^ 2 ∧
    2 * ‖∇ (globalObj f) x‖ ^ 2 + 2 * ‖∇ (f i) x‖ ^ 2 ≤ 4 * (d : ℝ) * G_inf ^ 2 := by
  refine ⟨norm_sub_sq_le_two (∇ (globalObj f) x) (∇ (f i) x), ?_⟩
  have hglob := norm_sq_le_card_mul_sq
    ((norm_ofLp_le_iff hG).mp (norm_ofLp_globalObj_gradient_le hN hG hdiff hbound x))
  have hloc := norm_sq_le_card_mul_sq ((norm_ofLp_le_iff hG).mp (hbound i x))
  linarith
end SmoothnessAndBounds

/-! ### 4. FedLALR Rollouts and Unified Adaptive-Interval Flattened Trajectories

Formalizes Algorithms 1, 2, and 3 (`3-Localamsgrad.tex:25-99`, `6-Appendix-2.tex:4-37, 75-109`),
both deterministic gradient-stream rollouts and closed-loop sample-path stochastic rollouts, and
the flattened global step indexing for general adaptive schedules `K : ℕ → ℕ`. -/

/-- First-order momentum synchronization strategy at the beginning of each communication round. -/
inductive MomentumStrategy where
  /-- Initialize local first-order momentum from the server-averaged momentum. -/
  | syncAverage
  /-- Reset local first-order momentum to zero at the start of each communication round. -/
  | restartZero
  deriving DecidableEq, Repr

/-- Second-order momentum aggregation rule on the central server. -/
inductive SecondMomentSync where
  /-- Aggregate client second-order momenta by arithmetic averaging across clients. -/
  | average
  /-- Aggregate client second-order momenta by coordinatewise maximization across clients. -/
  | maximize
  deriving DecidableEq, Repr

/-- Client local optimizer state `(x, m, v, vHat)` on `EuclideanSpace ℝ (Fin d)`. -/
@[ext] structure LocalState (d : ℕ) where
  /-- Local model parameter vector. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Local first-order momentum vector. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Local raw exponential-moving-average second-order momentum vector. -/
  v : EuclideanSpace ℝ (Fin d)
  /-- Local nondecreasing second-order momentum vector. -/
  vHat : EuclideanSpace ℝ (Fin d)

/-- Synchronized server optimizer state `(x, m, vHat)` at the start of a communication round. -/
@[ext] structure ServerState (d : ℕ) where
  /-- Global model parameter vector. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Synchronized global first-order momentum vector. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Synchronized global second-order momentum vector. -/
  vHat : EuclideanSpace ℝ (Fin d)

section StepPrimitives
variable {d N : ℕ}

/-- Initial server state with model `x0`, zero momentum, and `vHat` initialized to `ε ^ 2`. -/
@[expose] def initServerState (x0 : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ServerState d :=
  { x := x0, m := 0, vHat := constVec d (ε ^ 2) }
theorem initServerState_def (x0 : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    initServerState x0 ε = { x := x0, m := 0, vHat := constVec d (ε ^ 2) } := rfl
@[simp, grind =] theorem initServerState_x (x0 : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    (initServerState x0 ε).x = x0 := rfl
@[simp, grind =] theorem initServerState_m (x0 : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    (initServerState x0 ε).m = 0 := rfl
@[simp, grind =] theorem initServerState_vHat (x0 : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    (initServerState x0 ε).vHat = constVec d (ε ^ 2) := rfl

/-- Client initialization from the broadcast server state `srv` under momentum strategy `mom`. -/
@[expose] def initLocalState (mom : MomentumStrategy) (srv : ServerState d) : LocalState d :=
  { x := srv.x, m := match mom with | .syncAverage => srv.m | .restartZero => 0
    v := srv.vHat, vHat := srv.vHat }
theorem initLocalState_def (mom : MomentumStrategy) (srv : ServerState d) :
    initLocalState mom srv =
      { x := srv.x, m := match mom with | .syncAverage => srv.m | .restartZero => 0
        v := srv.vHat, vHat := srv.vHat } := rfl
@[simp, grind =] theorem initLocalState_x (mom : MomentumStrategy) (srv : ServerState d) :
    (initLocalState mom srv).x = srv.x := rfl
@[simp, grind =] theorem initLocalState_m (mom : MomentumStrategy) (srv : ServerState d) :
    (initLocalState mom srv).m = match mom with | .syncAverage => srv.m | .restartZero => 0 := rfl
@[simp, grind =] theorem initLocalState_v (mom : MomentumStrategy) (srv : ServerState d) :
    (initLocalState mom srv).v = srv.vHat := rfl
@[simp, grind =] theorem initLocalState_vHat (mom : MomentumStrategy) (srv : ServerState d) :
    (initLocalState mom srv).vHat = srv.vHat := rfl

section LocalStepAPI
variable (α β₁ β₂ : ℝ) (st : LocalState d) (g : EuclideanSpace ℝ (Fin d))
/-- Single local adaptive update step on a client given gradient `g`. -/
@[expose] noncomputable def localStep : LocalState d :=
  let mNew := β₁ • st.m + (1 - β₁) • g
  let vNew := β₂ • st.v + (1 - β₂) • vecSq g
  let vHatNew := st.vHat ⊔ vNew
  { x := st.x - α • hadamard mNew (vecInvSqrt vHatNew), m := mNew, v := vNew, vHat := vHatNew }
theorem localStep_def : localStep α β₁ β₂ st g =
    let mNew := β₁ • st.m + (1 - β₁) • g
    let vNew := β₂ • st.v + (1 - β₂) • vecSq g
    let vHatNew := st.vHat ⊔ vNew
    { x := st.x - α • hadamard mNew (vecInvSqrt vHatNew)
      m := mNew, v := vNew, vHat := vHatNew } := rfl
@[simp, grind =] theorem localStep_m : (localStep α β₁ β₂ st g).m = β₁ • st.m + (1 - β₁) • g := rfl
@[simp, grind =] theorem localStep_v :
    (localStep α β₁ β₂ st g).v = β₂ • st.v + (1 - β₂) • vecSq g := rfl
@[simp, grind =] theorem localStep_vHat :
    (localStep α β₁ β₂ st g).vHat = st.vHat ⊔ (β₂ • st.v + (1 - β₂) • vecSq g) := rfl
@[simp, grind =] theorem localStep_x :
    (localStep α β₁ β₂ st g).x =
      st.x - α • hadamard (localStep α β₁ β₂ st g).m (vecInvSqrt (localStep α β₁ β₂ st g).vHat) :=
  rfl
end LocalStepAPI

section MeasurableLocalStep
variable {Ω : Type*} [MeasurableSpace Ω] (α β₁ β₂ : ℝ)
  {st : Ω → LocalState d} {g : Ω → EuclideanSpace ℝ (Fin d)}
/-- Borel measurability of the `m` component of `localStep`. -/
theorem measurable_localStep_m (hm : Measurable fun ω ↦ (st ω).m) (hg : Measurable g) :
    Measurable fun ω ↦ (localStep α β₁ β₂ (st ω) (g ω)).m :=
  (hm.const_smul β₁).add (hg.const_smul (1 - β₁))
/-- Borel measurability of the `v` component of `localStep`. -/
theorem measurable_localStep_v (hv : Measurable fun ω ↦ (st ω).v) (hg : Measurable g) :
    Measurable fun ω ↦ (localStep α β₁ β₂ (st ω) (g ω)).v :=
  (hv.const_smul β₂).add ((measurable_vecSq.comp hg).const_smul (1 - β₂))
/-- Borel measurability of the `vHat` component of `localStep`. -/
theorem measurable_localStep_vHat (hv : Measurable fun ω ↦ (st ω).v)
    (hvHat : Measurable fun ω ↦ (st ω).vHat) (hg : Measurable g) :
    Measurable fun ω ↦ (localStep α β₁ β₂ (st ω) (g ω)).vHat := by
  have hvNew := measurable_localStep_v α β₁ β₂ hv hg
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  exact ((EuclideanSpace.proj j).continuous.measurable.comp hvHat).max
    ((EuclideanSpace.proj j).continuous.measurable.comp hvNew)
/-- Borel measurability of the `x` component of `localStep`. -/
theorem measurable_localStep_x (hx : Measurable fun ω ↦ (st ω).x)
    (hm : Measurable fun ω ↦ (st ω).m) (hv : Measurable fun ω ↦ (st ω).v)
    (hvHat : Measurable fun ω ↦ (st ω).vHat) (hg : Measurable g) :
    Measurable fun ω ↦ (localStep α β₁ β₂ (st ω) (g ω)).x :=
  hx.sub ((measurable_hadamard.comp ((measurable_localStep_m α β₁ β₂ hm hg).prodMk
    (measurable_vecInvSqrt.comp (measurable_localStep_vHat α β₁ β₂ hv hvHat hg)))).const_smul α)
end MeasurableLocalStep

/-- Local trajectory on a single client over `k` local steps given gradient sequence `gClient`. -/
@[expose] noncomputable def localRollout (mom : MomentumStrategy) (α β₁ β₂ : ℝ)
    (srv : ServerState d) (gClient : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → LocalState d
  | 0 => initLocalState mom srv
  | k + 1 => localStep α β₁ β₂ (localRollout mom α β₁ β₂ srv gClient k) (gClient (k + 1))
@[simp, grind =] theorem localRollout_zero (mom : MomentumStrategy) (α β₁ β₂ : ℝ)
    (srv : ServerState d) (gClient : ℕ → EuclideanSpace ℝ (Fin d)) :
    localRollout mom α β₁ β₂ srv gClient 0 = initLocalState mom srv := rfl
@[simp, grind =] theorem localRollout_succ (mom : MomentumStrategy) (α β₁ β₂ : ℝ)
    (srv : ServerState d) (gClient : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    localRollout mom α β₁ β₂ srv gClient (k + 1) =
      localStep α β₁ β₂ (localRollout mom α β₁ β₂ srv gClient k) (gClient (k + 1)) := rfl

/-- Coordinatewise maximum across `N` client vectors, returning `fallback` when `N = 0`. -/
@[expose] def clientVecMax (fallback : EuclideanSpace ℝ (Fin d))
    (vecs : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if hN : 0 < N then
    WithLp.toLp 2 (fun j ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (fun i ↦ vecs i j))
  else fallback
theorem clientVecMax_def (fallback : EuclideanSpace ℝ (Fin d))
    (vecs : Fin N → EuclideanSpace ℝ (Fin d)) :
    clientVecMax fallback vecs =
      if hN : 0 < N then
        WithLp.toLp 2 (fun j ↦
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
            (fun i ↦ vecs i j))
      else fallback := rfl
/-- For `0 < N`, coordinate `j` of `clientVecMax fallback vecs` is the supremum over clients. -/
theorem clientVecMax_apply_of_pos (hN : 0 < N) (fallback : EuclideanSpace ℝ (Fin d))
    (vecs : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    clientVecMax fallback vecs j =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (fun i ↦ vecs i j) := by rw [clientVecMax_def]; split_ifs; rfl
/-- Every client coordinate `vecs i j` is bounded above by `clientVecMax fallback vecs j`. -/
theorem le_clientVecMax_apply (fallback : EuclideanSpace ℝ (Fin d))
    (vecs : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (j : Fin d) :
    vecs i j ≤ clientVecMax fallback vecs j := by
  rw [clientVecMax_apply_of_pos i.pos]
  exact Finset.le_sup' (fun i' : Fin N ↦ vecs i' j) (Finset.mem_univ i)
/-- Upper-bound characterization for `clientVecMax` when `0 < N`. -/
theorem clientVecMax_apply_le_iff (hN : 0 < N) {fallback : EuclideanSpace ℝ (Fin d)}
    {vecs : Fin N → EuclideanSpace ℝ (Fin d)} {j : Fin d} {B : ℝ} :
    clientVecMax fallback vecs j ≤ B ↔ ∀ i : Fin N, vecs i j ≤ B := by
  rw [clientVecMax_apply_of_pos hN]
  exact ⟨fun h i ↦ (Finset.le_sup' (fun i' : Fin N ↦ vecs i' j) (Finset.mem_univ i)).trans h,
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩
/-- For `0 < N`, some client attains `clientVecMax fallback vecs j`. -/
theorem exists_clientVecMax_apply_eq (hN : 0 < N) (fallback : EuclideanSpace ℝ (Fin d))
    (vecs : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∃ i : Fin N, clientVecMax fallback vecs j = vecs i j := by
  rw [clientVecMax_apply_of_pos hN]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (fun i' : Fin N ↦ vecs i' j)
  exact ⟨i, hi⟩
/-- Borel measurability of `clientVecMax` across measurable client vector families. -/
theorem measurable_clientVecMax {Ω : Type*} [MeasurableSpace Ω]
    {fallback : Ω → EuclideanSpace ℝ (Fin d)} {vecs : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hfb : Measurable fallback) (hvecs : ∀ i, Measurable (vecs i)) :
    Measurable fun ω ↦ clientVecMax (fallback ω) (fun i ↦ vecs i ω) := by
  by_cases hN : 0 < N
  · have h_eq : (fun ω ↦ clientVecMax (fallback ω) (fun i ↦ vecs i ω)) =
        fun ω ↦ WithLp.toLp 2 (fun j ↦
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
            (fun i ↦ vecs i ω j)) := by
      ext ω j; exact clientVecMax_apply_of_pos hN (fallback ω) (fun i ↦ vecs i ω) j
    rw [h_eq]
    refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
    have hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
    have hm : Measurable (Finset.univ.sup' hne fun i ω ↦ vecs i ω j) :=
      Finset.measurable_sup' hne fun i _ ↦
        (EuclideanSpace.proj j).continuous.measurable.comp (hvecs i)
    have hfun : (fun ω ↦ Finset.univ.sup' hne fun i ↦ vecs i ω j) =
        Finset.univ.sup' hne fun i ω ↦ vecs i ω j := by ext ω; simp [Finset.sup'_apply]
    rwa [hfun]
  · have h_eq : (fun ω ↦ clientVecMax (fallback ω) (fun i ↦ vecs i ω)) = fallback := by
      ext ω j; rw [clientVecMax_def]; split_ifs; rfl
    rwa [h_eq]

section ServerUpdateAPI
variable (mom : MomentumStrategy) (sync : SecondMomentSync)
  (prev : ServerState d) (clients : Fin N → LocalState d)
/-- Central server synchronization step combining client states after a communication round. -/
@[expose] noncomputable def serverUpdate : ServerState d where
  x := (1 / (N : ℝ)) • ∑ i : Fin N, (clients i).x
  m := match mom with
    | .syncAverage => (1 / (N : ℝ)) • ∑ i : Fin N, (clients i).m | .restartZero => 0
  vHat := match sync with
    | .average => (1 / (N : ℝ)) • ∑ i : Fin N, (clients i).vHat
    | .maximize => clientVecMax prev.vHat (fun i ↦ (clients i).vHat)
theorem serverUpdate_def : serverUpdate mom sync prev clients =
    { x := (1 / (N : ℝ)) • ∑ i : Fin N, (clients i).x
      m := match mom with
        | .syncAverage => (1 / (N : ℝ)) • ∑ i : Fin N, (clients i).m | .restartZero => 0
      vHat := match sync with
        | .average => (1 / (N : ℝ)) • ∑ i : Fin N, (clients i).vHat
        | .maximize => clientVecMax prev.vHat (fun i ↦ (clients i).vHat) } := rfl
@[simp, grind =] theorem serverUpdate_x :
    (serverUpdate mom sync prev clients).x = (1 / (N : ℝ)) • ∑ i : Fin N, (clients i).x := rfl
@[simp, grind =] theorem serverUpdate_m : (serverUpdate mom sync prev clients).m =
    match mom with
    | .syncAverage => (1 / (N : ℝ)) • ∑ i : Fin N, (clients i).m | .restartZero => 0 := rfl
@[simp, grind =] theorem serverUpdate_vHat : (serverUpdate mom sync prev clients).vHat =
    match sync with
    | .average => (1 / (N : ℝ)) • ∑ i : Fin N, (clients i).vHat
    | .maximize => clientVecMax prev.vHat (fun i ↦ (clients i).vHat) := rfl
end ServerUpdateAPI
end StepPrimitives

section Rollouts
variable {d N : ℕ} {Ξ : Type*} (mom : MomentumStrategy) (sync : SecondMomentSync)
  (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K : ℕ → ℕ)
  (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))

/-- Deterministic server state at the start of communication round `t` given gradient stream `g`. -/
@[expose] noncomputable def roundState : ℕ → ServerState d
  | 0 => initServerState x0 ε
  | t + 1 =>
    let srv := roundState t
    serverUpdate mom sync srv (fun i ↦ localRollout mom α β₁ β₂ srv (fun k ↦ g t k i) (K t))
@[simp, grind =] theorem roundState_zero :
    roundState mom sync x0 α β₁ β₂ ε K g 0 = initServerState x0 ε := rfl
@[simp, grind =] theorem roundState_succ (t : ℕ) :
    roundState mom sync x0 α β₁ β₂ ε K g (t + 1) =
      serverUpdate mom sync (roundState mom sync x0 α β₁ β₂ ε K g t)
        (fun i ↦ localRollout mom α β₁ β₂ (roundState mom sync x0 α β₁ β₂ ε K g t)
          (fun k ↦ g t k i) (K t)) := rfl
/-- Local optimizer state of client `i` after `k` local steps in communication round `t`. -/
@[expose] noncomputable def localTrace (t k : ℕ) (i : Fin N) : LocalState d :=
  localRollout mom α β₁ β₂ (roundState mom sync x0 α β₁ β₂ ε K g t) (fun κ ↦ g t κ i) k
theorem localTrace_def (t k : ℕ) (i : Fin N) :
    localTrace mom sync x0 α β₁ β₂ ε K g t k i =
      localRollout mom α β₁ β₂ (roundState mom sync x0 α β₁ β₂ ε K g t) (fun κ ↦ g t κ i) k := rfl
/-- Local parameter vector of client `i` at round `t` and local step `k` (`1 ≤ k ≤ K t + 1`). -/
@[expose] noncomputable def localX (t k : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (localTrace mom sync x0 α β₁ β₂ ε K g t (k - 1) i).x
theorem localX_def (t k : ℕ) (i : Fin N) :
    localX mom sync x0 α β₁ β₂ ε K g t k i =
      (localTrace mom sync x0 α β₁ β₂ ε K g t (k - 1) i).x := rfl
/-- Client-averaged local parameter vector at communication round `t` and local step `k`. -/
@[expose] noncomputable def barLocalX (t k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, localX mom sync x0 α β₁ β₂ ε K g t k i
theorem barLocalX_def (t k : ℕ) :
    barLocalX mom sync x0 α β₁ β₂ ε K g t k =
      (1 / (N : ℝ)) • ∑ i : Fin N, localX mom sync x0 α β₁ β₂ ε K g t k i := rfl
/-- Local first-order momentum vector of client `i` at round `t` and local step `k`. -/
@[expose] noncomputable def localM (t k : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (localTrace mom sync x0 α β₁ β₂ ε K g t k i).m
theorem localM_def (t k : ℕ) (i : Fin N) :
    localM mom sync x0 α β₁ β₂ ε K g t k i = (localTrace mom sync x0 α β₁ β₂ ε K g t k i).m := rfl
/-- Local raw second-order momentum vector of client `i` at round `t` and local step `k`. -/
@[expose] noncomputable def localV (t k : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (localTrace mom sync x0 α β₁ β₂ ε K g t k i).v
theorem localV_def (t k : ℕ) (i : Fin N) :
    localV mom sync x0 α β₁ β₂ ε K g t k i = (localTrace mom sync x0 α β₁ β₂ ε K g t k i).v := rfl
/-- Local nondecreasing second-order momentum vector of client `i` at round `t` and step `k`. -/
@[expose] noncomputable def localVHat (t k : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (localTrace mom sync x0 α β₁ β₂ ε K g t k i).vHat
theorem localVHat_def (t k : ℕ) (i : Fin N) :
    localVHat mom sync x0 α β₁ β₂ ε K g t k i =
      (localTrace mom sync x0 α β₁ β₂ ε K g t k i).vHat := rfl
/-- Local coordinatewise adaptive step-size vector `vecInvSqrt (localVHat ...)` of client `i`. -/
@[expose] noncomputable def localEta (t k : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  vecInvSqrt (localVHat mom sync x0 α β₁ β₂ ε K g t k i)
theorem localEta_def (t k : ℕ) (i : Fin N) :
    localEta mom sync x0 α β₁ β₂ ε K g t k i =
      vecInvSqrt (localVHat mom sync x0 α β₁ β₂ ε K g t k i) := rfl

section ClosedClientRollout
variable (srv : ServerState d)
  (gradClient : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)) (ξClient : ℕ → Ξ)
/-- Closed-loop local rollout on a single client driven by `gradClient` and `ξClient`. -/
@[expose] noncomputable def closedLocalRollout : ℕ → LocalState d
  | 0 => initLocalState mom srv
  | k + 1 =>
    let st := closedLocalRollout k
    localStep α β₁ β₂ st (gradClient st.x (ξClient (k + 1)))
@[simp, grind =] theorem closedLocalRollout_zero :
    closedLocalRollout mom α β₁ β₂ srv gradClient ξClient 0 = initLocalState mom srv := rfl
@[simp, grind =] theorem closedLocalRollout_succ (k : ℕ) :
    closedLocalRollout mom α β₁ β₂ srv gradClient ξClient (k + 1) =
      localStep α β₁ β₂ (closedLocalRollout mom α β₁ β₂ srv gradClient ξClient k)
        (gradClient (closedLocalRollout mom α β₁ β₂ srv gradClient ξClient k).x
          (ξClient (k + 1))) := rfl
private theorem closedLocalRollout_eq_localRollout_aux
    (gClient : ℕ → EuclideanSpace ℝ (Fin d))
    (hg : ∀ κ, 1 ≤ κ →
      gClient κ =
        gradClient (closedLocalRollout mom α β₁ β₂ srv gradClient ξClient (κ - 1)).x (ξClient κ))
    (k : ℕ) :
    closedLocalRollout mom α β₁ β₂ srv gradClient ξClient k =
      localRollout mom α β₁ β₂ srv gClient k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [closedLocalRollout_succ, localRollout_succ, hg (k + 1) (Nat.succ_pos k),
      Nat.add_sub_cancel, ih]
end ClosedClientRollout

section ClosedServerRollouts
variable (gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (ξPath : ℕ → ℕ → Fin N → Ξ)

/-- Closed-loop server rollout across communication rounds driven by sample path `ξPath`. -/
@[expose] noncomputable def closedRoundState : ℕ → ServerState d
  | 0 => initServerState x0 ε
  | t + 1 =>
    let srv := closedRoundState t
    serverUpdate mom sync srv
      (fun i ↦ closedLocalRollout mom α β₁ β₂ srv (gradSample i) (fun k ↦ ξPath t k i) (K t))
@[simp, grind =] theorem closedRoundState_zero :
    closedRoundState mom sync x0 α β₁ β₂ ε K gradSample ξPath 0 = initServerState x0 ε := rfl
@[simp, grind =] theorem closedRoundState_succ (t : ℕ) :
    closedRoundState mom sync x0 α β₁ β₂ ε K gradSample ξPath (t + 1) =
      serverUpdate mom sync (closedRoundState mom sync x0 α β₁ β₂ ε K gradSample ξPath t)
        (fun i ↦ closedLocalRollout mom α β₁ β₂
          (closedRoundState mom sync x0 α β₁ β₂ ε K gradSample ξPath t)
          (gradSample i) (fun k ↦ ξPath t k i) (K t)) := rfl

/-- Realized stochastic gradient stream evaluated along the closed-loop trajectory of `ξPath`. -/
@[expose] noncomputable def realizedGrad (t k : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  gradSample i
    (closedLocalRollout mom α β₁ β₂
      (closedRoundState mom sync x0 α β₁ β₂ ε K gradSample ξPath t)
      (gradSample i) (fun κ ↦ ξPath t κ i) (k - 1)).x
    (ξPath t k i)
theorem realizedGrad_def (t k : ℕ) (i : Fin N) :
    realizedGrad mom sync x0 α β₁ β₂ ε K gradSample ξPath t k i =
      gradSample i
        (closedLocalRollout mom α β₁ β₂
          (closedRoundState mom sync x0 α β₁ β₂ ε K gradSample ξPath t)
          (gradSample i) (fun κ ↦ ξPath t κ i) (k - 1)).x
        (ξPath t k i) := rfl

/-- Closed-loop server rollout coincides with deterministic `roundState` on `realizedGrad`. -/
theorem closedRoundState_eq_roundState (t : ℕ) :
    closedRoundState mom sync x0 α β₁ β₂ ε K gradSample ξPath t =
      roundState mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample ξPath) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [closedRoundState_succ, roundState_succ, ← ih]; congr 1; ext1 i
    exact closedLocalRollout_eq_localRollout_aux mom α β₁ β₂ _ (gradSample i)
      (fun κ ↦ ξPath t κ i) _ (fun _ _ ↦ rfl) (K t)

/-- Closed-loop client rollout coincides with deterministic `localTrace` on `realizedGrad`. -/
theorem closedLocalRollout_eq_localTrace (t k : ℕ) (i : Fin N) :
    closedLocalRollout mom α β₁ β₂
        (closedRoundState mom sync x0 α β₁ β₂ ε K gradSample ξPath t)
        (gradSample i) (fun κ ↦ ξPath t κ i) k =
      localTrace mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample ξPath) t k i := by
  rw [localTrace_def, ← closedRoundState_eq_roundState]
  exact closedLocalRollout_eq_localRollout_aux mom α β₁ β₂ _ (gradSample i)
    (fun κ ↦ ξPath t κ i) _ (fun _ _ ↦ rfl) k

/-- `realizedGrad` evaluates `gradSample i` at the deterministic `localX` iterate on itself. -/
theorem realizedGrad_eq_gradSample_localX (t k : ℕ) (i : Fin N) :
    realizedGrad mom sync x0 α β₁ β₂ ε K gradSample ξPath t k i =
      gradSample i
        (localX mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample ξPath) t k i)
        (ξPath t k i) := by
  rw [realizedGrad_def, closedLocalRollout_eq_localTrace, localX_def]
end ClosedServerRollouts
end Rollouts

/-! #### Unified adaptive-interval flattened trajectories -/

/-- Cumulative number of local steps completed prior to communication round `t`. -/
@[expose] def cumSteps (K : ℕ → ℕ) (t : ℕ) : ℕ := ∑ τ ∈ Finset.range t, K τ
theorem cumSteps_def (K : ℕ → ℕ) (t : ℕ) : cumSteps K t = ∑ τ ∈ Finset.range t, K τ := rfl
@[simp, grind =] theorem cumSteps_zero (K : ℕ → ℕ) : cumSteps K 0 = 0 := rfl
@[simp, grind =] theorem cumSteps_succ (K : ℕ → ℕ) (t : ℕ) :
    cumSteps K (t + 1) = cumSteps K t + K t := Finset.sum_range_succ K t

/-- Cumulative step count for a constant local interval `K₀`. -/
theorem cumSteps_const (K₀ t : ℕ) : cumSteps (fun _ ↦ K₀) t = t * K₀ := by simp [cumSteps]

/-- Monotonicity of `cumSteps K` in the communication round index. -/
theorem cumSteps_mono (K : ℕ → ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : cumSteps K t₁ ≤ cumSteps K t₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono ht)

/-- Auxiliary locator mapping `(t, rem)` to `(round, 1-based local step)` under schedule `K`. -/
@[expose] def locateAux (K : ℕ → ℕ) (t rem : ℕ) : ℕ × ℕ :=
  if K t = 0 then (t, rem + 1)
  else if rem < K t then (t, rem + 1)
  else locateAux K (t + 1) (rem - K t)
termination_by rem

/-- Communication round index corresponding to flattened global step `r ≥ 1` under schedule `K`. -/
@[expose] def adapRound (K : ℕ → ℕ) (r : ℕ) : ℕ := (locateAux K 0 (r - 1)).1

/-- One-based local step index corresponding to flattened global step `r ≥ 1` under schedule `K`. -/
@[expose] def adapLocalStep (K : ℕ → ℕ) (r : ℕ) : ℕ := (locateAux K 0 (r - 1)).2

private theorem locateAux_spec (K : ℕ → ℕ) :
    ∀ t rem : ℕ, 1 ≤ (locateAux K t rem).2 ∧
      cumSteps K (locateAux K t rem).1 + (locateAux K t rem).2 = cumSteps K t + rem + 1 ∧
      ((∀ τ, 0 < K τ) → (locateAux K t rem).2 ≤ K (locateAux K t rem).1) := by
  intro t rem
  induction rem using Nat.strongRecOn generalizing t with
  | ind rem ih =>
    rw [locateAux]; split_ifs
    · dsimp only; refine ⟨by omega, by omega, fun hK ↦ ?_⟩; have := hK t; omega
    · dsimp only; exact ⟨by omega, by omega, fun _ ↦ by omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih (rem - K t) (by omega) (t + 1)
      rw [cumSteps_succ] at h2; exact ⟨h1, by omega, h3⟩

/-- Decomposition identity `cumSteps K (adapRound K r) + adapLocalStep K r = r` for `1 ≤ r`. -/
theorem cumSteps_adapRound_add_adapLocalStep {K : ℕ → ℕ} {r : ℕ} (hr : 1 ≤ r) :
    cumSteps K (adapRound K r) + adapLocalStep K r = r := by
  have h := (locateAux_spec K 0 (r - 1)).2.1
  rw [adapRound, adapLocalStep, h, cumSteps_zero]; omega

/-- Positivity `1 ≤ adapLocalStep K r` for every `r`. -/
theorem adapLocalStep_pos (K : ℕ → ℕ) (r : ℕ) : 1 ≤ adapLocalStep K r :=
  (locateAux_spec K 0 (r - 1)).1

/-- Upper bound `adapLocalStep K r ≤ K (adapRound K r)` when every `K t` is positive. -/
theorem adapLocalStep_le {K : ℕ → ℕ} (hK : ∀ t, 0 < K t) (r : ℕ) :
    adapLocalStep K r ≤ K (adapRound K r) := (locateAux_spec K 0 (r - 1)).2.2 hK

private theorem cumSteps_add_unique {K : ℕ → ℕ} {t₁ k₁ t₂ k₂ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁2 : k₁ ≤ K t₁) (hk₂1 : 1 ≤ k₂) (hk₂2 : k₂ ≤ K t₂)
    (heq : cumSteps K t₁ + k₁ = cumSteps K t₂ + k₂) : t₁ = t₂ ∧ k₁ = k₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hle := cumSteps_mono K hlt; rw [cumSteps_succ] at hle; omega
  · exact ⟨rfl, by omega⟩
  · have hle := cumSteps_mono K hgt; rw [cumSteps_succ] at hle; omega

/-- Evaluating `adapRound K` at `cumSteps K t + k` (`1 ≤ k ≤ K t`) recovers `t`. -/
@[simp] theorem adapRound_cumSteps_add {K : ℕ → ℕ} (hK : ∀ t, 0 < K t) (t : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ K t) : adapRound K (cumSteps K t + k) = t :=
  (cumSteps_add_unique (adapLocalStep_pos K _) (adapLocalStep_le hK _) hk1 hk2
    (cumSteps_adapRound_add_adapLocalStep (by omega))).1

/-- Evaluating `adapLocalStep K` at `cumSteps K t + k` (`1 ≤ k ≤ K t`) recovers `k`. -/
@[simp] theorem adapLocalStep_cumSteps_add {K : ℕ → ℕ} (hK : ∀ t, 0 < K t) (t : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ K t) : adapLocalStep K (cumSteps K t + k) = k :=
  (cumSteps_add_unique (adapLocalStep_pos K _) (adapLocalStep_le hK _) hk1 hk2
    (cumSteps_adapRound_add_adapLocalStep (by omega))).2

/-- If `1 ≤ r ≤ cumSteps K T`, then `adapRound K r < T`. -/
theorem adapRound_lt_of_le_cumSteps {K : ℕ → ℕ} {T r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ cumSteps K T) : adapRound K r < T := by
  by_contra! hge
  have hle := cumSteps_mono K hge
  have hdecomp := cumSteps_adapRound_add_adapLocalStep (K := K) hr1
  have hpos := adapLocalStep_pos K r; omega

/-- Reindexing a sum over `1 ≤ r ≤ cumSteps K T` as a double sum over rounds and local steps. -/
theorem sum_Icc_cumSteps_eq {α : Type*} [AddCommMonoid α] {K : ℕ → ℕ} (hK : ∀ t, 0 < K t)
    (T : ℕ) (F : ℕ → α) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), F r =
      ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t), F (cumSteps K t + k) := by
  rw [Finset.sum_sigma' (Finset.range T) (fun t ↦ Finset.Icc 1 (K t))
    (fun t k ↦ F (cumSteps K t + k))]
  refine Finset.sum_nbij' (fun r ↦ ⟨adapRound K r, adapLocalStep K r⟩)
    (fun p ↦ cumSteps K p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
    exact ⟨adapRound_lt_of_le_cumSteps hr.1 hr.2, adapLocalStep_pos K r, adapLocalStep_le hK r⟩
  · intro p hp; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp; rw [Finset.mem_Icc]
    have hle := cumSteps_mono K hp.1; rw [cumSteps_succ] at hle; exact ⟨by omega, by omega⟩
  · intro r hr; rw [Finset.mem_Icc] at hr; exact cumSteps_adapRound_add_adapLocalStep hr.1
  · intro p hp; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
    cases p with | mk t k =>
      exact congrArg₂ Sigma.mk (adapRound_cumSteps_add hK t hp.2.1 hp.2.2)
        (adapLocalStep_cumSteps_add hK t hp.2.1 hp.2.2)
  · intro r hr
    rw [Finset.mem_Icc] at hr; dsimp only; rw [cumSteps_adapRound_add_adapLocalStep hr.1]

section Flattened
variable {d N : ℕ} (mom : MomentumStrategy) (sync : SecondMomentSync)
  (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K : ℕ → ℕ)
  (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))

/-- Flattened client iterate sequence indexed by global step `r`, with `x0` at `r = 0`. -/
@[expose] noncomputable def flatX (r : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  if r = 0 then x0 else localX mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r) i
theorem flatX_def (r : ℕ) (i : Fin N) : flatX mom sync x0 α β₁ β₂ ε K g r i =
    if r = 0 then x0
    else localX mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r) i := rfl
/-- Flattened client gradient sequence indexed by global step `r`, with `0` at `r = 0`. -/
@[expose] def flatG (r : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  if r = 0 then 0 else g (adapRound K r) (adapLocalStep K r) i
theorem flatG_def (r : ℕ) (i : Fin N) :
    flatG K g r i = if r = 0 then 0 else g (adapRound K r) (adapLocalStep K r) i := rfl
/-- Flattened client first-order momentum sequence indexed by global step `r`. -/
@[expose] noncomputable def flatM (r : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  if r = 0 then 0 else localM mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r) i
theorem flatM_def (r : ℕ) (i : Fin N) : flatM mom sync x0 α β₁ β₂ ε K g r i =
    if r = 0 then 0
    else localM mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r) i := rfl
/-- Flattened client raw second-order momentum sequence indexed by global step `r`. -/
@[expose] noncomputable def flatV (r : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  if r = 0 then constVec d (ε ^ 2)
  else localV mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r) i
theorem flatV_def (r : ℕ) (i : Fin N) : flatV mom sync x0 α β₁ β₂ ε K g r i =
    if r = 0 then constVec d (ε ^ 2)
    else localV mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r) i := rfl
/-- Flattened client nondecreasing second-order momentum sequence indexed by global step `r`. -/
@[expose] noncomputable def flatVHat (r : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  if r = 0 then constVec d (ε ^ 2)
  else localVHat mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r) i
theorem flatVHat_def (r : ℕ) (i : Fin N) : flatVHat mom sync x0 α β₁ β₂ ε K g r i =
    if r = 0 then constVec d (ε ^ 2)
    else localVHat mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r) i := rfl
/-- Flattened client adaptive learning-rate sequence `vecInvSqrt (flatVHat ... r i)`. -/
@[expose] noncomputable def flatTheta (r : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  vecInvSqrt (flatVHat mom sync x0 α β₁ β₂ ε K g r i)
theorem flatTheta_def (r : ℕ) (i : Fin N) : flatTheta mom sync x0 α β₁ β₂ ε K g r i =
    vecInvSqrt (flatVHat mom sync x0 α β₁ β₂ ε K g r i) := rfl
/-- Flattened client-averaged parameter sequence at global step `r`. -/
@[expose] noncomputable def flatXBar (r : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, flatX mom sync x0 α β₁ β₂ ε K g r i
theorem flatXBar_def (r : ℕ) : flatXBar mom sync x0 α β₁ β₂ ε K g r =
    (1 / (N : ℝ)) • ∑ i : Fin N, flatX mom sync x0 α β₁ β₂ ε K g r i := rfl
/-- Flattened client-averaged second-order momentum sequence at global step `r`. -/
@[expose] noncomputable def flatVHatBar (r : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, flatVHat mom sync x0 α β₁ β₂ ε K g r i
theorem flatVHatBar_def (r : ℕ) : flatVHatBar mom sync x0 α β₁ β₂ ε K g r =
    (1 / (N : ℝ)) • ∑ i : Fin N, flatVHat mom sync x0 α β₁ β₂ ε K g r i := rfl
/-- Flattened auxiliary learning-rate sequence `vecInvSqrt (flatVHatBar ... r)`. -/
@[expose] noncomputable def flatThetaBar (r : ℕ) : EuclideanSpace ℝ (Fin d) :=
  vecInvSqrt (flatVHatBar mom sync x0 α β₁ β₂ ε K g r)
theorem flatThetaBar_def (r : ℕ) : flatThetaBar mom sync x0 α β₁ β₂ ε K g r =
    vecInvSqrt (flatVHatBar mom sync x0 α β₁ β₂ ε K g r) := rfl
/-- Auxiliary momentum-extrapolated iterate sequence at global step `r`. -/
@[expose] noncomputable def flatZ (r : ℕ) : EuclideanSpace ℝ (Fin d) :=
  flatXBar mom sync x0 α β₁ β₂ ε K g r +
    (β₁ / (1 - β₁)) •
      (flatXBar mom sync x0 α β₁ β₂ ε K g r - flatXBar mom sync x0 α β₁ β₂ ε K g (r - 1))
theorem flatZ_def (r : ℕ) : flatZ mom sync x0 α β₁ β₂ ε K g r =
    flatXBar mom sync x0 α β₁ β₂ ε K g r +
      (β₁ / (1 - β₁)) •
        (flatXBar mom sync x0 α β₁ β₂ ε K g r - flatXBar mom sync x0 α β₁ β₂ ε K g (r - 1)) := rfl
@[simp, grind =] theorem flatX_zero (i : Fin N) : flatX mom sync x0 α β₁ β₂ ε K g 0 i = x0 := rfl
@[simp, grind =] theorem flatG_zero (i : Fin N) : flatG K g 0 i = 0 := rfl
@[simp, grind =] theorem flatM_zero (i : Fin N) : flatM mom sync x0 α β₁ β₂ ε K g 0 i = 0 := rfl
@[simp, grind =] theorem flatV_zero (i : Fin N) :
    flatV mom sync x0 α β₁ β₂ ε K g 0 i = constVec d (ε ^ 2) := rfl
@[simp, grind =] theorem flatVHat_zero (i : Fin N) :
    flatVHat mom sync x0 α β₁ β₂ ε K g 0 i = constVec d (ε ^ 2) := rfl
@[simp, grind =] theorem flatTheta_zero (i : Fin N) :
    flatTheta mom sync x0 α β₁ β₂ ε K g 0 i = vecInvSqrt (constVec d (ε ^ 2)) := rfl
end Flattened

section FlattenedEval
variable {d N : ℕ} {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}

private theorem avg_const (hN : 0 < N) (v : EuclideanSpace ℝ (Fin d)) :
    (1 / (N : ℝ)) • ∑ _i : Fin N, v = v := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    one_div, inv_smul_smul₀ hNpos.ne']

/-- Base value `flatXBar ... 0 = x0` when `0 < N`. -/
theorem flatXBar_zero (hN : 0 < N) : flatXBar mom sync x0 α β₁ β₂ ε K g 0 = x0 := by
  simp only [flatXBar_def, flatX_zero]; exact avg_const hN x0

/-- Base value `flatVHatBar ... 0 = constVec d (ε ^ 2)` when `0 < N`. -/
theorem flatVHatBar_zero (hN : 0 < N) :
    flatVHatBar mom sync x0 α β₁ β₂ ε K g 0 = constVec d (ε ^ 2) := by
  simp only [flatVHatBar_def, flatVHat_zero]; exact avg_const hN _

@[simp] theorem flatX_cumSteps_add (hK : ∀ t, 0 < K t) (t : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ K t) (i : Fin N) :
    flatX mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i =
      localX mom sync x0 α β₁ β₂ ε K g t k i := by
  rw [flatX_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    adapRound_cumSteps_add hK t hk1 hk2, adapLocalStep_cumSteps_add hK t hk1 hk2]
@[simp] theorem flatG_cumSteps_add (hK : ∀ t, 0 < K t) (t : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ K t) (i : Fin N) : flatG K g (cumSteps K t + k) i = g t k i := by
  rw [flatG_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    adapRound_cumSteps_add hK t hk1 hk2, adapLocalStep_cumSteps_add hK t hk1 hk2]
@[simp] theorem flatM_cumSteps_add (hK : ∀ t, 0 < K t) (t : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ K t) (i : Fin N) :
    flatM mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i =
      localM mom sync x0 α β₁ β₂ ε K g t k i := by
  rw [flatM_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    adapRound_cumSteps_add hK t hk1 hk2, adapLocalStep_cumSteps_add hK t hk1 hk2]
@[simp] theorem flatV_cumSteps_add (hK : ∀ t, 0 < K t) (t : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ K t) (i : Fin N) :
    flatV mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i =
      localV mom sync x0 α β₁ β₂ ε K g t k i := by
  rw [flatV_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    adapRound_cumSteps_add hK t hk1 hk2, adapLocalStep_cumSteps_add hK t hk1 hk2]
@[simp] theorem flatVHat_cumSteps_add (hK : ∀ t, 0 < K t) (t : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ K t) (i : Fin N) :
    flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i =
      localVHat mom sync x0 α β₁ β₂ ε K g t k i := by
  rw [flatVHat_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    adapRound_cumSteps_add hK t hk1 hk2, adapLocalStep_cumSteps_add hK t hk1 hk2]
@[simp] theorem flatTheta_cumSteps_add (hK : ∀ t, 0 < K t) (t : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ K t) (i : Fin N) :
    flatTheta mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i =
      localEta mom sync x0 α β₁ β₂ ε K g t k i := by
  rw [flatTheta_def, flatVHat_cumSteps_add hK t hk1 hk2 i, localEta_def]
@[simp] theorem flatXBar_cumSteps_add (hK : ∀ t, 0 < K t) (t : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ K t) :
    flatXBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) =
      barLocalX mom sync x0 α β₁ β₂ ε K g t k := by
  simp [flatXBar_def, barLocalX_def, flatX_cumSteps_add hK t hk1 hk2]

/-- First flattened client iterate `flatX ... 1 i` equals `x0` when `0 < K 0`. -/
theorem flatX_one (hK0 : 0 < K 0) (i : Fin N) : flatX mom sync x0 α β₁ β₂ ε K g 1 i = x0 := by
  have hloc : locateAux K 0 0 = (0, 1) := by
    rw [locateAux, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    exact ite_eq_left_iff.mpr fun h ↦ (h hK0).elim
  have hr : adapRound K 1 = 0 := congrArg Prod.fst hloc
  have hs : adapLocalStep K 1 = 1 := congrArg Prod.snd hloc
  simp [flatX_def, hr, hs, localX_def, localTrace_def]

/-- First flattened client-averaged iterate `flatXBar ... 1` equals `x0` for `0 < N`, `0 < K 0`. -/
theorem flatXBar_one (hN : 0 < N) (hK0 : 0 < K 0) : flatXBar mom sync x0 α β₁ β₂ ε K g 1 = x0 := by
  simp only [flatXBar_def, flatX_one hK0]; exact avg_const hN x0

/-- First extrapolated iterate `flatZ ... 1` equals `x0` when `0 < N` and `0 < K 0`. -/
theorem flatZ_one (hN : 0 < N) (hK0 : 0 < K 0) : flatZ mom sync x0 α β₁ β₂ ε K g 1 = x0 := by
  simp [flatZ_def, flatXBar_one hN hK0, flatXBar_zero hN]
end FlattenedEval

end Papers.arxiv_2309_09719
