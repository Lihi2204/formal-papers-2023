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

public import Papers.arxiv_2309_09719.StochasticStep

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# FedLALR One-Step Termwise Expected Bounds (`A1`–`A4`)

Formalizes the stochastic expectation bounds for the four one-step smoothness decomposition terms
`A1`, `A2`, `A3`, `A4` (`6-Appendix.tex:205-248, 408-617`, `6-Appendix-3.tex:24-40`) and the
combined momentum-difference inner-product bound of Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun,
Jing Li, Guangzhong Sun, and Dacheng Tao, *"FedLALR: Client-Specific Adaptive Learning Rates
Achieve Linear Speedup for Non-IID Data"* (`arXiv:2309.09719v1`), under standard Lean axioms,
uniformly for arbitrary positive local-step schedules `K : ℕ → ℕ` and arbitrary
`sync : SecondMomentSync`.

## Main declarations

- **Term `A1` (`6-Appendix.tex:222-228, 410-498`)**: `expected_A1_le`.
- **Terms `A2`, `A4`, and combined momentum-difference inner product (`6-Appendix.tex:500-512,
  605-617`)**: `expected_A2_le`, `expected_A4_le`, `expected_momentumDiff_inner_le`.
- **Term `A3` (`6-Appendix.tex:514-602`)**: `expected_A3_sharp_le`, `expected_A3_le`.

## Source correspondence

- `6-Appendix.tex:222-248, 408-617`: `expected_A1_le`, `expected_A2_le`, `expected_A3_sharp_le`,
  `expected_A3_le`, `expected_A4_le`.
- `6-Appendix-3.tex:24-40`: `expected_A1_le`, `expected_momentumDiff_inner_le`,
  `expected_A3_sharp_le`.

## Formalization Notes

- For `mom = .syncAverage`, combining `A2` and `A4` via `flatMomentumDiff` removes the spurious
  dispersion term of `6-Appendix.tex:616` and sharpens the `B4`/`B5` coefficients.
-/

public section

namespace Papers.arxiv_2309_09719

open MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### 1. Internal Measure-Theoretic, Norm, and Integrability Helpers -/

section Helpers
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {L G_inf : ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem bdRealized' (mom : MomentumStrategy) (sync : SecondMomentSync)
    (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K : ℕ → ℕ)
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf) (ω : Ω) :
    IsBoundedTrajectoryGrad
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) G_inf :=
  isBoundedTrajectoryGrad_realizedGrad hbound (ξ ω)

private theorem integrable_fun_add {α' : Type*} [MeasurableSpace α'] {μ : Measure α'}
    {g₁ g₂ : α' → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ) :
    Integrable (fun x ↦ g₁ x + g₂ x) μ := h₁.add h₂

private theorem integrable_fun_sub {α' : Type*} [MeasurableSpace α'] {μ : Measure α'}
    {g₁ g₂ : α' → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ) :
    Integrable (fun x ↦ g₁ x - g₂ x) μ := h₁.sub h₂

private theorem integrable_of_meas_bound' {H : Ω → ℝ} (hH : Measurable H) (B : ℝ)
    (hB : ∀ ω, |H ω| ≤ B) : Integrable H P :=
  Integrable.of_bound hH.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hB ω)

private theorem measurable_toLp_one' {E_dom : Type*} [MeasurableSpace E_dom]
    {u : E_dom → EuclideanSpace ℝ (Fin d)} (hu : Measurable u) :
    Measurable fun ω ↦ ‖WithLp.toLp 1 (u ω).ofLp‖ := by
  simp only [norm_toLp_one_eq_sum]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((EuclideanSpace.proj j).continuous.measurable.comp hu).norm

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem inner_hadamard_vecSqrt_eq {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ j, 0 ≤ v j)
    (u w : EuclideanSpace ℝ (Fin d)) :
    ⟪u, hadamard w v⟫ = ⟪hadamard u (vecSqrt v), hadamard w (vecSqrt v)⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamard_apply, vecSqrt_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc w j * v j * u j = w j * (Real.sqrt (v j) * Real.sqrt (v j)) * u j := by
        rw [Real.mul_self_sqrt (hv j)]
    _ = w j * Real.sqrt (v j) * (u j * Real.sqrt (v j)) := by ring

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem abs_inner_le_inf_mul_l1' (u v : EuclideanSpace ℝ (Fin d))
    {U : ℝ} (hu : ∀ j, |u j| ≤ U) : |⟪u, v⟫| ≤ U * ‖WithLp.toLp 1 v.ofLp‖ := by
  rw [PiLp.inner_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)).trans_eq
    (by rw [← Finset.mul_sum, norm_toLp_one_eq_sum])
  simp only [RCLike.inner_apply, conj_trivial, abs_mul, mul_comm |v.ofLp _|]
  exact mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _)

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem abs_inner_le_card_mul' (u v : EuclideanSpace ℝ (Fin d)) {U V : ℝ}
    (hU : 0 ≤ U) (hu : ∀ j, |u j| ≤ U) (hv : ∀ j, |v j| ≤ V) :
    |⟪u, v⟫| ≤ (d : ℝ) * U * V :=
  (abs_inner_le_inf_mul_l1' u v hu).trans
    ((mul_le_mul_of_nonneg_left (by
      rw [norm_toLp_one_eq_sum]
      exact (Finset.sum_le_sum fun j _ ↦ hv j).trans_eq (by simp) :
        ‖WithLp.toLp 1 v.ofLp‖ ≤ (d : ℝ) * V) hU).trans_eq (by ring))

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem abs_avg_hadamard_apply_le' (hN : 0 < N) (a b : Fin N → EuclideanSpace ℝ (Fin d))
    {A B : ℝ} (hA : 0 ≤ A) (ha : ∀ i j, |a i j| ≤ A) (hb : ∀ i j, |b i j| ≤ B) (j : Fin d) :
    |((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (a i) (b i)) j| ≤ A * B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, hadamard_apply, abs_mul,
    abs_of_pos (one_div_pos.mpr hNpos)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ A * B) fun i _ ↦ ?_)) (by positivity)).trans_eq
    (by simp [hNpos.ne'])
  rw [abs_mul]; exact mul_le_mul (ha i j) (hb i j) (abs_nonneg _) hA

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem abs_avg_hadamard_inner_l1_le' (hN : 0 < N) (u : EuclideanSpace ℝ (Fin d))
    (a b v : Fin N → EuclideanSpace ℝ (Fin d)) {U A C : ℝ} (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hu : ∀ j, |u j| ≤ U) (ha : ∀ i j, |a i j| ≤ A)
    (hb : ∀ i, ‖WithLp.toLp 1 (b i).ofLp‖ ≤ C * ‖WithLp.toLp 1 (v i).ofLp‖) :
    |⟪u, (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (a i) (b i)⟫| ≤
      (U * A * C / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 1 (v i).ofLp‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [real_inner_smul_right, inner_sum, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
  have hsum : |∑ i : Fin N, ⟪u, hadamard (a i) (b i)⟫| ≤
      ∑ i : Fin N, U * A * (C * ‖WithLp.toLp 1 (v i).ofLp‖) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      refine (abs_inner_le_inf_mul_l1' u (hadamard (a i) (b i)) hu).trans ?_
      have hl1 : ‖WithLp.toLp 1 (hadamard (a i) (b i)).ofLp‖ ≤
          A * ‖WithLp.toLp 1 (b i).ofLp‖ := by
        simp only [norm_toLp_one_eq_sum, hadamard_apply, abs_mul, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (ha i j) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left (hl1.trans (mul_le_mul_of_nonneg_left (hb i) hA))
        hU).trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hNpos.le)).trans_eq ?_
  simp_rw [← mul_assoc]; rw [← Finset.mul_sum]; ring

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem abs_sub_le_two_mul {x y : ℝ} (B : ℝ) (hx : 0 ≤ x ∧ x ≤ B) (hy : 0 ≤ y ∧ y ≤ B) :
    |x - y| ≤ 2 * B := by rw [abs_le]; constructor <;> linarith

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem abs_flatTheta_sub_le (hN : 0 < N) (hε : 0 < ε)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℕ) (i : Fin N) (j : Fin d) :
    |(flatTheta mom sync x0 α β₁ β₂ ε K g r₁ i -
      flatTheta mom sync x0 α β₁ β₂ ε K g r₂ i) j| ≤ 2 / ε := by
  rw [PiLp.sub_apply]
  exact (abs_sub_le_two_mul (1 / ε) (flatTheta_nonneg_and_le hN hε r₁ i j)
    (flatTheta_nonneg_and_le hN hε r₂ i j)).trans_eq (by ring)

private theorem integrable_norm_sq_hadamard_vecSqrt_flatThetaBar'
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hε : 0 < ε)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu_m : Measurable u)
    (hu_bd : ∀ ω, ‖u ω‖ ^ 2 ≤ (d : ℝ) * G_inf ^ 2) (r : ℕ) :
    Integrable (fun ω ↦ ‖hadamard (u ω) (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2) P := by
  have hm := (measurable_hadamard.comp (hu_m.prodMk (measurable_vecSqrt.comp
    (measurable_flatThetaBar_all (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (β₂ := β₂) (ε := ε) hK hg_meas hξ_meas (r - 1))))).norm.pow_const 2
  refine integrable_of_meas_bound' hm ((1 / ε) * ((d : ℝ) * G_inf ^ 2)) fun ω ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (norm_hadamard_sq_le_of_abs_le _ _ (B := 1 / Real.sqrt ε) (by positivity) fun j ↦ ?_).trans
    ?_
  · have h := sqrt_flatThetaBar_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
      (β₁ := β₁) (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
      hN hε (r - 1) j
    rw [abs_of_nonneg h.1]; exact h.2
  · rw [one_div_pow, Real.sq_sqrt hε.le]
    exact mul_le_mul_of_nonneg_left (hu_bd ω) (by positivity)

private theorem integrable_sum_client_l1_vHat_range'
    {u v : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, Measurable fun ω ↦ u ω i) (hv : ∀ i, Measurable fun ω ↦ v ω i)
    (hu_bd : ∀ ω i j, ε ^ 2 ≤ u ω i j ∧ u ω i j ≤ G_inf ^ 2)
    (hv_bd : ∀ ω i j, ε ^ 2 ≤ v ω i j ∧ v ω i j ≤ G_inf ^ 2) :
    Integrable (fun ω ↦ ∑ i : Fin N, ‖WithLp.toLp 1 (u ω i - v ω i).ofLp‖) P :=
  integrable_of_meas_bound'
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_toLp_one' ((hu i).sub (hv i)))
    ((N : ℝ) * ((d : ℝ) * (G_inf ^ 2 - ε ^ 2))) fun ω ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      refine (Finset.sum_le_sum (g := fun _ ↦ (d : ℝ) * (G_inf ^ 2 - ε ^ 2)) fun i _ ↦ ?_).trans_eq
        (by simp)
      rw [norm_toLp_one_eq_sum]
      refine (Finset.sum_le_sum (g := fun _ ↦ G_inf ^ 2 - ε ^ 2) fun j _ ↦ ?_).trans_eq
        (by simp [mul_sub])
      have hb1 := hu_bd ω i j; have hb2 := hv_bd ω i j
      rw [PiLp.sub_apply, abs_le]; constructor <;> linarith

private theorem integrable_sum_client_l1_flatVHat_diff'
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r₁ r₂ : ℕ) :
    Integrable (fun ω ↦ ∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i -
      flatVHat mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₂ i).ofLp‖) P :=
  integrable_sum_client_l1_vHat_range'
    (measurable_flatVHat_all hK hg_meas hξ_meas r₁)
    (measurable_flatVHat_all hK hg_meas hξ_meas r₂)
    (fun ω i j ↦ flatVHat_bounds hN hβ₂0 hβ₂1 hε hεG
      (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r₁ i j)
    (fun ω i j ↦ flatVHat_bounds hN hβ₂0 hβ₂1 hε hεG
      (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r₂ i j)

private theorem integrable_sum_client_sq_flatVHat_diff'
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r₁ r₂ : ℕ) :
    Integrable (fun ω ↦ ∑ i : Fin N, ‖flatVHat mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i -
      flatVHat mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₂ i‖ ^ 2) P :=
  integrable_of_meas_bound'
    (Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_flatVHat_all hK hg_meas hξ_meas r₁ i).sub
        (measurable_flatVHat_all hK hg_meas hξ_meas r₂ i)).norm.pow_const 2)
    ((N : ℝ) * ((d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2)) fun ω ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine (Finset.sum_le_sum (g := fun _ ↦ (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2)
        fun i _ ↦ norm_sq_le_card_mul_sq fun j ↦ ?_).trans_eq (by simp)
      have hb1 := flatVHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
        (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r₁ i j
      have hb2 := flatVHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
        (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r₂ i j
      rw [PiLp.sub_apply, abs_le]; constructor <;> linarith

private theorem norm_l1_flatMomentumDiff_le_bound'
    (hN : 0 < N) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (hg : IsBoundedTrajectoryGrad g G_inf)
    (r : ℕ) :
    ‖WithLp.toLp 1 (flatMomentumDiff mom sync x0 α β₁ β₂ ε K g r).ofLp‖ ≤
      |α * β₁ / (1 - β₁)| * (2 * (d : ℝ) * G_inf / ε) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_toLp_one_eq_sum]
  refine (Finset.sum_le_sum (g := fun _ ↦ |α * β₁ / (1 - β₁)| * (2 * G_inf / ε))
    fun j _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  simp only [flatMomentumDiff_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, PiLp.sub_apply,
    hadamard_apply, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ ↦ 2 * G_inf / ε)
      fun i _ ↦ ?_)) (by positivity)) (abs_nonneg _)).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNpos.ne'])
  change |flatM mom sync x0 α β₁ β₂ ε K g (r - 1) i j *
      flatTheta mom sync x0 α β₁ β₂ ε K g (r - 1) i j -
    localM mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r - 1) i j *
      flatTheta mom sync x0 α β₁ β₂ ε K g r i j| ≤ 2 * G_inf / ε
  have h1 := abs_flatM_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
    (ε := ε) (K := K) hN hβ₁0 hβ₁1 hG hg (r - 1) i j
  have h2 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K := K) (g := g) hN hε (r - 1) i j
  have h3 := abs_localM_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
    (ε := ε) (K := K) hN hβ₁0 hβ₁1 hG hg (adapRound K r) (adapLocalStep K r - 1) i j
  have h4 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K := K) (g := g) hN hε r i j
  have ha := abs_sub
    (flatM mom sync x0 α β₁ β₂ ε K g (r - 1) i j * flatTheta mom sync x0 α β₁ β₂ ε K g (r - 1) i j)
    (localM mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r - 1) i j *
      flatTheta mom sync x0 α β₁ β₂ ε K g r i j)
  rw [abs_mul, abs_mul, abs_of_nonneg h2.1, abs_of_nonneg h4.1] at ha
  linarith [mul_le_mul h1 h2.2 h2.1 hG, mul_le_mul h3 h4.2 h4.1 hG,
    show G_inf * (1 / ε) + G_inf * (1 / ε) = 2 * G_inf / ε by ring]

private theorem integrable_norm_sq_avg_hadamard_bound'
    (hN : 0 < N) {a b : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    (ha_m : ∀ i, Measurable fun ω ↦ a ω i) (hb_m : ∀ i, Measurable fun ω ↦ b ω i)
    {A B : ℝ} (hA : 0 ≤ A)
    (ha_bd : ∀ ω i j, |a ω i j| ≤ A) (hb_bd : ∀ ω i j, |b ω i j| ≤ B) :
    Integrable (fun ω ↦ ‖(1 / (N : ℝ)) • ∑ i : Fin N, hadamard (a ω i) (b ω i)‖ ^ 2) P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm := ((Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_hadamard.comp ((ha_m i).prodMk (hb_m i))).const_smul (1 / (N : ℝ))).norm.pow_const 2
  refine integrable_of_meas_bound' hm ((d : ℝ) * (A * B) ^ 2) fun ω ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (norm_avg_sq_le _).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun _ ↦ (d : ℝ) * (A * B) ^ 2) fun i _ ↦ norm_sq_le_card_mul_sq fun j ↦ ?_)
    (by positivity)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']))
  rw [hadamard_apply, abs_mul]; exact mul_le_mul (ha_bd ω i j) (hb_bd ω i j) (abs_nonneg _) hA

private theorem integrable_norm_sq_flatMomentumDiff'
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2) P :=
  integrable_of_meas_bound' ((measurable_flatMomentumDiff_all hK hg_meas hξ_meas r).norm.pow_const
    2) ((|α * β₁ / (1 - β₁)| * (2 * (d : ℝ) * G_inf / ε)) ^ 2) fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (norm_sq_le_norm_toLp_one_sq _).trans (pow_le_pow_left₀ (norm_nonneg _)
      (norm_l1_flatMomentumDiff_le_bound' hN hβ₁0 hβ₁1 hε hG
        (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r) 2)

end Helpers

/-! ### 2. Term `A1`: First-Order Descent and Preconditioner Variation Bound -/

section A1Bound
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {L G_inf lam : ℝ}

private theorem measurable_psi_a1 (hN : 0 < N)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i))) :
    Measurable (Function.uncurry fun
      (a : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d)))
      (s : Fin N → Ξ) ↦
      - α * ⟪∇ (globalObj f) a.1,
        (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (gradSample i (a.2.1 i) (s i)) (a.2.2 i)⟫) := by
  let PType := (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ×
    (Fin N → EuclideanSpace ℝ (Fin d))) × (Fin N → Ξ)
  have hL : Measurable (fun p : PType ↦ ∇ (globalObj f) p.1.1) :=
    (hasLipschitzGrad_globalObj hN hsmooth).continuous_grad.measurable.comp
      (measurable_fst.comp measurable_fst)
  have h_i : ∀ i : Fin N, Measurable (fun p : PType ↦
      hadamard (gradSample i (p.1.2.1 i) (p.2 i)) (p.1.2.2 i)) := fun i ↦
    measurable_hadamard.comp (((hg_meas i).comp
      (((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp
        measurable_fst))).prodMk ((measurable_pi_apply i).comp measurable_snd) :
        Measurable fun p : PType ↦ (p.1.2.1 i, p.2 i))).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)) :
        Measurable fun p : PType ↦ p.1.2.2 i))
  exact (continuous_inner.measurable.comp (hL.prodMk
    ((Finset.measurable_sum Finset.univ fun i _ ↦ h_i i).const_smul (1 / (N : ℝ))))).const_mul (- α)

private theorem integral_psi_a1_eval (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (z : EuclideanSpace ℝ (Fin d)) (x th : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∫ s : Fin N → Ξ, - α * ⟪∇ (globalObj f) z,
        (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (gradSample i (x i) (s i)) (th i)⟫
        ∂Measure.pi D) =
      - α * ⟪∇ (globalObj f) z,
        (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (x i)) (th i)⟫ := by
  have hterm : ∀ i : Fin N, Integrable (fun s : Fin N → Ξ ↦ ⟪∇ (globalObj f) z,
      hadamard (gradSample i (x i) (s i)) (th i)⟫) (Measure.pi D) := fun i ↦ by
    have hm : Measurable (fun s : Fin N → Ξ ↦
        ⟪∇ (globalObj f) z, hadamard (gradSample i (x i) (s i)) (th i)⟫) :=
      continuous_inner.measurable.comp (measurable_const.prodMk ((measurable_hadamard.comp
        (((hg_meas i).comp (measurable_const.prodMk measurable_id)).prodMk
          measurable_const)).comp (measurable_pi_apply i)))
    refine Integrable.of_bound hm.aestronglyMeasurable
      (‖∇ (globalObj f) z‖ * (Real.sqrt d * G_inf * ‖th i‖))
      (Filter.Eventually.of_forall fun s ↦ (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by
          refine ((Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))).trans_eq'
            (Real.sqrt_sq (norm_nonneg _))
          refine (norm_hadamard_sq_le_mul _ _).trans ((mul_le_mul_of_nonneg_right
            (norm_sq_le_card_mul_sq ((norm_ofLp_le_iff hG).mp (hbound i (x i) (s i))))
            (sq_nonneg _)).trans_eq ?_)
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]) (norm_nonneg _)))
  have hpi : ∀ s : Fin N → Ξ, - α * ⟪∇ (globalObj f) z,
        (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (gradSample i (x i) (s i)) (th i)⟫ =
      (- α / (N : ℝ)) * ∑ i : Fin N,
        ⟪∇ (globalObj f) z, hadamard (gradSample i (x i) (s i)) (th i)⟫ := fun s ↦ by
    rw [real_inner_smul_right, inner_sum]; ring
  simp_rw [hpi, integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hterm i)]
  have hev : ∀ i : Fin N, (∫ s : Fin N → Ξ,
      ⟪∇ (globalObj f) z, hadamard (gradSample i (x i) (s i)) (th i)⟫ ∂Measure.pi D) =
      ⟪∇ (globalObj f) z, hadamard (∇ (f i) (x i)) (th i)⟫ := fun i ↦ by
    have hm_i : Measurable (fun s_i : Ξ ↦
        ⟪∇ (globalObj f) z, hadamard (gradSample i (x i) s_i) (th i)⟫) :=
      continuous_inner.measurable.comp (measurable_const.prodMk (measurable_hadamard.comp
        (((hg_meas i).comp (measurable_const.prodMk measurable_id)).prodMk measurable_const)))
    rw [integral_pi_eval D i hm_i]
    have hint_g : Integrable (gradSample i (x i)) (D i) :=
      integrable_of_measurable_of_norm_ofLp_le hG
        ((hg_meas i).comp (measurable_const.prodMk measurable_id)) (hbound i (x i))
    have hLin : (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪∇ (globalObj f) z, hadamard v (th i)⟫) =
        (innerSL ℝ (hadamard (∇ (globalObj f) z) (th i)) :
          StrongDual ℝ (EuclideanSpace ℝ (Fin d))) := by
      ext v; simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        hadamard_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change (∫ s_i, (fun v ↦ ⟪∇ (globalObj f) z, hadamard v (th i)⟫) (gradSample i (x i) s_i)
      ∂(D i)) = _
    rw [hLin, (innerSL ℝ (hadamard (∇ (globalObj f) z) (th i)) :
        StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integral_comp_comm hint_g,
      hunbiased i (x i), ← hLin]
  simp_rw [hev, ← inner_sum]; rw [real_inner_smul_right]; ring

/-- Expected bound for term `A1` (`6-Appendix.tex:222-228, 410-498`) uniformly across `K`,
`mom`, and `sync`. -/
theorem expected_A1_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hα : 0 ≤ α) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hlam : 0 < lam)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    {r : ℕ} (hr : 1 ≤ r) :
    (∫ ω, (- α * ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
        (1 / (N : ℝ)) • ∑ i : Fin N,
          hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
            (flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)⟫) ∂P) ≤
      (α * lam ^ 2 * L ^ 2 / (2 * ε)) *
        (∫ ω, ‖flatZ mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
          flatXBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) +
      (α / (2 * lam ^ 2) - α / 2) *
        (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
            ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
          (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) -
      (α / 2) *
        (∫ ω, ‖hadamard (∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r))
          (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) +
      (α * L ^ 2 / (2 * ε)) *
        (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
          ‖flatXBar mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
            flatX mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i‖ ^ 2 ∂P) +
      (α * G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
        (∫ ω, (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
          flatVHatBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)).ofLp‖) ∂P) +
      (α * G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
        (∫ ω, (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i).ofLp‖) ∂P) := by
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hglob := hasLipschitzGrad_globalObj hN hsmooth
  have hdiff : ∀ i : Fin N, Differentiable ℝ (f i) :=
    fun i ↦ (hasLipschitzGrad_gradient_iff.mp (hsmooth i)).2.1
  let gR := fun ω ↦ realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)
  let Z := fun ω ↦ flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r
  let XB := fun ω ↦ flatXBar mom sync x0 α β₁ β₂ ε K (gR ω) r
  let X := fun ω i ↦ flatX mom sync x0 α β₁ β₂ ε K (gR ω) r i
  let Th := fun ω s i ↦ flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) s i
  let ThB := fun ω ↦ flatThetaBar mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1)
  let Gf := fun ω i ↦ flatG K (gR ω) r i
  let predTerm : Ω → ℝ := fun ω ↦ - α * ⟪∇ (globalObj f) (Z ω),
    (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (Gf ω i) (Th ω (r - 1) i)⟫
  let diffTerm : Ω → ℝ := fun ω ↦ - α * ⟪∇ (globalObj f) (Z ω),
    (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (Gf ω i) (Th ω r i - Th ω (r - 1) i)⟫
  have hmeas_Z : Measurable Z := measurable_flatZ_all hN hK hg_meas hξ_meas r
  have hmeas_X : ∀ i, Measurable (fun ω ↦ X ω i) :=
    fun i ↦ measurable_flatX_all hg_meas hξ_meas r i
  have hmeas_Th : ∀ s i, Measurable (fun ω ↦ Th ω s i) :=
    fun s i ↦ measurable_flatTheta_all hK hg_meas hξ_meas s i
  have hmeas_Gf : ∀ i, Measurable (fun ω ↦ Gf ω i) :=
    fun i ↦ measurable_flatG_all hg_meas hξ_meas r i
  have hsplit_fun : (fun ω ↦ - α * ⟪∇ (globalObj f) (Z ω),
      (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (Gf ω i) (Th ω r i)⟫) =
      fun ω ↦ predTerm ω + diffTerm ω := funext fun ω ↦ by
    have hv : (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (Gf ω i) (Th ω r i) =
        ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (Gf ω i) (Th ω (r - 1) i)) +
        ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (Gf ω i) (Th ω r i - Th ω (r - 1) i)) := by
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
        hadamard_apply, PiLp.sub_apply, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [predTerm, diffTerm]; rw [hv, inner_add_right]; ring
  let S := pastSampleSet (N := N) K (adapRound K r) (adapLocalStep K r - 1)
  let H : Ω → EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → EuclideanSpace ℝ (Fin d)) := fun ω ↦ (Z ω, X ω, Th ω (r - 1))
  have hH : FactorsThroughSamples ξ S H :=
    (factorsThroughSamples_flatZ_of_pos hg_meas ξ hK hr).prodMk
      ((FactorsThroughSamples.pi (factorsThroughSamples_flatX_of_pos hg_meas ξ hr)).prodMk
        (FactorsThroughSamples.pi (factorsThroughSamples_flatTheta_pred hg_meas ξ hK hr)))
  let Ψ : (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → EuclideanSpace ℝ (Fin d))) → (Fin N → Ξ) → ℝ := fun a s ↦
    - α * ⟪∇ (globalObj f) a.1,
      (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (gradSample i (a.2.1 i) (s i)) (a.2.2 i)⟫
  have hΨ_bound : ∀ ω s, |Ψ (H ω) s| ≤ α * (d : ℝ) * G_inf ^ 2 / ε := fun ω s ↦ by
    dsimp only [Ψ, H]; rw [abs_mul, abs_neg, abs_of_nonneg hα]
    have h_inner := abs_inner_le_card_mul' (∇ (globalObj f) (Z ω))
      ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (gradSample i (X ω i) (s i)) (Th ω (r - 1) i)) hG
      ((norm_ofLp_le_iff hG).mp (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))
      (abs_avg_hadamard_apply_le' hN _ _ hG
        (fun i j ↦ (abs_apply_le_norm_ofLp _ j).trans (hbound i (X ω i) (s i)))
        fun i j ↦ by
          have ht := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
            (β₁ := β₁) (β₂ := β₂) (K := K) (g := gR ω) hN hε (r - 1) i j
          rw [abs_of_nonneg ht.1]; exact ht.2)
    exact (mul_le_mul_of_nonneg_left h_inner hα).trans_eq (by ring)
  obtain ⟨hint_pred_raw, _, hdec⟩ := integral_step_decouple_of_range_bound hξ_meas hξ_indep
    hξ_ident hH (fun i ↦ not_mem_pastSampleSet_pred K (adapRound K r) (adapLocalStep_pos K r) i)
    (measurable_psi_a1 hN hsmooth hg_meas) (by positivity) hΨ_bound
  have hpred_eq : predTerm = fun ω ↦ Ψ (H ω) (fun i ↦ ξ ω (adapRound K r) (adapLocalStep K r) i) :=
    funext fun ω ↦ by
      dsimp only [predTerm, Ψ, H, Gf, X]; congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [flatG_realizedGrad_eq ξ hr i ω]
  have hint_pred : Integrable predTerm P := hpred_eq ▸ hint_pred_raw
  have hint_diff : Integrable diffTerm P := by
    have hm_d : Measurable diffTerm := ((continuous_inner.measurable.comp
      (((hglob.continuous_grad.measurable.comp hmeas_Z).prodMk
        ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_hadamard.comp
          ((hmeas_Gf i).prodMk ((hmeas_Th r i).sub (hmeas_Th (r - 1) i)))).const_smul
          (1 / (N : ℝ)))))).const_mul (- α))
    refine integrable_of_meas_bound' hm_d (α * (d : ℝ) * G_inf * (2 * G_inf / ε)) fun ω ↦ ?_
    dsimp only [diffTerm]; rw [abs_mul, abs_neg, abs_of_nonneg hα]
    have hin := abs_inner_le_card_mul' (∇ (globalObj f) (Z ω))
      ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (Gf ω i) (Th ω r i - Th ω (r - 1) i)) hG
      ((norm_ofLp_le_iff hG).mp (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))
      (abs_avg_hadamard_apply_le' hN _ _ hG
        (fun i j ↦ (abs_apply_le_norm_ofLp _ j).trans
          (norm_ofLp_flatG_le hG (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r i))
        (B := 2 / ε) fun i j ↦ abs_flatTheta_sub_le hN hε (gR ω) r (r - 1) i j)
    exact (mul_le_mul_of_nonneg_left hin hα).trans_eq (by ring)
  rw [hsplit_fun, integral_add hint_pred hint_diff, hpred_eq, hdec]
  let predExact : Ω → ℝ := fun ω ↦ - α * ⟪∇ (globalObj f) (Z ω),
    (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (X ω i)) (Th ω (r - 1) i)⟫
  have hdec_exact : (∫ ω, (∫ s, Ψ (H ω) s ∂Measure.pi D) ∂P) = ∫ ω, predExact ω ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      integral_psi_a1_eval hG hg_meas hunbiased hbound (Z ω) (X ω) (Th ω (r - 1)))
  rw [hdec_exact]
  have hint_predExact : Integrable predExact P := by
    have hm : Measurable predExact := (continuous_inner.measurable.comp
      ((hglob.continuous_grad.measurable.comp hmeas_Z).prodMk ((Finset.measurable_sum Finset.univ
        fun i _ ↦ measurable_hadamard.comp (((hsmooth i).continuous_grad.measurable.comp
          (hmeas_X i)).prodMk (hmeas_Th (r - 1) i))).const_smul (1 / (N : ℝ))))).const_mul (- α)
    refine integrable_of_meas_bound' hm (α * ((d : ℝ) * G_inf * (G_inf / ε))) fun ω ↦ ?_
    dsimp only [predExact]; rw [abs_mul, abs_neg, abs_of_nonneg hα]
    have hin := abs_inner_le_card_mul' (∇ (globalObj f) (Z ω))
      ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (X ω i)) (Th ω (r - 1) i)) hG
      ((norm_ofLp_le_iff hG).mp (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))
      (abs_avg_hadamard_apply_le' hN _ _ hG
        (fun i j ↦ (abs_apply_le_norm_ofLp _ j).trans (norm_ofLp_grad_le hG hg_meas hunbiased
          hbound i _))
        fun i j ↦ by
          have ht := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
            (β₁ := β₁) (β₂ := β₂) (K := K) (g := gR ω) hN hε (r - 1) i j
          rw [abs_of_nonneg ht.1]; exact ht.2)
    exact (mul_le_mul_of_nonneg_left hin hα).trans_eq (by ring)
  have hint_t1 := (integrable_norm_sq_flatZ_sub_flatXBar (P := P) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas r).const_mul (α * lam ^ 2 * L ^ 2 / (2 * ε))
  have hint_t2 := (integrable_norm_sq_hadamard_vecSqrt_flatThetaBar' (P := P) (mom := mom)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (K := K) (ξ := ξ)
    hN hK hε hg_meas hξ_meas ((Finset.measurable_sum Finset.univ fun i _ ↦
      (hsmooth i).continuous_grad.measurable.comp (hmeas_X i)).const_smul (1 / (N : ℝ)))
    (fun ω ↦ (norm_avg_sq_le _).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (g := fun _ ↦ (d : ℝ) * G_inf ^ 2) fun i _ ↦ norm_sq_le_card_mul_sq ((norm_ofLp_le_iff hG).mp
        (norm_ofLp_grad_le hG hg_meas hunbiased hbound i _))) (by positivity)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        one_div_mul_cancel hNpos.ne', one_mul]))) r).const_mul (α / (2 * lam ^ 2) - α / 2)
  have hint_t3 := (integrable_norm_sq_hadamard_vecSqrt_flatThetaBar' (P := P) (mom := mom)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (K := K) (ξ := ξ)
    hN hK hε hg_meas hξ_meas
    (hglob.continuous_grad.measurable.comp (measurable_flatXBar_all (mom := mom) (sync := sync)
      (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hg_meas hξ_meas r))
    (fun ω ↦ norm_sq_le_card_mul_sq ((norm_ofLp_le_iff hG).mp
      (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))) r).const_mul (α / 2)
  have hint_t4 := (integrable_avg_norm_sq_flatXBar_sub_flatX (P := P) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas r).const_mul (α * L ^ 2 / (2 * ε))
  have hint_t5 := (integrable_sum_client_l1_vHat_range' (P := P) (ε := ε) (G_inf := G_inf)
    (measurable_flatVHat_all hK hg_meas hξ_meas (r - 1))
    (fun _ ↦ measurable_flatVHatBar_all hK hg_meas hξ_meas (r - 1))
    (fun ω i j ↦ flatVHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) (r - 1) i j)
    (fun ω _ j ↦ flatVHatBar_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG
      (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) (r - 1) j)).const_mul
    (α * G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3))
  have hint_t6 := (integrable_sum_client_l1_flatVHat_diff' (P := P) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas r (r - 1)).const_mul
    (α * G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3))
  have hpt : ∀ ω : Ω, predExact ω + diffTerm ω ≤
      (α * lam ^ 2 * L ^ 2 / (2 * ε)) * ‖Z ω - XB ω‖ ^ 2 +
      (α / (2 * lam ^ 2) - α / 2) *
        ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) (X ω i)) (vecSqrt (ThB ω))‖ ^ 2 -
      (α / 2) * ‖hadamard (∇ (globalObj f) (XB ω)) (vecSqrt (ThB ω))‖ ^ 2 +
      (α * L ^ 2 / (2 * ε)) * ((1 / (N : ℝ)) * ∑ i : Fin N, ‖XB ω - X ω i‖ ^ 2) +
      (α * G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) * (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0
        α β₁ β₂ ε K (gR ω) (r - 1) i - flatVHatBar mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1)).ofLp‖) +
      (α * G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) * (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0
        α β₁ β₂ ε K (gR ω) r i - flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i).ofLp‖) :=
    fun ω ↦ by
      let g_avg : EuclideanSpace ℝ (Fin d) := (1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) (X ω i)
      let sqThB : EuclideanSpace ℝ (Fin d) := vecSqrt (ThB ω)
      have hThB_nn : ∀ j, 0 ≤ ThB ω j := fun j ↦ (flatThetaBar_nonneg_and_le hN hε (r - 1) j).1
      have hsqThB_bd : ∀ j, |sqThB j| ≤ 1 / Real.sqrt ε := fun j ↦ by
        have h := sqrt_flatThetaBar_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
          (β₁ := β₁) (β₂ := β₂) (K := K) (g := gR ω) hN hε (r - 1) j
        rw [abs_of_nonneg h.1]; exact h.2
      have hpred_split : predExact ω = - α * ⟪∇ (globalObj f) (XB ω), hadamard g_avg (ThB ω)⟫ -
          α * ⟪∇ (globalObj f) (Z ω) - ∇ (globalObj f) (XB ω), hadamard g_avg (ThB ω)⟫ -
          α * ⟪∇ (globalObj f) (Z ω),
            (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (X ω i)) (Th ω (r - 1) i - ThB ω)⟫ := by
        have hv : (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (X ω i)) (Th ω (r - 1) i) =
            hadamard g_avg (ThB ω) +
            (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (X ω i)) (Th ω (r - 1) i - ThB ω) := by
          ext j; simp only [g_avg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
            hadamard_apply, PiLp.sub_apply]
          rw [mul_assoc, Finset.sum_mul, ← mul_add, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        dsimp only [predExact]; rw [hv, inner_add_right,
          ← sub_add_cancel (∇ (globalObj f) (Z ω)) (∇ (globalObj f) (XB ω)), inner_add_left,
          add_sub_cancel_right]; ring
      have hA112 : - α * ⟪∇ (globalObj f) (Z ω) - ∇ (globalObj f) (XB ω), hadamard g_avg (ThB ω)⟫ ≤
          (α * lam ^ 2 * L ^ 2 / (2 * ε)) * ‖Z ω - XB ω‖ ^ 2 +
          (α / (2 * lam ^ 2)) * ‖hadamard g_avg sqThB‖ ^ 2 := by
        rw [inner_hadamard_vecSqrt_eq hThB_nn]
        have h_eq : - α * ⟪hadamard (∇ (globalObj f) (Z ω) - ∇ (globalObj f) (XB ω)) sqThB,
            hadamard g_avg sqThB⟫ = α * ⟪-(hadamard (∇ (globalObj f) (Z ω) -
            ∇ (globalObj f) (XB ω)) sqThB), hadamard g_avg sqThB⟫ := by rw [inner_neg_left]; ring
        dsimp only [sqThB] at h_eq; rw [h_eq]
        have hin := inner_le_add_div (-(hadamard (∇ (globalObj f) (Z ω) -
          ∇ (globalObj f) (XB ω)) sqThB)) (hadamard g_avg sqThB) hlam.ne'
        rw [norm_neg] at hin
        have hhad : ‖hadamard (∇ (globalObj f) (Z ω) - ∇ (globalObj f) (XB ω)) sqThB‖ ^ 2 ≤
            (1 / ε) * (L ^ 2 * ‖Z ω - XB ω‖ ^ 2) := by
          refine (norm_hadamard_sq_le_of_abs_le _ _ (by positivity) hsqThB_bd).trans ?_
          rw [one_div_pow, Real.sq_sqrt hε.le]
          exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
            (hglob.lipschitz (Z ω) (XB ω)) 2).trans_eq (mul_pow ..)) (by positivity)
        have hstep := mul_le_mul_of_nonneg_left hin hα
        have hbd1 : α * ((lam ^ 2 / 2) *
            ‖hadamard (∇ (globalObj f) (Z ω) - ∇ (globalObj f) (XB ω)) sqThB‖ ^ 2) ≤
            (α * lam ^ 2 * L ^ 2 / (2 * ε)) * ‖Z ω - XB ω‖ ^ 2 :=
          ((mul_le_mul_of_nonneg_left hhad (mul_nonneg hα (div_nonneg (sq_nonneg lam) zero_le_two)))
            |>.trans_eq (by ring)).trans_eq' (by ring)
        linarith [show α * ((1 / (2 * lam ^ 2)) * ‖hadamard g_avg sqThB‖ ^ 2) =
          (α / (2 * lam ^ 2)) * ‖hadamard g_avg sqThB‖ ^ 2 by ring]
      have hA111 : - α * ⟪∇ (globalObj f) (XB ω), hadamard g_avg (ThB ω)⟫ ≤
          - (α / 2) * ‖hadamard (∇ (globalObj f) (XB ω)) sqThB‖ ^ 2 -
          (α / 2) * ‖hadamard g_avg sqThB‖ ^ 2 +
          (α * L ^ 2 / (2 * ε)) * ((1 / (N : ℝ)) * ∑ i : Fin N, ‖XB ω - X ω i‖ ^ 2) := by
        rw [inner_hadamard_vecSqrt_eq hThB_nn, inner_eq_half_norm_sq]
        have hdiff_grad : ‖hadamard (∇ (globalObj f) (XB ω)) sqThB - hadamard g_avg sqThB‖ ^ 2 ≤
            (L ^ 2 / ε) * ((1 / (N : ℝ)) * ∑ i : Fin N, ‖XB ω - X ω i‖ ^ 2) := by
          have hsub_eq : hadamard (∇ (globalObj f) (XB ω)) sqThB - hadamard g_avg sqThB =
              hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
                (∇ (f i) (XB ω) - ∇ (f i) (X ω i))) sqThB := by
            ext j; simp only [g_avg, gradient_globalObj hdiff, PiLp.sub_apply, PiLp.smul_apply,
              smul_eq_mul, euclid_sum_apply, hadamard_apply, Finset.sum_sub_distrib]; ring
          rw [hsub_eq]
          refine (norm_hadamard_sq_le_of_abs_le _ _ (by positivity) hsqThB_bd).trans ?_
          rw [one_div_pow, Real.sq_sqrt hε.le]
          refine (mul_le_mul_of_nonneg_left ((norm_avg_sq_le _).trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
              ((hsmooth i).lipschitz (XB ω) (X ω i)) 2).trans_eq (mul_pow ..)) (by positivity)))
            (by positivity)).trans_eq (by rw [← Finset.mul_sum]; ring)
        have hsc := (mul_le_mul_of_nonneg_left hdiff_grad (div_nonneg hα zero_le_two)).trans_eq
          (by ring : α / 2 * (L ^ 2 / ε * ((1 / (N : ℝ)) * ∑ i : Fin N, ‖XB ω - X ω i‖ ^ 2)) =
            (α * L ^ 2 / (2 * ε)) * ((1 / (N : ℝ)) * ∑ i : Fin N, ‖XB ω - X ω i‖ ^ 2))
        dsimp only [sqThB] at hsc ⊢; linarith
      have hg_z : ∀ j : Fin d, |∇ (globalObj f) (Z ω) j| ≤ G_inf :=
        (norm_ofLp_le_iff hG).mp (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _)
      have hA12 : - α * ⟪∇ (globalObj f) (Z ω),
          (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (∇ (f i) (X ω i)) (Th ω (r - 1) i - ThB ω)⟫ ≤
          (α * G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
            (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i -
              flatVHatBar mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1)).ofLp‖) := by
        have habs := abs_avg_hadamard_inner_l1_le' hN (∇ (globalObj f) (Z ω))
          (fun i ↦ ∇ (f i) (X ω i)) (fun i ↦ Th ω (r - 1) i - ThB ω)
          (fun i ↦ flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i -
            flatVHatBar mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1)) hG hG hg_z
          (fun i j ↦ (norm_ofLp_le_iff hG).mp (norm_ofLp_grad_le hG hg_meas hunbiased hbound i _) j)
          (fun i ↦ norm_l1_flatTheta_sub_bar_le hN hε (r - 1) i)
        refine (le_abs_self _).trans ?_; rw [abs_mul, abs_neg, abs_of_nonneg hα]
        exact (mul_le_mul_of_nonneg_left habs hα).trans_eq (by ring)
      have hA13 : diffTerm ω ≤ (α * G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
            (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) r i -
              flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i).ofLp‖) := by
        have habs := abs_avg_hadamard_inner_l1_le' hN (∇ (globalObj f) (Z ω)) (Gf ω)
          (fun i ↦ Th ω r i - Th ω (r - 1) i)
          (fun i ↦ flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) r i -
            flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i) hG hG hg_z
          (fun i j ↦ (abs_apply_le_norm_ofLp _ j).trans
            (norm_ofLp_flatG_le hG (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r i))
          (fun i ↦ by
            dsimp only [Th]; rw [norm_toLp_one_sub_comm (flatTheta _ _ _ _ _ _ _ _ _ r i)]
            exact norm_l1_flatTheta_sub_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
              (β₁ := β₁) (β₂ := β₂) (K := K) hN hε (r - 1) r i)
        refine (le_abs_self _).trans ?_
        dsimp only [diffTerm]; rw [abs_mul, abs_neg, abs_of_nonneg hα]
        exact (mul_le_mul_of_nonneg_left habs hα).trans_eq (by ring)
      linarith [hpred_split, hA112, hA111, hA12, hA13]
  have h12 := integrable_fun_add hint_t1 hint_t2
  have h123 := integrable_fun_sub h12 hint_t3
  have h1234 := integrable_fun_add h123 hint_t4
  have h12345 := integrable_fun_add h1234 hint_t5
  have hmono := integral_mono (integrable_fun_add hint_predExact hint_diff)
    (integrable_fun_add h12345 hint_t6) hpt
  rw [integral_add hint_predExact hint_diff, integral_add h12345 hint_t6,
    integral_add h1234 hint_t5, integral_add h123 hint_t4, integral_sub h12 hint_t3,
    integral_add hint_t1 hint_t2] at hmono
  simp_rw [integral_const_mul] at hmono
  exact hmono.trans_eq (by
    rw [← integral_const_mul (1 / (N : ℝ))]
    dsimp only [gR, Z, XB, X, ThB]; simp only [Pi.smul_apply, Function.comp_apply])

end A1Bound

/-! ### 3. Terms `A2`, `A4`, and Combined Momentum-Difference Inner-Product Bound -/

section A2A4AndMomentumDiff
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {L G_inf : ℝ}

private theorem avg_hadamard_inner_integral_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hα : 0 ≤ α) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) (sgn : ℝ) (hsgn : |sgn| = 1)
    {a b v : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    (ha_m : ∀ i, Measurable fun ω ↦ a ω i) (hb_m : ∀ i, Measurable fun ω ↦ b ω i)
    {A B C : ℝ} (hA : 0 ≤ A) (ha_bd : ∀ ω i j, |a ω i j| ≤ A) (hb_bd : ∀ ω i j, |b ω i j| ≤ B)
    (hb_l1 : ∀ ω i, ‖WithLp.toLp 1 (b ω i).ofLp‖ ≤ C * ‖WithLp.toLp 1 (v ω i).ofLp‖)
    (hv_int : Integrable (fun ω ↦ ∑ i : Fin N, ‖WithLp.toLp 1 (v ω i).ofLp‖) P) :
    (sgn * (α * β₁ / (1 - β₁))) * (∫ ω, ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
      (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (a ω i) (b ω i)⟫ ∂P) ≤
      (α * β₁ / (1 - β₁)) * ((G_inf * A * C / (N : ℝ)) *
        ∫ ω, ∑ i : Fin N, ‖WithLp.toLp 1 (v ω i).ofLp‖ ∂P) := by
  have hc1 : 0 ≤ α * β₁ / (1 - β₁) := div_nonneg (mul_nonneg hα hβ₁0) (sub_nonneg.mpr hβ₁1.le)
  have hm_lhs : Measurable fun ω ↦ sgn * ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
      (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (a ω i) (b ω i)⟫ :=
    (continuous_inner.measurable.comp
      (((hasLipschitzGrad_globalObj hN hsmooth).continuous_grad.measurable.comp
        (measurable_flatZ_all hN hK hg_meas hξ_meas r)).prodMk
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_hadamard.comp ((ha_m i).prodMk (hb_m i))).const_smul (1 / (N : ℝ))))).const_mul
      sgn
  have hint_lhs : Integrable (fun ω ↦ sgn * ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
      (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (a ω i) (b ω i)⟫) P :=
    integrable_of_meas_bound' hm_lhs ((d : ℝ) * G_inf * (A * B)) fun ω ↦ by
      rw [abs_mul, hsgn, one_mul]
      exact abs_inner_le_card_mul' _ _ hG ((norm_ofLp_le_iff hG).mp
        (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))
        (abs_avg_hadamard_apply_le' hN _ _ hA (ha_bd ω) (hb_bd ω))
  have hmono := integral_mono hint_lhs (hv_int.const_mul (G_inf * A * C / (N : ℝ))) fun ω ↦ by
    have habs := abs_avg_hadamard_inner_l1_le' hN
      (∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r))
      (a ω) (b ω) (v ω) hG hA
      ((norm_ofLp_le_iff hG).mp (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))
      (ha_bd ω) (hb_l1 ω)
    calc sgn * ⟪_, _⟫ ≤ |sgn * ⟪_, _⟫| := le_abs_self _
      _ = |⟪_, _⟫| := by rw [abs_mul, hsgn, one_mul]
      _ ≤ _ := habs
  rw [integral_const_mul, integral_const_mul] at hmono
  calc (sgn * (α * β₁ / (1 - β₁))) * ∫ ω, _ ∂P
      = (α * β₁ / (1 - β₁)) * (sgn * ∫ ω, _ ∂P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono hc1

/-- Expected bound for term `A2` (`6-Appendix.tex:500-512`) uniformly across `K`, `mom`, `sync`. -/
theorem expected_A2_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hα : 0 ≤ α) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    (α * β₁ / (1 - β₁)) * (∫ ω, ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
      (1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatM mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
            flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)⟫ ∂P) ≤
      (α * β₁ * G_inf ^ 2 / (2 * (1 - β₁) * (N : ℝ) * ε ^ 3)) *
        (∫ ω, (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i).ofLp‖) ∂P) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  let gR := fun ω ↦ realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)
  have hbd := avg_hadamard_inner_integral_le (P := P) (D := D) (f := f) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₁0 hβ₁1 hα hG hsmooth hg_meas hunbiased hbound hξ_meas r 1 abs_one
    (a := fun ω i ↦ flatM mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i)
    (b := fun ω i ↦ flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i -
      flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i)
    (v := fun ω i ↦ flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) r i -
      flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i)
    (A := G_inf) (B := 2 / ε) (C := 1 / (2 * ε ^ 3))
    (measurable_flatM_all hK hg_meas hξ_meas (r - 1))
    (fun i ↦ (measurable_flatTheta_all hK hg_meas hξ_meas (r - 1) i).sub
      (measurable_flatTheta_all hK hg_meas hξ_meas r i))
    hG (fun ω i j ↦ abs_flatM_le hN hβ₁0 hβ₁1 hG
      (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) (r - 1) i j)
    (fun ω i j ↦ abs_flatTheta_sub_le hN hε (gR ω) (r - 1) r i j)
    (fun ω i ↦ norm_l1_flatTheta_sub_le hN hε (r - 1) r i)
    (integrable_sum_client_l1_flatVHat_diff' hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas
      r (r - 1))
  rw [one_mul] at hbd; refine hbd.trans_eq ?_
  dsimp only [gR]; field_simp [hNpos.ne', hε.ne', (sub_pos.mpr hβ₁1).ne']

/-- Expected bound for term `A4` (`6-Appendix.tex:605-617`) uniformly across `K`, `mom`, `sync`. -/
theorem expected_A4_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hα : 0 ≤ α) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    - (α * β₁ / (1 - β₁)) * (∫ ω, ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
      (1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (localM mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
              (adapRound K r) (adapLocalStep K r - 1) i -
            flatM mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
            localEta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
              (adapRound K r) (adapLocalStep K r - 1) i)⟫ ∂P) ≤
      (α * β₁ * G_inf ^ 2 / ((1 - β₁) * (N : ℝ) * ε ^ 3)) *
        (∫ ω, (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          localVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
            (adapRound K r) (adapLocalStep K r - 1) i).ofLp‖) ∂P) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  let gR := fun ω ↦ realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)
  let t := adapRound K r; let km1 := adapLocalStep K r - 1
  have hbd := avg_hadamard_inner_integral_le (P := P) (D := D) (f := f) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₁0 hβ₁1 hα hG hsmooth hg_meas hunbiased hbound hξ_meas r (-1) (by simp)
    (a := fun ω i ↦ localM mom sync x0 α β₁ β₂ ε K (gR ω) t km1 i -
      flatM mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i)
    (b := fun ω i ↦ flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i -
      localEta mom sync x0 α β₁ β₂ ε K (gR ω) t km1 i)
    (v := fun ω i ↦ flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) r i -
      localVHat mom sync x0 α β₁ β₂ ε K (gR ω) t km1 i)
    (A := 2 * G_inf) (B := 2 / ε) (C := 1 / (2 * ε ^ 3))
    (fun i ↦ ((factorsThroughSamples_localM hg_meas ξ t km1 i).measurable hξ_meas).sub
      (measurable_flatM_all hK hg_meas hξ_meas (r - 1) i))
    (fun i ↦ (measurable_flatTheta_all hK hg_meas hξ_meas r i).sub
      (measurable_vecInvSqrt.comp
        ((factorsThroughSamples_localVHat hg_meas ξ t km1 i).measurable hξ_meas)))
    (by positivity)
    (fun ω i j ↦ ((abs_sub _ _).trans (add_le_add
      (abs_localM_le hN hβ₁0 hβ₁1 hG (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) t km1 i j)
      (abs_flatM_le hN hβ₁0 hβ₁1 hG
        (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) (r - 1) i j))).trans_eq
      (two_mul G_inf).symm)
    (fun ω i j ↦ by
      rw [PiLp.sub_apply]
      exact (abs_sub_le_two_mul (1 / ε) (flatTheta_nonneg_and_le hN hε r i j)
        (localEta_nonneg_and_le hN hε t km1 i j)).trans_eq (by ring))
    (fun ω i ↦ norm_l1_flatTheta_sub_localEta_le hN hε r t km1 i)
    (integrable_sum_client_l1_vHat_range' (measurable_flatVHat_all hK hg_meas hξ_meas r)
      (fun i ↦ (factorsThroughSamples_localVHat hg_meas ξ t km1 i).measurable hξ_meas)
      (fun ω i j ↦ flatVHat_bounds hN hβ₂0 hβ₂1 hε hεG
        (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r i j)
      (fun ω i j ↦ localVHat_bounds hN hβ₂0 hβ₂1 hε hεG
        (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) t km1 i j))
  refine (le_of_eq (show - (α * β₁ / (1 - β₁)) * _ = (-1 * (α * β₁ / (1 - β₁))) * _ by
    rw [neg_one_mul, neg_mul])).trans (hbd.trans_eq ?_)
  dsimp only [t, km1, gR]; field_simp [hNpos.ne', hε.ne', (sub_pos.mpr hβ₁1).ne']

/-- Combined stochastic inner-product bound for `flatMomentumDiff` uniformly across `K`, `mom`,
and `sync`. -/
theorem expected_momentumDiff_inner_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    (∫ ω, ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
      flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r⟫ ∂P) ≤
      G_inf * (∫ ω, ‖WithLp.toLp 1 (flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r).ofLp‖ ∂P) := by
  let gR := fun ω ↦ realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)
  let B : ℝ := |α * β₁ / (1 - β₁)| * (2 * (d : ℝ) * G_inf / ε)
  have hint_lhs : Integrable (fun ω ↦ ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r),
      flatMomentumDiff mom sync x0 α β₁ β₂ ε K (gR ω) r⟫) P :=
    integrable_of_meas_bound' (continuous_inner.measurable.comp
      (((hasLipschitzGrad_globalObj hN hsmooth).continuous_grad.measurable.comp
        (measurable_flatZ_all hN hK hg_meas hξ_meas r)).prodMk
        (measurable_flatMomentumDiff_all hK hg_meas hξ_meas r))) (G_inf * B) fun ω ↦
      (abs_inner_le_inf_mul_l1' _ _ ((norm_ofLp_le_iff hG).mp
        (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))).trans
        (mul_le_mul_of_nonneg_left (norm_l1_flatMomentumDiff_le_bound' (mom := mom) (sync := sync)
          (x0 := x0) (α := α) (β₂ := β₂) (K := K) hN hβ₁0 hβ₁1 hε hG
          (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r) hG)
  have hint_rhs : Integrable (fun ω ↦ G_inf *
      ‖WithLp.toLp 1 (flatMomentumDiff mom sync x0 α β₁ β₂ ε K (gR ω) r).ofLp‖) P :=
    (integrable_of_meas_bound'
      (measurable_toLp_one' (measurable_flatMomentumDiff_all hK hg_meas hξ_meas r)) B fun ω ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact norm_l1_flatMomentumDiff_le_bound' (mom := mom) (sync := sync) (x0 := x0) (α := α)
          (β₂ := β₂) (K := K) hN hβ₁0 hβ₁1 hε hG
          (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r).const_mul G_inf
  have hmono := integral_mono hint_lhs hint_rhs fun ω ↦ (le_abs_self _).trans
    (abs_inner_le_inf_mul_l1' _ _ ((norm_ofLp_le_iff hG).mp
      (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _)))
  rwa [integral_const_mul] at hmono

end A2A4AndMomentumDiff

/-! ### 4. Term `A3`: One-Step Second-Order Smoothness Bound -/

section A3Bound
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {L G_inf σ mu : ℝ}

/-- Sharpened expected smoothness bound `(L / 2) * E[‖flatZ (r + 1) - flatZ r‖ ^ 2]` retaining the
step-size-increment stochastic gradient norm and `‖flatMomentumDiff ... r‖ ^ 2`. -/
theorem expected_A3_sharp_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hmu : 0 < mu)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    {r : ℕ} (hr : 1 ≤ r) :
    (L / 2) * (∫ ω, ‖flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r + 1) -
      flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) ≤
      (L / 2) * (1 + mu) * (∫ ω, ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) +
      (L / 2) * (1 + 1 / mu) * α ^ 2 *
        ((4 / ε) * (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
            ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
          (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) +
        (G_inf ^ 2 / ((N : ℝ) * ε ^ 6)) *
          (∫ ω, (∑ i : Fin N, ‖flatVHat mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
            flatVHatBar mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)‖ ^ 2) ∂P) +
        2 * (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) +
        2 * (∫ ω, ‖(1 / (N : ℝ)) • ∑ i : Fin N,
          hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
            (flatTheta mom sync x0 α β₁ β₂ ε K
                (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
              flatTheta mom sync x0 α β₁ β₂ ε K
                (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2 ∂P)) := by
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  have hL0 : 0 ≤ L := (hasLipschitzGrad_globalObj hN hsmooth).nonneg
  let gR := fun ω ↦ realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)
  have hint_m_base := integrable_norm_sq_flatMomentumDiff' (P := P) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas r
  have hint_g_base := integrable_norm_sq_avg_hadamard_bound' (P := P) hN
    (a := fun ω i ↦ flatG K (gR ω) r i)
    (b := fun ω i ↦ flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i)
    (B := 1 / ε)
    (measurable_flatG_all hg_meas hξ_meas r) (measurable_flatTheta_all hK hg_meas hξ_meas r) hG
    (fun ω i j ↦ (abs_apply_le_norm_ofLp _ j).trans
      (norm_ofLp_flatG_le hG (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r i))
    (fun ω i j ↦ by
      have ht := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (K := K) (g := gR ω) hN hε r i j
      rw [abs_of_nonneg ht.1]; exact ht.2)
  have hint_z : Integrable (fun ω ↦ ‖flatZ mom sync x0 α β₁ β₂ ε K (gR ω) (r + 1) -
      flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r‖ ^ 2) P := by
    refine (integrable_fun_add (hint_m_base.const_mul 2)
      (hint_g_base.const_mul (2 * α ^ 2))).mono'
      ((((measurable_flatZ_all (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
        (β₂ := β₂) (ε := ε) hN hK hg_meas hξ_meas (r + 1)).sub (measurable_flatZ_all
        (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε)
        hN hK hg_meas hξ_meas r)).norm.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), flatZ_add_one_sub hN hK hβ₁1.ne hr, add_comm]
    refine (norm_add_sq_le_two _ _).trans_eq ?_
    rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hint_m := hint_m_base.const_mul (1 + mu)
  have hint_g := hint_g_base.const_mul ((1 + 1 / mu) * α ^ 2)
  have hpt : ∀ ω : Ω, ‖flatZ mom sync x0 α β₁ β₂ ε K (gR ω) (r + 1) -
      flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r‖ ^ 2 ≤
      (1 + mu) * ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K (gR ω) r‖ ^ 2 +
      ((1 + 1 / mu) * α ^ 2) * ‖(1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (gR ω) r i) (flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i)‖ ^ 2 :=
    fun ω ↦ by
      rw [flatZ_add_one_sub hN hK hβ₁1.ne hr, add_comm]
      refine (norm_add_sq_le _ _ hmu).trans_eq ?_
      rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hmono := integral_mono hint_z (integrable_fun_add hint_m hint_g) hpt
  rw [integral_add hint_m hint_g, integral_const_mul, integral_const_mul] at hmono
  have h2 := expected_norm_sq_avg_hadamard_flatG_flatTheta_le_with_diff (P := P) (D := D) (f := f)
    (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K)
    (gradSample := gradSample) (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ)
    hN hK hβ₂0 hβ₂1 hε hεG hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hr
  have hc_g : 0 ≤ (L / 2) * (1 + 1 / mu) * α ^ 2 := by positivity
  have hA3_base : (L / 2) * ∫ ω, ‖flatZ mom sync x0 α β₁ β₂ ε K (gR ω) (r + 1) -
      flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r‖ ^ 2 ∂P ≤
      (L / 2) * (1 + mu) * ∫ ω, ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K (gR ω) r‖ ^ 2 ∂P +
      (L / 2) * (1 + 1 / mu) * α ^ 2 * ∫ ω, ‖(1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (gR ω) r i) (flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i)‖ ^ 2 ∂P :=
    (mul_le_mul_of_nonneg_left hmono (div_nonneg hL0 zero_le_two)).trans_eq (by ring)
  linarith [hA3_base, mul_le_mul_of_nonneg_left h2 hc_g]

/-- Expected smoothness bound for term `A3` (`6-Appendix.tex:514-602`) in terms of the
step-to-step second-moment variation `flatVHat ... r i - flatVHat ... (r - 1) i`. -/
theorem expected_A3_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hmu : 0 < mu)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    {r : ℕ} (hr : 1 ≤ r) :
    (L / 2) * (∫ ω, ‖flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r + 1) -
      flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) ≤
      (L / 2) * (1 + mu) * (∫ ω, ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) +
      (L / 2) * (1 + 1 / mu) * α ^ 2 *
        ((4 / ε) * (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
            ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
          (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) +
        (G_inf ^ 2 / ((N : ℝ) * ε ^ 6)) *
          (∫ ω, (∑ i : Fin N, ‖flatVHat mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
            flatVHatBar mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)‖ ^ 2) ∂P) +
        2 * (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) +
        (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 6)) *
          (∫ ω, (∑ i : Fin N, ‖flatVHat mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
            flatVHat mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i‖ ^ 2) ∂P)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  have hL0 : 0 ≤ L := (hasLipschitzGrad_globalObj hN hsmooth).nonneg
  let gR := fun ω ↦ realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)
  have hsharp := expected_A3_sharp_le (P := P) (D := D) (f := f) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (gradSample := gradSample)
    (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ) (mu := mu)
    hN hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hmu hsmooth hg_meas hunbiased hvar hbound hξ_meas
    hξ_indep hξ_ident hr
  have hint_diff := (integrable_norm_sq_avg_hadamard_bound' (P := P) hN
    (a := fun ω i ↦ flatG K (gR ω) r i)
    (b := fun ω i ↦ flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i -
      flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i)
    (B := 2 / ε) (measurable_flatG_all hg_meas hξ_meas r)
    (fun i ↦ (measurable_flatTheta_all hK hg_meas hξ_meas r i).sub
      (measurable_flatTheta_all hK hg_meas hξ_meas (r - 1) i))
    hG (fun ω i j ↦ (abs_apply_le_norm_ofLp _ j).trans
      (norm_ofLp_flatG_le hG (bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r i))
    (fun ω i j ↦ abs_flatTheta_sub_le hN hε (gR ω) r (r - 1) i j)).const_mul 2
  have hint_v := (integrable_sum_client_sq_flatVHat_diff' (P := P) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas r (r - 1)).const_mul
    (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 6))
  have hpt : ∀ ω : Ω, 2 * ‖(1 / (N : ℝ)) • ∑ i : Fin N, hadamard (flatG K (gR ω) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i -
          flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i)‖ ^ 2 ≤
      (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 6)) * (∑ i : Fin N,
        ‖flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) r i -
          flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i‖ ^ 2) := fun ω ↦ by
    have hbd_r := bdRealized' mom sync x0 α β₁ β₂ ε K ξ hbound ω
    have hsum_bd : ∑ i : Fin N, ‖hadamard (flatG K (gR ω) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i -
            flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i)‖ ^ 2 ≤
        ∑ i : Fin N, G_inf ^ 2 * ((1 / (4 * ε ^ 6)) *
          ‖flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) r i -
            flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [show hadamard (flatG K (gR ω) r i) (flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i -
          flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i) =
        hadamard (flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i -
          flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i) (flatG K (gR ω) r i) from by
        ext j; simp [hadamard_apply, mul_comm]]
      refine (norm_hadamard_sq_le_of_abs_le _ _ hG fun j ↦ (abs_apply_le_norm_ofLp _ j).trans
        (norm_ofLp_flatG_le hG hbd_r r i)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      rw [norm_sub_rev (flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) r i)]
      exact norm_sq_flatTheta_sub_le hN hε r (r - 1) i
    calc 2 * ‖(1 / (N : ℝ)) • ∑ i : Fin N, hadamard (flatG K (gR ω) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i -
            flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i)‖ ^ 2
        ≤ 2 * ((1 / (N : ℝ)) * ∑ i : Fin N, ‖hadamard (flatG K (gR ω) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i -
            flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_avg_sq_le _) zero_le_two
      _ ≤ 2 * ((1 / (N : ℝ)) * ∑ i : Fin N, G_inf ^ 2 * ((1 / (4 * ε ^ 6)) *
            ‖flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) r i -
              flatVHat mom sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_bd (by positivity)) zero_le_two
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp [hNpos.ne', hε.ne']; ring
  have h2 := integral_mono hint_diff hint_v hpt
  rw [integral_const_mul, integral_const_mul] at h2
  have hc_g : 0 ≤ (L / 2) * (1 + 1 / mu) * α ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg hL0 zero_le_two) (by positivity)) (sq_nonneg _)
  linarith [hsharp, mul_le_mul_of_nonneg_left h2 hc_g]

end A3Bound

end Papers.arxiv_2309_09719
