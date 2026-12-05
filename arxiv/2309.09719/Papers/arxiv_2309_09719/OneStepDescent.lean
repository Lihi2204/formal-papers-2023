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

public import Papers.arxiv_2309_09719.OneStepTerms

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# FedLALR One-Step and Cumulative Expected Descent

Formalizes the one-step expected descent inequality (`expected_one_step_flatZ_descent`), the
sharpened step-wise gradient-norm-squared bound (`expected_grad_norm_sq_step_sharp_le`,
`6-Appendix.tex:249-303`, `6-Appendix-3.tex:41-55`), and the cumulative averaged descent bound
for `mom = .syncAverage` (`expected_avg_grad_norm_sq_syncAverage_le`, `6-Appendix.tex:305-387`,
`6-Appendix-3.tex:57-137`) of Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong
Sun, and Dacheng Tao, *"FedLALR: Client-Specific Adaptive Learning Rates Achieve Linear Speedup
for Non-IID Data"* (`arXiv:2309.09719v1`), under standard Lean axioms, uniformly for arbitrary
positive local-step schedules `K : ℕ → ℕ` and arbitrary `sync : SecondMomentSync`.

## Main declarations

- `expected_one_step_flatZ_descent`: general one-step descent in terms of `lam > 0` and `mu > 0`.
- `expected_grad_norm_sq_step_sharp_le`: sharpened step-wise bound specialized to `lam = 2`,
  `mu = 4` under `20 * L * α ≤ 3 * ε`.
- `expected_avg_grad_norm_sq_syncAverage_le`: finite-`T` cumulative averaged gradient-norm
  squared bound for `mom = .syncAverage` uniformly over `K` and `sync`.

## Source correspondence

- `6-Appendix.tex:249-387`, `6-Appendix-3.tex:41-137`: `expected_one_step_flatZ_descent`,
  `expected_grad_norm_sq_step_sharp_le`, `expected_avg_grad_norm_sq_syncAverage_le`.

## Formalization Notes

- In `6-Appendix.tex:273, 291, 308`, `ε ^ 2` appears in the denominator of the `‖Z_r - X̄_r‖ ^
  2` and
  `‖X̄_r - X_{r,i}‖ ^ 2` coefficients where A1.1 (`6-Appendix.tex:439, 452`) gives `ε`; we state
  the sharp `ε` denominator proved by A1.1.
- For `mom = .syncAverage`, combining `A2` and `A4` via `flatMomentumDiff` removes the spurious
  dispersion term of `6-Appendix.tex:616` and sharpens the `B4`/`B5` coefficients.
-/

public section

namespace Papers.arxiv_2309_09719

open MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### 1. Internal Integrability and Norm Helpers for Section 5 -/

section DescentHelpers
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {L G_inf : ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem bdRealized''
    (mom : MomentumStrategy) (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin d))
    (α β₁ β₂ ε : ℝ) (K : ℕ → ℕ) (ξ : Ω → ℕ → ℕ → Fin N → Ξ)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf) (ω : Ω) :
    IsBoundedTrajectoryGrad
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) G_inf :=
  isBoundedTrajectoryGrad_realizedGrad (mom := mom) (sync := sync) (x0 := x0)
    (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hbound (ξ ω)

private theorem integrable_fun_add' {α' : Type*} [MeasurableSpace α'] {μ : Measure α'}
    {g₁ g₂ : α' → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ) :
    Integrable (fun x ↦ g₁ x + g₂ x) μ := h₁.add h₂

private theorem integrable_of_meas_bound'' {H : Ω → ℝ} (hH : Measurable H) (B : ℝ)
    (hB : ∀ ω, |H ω| ≤ B) : Integrable H P :=
  Integrable.of_bound hH.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hB ω)

private theorem integrable_and_integral_Icc'' {M : ℕ} {H : ℕ → Ω → ℝ}
    (hH : ∀ r, Integrable (H r) P) :
    Integrable (fun ω ↦ ∑ r ∈ Finset.Icc 1 M, H r ω) P ∧
      (∫ ω, (∑ r ∈ Finset.Icc 1 M, H r ω) ∂P) = ∑ r ∈ Finset.Icc 1 M, ∫ ω, H r ω ∂P := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r; simp [Finset.mem_Icc]; omega
    simp_rw [hset, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]
    exact ⟨(hH (m + 1)).add ih.1, (integral_add (hH (m + 1)) ih.1).trans (by rw [ih.2])⟩

private theorem measurable_toLp_one'' {E_dom : Type*} [MeasurableSpace E_dom]
    {u : E_dom → EuclideanSpace ℝ (Fin d)} (hu : Measurable u) :
    Measurable fun ω ↦ ‖WithLp.toLp 1 (u ω).ofLp‖ := by
  have hfn : (fun ω ↦ ‖WithLp.toLp 1 (u ω).ofLp‖) = fun ω ↦ ∑ j : Fin d, |u ω j| :=
    funext fun ω ↦ by rw [norm_toLp_one_eq_sum]
  rw [hfn]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((EuclideanSpace.proj j).continuous.measurable.comp hu).norm

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem abs_inner_le_inf_mul_l1'' (u v : EuclideanSpace ℝ (Fin d))
    {U : ℝ} (hu : ∀ j, |u j| ≤ U) :
    |⟪u, v⟫| ≤ U * ‖WithLp.toLp 1 v.ofLp‖ := by
  rw [PiLp.inner_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)).trans_eq
    (by rw [← Finset.mul_sum, norm_toLp_one_eq_sum])
  exact (by simp only [RCLike.inner_apply, conj_trivial, abs_mul]; ring :
    |⟪u.ofLp j, v.ofLp j⟫| = |u.ofLp j| * |v.ofLp j|).trans_le
    (mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _))

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem abs_inner_le_card_mul'' (u v : EuclideanSpace ℝ (Fin d)) {U V : ℝ}
    (hU : 0 ≤ U) (hu : ∀ j, |u j| ≤ U) (hv : ∀ j, |v j| ≤ V) :
    |⟪u, v⟫| ≤ (d : ℝ) * U * V := by
  refine (abs_inner_le_inf_mul_l1'' u v hu).trans ?_
  have hl1 : ‖WithLp.toLp 1 v.ofLp‖ ≤ (d : ℝ) * V := by
    rw [norm_toLp_one_eq_sum]
    exact (Finset.sum_le_sum fun j _ ↦ hv j).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hl1 hU).trans_eq (by ring)

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem abs_avg_hadamard_apply_le'' (hN : 0 < N) (a b : Fin N → EuclideanSpace ℝ (Fin d))
    {A B : ℝ} (hA : 0 ≤ A) (ha : ∀ i j, |a i j| ≤ A) (hb : ∀ i j, |b i j| ≤ B) (j : Fin d) :
    |((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (a i) (b i)) j| ≤ A * B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, hadamard_apply, abs_mul,
    abs_of_pos (one_div_pos.mpr hNpos)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ A * B) fun i _ ↦ ?_)) (by positivity)).trans_eq
    (by simp [hNpos.ne'])
  rw [abs_mul]; exact mul_le_mul (ha i j) (hb i j) (abs_nonneg _) hA

private theorem integrable_norm_sq_hadamard_globalGrad_vecSqrt_flatThetaBar''
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖hadamard (∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r))
      (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2) P := by
  have h1m : Measurable (fun ω ↦ ∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r)) :=
    (hasLipschitzGrad_globalObj hN hsmooth).continuous_grad.measurable.comp
      (measurable_flatXBar_all hg_meas hξ_meas r)
  have h2m : Measurable (fun ω ↦ vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1))) :=
    measurable_vecSqrt.comp (measurable_flatThetaBar_all hK hg_meas hξ_meas (r - 1))
  refine integrable_of_meas_bound'' ((measurable_hadamard.comp (h1m.prodMk h2m)).norm.pow_const 2)
    ((1 / ε) * ((d : ℝ) * G_inf ^ 2)) fun ω ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (norm_hadamard_sq_le_of_abs_le _ _ (B := 1 / Real.sqrt ε) (by positivity) fun j ↦ ?_).trans
    ?_
  · have h := sqrt_flatThetaBar_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
      (β₁ := β₁) (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
      hN hε (r - 1) j
    rw [abs_of_nonneg h.1]; exact h.2
  · rw [one_div_pow, Real.sq_sqrt hε.le]
    exact mul_le_mul_of_nonneg_left (norm_sq_le_card_mul_sq ((norm_ofLp_le_iff hG).mp
      (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))) (by positivity)

private theorem integrable_sum_client_l1_vHat_range''
    {u v : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, Measurable fun ω ↦ u ω i) (hv : ∀ i, Measurable fun ω ↦ v ω i)
    (hu_bd : ∀ ω i j, ε ^ 2 ≤ u ω i j ∧ u ω i j ≤ G_inf ^ 2)
    (hv_bd : ∀ ω i j, ε ^ 2 ≤ v ω i j ∧ v ω i j ≤ G_inf ^ 2) :
    Integrable (fun ω ↦ ∑ i : Fin N, ‖WithLp.toLp 1 (u ω i - v ω i).ofLp‖) P :=
  integrable_of_meas_bound''
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_toLp_one'' ((hu i).sub (hv i)))
    ((N : ℝ) * ((d : ℝ) * (G_inf ^ 2 - ε ^ 2))) fun ω ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      refine (Finset.sum_le_sum (g := fun _ ↦ (d : ℝ) * (G_inf ^ 2 - ε ^ 2)) fun i _ ↦ ?_).trans_eq
        (by simp)
      rw [norm_toLp_one_eq_sum]
      refine (Finset.sum_le_sum (g := fun _ ↦ G_inf ^ 2 - ε ^ 2) fun j _ ↦ ?_).trans_eq
        (by simp [mul_sub])
      have hb1 := hu_bd ω i j; have hb2 := hv_bd ω i j
      rw [PiLp.sub_apply, abs_le]; constructor <;> linarith

private theorem integrable_sum_client_sq_vHat_range''
    {u v : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, Measurable fun ω ↦ u ω i) (hv : ∀ i, Measurable fun ω ↦ v ω i)
    (hu_bd : ∀ ω i j, ε ^ 2 ≤ u ω i j ∧ u ω i j ≤ G_inf ^ 2)
    (hv_bd : ∀ ω i j, ε ^ 2 ≤ v ω i j ∧ v ω i j ≤ G_inf ^ 2) :
    Integrable (fun ω ↦ ∑ i : Fin N, ‖u ω i - v ω i‖ ^ 2) P :=
  integrable_of_meas_bound''
    (Finset.measurable_sum Finset.univ fun i _ ↦ ((hu i).sub (hv i)).norm.pow_const 2)
    ((N : ℝ) * ((d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2)) fun ω ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine (Finset.sum_le_sum (g := fun _ ↦ (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2)
        fun i _ ↦ norm_sq_le_card_mul_sq fun j ↦ ?_).trans_eq (by simp)
      have hb1 := hu_bd ω i j; have hb2 := hv_bd ω i j
      rw [PiLp.sub_apply, abs_le]; constructor <;> linarith

private theorem norm_l1_flatMomentumDiff_le_bound''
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

private theorem integrable_norm_l1_flatMomentumDiff''
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖WithLp.toLp 1 (flatMomentumDiff mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r).ofLp‖) P :=
  integrable_of_meas_bound'' (measurable_toLp_one'' (measurable_flatMomentumDiff_all hK hg_meas
    hξ_meas r)) (|α * β₁ / (1 - β₁)| * (2 * (d : ℝ) * G_inf / ε)) fun ω ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact norm_l1_flatMomentumDiff_le_bound'' hN hβ₁0 hβ₁1 hε hG
      (bdRealized'' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r

private theorem integrable_norm_sq_flatMomentumDiff''
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2) P :=
  integrable_of_meas_bound'' ((measurable_flatMomentumDiff_all hK hg_meas hξ_meas r).norm.pow_const
    2) ((|α * β₁ / (1 - β₁)| * (2 * (d : ℝ) * G_inf / ε)) ^ 2) fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (norm_sq_le_norm_toLp_one_sq _).trans (pow_le_pow_left₀ (norm_nonneg _)
      (norm_l1_flatMomentumDiff_le_bound'' hN hβ₁0 hβ₁1 hε hG
        (bdRealized'' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r) 2)

private theorem integrable_norm_sq_avg_hadamard_flatG_flatTheta_sub''
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2) P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm : Measurable (fun ω ↦ ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2) :=
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_hadamard.comp ((measurable_flatG_all hg_meas hξ_meas r i).prodMk
        ((measurable_flatTheta_all hK hg_meas hξ_meas r i).sub
          (measurable_flatTheta_all hK hg_meas hξ_meas (r - 1) i)))).const_smul
      (1 / (N : ℝ))).norm.pow_const 2)
  refine integrable_of_meas_bound'' hm ((d : ℝ) * (2 * G_inf / ε) ^ 2) fun ω ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (norm_avg_sq_le _).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun _ ↦ (d : ℝ) * (2 * G_inf / ε) ^ 2) fun i _ ↦ norm_sq_le_card_mul_sq fun j ↦ ?_)
    (by positivity)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']))
  rw [hadamard_apply, PiLp.sub_apply, abs_mul]
  have hg1 : |flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i j| ≤ G_inf :=
    (abs_apply_le_norm_ofLp _ j).trans
      (norm_ofLp_flatG_le hG (bdRealized'' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r i)
  have ht1 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) hN hε r i j
  have ht2 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
    hN hε (r - 1) i j
  have hdt : |flatTheta mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i j -
    flatTheta mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i j| ≤ 2 / ε := by
    have h2e : 1 / ε + 1 / ε = 2 / ε := by ring
    rw [abs_le]; constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2, h2e]
  exact (mul_le_mul hg1 hdt (abs_nonneg _) hG).trans_eq (by ring)

private theorem integrable_neg_alpha_inner_grad_avg_hadamard''
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ - α * ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
      (1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)⟫) P := by
  have hm : Measurable (fun ω ↦ - α * ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
      (1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)⟫) :=
    (continuous_inner.measurable.comp
      (((hasLipschitzGrad_globalObj hN hsmooth).continuous_grad.measurable.comp
        (measurable_flatZ_all hN hK hg_meas hξ_meas r)).prodMk
        ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_hadamard.comp
          ((measurable_flatG_all hg_meas hξ_meas r i).prodMk
            (measurable_flatTheta_all hK hg_meas hξ_meas r i))).const_smul
          (1 / (N : ℝ))))).const_mul (- α)
  refine integrable_of_meas_bound'' hm (|α| * ((d : ℝ) * G_inf * (G_inf / ε))) fun ω ↦ ?_
  rw [abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left (abs_inner_le_card_mul'' _ _ hG
    ((norm_ofLp_le_iff hG).mp (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))
    (abs_avg_hadamard_apply_le'' hN _ _ hG
      (fun i j ↦ (abs_apply_le_norm_ofLp _ j).trans
        (norm_ofLp_flatG_le hG (bdRealized'' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r i))
      fun i j ↦ by
        have ht := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
          (β₁ := β₁) (β₂ := β₂) (K := K)
          (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) hN hε r i j
        rw [abs_of_nonneg ht.1]; exact (by simpa only [one_div] using ht.2))) (abs_nonneg _)

private theorem integrable_inner_globalGrad_flatMomentumDiff''
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Integrable (fun ω ↦ ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
      flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r⟫) P := by
  have hm : Measurable (fun ω ↦ ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r),
      flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r⟫) :=
    continuous_inner.measurable.comp
      (((hasLipschitzGrad_globalObj hN hsmooth).continuous_grad.measurable.comp
        (measurable_flatZ_all hN hK hg_meas hξ_meas r)).prodMk
        (measurable_flatMomentumDiff_all hK hg_meas hξ_meas r))
  refine integrable_of_meas_bound'' hm
    (G_inf * (|α * β₁ / (1 - β₁)| * (2 * (d : ℝ) * G_inf / ε))) fun ω ↦
    (abs_inner_le_inf_mul_l1'' _ _ ((norm_ofLp_le_iff hG).mp
      (norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound _))).trans
      (mul_le_mul_of_nonneg_left (norm_l1_flatMomentumDiff_le_bound'' hN hβ₁0 hβ₁1 hε hG
        (bdRealized'' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r) hG)

private theorem integrable_norm_sq_avg_hadamard_flatG_flatTheta_at''
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r₁ r₂ : ℕ) :
    Integrable (fun ω ↦ ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₂ i)‖ ^ 2) P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm : Measurable (fun ω ↦ ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i)
        (flatTheta mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₂ i)‖ ^ 2) :=
    (((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_hadamard.comp
      ((measurable_flatG_all hg_meas hξ_meas r₁ i).prodMk
        (measurable_flatTheta_all hK hg_meas hξ_meas r₂ i))).const_smul
      (1 / (N : ℝ))).norm.pow_const 2)
  refine integrable_of_meas_bound'' hm ((d : ℝ) * (G_inf / ε) ^ 2) fun ω ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (norm_avg_sq_le _).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun _ ↦ (d : ℝ) * (G_inf / ε) ^ 2) fun i _ ↦ norm_sq_le_card_mul_sq fun j ↦ ?_)
    (by positivity)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']))
  rw [hadamard_apply, abs_mul]
  have hg1 : |flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r₁ i j| ≤ G_inf :=
    (abs_apply_le_norm_ofLp _ j).trans
      (norm_ofLp_flatG_le hG (bdRealized'' mom sync x0 α β₁ β₂ ε K ξ hbound ω) r₁ i)
  have ht1 := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K := K) (g := realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) hN hε r₂ i j
  rw [abs_of_nonneg ht1.1]
  exact (mul_le_mul hg1 ht1.2 ht1.1 hG).trans_eq (by ring)

private theorem integrable_norm_sq_flatZ_diff''
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) {r : ℕ} (hr : 1 ≤ r) :
    Integrable (fun ω ↦ ‖flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r + 1) -
      flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2) P := by
  have hm : Measurable (fun ω ↦ ‖flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r + 1) -
      flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2) :=
    ((measurable_flatZ_all hN hK hg_meas hξ_meas (r + 1)).sub
      (measurable_flatZ_all hN hK hg_meas hξ_meas r)).norm.pow_const 2
  have hdm : Integrable (fun ω ↦ 2 * ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 +
      2 * α ^ 2 * ‖(1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)‖ ^ 2) P :=
    integrable_fun_add'
      ((integrable_norm_sq_flatMomentumDiff'' (P := P) (mom := mom) (sync := sync) (x0 := x0)
        (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
        hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas r).const_mul 2)
      ((integrable_norm_sq_avg_hadamard_flatG_flatTheta_at'' (P := P) (mom := mom) (sync := sync)
        (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
        hN hK hε hG hg_meas hbound hξ_meas r r).const_mul (2 * α ^ 2))
  refine hdm.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), flatZ_add_one_sub hN hK hβ₁1.ne hr, add_comm]
  refine (norm_add_sq_le_two _ _).trans_eq ?_
  rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

end DescentHelpers

/-! ### 2. One-Step and Cumulative Expected Descent -/

section Descent
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {L G_inf σ lam mu : ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private theorem norm_sq_hadamard_vecSqrt_flatThetaBar_ge
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg : IsBoundedTrajectoryGrad g G_inf) (r : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (1 / G_inf) * ‖u‖ ^ 2 ≤
      ‖hadamard u (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K g r))‖ ^ 2 := by
  have hG : 0 < G_inf := lt_of_lt_of_le hε hεG
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hb := flatThetaBar_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (K := K) hN hβ₂0 hβ₂1 hε hεG hg r j
  rw [hadamard_apply, vecSqrt_apply, mul_pow,
    Real.sq_sqrt ((one_div_nonneg.mpr hG.le).trans hb.1), mul_comm (u j ^ 2)]
  exact mul_le_mul_of_nonneg_right hb.1 (sq_nonneg _)

/-- General one-step expected descent inequality in terms of `lam > 0` and `mu > 0`
(`6-Appendix.tex:249-296`, `6-Appendix-3.tex:41-48`). -/
theorem expected_one_step_flatZ_descent
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hα : 0 < α) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hlam : 0 < lam) (hmu : 0 < mu)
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
    (1 / (2 * G_inf)) * (∫ ω, ‖∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r)‖ ^ 2 ∂P) ≤
      ((∫ ω, globalObj f (flatZ mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r) ∂P) -
        (∫ ω, globalObj f (flatZ mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r + 1)) ∂P)) / α +
      (lam ^ 2 * L ^ 2 / (2 * ε)) * (∫ ω, ‖flatZ mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
        flatXBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) +
      (1 / (2 * lam ^ 2) - 1 / 2 + (1 + 1 / mu) * (2 * L * α / ε)) *
        (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
            ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
          (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) +
      (L ^ 2 / (2 * ε)) * (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖flatXBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
          flatX mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i‖ ^ 2 ∂P) +
      (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
        (∫ ω, (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
          flatVHatBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)).ofLp‖) ∂P) +
      (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
        (∫ ω, (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i).ofLp‖) ∂P) +
      (G_inf / α) * (∫ ω, ‖WithLp.toLp 1 (flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r).ofLp‖ ∂P) +
      ((L / (2 * α)) * (1 + mu)) * (∫ ω, ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) +
      ((L / 2) * (1 + 1 / mu) * α) *
        ((G_inf ^ 2 / ((N : ℝ) * ε ^ 6)) *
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
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  have hGpos : 0 < G_inf := lt_of_lt_of_le hε hεG
  have hglob := hasLipschitzGrad_globalObj hN hsmooth
  let gR : Ω → ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun ω ↦
    realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)
  have hint_f1 := integrable_globalObj_flatZ (P := P) (f := f) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₁0 hβ₁1 hε hG hsmooth hg_meas hbound hξ_meas (r + 1)
  have hint_f0 := integrable_globalObj_flatZ (P := P) (f := f) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₁0 hβ₁1 hε hG hsmooth hg_meas hbound hξ_meas r
  have hint_t1 := integrable_neg_alpha_inner_grad_avg_hadamard'' (P := P) (D := D) (f := f)
    (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K)
    (ξ := ξ) hN hK hε hG hsmooth hg_meas hunbiased hbound hξ_meas r
  have hint_t2 := integrable_inner_globalGrad_flatMomentumDiff'' (P := P) (D := D) (f := f)
    (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K)
    (ξ := ξ) hN hK hβ₁0 hβ₁1 hε hG hsmooth hg_meas hunbiased hbound hξ_meas r
  have hint_t3 := (integrable_norm_sq_flatZ_diff'' (P := P) (mom := mom) (sync := sync) (x0 := x0)
    (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas hr).const_mul (L / 2)
  have hpt_smooth : ∀ ω : Ω, globalObj f (flatZ mom sync x0 α β₁ β₂ ε K (gR ω) (r + 1)) ≤
      globalObj f (flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r) +
      (- α * ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r),
        (1 / (N : ℝ)) • ∑ i : Fin N, hadamard (flatG K (gR ω) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K (gR ω) r i)⟫ +
        ⟪∇ (globalObj f) (flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r),
          flatMomentumDiff mom sync x0 α β₁ β₂ ε K (gR ω) r⟫) +
      (L / 2) * ‖flatZ mom sync x0 α β₁ β₂ ε K (gR ω) (r + 1) -
        flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r‖ ^ 2 := fun ω ↦ by
    have hsm := hglob.apply_le_add_inner_add_div_norm_sq
      (flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r) (flatZ mom sync x0 α β₁ β₂ ε K (gR ω) (r + 1))
    have hzd := flatZ_add_one_sub (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (β₂ := β₂) (ε := ε) (K := K) (g := gR ω) hN hK hβ₁1.ne hr
    refine hsm.trans_eq ?_
    rw [hzd, inner_add_right, real_inner_smul_right, neg_mul, ← hzd]
  have hmono_sm := integral_mono hint_f1 (integrable_fun_add'
    (integrable_fun_add' hint_f0 (integrable_fun_add' hint_t1 hint_t2)) hint_t3) hpt_smooth
  rw [integral_add (integrable_fun_add' hint_f0 (integrable_fun_add' hint_t1 hint_t2)) hint_t3,
    integral_add hint_f0 (integrable_fun_add' hint_t1 hint_t2), integral_add hint_t1 hint_t2]
    at hmono_sm
  have ht3_eq : (∫ ω, (L / 2) * ‖flatZ mom sync x0 α β₁ β₂ ε K (gR ω) (r + 1) -
      flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r‖ ^ 2 ∂P) =
      (L / 2) * ∫ ω, ‖flatZ mom sync x0 α β₁ β₂ ε K (gR ω) (r + 1) -
      flatZ mom sync x0 α β₁ β₂ ε K (gR ω) r‖ ^ 2 ∂P := integral_const_mul _ _
  rw [ht3_eq] at hmono_sm
  have hA1 := expected_A1_le (P := P) (D := D) (f := f) (mom := mom) (sync := sync) (x0 := x0)
    (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (gradSample := gradSample) (ξ := ξ)
    (L := L) (G_inf := G_inf) (lam := lam)
    hN hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα.le hε hεG hlam hsmooth hg_meas hunbiased hbound hξ_meas
    hξ_indep hξ_ident hr
  have hMD := expected_momentumDiff_inner_le (P := P) (D := D) (f := f) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (gradSample := gradSample)
    (ξ := ξ) (L := L) (G_inf := G_inf)
    hN hK hβ₁0 hβ₁1 hε hG hsmooth hg_meas hunbiased hbound hξ_meas r
  have hA3 := expected_A3_sharp_le (P := P) (D := D) (f := f) (mom := mom) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (gradSample := gradSample)
    (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ) (mu := mu)
    hN hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hmu hsmooth hg_meas hunbiased hvar hbound hξ_meas
    hξ_indep hξ_ident hr
  have hint_gn := (integrable_norm_sq_globalGrad_flatXBar (P := P) (D := D) (f := f) (mom := mom)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hG hsmooth hg_meas hunbiased hbound hξ_meas r).const_mul (1 / G_inf)
  have hint_hg := integrable_norm_sq_hadamard_globalGrad_vecSqrt_flatThetaBar'' (P := P) (D := D)
    (f := f) (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (K := K)
    (ξ := ξ) hN hK hε hG hsmooth hg_meas hunbiased hbound hξ_meas r
  have hlow := integral_mono hint_gn hint_hg fun ω ↦
    norm_sq_hadamard_vecSqrt_flatThetaBar_ge hN hβ₂0 hβ₂1 hε hεG
      (bdRealized'' mom sync x0 α β₁ β₂ ε K ξ hbound ω) (r - 1) _
  rw [integral_const_mul] at hlow
  have hlow_scaled : (α / 2) * ((1 / G_inf) * ∫ ω,
      ‖∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r)‖ ^ 2 ∂P) ≤
      (α / 2) * ∫ ω, ‖hadamard (∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r))
        (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P :=
    mul_le_mul_of_nonneg_left hlow (div_nonneg hα.le zero_le_two)
  have hsplit_c : ((α / (2 * lam ^ 2) - α / 2) + (L / 2) * (1 + 1 / mu) * α ^ 2 * (4 / ε)) *
      (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N, ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
        (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) =
      (α / (2 * lam ^ 2) - α / 2) * (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
          ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
        (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) +
      (L / 2) * (1 + 1 / mu) * α ^ 2 * ((4 / ε) * (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
          ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
        (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P)) := by
    ring
  have hdesc_raw : (α / 2) * ((1 / G_inf) * ∫ ω, ‖∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r)‖ ^ 2 ∂P) ≤
      (∫ ω, globalObj f (flatZ mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r) ∂P) -
      (∫ ω, globalObj f (flatZ mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r + 1)) ∂P) +
      (α * lam ^ 2 * L ^ 2 / (2 * ε)) * (∫ ω, ‖flatZ mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
        flatXBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) +
      ((α / (2 * lam ^ 2) - α / 2) + (L / 2) * (1 + 1 / mu) * α ^ 2 * (4 / ε)) *
        (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
            ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
          (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) +
      (α * L ^ 2 / (2 * ε)) * (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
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
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i).ofLp‖) ∂P) +
      G_inf * (∫ ω, ‖WithLp.toLp 1 (flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r).ofLp‖ ∂P) +
      (L / 2) * (1 + mu) * (∫ ω, ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) +
      (L / 2) * (1 + 1 / mu) * α ^ 2 *
        ((G_inf ^ 2 / ((N : ℝ) * ε ^ 6)) *
          (∫ ω, (∑ i : Fin N, ‖flatVHat mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
            flatVHatBar mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)‖ ^ 2) ∂P) +
        2 * (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) +
        2 * (∫ ω, ‖(1 / (N : ℝ)) • ∑ i : Fin N, hadamard (flatG K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
            flatTheta mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2 ∂P)) := by
    linarith [hlow_scaled, hmono_sm, hA1, hMD, hA3, hsplit_c]
  have hdiv := mul_le_mul_of_nonneg_left hdesc_raw (one_div_nonneg.mpr hα.le)
  have hL_eq : (1 / α) * ((α / 2) * ((1 / G_inf) * ∫ ω,
      ‖∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K (gR ω) r)‖ ^ 2 ∂P)) =
      (1 / (2 * G_inf)) * ∫ ω,
      ‖∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K (gR ω) r)‖ ^ 2 ∂P := by
    field_simp [hα.ne', hGpos.ne']
  rw [hL_eq] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hα.ne', hε.ne', hlam.ne', hmu.ne', hNpos.ne']; ring

/-- Sharpened one-step expected descent inequality specialized to `lam = 2`, `mu = 4` under the
step-size restriction `20 * L * α ≤ 3 * ε` (`6-Appendix.tex:288-303`, `6-Appendix-3.tex:41-55`). -/
theorem expected_grad_norm_sq_step_sharp_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hα : 0 < α) (hα_le : 20 * L * α ≤ 3 * ε)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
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
    (1 / (2 * G_inf)) * (∫ ω, ‖∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r)‖ ^ 2 ∂P) ≤
      ((∫ ω, globalObj f (flatZ mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r) ∂P) -
        (∫ ω, globalObj f (flatZ mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r + 1)) ∂P)) / α +
      (2 * L ^ 2 / ε) * (∫ ω, ‖flatZ mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
        flatXBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) +
      (L ^ 2 / (2 * ε)) * (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖flatXBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r -
          flatX mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i‖ ^ 2 ∂P) +
      (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
        (∫ ω, (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
          flatVHatBar mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)).ofLp‖) ∂P) +
      (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
        (∫ ω, (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatVHat mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i).ofLp‖) ∂P) +
      (G_inf / α) * (∫ ω, ‖WithLp.toLp 1 (flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r).ofLp‖ ∂P) +
      (5 * L / (2 * α)) * (∫ ω, ‖flatMomentumDiff mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P) +
      (5 * L * α / 8) *
        ((G_inf ^ 2 / ((N : ℝ) * ε ^ 6)) *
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
  have hbase := expected_one_step_flatZ_descent (P := P) (D := D) (f := f) (mom := mom)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K)
    (gradSample := gradSample) (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ) (lam := 2) (mu := 4)
    hN hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα hε hεG (by norm_num) (by norm_num)
    hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hr
  have hcoef_le : (1 / (2 * (2 : ℝ) ^ 2) - 1 / 2 + (1 + 1 / 4) * (2 * L * α / ε)) ≤ 0 := by
    have hdiv : (1 + 1 / 4 : ℝ) * (2 * L * α) / ε ≤ (3 / 8 : ℝ) * ε / ε :=
      div_le_div_of_nonneg_right (by linarith) hε.le
    rw [mul_div_cancel_right₀ _ hε.ne'] at hdiv
    linarith [show (1 + 1 / 4 : ℝ) * (2 * L * α / ε) = (1 + 1 / 4) * (2 * L * α) / ε by ring]
  have hdrop : (1 / (2 * (2 : ℝ) ^ 2) - 1 / 2 + (1 + 1 / 4) * (2 * L * α / ε)) *
      (∫ ω, ‖hadamard ((1 / (N : ℝ)) • ∑ i : Fin N,
          ∇ (f i) (flatX mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i))
        (vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)))‖ ^ 2 ∂P) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoef_le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hc1 : (2 : ℝ) ^ 2 * L ^ 2 / (2 * ε) = 2 * L ^ 2 / ε := by ring
  have hc2 : (L / (2 * α)) * (1 + 4 : ℝ) = 5 * L / (2 * α) := by ring
  have hc3 : (L / 2) * (1 + 1 / (4 : ℝ)) * α = 5 * L * α / 8 := by ring
  rw [hc1, hc2, hc3] at hbase
  linarith [hbase, hdrop]

/-- Cumulative averaged expected gradient-norm-squared bound for FedLALR with averaged momentum
(`mom = .syncAverage`) across arbitrary positive schedule `K : ℕ → ℕ` and arbitrary
`sync : SecondMomentSync`, giving Theorem 1, Corollary 3, and the Appendix 3 finite-`T` bound
(`6-Appendix.tex:305-387`, `6-Appendix-3.tex:57-137`). -/
theorem expected_avg_grad_norm_sq_syncAverage_le
    {f_star : ℝ} {T K_max : ℕ}
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hT : 0 < T) (hK_max : ∀ t < T, K t ≤ K_max)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hα : 0 < α) (hα_le : 20 * L * α ≤ 3 * ε) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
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
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) :
    let S_K := cumSteps K T
    (1 / (2 * G_inf)) * (∫ ω, (1 / (S_K : ℝ)) * ∑ r ∈ Finset.Icc 1 S_K,
        ‖∇ (globalObj f) (flatXBar .syncAverage sync x0 α β₁ β₂ ε K
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r)‖ ^ 2 ∂P) ≤
      (globalObj f x0 - f_star) / (α * (S_K : ℝ)) +
      (5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2)) * (α / (N : ℝ)) +
      (2 * L ^ 2 * β₁ ^ 2 * G_inf ^ 2 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3) +
        L ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 3 *
          (1 + 4 * (K_max : ℝ) ^ 2 * (1 - β₁) ^ 2)) * α ^ 2 +
      (G_inf ^ 2 * (K_max : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3 +
        3 * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / (2 * (1 - β₁) * ε ^ 3)) *
          (1 / (S_K : ℝ)) +
      (5 * L * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
          (8 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2) +
        5 * L * (K_max : ℝ) * G_inf ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / (2 * ε ^ 6)) *
          (α * (N : ℝ) / (S_K : ℝ)) := by
  intro S_K
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  have hL0 : 0 ≤ L := (hasLipschitzGrad_globalObj hN hsmooth).nonneg
  have hS_pos_nat : 0 < S_K := lt_of_lt_of_le hT (calc
    T = ∑ _τ ∈ Finset.range T, 1 := by simp
    _ ≤ ∑ τ ∈ Finset.range T, K τ := Finset.sum_le_sum fun τ _ ↦ hK τ)
  have hS_pos : (0 : ℝ) < S_K := Nat.cast_pos.mpr hS_pos_nat
  have h1β_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  let gR : Ω → ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun ω ↦
    realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)
  have hstep : ∀ r ∈ Finset.Icc 1 S_K,
      (1 / (2 * G_inf)) * (∫ ω, ‖∇ (globalObj f) (flatXBar .syncAverage sync x0 α β₁ β₂ ε K
          (gR ω) r)‖ ^ 2 ∂P) ≤
        ((∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r) ∂P) -
          (∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (r + 1)) ∂P)) / α +
        (2 * L ^ 2 / ε) * (∫ ω, ‖flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r -
          flatXBar .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r‖ ^ 2 ∂P) +
        (L ^ 2 / (2 * ε)) * (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
          ‖flatXBar .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r -
            flatX .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r i‖ ^ 2 ∂P) +
        (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
          (∫ ω, (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat .syncAverage sync x0 α β₁ β₂ ε K (gR ω)
            (r - 1) i - flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (r - 1)).ofLp‖) ∂P) +
        (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
          (∫ ω, (∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat .syncAverage sync x0 α β₁ β₂ ε K (gR ω)
            r i - flatVHat .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i).ofLp‖) ∂P) +
        (G_inf / α) * (∫ ω, ‖WithLp.toLp 1
          (flatMomentumDiff .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r).ofLp‖ ∂P) +
        (5 * L / (2 * α)) * (∫ ω, ‖flatMomentumDiff .syncAverage sync x0 α β₁ β₂ ε K
          (gR ω) r‖ ^ 2 ∂P) +
        (5 * L * α / 8) *
          ((G_inf ^ 2 / ((N : ℝ) * ε ^ 6)) *
            (∫ ω, (∑ i : Fin N, ‖flatVHat .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i -
              flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (r - 1)‖ ^ 2) ∂P) +
          2 * (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) +
          2 * (∫ ω, ‖(1 / (N : ℝ)) • ∑ i : Fin N, hadamard (flatG K (gR ω) r i)
            (flatTheta .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r i -
              flatTheta .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (r - 1) i)‖ ^ 2 ∂P)) :=
    fun r hr ↦ expected_grad_norm_sq_step_sharp_le (P := P) (D := D) (f := f) (mom := .syncAverage)
      (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K)
      (gradSample := gradSample) (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ)
      hN hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα hα_le hε hεG hsmooth hg_meas hunbiased hvar hbound hξ_meas
      hξ_indep hξ_ident (Finset.mem_Icc.mp hr).1
  have hsum_step := Finset.sum_le_sum hstep
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum_step
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
  dsimp only [gR] at hsum_step
  have hi_gn := integrable_and_integral_Icc'' (P := P) (M := S_K) fun r ↦
    integrable_norm_sq_globalGrad_flatXBar (P := P) (D := D) (f := f) (mom := .syncAverage)
      (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
      hN hG hsmooth hg_meas hunbiased hbound hξ_meas r
  have hi_vbar_l1 := integrable_and_integral_Icc'' (P := P) (M := S_K) fun r ↦
    integrable_sum_client_l1_vHat_range'' (P := P) (ε := ε) (G_inf := G_inf)
      (measurable_flatVHat_all hK hg_meas hξ_meas (r - 1))
      (fun _ ↦ measurable_flatVHatBar_all hK hg_meas hξ_meas (r - 1))
      (fun ω i j ↦ flatVHat_bounds hN hβ₂0 hβ₂1 hε hεG
        (bdRealized'' .syncAverage sync x0 α β₁ β₂ ε K ξ hbound ω) (r - 1) i j)
      (fun ω _ j ↦ flatVHatBar_bounds hN hβ₂0 hβ₂1 hε hεG
        (bdRealized'' .syncAverage sync x0 α β₁ β₂ ε K ξ hbound ω) (r - 1) j)
  have hi_vdiff_l1 := integrable_and_integral_Icc'' (P := P) (M := S_K) fun r ↦
    integrable_sum_client_l1_vHat_range'' (P := P) (ε := ε) (G_inf := G_inf)
      (measurable_flatVHat_all hK hg_meas hξ_meas r)
      (measurable_flatVHat_all hK hg_meas hξ_meas (r - 1))
      (fun ω i j ↦ flatVHat_bounds hN hβ₂0 hβ₂1 hε hεG
        (bdRealized'' .syncAverage sync x0 α β₁ β₂ ε K ξ hbound ω) r i j)
      (fun ω i j ↦ flatVHat_bounds hN hβ₂0 hβ₂1 hε hεG
        (bdRealized'' .syncAverage sync x0 α β₁ β₂ ε K ξ hbound ω) (r - 1) i j)
  have hi_md_l1 := integrable_and_integral_Icc'' (P := P) (M := S_K) fun r ↦
    integrable_norm_l1_flatMomentumDiff'' (P := P) (mom := .syncAverage) (sync := sync) (x0 := x0)
      (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
      hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas r
  have hi_md_sq := integrable_and_integral_Icc'' (P := P) (M := S_K) fun r ↦
    integrable_norm_sq_flatMomentumDiff'' (P := P) (mom := .syncAverage) (sync := sync) (x0 := x0)
      (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
      hN hK hβ₁0 hβ₁1 hε hG hg_meas hbound hξ_meas r
  have hi_vbar_sq := integrable_and_integral_Icc'' (P := P) (M := S_K) fun r ↦
    integrable_sum_client_sq_vHat_range'' (P := P) (ε := ε) (G_inf := G_inf)
      (measurable_flatVHat_all hK hg_meas hξ_meas (r - 1))
      (fun _ ↦ measurable_flatVHatBar_all hK hg_meas hξ_meas (r - 1))
      (fun ω i j ↦ flatVHat_bounds hN hβ₂0 hβ₂1 hε hεG
        (bdRealized'' .syncAverage sync x0 α β₁ β₂ ε K ξ hbound ω) (r - 1) i j)
      (fun ω _ j ↦ flatVHatBar_bounds hN hβ₂0 hβ₂1 hε hεG
        (bdRealized'' .syncAverage sync x0 α β₁ β₂ ε K ξ hbound ω) (r - 1) j)
  have hi_gth := integrable_and_integral_Icc'' (P := P) (M := S_K) fun r ↦
    integrable_norm_sq_avg_hadamard_flatG_flatTheta_sub'' (P := P) (mom := .syncAverage)
      (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
      hN hK hε hG hg_meas hbound hξ_meas r
  have htel : ∑ r ∈ Finset.Icc 1 S_K,
      ((∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r) ∂P) -
        (∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (r + 1)) ∂P)) =
      (∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) 1) ∂P) -
      (∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (S_K + 1)) ∂P) := by
    have haux : ∀ m : ℕ, 1 ≤ m → ∑ r ∈ Finset.Icc 1 m,
        ((∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r) ∂P) -
          (∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (r + 1)) ∂P)) =
        (∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) 1) ∂P) -
        (∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (m + 1)) ∂P) := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext r; simp [Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m), ih]; ring
    exact haux S_K hS_pos_nat
  have hB1 : (∑ r ∈ Finset.Icc 1 S_K,
      ((∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r) ∂P) -
        (∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (r + 1)) ∂P))) / α ≤
      (globalObj f x0 - f_star) / α := by
    rw [htel]
    have hf1 : (∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) 1) ∂P) =
        globalObj f x0 := by
      simp_rw [flatZ_one hN (hK 0)]; simp
    have hflow : f_star ≤
        ∫ ω, globalObj f (flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) (S_K + 1)) ∂P := by
      have hi := integrable_globalObj_flatZ (P := P) (f := f) (mom := .syncAverage) (sync := sync)
        (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
        hN hK hβ₁0 hβ₁1 hε hG hsmooth hg_meas hbound hξ_meas (S_K + 1)
      simpa using integral_mono (integrable_const f_star) hi fun ω ↦ hf_low _
    rw [hf1]; exact div_le_div_of_nonneg_right (sub_le_sub_left hflow _) hα.le
  have hB2 : ∑ r ∈ Finset.Icc 1 S_K, ∫ ω, ‖flatZ .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r -
      flatXBar .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r‖ ^ 2 ∂P ≤
      (S_K : ℝ) * ((α * β₁ / (1 - β₁)) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) :=
    (Finset.sum_le_sum fun r _ ↦ expected_norm_sq_flatZ_sub_flatXBar_le hN hK hβ₁0 hβ₁1 hε hG
      hg_meas hbound hξ_meas r).trans_eq (by simp)
  have hB3 : ∑ r ∈ Finset.Icc 1 S_K, ∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖flatXBar .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r -
        flatX .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r i‖ ^ 2 ∂P ≤
      (S_K : ℝ) * (2 * α ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 +
        8 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) :=
    (Finset.sum_le_sum fun r hr ↦ expected_avg_norm_sq_flatXBar_sub_flatX_le hN hK hβ₁0 hβ₁1 hε hG
      hg_meas hbound hξ_meas hK_max (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).trans_eq
      (by simp [S_K]; ring)
  dsimp only [gR] at hB1 hB2 hB3
  have hB4 := expected_sum_Icc_pred_norm_l1_flatVHat_sub_bar_le (P := P) (mom := .syncAverage)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas hK_max
  have hB5 := expected_sum_Icc_norm_l1_flatVHat_diff_le (P := P) (mom := .syncAverage)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas T
  have hBmd1 := expected_sum_norm_l1_flatMomentumDiff_le (P := P) (sync := sync) (x0 := x0)
    (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas T
  have hBmd2 := expected_sum_norm_sq_flatMomentumDiff_le (P := P) (sync := sync) (x0 := x0)
    (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas T
  have hB8 := expected_sum_Icc_pred_norm_sq_flatVHat_sub_bar_le (P := P) (mom := .syncAverage)
    (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (ξ := ξ)
    hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas hK_max
  have hBgth := expected_sum_norm_sq_avg_hadamard_flatG_flatTheta_sub_le (P := P)
    (mom := .syncAverage) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε)
    (K := K) (ξ := ξ) hN hK hβ₂0 hβ₂1 hε hεG hg_meas hbound hξ_meas T
  rw [show cumSteps K T = S_K from rfl] at hB4 hB5 hBmd1 hBmd2 hB8 hBgth
  rw [hi_vbar_l1.2] at hB4; rw [hi_vdiff_l1.2] at hB5; rw [hi_md_l1.2] at hBmd1
  rw [hi_md_sq.2] at hBmd2; rw [hi_vbar_sq.2] at hB8; rw [hi_gth.2] at hBgth
  have hN_ge_1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hGε_nn : 0 ≤ G_inf ^ 2 - ε ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hε.le hεG 2)
  have hN1_le_N : (N : ℝ) - 1 ≤ (N : ℝ) := sub_le_self _ zero_le_one
  have hN1_sq_le : ((N : ℝ) - 1) ^ 2 ≤ (N : ℝ) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hN_ge_1) hN1_le_N 2
  have h3N2_le : 3 * (N : ℝ) - 2 ≤ 3 * (N : ℝ) := sub_le_self _ zero_le_two
  have habs_md : |α * β₁ / (1 - β₁)| = α * β₁ / (1 - β₁) :=
    abs_of_nonneg (div_nonneg (mul_nonneg hα.le hβ₁0) h1β_pos.le)
  have hB23 : (2 * L ^ 2 / ε) * ∑ r ∈ Finset.Icc 1 S_K, ∫ ω,
        ‖flatZ .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K
          gradSample (ξ ω)) r -
        flatXBar .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K
          gradSample (ξ ω)) r‖ ^ 2 ∂P +
      (L ^ 2 / (2 * ε)) * ∑ r ∈ Finset.Icc 1 S_K, ∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖flatXBar .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K
          gradSample (ξ ω)) r -
        flatX .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K
          gradSample (ξ ω)) r i‖ ^ 2 ∂P ≤
      (S_K : ℝ) * ((2 * L ^ 2 * β₁ ^ 2 * G_inf ^ 2 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3) +
        L ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 3 *
          (1 + 4 * (K_max : ℝ) ^ 2 * (1 - β₁) ^ 2)) * α ^ 2) := by
    have h2s := mul_le_mul_of_nonneg_left hB2 (by positivity : 0 ≤ 2 * L ^ 2 / ε)
    have h3s := mul_le_mul_of_nonneg_left hB3 (by positivity : 0 ≤ L ^ 2 / (2 * ε))
    refine (add_le_add h2s h3s).trans_eq ?_
    field_simp [hε.ne', h1β_pos.ne']; ring
  have hB4_u : (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) * ∑ r ∈ Finset.Icc 1 S_K, ∫ ω, ∑ i : Fin N,
        ‖WithLp.toLp 1 (flatVHat .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync
            x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
          flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α β₁ β₂
            ε K gradSample (ξ ω)) (r - 1)).ofLp‖ ∂P ≤
      G_inf ^ 2 * (K_max : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hB4 (by positivity : 0 ≤ G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3))
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN1_le_N zero_le_two) (Nat.cast_nonneg K_max))
        (Nat.cast_nonneg d)) hGε_nn)
      (by positivity : 0 ≤ G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3))
    refine h1.trans (h2.trans_eq ?_)
    field_simp [hNpos.ne', hε.ne']
  have hB5_u : (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) * ∑ r ∈ Finset.Icc 1 S_K, ∫ ω, ∑ i : Fin N,
        ‖WithLp.toLp 1 (flatVHat .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync
            x0 α β₁ β₂ ε K gradSample (ξ ω)) r i -
          flatVHat .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α β₁ β₂
            ε K gradSample (ξ ω)) (r - 1) i).ofLp‖ ∂P +
      (G_inf / α) * ∑ r ∈ Finset.Icc 1 S_K, ∫ ω, ‖WithLp.toLp 1 (flatMomentumDiff .syncAverage
        sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω))
          r).ofLp‖ ∂P ≤
      3 * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / (2 * (1 - β₁) * ε ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_left hB5 (by positivity : 0 ≤ G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3))
    have h2 := mul_le_mul_of_nonneg_left hBmd1 (div_nonneg hG hα.le)
    rw [habs_md] at h2
    have hrew : (G_inf ^ 2 / (2 * (N : ℝ) * ε ^ 3)) *
        ((3 * (N : ℝ) - 2) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2)) +
        (G_inf / α) * ((α * β₁ / (1 - β₁)) * (G_inf / (2 * ε ^ 3)) *
          (((3 * (N : ℝ) - 2) / (N : ℝ)) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2))) =
        ((3 * (N : ℝ) - 2) / (N : ℝ)) *
          (G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / (2 * (1 - β₁) * ε ^ 3)) := by
      field_simp [hα.ne', hNpos.ne', hε.ne', h1β_pos.ne']; ring
    refine (add_le_add h1 h2).trans (hrew.le.trans ?_)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3N2_le hNpos.le)
      (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg d)) hGε_nn)
        (by positivity))).trans_eq (by field_simp [hNpos.ne', hε.ne', h1β_pos.ne'])
  have hBmd2_u : (5 * L / (2 * α)) * ∑ r ∈ Finset.Icc 1 S_K, ∫ ω,
        ‖flatMomentumDiff .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α
          β₁ β₂ ε K gradSample (ξ ω)) r‖ ^ 2 ∂P +
      (5 * L * α / 8) * (2 * ∑ r ∈ Finset.Icc 1 S_K, ∫ ω, ‖(1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
          (flatTheta .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α β₁ β₂
              ε K gradSample (ξ ω)) r i -
            flatTheta .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α β₁ β₂
              ε K gradSample (ξ ω)) (r - 1) i)‖ ^ 2 ∂P) ≤
      (5 * L * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
        (8 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2)) * (α * (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hBmd2 (by positivity : 0 ≤ 5 * L / (2 * α))
    have h20 : (20 / 11 : ℝ) ≤ 2 := by norm_num
    have h1' : (5 * L / (2 * α)) * ((α * β₁ / (1 - β₁)) ^ 2 * (G_inf ^ 2 / (4 * ε ^ 6)) *
        ((20 / 11 : ℝ) * (N : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2)) ≤
        (5 * L / (2 * α)) * ((α * β₁ / (1 - β₁)) ^ 2 * (G_inf ^ 2 / (4 * ε ^ 6)) *
          (2 * (N : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h20 (Nat.cast_nonneg N))
          (Nat.cast_nonneg d)) (sq_nonneg _)) (by positivity)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hBgth (by positivity : 0 ≤ (5 * L * α / 8) * 2)
    rw [mul_assoc (5 * L * α / 8)] at h2
    refine (add_le_add (h1.trans h1') h2).trans_eq ?_
    field_simp [hα.ne', hε.ne', h1β_pos.ne']; ring
  have hB8_u : (5 * L * α / 8) * ((G_inf ^ 2 / ((N : ℝ) * ε ^ 6)) * ∑ r ∈ Finset.Icc 1 S_K, ∫ ω,
        ∑ i : Fin N, ‖flatVHat .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0
            α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i -
          flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage sync x0 α β₁ β₂
            ε K gradSample (ξ ω)) (r - 1)‖ ^ 2 ∂P) ≤
      (5 * L * (K_max : ℝ) * G_inf ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / (2 * ε ^ 6)) *
        (α * (N : ℝ)) := by
    have hc8a : 0 ≤ G_inf ^ 2 / ((N : ℝ) * ε ^ 6) := by positivity
    have hc8b : 0 ≤ 5 * L * α / 8 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB8 hc8a) hc8b
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1_sq_le
        (mul_nonneg zero_le_four (Nat.cast_nonneg K_max))) (sq_nonneg (d : ℝ)))
        (sq_nonneg (G_inf ^ 2 - ε ^ 2))) hc8a) hc8b
    refine h1.trans (h2.trans_eq ?_); field_simp [hNpos.ne', hε.ne']; ring
  have hconst_u : (5 * L * α / 8) * ∑ _r ∈ Finset.Icc 1 S_K,
        (2 * (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2)) =
      (S_K : ℝ) * ((5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2)) * (α / (N : ℝ))) := by
    have hcs : ∑ _r ∈ Finset.Icc 1 S_K, (2 * (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2)) =
        (S_K : ℝ) * (2 * (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2)) := by simp
    rw [hcs]; field_simp [hNpos.ne', hε.ne']; ring
  have hsum_unscaled : (1 / (2 * G_inf)) * ∑ r ∈ Finset.Icc 1 S_K, ∫ ω,
        ‖∇ (globalObj f) (flatXBar .syncAverage sync x0 α β₁ β₂ ε K (realizedGrad .syncAverage
          sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r)‖ ^ 2 ∂P ≤
      (globalObj f x0 - f_star) / α +
      (S_K : ℝ) * ((5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2)) * (α / (N : ℝ))) +
      (S_K : ℝ) * ((2 * L ^ 2 * β₁ ^ 2 * G_inf ^ 2 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3) +
        L ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 3 *
          (1 + 4 * (K_max : ℝ) ^ 2 * (1 - β₁) ^ 2)) * α ^ 2) +
      (G_inf ^ 2 * (K_max : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3 +
        3 * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / (2 * (1 - β₁) * ε ^ 3)) +
      (5 * L * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
          (8 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2) +
        5 * L * (K_max : ℝ) * G_inf ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / (2 * ε ^ 6)) *
          (α * (N : ℝ)) := by
    have hrearr := add_le_add (add_le_add (add_le_add hB1 hconst_u.le) hB23)
      (add_le_add (add_le_add hB4_u hB5_u) (add_le_add hBmd2_u hB8_u))
    refine hsum_step.trans ((le_of_eq (by ring)).trans (hrearr.trans_eq (by ring)))
  have hdiv_S : (1 / (S_K : ℝ)) * ((1 / (2 * G_inf)) * ∑ r ∈ Finset.Icc 1 S_K,
      ∫ ω, ‖∇ (globalObj f) (flatXBar .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r)‖ ^ 2 ∂P) =
      (1 / (2 * G_inf)) * (∫ ω, (1 / (S_K : ℝ)) * ∑ r ∈ Finset.Icc 1 S_K,
        ‖∇ (globalObj f) (flatXBar .syncAverage sync x0 α β₁ β₂ ε K (gR ω) r)‖ ^ 2 ∂P) := by
    rw [integral_const_mul, ← hi_gn.2]; ring
  rw [← hdiv_S]; dsimp only [gR]
  refine (mul_le_mul_of_nonneg_left hsum_unscaled (one_div_nonneg.mpr hS_pos.le)).trans_eq ?_
  field_simp [hS_pos.ne', hα.ne', hNpos.ne', hε.ne', h1β_pos.ne']

end Descent

end Papers.arxiv_2309_09719
