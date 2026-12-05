module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v1), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Trigonometric Sums and Two-Dimensional Frequency Orthogonality

Formalization in Lean 4 with standard axioms of the normalized exponential sum estimates,
Jordan and Abel summation bounds, weighted two-dimensional trigonometric limit identities
(Lemma 1), and cross-frequency orthogonality for two-dimensional sinusoidal regression models in
Saptarshi Roy, Amit Mitra, and N K Archak, *On Strong Consistency and Asymptotic Normality of
Least Absolute Deviation Estimators for 2-dimensional Sinusoidal Model* (`arXiv:2301.03229v1`).

## Main declarations

* `avgExpSum`, `avgExpSum_def`, `avgExpSum_zero`, `avgExpSum_zero_angle`, `avgExpSum_neg`,
  `norm_avgExpSum_le_one`
* `norm_sum_Icc_exp_mul_I_le`, `norm_sum_Icc_pow_mul_exp_mul_I_le`, `norm_avgExpSum_le_pi_div`
* `norm_avgExpSum_sq_sub_one_eq`, `one_sub_norm_avgExpSum_sq_ge`,
  `tendsto_mul_sub_zero_of_norm_avgExpSum_tendsto_one`, `tendsto_avgExpSum_add_zero`
* `tendsto_inv_pow_sum_Icc_pow`, `tendsto_twoDim_weighted_exp_zero`
* `tendsto_twoDim_cos_sq`, `tendsto_twoDim_sin_sq`, `tendsto_twoDim_cos`, `tendsto_twoDim_sin`,
  `tendsto_twoDim_sin_mul_cos`
* `tendsto_twoDim_cos_mul_cos_of_ne`, `tendsto_twoDim_sin_mul_sin_of_ne`,
  `tendsto_twoDim_cos_mul_sin_of_ne`

## Source correspondence

* `SC_AN.tex`, Lemma 1 (`\label{lemma:1}`), items 1–5
  (`arXiv:2301.03229v1`): `tendsto_twoDim_cos_sq`, `tendsto_twoDim_sin_sq`,
  `tendsto_twoDim_cos`, `tendsto_twoDim_sin`, `tendsto_twoDim_sin_mul_cos`.

## Regularity notes

* In `SC_AN.tex` (`\label{lemma:1}`), the exponent variables are
  misprinted as `t,s \in \{0,1,2\}` instead of `k_1, k_2 \in \{0,1,2\}` and a countable
  exceptional set of frequencies is mentioned; the formalization proves all five identities
  unconditionally for every $(\theta_1, \theta_2) \in (0, \pi)^2$ and every
  $k_1, k_2 \in \mathbb{N}$.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2301_03229

/-! ### 1. Normalized exponential sums -/

/-- Normalized exponential sum `N⁻¹ * ∑_{t = 1}^N \mathrm{exp}(i α t)` for length `N : ℕ` and
frequency `α : ℝ`, taking the value `0` when `N = 0`. -/
noncomputable def avgExpSum (N : ℕ) (α : ℝ) : ℂ :=
  ((N : ℝ) : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (α * t))

/-- Definitional expansion of `avgExpSum`. -/
theorem avgExpSum_def (N : ℕ) (α : ℝ) :
    avgExpSum N α =
      ((N : ℝ) : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (α * t)) :=
  rfl

/-- At `N = 0`, the normalized exponential sum vanishes. -/
@[simp]
theorem avgExpSum_zero (α : ℝ) : avgExpSum 0 α = 0 := by
  simp [avgExpSum]

/-- At zero frequency and positive length `N ≠ 0`, `avgExpSum N 0 = 1`. -/
@[simp]
theorem avgExpSum_zero_angle {N : ℕ} (hN : N ≠ 0) : avgExpSum N 0 = 1 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [avgExpSum, Nat.card_Icc, hN']

/-- Negating the frequency conjugates the normalized exponential sum. -/
theorem avgExpSum_neg (N : ℕ) (α : ℝ) :
    avgExpSum N (-α) = starRingEnd ℂ (avgExpSum N α) := by
  simp only [avgExpSum, map_mul, map_inv₀, Complex.conj_ofReal, map_sum, ← Complex.exp_conj]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  simp only [Complex.conj_I, Complex.conj_natCast]
  push_cast; ring

private lemma norm_exp_I_mul_nat (α : ℝ) (t : ℕ) :
    ‖Complex.exp (Complex.I * ((α : ℂ) * (t : ℂ)))‖ = 1 := by
  rw [show Complex.I * ((α : ℂ) * (t : ℂ)) = Complex.I * ((α * (t : ℝ) : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal]

private lemma norm_inv_ofReal_natCast (N : ℕ) : ‖((N : ℝ) : ℂ)⁻¹‖ = (N : ℝ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]

/-- The normalized exponential sum always has norm at most `1`. -/
theorem norm_avgExpSum_le_one (N : ℕ) (α : ℝ) : ‖avgExpSum N α‖ ≤ 1 := by
  rw [avgExpSum_def, norm_mul, norm_inv_ofReal_natCast]
  by_cases hN : N = 0
  · subst hN; simp
  · calc (N : ℝ)⁻¹ * ‖∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (α * t))‖
        ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, ‖Complex.exp (Complex.I * (α * t))‖ := by
          gcongr; exact norm_sum_le _ _
      _ = (N : ℝ)⁻¹ * (N : ℝ) := by simp_rw [norm_exp_I_mul_nat]; simp [Nat.card_Icc]
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)

/-! ### 2. Geometric series, Abel summation, and Jordan bounds -/

private lemma sum_Icc_exp_mul_I_eq (α : ℝ) (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (α * t)) =
      Complex.exp (Complex.I * α) * ∑ t ∈ Finset.range N, (Complex.exp (Complex.I * α)) ^ t := by
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext x; simp, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show Complex.I * ((α : ℂ) * ((1 + t : ℕ) : ℂ)) =
      Complex.I * α + (t : ℕ) * (Complex.I * α) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul]

/-- Geometric series bound for exponential sums over `Finset.Icc 1 N` when
`\mathrm{exp}(i α) ≠ 1`. -/
theorem norm_sum_Icc_exp_mul_I_le {α : ℝ} (hα : Complex.exp (Complex.I * α) ≠ 1) (N : ℕ) :
    ‖∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (α * t))‖ ≤
      2 / ‖1 - Complex.exp (Complex.I * α)‖ := by
  rw [sum_Icc_exp_mul_I_eq, geom_sum_eq hα, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    show (Complex.exp (Complex.I * α) ^ N - 1) / (Complex.exp (Complex.I * α) - 1) =
      (1 - Complex.exp (Complex.I * α) ^ N) / (1 - Complex.exp (Complex.I * α)) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub], norm_div]
  gcongr
  calc ‖1 - Complex.exp (Complex.I * α) ^ N‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * α) ^ N‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_one, norm_pow, Complex.norm_exp_I_mul_ofReal, one_pow]; norm_num

private lemma abel_summation_Icc (a b : ℕ → ℂ) (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, a t * b t =
      a N * (∑ t ∈ Finset.Icc 1 N, b t) -
        ∑ t ∈ Finset.Ico 1 N, (a (t + 1) - a t) * (∑ u ∈ Finset.Icc 1 t, b u) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Finset.sum_Ico_succ_top (by omega)]
      ring

/-- Abel summation bound for polynomially weighted exponential sums over `Finset.Icc 1 N`. -/
theorem norm_sum_Icc_pow_mul_exp_mul_I_le {α : ℝ} (hα : Complex.exp (Complex.I * α) ≠ 1)
    (k N : ℕ) :
    ‖∑ t ∈ Finset.Icc 1 N, (t : ℂ) ^ k * Complex.exp (Complex.I * (α * t))‖ ≤
      4 * (N : ℝ) ^ k / ‖1 - Complex.exp (Complex.I * α)‖ := by
  set M := 2 / ‖1 - Complex.exp (Complex.I * α)‖
  have hM : 0 ≤ M := by positivity
  have hS : ∀ m : ℕ, ‖∑ u ∈ Finset.Icc 1 m, Complex.exp (Complex.I * (α * u))‖ ≤ M :=
    norm_sum_Icc_exp_mul_I_le hα
  rw [abel_summation_Icc (fun t ↦ (t : ℂ) ^ k) (fun t ↦ Complex.exp (Complex.I * (α * t))) N]
  have hdiff_norm : ∀ t : ℕ,
      ‖((t + 1 : ℕ) : ℂ) ^ k - (t : ℂ) ^ k‖ = (t + 1 : ℝ) ^ k - (t : ℝ) ^ k := fun t ↦ by
    rw [show ((t + 1 : ℕ) : ℂ) ^ k - (t : ℂ) ^ k = (((t + 1 : ℝ) ^ k - (t : ℝ) ^ k : ℝ) : ℂ)
        by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg t) (by linarith) k)
  have htel : ∑ t ∈ Finset.Ico 1 N, ((t + 1 : ℝ) ^ k - (t : ℝ) ^ k) ≤ (N : ℝ) ^ k := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [Finset.sum_Ico_eq_sum_range]
      have hsub := Finset.sum_range_sub (fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ k) (N - 1)
      rw [show (N - 1 + 1 : ℕ) = N by omega, zero_add, Nat.cast_one, one_pow] at hsub
      calc ∑ x ∈ Finset.range (N - 1), ((((1 + x : ℕ) : ℝ) + 1) ^ k - ((1 + x : ℕ) : ℝ) ^ k)
          = (N : ℝ) ^ k - 1 := (Finset.sum_congr rfl fun x _ ↦ by push_cast; ring).trans hsub
        _ ≤ (N : ℝ) ^ k := by linarith
  calc ‖(N : ℂ) ^ k * ∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (α * t)) -
        ∑ t ∈ Finset.Ico 1 N, (((t + 1 : ℕ) : ℂ) ^ k - (t : ℂ) ^ k) *
          ∑ u ∈ Finset.Icc 1 t, Complex.exp (Complex.I * (α * u))‖
      ≤ (N : ℝ) ^ k * M + ∑ t ∈ Finset.Ico 1 N, ((t + 1 : ℝ) ^ k - (t : ℝ) ^ k) * M := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
        · rw [norm_mul, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hS N) (pow_nonneg (Nat.cast_nonneg N) k)
        · refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [norm_mul, hdiff_norm t]
          exact mul_le_mul_of_nonneg_left (hS t)
            (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg t) (by linarith) k))
    _ = ((N : ℝ) ^ k + ∑ t ∈ Finset.Ico 1 N, ((t + 1 : ℝ) ^ k - (t : ℝ) ^ k)) * M := by
        rw [← Finset.sum_mul]; ring
    _ ≤ ((N : ℝ) ^ k + (N : ℝ) ^ k) * M := by gcongr
    _ = 4 * (N : ℝ) ^ k / ‖1 - Complex.exp (Complex.I * α)‖ := by simp only [M]; ring

private lemma two_div_pi_mul_abs_le_norm_one_sub_exp {α : ℝ} (hα_le : |α| ≤ Real.pi) :
    2 / Real.pi * |α| ≤ ‖1 - Complex.exp (Complex.I * α)‖ := by
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have hj := Real.mul_abs_le_abs_sin (x := α / 2) (by rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two] at hj; linarith

/-- Jordan's inequality upper bound on `‖avgExpSum N α‖` for `α ≠ 0` with `|α| ≤ π` and
`0 < N`. -/
theorem norm_avgExpSum_le_pi_div {α : ℝ} (hα_ne : α ≠ 0) (hα_le : |α| ≤ Real.pi)
    {N : ℕ} (hN : 0 < N) : ‖avgExpSum N α‖ ≤ Real.pi / ((N : ℝ) * |α|) := by
  have hlow := two_div_pi_mul_abs_le_norm_one_sub_exp hα_le
  have hlow_pos : 0 < 2 / Real.pi * |α| :=
    mul_pos (div_pos zero_lt_two Real.pi_pos) (abs_pos.mpr hα_ne)
  have hne : Complex.exp (Complex.I * α) ≠ 1 := fun heq ↦ by
    have : ‖1 - Complex.exp (Complex.I * α)‖ = 0 := by simp [heq]
    linarith
  rw [avgExpSum_def, norm_mul, norm_inv_ofReal_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (α * t))‖
      ≤ (N : ℝ)⁻¹ * (2 / ‖1 - Complex.exp (Complex.I * α)‖) := by
        gcongr; exact norm_sum_Icc_exp_mul_I_le hne N
    _ ≤ (N : ℝ)⁻¹ * (2 / (2 / Real.pi * |α|)) := by gcongr
    _ = Real.pi / ((N : ℝ) * |α|) := by
        field_simp [Nat.cast_ne_zero.mpr hN.ne', abs_ne_zero.mpr hα_ne, Real.pi_ne_zero]

/-- Exact pairwise trigonometric representation of `‖avgExpSum N α‖ ^ 2 - 1` for `N ≠ 0`. -/
theorem norm_avgExpSum_sq_sub_one_eq {N : ℕ} (hN : N ≠ 0) (α : ℝ) :
    ‖avgExpSum N α‖ ^ 2 - 1 =
      -(2 * ((N : ℝ) ^ 2)⁻¹ *
        ∑ t ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N, Real.sin (α * ((t : ℝ) - s) / 2) ^ 2) := by
  let S : ℂ := ∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (α * t))
  have hcast : ∀ t : ℕ,
      Complex.I * ((α : ℂ) * t) = ((α * (t : ℝ) : ℝ) : ℂ) * Complex.I := fun t ↦ by
    push_cast; ring
  have hSre : S.re = ∑ t ∈ Finset.Icc 1 N, Real.cos (α * t) := by
    simp only [S, Complex.re_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hcast, Complex.exp_ofReal_mul_I_re]
  have hSim : S.im = ∑ t ∈ Finset.Icc 1 N, Real.sin (α * t) := by
    simp only [S, Complex.im_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hcast, Complex.exp_ofReal_mul_I_im]
  have hSsq : ‖S‖ ^ 2 =
      ∑ t ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N, Real.cos (α * ((t : ℝ) - s)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hSre, hSim,
      ← sq, ← sq, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_sub, Real.cos_sub]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : (1 : ℝ) = ((N : ℝ) ^ 2)⁻¹ *
      ∑ _t ∈ Finset.Icc 1 N, ∑ _s ∈ Finset.Icc 1 N, (1 : ℝ) := by
    simp [Finset.sum_const, Nat.card_Icc, sq]; field_simp [hN']
  have hcos_id : ∀ t s : ℕ,
      Real.cos (α * ((t : ℝ) - s)) - 1 = -(2 * Real.sin (α * ((t : ℝ) - s) / 2) ^ 2) := by
    intro t s
    conv_lhs =>
      rw [show α * ((t : ℝ) - s) = 2 * (α * ((t : ℝ) - s) / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (α * ((t : ℝ) - s) / 2)]
  rw [avgExpSum_def, norm_mul, norm_inv_ofReal_natCast, mul_pow, inv_pow, hSsq]
  conv_lhs => rhs; rw [h1]
  rw [← mul_sub]
  simp_rw [← Finset.sum_sub_distrib, hcos_id, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

private lemma sum_Icc_sq_ge_cube_div_three (m : ℕ) :
    (m : ℝ) ^ 3 / 3 ≤ ∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ 2 := by
  suffices h : (m : ℝ) ^ 3 ≤ 3 * ∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ 2 by linarith
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]; push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith

/-- Quadratic lower bound on `1 - ‖avgExpSum N α‖ ^ 2` when `4 ≤ N` and `(N : ℝ) * |α| ≤ 4`
(these conditions automatically imply `|α| ≤ 1 < π`). -/
theorem one_sub_norm_avgExpSum_sq_ge {α : ℝ} {N : ℕ} (hN : 4 ≤ N) (hNα : (N : ℝ) * |α| ≤ 4) :
    (1 / 1800 : ℝ) * ((N : ℝ) * |α|) ^ 2 ≤ 1 - ‖avgExpSum N α‖ ^ 2 := by
  have hNeq : 1 - ‖avgExpSum N α‖ ^ 2 = 2 * ((N : ℝ) ^ 2)⁻¹ *
      ∑ t ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N, Real.sin (α * ((t : ℝ) - s) / 2) ^ 2 := by
    linarith [norm_avgExpSum_sq_sub_one_eq (by omega : N ≠ 0) α]
  rw [hNeq]
  set m := N / 2
  have h2m : 2 * m ≤ N := Nat.mul_div_le N 2
  have hmN : (2 / 5 : ℝ) * (N : ℝ) ≤ (m : ℝ) := by
    have : (2 : ℝ) * (N : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast (by omega : 2 * N ≤ 5 * m)
    linarith
  let f : ℕ × ℕ → ℕ × ℕ := fun q ↦ (q.1 + q.2, q.1)
  have hf_inj : Set.InjOn f (Finset.Icc 1 m ×ˢ Finset.Icc 1 m : Finset (ℕ × ℕ)) := by
    intro q₁ _ q₂ _ hq; simp only [f, Prod.mk.injEq] at hq; ext <;> omega
  have hf_sub :
      (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).image f ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at hq ⊢
    dsimp only [f]
    have hmN2 : 2 * m ≤ N := h2m
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hsum_sub :
      ∑ q ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, Real.sin (α * (q.2 : ℝ) / 2) ^ 2 ≤
        ∑ t ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N, Real.sin (α * ((t : ℝ) - s) / 2) ^ 2 := by
    rw [← Finset.sum_product']
    calc ∑ q ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, Real.sin (α * (q.2 : ℝ) / 2) ^ 2
        = ∑ p ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).image f,
            Real.sin (α * ((p.1 : ℝ) - p.2) / 2) ^ 2 := by
          rw [Finset.sum_image hf_inj]; exact Finset.sum_congr rfl fun q _ ↦ by simp [f]
      _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, Real.sin (α * ((p.1 : ℝ) - p.2) / 2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ ↦ sq_nonneg _
  have hsin_lb : ∀ d ∈ Finset.Icc 1 m,
      (25 / 144 : ℝ) * α ^ 2 * (d : ℝ) ^ 2 ≤ Real.sin (α * (d : ℝ) / 2) ^ 2 := by
    intro d hd; simp only [Finset.mem_Icc] at hd
    set x := |α| * (d : ℝ) / 2
    have hx0 : 0 ≤ x := by positivity
    have hdN : (d : ℝ) ≤ (N : ℝ) / 2 := by
      have : (2 : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * d ≤ N)
      linarith
    have hx1 : x ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hdN (abs_nonneg α)
      have hx_eq : x = (|α| * (d : ℝ)) / 2 := rfl
      linarith [hNα, show |α| * ((N : ℝ) / 2) = (N : ℝ) * |α| / 2 by ring]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hx3 : x ^ 3 ≤ x := by nlinarith
    have hsq : ((5 / 6 : ℝ) * x) ^ 2 ≤ Real.sin x ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.sin_ge_sub_cube hx0]) 2
    have hsin_abs : Real.sin x ^ 2 = Real.sin (α * (d : ℝ) / 2) ^ 2 := by
      rcases le_total 0 α with hα0 | hα0
      · simp only [x, abs_of_nonneg hα0]
      · simp only [x, abs_of_nonpos hα0]
        rw [show -α * (d : ℝ) / 2 = -(α * (d : ℝ) / 2) by ring, Real.sin_neg, neg_sq]
    have hxx : ((5 / 6 : ℝ) * x) ^ 2 = (25 / 144 : ℝ) * α ^ 2 * (d : ℝ) ^ 2 := by
      simp only [x]; ring_nf; rw [sq_abs]; ring
    linarith
  have hsum_m :
      (25 / 432 : ℝ) * α ^ 2 * (m : ℝ) ^ 4 ≤
        ∑ q ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, Real.sin (α * (q.2 : ℝ) / 2) ^ 2 := by
    rw [Finset.sum_product]
    calc (25 / 432 : ℝ) * α ^ 2 * (m : ℝ) ^ 4
        = (m : ℝ) * ((25 / 144 : ℝ) * α ^ 2 * ((m : ℝ) ^ 3 / 3)) := by ring
      _ ≤ (m : ℝ) * ((25 / 144 : ℝ) * α ^ 2 * ∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ 2) := by
          gcongr; exact sum_Icc_sq_ge_cube_div_three m
      _ = ∑ _s ∈ Finset.Icc 1 m, ∑ d ∈ Finset.Icc 1 m, (25 / 144 : ℝ) * α ^ 2 * (d : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            Finset.mul_sum]
      _ ≤ ∑ _s ∈ Finset.Icc 1 m, ∑ d ∈ Finset.Icc 1 m, Real.sin (α * (d : ℝ) / 2) ^ 2 :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum hsin_lb
  have hm4 : (16 / 625 : ℝ) * (N : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := by
    linarith [pow_le_pow_left₀ (by positivity) hmN 4,
      show ((2 / 5 : ℝ) * (N : ℝ)) ^ 4 = (16 / 625 : ℝ) * (N : ℝ) ^ 4 by ring]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (1 / 1800 : ℝ) * ((N : ℝ) * |α|) ^ 2
      ≤ (2 / 675 : ℝ) * ((N : ℝ) * |α|) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = 2 * ((N : ℝ) ^ 2)⁻¹ * ((25 / 432 : ℝ) * α ^ 2 * ((16 / 625 : ℝ) * (N : ℝ) ^ 4)) := by
        rw [mul_pow, sq_abs]; field_simp [hNpos.ne']; ring
    _ ≤ 2 * ((N : ℝ) ^ 2)⁻¹ * ((25 / 432 : ℝ) * α ^ 2 * (m : ℝ) ^ 4) := by gcongr
    _ ≤ 2 * ((N : ℝ) ^ 2)⁻¹ *
          ∑ t ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N, Real.sin (α * ((t : ℝ) - s) / 2) ^ 2 := by
        gcongr; exact hsum_m.trans hsum_sub

/-- If `u n ∈ [-π, π]`, `N n → ∞`, and `‖avgExpSum (N n) (u n)‖ → 1`, then
`(N n : ℝ) * u n → 0` and `avgExpSum (N n) (u n) → 1`. -/
theorem tendsto_mul_sub_zero_of_norm_avgExpSum_tendsto_one
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Set.Icc (-Real.pi) Real.pi)
    (hnorm : Tendsto (fun n ↦ ‖avgExpSum (N n) (u n)‖) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (N n : ℝ) * u n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ avgExpSum (N n) (u n)) atTop (𝓝 1) := by
  have hev_norm := hnorm.eventually (eventually_gt_nhds (by linarith [Real.pi_lt_four] :
    Real.pi / 4 < 1))
  have hev_N : ∀ᶠ n in atTop, 4 ≤ N n := hN.eventually_ge_atTop 4
  have hev_le4 : ∀ᶠ n in atTop, (N n : ℝ) * |u n| ≤ 4 := by
    filter_upwards [hev_norm, hev_N] with n hn_norm hn4
    by_contra hgt; push Not at hgt
    have hu_pos : 0 < |u n| := by
      by_contra hle
      have h0 : |u n| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      rw [h0, mul_zero] at hgt; linarith
    have hbd := norm_avgExpSum_le_pi_div (abs_pos.mp hu_pos)
      (abs_le.mpr (hu n)) (by omega : 0 < N n)
    have hlt := div_lt_div_of_pos_left Real.pi_pos zero_lt_four hgt
    linarith
  have hev_sq : ∀ᶠ n in atTop,
      (1 / 1800 : ℝ) * ((N n : ℝ) * |u n|) ^ 2 ≤ 1 - ‖avgExpSum (N n) (u n)‖ ^ 2 := by
    filter_upwards [hev_N, hev_le4] with n hn4 hn_le4
    exact one_sub_norm_avgExpSum_sq_ge hn4 hn_le4
  have hsub_tend : Tendsto (fun n ↦ 1 - ‖avgExpSum (N n) (u n)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hnorm.pow 2)
  have hNu_sq : Tendsto (fun n ↦ ((N n : ℝ) * |u n|) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub_tend
      (Eventually.of_forall fun _ ↦ by positivity) hev_sq).const_mul (1800 : ℝ)
  have hNu_abs : Tendsto (fun n ↦ (N n : ℝ) * |u n|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hNu_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (hNu_abs.congr fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast]), ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hNu_abs
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hev_N] with n hn4
  have hN0 : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 : ℂ) = ((N n : ℝ) : ℂ)⁻¹ * ∑ _t ∈ Finset.Icc 1 (N n), (1 : ℂ) := by
    simp [Nat.card_Icc, Nat.cast_ne_zero.mpr (by omega : N n ≠ 0)]
  rw [avgExpSum_def]; conv_lhs => arg 1; arg 2; rw [h1]
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv_ofReal_natCast]
  calc (N n : ℝ)⁻¹ * ‖∑ t ∈ Finset.Icc 1 (N n), (Complex.exp (Complex.I * (u n * t)) - 1)‖
      ≤ (N n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (N n), ‖Complex.exp (Complex.I * (u n * t)) - 1‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (N n : ℝ)⁻¹ * ∑ _t ∈ Finset.Icc 1 (N n), ((N n : ℝ) * |u n|) := by
        gcongr with t ht
        have ht_le : (t : ℝ) ≤ (N n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
        rw [show Complex.I * ((u n : ℂ) * (t : ℂ)) =
            Complex.I * ((u n * (t : ℝ) : ℝ) : ℂ) by push_cast; ring]
        refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
        rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, mul_comm |u n|]
        exact mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
    _ = (N n : ℝ) * |u n| := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp [hN0]

/-- Jordan's inequality bound on `‖avgExpSum N α‖` for `α ∈ [a, 2π - a]` (`0 < a`). -/
theorem norm_avgExpSum_le_of_mem_Icc {a : ℝ} (ha : 0 < a) {α : ℝ}
    (hα : α ∈ Set.Icc a (2 * Real.pi - a)) (N : ℕ) :
    ‖avgExpSum N α‖ ≤ Real.pi / ((N : ℝ) * a) := by
  by_cases hN : N = 0
  · subst hN; simp
  have hsin : a / Real.pi ≤ Real.sin (α / 2) := by
    rcases le_total (α / 2) (Real.pi / 2) with hhalf | hhalf
    · have hj := Real.mul_le_sin (by linarith [hα.1]) hhalf
      have : 2 / Real.pi * (a / 2) = a / Real.pi := by ring
      nlinarith [div_pos zero_lt_two Real.pi_pos, hα.1]
    · have hj := Real.mul_le_sin (x := Real.pi - α / 2) (by linarith [hα.2]) (by linarith)
      rw [Real.sin_pi_sub] at hj
      have : 2 / Real.pi * (a / 2) = a / Real.pi := by ring
      nlinarith [div_pos zero_lt_two Real.pi_pos, hα.2]
  have hsin_pos : 0 < Real.sin (α / 2) := lt_of_lt_of_le (div_pos ha Real.pi_pos) hsin
  have hlow : 2 * a / Real.pi ≤ ‖1 - Complex.exp (Complex.I * α)‖ := by
    rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_two, abs_of_pos hsin_pos]
    have : 2 * a / Real.pi = 2 * (a / Real.pi) := by ring
    linarith
  have hne : Complex.exp (Complex.I * α) ≠ 1 := fun heq ↦ by
    have : ‖1 - Complex.exp (Complex.I * α)‖ = 0 := by simp [heq]
    have : 0 < 2 * a / Real.pi := div_pos (mul_pos zero_lt_two ha) Real.pi_pos
    linarith
  rw [avgExpSum_def, norm_mul, norm_inv_ofReal_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (α * t))‖
      ≤ (N : ℝ)⁻¹ * (2 / ‖1 - Complex.exp (Complex.I * α)‖) := by
        gcongr; exact norm_sum_Icc_exp_mul_I_le hne N
    _ ≤ (N : ℝ)⁻¹ * (2 / (2 * a / Real.pi)) := by gcongr
    _ = Real.pi / ((N : ℝ) * a) := by field_simp [Nat.cast_ne_zero.mpr hN, ha.ne', Real.pi_ne_zero]

/-- If `θ₀ ∈ (0, π)`, `θ n ∈ [0, π]`, and `N n → ∞`, then both `avgExpSum (N n) (θ n + θ₀)`
and `avgExpSum (N n) (-θ n - θ₀)` converge to `0`. -/
theorem tendsto_avgExpSum_add_zero {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    {θ : ℕ → ℝ} (hθ : ∀ n, θ n ∈ Set.Icc 0 Real.pi) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ avgExpSum (N n) (θ n + θ₀)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ avgExpSum (N n) (-θ n - θ₀)) atTop (𝓝 0) := by
  set a := min θ₀ (Real.pi - θ₀)
  have ha : 0 < a := lt_min hθ₀.1 (sub_pos.mpr hθ₀.2)
  have hlim_rhs : Tendsto (fun n ↦ Real.pi / ((N n : ℝ) * a)) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hinv.const_mul (Real.pi / a)
  have h1 : Tendsto (fun n ↦ avgExpSum (N n) (θ n + θ₀)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
    exact norm_avgExpSum_le_of_mem_Icc ha ⟨(min_le_left _ _).trans (by linarith [(hθ n).1]),
      by have := min_le_right θ₀ (Real.pi - θ₀); linarith [(hθ n).2]⟩ (N n)
  have h2 : Tendsto (fun n ↦ starRingEnd ℂ (avgExpSum (N n) (θ n + θ₀))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_conj.tendsto 0).comp h1
  exact ⟨h1, h2.congr fun n ↦ by rw [← avgExpSum_neg]; ring_nf⟩

/-! ### 3. Polynomial sums, Lemma 1, and cross-frequency orthogonality -/

private lemma succ_pow_sub_pow_eq (t k : ℕ) :
    (t + 1 : ℝ) ^ (k + 1) - (t : ℝ) ^ (k + 1) =
      (k + 1 : ℝ) * (t : ℝ) ^ k +
        ∑ j ∈ Finset.range k, ((k + 1).choose j : ℝ) * (t : ℝ) ^ j := by
  have hbin := add_pow (t : ℝ) 1 (k + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, Nat.choose_succ_self_right]
    at hbin
  simp only [one_pow, mul_one, Nat.cast_one] at hbin
  rw [show ∑ j ∈ Finset.range k, (t : ℝ) ^ j * ((k + 1).choose j : ℝ) =
      ∑ j ∈ Finset.range k, ((k + 1).choose j : ℝ) * (t : ℝ) ^ j from
    Finset.sum_congr rfl fun _ _ ↦ by ring] at hbin
  push_cast at hbin; linarith

/-- Normalized sum of `k`-th powers over `Finset.Icc 1 T` converges to `(k + 1)⁻¹`. -/
theorem tendsto_inv_pow_sum_Icc_pow (k : ℕ) :
    Tendsto (fun T : ℕ ↦ ((T : ℝ) ^ (k + 1))⁻¹ * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ k)
      atTop (𝓝 ((k + 1 : ℝ)⁻¹)) := by
  set C : ℝ := ∑ j ∈ Finset.range k, ((k + 1).choose j : ℝ)
  have hev : ∀ᶠ T : ℕ in atTop,
      ((k + 1 : ℝ)⁻¹ * ((1 + (T : ℝ)⁻¹) ^ (k + 1) - ((T : ℝ)⁻¹) ^ (k + 1) - C * (T : ℝ)⁻¹)) ≤
        ((T : ℝ) ^ (k + 1))⁻¹ * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ k ∧
      ((T : ℝ) ^ (k + 1))⁻¹ * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ k ≤
        (k + 1 : ℝ)⁻¹ * (1 + (T : ℝ)⁻¹) ^ (k + 1) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hk0 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have htel : ∑ t ∈ Finset.Icc 1 T, ((t + 1 : ℝ) ^ (k + 1) - (t : ℝ) ^ (k + 1)) =
        (T + 1 : ℝ) ^ (k + 1) - 1 := by
      rw [show Finset.Icc 1 T = Finset.Ico 1 (T + 1) by ext x; simp, Finset.sum_Ico_eq_sum_range]
      have hsub := Finset.sum_range_sub (fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ (k + 1)) T
      simp only [Nat.cast_add, Nat.cast_one, zero_add, one_pow] at hsub
      exact (Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring).trans hsub
    have hsplit : (T + 1 : ℝ) ^ (k + 1) - 1 =
        (k + 1 : ℝ) * (∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ k) +
          ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range k, ((k + 1).choose j : ℝ) * (t : ℝ) ^ j := by
      rw [← htel]; simp_rw [succ_pow_sub_pow_eq, Finset.sum_add_distrib, Finset.mul_sum]
    have hR0 : 0 ≤ ∑ t ∈ Finset.Icc 1 T,
        ∑ j ∈ Finset.range k, ((k + 1).choose j : ℝ) * (t : ℝ) ^ j :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hRC : ∑ t ∈ Finset.Icc 1 T,
        ∑ j ∈ Finset.range k, ((k + 1).choose j : ℝ) * (t : ℝ) ^ j ≤ C * (T : ℝ) ^ k := by
      cases k with
      | zero => simp [C]
      | succ m =>
        calc ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range (m + 1), ((m + 2).choose j : ℝ) * (t : ℝ) ^ j
            ≤ ∑ _t ∈ Finset.Icc 1 T, (C * (T : ℝ) ^ m) := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              calc ∑ j ∈ Finset.range (m + 1), ((m + 2).choose j : ℝ) * (t : ℝ) ^ j
                  ≤ ∑ j ∈ Finset.range (m + 1), ((m + 2).choose j : ℝ) * (T : ℝ) ^ m := by
                    gcongr with j hj
                    exact (pow_le_pow_left₀ (Nat.cast_nonneg t)
                      (by exact_mod_cast (Finset.mem_Icc.mp ht).2) j).trans
                      (pow_le_pow_right₀ (by exact_mod_cast hT)
                        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
                _ = C * (T : ℝ) ^ m := by simp [C, Finset.sum_mul]
          _ = C * (T : ℝ) ^ (m + 1) := by
              simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    have hpow_pos : 0 < (k + 1 : ℝ) * (T : ℝ) ^ (k + 1) := by positivity
    have hdiv : (1 + (T : ℝ)⁻¹) ^ (k + 1) = (T + 1 : ℝ) ^ (k + 1) * ((T : ℝ) ^ (k + 1))⁻¹ := by
      calc (1 + (T : ℝ)⁻¹) ^ (k + 1) = ((T + 1 : ℝ) * (T : ℝ)⁻¹) ^ (k + 1) := by
            rw [add_mul, one_mul, mul_inv_cancel₀ hT0.ne', add_comm]
        _ = (T + 1 : ℝ) ^ (k + 1) * ((T : ℝ) ^ (k + 1))⁻¹ := by rw [mul_pow, inv_pow]
    have h1 := mul_le_mul_of_nonneg_left (show (T + 1 : ℝ) ^ (k + 1) - 1 - C * (T : ℝ) ^ k ≤
        (k + 1 : ℝ) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ k by linarith) (inv_nonneg.mpr hpow_pos.le)
    have h2 := mul_le_mul_of_nonneg_left (show (k + 1 : ℝ) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ k ≤
        (T + 1 : ℝ) ^ (k + 1) by linarith) (inv_nonneg.mpr hpow_pos.le)
    rw [show ((k + 1 : ℝ) * (T : ℝ) ^ (k + 1))⁻¹ *
        ((k + 1 : ℝ) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ k) =
        ((T : ℝ) ^ (k + 1))⁻¹ * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ k by
      field_simp [hk0.ne', hT0.ne']] at h1 h2
    rw [show ((k + 1 : ℝ) * (T : ℝ) ^ (k + 1))⁻¹ *
        ((T + 1 : ℝ) ^ (k + 1) - 1 - C * (T : ℝ) ^ k) =
        (k + 1 : ℝ)⁻¹ * ((1 + (T : ℝ)⁻¹) ^ (k + 1) - ((T : ℝ)⁻¹) ^ (k + 1) - C * (T : ℝ)⁻¹) by
      rw [hdiv, inv_pow]; field_simp [hk0.ne', hT0.ne']; ring] at h1
    rw [show ((k + 1 : ℝ) * (T : ℝ) ^ (k + 1))⁻¹ * (T + 1 : ℝ) ^ (k + 1) =
        (k + 1 : ℝ)⁻¹ * (1 + (T : ℝ)⁻¹) ^ (k + 1) by
      rw [hdiv]; field_simp [hk0.ne', hT0.ne']] at h2
    exact ⟨h1, h2⟩
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlow_t : Tendsto (fun T : ℕ ↦ (k + 1 : ℝ)⁻¹ *
      ((1 + (T : ℝ)⁻¹) ^ (k + 1) - ((T : ℝ)⁻¹) ^ (k + 1) - C * (T : ℝ)⁻¹))
      atTop (𝓝 ((k + 1 : ℝ)⁻¹)) := by
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ)).add hinv).pow (k + 1)).sub
      (hinv.pow (k + 1))).sub (hinv.const_mul C)).const_mul (k + 1 : ℝ)⁻¹
  have hup_t : Tendsto (fun T : ℕ ↦ (k + 1 : ℝ)⁻¹ * (1 + (T : ℝ)⁻¹) ^ (k + 1))
      atTop (𝓝 ((k + 1 : ℝ)⁻¹)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add hinv).pow (k + 1)).const_mul (k + 1 : ℝ)⁻¹
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hup_t
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

private lemma norm_inv_pow_sum_Icc_pow_mul_exp_le_one (N k : ℕ) (γ : ℝ) :
    ‖(((N : ℝ) ^ (k + 1) : ℝ) : ℂ)⁻¹ *
        ∑ t ∈ Finset.Icc 1 N, (t : ℂ) ^ k * Complex.exp (Complex.I * (γ * t))‖ ≤ 1 := by
  by_cases hN : N = 0
  · subst hN; simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ((N : ℝ) ^ (k + 1))⁻¹ *
        ‖∑ t ∈ Finset.Icc 1 N, (t : ℂ) ^ k * Complex.exp (Complex.I * (γ * t))‖
      ≤ ((N : ℝ) ^ (k + 1))⁻¹ *
          ∑ t ∈ Finset.Icc 1 N, ‖(t : ℂ) ^ k * Complex.exp (Complex.I * (γ * t))‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ ((N : ℝ) ^ (k + 1))⁻¹ * ∑ _t ∈ Finset.Icc 1 N, (N : ℝ) ^ k := by
        gcongr with t ht
        rw [norm_mul, norm_pow, Complex.norm_natCast, norm_exp_I_mul_nat, mul_one]
        exact pow_le_pow_left₀ (Nat.cast_nonneg t)
          (by exact_mod_cast (Finset.mem_Icc.mp ht).2) k
    _ = 1 := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [← pow_succ']
        exact inv_mul_cancel₀ (pow_ne_zero (k + 1) hNpos.ne')

private lemma tendsto_inv_pow_sum_Icc_pow_mul_exp_zero {γ : ℝ}
    (hγ : Complex.exp (Complex.I * γ) ≠ 1) (k : ℕ) :
    Tendsto
      (fun N : ℕ ↦ (((N : ℝ) ^ (k + 1) : ℝ) : ℂ)⁻¹ *
        ∑ t ∈ Finset.Icc 1 N, (t : ℂ) ^ k * Complex.exp (Complex.I * (γ * t)))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ ↦ (4 / ‖1 - Complex.exp (Complex.I * γ)‖) * (N : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
      (4 / ‖1 - Complex.exp (Complex.I * γ)‖)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ((N : ℝ) ^ (k + 1))⁻¹ *
        ‖∑ t ∈ Finset.Icc 1 N, (t : ℂ) ^ k * Complex.exp (Complex.I * (γ * t))‖
      ≤ ((N : ℝ) ^ (k + 1))⁻¹ * (4 * (N : ℝ) ^ k / ‖1 - Complex.exp (Complex.I * γ)‖) := by
        gcongr; exact norm_sum_Icc_pow_mul_exp_mul_I_le hγ k N
    _ = (4 / ‖1 - Complex.exp (Complex.I * γ)‖) * (N : ℝ)⁻¹ := by field_simp [hNpos.ne']; ring

/-- Weighted two-dimensional complex exponential averages vanish along `atTop ×ˢ atTop`
whenever at least one frequency satisfies `\mathrm{exp}(i α) ≠ 1` or `\mathrm{exp}(i β) ≠ 1`. -/
theorem tendsto_twoDim_weighted_exp_zero {α β : ℝ}
    (hαβ : Complex.exp (Complex.I * α) ≠ 1 ∨ Complex.exp (Complex.I * β) ≠ 1) (k₁ k₂ : ℕ) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        (((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1) : ℝ) : ℂ)⁻¹ *
          ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
            (t : ℂ) ^ k₁ * (s : ℂ) ^ k₂ * Complex.exp (Complex.I * (α * t + β * s)))
      (atTop ×ˢ atTop) (𝓝 0) := by
  let f : ℕ → ℂ := fun T ↦ (((T : ℝ) ^ (k₁ + 1) : ℝ) : ℂ)⁻¹ *
    ∑ t ∈ Finset.Icc 1 T, (t : ℂ) ^ k₁ * Complex.exp (Complex.I * (α * t))
  let g : ℕ → ℂ := fun S ↦ (((S : ℝ) ^ (k₂ + 1) : ℝ) : ℂ)⁻¹ *
    ∑ s ∈ Finset.Icc 1 S, (s : ℂ) ^ k₂ * Complex.exp (Complex.I * (β * s))
  have hfact : ∀ p : ℕ × ℕ,
      (((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1) : ℝ) : ℂ)⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℂ) ^ k₁ * (s : ℂ) ^ k₂ * Complex.exp (Complex.I * (α * t + β * s)) =
        f p.1 * g p.2 := fun p ↦ by
    simp only [f, g]
    have hexp : ∀ t s : ℕ,
        (t : ℂ) ^ k₁ * (s : ℂ) ^ k₂ * Complex.exp (Complex.I * ((α : ℂ) * t + (β : ℂ) * s)) =
          ((t : ℂ) ^ k₁ * Complex.exp (Complex.I * (α * t))) *
            ((s : ℂ) ^ k₂ * Complex.exp (Complex.I * (β * s))) := fun t s ↦ by
      rw [mul_add, Complex.exp_add]; ring
    simp_rw [hexp, ← Finset.sum_mul_sum]; push_cast; ring
  simp_rw [hfact]; rw [tendsto_zero_iff_norm_tendsto_zero]
  rcases hαβ with hα | hβ
  · have hf0 : Tendsto (fun p : ℕ × ℕ ↦ ‖f p.1‖) (atTop ×ˢ atTop) (𝓝 0) :=
      ((tendsto_inv_pow_sum_Icc_pow_mul_exp_zero hα k₁).norm.comp tendsto_fst).trans (by simp)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf0
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_inv_pow_sum_Icc_pow_mul_exp_le_one p.2 k₂ β))
  · have hg0 : Tendsto (fun p : ℕ × ℕ ↦ ‖g p.2‖) (atTop ×ˢ atTop) (𝓝 0) :=
      ((tendsto_inv_pow_sum_Icc_pow_mul_exp_zero hβ k₂).norm.comp tendsto_snd).trans (by simp)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg0
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
          (norm_inv_pow_sum_Icc_pow_mul_exp_le_one p.1 k₁ α))

private lemma exp_I_mul_ne_one_of_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Complex.exp (Complex.I * θ) ≠ 1 := by
  intro heq
  have hnorm : ‖Complex.exp (Complex.I * θ) - 1‖ = 0 := by simp [heq]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two] at hnorm
  have hsin := Real.sin_pos_of_pos_of_lt_pi (x := θ / 2)
    (by linarith [hθ.1]) (by linarith [hθ.2])
  linarith [abs_pos.mpr hsin.ne']

private lemma exp_I_mul_ne_one_of_abs_lt_pi {θ : ℝ} (hθ0 : θ ≠ 0) (hθ : |θ| < Real.pi) :
    Complex.exp (Complex.I * θ) ≠ 1 := by
  intro heq
  have hnorm : ‖1 - Complex.exp (Complex.I * θ)‖ = 0 := by simp [heq]
  have hlow := two_div_pi_mul_abs_le_norm_one_sub_exp hθ.le
  have hpos : 0 < 2 / Real.pi * |θ| := mul_pos (div_pos zero_lt_two Real.pi_pos) (abs_pos.mpr hθ0)
  linarith

private lemma exp_I_mul_two_ne_one_of_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ≠ 1 :=
  exp_I_mul_ne_one_of_Ioo (θ := 2 * θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

private lemma tendsto_oneDim_weighted_cos_sin_zero {θ : ℝ}
    (hθ : Complex.exp (Complex.I * θ) ≠ 1) (k : ℕ) :
    Tendsto
        (fun N : ℕ ↦ ((N : ℝ) ^ (k + 1))⁻¹ * ∑ t ∈ Finset.Icc 1 N, (t : ℝ) ^ k * Real.cos (θ * t))
        atTop (𝓝 0) ∧
      Tendsto
        (fun N : ℕ ↦ ((N : ℝ) ^ (k + 1))⁻¹ * ∑ t ∈ Finset.Icc 1 N, (t : ℝ) ^ k * Real.sin (θ * t))
        atTop (𝓝 0) := by
  have h0 := tendsto_inv_pow_sum_Icc_pow_mul_exp_zero hθ k
  have hcast : ∀ t : ℕ, (t : ℂ) ^ k * Complex.exp (Complex.I * (θ * t)) =
      (((t : ℝ) ^ k : ℝ) : ℂ) * Complex.exp (((θ * (t : ℝ) : ℝ) : ℂ) * Complex.I) := fun t ↦ by
    push_cast; congr 2; ring
  refine ⟨?_, ?_⟩
  · have h := (Complex.continuous_re.tendsto 0).comp h0; rw [Complex.zero_re] at h
    refine h.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
      rw [hcast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re])
  · have h := (Complex.continuous_im.tendsto 0).comp h0; rw [Complex.zero_im] at h
    refine h.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
      rw [hcast, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im])

private lemma tendsto_twoDim_weighted_cos_sin_zero {α β : ℝ}
    (hαβ : Complex.exp (Complex.I * α) ≠ 1 ∨ Complex.exp (Complex.I * β) ≠ 1) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos (α * t + β * s))
        (atTop ×ˢ atTop) (𝓝 0) ∧
      Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
          ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
            (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.sin (α * t + β * s))
        (atTop ×ˢ atTop) (𝓝 0) := by
  have h0 := tendsto_twoDim_weighted_exp_zero hαβ k₁ k₂
  have hcast : ∀ t s : ℕ, (t : ℂ) ^ k₁ * (s : ℂ) ^ k₂ *
      Complex.exp (Complex.I * ((α : ℂ) * t + (β : ℂ) * s)) =
      (((t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ : ℝ) : ℂ) *
        Complex.exp (((α * (t : ℝ) + β * (s : ℝ) : ℝ) : ℂ) * Complex.I) := fun t s ↦ by
    push_cast; congr 2; ring
  refine ⟨?_, ?_⟩
  · have h := (Complex.continuous_re.tendsto 0).comp h0; rw [Complex.zero_re] at h
    refine h.congr fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [hcast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re])
  · have h := (Complex.continuous_im.tendsto 0).comp h0; rw [Complex.zero_im] at h
    refine h.congr fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
      rw [Complex.im_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [hcast, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im])

private lemma tendsto_twoDim_cos_of_ne {θ₁ θ₂ : ℝ}
    (h₁ : Complex.exp (Complex.I * θ₁) ≠ 1) (h₂ : Complex.exp (Complex.I * θ₂) ≠ 1) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos (θ₁ * t + θ₂ * s))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have ht := tendsto_oneDim_weighted_cos_sin_zero h₁ k₁
  have hs := tendsto_oneDim_weighted_cos_sin_zero h₂ k₂
  have h := ((ht.1.comp (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))).mul
    (hs.1.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))))).sub
    ((ht.2.comp (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))).mul
    (hs.2.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))))
  rw [mul_zero, sub_zero] at h
  refine h.congr fun p ↦ ?_; dsimp only [Function.comp_def]
  have hterm : ∀ t s : ℕ, (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos (θ₁ * t + θ₂ * s) =
      ((t : ℝ) ^ k₁ * Real.cos (θ₁ * t)) * ((s : ℝ) ^ k₂ * Real.cos (θ₂ * s)) -
        ((t : ℝ) ^ k₁ * Real.sin (θ₁ * t)) * ((s : ℝ) ^ k₂ * Real.sin (θ₂ * s)) := fun t s ↦ by
    rw [Real.cos_add]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul_sum, mul_sub, mul_inv]; ring

private lemma tendsto_twoDim_sin_of_ne {θ₁ θ₂ : ℝ}
    (h₁ : Complex.exp (Complex.I * θ₁) ≠ 1) (h₂ : Complex.exp (Complex.I * θ₂) ≠ 1) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.sin (θ₁ * t + θ₂ * s))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have ht := tendsto_oneDim_weighted_cos_sin_zero h₁ k₁
  have hs := tendsto_oneDim_weighted_cos_sin_zero h₂ k₂
  have h := ((ht.2.comp (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))).mul
    (hs.1.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))))).add
    ((ht.1.comp (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))).mul
    (hs.2.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))))
  rw [mul_zero, add_zero] at h
  refine h.congr fun p ↦ ?_; dsimp only [Function.comp_def]
  have hterm : ∀ t s : ℕ, (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.sin (θ₁ * t + θ₂ * s) =
      ((t : ℝ) ^ k₁ * Real.sin (θ₁ * t)) * ((s : ℝ) ^ k₂ * Real.cos (θ₂ * s)) +
        ((t : ℝ) ^ k₁ * Real.cos (θ₁ * t)) * ((s : ℝ) ^ k₂ * Real.sin (θ₂ * s)) := fun t s ↦ by
    rw [Real.sin_add]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul_sum, mul_add, mul_inv]; ring

private lemma tendsto_twoDim_poly_avg (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2, (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂)
      (atTop ×ˢ atTop) (𝓝 (((k₁ + 1 : ℝ) * (k₂ + 1))⁻¹)) := by
  have hmul := ((tendsto_inv_pow_sum_Icc_pow k₁).comp
      (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))).mul
    ((tendsto_inv_pow_sum_Icc_pow k₂).comp
      (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))))
  rw [← mul_inv] at hmul
  refine hmul.congr fun p ↦ ?_; dsimp only [Function.comp_def]
  rw [← Finset.sum_mul_sum, mul_inv]; ring

/-- Weighted two-dimensional average of `\cos^2(\theta_1 t + \theta_2 s)` converges to
`1 / (2 (k₁ + 1)(k₂ + 1))` for all `θ₁, θ₂ ∈ (0, π)`. -/
theorem tendsto_twoDim_cos_sq {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ioo 0 Real.pi)
    (h₂ : θ₂ ∈ Set.Ioo 0 Real.pi) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos (θ₁ * t + θ₂ * s) ^ 2)
      (atTop ×ˢ atTop) (𝓝 ((2 * (k₁ + 1 : ℝ) * (k₂ + 1))⁻¹)) := by
  have hadd := ((tendsto_twoDim_poly_avg k₁ k₂).const_mul (1 / 2 : ℝ)).add
    ((tendsto_twoDim_cos_of_ne (exp_I_mul_two_ne_one_of_Ioo h₁)
      (exp_I_mul_two_ne_one_of_Ioo h₂) k₁ k₂).const_mul (1 / 2 : ℝ))
  rw [show 1 / 2 * ((k₁ + 1 : ℝ) * (k₂ + 1))⁻¹ + 1 / 2 * 0 =
      (2 * (k₁ + 1 : ℝ) * (k₂ + 1))⁻¹ by field_simp; ring] at hadd
  refine hadd.congr fun p ↦ ?_
  have hterm : ∀ t s : ℕ, (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos (θ₁ * t + θ₂ * s) ^ 2 =
      1 / 2 * ((t : ℝ) ^ k₁ * (s : ℝ) ^ k₂) +
        1 / 2 * ((t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos ((2 * θ₁) * t + (2 * θ₂) * s)) := by
    intro t s
    have hcos_sq : Real.cos (θ₁ * t + θ₂ * s) ^ 2 =
        1 / 2 + 1 / 2 * Real.cos ((2 * θ₁) * t + (2 * θ₂) * s) := by
      rw [show (2 * θ₁) * (t : ℝ) + (2 * θ₂) * s = 2 * (θ₁ * t + θ₂ * s) by ring, Real.cos_two_mul]
      ring
    rw [hcos_sq]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]; ring

/-- Weighted two-dimensional average of `\sin^2(\theta_1 t + \theta_2 s)` converges to
`1 / (2 (k₁ + 1)(k₂ + 1))` for all `θ₁, θ₂ ∈ (0, π)`. -/
theorem tendsto_twoDim_sin_sq {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ioo 0 Real.pi)
    (h₂ : θ₂ ∈ Set.Ioo 0 Real.pi) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.sin (θ₁ * t + θ₂ * s) ^ 2)
      (atTop ×ˢ atTop) (𝓝 ((2 * (k₁ + 1 : ℝ) * (k₂ + 1))⁻¹)) := by
  have hsub := (tendsto_twoDim_poly_avg k₁ k₂).sub (tendsto_twoDim_cos_sq h₁ h₂ k₁ k₂)
  rw [show ((k₁ + 1 : ℝ) * (k₂ + 1))⁻¹ - (2 * (k₁ + 1 : ℝ) * (k₂ + 1))⁻¹ =
      (2 * (k₁ + 1 : ℝ) * (k₂ + 1))⁻¹ by
    field_simp [show (k₁ + 1 : ℝ) ≠ 0 by positivity, show (k₂ + 1 : ℝ) ≠ 0 by positivity]; ring]
    at hsub
  refine hsub.congr fun p ↦ ?_
  have hterm : ∀ t s : ℕ, (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.sin (θ₁ * t + θ₂ * s) ^ 2 =
      (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ -
        (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos (θ₁ * t + θ₂ * s) ^ 2 := fun t s ↦ by
    rw [show Real.sin (θ₁ * t + θ₂ * s) ^ 2 = 1 - Real.cos (θ₁ * t + θ₂ * s) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (θ₁ * t + θ₂ * s)]]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]

/-- Weighted two-dimensional average of `\cos(\theta_1 t + \theta_2 s)` converges to `0` for
all `θ₁, θ₂ ∈ (0, π)`. -/
theorem tendsto_twoDim_cos {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ioo 0 Real.pi)
    (h₂ : θ₂ ∈ Set.Ioo 0 Real.pi) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos (θ₁ * t + θ₂ * s))
      (atTop ×ˢ atTop) (𝓝 0) :=
  tendsto_twoDim_cos_of_ne
    (exp_I_mul_ne_one_of_Ioo ⟨h₁.1, lt_trans h₁.2 (by linarith [Real.pi_pos])⟩)
    (exp_I_mul_ne_one_of_Ioo ⟨h₂.1, lt_trans h₂.2 (by linarith [Real.pi_pos])⟩) k₁ k₂

/-- Weighted two-dimensional average of `\sin(\theta_1 t + \theta_2 s)` converges to `0` for
all `θ₁, θ₂ ∈ (0, π)`. -/
theorem tendsto_twoDim_sin {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ioo 0 Real.pi)
    (h₂ : θ₂ ∈ Set.Ioo 0 Real.pi) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.sin (θ₁ * t + θ₂ * s))
      (atTop ×ˢ atTop) (𝓝 0) :=
  tendsto_twoDim_sin_of_ne
    (exp_I_mul_ne_one_of_Ioo ⟨h₁.1, lt_trans h₁.2 (by linarith [Real.pi_pos])⟩)
    (exp_I_mul_ne_one_of_Ioo ⟨h₂.1, lt_trans h₂.2 (by linarith [Real.pi_pos])⟩) k₁ k₂

/-- Weighted two-dimensional average of `\sin(\theta_1 t + \theta_2 s) \cos(\theta_1 t +`
`\theta_2 s)` converges to `0` for all `θ₁, θ₂ ∈ (0, π)`. -/
theorem tendsto_twoDim_sin_mul_cos {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ioo 0 Real.pi)
    (h₂ : θ₂ ∈ Set.Ioo 0 Real.pi) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ *
            (Real.sin (θ₁ * t + θ₂ * s) * Real.cos (θ₁ * t + θ₂ * s)))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hsin := (tendsto_twoDim_sin_of_ne (exp_I_mul_two_ne_one_of_Ioo h₁)
    (exp_I_mul_two_ne_one_of_Ioo h₂) k₁ k₂).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at hsin
  refine hsin.congr fun p ↦ ?_
  have hterm : ∀ t s : ℕ,
      (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * (Real.sin (θ₁ * t + θ₂ * s) * Real.cos (θ₁ * t + θ₂ * s)) =
        1 / 2 * ((t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.sin ((2 * θ₁) * t + (2 * θ₂) * s)) := by
    intro t s
    rw [show (2 * θ₁) * (t : ℝ) + (2 * θ₂) * s = 2 * (θ₁ * t + θ₂ * s) by ring, Real.sin_two_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

private lemma cross_freq_exp_ne_one {l₁ μ₁ l₂ μ₂ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo 0 Real.pi) (hμ₁ : μ₁ ∈ Set.Ioo 0 Real.pi)
    (hl₂ : l₂ ∈ Set.Ioo 0 Real.pi) (hμ₂ : μ₂ ∈ Set.Ioo 0 Real.pi)
    (hne : (l₁, μ₁) ≠ (l₂, μ₂)) :
    (Complex.exp (Complex.I * ((l₁ + l₂ : ℝ) : ℂ)) ≠ 1 ∨
        Complex.exp (Complex.I * ((μ₁ + μ₂ : ℝ) : ℂ)) ≠ 1) ∧
      (Complex.exp (Complex.I * ((l₁ - l₂ : ℝ) : ℂ)) ≠ 1 ∨
        Complex.exp (Complex.I * ((μ₁ - μ₂ : ℝ) : ℂ)) ≠ 1) := by
  refine ⟨Or.inl (exp_I_mul_ne_one_of_Ioo (θ := l₁ + l₂) ⟨by linarith [hl₁.1, hl₂.1],
    by linarith [hl₁.2, hl₂.2]⟩), ?_⟩
  by_cases hl : l₁ = l₂
  · exact Or.inr (exp_I_mul_ne_one_of_abs_lt_pi (sub_ne_zero.mpr fun h ↦ hne (Prod.ext hl h))
      (abs_lt.mpr ⟨by linarith [hμ₁.1, hμ₂.2], by linarith [hμ₁.2, hμ₂.1]⟩))
  · exact Or.inl (exp_I_mul_ne_one_of_abs_lt_pi (sub_ne_zero.mpr hl)
      (abs_lt.mpr ⟨by linarith [hl₁.1, hl₂.2], by linarith [hl₁.2, hl₂.1]⟩))

/-- Cross-frequency orthogonality for cosine products at distinct `(l₁, μ₁) ≠ (l₂, μ₂)` in
`(0, π)²`. -/
theorem tendsto_twoDim_cos_mul_cos_of_ne {l₁ μ₁ l₂ μ₂ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo 0 Real.pi) (hμ₁ : μ₁ ∈ Set.Ioo 0 Real.pi)
    (hl₂ : l₂ ∈ Set.Ioo 0 Real.pi) (hμ₂ : μ₂ ∈ Set.Ioo 0 Real.pi)
    (hne : (l₁, μ₁) ≠ (l₂, μ₂)) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ *
            (Real.cos (l₁ * t + μ₁ * s) * Real.cos (l₂ * t + μ₂ * s)))
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨hadd, hsub⟩ := cross_freq_exp_ne_one hl₁ hμ₁ hl₂ hμ₂ hne
  have h := ((tendsto_twoDim_weighted_cos_sin_zero hadd k₁ k₂).1.add
    (tendsto_twoDim_weighted_cos_sin_zero hsub k₁ k₂).1).const_mul (1 / 2 : ℝ)
  rw [add_zero, mul_zero] at h
  refine h.congr fun p ↦ ?_
  have hterm : ∀ t s : ℕ,
      (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * (Real.cos (l₁ * t + μ₁ * s) * Real.cos (l₂ * t + μ₂ * s)) =
        1 / 2 * ((t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos ((l₁ + l₂) * t + (μ₁ + μ₂) * s) +
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos ((l₁ - l₂) * t + (μ₁ - μ₂) * s)) := by
    intro t s
    have htrig := Real.two_mul_cos_mul_cos (l₁ * t + μ₁ * s) (l₂ * t + μ₂ * s)
    rw [show (l₁ * t + μ₁ * s) + (l₂ * t + μ₂ * s) = (l₁ + l₂) * t + (μ₁ + μ₂) * s by ring,
      show (l₁ * t + μ₁ * s) - (l₂ * t + μ₂ * s) = (l₁ - l₂) * t + (μ₁ - μ₂) * s by ring] at htrig
    rw [show Real.cos (l₁ * t + μ₁ * s) * Real.cos (l₂ * t + μ₂ * s) =
        1 / 2 * (Real.cos ((l₁ + l₂) * t + (μ₁ + μ₂) * s) +
          Real.cos ((l₁ - l₂) * t + (μ₁ - μ₂) * s)) by linarith]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]; ring

/-- Cross-frequency orthogonality for sine products at distinct `(l₁, μ₁) ≠ (l₂, μ₂)` in
`(0, π)²`. -/
theorem tendsto_twoDim_sin_mul_sin_of_ne {l₁ μ₁ l₂ μ₂ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo 0 Real.pi) (hμ₁ : μ₁ ∈ Set.Ioo 0 Real.pi)
    (hl₂ : l₂ ∈ Set.Ioo 0 Real.pi) (hμ₂ : μ₂ ∈ Set.Ioo 0 Real.pi)
    (hne : (l₁, μ₁) ≠ (l₂, μ₂)) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ *
            (Real.sin (l₁ * t + μ₁ * s) * Real.sin (l₂ * t + μ₂ * s)))
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨hadd, hsub⟩ := cross_freq_exp_ne_one hl₁ hμ₁ hl₂ hμ₂ hne
  have h := ((tendsto_twoDim_weighted_cos_sin_zero hsub k₁ k₂).1.sub
    (tendsto_twoDim_weighted_cos_sin_zero hadd k₁ k₂).1).const_mul (1 / 2 : ℝ)
  rw [sub_zero, mul_zero] at h
  refine h.congr fun p ↦ ?_
  have hterm : ∀ t s : ℕ,
      (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * (Real.sin (l₁ * t + μ₁ * s) * Real.sin (l₂ * t + μ₂ * s)) =
        1 / 2 * ((t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos ((l₁ - l₂) * t + (μ₁ - μ₂) * s) -
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.cos ((l₁ + l₂) * t + (μ₁ + μ₂) * s)) := by
    intro t s
    have htrig := Real.two_mul_sin_mul_sin (l₁ * t + μ₁ * s) (l₂ * t + μ₂ * s)
    rw [show (l₁ * t + μ₁ * s) + (l₂ * t + μ₂ * s) = (l₁ + l₂) * t + (μ₁ + μ₂) * s by ring,
      show (l₁ * t + μ₁ * s) - (l₂ * t + μ₂ * s) = (l₁ - l₂) * t + (μ₁ - μ₂) * s by ring] at htrig
    rw [show Real.sin (l₁ * t + μ₁ * s) * Real.sin (l₂ * t + μ₂ * s) =
        1 / 2 * (Real.cos ((l₁ - l₂) * t + (μ₁ - μ₂) * s) -
          Real.cos ((l₁ + l₂) * t + (μ₁ + μ₂) * s)) by linarith]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]; ring

/-- Cross-frequency orthogonality for cosine-sine products at distinct `(l₁, μ₁) ≠ (l₂, μ₂)` in
`(0, π)²`. -/
theorem tendsto_twoDim_cos_mul_sin_of_ne {l₁ μ₁ l₂ μ₂ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo 0 Real.pi) (hμ₁ : μ₁ ∈ Set.Ioo 0 Real.pi)
    (hl₂ : l₂ ∈ Set.Ioo 0 Real.pi) (hμ₂ : μ₂ ∈ Set.Ioo 0 Real.pi)
    (hne : (l₁, μ₁) ≠ (l₂, μ₂)) (k₁ k₂ : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (k₁ + 1) * (p.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 p.1, ∑ s ∈ Finset.Icc 1 p.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ *
            (Real.cos (l₁ * t + μ₁ * s) * Real.sin (l₂ * t + μ₂ * s)))
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨hadd, hsub⟩ := cross_freq_exp_ne_one hl₁ hμ₁ hl₂ hμ₂ hne
  have h := ((tendsto_twoDim_weighted_cos_sin_zero hadd k₁ k₂).2.sub
    (tendsto_twoDim_weighted_cos_sin_zero hsub k₁ k₂).2).const_mul (1 / 2 : ℝ)
  rw [sub_zero, mul_zero] at h
  refine h.congr fun p ↦ ?_
  have hterm : ∀ t s : ℕ,
      (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * (Real.cos (l₁ * t + μ₁ * s) * Real.sin (l₂ * t + μ₂ * s)) =
        1 / 2 * ((t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.sin ((l₁ + l₂) * t + (μ₁ + μ₂) * s) -
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * Real.sin ((l₁ - l₂) * t + (μ₁ - μ₂) * s)) := by
    intro t s
    have htrig := Real.two_mul_sin_mul_cos (l₂ * t + μ₂ * s) (l₁ * t + μ₁ * s)
    rw [show (l₂ * t + μ₂ * s) + (l₁ * t + μ₁ * s) = (l₁ + l₂) * t + (μ₁ + μ₂) * s by ring,
      show (l₂ * t + μ₂ * s) - (l₁ * t + μ₁ * s) = -((l₁ - l₂) * t + (μ₁ - μ₂) * s) by ring,
      Real.sin_neg] at htrig
    rw [show Real.cos (l₁ * t + μ₁ * s) * Real.sin (l₂ * t + μ₂ * s) =
        1 / 2 * (Real.sin ((l₁ + l₂) * t + (μ₁ + μ₂) * s) -
          Real.sin ((l₁ - l₂) * t + (μ₁ - μ₂) * s)) by linarith]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]; ring


end Papers.arxiv_2301_03229

end
