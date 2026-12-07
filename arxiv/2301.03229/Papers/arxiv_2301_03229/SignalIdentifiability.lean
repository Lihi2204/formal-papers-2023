module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v2), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2301_03229.TrigSums

/-!
# Moving-Sequence $L^2$ Identifiability for 2D Sinusoidal Signals

Formalization in Lean 4 with standard axioms of the deterministic moving-sequence $L^2$
distinguishability theorem for multi-component two-dimensional sinusoidal signals
(`arXiv:2301.03229v2`).

## Main declarations

* `sinusoidEval`, `sinusoidEval_def`, `avgSqSinusoidDiff`, `avgSqSinusoidDiff_def`,
  `avgSqSinusoidDiff_self`, `avgSqSinusoidDiff_nonneg`,
  `tendsto_params_of_tendsto_avgSqSinusoidDiff`

## Source correspondence

* `appendix.tex` (`\label{Appendix:1}`, `\label{Appendix:3}`,
  `arXiv:2301.03229v2`): deterministic moving-sequence $L^2$ parameter and rate identification
  backing Theorems 1 and 3 (`tendsto_params_of_tendsto_avgSqSinusoidDiff`).

## Regularity notes

* Requires nonvanishing amplitudes $(A_k^0, B_k^0) \neq (0, 0)$ and pairwise distinct frequencies
  $(\lambda_m^0, \mu_m^0) \neq (\lambda_n^0, \mu_n^0)$, and establishes recovery up to
  component permutations $\sigma_n \in S_p$.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2301_03229

/-! ### 4. Deterministic moving-sequence 2D $L^2$ distinguishability -/

/-- Evaluation of a `p`-component 2D sinusoidal signal at grid point `(t, s)`. -/
noncomputable def sinusoidEval {p : ℕ} (A B l m : Fin p → ℝ) (t s : ℕ) : ℝ :=
  ∑ k : Fin p, (A k * Real.cos (l k * t + m k * s) + B k * Real.sin (l k * t + m k * s))

/-- Definitional expansion of `sinusoidEval`. -/
theorem sinusoidEval_def {p : ℕ} (A B l m : Fin p → ℝ) (t s : ℕ) :
    sinusoidEval A B l m t s =
      ∑ k : Fin p, (A k * Real.cos (l k * t + m k * s) + B k * Real.sin (l k * t + m k * s)) :=
  rfl

/-- Mean squared difference over `Finset.Icc 1 T ×ˢ Finset.Icc 1 S` between two `p`-component
2D sinusoidal signals. -/
noncomputable def avgSqSinusoidDiff {p : ℕ} (A₀ B₀ l₀ m₀ A B l m : Fin p → ℝ)
    (T S : ℕ) : ℝ :=
  ((T : ℝ) * S)⁻¹ *
    ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
      (sinusoidEval A B l m t s - sinusoidEval A₀ B₀ l₀ m₀ t s) ^ 2

/-- Definitional expansion of `avgSqSinusoidDiff`. -/
theorem avgSqSinusoidDiff_def {p : ℕ} (A₀ B₀ l₀ m₀ A B l m : Fin p → ℝ) (T S : ℕ) :
    avgSqSinusoidDiff A₀ B₀ l₀ m₀ A B l m T S =
      ((T : ℝ) * S)⁻¹ *
        ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
          (sinusoidEval A B l m t s - sinusoidEval A₀ B₀ l₀ m₀ t s) ^ 2 :=
  rfl

/-- The mean squared difference of identical sinusoidal parameters is `0`. -/
@[simp]
theorem avgSqSinusoidDiff_self {p : ℕ} (A B l m : Fin p → ℝ) (T S : ℕ) :
    avgSqSinusoidDiff A B l m A B l m T S = 0 := by
  simp [avgSqSinusoidDiff]

/-- The mean squared difference is always nonnegative. -/
theorem avgSqSinusoidDiff_nonneg {p : ℕ} (A₀ B₀ l₀ m₀ A B l m : Fin p → ℝ) (T S : ℕ) :
    0 ≤ avgSqSinusoidDiff A₀ B₀ l₀ m₀ A B l m T S := by
  rw [avgSqSinusoidDiff_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sinusoidTerm_eq_complex (A B θ : ℝ) :
    ((A * Real.cos θ + B * Real.sin θ : ℝ) : ℂ) =
      ((A : ℂ) - Complex.I * B) / 2 * Complex.exp (Complex.I * θ) +
        ((A : ℂ) + Complex.I * B) / 2 * Complex.exp (Complex.I * (-θ)) := by
  have he1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  have he2 : Complex.exp (Complex.I * (-(θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [← Complex.ofReal_neg, mul_comm, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [he1, he2]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma sum_Icc_fin_comm {M : Type*} [AddCommMonoid M] (T S p : ℕ)
    (f : ℕ → ℕ → Fin p → M) :
    ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, ∑ j : Fin p, f t s j =
      ∑ j : Fin p, ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, f t s j := by
  simp_rw [Finset.sum_comm (s := Finset.Icc 1 S) (t := (Finset.univ : Finset (Fin p)))]
  exact Finset.sum_comm

private lemma sum_Icc_fin2_comm {M : Type*} [AddCommMonoid M] (T S p : ℕ)
    (f : ℕ → ℕ → Fin p → Fin p → M) :
    ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, ∑ j : Fin p, ∑ r : Fin p, f t s j r =
      ∑ j : Fin p, ∑ r : Fin p, ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, f t s j r := by
  simp_rw [sum_Icc_fin_comm T S p]

private lemma avg_sinusoidEval_mul_exp_eq {p : ℕ} (A B l m : Fin p → ℝ) (α β : ℝ) (T S : ℕ) :
    (((T : ℝ) * S : ℝ) : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        (sinusoidEval A B l m t s : ℂ) * Complex.exp (Complex.I * (-(α * t + β * s))) =
      ∑ j : Fin p,
        (((A j : ℂ) - Complex.I * B j) / 2 * avgExpSum T (l j - α) * avgExpSum S (m j - β) +
          ((A j : ℂ) + Complex.I * B j) / 2 * avgExpSum T (-l j - α) * avgExpSum S (-m j - β)) := by
  by_cases hT : T = 0; · subst hT; simp
  by_cases hS : S = 0; · subst hS; simp
  simp only [sinusoidEval_def, avgExpSum_def, Complex.ofReal_sum, sinusoidTerm_eq_complex,
    Finset.sum_mul]
  rw [sum_Icc_fin_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  have h1 : ∀ t s : ℕ, ((T : ℂ) * S)⁻¹ *
      (((A j : ℂ) - Complex.I * B j) / 2 * Complex.exp (Complex.I * (l j * t + m j * s)) *
        Complex.exp (Complex.I * (-(α * t + β * s)))) =
      (((A j : ℂ) - Complex.I * B j) / 2 *
        ((T : ℂ)⁻¹ * Complex.exp (Complex.I * ((l j - α) * t)))) *
        ((S : ℂ)⁻¹ * Complex.exp (Complex.I * ((m j - β) * s))) := fun t s ↦ by
    have he : Complex.exp (Complex.I * ((l j : ℂ) * t + (m j : ℂ) * s)) *
        Complex.exp (Complex.I * -((α : ℂ) * t + (β : ℂ) * s)) =
        Complex.exp (Complex.I * (((l j : ℂ) - α) * t)) *
          Complex.exp (Complex.I * (((m j : ℂ) - β) * s)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc ((T : ℂ) * S)⁻¹ *
          (((A j : ℂ) - Complex.I * B j) / 2 *
            Complex.exp (Complex.I * ((l j : ℂ) * t + (m j : ℂ) * s)) *
            Complex.exp (Complex.I * -((α : ℂ) * t + (β : ℂ) * s)))
        = ((T : ℂ) * S)⁻¹ * (((A j : ℂ) - Complex.I * B j) / 2) *
            (Complex.exp (Complex.I * ((l j : ℂ) * t + (m j : ℂ) * s)) *
              Complex.exp (Complex.I * -((α : ℂ) * t + (β : ℂ) * s))) := by ring
      _ = ((T : ℂ) * S)⁻¹ * (((A j : ℂ) - Complex.I * B j) / 2) *
            (Complex.exp (Complex.I * (((l j : ℂ) - α) * t)) *
              Complex.exp (Complex.I * (((m j : ℂ) - β) * s))) := by rw [he]
      _ = _ := by rw [mul_inv]; ring
  have h2 : ∀ t s : ℕ, ((T : ℂ) * S)⁻¹ *
      (((A j : ℂ) + Complex.I * B j) / 2 * Complex.exp (Complex.I * -(l j * t + m j * s)) *
        Complex.exp (Complex.I * (-(α * t + β * s)))) =
      (((A j : ℂ) + Complex.I * B j) / 2 *
        ((T : ℂ)⁻¹ * Complex.exp (Complex.I * ((-l j - α) * t)))) *
        ((S : ℂ)⁻¹ * Complex.exp (Complex.I * ((-m j - β) * s))) := fun t s ↦ by
    have he : Complex.exp (Complex.I * -((l j : ℂ) * t + (m j : ℂ) * s)) *
        Complex.exp (Complex.I * -((α : ℂ) * t + (β : ℂ) * s)) =
        Complex.exp (Complex.I * ((-(l j : ℂ) - α) * t)) *
          Complex.exp (Complex.I * ((-(m j : ℂ) - β) * s)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc ((T : ℂ) * S)⁻¹ *
          (((A j : ℂ) + Complex.I * B j) / 2 *
            Complex.exp (Complex.I * -((l j : ℂ) * t + (m j : ℂ) * s)) *
            Complex.exp (Complex.I * -((α : ℂ) * t + (β : ℂ) * s)))
        = ((T : ℂ) * S)⁻¹ * (((A j : ℂ) + Complex.I * B j) / 2) *
            (Complex.exp (Complex.I * -((l j : ℂ) * t + (m j : ℂ) * s)) *
              Complex.exp (Complex.I * -((α : ℂ) * t + (β : ℂ) * s))) := by ring
      _ = ((T : ℂ) * S)⁻¹ * (((A j : ℂ) + Complex.I * B j) / 2) *
            (Complex.exp (Complex.I * ((-(l j : ℂ) - α) * t)) *
              Complex.exp (Complex.I * ((-(m j : ℂ) - β) * s))) := by rw [he]
      _ = _ := by rw [mul_inv]; ring
  have h1' : ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, ((T : ℂ) * S)⁻¹ *
      (((A j : ℂ) - Complex.I * B j) / 2 * Complex.exp (Complex.I * (l j * t + m j * s)) *
        Complex.exp (Complex.I * -(α * t + β * s))) =
      ((A j : ℂ) - Complex.I * B j) / 2 *
        ((T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Complex.exp (Complex.I * ((l j - α) * t))) *
        ((S : ℂ)⁻¹ * ∑ s ∈ Finset.Icc 1 S, Complex.exp (Complex.I * ((m j - β) * s))) := by
    simp_rw [h1, ← Finset.sum_mul_sum, ← Finset.mul_sum]
  have h2' : ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, ((T : ℂ) * S)⁻¹ *
      (((A j : ℂ) + Complex.I * B j) / 2 * Complex.exp (Complex.I * -(l j * t + m j * s)) *
        Complex.exp (Complex.I * -(α * t + β * s))) =
      ((A j : ℂ) + Complex.I * B j) / 2 *
        ((T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Complex.exp (Complex.I * ((-l j - α) * t))) *
        ((S : ℂ)⁻¹ * ∑ s ∈ Finset.Icc 1 S, Complex.exp (Complex.I * ((-m j - β) * s))) := by
    simp_rw [h2, ← Finset.sum_mul_sum, ← Finset.mul_sum]
  have hsplit : ∀ t s : ℕ, ((T : ℂ) * S)⁻¹ *
      ((((A j : ℂ) - Complex.I * B j) / 2 * Complex.exp (Complex.I * (l j * t + m j * s)) +
        ((A j : ℂ) + Complex.I * B j) / 2 * Complex.exp (Complex.I * -(l j * t + m j * s))) *
        Complex.exp (Complex.I * -(α * t + β * s))) =
      ((T : ℂ) * S)⁻¹ * (((A j : ℂ) - Complex.I * B j) / 2 *
        Complex.exp (Complex.I * (l j * t + m j * s)) *
        Complex.exp (Complex.I * -(α * t + β * s))) +
      ((T : ℂ) * S)⁻¹ * (((A j : ℂ) + Complex.I * B j) / 2 *
        Complex.exp (Complex.I * -(l j * t + m j * s)) *
        Complex.exp (Complex.I * -(α * t + β * s))) := fun _ _ ↦ by ring
  calc ((T : ℂ) * S)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        ((((A j : ℂ) - Complex.I * B j) / 2 * Complex.exp (Complex.I * (l j * t + m j * s)) +
          ((A j : ℂ) + Complex.I * B j) / 2 * Complex.exp (Complex.I * -(l j * t + m j * s))) *
          Complex.exp (Complex.I * -(α * t + β * s)))
      = ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, (((T : ℂ) * S)⁻¹ *
          ((((A j : ℂ) - Complex.I * B j) / 2 * Complex.exp (Complex.I * (l j * t + m j * s)) +
            ((A j : ℂ) + Complex.I * B j) / 2 * Complex.exp (Complex.I * -(l j * t + m j * s))) *
            Complex.exp (Complex.I * -(α * t + β * s)))) := by simp_rw [Finset.mul_sum]
    _ = ((A j : ℂ) - Complex.I * B j) / 2 *
          ((T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Complex.exp (Complex.I * ((l j - α) * t))) *
          ((S : ℂ)⁻¹ * ∑ s ∈ Finset.Icc 1 S, Complex.exp (Complex.I * ((m j - β) * s))) +
        ((A j : ℂ) + Complex.I * B j) / 2 *
          ((T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Complex.exp (Complex.I * ((-l j - α) * t))) *
          ((S : ℂ)⁻¹ * ∑ s ∈ Finset.Icc 1 S, Complex.exp (Complex.I * ((-m j - β) * s))) := by
        simp_rw [hsplit, Finset.sum_add_distrib]
        rw [h1', h2']

private lemma abs_avg_cos_sin_le (T S : ℕ) (α β : ℝ) :
    |((T : ℝ) * S)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, Real.cos (α * t + β * s)| ≤
        ‖avgExpSum T α‖ * ‖avgExpSum S β‖ ∧
      |((T : ℝ) * S)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, Real.sin (α * t + β * s)| ≤
        ‖avgExpSum T α‖ * ‖avgExpSum S β‖ := by
  have hprod : avgExpSum T α * avgExpSum S β =
      ((((T : ℝ) * S)⁻¹ : ℝ) : ℂ) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        Complex.exp (((α * (t : ℝ) + β * (s : ℝ) : ℝ) : ℂ) * Complex.I) := by
    simp only [avgExpSum_def]
    have hsplit : ∀ t s : ℕ, Complex.exp (((α * (t : ℝ) + β * (s : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (α * t)) * Complex.exp (Complex.I * (β * s)) := fun t s ↦ by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hsplit, ← Finset.sum_mul_sum]; push_cast; ring
  have hre : (avgExpSum T α * avgExpSum S β).re =
      ((T : ℝ) * S)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, Real.cos (α * t + β * s) := by
    rw [hprod, Complex.re_ofReal_mul, Complex.re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun s _ ↦ Complex.exp_ofReal_mul_I_re _)
  have him : (avgExpSum T α * avgExpSum S β).im =
      ((T : ℝ) * S)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, Real.sin (α * t + β * s) := by
    rw [hprod, Complex.im_ofReal_mul, Complex.im_sum]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
      rw [Complex.im_sum]; exact Finset.sum_congr rfl fun s _ ↦ Complex.exp_ofReal_mul_I_im _)
  rw [← hre, ← him, ← norm_mul]
  exact ⟨Complex.abs_re_le_norm _, Complex.abs_im_le_norm _⟩

private lemma tendsto_atTop_min_natCast {T S : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hS : Tendsto S atTop atTop) :
    Tendsto (fun n ↦ min (T n : ℝ) (S n : ℝ)) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ by
    filter_upwards [tendsto_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hT) b,
      tendsto_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hS) b] with n hnT hnS
    exact le_min hnT hnS

private lemma avgSqSinusoid_true_tendsto {p : ℕ} (A₀ B₀ l₀ m₀ : Fin p → ℝ)
    (hl₀ : ∀ k, l₀ k ∈ Set.Ioo 0 Real.pi) (hm₀ : ∀ k, m₀ k ∈ Set.Ioo 0 Real.pi)
    (hfreq₀ : Pairwise fun j k : Fin p ↦ (l₀ j, m₀ j) ≠ (l₀ k, m₀ k))
    {T S : ℕ → ℕ} (hT : Tendsto T atTop atTop) (hS : Tendsto S atTop atTop) :
    Tendsto (fun n ↦ ((T n : ℝ) * S n)⁻¹ *
        ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n), sinusoidEval A₀ B₀ l₀ m₀ t s ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ k : Fin p, (A₀ k ^ 2 + B₀ k ^ 2))) := by
  have hTS := hT.prodMk hS
  have hdiag : ∀ k : Fin p,
      Tendsto (fun n ↦ ((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          (A₀ k * Real.cos (l₀ k * t + m₀ k * s) + B₀ k * Real.sin (l₀ k * t + m₀ k * s)) ^ 2)
        atTop (𝓝 ((1 / 2 : ℝ) * (A₀ k ^ 2 + B₀ k ^ 2))) := fun k ↦ by
    have hsum := (((tendsto_twoDim_cos_sq (hl₀ k) (hm₀ k) 0 0).comp hTS).const_mul
      (A₀ k ^ 2)).add (((tendsto_twoDim_sin_sq (hl₀ k) (hm₀ k) 0 0).comp hTS).const_mul
      (B₀ k ^ 2)) |>.add
      (((tendsto_twoDim_sin_mul_cos (hl₀ k) (hm₀ k) 0 0).comp hTS).const_mul (2 * A₀ k * B₀ k))
    have hlim : A₀ k ^ 2 * (2 * ((0 : ℕ) + 1 : ℝ) * ((0 : ℕ) + 1))⁻¹ +
        B₀ k ^ 2 * (2 * ((0 : ℕ) + 1 : ℝ) * ((0 : ℕ) + 1))⁻¹ + 2 * A₀ k * B₀ k * 0 =
        (1 / 2 : ℝ) * (A₀ k ^ 2 + B₀ k ^ 2) := by norm_num; ring
    rw [hlim] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp only [Function.comp_def]; simp only [pow_zero, one_mul, zero_add, pow_one]
    have hsq : ∀ t s : ℕ,
        (A₀ k * Real.cos (l₀ k * t + m₀ k * s) + B₀ k * Real.sin (l₀ k * t + m₀ k * s)) ^ 2 =
          A₀ k ^ 2 * Real.cos (l₀ k * t + m₀ k * s) ^ 2 +
            B₀ k ^ 2 * Real.sin (l₀ k * t + m₀ k * s) ^ 2 +
            2 * A₀ k * B₀ k * (Real.sin (l₀ k * t + m₀ k * s) * Real.cos (l₀ k * t + m₀ k * s)) :=
      fun _ _ ↦ by ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hoff : ∀ j k : Fin p, j ≠ k →
      Tendsto (fun n ↦ ((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          (A₀ j * Real.cos (l₀ j * t + m₀ j * s) + B₀ j * Real.sin (l₀ j * t + m₀ j * s)) *
            (A₀ k * Real.cos (l₀ k * t + m₀ k * s) + B₀ k * Real.sin (l₀ k * t + m₀ k * s)))
        atTop (𝓝 0) := fun j k hjk ↦ by
    have hsum := (((tendsto_twoDim_cos_mul_cos_of_ne (hl₀ j) (hm₀ j) (hl₀ k) (hm₀ k)
        (hfreq₀ hjk) 0 0).comp hTS).const_mul (A₀ j * A₀ k)).add
      (((tendsto_twoDim_sin_mul_sin_of_ne (hl₀ j) (hm₀ j) (hl₀ k) (hm₀ k)
        (hfreq₀ hjk) 0 0).comp hTS).const_mul (B₀ j * B₀ k)) |>.add
      (((tendsto_twoDim_cos_mul_sin_of_ne (hl₀ j) (hm₀ j) (hl₀ k) (hm₀ k)
        (hfreq₀ hjk) 0 0).comp hTS).const_mul (A₀ j * B₀ k)) |>.add
      (((tendsto_twoDim_cos_mul_sin_of_ne (hl₀ k) (hm₀ k) (hl₀ j) (hm₀ j)
        (hfreq₀ hjk.symm) 0 0).comp hTS).const_mul (B₀ j * A₀ k))
    have hlim : A₀ j * A₀ k * 0 + B₀ j * B₀ k * 0 + A₀ j * B₀ k * 0 + B₀ j * A₀ k * 0 = 0 := by
      ring
    rw [hlim] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp only [Function.comp_def]; simp only [pow_zero, one_mul, zero_add, pow_one]
    have hmul : ∀ t s : ℕ,
        (A₀ j * Real.cos (l₀ j * t + m₀ j * s) + B₀ j * Real.sin (l₀ j * t + m₀ j * s)) *
            (A₀ k * Real.cos (l₀ k * t + m₀ k * s) + B₀ k * Real.sin (l₀ k * t + m₀ k * s)) =
          A₀ j * A₀ k * (Real.cos (l₀ j * t + m₀ j * s) * Real.cos (l₀ k * t + m₀ k * s)) +
            B₀ j * B₀ k * (Real.sin (l₀ j * t + m₀ j * s) * Real.sin (l₀ k * t + m₀ k * s)) +
            A₀ j * B₀ k * (Real.cos (l₀ j * t + m₀ j * s) * Real.sin (l₀ k * t + m₀ k * s)) +
            B₀ j * A₀ k * (Real.cos (l₀ k * t + m₀ k * s) * Real.sin (l₀ j * t + m₀ j * s)) :=
      fun _ _ ↦ by ring
    simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hpair : ∀ j : Fin p,
      Tendsto (fun n ↦ ∑ k : Fin p, ((T n : ℝ) * S n)⁻¹ *
          ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            (A₀ j * Real.cos (l₀ j * t + m₀ j * s) + B₀ j * Real.sin (l₀ j * t + m₀ j * s)) *
              (A₀ k * Real.cos (l₀ k * t + m₀ k * s) + B₀ k * Real.sin (l₀ k * t + m₀ k * s)))
        atTop (𝓝 ((1 / 2 : ℝ) * (A₀ j ^ 2 + B₀ j ^ 2))) := fun j ↦ by
    have h' : Tendsto (fun n ↦ ∑ k : Fin p, ((T n : ℝ) * S n)⁻¹ *
          ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            (A₀ j * Real.cos (l₀ j * t + m₀ j * s) + B₀ j * Real.sin (l₀ j * t + m₀ j * s)) *
              (A₀ k * Real.cos (l₀ k * t + m₀ k * s) + B₀ k * Real.sin (l₀ k * t + m₀ k * s)))
        atTop (𝓝 (∑ k : Fin p, if j = k then (1 / 2 : ℝ) * (A₀ j ^ 2 + B₀ j ^ 2) else 0)) := by
      refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]; simpa only [sq] using hdiag j
      · simp only [hjk, ↓reduceIte]; exact hoff j k hjk
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h'
  have htot := tendsto_finsetSum Finset.univ fun j _ ↦ hpair j
  rw [← Finset.mul_sum] at htot
  refine htot.congr fun n ↦ ?_
  simp only [sinusoidEval_def, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [sum_Icc_fin2_comm]

private lemma perm_of_pairwise_disjoint_nonempty {p : ℕ} (J : Fin p → Finset (Fin p))
    (hne : ∀ k, (J k).Nonempty) (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (J k₁) (J k₂)) :
    ∃ σ : Equiv.Perm (Fin p), ∀ k, J k = {σ k} := by
  have hsum_le : ∑ k : Fin p, (J k).card ≤ p := by
    rw [← Finset.card_biUnion (fun k₁ _ k₂ _ h ↦ hdisj h)]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
  have hcard : ∀ k : Fin p, (J k).card = 1 := fun k ↦ by
    have hk_pos : 1 ≤ (J k).card := Finset.Nonempty.card_pos (hne k)
    have hrest : p - 1 ≤ ∑ j ∈ Finset.univ.erase k, (J j).card := by
      have h1 : ∑ _j ∈ Finset.univ.erase k, (1 : ℕ) ≤ ∑ j ∈ Finset.univ.erase k, (J j).card :=
        Finset.sum_le_sum fun j _ ↦ Finset.Nonempty.card_pos (hne j)
      simpa [Finset.card_erase_of_mem (Finset.mem_univ k)] using h1
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ (J j).card) (Finset.mem_univ k)
    have h1p : 1 ≤ p := Nat.pos_of_ne_zero (Fin.pos k).ne'
    omega
  let f : Fin p → Fin p := fun k ↦ (J k).min' (hne k)
  have hsing : ∀ k, J k = {f k} := fun k ↦ by
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcard k)
    have hmem : f k ∈ J k := Finset.min'_mem _ (hne k)
    rw [hj, Finset.mem_singleton] at hmem; rw [hj, hmem]
  have hf_inj : Function.Injective f := fun k₁ k₂ hf ↦ by
    by_contra hne_k
    exact Finset.disjoint_left.mp (hdisj hne_k)
      (by rw [hsing k₁]; exact Finset.mem_singleton_self _)
      (by rw [hsing k₂, hf]; exact Finset.mem_singleton_self _)
  exact ⟨Equiv.ofBijective f hf_inj.bijective_of_finite, hsing⟩

private lemma sinusoid_prod_id (A₁ B₁ A₂ B₂ θ₁ θ₂ : ℝ) :
    (A₁ * Real.cos θ₁ + B₁ * Real.sin θ₁) * (A₂ * Real.cos θ₂ + B₂ * Real.sin θ₂) =
      (A₁ * A₂ + B₁ * B₂) / 2 * Real.cos (θ₁ - θ₂) +
        (A₁ * A₂ - B₁ * B₂) / 2 * Real.cos (θ₁ + θ₂) +
        (A₁ * B₂ + B₁ * A₂) / 2 * Real.sin (θ₁ + θ₂) +
        (B₁ * A₂ - A₁ * B₂) / 2 * Real.sin (θ₁ - θ₂) := by
  rw [Real.cos_sub, Real.cos_add, Real.sin_add, Real.sin_sub]
  ring

private lemma avgSqSinusoid_approx_diff_tendsto_zero {p : ℕ} {M δ₁ δ₃ : ℝ}
    (hM : 0 ≤ M) (hδ₁ : 0 < δ₁) (hδ₃ : 0 < δ₃) {T S : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hS : Tendsto S atTop atTop)
    {A B l m : ℕ → Fin p → ℝ} (hAB : ∀ n k, |A n k| ≤ M ∧ |B n k| ≤ M)
    (hband : ∀ᶠ n in atTop, ∀ j : Fin p,
      l n j ∈ Set.Icc (δ₁ / 2) (Real.pi - δ₁ / 2) ∧
        m n j ∈ Set.Icc (δ₁ / 2) (Real.pi - δ₁ / 2))
    (hsep : ∀ᶠ n in atTop, ∀ j r : Fin p, j ≠ r →
      (δ₃ ≤ |l n j - l n r| ∧ |l n j - l n r| ≤ Real.pi) ∨
        (δ₃ ≤ |m n j - m n r| ∧ |m n j - m n r| ≤ Real.pi)) :
    Tendsto (fun n ↦ ((T n : ℝ) * S n)⁻¹ *
        ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          sinusoidEval (A n) (B n) (l n) (m n) t s ^ 2 -
        (1 / 2 : ℝ) * ∑ j : Fin p, (A n j ^ 2 + B n j ^ 2))
      atTop (𝓝 0) := by
  have hmin_inv := tendsto_inv_atTop_zero.comp (tendsto_atTop_min_natCast hT hS)
  set C : ℝ := 4 * (p : ℝ) ^ 2 * M ^ 2 * (Real.pi / min δ₁ δ₃)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hmin_inv.const_mul C) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hT.eventually_ge_atTop 1, hS.eventually_ge_atTop 1, hband, hsep]
    with n hTn hSn hbn hsp
  have hTpos : (0 : ℝ) < (T n : ℝ) := Nat.cast_pos.mpr hTn
  have hSpos : (0 : ℝ) < (S n : ℝ) := Nat.cast_pos.mpr hSn
  have hmin_pos : 0 < min (T n : ℝ) (S n : ℝ) * min δ₁ δ₃ :=
    mul_pos (lt_min hTpos hSpos) (lt_min hδ₁ hδ₃)
  let Bnd := Real.pi / (min (T n : ℝ) (S n : ℝ) * min δ₁ δ₃)
  have hBnd : 0 ≤ Bnd := by positivity
  have hprod_id : ∀ j r : Fin p, ∀ t s : ℕ,
      (A n j * Real.cos (l n j * t + m n j * s) + B n j * Real.sin (l n j * t + m n j * s)) *
          (A n r * Real.cos (l n r * t + m n r * s) + B n r * Real.sin (l n r * t + m n r * s)) =
        (A n j * A n r + B n j * B n r) / 2 *
            Real.cos ((l n j - l n r) * t + (m n j - m n r) * s) +
          (A n j * A n r - B n j * B n r) / 2 *
            Real.cos ((l n j + l n r) * t + (m n j + m n r) * s) +
          (A n j * B n r + B n j * A n r) / 2 *
            Real.sin ((l n j + l n r) * t + (m n j + m n r) * s) +
          (B n j * A n r - A n j * B n r) / 2 *
            Real.sin ((l n j - l n r) * t + (m n j - m n r) * s) := by
    intro j r t s
    rw [sinusoid_prod_id,
      show l n j * (t : ℝ) + m n j * s - (l n r * t + m n r * s) =
        (l n j - l n r) * t + (m n j - m n r) * s by ring,
      show l n j * (t : ℝ) + m n j * s + (l n r * t + m n r * s) =
        (l n j + l n r) * t + (m n j + m n r) * s by ring]
  have hcoeff_bd : ∀ a b c d : ℝ, |a| ≤ M → |b| ≤ M → |c| ≤ M → |d| ≤ M →
      |(a * b + c * d) / 2| ≤ M ^ 2 ∧ |(a * b - c * d) / 2| ≤ M ^ 2 := fun a b c d ha hb hc hd ↦ by
    have h1 : |a * b| ≤ M ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) hM
    have h2 : |c * d| ≤ M ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hc hd (abs_nonneg _) hM
    refine ⟨?_, ?_⟩
    · calc |(a * b + c * d) / 2| = |a * b + c * d| / 2 := by rw [abs_div, abs_two]
        _ ≤ (|a * b| + |c * d|) / 2 := by gcongr; exact abs_add_le _ _
        _ ≤ M ^ 2 := by linarith
    · calc |(a * b - c * d) / 2| = |a * b - c * d| / 2 := by rw [abs_div, abs_two]
        _ ≤ (|a * b| + |c * d|) / 2 := by gcongr; exact abs_sub _ _
        _ ≤ M ^ 2 := by linarith
  have hadd_bd : ∀ j r : Fin p,
      ‖avgExpSum (T n) (l n j + l n r)‖ * ‖avgExpSum (S n) (m n j + m n r)‖ ≤ Bnd := by
    intro j r
    calc ‖avgExpSum (T n) (l n j + l n r)‖ * ‖avgExpSum (S n) (m n j + m n r)‖
        ≤ (Real.pi / ((T n : ℝ) * δ₁)) * 1 :=
          mul_le_mul (norm_avgExpSum_le_of_mem_Icc hδ₁
            ⟨by linarith [(hbn j).1.1, (hbn r).1.1], by linarith [(hbn j).1.2, (hbn r).1.2]⟩ _)
            (norm_avgExpSum_le_one _ _) (norm_nonneg _) (by positivity)
      _ ≤ Bnd := by
          rw [mul_one]; change _ ≤ Real.pi / (min (T n : ℝ) (S n : ℝ) * min δ₁ δ₃)
          gcongr <;> [exact min_le_left _ _; exact min_le_left _ _]
  have hsub_bd : ∀ j r : Fin p, j ≠ r →
      ‖avgExpSum (T n) (l n j - l n r)‖ * ‖avgExpSum (S n) (m n j - m n r)‖ ≤ Bnd := by
    intro j r hjr
    rcases hsp j r hjr with ⟨hl_ge, hl_le⟩ | ⟨hm_ge, hm_le⟩
    · calc ‖avgExpSum (T n) (l n j - l n r)‖ * ‖avgExpSum (S n) (m n j - m n r)‖
          ≤ (Real.pi / ((T n : ℝ) * |l n j - l n r|)) * 1 :=
            mul_le_mul (norm_avgExpSum_le_pi_div (abs_pos.mp (by linarith)) hl_le hTn)
              (norm_avgExpSum_le_one _ _) (norm_nonneg _) (by positivity)
        _ ≤ Bnd := by
            rw [mul_one]; change _ ≤ Real.pi / (min (T n : ℝ) (S n : ℝ) * min δ₁ δ₃)
            gcongr <;> [exact min_le_left _ _; exact (min_le_right _ _).trans hl_ge]
    · calc ‖avgExpSum (T n) (l n j - l n r)‖ * ‖avgExpSum (S n) (m n j - m n r)‖
          ≤ 1 * (Real.pi / ((S n : ℝ) * |m n j - m n r|)) :=
            mul_le_mul (norm_avgExpSum_le_one _ _)
              (norm_avgExpSum_le_pi_div (abs_pos.mp (by linarith)) hm_le hSn)
              (norm_nonneg _) zero_le_one
        _ ≤ Bnd := by
            rw [one_mul]; change _ ≤ Real.pi / (min (T n : ℝ) (S n : ℝ) * min δ₁ δ₃)
            gcongr <;> [exact min_le_right _ _; exact (min_le_right _ _).trans hm_ge]
  let term : Fin p → Fin p → ℝ := fun j r ↦
    (A n j * A n r - B n j * B n r) / 2 *
        (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          Real.cos ((l n j + l n r) * t + (m n j + m n r) * s)) +
      (A n j * B n r + B n j * A n r) / 2 *
        (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          Real.sin ((l n j + l n r) * t + (m n j + m n r) * s)) +
      (if j = r then 0 else
        (A n j * A n r + B n j * B n r) / 2 *
          (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            Real.cos ((l n j - l n r) * t + (m n j - m n r) * s)) +
        (B n j * A n r - A n j * B n r) / 2 *
          (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            Real.sin ((l n j - l n r) * t + (m n j - m n r) * s)))
  have hdiff_eq : ((T n : ℝ) * S n)⁻¹ *
      ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
        sinusoidEval (A n) (B n) (l n) (m n) t s ^ 2 -
      (1 / 2 : ℝ) * ∑ j : Fin p, (A n j ^ 2 + B n j ^ 2) = ∑ j : Fin p, ∑ r : Fin p, term j r := by
    conv_lhs =>
      arg 1; arg 2; arg 2; ext t; arg 2; ext s
      rw [sinusoidEval_def, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [sum_Icc_fin2_comm]
    have hpair_eq : ∀ j r : Fin p,
        ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n), ((T n : ℝ) * S n)⁻¹ *
            ((A n j * Real.cos (l n j * t + m n j * s) +
                B n j * Real.sin (l n j * t + m n j * s)) *
              (A n r * Real.cos (l n r * t + m n r * s) +
                B n r * Real.sin (l n r * t + m n r * s))) =
          (A n j * A n r + B n j * B n r) / 2 *
              (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                Real.cos ((l n j - l n r) * t + (m n j - m n r) * s)) +
            (A n j * A n r - B n j * B n r) / 2 *
              (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                Real.cos ((l n j + l n r) * t + (m n j + m n r) * s)) +
            (A n j * B n r + B n j * A n r) / 2 *
              (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                Real.sin ((l n j + l n r) * t + (m n j + m n r) * s)) +
            (B n j * A n r - A n j * B n r) / 2 *
              (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                Real.sin ((l n j - l n r) * t + (m n j - m n r) * s)) := by
      intro j r
      simp_rw [← Finset.mul_sum, hprod_id, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    simp_rw [hpair_eq, Finset.sum_add_distrib]
    have hdiag_cancel :
        (∑ j : Fin p, ∑ r : Fin p, (A n j * A n r + B n j * B n r) / 2 *
            (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              Real.cos ((l n j - l n r) * t + (m n j - m n r) * s))) +
          (∑ j : Fin p, ∑ r : Fin p, (B n j * A n r - A n j * B n r) / 2 *
            (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              Real.sin ((l n j - l n r) * t + (m n j - m n r) * s))) -
          (1 / 2 : ℝ) * ∑ j : Fin p, (A n j ^ 2 + B n j ^ 2) =
        ∑ j : Fin p, ∑ r : Fin p, (if j = r then 0 else
          (A n j * A n r + B n j * B n r) / 2 *
            (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              Real.cos ((l n j - l n r) * t + (m n j - m n r) * s)) +
          (B n j * A n r - A n j * B n r) / 2 *
            (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              Real.sin ((l n j - l n r) * t + (m n j - m n r) * s))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hcardT : ((Finset.Icc 1 (T n)).card : ℝ) = (T n : ℝ) := by simp [Nat.card_Icc]
      have hcardS : ((Finset.Icc 1 (S n)).card : ℝ) = (S n : ℝ) := by simp [Nat.card_Icc]
      have hjj : (A n j * A n j + B n j * B n j) / 2 *
            (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              Real.cos ((l n j - l n j) * t + (m n j - m n j) * s)) +
            (B n j * A n j - A n j * B n j) / 2 *
              (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                Real.sin ((l n j - l n j) * t + (m n j - m n j) * s)) -
            1 / 2 * (A n j ^ 2 + B n j ^ 2) = 0 := by
        simp only [sub_self, zero_mul, add_zero, Real.cos_zero, Real.sin_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one, mul_zero, hcardT, hcardS]
        field_simp [hTpos.ne', hSpos.ne']; ring
      rw [add_sub_right_comm, hjj, zero_add, Finset.sum_ite]
      simp only [Finset.sum_const_zero, zero_add]
      congr 1; ext x; simp [eq_comm]
    rw [Finset.mul_sum] at hdiag_cancel
    simp only [term, Finset.sum_add_distrib]
    linarith [hdiag_cancel]
  rw [Real.norm_eq_abs, hdiff_eq]
  have hterm_bd : ∀ j r : Fin p, |term j r| ≤ 4 * M ^ 2 * Bnd := fun j r ↦ by
    have hABj := hAB n j; have hABr := hAB n r
    have h12 := hcoeff_bd (A n j) (A n r) (B n j) (B n r) hABj.1 hABr.1 hABj.2 hABr.2
    have h34 := hcoeff_bd (A n j) (B n r) (B n j) (A n r) hABj.1 hABr.2 hABj.2 hABr.1
    have hcs1 := abs_avg_cos_sin_le (T n) (S n) (l n j + l n r) (m n j + m n r)
    have hcs2 := abs_avg_cos_sin_le (T n) (S n) (l n j - l n r) (m n j - m n r)
    have ha1 : |(A n j * A n r - B n j * B n r) / 2 *
        (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          Real.cos ((l n j + l n r) * t + (m n j + m n r) * s))| ≤ M ^ 2 * Bnd := by
      rw [abs_mul]; exact mul_le_mul h12.2 (hcs1.1.trans (hadd_bd j r)) (abs_nonneg _) (sq_nonneg _)
    have ha2 : |(A n j * B n r + B n j * A n r) / 2 *
        (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          Real.sin ((l n j + l n r) * t + (m n j + m n r) * s))| ≤ M ^ 2 * Bnd := by
      rw [abs_mul]; exact mul_le_mul h34.1 (hcs1.2.trans (hadd_bd j r)) (abs_nonneg _) (sq_nonneg _)
    have ha34 : |if j = r then (0 : ℝ) else
        (A n j * A n r + B n j * B n r) / 2 *
          (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            Real.cos ((l n j - l n r) * t + (m n j - m n r) * s)) +
        (B n j * A n r - A n j * B n r) / 2 *
          (((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            Real.sin ((l n j - l n r) * t + (m n j - m n r) * s))| ≤ 2 * M ^ 2 * Bnd := by
      split_ifs with hjr
      · simp only [abs_zero]; positivity
      · have hba := hcoeff_bd (B n j) (A n r) (A n j) (B n r) hABj.2 hABr.1 hABj.1 hABr.2
        let avgC := ((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          Real.cos ((l n j - l n r) * t + (m n j - m n r) * s)
        let avgS := ((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          Real.sin ((l n j - l n r) * t + (m n j - m n r) * s)
        have h3a : |(A n j * A n r + B n j * B n r) / 2 * avgC| ≤ M ^ 2 * Bnd := by
          rw [abs_mul]
          exact mul_le_mul h12.1 (hcs2.1.trans (hsub_bd j r hjr)) (abs_nonneg _) (sq_nonneg _)
        have h3b : |(B n j * A n r - A n j * B n r) / 2 * avgS| ≤ M ^ 2 * Bnd := by
          rw [abs_mul]
          exact mul_le_mul hba.2 (hcs2.2.trans (hsub_bd j r hjr)) (abs_nonneg _) (sq_nonneg _)
        exact (abs_add_le _ _).trans (by linarith)
    calc |term j r| ≤ |(_ : ℝ) + (_ : ℝ)| + |if j = r then 0 else _| := abs_add_le _ _
      _ ≤ (|(_ : ℝ)| + |(_ : ℝ)|) + |if j = r then 0 else _| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 4 * M ^ 2 * Bnd := by linarith
  calc |∑ j : Fin p, ∑ r : Fin p, term j r|
      ≤ ∑ j : Fin p, ∑ r : Fin p, 4 * M ^ 2 * Bnd :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hterm_bd j r))
    _ = C * (min (T n : ℝ) (S n : ℝ))⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C, Bnd]; ring

private lemma tendsto_match_sum {p : ℕ} (A₀ B₀ l₀ m₀ : Fin p → ℝ)
    (hl₀ : ∀ k, l₀ k ∈ Set.Ioo 0 Real.pi) (hm₀ : ∀ k, m₀ k ∈ Set.Ioo 0 Real.pi)
    (hfreq₀ : Pairwise fun j k : Fin p ↦ (l₀ j, m₀ j) ≠ (l₀ k, m₀ k))
    {T S : ℕ → ℕ} (hT : Tendsto T atTop atTop) (hS : Tendsto S atTop atTop)
    {M : ℝ} {A B l m : ℕ → Fin p → ℝ} (hAB : ∀ n k, |A n k| ≤ M ∧ |B n k| ≤ M)
    (hl : ∀ n k, l n k ∈ Set.Icc 0 Real.pi)
    (hdiff : Tendsto
      (fun n ↦ avgSqSinusoidDiff A₀ B₀ l₀ m₀ (A n) (B n) (l n) (m n) (T n) (S n))
      atTop (𝓝 0)) (k : Fin p) :
    Tendsto (fun n ↦ ∑ j : Fin p,
        ((A n j : ℂ) - Complex.I * B n j) / 2 *
          avgExpSum (T n) (l n j - l₀ k) * avgExpSum (S n) (m n j - m₀ k))
      atTop (𝓝 (((A₀ k : ℂ) - Complex.I * B₀ k) / 2)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hAB 0 k).1
  let innerDiff : ℕ → ℂ := fun n ↦ (((T n : ℝ) * S n : ℝ) : ℂ)⁻¹ *
    ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
      ((sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-(l₀ k * t + m₀ k * s)))
  have hinner_sq : ∀ᶠ n in atTop,
      ‖innerDiff n‖ ^ 2 ≤ avgSqSinusoidDiff A₀ B₀ l₀ m₀ (A n) (B n) (l n) (m n) (T n) (S n) := by
    filter_upwards [hT.eventually_ge_atTop 1, hS.eventually_ge_atTop 1] with n hTn hSn
    have hTpos : (0 : ℝ) < (T n : ℝ) := Nat.cast_pos.mpr hTn
    have hSpos : (0 : ℝ) < (S n : ℝ) := Nat.cast_pos.mpr hSn
    have hcs :
        (∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            |sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s|) ^ 2 ≤
          (∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              (sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s) ^ 2) *
            ((T n : ℝ) * S n) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (T n) ×ˢ Finset.Icc 1 (S n))
        (fun q ↦ |sinusoidEval (A n) (B n) (l n) (m n) q.1 q.2 -
          sinusoidEval A₀ B₀ l₀ m₀ q.1 q.2|) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, sq_abs, Finset.sum_const, Finset.card_product,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul] at hsq
      rw [Finset.sum_product, Finset.sum_product] at hsq
      exact hsq
    have hsum_norm : ‖∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
        ((sinusoidEval (A n) (B n) (l n) (m n) t s -
            sinusoidEval A₀ B₀ l₀ m₀ t s : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-(l₀ k * t + m₀ k * s)))‖ ≤
        ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          |sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun s _ ↦ ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * -((l₀ k : ℂ) * t + (m₀ k : ℂ) * s) =
          Complex.I * ((-(l₀ k * t + m₀ k * s) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    simp only [innerDiff, avgSqSinusoidDiff_def]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hTpos hSpos), mul_pow]
    calc (((T n : ℝ) * S n)⁻¹) ^ 2 * ‖∑ t ∈ Finset.Icc 1 (T n), _‖ ^ 2
        ≤ (((T n : ℝ) * S n)⁻¹) ^ 2 * (∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            |sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s|) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2) (sq_nonneg _)
      _ ≤ (((T n : ℝ) * S n)⁻¹) ^ 2 * ((∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            (sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s) ^ 2) *
          ((T n : ℝ) * S n)) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            (sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s) ^ 2 := by
          field_simp [hTpos.ne', hSpos.ne']
  have hinner0 : Tendsto innerDiff atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hinner_sq)
    rw [Real.sqrt_zero] at hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _))
  have hneg_zero : ∀ j : Fin p, Tendsto (fun n ↦ ((A n j : ℂ) + Complex.I * B n j) / 2 *
      avgExpSum (T n) (-l n j - l₀ k) * avgExpSum (S n) (-m n j - m₀ k)) atTop (𝓝 0) := fun j ↦ by
    have hT0 := (tendsto_avgExpSum_add_zero (hl₀ k) (fun n ↦ hl n j) hT).2
    rw [tendsto_zero_iff_norm_tendsto_zero] at hT0 ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hT0.const_mul M) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_)
    have hzc : ‖((A n j : ℂ) + Complex.I * B n j) / 2‖ ≤ M := by
      rw [norm_div, Complex.norm_two]
      have ha : ‖(A n j : ℂ) + Complex.I * B n j‖ ≤ 2 * M :=
        (norm_add_le _ _).trans (by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]; linarith [(hAB n j).1, (hAB n j).2])
      linarith
    rw [norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hzc (norm_nonneg _))
      (norm_avgExpSum_le_one _ _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have htrue_lim : Tendsto (fun n ↦ ∑ j : Fin p,
      (((A₀ j : ℂ) - Complex.I * B₀ j) / 2 *
          avgExpSum (T n) (l₀ j - l₀ k) * avgExpSum (S n) (m₀ j - m₀ k) +
        ((A₀ j : ℂ) + Complex.I * B₀ j) / 2 *
          avgExpSum (T n) (-l₀ j - l₀ k) * avgExpSum (S n) (-m₀ j - m₀ k)))
      atTop (𝓝 (((A₀ k : ℂ) - Complex.I * B₀ k) / 2)) := by
    have hterm : ∀ j : Fin p, Tendsto (fun n ↦
        ((A₀ j : ℂ) - Complex.I * B₀ j) / 2 *
            avgExpSum (T n) (l₀ j - l₀ k) * avgExpSum (S n) (m₀ j - m₀ k) +
          ((A₀ j : ℂ) + Complex.I * B₀ j) / 2 *
            avgExpSum (T n) (-l₀ j - l₀ k) * avgExpSum (S n) (-m₀ j - m₀ k))
        atTop (𝓝 (if j = k then ((A₀ k : ℂ) - Complex.I * B₀ k) / 2 else 0)) := fun j ↦ by
      have hneg_j : Tendsto (fun n ↦ ((A₀ j : ℂ) + Complex.I * B₀ j) / 2 *
          avgExpSum (T n) (-l₀ j - l₀ k) * avgExpSum (S n) (-m₀ j - m₀ k)) atTop (𝓝 0) := by
        have hT0 := (tendsto_avgExpSum_add_zero (hl₀ k)
          (fun _ ↦ Set.Ioo_subset_Icc_self (hl₀ j)) hT).2
        rw [tendsto_zero_iff_norm_tendsto_zero] at hT0 ⊢
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by rw [← mul_zero ‖((A₀ j : ℂ) + Complex.I * B₀ j) / 2‖]
              exact hT0.const_mul ‖((A₀ j : ℂ) + Complex.I * B₀ j) / 2‖)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
        rw [norm_mul, norm_mul]
        exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (norm_avgExpSum_le_one _ _)
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, sub_self]
        have hev1 : ∀ᶠ n in atTop, ((A₀ j : ℂ) - Complex.I * B₀ j) / 2 =
            ((A₀ j : ℂ) - Complex.I * B₀ j) / 2 * avgExpSum (T n) 0 * avgExpSum (S n) 0 := by
          filter_upwards [hT.eventually_ge_atTop 1, hS.eventually_ge_atTop 1] with n hTn hSn
          rw [avgExpSum_zero_angle (by omega), avgExpSum_zero_angle (by omega), mul_one, mul_one]
        simpa using (tendsto_const_nhds.congr' hev1).add hneg_j
      · simp only [hjk, ↓reduceIte]
        have hpair : Tendsto (fun n ↦ ‖avgExpSum (T n) (l₀ j - l₀ k)‖ *
            ‖avgExpSum (S n) (m₀ j - m₀ k)‖) atTop (𝓝 0) := by
          by_cases hl_eq : l₀ j = l₀ k
          · have hm_ne : m₀ j ≠ m₀ k := fun hm_eq ↦ hfreq₀ hjk (Prod.ext hl_eq hm_eq)
            have hm_le : |m₀ j - m₀ k| ≤ Real.pi := abs_le.mpr
              ⟨by linarith [(hm₀ j).1, (hm₀ k).2], by linarith [(hm₀ j).2, (hm₀ k).1]⟩
            have hSinv : Tendsto (fun n ↦ Real.pi / ((S n : ℝ) * |m₀ j - m₀ k|)) atTop (𝓝 0) := by
              simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
                (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
                  hS)).const_mul (Real.pi / |m₀ j - m₀ k|)
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSinv
              (Eventually.of_forall fun _ ↦ by positivity) ?_
            filter_upwards [hS.eventually_ge_atTop 1] with n hSn
            exact (mul_le_mul (norm_avgExpSum_le_one _ _)
              (norm_avgExpSum_le_pi_div (sub_ne_zero.mpr hm_ne) hm_le hSn)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          · have hl_le : |l₀ j - l₀ k| ≤ Real.pi := abs_le.mpr
              ⟨by linarith [(hl₀ j).1, (hl₀ k).2], by linarith [(hl₀ j).2, (hl₀ k).1]⟩
            have hTinv : Tendsto (fun n ↦ Real.pi / ((T n : ℝ) * |l₀ j - l₀ k|)) atTop (𝓝 0) := by
              simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
                (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
                  hT)).const_mul (Real.pi / |l₀ j - l₀ k|)
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTinv
              (Eventually.of_forall fun _ ↦ by positivity) ?_
            filter_upwards [hT.eventually_ge_atTop 1] with n hTn
            exact (mul_le_mul (norm_avgExpSum_le_pi_div (sub_ne_zero.mpr hl_eq) hl_le hTn)
              (norm_avgExpSum_le_one _ _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
        have hpos_lim : Tendsto (fun n ↦ ((A₀ j : ℂ) - Complex.I * B₀ j) / 2 *
            avgExpSum (T n) (l₀ j - l₀ k) * avgExpSum (S n) (m₀ j - m₀ k)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (by simpa using hpair.const_mul ‖((A₀ j : ℂ) - Complex.I * B₀ j) / 2‖)
            (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
          rw [norm_mul, norm_mul, mul_assoc, norm_div, Complex.norm_two]
        simpa using hpos_lim.add hneg_j
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  have hpos_part :=
    (hinner0.add htrue_lim).sub (tendsto_finsetSum Finset.univ fun j _ ↦ hneg_zero j)
  rw [zero_add, Finset.sum_const_zero, sub_zero] at hpos_part
  refine hpos_part.congr fun n ↦ ?_
  have hex : innerDiff n =
      (∑ j : Fin p, (((A n j : ℂ) - Complex.I * B n j) / 2 *
          avgExpSum (T n) (l n j - l₀ k) * avgExpSum (S n) (m n j - m₀ k) +
        ((A n j : ℂ) + Complex.I * B n j) / 2 *
          avgExpSum (T n) (-l n j - l₀ k) * avgExpSum (S n) (-m n j - m₀ k))) -
      ∑ j : Fin p, (((A₀ j : ℂ) - Complex.I * B₀ j) / 2 *
          avgExpSum (T n) (l₀ j - l₀ k) * avgExpSum (S n) (m₀ j - m₀ k) +
        ((A₀ j : ℂ) + Complex.I * B₀ j) / 2 *
          avgExpSum (T n) (-l₀ j - l₀ k) * avgExpSum (S n) (-m₀ j - m₀ k)) := by
    simp only [innerDiff, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]
    rw [avg_sinusoidEval_mul_exp_eq (A n) (B n) (l n) (m n) (l₀ k) (m₀ k) (T n) (S n),
      avg_sinusoidEval_mul_exp_eq A₀ B₀ l₀ m₀ (l₀ k) (m₀ k) (T n) (S n)]
  rw [hex]; simp only [Finset.sum_add_distrib]; ring

/-- Moving-sequence $L^2$ distinguishability for a `p`-component 2D sinusoidal signal: if
`1 ≤ p`, true parameters `(A₀, B₀, l₀, m₀)` have nonvanishing amplitudes `(A₀ k, B₀ k) ≠ (0, 0)`,
interior frequencies `l₀ k, m₀ k ∈ (0, π)`, and pairwise distinct `(l₀ k, m₀ k)`, while
`T n, S n → ∞`, `|A n k|, |B n k| ≤ M`, `l n k, m n k ∈ [0, π]`, and
`avgSqSinusoidDiff A₀ B₀ l₀ m₀ (A n) (B n) (l n) (m n) (T n) (S n) → 0`, then there exists a
sequence of permutations `σ : ℕ → Equiv.Perm (Fin p)` matching every parameter up to rate
`(T n)⁻¹` and `(S n)⁻¹` in frequency. -/
theorem tendsto_params_of_tendsto_avgSqSinusoidDiff {p : ℕ} (hp : 1 ≤ p)
    (A₀ B₀ l₀ m₀ : Fin p → ℝ)
    (hAB₀ : ∀ k : Fin p, (A₀ k, B₀ k) ≠ (0, 0))
    (hl₀ : ∀ k : Fin p, l₀ k ∈ Set.Ioo 0 Real.pi)
    (hm₀ : ∀ k : Fin p, m₀ k ∈ Set.Ioo 0 Real.pi)
    (hfreq₀ : Pairwise fun j k : Fin p ↦ (l₀ j, m₀ j) ≠ (l₀ k, m₀ k))
    {T S : ℕ → ℕ} (hT : Tendsto T atTop atTop) (hS : Tendsto S atTop atTop)
    {M : ℝ} (A B l m : ℕ → Fin p → ℝ)
    (hAB : ∀ n k, |A n k| ≤ M ∧ |B n k| ≤ M)
    (hl : ∀ n k, l n k ∈ Set.Icc 0 Real.pi)
    (hm : ∀ n k, m n k ∈ Set.Icc 0 Real.pi)
    (hdiff : Tendsto
      (fun n ↦ avgSqSinusoidDiff A₀ B₀ l₀ m₀ (A n) (B n) (l n) (m n) (T n) (S n))
      atTop (𝓝 0)) :
    ∃ σ : ℕ → Equiv.Perm (Fin p), ∀ k : Fin p,
      Tendsto (fun n ↦ A n (σ n k)) atTop (𝓝 (A₀ k)) ∧
        Tendsto (fun n ↦ B n (σ n k)) atTop (𝓝 (B₀ k)) ∧
        Tendsto (fun n ↦ (T n : ℝ) * (l n (σ n k) - l₀ k)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (S n : ℝ) * (m n (σ n k) - m₀ k)) atTop (𝓝 0) := by
  classical
  have hne_univ : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hAB 0 ⟨0, hp⟩).1
  let z₀ : Fin p → ℂ := fun k ↦ ((A₀ k : ℂ) - Complex.I * B₀ k) / 2
  let z : ℕ → Fin p → ℂ := fun n j ↦ ((A n j : ℂ) - Complex.I * B n j) / 2
  let w : ℕ → Fin p → Fin p → ℂ := fun n j k ↦
    avgExpSum (T n) (l n j - l₀ k) * avgExpSum (S n) (m n j - m₀ k)
  have hz₀_ne : ∀ k, z₀ k ≠ 0 := fun k hk ↦ by
    have hre : 2 * (z₀ k).re = A₀ k := by simp [z₀]; ring
    have him : -2 * (z₀ k).im = B₀ k := by simp [z₀]; ring
    rw [hk] at hre him
    exact hAB₀ k (Prod.ext (by simpa using hre.symm) (by simpa using him.symm))
  have hz_bd : ∀ n j, ‖z n j‖ ≤ M := fun n j ↦ by
    rw [norm_div, Complex.norm_two]
    have ha : ‖(A n j : ℂ) - Complex.I * B n j‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]; linarith [(hAB n j).1, (hAB n j).2])
    linarith
  have hmatch : ∀ k : Fin p, Tendsto (fun n ↦ ∑ j : Fin p, z n j * w n j k) atTop (𝓝 (z₀ k)) :=
    fun k ↦ by simpa [z, w, z₀, mul_assoc] using
      tendsto_match_sum A₀ B₀ l₀ m₀ hl₀ hm₀ hfreq₀ hT hS hAB hl hdiff k
  set δ₁ : ℝ := Finset.univ.inf' hne_univ fun k ↦
    min (l₀ k) (min (Real.pi - l₀ k) (min (m₀ k) (Real.pi - m₀ k)))
  have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff hne_univ).mpr fun k _ ↦
    lt_min (hl₀ k).1 (lt_min (sub_pos.mpr (hl₀ k).2) (lt_min (hm₀ k).1 (sub_pos.mpr (hm₀ k).2)))
  let sep : Fin p → Fin p → ℝ := fun j k ↦
    if j = k then Real.pi else max |l₀ j - l₀ k| |m₀ j - m₀ k|
  set δ₂ : ℝ := (Finset.univ ×ˢ Finset.univ).inf' (hne_univ.product hne_univ) fun q ↦ sep q.1 q.2
  have hδ₂ : 0 < δ₂ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ by
    dsimp only [sep]; split_ifs with hq
    · exact Real.pi_pos
    · by_contra hle; push Not at hle
      exact hfreq₀ hq (Prod.ext
        (sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_left _ _) hle)))
        (sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_right _ _) hle))))
  set δ : ℝ := min (δ₁ / 2) (δ₂ / 3)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let J : ℕ → Fin p → Finset (Fin p) := fun n k ↦
    Finset.univ.filter fun j ↦ |l n j - l₀ k| < δ ∧ |m n j - m₀ k| < δ
  have hdisj : ∀ n, Pairwise fun k₁ k₂ ↦ Disjoint (J n k₁) (J n k₂) := fun n k₁ k₂ hne ↦ by
    dsimp only
    rw [Finset.disjoint_left]; intro j hj₁ hj₂
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hsep_le : δ₂ ≤ max |l₀ k₁ - l₀ k₂| |m₀ k₁ - m₀ k₂| := by
      have hq := Finset.inf'_le (fun q : Fin p × Fin p ↦ sep q.1 q.2)
        (Finset.mk_mem_product (Finset.mem_univ k₁) (Finset.mem_univ k₂))
      simp only [sep, hne, ↓reduceIte] at hq
      exact hq
    have hl_lt : |l₀ k₁ - l₀ k₂| < 2 * δ := by
      have htri := abs_add_le (l₀ k₁ - l n j) (l n j - l₀ k₂)
      rw [show l₀ k₁ - l n j + (l n j - l₀ k₂) = l₀ k₁ - l₀ k₂ by ring,
        abs_sub_comm (l₀ k₁) (l n j)] at htri
      linarith [hj₁.1, hj₂.1]
    have hm_lt : |m₀ k₁ - m₀ k₂| < 2 * δ := by
      have htri := abs_add_le (m₀ k₁ - m n j) (m n j - m₀ k₂)
      rw [show m₀ k₁ - m n j + (m n j - m₀ k₂) = m₀ k₁ - m₀ k₂ by ring,
        abs_sub_comm (m₀ k₁) (m n j)] at htri
      linarith [hj₁.2, hj₂.2]
    have hmax_lt := max_lt hl_lt hm_lt
    have h3δ : 3 * δ ≤ δ₂ := by have := min_le_right (δ₁ / 2) (δ₂ / 3); linarith
    linarith
  have hout_bd : ∀ᶠ n in atTop, ∀ j k : Fin p, j ∉ J n k →
      ‖z n j * w n j k‖ ≤ M * (Real.pi / (min (T n : ℝ) (S n : ℝ) * δ)) := by
    filter_upwards [hT.eventually_ge_atTop 1, hS.eventually_ge_atTop 1] with n hTn hSn j k hj
    have hTpos : (0 : ℝ) < (T n : ℝ) := Nat.cast_pos.mpr hTn
    have hSpos : (0 : ℝ) < (S n : ℝ) := Nat.cast_pos.mpr hSn
    have hmin_pos : 0 < min (T n : ℝ) (S n : ℝ) * δ := mul_pos (lt_min hTpos hSpos) hδ
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hj
    have hw_bd : ‖w n j k‖ ≤ Real.pi / (min (T n : ℝ) (S n : ℝ) * δ) := by
      rw [norm_mul]
      rcases hj with hl_ge | hm_ge
      · have hl_le : |l n j - l₀ k| ≤ Real.pi := abs_le.mpr
          ⟨by linarith [(hl n j).1, (hl₀ k).2], by linarith [(hl n j).2, (hl₀ k).1]⟩
        calc ‖avgExpSum (T n) (l n j - l₀ k)‖ * ‖avgExpSum (S n) (m n j - m₀ k)‖
            ≤ (Real.pi / ((T n : ℝ) * |l n j - l₀ k|)) * 1 :=
              mul_le_mul (norm_avgExpSum_le_pi_div (abs_pos.mp (by linarith)) hl_le hTn)
                (norm_avgExpSum_le_one _ _) (norm_nonneg _) (by positivity)
          _ ≤ Real.pi / (min (T n : ℝ) (S n : ℝ) * δ) := by
              rw [mul_one]; gcongr; exact min_le_left _ _
      · have hm_le : |m n j - m₀ k| ≤ Real.pi := abs_le.mpr
          ⟨by linarith [(hm n j).1, (hm₀ k).2], by linarith [(hm n j).2, (hm₀ k).1]⟩
        calc ‖avgExpSum (T n) (l n j - l₀ k)‖ * ‖avgExpSum (S n) (m n j - m₀ k)‖
            ≤ 1 * (Real.pi / ((S n : ℝ) * |m n j - m₀ k|)) :=
              mul_le_mul (norm_avgExpSum_le_one _ _)
                (norm_avgExpSum_le_pi_div (abs_pos.mp (by linarith)) hm_le hSn)
                (norm_nonneg _) zero_le_one
          _ ≤ Real.pi / (min (T n : ℝ) (S n : ℝ) * δ) := by
              rw [one_mul]; gcongr; exact min_le_right _ _
    rw [norm_mul]; exact mul_le_mul (hz_bd n j) hw_bd (norm_nonneg _) hM
  have hout_zero : Tendsto (fun n ↦ M * (Real.pi / (min (T n : ℝ) (S n : ℝ) * δ))) atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero.comp (tendsto_atTop_min_natCast hT hS)).const_mul
      (M * Real.pi / δ)
    rw [mul_zero] at hinv
    exact hinv.congr fun n ↦ by dsimp only [Function.comp_def]; ring
  have hJ_ne_ev : ∀ k : Fin p, ∀ᶠ n in atTop, (J n k).Nonempty := fun k ↦ by
    have hpos : 0 < ‖z₀ k‖ / 2 := div_pos (norm_pos_iff.mpr (hz₀_ne k)) zero_lt_two
    filter_upwards [(hmatch k).norm.eventually (eventually_gt_nhds
        (by linarith : ‖z₀ k‖ / 2 < ‖z₀ k‖)),
      (hout_zero.const_mul (p : ℝ)).eventually (eventually_lt_nhds
        (by simpa only [mul_zero] using hpos)),
      hout_bd] with n h1 h2 hbd
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum_le : ‖∑ j : Fin p, z n j * w n j k‖ ≤
        (p : ℝ) * (M * (Real.pi / (min (T n : ℝ) (S n : ℝ) * δ))) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hbd j k (by simp [hemp])).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_all.mpr hJ_ne_ev)
  let σ : ℕ → Equiv.Perm (Fin p) := fun n ↦
    if hn : N₁ ≤ n then
      Classical.choose (perm_of_pairwise_disjoint_nonempty (J n) (hN₁ n hn) (hdisj n))
    else Equiv.refl (Fin p)
  have hσ_sing : ∀ n, N₁ ≤ n → ∀ k : Fin p, J n k = {σ n k} := fun n hn k ↦ by
    simp only [σ, hn, ↓reduceDIte]
    exact Classical.choose_spec (perm_of_pairwise_disjoint_nonempty (J n) (hN₁ n hn) (hdisj n)) k
  have hzw : ∀ k : Fin p,
      Tendsto (fun n ↦ z n (σ n k) * w n (σ n k) k) atTop (𝓝 (z₀ k)) := fun k ↦ by
    have hrem : Tendsto (fun n ↦ ∑ j ∈ Finset.univ.erase (σ n k), z n j * w n j k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hout_zero.const_mul (p : ℝ)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop N₁, hout_bd] with n hn hbd
      have hcard_le : ((Finset.univ.erase (σ n k)).card : ℝ) ≤ (p : ℝ) :=
        Nat.cast_le.mpr (Finset.card_erase_le.trans (by simp))
      calc ‖∑ j ∈ Finset.univ.erase (σ n k), z n j * w n j k‖
          ≤ ∑ j ∈ Finset.univ.erase (σ n k), ‖z n j * w n j k‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase (σ n k), (M * (Real.pi / (min (T n : ℝ) (S n : ℝ) * δ))) :=
              Finset.sum_le_sum fun j hj ↦ hbd j k (by
                rw [hσ_sing n hn k, Finset.mem_singleton]; exact (Finset.mem_erase.mp hj).1)
        _ ≤ (p : ℝ) * (M * (Real.pi / (min (T n : ℝ) (S n : ℝ) * δ))) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hM (by positivity))
    have hsub := (hmatch k).sub hrem; rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ z n j * w n j k) (Finset.mem_univ (σ n k))]
    ring
  have htrue_sq := avgSqSinusoid_true_tendsto A₀ B₀ l₀ m₀ hl₀ hm₀ hfreq₀ hT hS
  have hfn_sq : Tendsto (fun n ↦ ((T n : ℝ) * S n)⁻¹ *
      ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
        sinusoidEval (A n) (B n) (l n) (m n) t s ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ k : Fin p, (A₀ k ^ 2 + B₀ k ^ 2))) := by
    have hcross : Tendsto (fun n ↦ ((T n : ℝ) * S n)⁻¹ *
        ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          (sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s) *
            sinusoidEval A₀ B₀ l₀ m₀ t s) atTop (𝓝 0) := by
      have hsq0 : Tendsto (fun n ↦ (((T n : ℝ) * S n)⁻¹ *
          ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            (sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s) *
              sinusoidEval A₀ B₀ l₀ m₀ t s) ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using hdiff.mul htrue_sq) (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
        filter_upwards [hT.eventually_ge_atTop 1, hS.eventually_ge_atTop 1] with n _ _
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (T n) ×ˢ Finset.Icc 1 (S n))
          (fun q ↦ sinusoidEval (A n) (B n) (l n) (m n) q.1 q.2 -
            sinusoidEval A₀ B₀ l₀ m₀ q.1 q.2)
          (fun q ↦ sinusoidEval A₀ B₀ l₀ m₀ q.1 q.2)
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at hcs
        simpa [avgSqSinusoidDiff_def, sq, mul_pow, mul_comm, mul_assoc, mul_left_comm] using
          mul_le_mul_of_nonneg_left hcs (sq_nonneg ((T n : ℝ) * S n)⁻¹)
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [Real.sqrt_zero] at hsqrt
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun n ↦ by
        dsimp only [Function.comp_def]; rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs])
    have hcomb := (hdiff.add htrue_sq).add (hcross.const_mul 2)
    rw [zero_add, mul_zero, add_zero] at hcomb
    refine hcomb.congr fun n ↦ ?_
    simp only [avgSqSinusoidDiff_def]
    have hsq_id : ∀ t s : ℕ, sinusoidEval (A n) (B n) (l n) (m n) t s ^ 2 =
        (sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s) ^ 2 +
          sinusoidEval A₀ B₀ l₀ m₀ t s ^ 2 +
          2 * ((sinusoidEval (A n) (B n) (l n) (m n) t s - sinusoidEval A₀ B₀ l₀ m₀ t s) *
            sinusoidEval A₀ B₀ l₀ m₀ t s) := fun _ _ ↦ by ring
    simp_rw [hsq_id, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]; ring
  have hband : ∀ᶠ n in atTop, ∀ j : Fin p,
      l n j ∈ Set.Icc (δ₁ / 2) (Real.pi - δ₁ / 2) ∧
        m n j ∈ Set.Icc (δ₁ / 2) (Real.pi - δ₁ / 2) := by
    filter_upwards [eventually_ge_atTop N₁] with n hn j
    let k := (σ n).symm j
    have hj : j ∈ J n k := by rw [hσ_sing n hn k]; simp [k]
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hinf := Finset.inf'_le (fun r : Fin p ↦
      min (l₀ r) (min (Real.pi - l₀ r) (min (m₀ r) (Real.pi - m₀ r)))) (Finset.mem_univ k)
    change δ₁ ≤ _ at hinf
    have hδ_le : δ ≤ δ₁ / 2 := min_le_left _ _
    have h1 := abs_lt.mp hj.1; have h2 := abs_lt.mp hj.2
    exact ⟨⟨by linarith [le_trans hinf (min_le_left _ _)],
        by linarith [le_trans hinf ((min_le_right _ _).trans (min_le_left _ _))]⟩,
      ⟨by linarith [le_trans hinf ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))],
        by linarith [le_trans hinf ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))]⟩⟩
  have hsep : ∀ᶠ n in atTop, ∀ j r : Fin p, j ≠ r →
      (δ₂ / 3 ≤ |l n j - l n r| ∧ |l n j - l n r| ≤ Real.pi) ∨
        (δ₂ / 3 ≤ |m n j - m n r| ∧ |m n j - m n r| ≤ Real.pi) := by
    filter_upwards [eventually_ge_atTop N₁] with n hn j r hjr
    let k₁ := (σ n).symm j; let k₂ := (σ n).symm r
    have hkne : k₁ ≠ k₂ := fun h ↦ hjr ((σ n).symm.injective h)
    have hj : j ∈ J n k₁ := by rw [hσ_sing n hn k₁]; simp [k₁]
    have hr : r ∈ J n k₂ := by rw [hσ_sing n hn k₂]; simp [k₂]
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj hr
    have hsep_le : δ₂ ≤ max |l₀ k₁ - l₀ k₂| |m₀ k₁ - m₀ k₂| := by
      have hq := Finset.inf'_le (fun q : Fin p × Fin p ↦ sep q.1 q.2)
        (Finset.mk_mem_product (Finset.mem_univ k₁) (Finset.mem_univ k₂))
      simp only [sep, hkne, ↓reduceIte] at hq
      exact hq
    have hδ_le : δ ≤ δ₂ / 3 := min_le_right _ _
    have hl_bd : |l n j - l n r| ≤ Real.pi := abs_le.mpr
      ⟨by linarith [(hl n j).1, (hl n r).2], by linarith [(hl n j).2, (hl n r).1]⟩
    have hm_bd : |m n j - m n r| ≤ Real.pi := abs_le.mpr
      ⟨by linarith [(hm n j).1, (hm n r).2], by linarith [(hm n j).2, (hm n r).1]⟩
    rcases le_max_iff.mp hsep_le with hll | hmm
    · left
      have h1 := abs_add_le (l₀ k₁ - l n j) (l n j - l₀ k₂)
      have h2 := abs_add_le (l n j - l n r) (l n r - l₀ k₂)
      rw [show l₀ k₁ - l n j + (l n j - l₀ k₂) = l₀ k₁ - l₀ k₂ by ring,
        abs_sub_comm (l₀ k₁) (l n j)] at h1
      rw [show l n j - l n r + (l n r - l₀ k₂) = l n j - l₀ k₂ by ring] at h2
      exact ⟨by linarith [hj.1, hr.1], hl_bd⟩
    · right
      have h1 := abs_add_le (m₀ k₁ - m n j) (m n j - m₀ k₂)
      have h2 := abs_add_le (m n j - m n r) (m n r - m₀ k₂)
      rw [show m₀ k₁ - m n j + (m n j - m₀ k₂) = m₀ k₁ - m₀ k₂ by ring,
        abs_sub_comm (m₀ k₁) (m n j)] at h1
      rw [show m n j - m n r + (m n r - m₀ k₂) = m n j - m₀ k₂ by ring] at h2
      exact ⟨by linarith [hj.2, hr.2], hm_bd⟩
  have happrox := avgSqSinusoid_approx_diff_tendsto_zero hM hδ₁ (by positivity : 0 < δ₂ / 3)
    hT hS hAB hband hsep
  have hsum_z_sq : Tendsto (fun n ↦ ∑ k : Fin p, ‖z n (σ n k)‖ ^ 2)
      atTop (𝓝 (∑ k : Fin p, ‖z₀ k‖ ^ 2)) := by
    have h1 := (hfn_sq.sub happrox).const_mul (1 / 2 : ℝ)
    have hnorm_z : ∀ u v : ℝ, ‖((u : ℂ) - Complex.I * v) / 2‖ ^ 2 = (u ^ 2 + v ^ 2) / 4 := by
      intro u v; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [div_eq_mul_inv]; ring
    have hlim : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ k : Fin p, (A₀ k ^ 2 + B₀ k ^ 2) - 0) =
        ∑ k : Fin p, ‖z₀ k‖ ^ 2 := by
      simp_rw [z₀, hnorm_z, div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [Finset.sum_add_distrib]; ring
    rw [hlim] at h1
    refine h1.congr fun n ↦ ?_
    simp_rw [z, hnorm_z]
    have hperm := Equiv.sum_comp (σ n) (fun j ↦ (A n j ^ 2 + B n j ^ 2) / 4)
    rw [hperm]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; ring
  have hdiff_sum : Tendsto (fun n ↦
      ∑ k : Fin p, (‖z n (σ n k)‖ ^ 2 - ‖z n (σ n k) * w n (σ n k) k‖ ^ 2)) atTop (𝓝 0) := by
    have hzw_sum := tendsto_finsetSum Finset.univ fun k _ ↦ (hzw k).norm.pow 2
    simpa [Finset.sum_sub_distrib] using hsum_z_sq.sub hzw_sum
  refine ⟨σ, fun k ↦ ?_⟩
  have hw_le : ∀ n r, ‖w n (σ n r) r‖ ≤ 1 := fun n r ↦ by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_avgExpSum_le_one _ _) (norm_nonneg _)).trans
      (by rw [mul_one]; exact norm_avgExpSum_le_one _ _)
  have hdk0 : Tendsto (fun n ↦ ‖z n (σ n k)‖ ^ 2 - ‖z n (σ n k) * w n (σ n k) k‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_sum
      (Eventually.of_forall fun n ↦ by
        rw [sub_nonneg]; exact pow_le_pow_left₀ (norm_nonneg _)
          (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hw_le n k)) 2)
      (Eventually.of_forall fun n ↦ Finset.single_le_sum (f := fun r ↦
        ‖z n (σ n r)‖ ^ 2 - ‖z n (σ n r) * w n (σ n r) r‖ ^ 2) (fun r _ ↦ by
          rw [sub_nonneg]; exact pow_le_pow_left₀ (norm_nonneg _)
            (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hw_le n r)) 2)
        (Finset.mem_univ k))
  have hzk_sq : Tendsto (fun n ↦ ‖z n (σ n k)‖ ^ 2) atTop (𝓝 (‖z₀ k‖ ^ 2)) := by
    simpa using hdk0.add ((hzw k).norm.pow 2)
  have hz₀_sq_pos : 0 < ‖z₀ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hz₀_ne k))
  have hw_sq : Tendsto (fun n ↦ ‖w n (σ n k) k‖ ^ 2) atTop (𝓝 1) := by
    have hdiv := ((hzw k).norm.pow 2).div hzk_sq hz₀_sq_pos.ne'
    rw [div_self hz₀_sq_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hzk_sq.eventually (eventually_gt_nhds
        (by linarith : ‖z₀ k‖ ^ 2 / 2 < ‖z₀ k‖ ^ 2))] with n hpos
    dsimp only [Pi.div_apply]
    have hpos_ne : ‖z n (σ n k)‖ ^ 2 ≠ 0 := by linarith
    rw [norm_mul, mul_pow, mul_div_cancel_left₀ _ hpos_ne]
  have hw_norm : Tendsto (fun n ↦ ‖w n (σ n k) k‖) atTop (𝓝 1) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hw_sq
    rw [Real.sqrt_one] at hsqrt; exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hl_norm : Tendsto (fun n ↦ ‖avgExpSum (T n) (l n (σ n k) - l₀ k)‖) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hw_norm tendsto_const_nhds
      (Eventually.of_forall fun n ↦ by
        rw [show w n (σ n k) k = avgExpSum (T n) (l n (σ n k) - l₀ k) *
          avgExpSum (S n) (m n (σ n k) - m₀ k) from rfl, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_avgExpSum_le_one _ _))
      (Eventually.of_forall fun _ ↦ norm_avgExpSum_le_one _ _)
  have hm_norm : Tendsto (fun n ↦ ‖avgExpSum (S n) (m n (σ n k) - m₀ k)‖) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hw_norm tendsto_const_nhds
      (Eventually.of_forall fun n ↦ by
        rw [show w n (σ n k) k = avgExpSum (T n) (l n (σ n k) - l₀ k) *
          avgExpSum (S n) (m n (σ n k) - m₀ k) from rfl, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_avgExpSum_le_one _ _))
      (Eventually.of_forall fun _ ↦ norm_avgExpSum_le_one _ _)
  have hl_res := tendsto_mul_sub_zero_of_norm_avgExpSum_tendsto_one hT
    (fun n ↦ ⟨by linarith [(hl n (σ n k)).1, (hl₀ k).2], by linarith [(hl n (σ n k)).2, (hl₀ k).1]⟩)
    hl_norm
  have hm_res := tendsto_mul_sub_zero_of_norm_avgExpSum_tendsto_one hS
    (fun n ↦ ⟨by linarith [(hm n (σ n k)).1, (hm₀ k).2], by linarith [(hm n (σ n k)).2, (hm₀ k).1]⟩)
    hm_norm
  have hw1 : Tendsto (fun n ↦ w n (σ n k) k) atTop (𝓝 1) := by simpa using hl_res.2.mul hm_res.2
  have hz_lim : Tendsto (fun n ↦ z n (σ n k)) atTop (𝓝 (z₀ k)) := by
    have hdiv := (hzw k).div hw1 one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hw_norm.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hwpos
    dsimp only [Pi.div_apply]
    have hw0 : w n (σ n k) k ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [mul_div_cancel_right₀ _ hw0]
  have hA : Tendsto (fun n ↦ A n (σ n k)) atTop (𝓝 (A₀ k)) := by
    have h := ((Complex.continuous_re.tendsto (z₀ k)).comp hz_lim).const_mul 2
    rw [show 2 * (z₀ k).re = A₀ k by simp [z₀]; ring] at h
    exact h.congr fun n ↦ by dsimp only [Function.comp_def, z]; simp; ring
  have hB : Tendsto (fun n ↦ B n (σ n k)) atTop (𝓝 (B₀ k)) := by
    have h := ((Complex.continuous_im.tendsto (z₀ k)).comp hz_lim).const_mul (-2)
    rw [show -2 * (z₀ k).im = B₀ k by simp [z₀]; ring] at h
    exact h.congr fun n ↦ by dsimp only [Function.comp_def, z]; simp; ring
  exact ⟨hA, hB, hl_res.1, hm_res.1⟩

end Papers.arxiv_2301_03229

end
