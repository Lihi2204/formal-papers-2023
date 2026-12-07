module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Eduard Gorbunov, Samuel
   Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik, "Clip21: Error Feedback for Gradient
   Clipping", arXiv:2305.18929 (v1), https://arxiv.org/abs/2305.18929. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18929.DPClipComposition
public import Papers.arxiv_2305_18929.DPClipUtility

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

/-!
# Differential Privacy Guarantees and Counterexamples for `DP-Clip21-GD`

Formalization of Appendix L (Theorem L.1) and Appendix O of *Clip21: Error Feedback
for Gradient Clipping* (`arXiv:2305.18929v1`) under standard Lean axioms:

1. Published constants `dpClip21PrivacyP1`, `dpClip21PrivacyP2`, and scale antitonicity of the
   optimal normalization ratio `ΔC(s, c⋆)` (`dpClip21BoxDeltaC_anti_scale`).
2. Compile-verified counterexamples under **all** published hypotheses of Theorem L.1:
   - `not_isDifferentiallyPrivate_dpClip21_literal_additive`: the literal additive `clip ν`
     noise iterate law of Algorithm 3 (`DP-Clip21-GD`) has disjoint supports on adjacent smooth
     strongly convex client objectives and fails `(ε, δ)`-DP for every `δ < 1`.
   - `not_isDifferentiallyPrivate_dpClip21BoxTranscript_small_sigma_cap` and
     `not_isDifferentiallyPrivate_dpClip21BoxFinalIter_small_sigma_cap`: even after replacing
     additive clipped noise by the bounded Gaussian mechanism on `[-τ / √d, τ / √d]^d`, the
     published variance cap `τ ≥ 6 * ν ≥ 6 * σ` forces `s ≤ τ / 6` and `δ > exp(-ε / 8)`, where
     advanced composition fails and both transcript and final-iterate mechanisms violate
     `(ε, δ)`-DP.
3. Sharp repaired `(ε, δ)`-differential privacy theorems (`δ ≤ exp(-ε / 8)`, dropping the spurious
   `τ ≥ 6 * ν ≥ 6 * σ` cap):
   - `dpClip21SigmaMinSq_gt_six_mul_sq` and `dpClip21SigmaMinSq_gt_tau_div_six_sq`: in the valid
     composition regime `0 < ε < 1` and `0 < δ ≤ exp(-ε / 8)`, `σ_min^2(K) > 6 * τ^2 > (τ / 6)^2`
     automatically.
   - `isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin`,
     `isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin`: `(ε, δ)`-DP under `s^2 ≥ σ_min^2(K)`
     and `log ΔC(s, c⋆) ≤ α * ε / (2 * √(2 * K * log(1 / δ)))`.
   - `isDifferentiallyPrivate_dpClip21BoxTranscript_of_P1`,
     `isDifferentiallyPrivate_dpClip21BoxFinalIter_of_P1`: `(ε, δ)`-DP under `s^2 ≥ σ_min^2(K)` and
     `δ ≥ exp(-(1 / (2 * K)) * (ε / P₁)^2)` via `dpClip21BoxDeltaC_anti_scale`.
   - `isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin_unconditional`,
     `isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin_unconditional`: dimension-free
     `(ε, δ)`-DP for `1 / 3 ≤ α < 1` with no lower bound on `δ`.
   - `dpClip21_privacy_nonvacuity_witness`: concrete multi-worker, multi-round, multi-dimensional
     witness jointly satisfying all hypotheses on distinct adjacent datasets.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`), Appendix L
(Theorem L.1, Eq. (65), lines 1768–1783) and Appendix O (lines
2178–2216, Eq. (86)).

## Formalization Notes

See `README.md#formalization-notes` for full details on both verified discrepancies in
Theorem L.1 (additive `clip_ν` noise vs. bounded Gaussian perturbation on `[a, b]`,
and the conflicting variance cap `τ ≥ 6ν ≥ 6σ` / missing `δ ≤ exp(-ε / 8)` composition condition).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

/-! ### Published constants of Theorem L.1 and scale antitonicity of `ΔC(s, c⋆)` -/

section DPClipPrivacyConstants

/-- Constant `P₁ = 2 * log (ΔC(τ / 6, c⋆)) / α` in Theorem L.1. -/
def dpClip21PrivacyP1 (d : ℕ) (τ α : ℝ) : ℝ :=
  2 * Real.log (dpClip21BoxDeltaC d τ (τ / 6) (dpClip21BoxOptShift d τ)) / α

/-- Unfolding formula for `dpClip21PrivacyP1`. -/
theorem dpClip21PrivacyP1_def (d : ℕ) (τ α : ℝ) :
    dpClip21PrivacyP1 d τ α =
      2 * Real.log (dpClip21BoxDeltaC d τ (τ / 6) (dpClip21BoxOptShift d τ)) / α := by rfl

/-- Constant `P₂ = 72 * τ ^ 2 / ((1 - α) * τ)` in Theorem L.1. -/
def dpClip21PrivacyP2 (τ α : ℝ) : ℝ :=
  72 * τ ^ 2 / ((1 - α) * τ)

/-- Unfolding formula for `dpClip21PrivacyP2`. -/
theorem dpClip21PrivacyP2_def (τ α : ℝ) :
    dpClip21PrivacyP2 τ α = 72 * τ ^ 2 / ((1 - α) * τ) := by rfl

/-- Algebraic simplification `dpClip21PrivacyP2 τ α = 72 * τ / (1 - α)` when `τ ≠ 0`. -/
theorem dpClip21PrivacyP2_eq {τ : ℝ} (hτ : τ ≠ 0) (α : ℝ) :
    dpClip21PrivacyP2 τ α = 72 * τ / (1 - α) := by
  rw [dpClip21PrivacyP2_def]
  rcases eq_or_ne (1 - α) 0 with hα | hα
  · simp [hα]
  · field_simp [hτ, hα]

private lemma dpClip21BoxDeltaC_optShift_eq_pow (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ) =
      (dpClip21CoordIntegral (dpClip21BoxRadius d τ) s 0 /
        dpClip21CoordIntegral (dpClip21BoxRadius d τ) s (-dpClip21BoxRadius d τ)) ^ d := by
  rw [dpClip21BoxDeltaC_def, dpClip21BoxOptShift_def, add_neg_cancel, dpClip21BoxNormConst_def,
    dpClip21BoxNormConst_def]
  have h1 := (dpClip21BoxIntegral_pos d hτ s (dpClip21BoxLower d τ)).ne'
  have h2 := (dpClip21BoxIntegral_pos d hτ s 0).ne'
  have hdiv : (dpClip21BoxIntegral d τ s (dpClip21BoxLower d τ))⁻¹ /
      (dpClip21BoxIntegral d τ s 0)⁻¹ =
      dpClip21BoxIntegral d τ s 0 / dpClip21BoxIntegral d τ s (dpClip21BoxLower d τ) := by
    field_simp [h1, h2]
  rw [hdiv, dpClip21BoxIntegral_def, dpClip21BoxIntegral_def, ← Finset.prod_div_distrib]
  have hcongr : (∏ j : Fin d, dpClip21CoordIntegral (dpClip21BoxRadius d τ) s ((0 :
        EuclideanSpace ℝ (Fin d)) j) /
      dpClip21CoordIntegral (dpClip21BoxRadius d τ) s (dpClip21BoxLower d τ j)) =
      ∏ _j : Fin d, (dpClip21CoordIntegral (dpClip21BoxRadius d τ) s 0 /
        dpClip21CoordIntegral (dpClip21BoxRadius d τ) s (-dpClip21BoxRadius d τ)) :=
    Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma coordIntegral_ratio_eq_std {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    dpClip21CoordIntegral r s 0 / dpClip21CoordIntegral r s (-r) =
      (∫ x in (0 : ℝ)..(r / s), Real.exp (-x ^ 2)) /
        (∫ x in (0 : ℝ)..(r / s), Real.exp (-4 * x ^ 2)) := by
  have hφ : ∀ a b, IntervalIntegrable (fun w : ℝ ↦ Real.exp (-w ^ 2 / s ^ 2)) volume a b :=
    fun a b ↦ (by fun_prop : Continuous fun w : ℝ ↦ Real.exp (-w ^ 2 / s ^ 2)).intervalIntegrable
      a b
  have hz0 : dpClip21CoordIntegral r s 0 =
      2 * ∫ w in (0 : ℝ)..r, Real.exp (-w ^ 2 / s ^ 2) := by
    rw [dpClip21CoordIntegral_eq_intervalIntegral hr.le s 0]
    simp only [sub_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hφ (-r) 0) (hφ 0 r)]
    have hrefl : ∫ w in (-r)..(0 : ℝ), Real.exp (-w ^ 2 / s ^ 2) =
        ∫ w in (0 : ℝ)..r, Real.exp (-w ^ 2 / s ^ 2) := by
      have h1 := intervalIntegral.integral_comp_neg
        (fun w : ℝ ↦ Real.exp (-w ^ 2 / s ^ 2)) (a := 0) (b := r)
      simp only [neg_zero] at h1; rw [← h1]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp
    rw [hrefl]; ring
  have hzr : dpClip21CoordIntegral r s (-r) =
      ∫ w in (0 : ℝ)..(2 * r), Real.exp (-w ^ 2 / s ^ 2) := by
    rw [dpClip21CoordIntegral_eq_intervalIntegral hr.le s (-r)]
    have hsh := intervalIntegral.integral_comp_sub_right
      (fun w : ℝ ↦ Real.exp (-w ^ 2 / s ^ 2)) (-r) (a := -r) (b := r)
    rwa [show -r - -r = (0 : ℝ) by ring, show r - -r = 2 * r by ring] at hsh
  have hnum : ∫ w in (0 : ℝ)..r, Real.exp (-w ^ 2 / s ^ 2) =
      s * ∫ x in (0 : ℝ)..(r / s), Real.exp (-x ^ 2) := by
    have hsc := intervalIntegral.smul_integral_comp_mul_left
      (fun w : ℝ ↦ Real.exp (-w ^ 2 / s ^ 2)) s (a := 0) (b := r / s)
    simp only [mul_zero, smul_eq_mul, mul_div_cancel₀ r hs.ne'] at hsc
    rw [← hsc]; congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ by
      congr 1; field_simp [hs.ne']
  have hden : ∫ w in (0 : ℝ)..(2 * r), Real.exp (-w ^ 2 / s ^ 2) =
      2 * s * ∫ x in (0 : ℝ)..(r / s), Real.exp (-4 * x ^ 2) := by
    have hsc := intervalIntegral.smul_integral_comp_mul_left
      (fun w : ℝ ↦ Real.exp (-w ^ 2 / s ^ 2)) (2 * s) (a := 0) (b := r / s)
    have h2s : 2 * s * (r / s) = 2 * r := by field_simp [hs.ne']
    simp only [mul_zero, smul_eq_mul, h2s] at hsc
    rw [← hsc]; congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ by
      congr 1; field_simp [hs.ne']; ring
  have hden_pos : 0 < dpClip21CoordIntegral r s (-r) := dpClip21CoordIntegral_pos hr s (-r)
  have hB_pos : 0 < ∫ x in (0 : ℝ)..(r / s), Real.exp (-4 * x ^ 2) := by
    rw [hzr, hden] at hden_pos
    exact pos_of_mul_pos_right hden_pos (by positivity)
  rw [hz0, hzr, hnum, hden]
  field_simp [hs.ne', hB_pos.ne']

/-- Scale antitonicity of the worst-case normalization ratio: for `0 ≤ τ` and `0 < s₁ ≤ s₂`,
`ΔC(s₂, c⋆) ≤ ΔC(s₁, c⋆)` (as noise scale increases, the truncated Gaussian approaches uniform on
`[a, b]`, decreasing `ΔC`). -/
theorem dpClip21BoxDeltaC_anti_scale (d : ℕ) {τ s₁ s₂ : ℝ} (hτ : 0 ≤ τ) (hs₁ : 0 < s₁)
    (hs : s₁ ≤ s₂) :
    dpClip21BoxDeltaC d τ s₂ (dpClip21BoxOptShift d τ) ≤
      dpClip21BoxDeltaC d τ s₁ (dpClip21BoxOptShift d τ) := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [dpClip21BoxDeltaC_def, dpClip21BoxNormConst_def, dpClip21BoxIntegral_def]
  · rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · have hzero : ∀ s : ℝ, dpClip21BoxDeltaC d 0 s (dpClip21BoxOptShift d 0) = 0 := fun s ↦ by
        have hc0 : ∀ u : ℝ, dpClip21CoordIntegral (dpClip21BoxRadius d 0) s u = 0 := fun u ↦ by
          rw [dpClip21BoxRadius_def, zero_div,
            dpClip21CoordIntegral_eq_intervalIntegral le_rfl s u, neg_zero,
            intervalIntegral.integral_same]
        have hb0 : ∀ y : EuclideanSpace ℝ (Fin d), dpClip21BoxIntegral d 0 s y = 0 := fun y ↦ by
          rw [dpClip21BoxIntegral_def]
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (hc0 _)
        simp [dpClip21BoxDeltaC_def, dpClip21BoxNormConst_def, hb0]
      rw [hzero s₂, hzero s₁]
    · set r := dpClip21BoxRadius d τ
      have hr : 0 < r := dpClip21BoxRadius_pos hd hτ_pos
      set R₁ := r / s₁
      set R₂ := r / s₂
      have hR₂ : 0 < R₂ := div_pos hr hs₂
      have hR₂₁ : R₂ ≤ R₁ := div_le_div_of_nonneg_left hr.le hs₁ hs
      rw [dpClip21BoxDeltaC_optShift_eq_pow d hτ_pos s₂,
        dpClip21BoxDeltaC_optShift_eq_pow d hτ_pos s₁]
      refine pow_le_pow_left₀ (div_nonneg (dpClip21CoordIntegral_pos hr s₂ 0).le
        (dpClip21CoordIntegral_pos hr s₂ (-r)).le) ?_ d
      rw [coordIntegral_ratio_eq_std hr hs₂, coordIntegral_ratio_eq_std hr hs₁]
      have hf1 : ∀ a b, IntervalIntegrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume a b :=
        fun a b ↦ (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2)).intervalIntegrable a b
      have hf4 : ∀ a b, IntervalIntegrable (fun x : ℝ ↦ Real.exp (-4 * x ^ 2)) volume a b :=
        fun a b ↦
          (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-4 * x ^ 2)).intervalIntegrable a b
      set A₀ := ∫ x in (0 : ℝ)..R₂, Real.exp (-x ^ 2)
      set A₁ := ∫ x in R₂..R₁, Real.exp (-x ^ 2)
      set B₀ := ∫ x in (0 : ℝ)..R₂, Real.exp (-4 * x ^ 2)
      set B₁ := ∫ x in R₂..R₁, Real.exp (-4 * x ^ 2)
      have hA_split : (∫ x in (0 : ℝ)..R₁, Real.exp (-x ^ 2)) = A₀ + A₁ :=
        (intervalIntegral.integral_add_adjacent_intervals (hf1 0 R₂) (hf1 R₂ R₁)).symm
      have hB_split : (∫ x in (0 : ℝ)..R₁, Real.exp (-4 * x ^ 2)) = B₀ + B₁ :=
        (intervalIntegral.integral_add_adjacent_intervals (hf4 0 R₂) (hf4 R₂ R₁)).symm
      have hB₀_pos : 0 < B₀ := by
        have hc_low : ∫ _x in (0 : ℝ)..R₂, Real.exp (-4 * R₂ ^ 2) ≤ B₀ :=
          intervalIntegral.integral_mono_on hR₂.le intervalIntegrable_const (hf4 0 R₂)
            fun x hx ↦ Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hx.1 hx.2 2])
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hc_low
        exact lt_of_lt_of_le (mul_pos hR₂ (Real.exp_pos _)) hc_low
      have hB₁_nn : 0 ≤ B₁ :=
        intervalIntegral.integral_nonneg hR₂₁ fun _ _ ↦ (Real.exp_pos _).le
      have hAB₀ : A₀ ≤ Real.exp (3 * R₂ ^ 2) * B₀ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hR₂.le (hf1 0 R₂)
          ((by fun_prop : Continuous fun x : ℝ ↦
            Real.exp (3 * R₂ ^ 2) * Real.exp (-4 * x ^ 2)).intervalIntegrable 0 R₂) fun x hx ↦ ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hx.1 hx.2 2])
      have hBA₁ : Real.exp (3 * R₂ ^ 2) * B₁ ≤ A₁ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hR₂₁
          ((by fun_prop : Continuous fun x : ℝ ↦
            Real.exp (3 * R₂ ^ 2) * Real.exp (-4 * x ^ 2)).intervalIntegrable R₂ R₁)
          (hf1 R₂ R₁) fun x hx ↦ ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hR₂.le hx.1 2])
      rw [hA_split, hB_split, div_le_div_iff₀ hB₀_pos (by linarith)]
      have hcross : A₀ * B₁ ≤ B₀ * A₁ :=
        calc A₀ * B₁ ≤ (Real.exp (3 * R₂ ^ 2) * B₀) * B₁ :=
              mul_le_mul_of_nonneg_right hAB₀ hB₁_nn
          _ = B₀ * (Real.exp (3 * R₂ ^ 2) * B₁) := by ring
          _ ≤ B₀ * A₁ := mul_le_mul_of_nonneg_left hBA₁ hB₀_pos.le
      linarith

/-- Logarithmic scale antitonicity: for `0 < τ` and `0 < s₁ ≤ s₂`,
`log ΔC(s₂, c⋆) ≤ log ΔC(s₁, c⋆)`. -/
theorem log_dpClip21BoxDeltaC_anti_scale (d : ℕ) {τ s₁ s₂ : ℝ} (hτ : 0 < τ) (hs₁ : 0 < s₁)
    (hs : s₁ ≤ s₂) :
    Real.log (dpClip21BoxDeltaC d τ s₂ (dpClip21BoxOptShift d τ)) ≤
      Real.log (dpClip21BoxDeltaC d τ s₁ (dpClip21BoxOptShift d τ)) :=
  Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_dpClip21BoxDeltaC_optShift d hτ s₂))
    (dpClip21BoxDeltaC_anti_scale d hτ.le hs₁ hs)

private lemma one_lt_dpClip21BoxDeltaC_optShift {d : ℕ} (hd : 0 < d) {τ s : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) :
    1 < dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ) := by
  have hr : 0 < dpClip21BoxRadius d τ := dpClip21BoxRadius_pos hd hτ
  set r := dpClip21BoxRadius d τ
  set u := r / s
  have hu : 0 < u := div_pos hr hs
  have hf1 : ∀ a b, IntervalIntegrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume a b := fun a b ↦
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2)).intervalIntegrable a b
  have hf4 : ∀ a b, IntervalIntegrable (fun x : ℝ ↦ Real.exp (-4 * x ^ 2)) volume a b := fun a b ↦
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-4 * x ^ 2)).intervalIntegrable a b
  have hm0 : ∫ x in (0 : ℝ)..(u / 2), Real.exp (-4 * x ^ 2) ≤
      ∫ x in (0 : ℝ)..(u / 2), Real.exp (-x ^ 2) :=
    intervalIntegral.integral_mono_on (by linarith) (hf4 0 (u / 2)) (hf1 0 (u / 2))
      fun x _ ↦ Real.exp_le_exp.2 (by nlinarith [sq_nonneg x])
  have hc : Real.exp (3 * (u / 2) ^ 2) * ∫ x in (u / 2)..u, Real.exp (-4 * x ^ 2) ≤
      ∫ x in (u / 2)..u, Real.exp (-x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (3 * (u / 2) ^ 2) * Real.exp (-4 * x ^ 2)).intervalIntegrable (u / 2) u)
      (hf1 (u / 2) u) fun x hx ↦ by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ (by linarith) hx.1 2])
  have hb_pos : 0 < ∫ x in (u / 2)..u, Real.exp (-4 * x ^ 2) := by
    have hlow : ∫ _x in (u / 2)..u, Real.exp (-4 * u ^ 2) ≤
        ∫ x in (u / 2)..u, Real.exp (-4 * x ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hf4 (u / 2) u)
        fun x hx ↦ Real.exp_le_exp.2
          (by nlinarith [pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    exact lt_of_lt_of_le (mul_pos (by linarith) (Real.exp_pos _)) hlow
  have hexp_gt : 1 < Real.exp (3 * (u / 2) ^ 2) :=
    Real.one_lt_exp_iff.2 (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
  have hlt_int : ∫ x in (0 : ℝ)..u, Real.exp (-4 * x ^ 2) <
      ∫ x in (0 : ℝ)..u, Real.exp (-x ^ 2) := by
    have hA := (intervalIntegral.integral_add_adjacent_intervals (hf1 0 (u / 2)) (hf1 (u / 2) u))
    have hB := (intervalIntegral.integral_add_adjacent_intervals (hf4 0 (u / 2)) (hf4 (u / 2) u))
    nlinarith
  have hB0_pos : 0 < ∫ x in (0 : ℝ)..u, Real.exp (-4 * x ^ 2) := by
    have hlow : ∫ _x in (0 : ℝ)..u, Real.exp (-4 * u ^ 2) ≤
        ∫ x in (0 : ℝ)..u, Real.exp (-4 * x ^ 2) :=
      intervalIntegral.integral_mono_on hu.le intervalIntegrable_const (hf4 0 u)
        fun x hx ↦ Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hx.1 hx.2 2])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow
    exact lt_of_lt_of_le (mul_pos hu (Real.exp_pos _)) hlow
  have hrat_gt : 1 < dpClip21CoordIntegral r s 0 / dpClip21CoordIntegral r s (-r) := by
    rw [coordIntegral_ratio_eq_std hr hs]
    exact (one_lt_div hB0_pos).2 hlt_int
  rw [dpClip21BoxDeltaC_optShift_eq_pow d hτ s]
  exact one_lt_pow₀ hrat_gt hd.ne'

private lemma dpClip21PrivacyP1_pos {d : ℕ} (hd : 0 < d) {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    0 < dpClip21PrivacyP1 d τ α := by
  rw [dpClip21PrivacyP1_def]
  have hlog : 0 < Real.log (dpClip21BoxDeltaC d τ (τ / 6) (dpClip21BoxOptShift d τ)) :=
    Real.log_pos (one_lt_dpClip21BoxDeltaC_optShift hd hτ (by positivity))
  positivity

end DPClipPrivacyConstants

/-! ### Counterexamples under 100% of the published hypotheses of Theorem L.1 -/

section DPClipPrivacyCounterexamples

private def ceUnit1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

@[simp]
private lemma ceUnit1_apply (j : Fin 1) : ceUnit1 j = 1 := rfl

private lemma norm_ceUnit1 : ‖ceUnit1‖ = 1 := by
  have hsq : ‖ceUnit1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp
  nlinarith [norm_nonneg ceUnit1]

/-- Shifted quadratic loss `‖x - (-w)‖ ^ 2 / 2` with `1`-Lipschitz gradient `x + w`. -/
private def shiftedQuadLoss {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - (-w)‖ ^ 2 / 2

private lemma hasLipschitzGrad_shiftedQuadLoss_raw {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad 1 (shiftedQuadLoss w) (fun x ↦ x - (-w)) := by
  have h0 := TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin d))
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by rw [sub_sub_sub_cancel_right, one_mul]⟩
  refine ((h0.hasFDerivAt (x - (-w))).comp x ((hasFDerivAt_id x).sub_const (-w))).congr_fderiv ?_
  ext v; simp

private lemma gradient_shiftedQuadLoss {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    gradient (shiftedQuadLoss w) x = x + w := by
  simpa [sub_neg_eq_add] using
    PaperLib.Optimization.HasLipschitzGrad.gradient_eq (hasLipschitzGrad_shiftedQuadLoss_raw w) x

private lemma hasLipschitzGrad_shiftedQuadLoss {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad 1 (shiftedQuadLoss w) (gradient (shiftedQuadLoss w)) := by
  have hraw := hasLipschitzGrad_shiftedQuadLoss_raw w
  have hg : gradient (shiftedQuadLoss w) = fun x ↦ x - (-w) :=
    funext fun x ↦ by simp [gradient_shiftedQuadLoss, sub_neg_eq_add]
  rwa [hg]

private lemma counterexample_params_satisfy_published_hypotheses :
    let τ : ℝ := 6
    let ν : ℝ := 1
    let σ : ℝ := 1
    let α : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    let δ : ℝ := Real.exp (-1 / 6000000)
    let K : ℕ := 1
    (0 < ε ∧ ε < 1) ∧
    (0 < δ ∧ δ < 1) ∧
    (0 < α ∧ α < 1) ∧
    (τ ≥ 6 * ν ∧ 6 * ν ≥ 6 * σ ∧ 0 < σ) ∧
    δ ≥ Real.exp (-(1 / (2 * (K : ℝ))) *
      (ε / max (dpClip21PrivacyP1 1 τ α) (dpClip21PrivacyP2 τ α)) ^ 2) ∧
    min (ν ^ 2) (σ ^ 2) ≥ dpClip21SigmaMinSq τ α ε δ K := by
  dsimp only
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_log (by norm_num) h2).trans_eq (Real.log_exp 1)
  have hP1_le : dpClip21PrivacyP1 1 6 (1 / 2) ≤ 4 := by
    rw [dpClip21PrivacyP1_def]
    have hlogD := (log_dpClip21BoxDeltaC_optShift_le_min (by decide : 0 < 1)
      (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 6 / 6)).trans (min_le_left _ _)
    linarith
  have hP2_eq : dpClip21PrivacyP2 6 (1 / 2) = 864 := by
    rw [dpClip21PrivacyP2_def]; norm_num
  have hmax : max (dpClip21PrivacyP1 1 6 (1 / 2)) (dpClip21PrivacyP2 6 (1 / 2)) = 864 := by
    rw [hP2_eq, max_eq_right (by linarith)]
  have hlog_inv : Real.log (1 / Real.exp (-1 / 6000000)) = 1 / 6000000 := by
    rw [one_div, Real.log_inv, Real.log_exp]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩,
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by norm_num)⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [hmax]
    exact Real.exp_le_exp.2 (by norm_num)
  · rw [dpClip21SigmaMinSq_def, hlog_inv]
    have hsq : (12 * (6 : ℝ) ^ 2 * Real.sqrt (2 * (1 : ℝ) * (1 / 6000000)) /
        ((1 - 1 / 2) * (1 / 2))) ^ 2 ≤ 1 ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hnn : 0 ≤ 12 * (6 : ℝ) ^ 2 * Real.sqrt (2 * (1 : ℝ) * (1 / 6000000)) /
        ((1 - 1 / 2) * (1 / 2)) := by positivity
    have hle1 : 12 * (6 : ℝ) ^ 2 * Real.sqrt (2 * (1 : ℝ) * (1 / 6000000)) /
        ((1 - 1 / 2) * (1 / 2)) ≤ 1 := by nlinarith
    simpa using hle1

/-- Counterexample to the literal additive `clip ν` formulation of Theorem L.1: there
exist parameters `(ε, δ, α, τ, ν, σ, K)` satisfying **every** published hypothesis of
Theorem L.1 and `1`-Lipschitz-gradient strongly convex client objectives on
`EuclideanSpace ℝ (Fin 1)` for which the final-iterate mechanism of Algorithm 3 (`DP-Clip21-GD`)
under `dpClip21GaussianTrajMeasure` is **not** `(ε, δ)`-differentially private (failing `(ε, δ')`-DP
for every `δ' < 1`). -/
theorem not_isDifferentiallyPrivate_dpClip21_literal_additive :
    ∃ (n d K : ℕ) (γ τ ν σ α ε δ : ℝ)
      (clientObj : Fin n → Bool → EuclideanSpace ℝ (Fin d) → ℝ),
      0 < n ∧ 0 < d ∧ 0 < K ∧ 0 < γ ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < α ∧ α < 1 ∧
      τ ≥ 6 * ν ∧ 6 * ν ≥ 6 * σ ∧ 0 < σ ∧
      δ ≥ Real.exp (-(1 / (2 * (K : ℝ))) *
        (ε / max (dpClip21PrivacyP1 d τ α) (dpClip21PrivacyP2 τ α)) ^ 2) ∧
      min (ν ^ 2) (σ ^ 2) ≥ dpClip21SigmaMinSq τ α ε δ K ∧
      (∀ i b, TauCeti.HasLipschitzGrad 1 (clientObj i b) (gradient (clientObj i b))) ∧
      ¬ InformationTheory.IsDifferentiallyPrivate
        (fun S : Fin n → Bool ↦ (dpClip21GaussianTrajMeasure n d σ).map
          (fun ζ ↦ dpClip21Iter (fun i ↦ clientObj i (S i)) γ τ ν 0 0 ζ K)) ε δ := by
  obtain ⟨⟨hε0, hε1⟩, ⟨hδ0, hδ1⟩, ⟨hα0, hα1⟩, ⟨hτν, hνσ, hσ0⟩, hδ_low, hσ_min⟩ :=
    counterexample_params_satisfy_published_hypotheses
  let clientObj : Fin 2 → Bool → EuclideanSpace ℝ (Fin 1) → ℝ := fun i b ↦
    if i = 0 then shiftedQuadLoss (if b then (6 : ℝ) • ceUnit1 else (-6 : ℝ) • ceUnit1)
    else shiftedQuadLoss 0
  refine ⟨2, 1, 1, 1 / 4, 6, 1, 1, 1 / 2, 1 / 2, Real.exp (-1 / 6000000), clientObj,
    by decide, by decide, by decide, by norm_num, hε0, hε1, hδ0, hδ1, hα0, hα1,
    hτν, hνσ, hσ0, hδ_low, hσ_min, ?_, ?_⟩
  · intro i b
    dsimp only [clientObj]
    split_ifs <;> exact hasLipschitzGrad_shiftedQuadLoss _
  · intro hdp
    let S : Fin 2 → Bool := fun _ ↦ true
    let S' : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
    have hadj : InformationTheory.AdjacentDatasets S S' := by
      rw [InformationTheory.adjacentDatasets_iff]
      exact ⟨0, fun j hj ↦ by simp [S, S', hj]⟩
    have hsm_S : ∀ i : Fin 2,
        TauCeti.HasLipschitzGrad (1 : ℝ) (clientObj i (S i)) (gradient (clientObj i (S i))) :=
      fun i ↦ by dsimp only [clientObj]; split_ifs <;> exact hasLipschitzGrad_shiftedQuadLoss _
    have hsm_S' : ∀ i : Fin 2,
        TauCeti.HasLipschitzGrad (1 : ℝ) (clientObj i (S' i)) (gradient (clientObj i (S' i))) :=
      fun i ↦ by dsimp only [clientObj]; split_ifs <;> exact hasLipschitzGrad_shiftedQuadLoss _
    have hm_S : Measurable (fun ζ ↦
        dpClip21Iter (fun i ↦ clientObj i (S i)) (1 / 4) 6 1 0 0 ζ 1) :=
      measurable_dpClip21Iter hsm_S (1 / 4) 6 1 0 0 1
    have hm_S' : Measurable (fun ζ ↦
        dpClip21Iter (fun i ↦ clientObj i (S' i)) (1 / 4) 6 1 0 0 ζ 1) :=
      measurable_dpClip21Iter hsm_S' (1 / 4) 6 1 0 0 1
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < 0}
    have hEm : MeasurableSet E :=
      (isOpen_lt ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
        continuous_const).measurableSet
    have hclip_abs : ∀ z : EuclideanSpace ℝ (Fin 1), |(clip 1 z) 0| ≤ 1 := fun z ↦ by
      have hn : ‖clip 1 z‖ ≤ 1 := norm_clip_le (by norm_num) z
      have hsq : |(clip 1 z) 0| ^ 2 ≤ 1 ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hn 2
        rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs] at this
      nlinarith [abs_nonneg ((clip 1 z) 0)]
    have hS_neg : ∀ ζ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1),
        dpClip21Iter (fun i ↦ clientObj i (S i)) (1 / 4) 6 1 0 0 ζ 1 ∈ E := fun ζ ↦ by
      have hg0 : gradient (clientObj 0 (S 0)) 0 = (6 : ℝ) • ceUnit1 := by
        simp [clientObj, S, gradient_shiftedQuadLoss]
      have hg1 : gradient (clientObj 1 (S 1)) 0 = 0 := by
        simp [clientObj, S, gradient_shiftedQuadLoss]
      have hc0 : clip 6 ((6 : ℝ) • ceUnit1) = (6 : ℝ) • ceUnit1 :=
        clip_of_norm_le (by rw [norm_smul, norm_ceUnit1]; norm_num)
      have hc1 : clip 6 (0 : EuclideanSpace ℝ (Fin 1)) = 0 := clip_zero _
      have hz0 := (abs_le.1 (hclip_abs (ζ 0 0))).1
      have hz1 := (abs_le.1 (hclip_abs (ζ 0 1))).1
      change (dpClip21Iter (fun i ↦ clientObj i (S i)) (1 / 4) 6 1 0 0 ζ 1) 0 < 0
      simp only [dpClip21Iter_succ, dpClip21Iter_zero, dpClip21AvgVel_def, Fin.sum_univ_two,
        dpClip21Vel_zero, Pi.zero_apply, sub_zero, zero_add, hg0, hg1, hc0, hc1,
        PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, ceUnit1_apply,
        smul_eq_mul]
      linarith
    have hS'_nonneg : ∀ ζ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1),
        dpClip21Iter (fun i ↦ clientObj i (S' i)) (1 / 4) 6 1 0 0 ζ 1 ∉ E := fun ζ ↦ by
      have hg0 : gradient (clientObj 0 (S' 0)) 0 = (-6 : ℝ) • ceUnit1 := by
        simp [clientObj, S', gradient_shiftedQuadLoss]
      have hg1 : gradient (clientObj 1 (S' 1)) 0 = 0 := by
        simp [clientObj, S', gradient_shiftedQuadLoss]
      have hc0 : clip 6 ((-6 : ℝ) • ceUnit1) = (-6 : ℝ) • ceUnit1 :=
        clip_of_norm_le (by rw [norm_smul, norm_ceUnit1]; norm_num)
      have hc1 : clip 6 (0 : EuclideanSpace ℝ (Fin 1)) = 0 := clip_zero _
      have hz0 := (abs_le.1 (hclip_abs (ζ 0 0))).2
      have hz1 := (abs_le.1 (hclip_abs (ζ 0 1))).2
      change ¬ (dpClip21Iter (fun i ↦ clientObj i (S' i)) (1 / 4) 6 1 0 0 ζ 1) 0 < 0
      simp only [dpClip21Iter_succ, dpClip21Iter_zero, dpClip21AvgVel_def, Fin.sum_univ_two,
        dpClip21Vel_zero, Pi.zero_apply, sub_zero, zero_add, hg0, hg1, hc0, hc1,
        PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, ceUnit1_apply,
        smul_eq_mul, not_lt]
      linarith
    have hpre_S : (fun ζ ↦ dpClip21Iter (fun i ↦ clientObj i (S i)) (1 / 4) 6 1 0 0 ζ 1) ⁻¹' E =
        Set.univ := Set.eq_univ_of_forall hS_neg
    have hpre_S' : (fun ζ ↦ dpClip21Iter (fun i ↦ clientObj i (S' i)) (1 / 4) 6 1 0 0 ζ 1) ⁻¹' E =
        ∅ := Set.eq_empty_of_forall_notMem hS'_nonneg
    have hdp_pair := (InformationTheory.isDifferentiallyPrivate_iff _ _ _).1 hdp S S' hadj
    have hineq := ((InformationTheory.approxIndistinguishableReal_iff _ _ _ _).1
      ((InformationTheory.isApproxIndistinguishable_iff_forall _ _ _ _).1 hdp_pair E hEm)).1
    rw [map_measureReal_apply hm_S hEm, map_measureReal_apply hm_S' hEm, hpre_S, hpre_S',
      probReal_univ, measureReal_empty, mul_zero, zero_add] at hineq
    linarith

private lemma boxMeasure_one_six_tail_bounds :
    let yPos : EuclideanSpace ℝ (Fin 1) := (6 : ℝ) • ceUnit1
    let yNeg : EuclideanSpace ℝ (Fin 1) := (-6 : ℝ) • ceUnit1
    let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0}
    1 - 6 * Real.exp (-35) ≤ (dpClip21BoxMeasure 1 6 1 yPos).real A ∧
      (dpClip21BoxMeasure 1 6 1 yNeg).real A ≤ 6 * Real.exp (-35) := by
  intro yPos yNeg A
  have hAm : MeasurableSet A :=
    (isOpen_lt continuous_const
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).measurableSet
  have hr6 : dpClip21BoxRadius 1 6 = 6 := dpClip21BoxRadius_one 6
  have hI_low : Real.exp (-1) ≤ dpClip21CoordIntegral 6 1 (-6) := by
    have hφ : ∀ a b, IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(t - -6) ^ 2 / 1 ^ 2))
        volume a b :=
      fun a b ↦ (by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-(t - -6) ^ 2 / 1 ^ 2)).intervalIntegrable a b
    rw [dpClip21CoordIntegral_eq_intervalIntegral (by norm_num) 1 (-6),
      ← intervalIntegral.integral_add_adjacent_intervals (hφ (-6) (-5)) (hφ (-5) 6)]
    have h1 : Real.exp (-1) ≤ ∫ t in (-6 : ℝ)..(-5), Real.exp (-(t - -6) ^ 2 / 1 ^ 2) := by
      have hm := intervalIntegral.integral_mono_on (f := fun _ : ℝ ↦ Real.exp (-1))
        (by norm_num : (-6 : ℝ) ≤ -5) intervalIntegrable_const (hφ (-6) (-5)) fun t ht ↦
          Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2])
      rwa [intervalIntegral.integral_const, smul_eq_mul,
        show (-5 : ℝ) - -6 = 1 by norm_num, one_mul] at hm
    have h2 : 0 ≤ ∫ t in (-5 : ℝ)..6, Real.exp (-(t - -6) ^ 2 / 1 ^ 2) :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ (Real.exp_pos _).le
    linarith
  have hI_pos_low : Real.exp (-1) ≤ dpClip21CoordIntegral 6 1 6 := by
    have heq : dpClip21CoordIntegral 6 1 6 = dpClip21CoordIntegral 6 1 (-6) := by
      rw [dpClip21CoordIntegral_eq_intervalIntegral (by norm_num),
        dpClip21CoordIntegral_eq_intervalIntegral (by norm_num)]
      have hc := intervalIntegral.integral_comp_neg
        (fun t : ℝ ↦ Real.exp (-(t - -6) ^ 2 / 1 ^ 2)) (a := -6) (b := 6)
      simp only [neg_neg] at hc; rw [← hc]
      exact intervalIntegral.integral_congr fun t _ ↦ by congr 1; ring
    rwa [heq]
  have hC_neg : dpClip21BoxNormConst 1 6 1 yNeg ≤ Real.exp 1 := by
    rw [dpClip21BoxNormConst_def, dpClip21BoxIntegral_def, Fin.prod_univ_one, hr6]
    have hy : yNeg 0 = -6 := by simp [yNeg]
    rw [hy, show Real.exp 1 = (Real.exp (-1))⁻¹ by rw [← Real.exp_neg, neg_neg]]
    exact inv_anti₀ (Real.exp_pos _) hI_low
  have hC_pos : dpClip21BoxNormConst 1 6 1 yPos ≤ Real.exp 1 := by
    rw [dpClip21BoxNormConst_def, dpClip21BoxIntegral_def, Fin.prod_univ_one, hr6]
    have hy : yPos 0 = 6 := by simp [yPos]
    rw [hy, show Real.exp 1 = (Real.exp (-1))⁻¹ by rw [← Real.exp_neg, neg_neg]]
    exact inv_anti₀ (Real.exp_pos _) hI_pos_low
  have href_A : dpClip21BoxRefMeasure 1 6 A ≤ ENNReal.ofReal 6 := by
    rw [dpClip21BoxRefMeasure_def, Measure.map_apply (WithLp.measurable_toLp 2 _) hAm, hr6]
    have hpre : WithLp.toLp 2 ⁻¹' A = Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioi (0 : ℝ)) := by
      ext v
      simp only [A, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioi]
      exact ⟨fun h i ↦ Subsingleton.elim i 0 ▸ h, fun h ↦ h 0⟩
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Icc (-6) 6 = Set.Ioc 0 6 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by linarith [h.1], h.2⟩⟩
    rw [hpre, Measure.pi_pi, Fin.prod_univ_one, Measure.restrict_apply measurableSet_Ioi,
      hinter, Real.volume_Ioc]
    norm_num
  have href_Ac : dpClip21BoxRefMeasure 1 6 Aᶜ ≤ ENNReal.ofReal 6 := by
    rw [dpClip21BoxRefMeasure_def, Measure.map_apply (WithLp.measurable_toLp 2 _) hAm.compl, hr6]
    have hpre : WithLp.toLp 2 ⁻¹' Aᶜ = Set.univ.pi (fun _ : Fin 1 ↦ Set.Iic (0 : ℝ)) := by
      ext v
      simp only [A, Set.mem_preimage, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Iic]
      exact ⟨fun h i ↦ Subsingleton.elim i 0 ▸ not_lt.1 h, fun h ↦ not_lt.2 (h 0)⟩
    have hinter : Set.Iic (0 : ℝ) ∩ Set.Icc (-6) 6 = Set.Icc (-6) 0 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith [h.2]⟩⟩
    rw [hpre, Measure.pi_pi, Fin.prod_univ_one, Measure.restrict_apply measurableSet_Iic,
      hinter, Real.volume_Icc]
    norm_num
  have hneg_bound : (dpClip21BoxMeasure 1 6 1 yNeg).real A ≤ 6 * Real.exp (-35) := by
    have hm : dpClip21BoxMeasure 1 6 1 yNeg A ≤ ENNReal.ofReal (6 * Real.exp (-35)) := by
      rw [dpClip21BoxMeasure_def, withDensity_apply _ hAm]
      calc (∫⁻ x in A, ENNReal.ofReal (dpClip21BoxDensity 1 6 1 yNeg x)
            ∂dpClip21BoxRefMeasure 1 6)
          ≤ ∫⁻ _x in A, ENNReal.ofReal (Real.exp (-35)) ∂dpClip21BoxRefMeasure 1 6 := by
            refine setLIntegral_mono_ae' hAm ?_
            filter_upwards [ae_mem_dpClip21BoxSet_dpClip21BoxRefMeasure 1 6] with x _ hxA
            refine ENNReal.ofReal_le_ofReal ?_
            rw [dpClip21BoxDensity_def]
            have hnsq : 36 ≤ ‖x - yNeg‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
              have hx0 : 0 < x 0 := hxA
              have hy0 : (x - yNeg) 0 = x 0 + 6 := by simp [yNeg]
              rw [hy0, sq_abs]; nlinarith
            have hexp : Real.exp (-‖x - yNeg‖ ^ 2 / 1 ^ 2) ≤ Real.exp (-36) :=
              Real.exp_le_exp.2 (by linarith)
            exact (mul_le_mul hC_neg hexp (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
              (by rw [← Real.exp_add]; norm_num)
        _ = ENNReal.ofReal (Real.exp (-35)) * dpClip21BoxRefMeasure 1 6 A := by simp
        _ ≤ ENNReal.ofReal (Real.exp (-35)) * ENNReal.ofReal 6 := by gcongr
        _ = ENNReal.ofReal (6 * Real.exp (-35)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rwa [← measureReal_def, ENNReal.toReal_ofReal (by positivity)] at hto
  have hpos_compl : (dpClip21BoxMeasure 1 6 1 yPos).real Aᶜ ≤ 6 * Real.exp (-35) := by
    have hm : dpClip21BoxMeasure 1 6 1 yPos Aᶜ ≤ ENNReal.ofReal (6 * Real.exp (-35)) := by
      rw [dpClip21BoxMeasure_def, withDensity_apply _ hAm.compl]
      calc (∫⁻ x in Aᶜ, ENNReal.ofReal (dpClip21BoxDensity 1 6 1 yPos x)
            ∂dpClip21BoxRefMeasure 1 6)
          ≤ ∫⁻ _x in Aᶜ, ENNReal.ofReal (Real.exp (-35)) ∂dpClip21BoxRefMeasure 1 6 := by
            refine setLIntegral_mono_ae' hAm.compl ?_
            filter_upwards [ae_mem_dpClip21BoxSet_dpClip21BoxRefMeasure 1 6] with x _ hxAc
            refine ENNReal.ofReal_le_ofReal ?_
            rw [dpClip21BoxDensity_def]
            have hnsq : 36 ≤ ‖x - yPos‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
              have hx0 : x 0 ≤ 0 := not_lt.1 hxAc
              have hy0 : (x - yPos) 0 = x 0 - 6 := by simp [yPos]
              rw [hy0, sq_abs]; nlinarith
            have hexp : Real.exp (-‖x - yPos‖ ^ 2 / 1 ^ 2) ≤ Real.exp (-36) :=
              Real.exp_le_exp.2 (by linarith)
            exact (mul_le_mul hC_pos hexp (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
              (by rw [← Real.exp_add]; norm_num)
        _ = ENNReal.ofReal (Real.exp (-35)) * dpClip21BoxRefMeasure 1 6 Aᶜ := by simp
        _ ≤ ENNReal.ofReal (Real.exp (-35)) * ENNReal.ofReal 6 := by gcongr
        _ = ENNReal.ofReal (6 * Real.exp (-35)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rwa [← measureReal_def, ENNReal.toReal_ofReal (by positivity)] at hto
  have _ : IsProbabilityMeasure (dpClip21BoxMeasure 1 6 1 yPos) :=
    isProbabilityMeasure_dpClip21BoxMeasure 1 (by norm_num) 1 yPos
  have hprob : (dpClip21BoxMeasure 1 6 1 yPos).real A +
      (dpClip21BoxMeasure 1 6 1 yPos).real Aᶜ = 1 :=
    (measureReal_add_measureReal_compl hAm).trans probReal_univ
  exact ⟨by linarith, hneg_bound⟩

private lemma not_approx_dp_from_tail_bounds {pPos pNeg : ℝ}
    (hPos : 1 - 6 * Real.exp (-35) ≤ pPos) (hNeg : pNeg ≤ 6 * Real.exp (-35))
    (hdp : pPos ≤ Real.exp (1 / 2) * pNeg + Real.exp (-1 / 6000000)) : False := by
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2_35 : (2 : ℝ) ^ 35 ≤ Real.exp 35 :=
    (pow_le_pow_left₀ (by norm_num) h2_le_e 35).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have hexp35 : Real.exp (-35) ≤ ((2 : ℝ) ^ 35)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) h2_35
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at hm
    linarith
  have hδ_le : Real.exp (-1 / 6000000) ≤ 6000000 / 6000001 := by
    have h1 := Real.add_one_le_exp (1 / 6000000 : ℝ)
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-1 / 6000000)).le
    rw [← Real.exp_add, show (1 / 6000000 : ℝ) + (-1 / 6000000) = 0 by ring,
      Real.exp_zero] at hm
    linarith
  have hprod : Real.exp (1 / 2) * pNeg ≤ 2 * (6 * ((2 : ℝ) ^ 35)⁻¹) := by
    have hpNeg' : pNeg ≤ 6 * ((2 : ℝ) ^ 35)⁻¹ := by linarith
    rcases le_or_gt 0 pNeg with hnn | hlt
    · exact mul_le_mul hexp_half hpNeg' hnn (by norm_num)
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hlt.le) (by positivity)
  linarith

private lemma boxFinalIter_one_one_eq_map_boxMeasure {Z : Type*}
    (clientObj : Fin 1 → Z → EuclideanSpace ℝ (Fin 1) → ℝ) (γ τ s : ℝ) (S : Fin 1 → Z) :
    dpClip21BoxFinalIterMeasure clientObj γ τ s 0 0 1 S =
      (dpClip21BoxMeasure 1 τ s (dpClip21BoxClip 1 τ (gradient (clientObj 0 (S 0)) 0))).map
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ -γ • z) := by
  set y₀ := dpClip21BoxClip 1 τ (gradient (clientObj 0 (S 0)) 0)
  ext E hE
  have hm_pre : Measurable (fun g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
      (dpClip21TranscriptPreState γ 0 0 1 g).1) :=
    (continuous_dpClip21TranscriptPreState γ 0 0 1).fst.measurable
  have hm_neg : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ -γ • z) := by fun_prop
  rw [dpClip21BoxFinalIterMeasure_def, Measure.map_apply hm_pre hE,
    Measure.map_apply hm_neg hE, dpClip21BoxTranscriptMeasure_def, dpClip21BoxMeasure_def,
    withDensity_apply _ (hm_pre hE), withDensity_apply _ (hm_neg hE)]
  let e1 : (Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1)) ≃ᵐ (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
    MeasurableEquiv.funUnique (Fin 1) (Fin 1 → EuclideanSpace ℝ (Fin 1))
  let e2 : (Fin 1 → EuclideanSpace ℝ (Fin 1)) ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 1))
  let e := e1.trans e2
  have hmp1 : MeasurePreserving e1 (dpClip21TranscriptRefMeasure 1 1 τ 1)
      (dpClip21RoundRefMeasure 1 1 τ) := by
    rw [dpClip21TranscriptRefMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique _ (Fin 1)
  have hmp2 : MeasurePreserving e2 (dpClip21RoundRefMeasure 1 1 τ) (dpClip21BoxRefMeasure 1 τ) := by
    rw [dpClip21RoundRefMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique _ (Fin 1)
  have hmp : MeasurePreserving e (dpClip21TranscriptRefMeasure 1 1 τ 1)
      (dpClip21BoxRefMeasure 1 τ) := hmp2.comp hmp1
  let Φ : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    Set.indicator ((fun z ↦ -γ • z) ⁻¹' E)
      (fun z ↦ ENNReal.ofReal (dpClip21BoxDensity 1 τ s y₀ z))
  have hEq : (∫⁻ g in (fun g ↦ (dpClip21TranscriptPreState γ 0 0 1 g).1) ⁻¹' E,
      ENNReal.ofReal (dpClip21TranscriptDensity clientObj γ τ s 0 0 S 1 g)
      ∂dpClip21TranscriptRefMeasure 1 1 τ 1) =
      ∫⁻ g, Φ (e g) ∂dpClip21TranscriptRefMeasure 1 1 τ 1 := by
    rw [← lintegral_indicator (hm_pre hE)]
    refine lintegral_congr fun g ↦ ?_
    have hstep : (dpClip21TranscriptPreState γ 0 0 1 g).1 = -γ • e g := by
      simp [e, e1, e2, dpClip21TranscriptStep_def]
    have hdens : dpClip21TranscriptDensity clientObj γ τ s 0 0 S 1 g =
        dpClip21BoxDensity 1 τ s y₀ (e g) := by
      simp [dpClip21TranscriptDensity_succ, dpClip21RoundDensity_def, y₀, e, e1, e2]
    dsimp only [Φ]
    by_cases hg : -γ • e g ∈ E
    · rw [Set.indicator_of_mem (show g ∈ (fun g ↦ (dpClip21TranscriptPreState γ 0 0 1 g).1) ⁻¹' E
        by simpa only [Set.mem_preimage, hstep] using hg),
        Set.indicator_of_mem (show e g ∈ (fun z ↦ -γ • z) ⁻¹' E
          by simpa only [Set.mem_preimage] using hg), hdens]
    · rw [Set.indicator_of_notMem
        (show g ∉ (fun g ↦ (dpClip21TranscriptPreState γ 0 0 1 g).1) ⁻¹' E
          by simpa only [Set.mem_preimage, hstep] using hg),
        Set.indicator_of_notMem (show e g ∉ (fun z ↦ -γ • z) ⁻¹' E
          by simpa only [Set.mem_preimage] using hg)]
  rw [hEq, hmp.lintegral_comp_emb e.measurableEmbedding Φ, lintegral_indicator (hm_neg hE)]

/-- Counterexample to Theorem L.1 even for the **bounded Gaussian mechanism**
(`dpClip21BoxFinalIterMeasure` and hence `dpClip21BoxTranscriptMeasure`): under **all** published
hypotheses of Theorem L.1 (including `τ ≥ 6 * ν ≥ 6 * σ` with `s = √(min(ν^2, σ^2))`),
even the bounded-Gaussian final-iterate law fails `(ε, δ)`-differential privacy because `τ ≥ 6 * σ`
caps `s ≤ τ / 6`, forcing `δ` into the invalid `δ > exp(-ε / 8)` composition regime. -/
theorem not_isDifferentiallyPrivate_dpClip21BoxFinalIter_small_sigma_cap :
    ∃ (n d K : ℕ) (γ τ ν σ α ε δ : ℝ)
      (clientObj : Fin n → Bool → EuclideanSpace ℝ (Fin d) → ℝ),
      0 < n ∧ 0 < d ∧ 0 < K ∧ 0 < γ ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < α ∧ α < 1 ∧
      τ ≥ 6 * ν ∧ 6 * ν ≥ 6 * σ ∧ 0 < σ ∧
      δ ≥ Real.exp (-(1 / (2 * (K : ℝ))) *
        (ε / max (dpClip21PrivacyP1 d τ α) (dpClip21PrivacyP2 τ α)) ^ 2) ∧
      min (ν ^ 2) (σ ^ 2) ≥ dpClip21SigmaMinSq τ α ε δ K ∧
      (∀ i b, TauCeti.HasLipschitzGrad 1 (clientObj i b) (gradient (clientObj i b))) ∧
      ¬ InformationTheory.IsDifferentiallyPrivate
        (dpClip21BoxFinalIterMeasure clientObj γ τ
          (Real.sqrt (min (ν ^ 2) (σ ^ 2))) 0 0 K) ε δ := by
  obtain ⟨⟨hε0, hε1⟩, ⟨hδ0, hδ1⟩, ⟨hα0, hα1⟩, ⟨hτν, hνσ, hσ0⟩, hδ_low, hσ_min⟩ :=
    counterexample_params_satisfy_published_hypotheses
  let clientObj : Fin 1 → Bool → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ b ↦
    shiftedQuadLoss (if b then (6 : ℝ) • ceUnit1 else (-6 : ℝ) • ceUnit1)
  refine ⟨1, 1, 1, 1, 6, 1, 1, 1 / 2, 1 / 2, Real.exp (-1 / 6000000), clientObj,
    by decide, by decide, by decide, by norm_num, hε0, hε1, hδ0, hδ1, hα0, hα1,
    hτν, hνσ, hσ0, hδ_low, hσ_min,
    fun _ _ ↦ hasLipschitzGrad_shiftedQuadLoss _, ?_⟩
  intro hdp
  have hs1 : Real.sqrt (min ((1 : ℝ) ^ 2) ((1 : ℝ) ^ 2)) = 1 := by norm_num
  rw [hs1] at hdp
  let S : Fin 1 → Bool := fun _ ↦ true
  let S' : Fin 1 → Bool := fun _ ↦ false
  have hadj : InformationTheory.AdjacentDatasets S S' := by
    rw [InformationTheory.adjacentDatasets_iff]
    exact ⟨0, fun j hj ↦ absurd (Subsingleton.elim j 0) hj⟩
  let E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < 0}
  have hEm : MeasurableSet E :=
    (isOpen_lt ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
  have hdp_pair := (InformationTheory.isDifferentiallyPrivate_iff _ _ _).1 hdp S S' hadj
  have hy_S : dpClip21BoxClip 1 6 (gradient (clientObj 0 (S 0)) 0) = (6 : ℝ) • ceUnit1 := by
    rw [dpClip21BoxClip_one_eq_clip (by norm_num)]
    simp only [clientObj, S, ↓reduceIte, gradient_shiftedQuadLoss, zero_add]
    exact clip_of_norm_le (by rw [norm_smul, norm_ceUnit1]; norm_num)
  have hy_S' : dpClip21BoxClip 1 6 (gradient (clientObj 0 (S' 0)) 0) = (-6 : ℝ) • ceUnit1 := by
    rw [dpClip21BoxClip_one_eq_clip (by norm_num)]
    simp only [clientObj, S', Bool.false_eq_true, ↓reduceIte, gradient_shiftedQuadLoss, zero_add]
    exact clip_of_norm_le (by rw [norm_smul, norm_ceUnit1]; norm_num)
  have hneg_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(1 : ℝ) • z) := by fun_prop
  have hpre : (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(1 : ℝ) • z) ⁻¹' E =
      {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0} := by
    ext z; simp [E]
  rw [boxFinalIter_one_one_eq_map_boxMeasure clientObj 1 6 1 S,
    boxFinalIter_one_one_eq_map_boxMeasure clientObj 1 6 1 S', hy_S, hy_S'] at hdp_pair
  have _ : IsProbabilityMeasure (dpClip21BoxMeasure 1 6 1 ((6 : ℝ) • ceUnit1)) :=
    isProbabilityMeasure_dpClip21BoxMeasure 1 (by norm_num) 1 _
  have _ : IsProbabilityMeasure (dpClip21BoxMeasure 1 6 1 ((-6 : ℝ) • ceUnit1)) :=
    isProbabilityMeasure_dpClip21BoxMeasure 1 (by norm_num) 1 _
  have _ : IsFiniteMeasure
      ((dpClip21BoxMeasure 1 6 1 ((6 : ℝ) • ceUnit1)).map fun z ↦ -(1 : ℝ) • z) :=
    Measure.isFiniteMeasure_map _ _
  have _ : IsFiniteMeasure
      ((dpClip21BoxMeasure 1 6 1 ((-6 : ℝ) • ceUnit1)).map fun z ↦ -(1 : ℝ) • z) :=
    Measure.isFiniteMeasure_map _ _
  have hineq := ((InformationTheory.approxIndistinguishableReal_iff _ _ _ _).1
    ((InformationTheory.isApproxIndistinguishable_iff_forall _ _ _ _).1 hdp_pair E hEm)).1
  rw [map_measureReal_apply hneg_meas hEm, map_measureReal_apply hneg_meas hEm, hpre] at hineq
  obtain ⟨hPos, hNeg⟩ := boxMeasure_one_six_tail_bounds
  exact not_approx_dp_from_tail_bounds hPos hNeg hineq

/-- Transcript corollary of `not_isDifferentiallyPrivate_dpClip21BoxFinalIter_small_sigma_cap`:
under **all** published hypotheses of Theorem L.1, `dpClip21BoxTranscriptMeasure` also
fails `(ε, δ)`-differential privacy. -/
theorem not_isDifferentiallyPrivate_dpClip21BoxTranscript_small_sigma_cap :
    ∃ (n d K : ℕ) (γ τ ν σ α ε δ : ℝ)
      (clientObj : Fin n → Bool → EuclideanSpace ℝ (Fin d) → ℝ),
      0 < n ∧ 0 < d ∧ 0 < K ∧ 0 < γ ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < α ∧ α < 1 ∧
      τ ≥ 6 * ν ∧ 6 * ν ≥ 6 * σ ∧ 0 < σ ∧
      δ ≥ Real.exp (-(1 / (2 * (K : ℝ))) *
        (ε / max (dpClip21PrivacyP1 d τ α) (dpClip21PrivacyP2 τ α)) ^ 2) ∧
      min (ν ^ 2) (σ ^ 2) ≥ dpClip21SigmaMinSq τ α ε δ K ∧
      (∀ i b, TauCeti.HasLipschitzGrad 1 (clientObj i b) (gradient (clientObj i b))) ∧
      ¬ InformationTheory.IsDifferentiallyPrivate
        (dpClip21BoxTranscriptMeasure clientObj γ τ
          (Real.sqrt (min (ν ^ 2) (σ ^ 2))) 0 0 K) ε δ := by
  obtain ⟨n, d, K, γ, τ, ν, σ, α, ε, δ, clientObj, hn, hd, hK, hγ, hε0, hε1, hδ0, hδ1,
    hα0, hα1, hτν, hνσ, hσ0, hδ_low, hσ_min, hsm, hnot_iter⟩ :=
    not_isDifferentiallyPrivate_dpClip21BoxFinalIter_small_sigma_cap
  refine ⟨n, d, K, γ, τ, ν, σ, α, ε, δ, clientObj, hn, hd, hK, hγ, hε0, hε1, hδ0, hδ1,
    hα0, hα1, hτν, hνσ, hσ0, hδ_low, hσ_min, hsm, fun hdp_tr ↦ hnot_iter ?_⟩
  rw [InformationTheory.isDifferentiallyPrivate_iff] at hdp_tr ⊢
  intro S S' hadj
  rw [dpClip21BoxFinalIterMeasure_def, dpClip21BoxFinalIterMeasure_def]
  exact (hdp_tr S S' hadj).map (continuous_dpClip21TranscriptPreState γ 0 0 K).fst.measurable

end DPClipPrivacyCounterexamples

/-! ### Repaired Theorem L.1 differential privacy guarantees and non-vacuity -/

section DPClipPrivacyRepaired

/-- In the valid advanced-composition regime `0 < ε < 1` and `0 < δ ≤ exp(-ε / 8)` with `0 < τ`,
`0 < α < 1`, and `0 < K`, the minimum variance threshold satisfies `6 * τ ^ 2 < σ_min^2(K)`
automatically. -/
theorem dpClip21SigmaMinSq_gt_six_mul_sq {τ α ε δ : ℝ} {K : ℕ} (hτ : 0 < τ)
    (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K) :
    6 * τ ^ 2 < dpClip21SigmaMinSq τ α ε δ K := by
  have hlog_ge : ε / 8 ≤ Real.log (1 / δ) := by
    have hinv : Real.exp (ε / 8) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      calc Real.exp (ε / 8) * δ ≤ Real.exp (ε / 8) * Real.exp (-ε / 8) :=
            mul_le_mul_of_nonneg_left hδ_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, show ε / 8 + -ε / 8 = 0 by ring, Real.exp_zero]
    exact (Real.log_exp (ε / 8)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hinv)
  have h1K : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  have h2K : ε / 4 ≤ 2 * (K : ℝ) * Real.log (1 / δ) := by nlinarith
  have hsqrt_ge : Real.sqrt ε / 2 ≤ Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) := by
    have hsq_eq : Real.sqrt (ε / 4) = Real.sqrt ε / 2 := by
      rw [Real.sqrt_div hε0.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    exact hsq_eq ▸ Real.sqrt_le_sqrt h2K
  have hsqrt_gt : ε < Real.sqrt ε := by
    have hlt1 : Real.sqrt ε < 1 := (Real.sqrt_lt_sqrt hε0.le hε1).trans_eq Real.sqrt_one
    have hsq := Real.sq_sqrt hε0.le
    nlinarith [Real.sqrt_pos.2 hε0]
  have hden_pos : 0 < (1 - α) * ε := mul_pos (sub_pos.2 hα1) hε0
  rw [dpClip21SigmaMinSq_def, lt_div_iff₀ hden_pos]
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have h1 : (1 - α) * ε < ε := by nlinarith
  nlinarith

/-- Corollary of `dpClip21SigmaMinSq_gt_six_mul_sq`: in the valid composition regime,
`(τ / 6) ^ 2 < σ_min^2(K)` (confirming that `σ_min^2(K)` strictly exceeds the paper's `(τ / 6)^2`
cap). -/
theorem dpClip21SigmaMinSq_gt_tau_div_six_sq {τ α ε δ : ℝ} {K : ℕ} (hτ : 0 < τ)
    (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K) :
    (τ / 6) ^ 2 < dpClip21SigmaMinSq τ α ε δ K := by
  have h6 := dpClip21SigmaMinSq_gt_six_mul_sq hτ hα0 hα1 hε0 hε1 hδ0 hδ_le hK
  nlinarith [sq_pos_of_pos hτ]

private lemma step_budget_valid_of_sigmaMin {d K : ℕ} {τ s α ε δ : ℝ}
    (hs : 0 < s) (hα1 : α < 1) (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K)
    (hs_min : dpClip21SigmaMinSq τ α ε δ K ≤ s ^ 2)
    (hlog_D : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) ≤
      α * ε / (2 * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)))) :
    let ε' := ε / (2 * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)))
    δ < 1 ∧
      Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) + 6 * τ ^ 2 / s ^ 2 ≤ ε' ∧
      (K : ℝ) * ε' ^ 2 / 2 + ε' * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) ≤ ε := by
  have hδ1 : δ < 1 := hδ_le.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  have hlog_ge : ε / 8 ≤ Real.log (1 / δ) := by
    have hinv : Real.exp (ε / 8) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      calc Real.exp (ε / 8) * δ ≤ Real.exp (ε / 8) * Real.exp (-ε / 8) :=
            mul_le_mul_of_nonneg_left hδ_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, show ε / 8 + -ε / 8 = 0 by ring, Real.exp_zero]
    exact (Real.log_exp (ε / 8)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hinv)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  set S := Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ))
  intro ε'
  have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS_sq : S ^ 2 = 2 * (K : ℝ) * Real.log (1 / δ) := Real.sq_sqrt (by positivity)
  have h6_le : 6 * τ ^ 2 / s ^ 2 ≤ (1 - α) * ε' := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    have hden_pos : 0 < (1 - α) * ε := mul_pos (sub_pos.2 hα1) hε0
    rw [dpClip21SigmaMinSq_def] at hs_min
    have hmul : 12 * τ ^ 2 * S ≤ s ^ 2 * ((1 - α) * ε) := (div_le_iff₀ hden_pos).1 hs_min
    rw [div_le_iff₀ hs2]
    dsimp only [ε']
    rw [show (1 - α) * (ε / (2 * S)) * s ^ 2 = (s ^ 2 * ((1 - α) * ε)) / (2 * S) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  have hstep : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε' := by
    have hα_eq : α * ε / (2 * S) + (1 - α) * ε' = ε' := by dsimp only [ε']; ring
    linarith
  have hcomp : (K : ℝ) * ε' ^ 2 / 2 + ε' * S ≤ ε := by
    have h2 : ε' * S = ε / 2 := by dsimp only [ε']; field_simp [hS_pos.ne']
    have h1 : (K : ℝ) * ε' ^ 2 / 2 ≤ ε / 2 := by
      dsimp only [ε']
      rw [div_pow, mul_pow, hS_sq]
      rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      calc (K : ℝ) * ε ^ 2 * 2
          = 16 * (K : ℝ) * ε * (ε / 8) := by ring
        _ ≤ 16 * (K : ℝ) * ε * Real.log (1 / δ) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
        _ = ε * (2 ^ 2 * (2 * (K : ℝ) * Real.log (1 / δ)) * 2) := by ring
    linarith
  exact ⟨hδ1, hstep, hcomp⟩

/-- Repaired Theorem L.1 (transcript form, Eq. (86)): for
`0 < τ`, `0 < ε`, `0 < δ ≤ exp(-ε / 8)`, `0 < α < 1`, `0 < K`, `0 < s`,
`s ^ 2 ≥ dpClip21SigmaMinSq τ α ε δ K`, and
`log ΔC(s, c⋆) ≤ α * ε / (2 * √(2 * K * log (1 / δ)))`, the `K`-round adaptive transcript law
`dpClip21BoxTranscriptMeasure` is `(ε, δ)`-differentially private. -/
theorem isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ s α ε δ : ℝ} {K : ℕ}
    (hτ : 0 < τ) (hs : 0 < s) (hα1 : α < 1) (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d))
    (hs_min : dpClip21SigmaMinSq τ α ε δ K ≤ s ^ 2)
    (hlog_D : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) ≤
      α * ε / (2 * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)))) :
    InformationTheory.IsDifferentiallyPrivate
      (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K) ε δ := by
  obtain ⟨hδ1, hstep, hcomp⟩ :=
    step_budget_valid_of_sigmaMin hs hα1 hε0 hδ0 hδ_le hK hs_min hlog_D
  exact isDifferentiallyPrivate_dpClip21BoxTranscript_of_step clientObj γ hτ hs hε0.le hδ0 hδ1
    x₀ vInit K hstep hcomp

/-- Repaired Theorem L.1 (final-iterate form): under the hypotheses of
`isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin`, the final iterate law
`dpClip21BoxFinalIterMeasure` is `(ε, δ)`-differentially private. -/
theorem isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ s α ε δ : ℝ} {K : ℕ}
    (hτ : 0 < τ) (hs : 0 < s) (hα1 : α < 1) (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d))
    (hs_min : dpClip21SigmaMinSq τ α ε δ K ≤ s ^ 2)
    (hlog_D : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) ≤
      α * ε / (2 * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)))) :
    InformationTheory.IsDifferentiallyPrivate
      (dpClip21BoxFinalIterMeasure clientObj γ τ s x₀ vInit K) ε δ := by
  obtain ⟨hδ1, hstep, hcomp⟩ :=
    step_budget_valid_of_sigmaMin hs hα1 hε0 hδ0 hδ_le hK hs_min hlog_D
  exact isDifferentiallyPrivate_dpClip21BoxFinalIter_of_step clientObj γ hτ hs hε0.le hδ0 hδ1
    x₀ vInit K hstep hcomp

private lemma log_deltaC_le_of_P1_lower_bound {d : ℕ} (hd : 0 < d) {τ s α ε δ : ℝ} {K : ℕ}
    (hτ : 0 < τ) (hs : 0 < s) (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K)
    (hs_min : dpClip21SigmaMinSq τ α ε δ K ≤ s ^ 2)
    (hδ_P1 : Real.exp (-(1 / (2 * (K : ℝ))) * (ε / dpClip21PrivacyP1 d τ α) ^ 2) ≤ δ) :
    Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) ≤
      α * ε / (2 * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ))) := by
  have hs_gt_sq : (τ / 6) ^ 2 < s ^ 2 :=
    (dpClip21SigmaMinSq_gt_tau_div_six_sq hτ hα0 hα1 hε0 hε1 hδ0 hδ_le hK).trans_le hs_min
  have hs_gt : τ / 6 ≤ s := by nlinarith [hτ, hs]
  have hanti := log_dpClip21BoxDeltaC_anti_scale d hτ (by positivity) hs_gt
  set L₆ := Real.log (dpClip21BoxDeltaC d τ (τ / 6) (dpClip21BoxOptShift d τ))
  have hP1_pos : 0 < dpClip21PrivacyP1 d τ α := dpClip21PrivacyP1_pos hd hτ hα0
  have hδ1 : δ < 1 := hδ_le.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).2 hδ1)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hlog_le : Real.log (1 / δ) ≤
      (1 / (2 * (K : ℝ))) * (ε / dpClip21PrivacyP1 d τ α) ^ 2 := by
    have hl := Real.log_le_log (Real.exp_pos _) hδ_P1
    rw [Real.log_exp] at hl
    rw [one_div, Real.log_inv]
    linarith
  have h2K_le : 2 * (K : ℝ) * Real.log (1 / δ) ≤ (ε / dpClip21PrivacyP1 d τ α) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 * (K : ℝ))
    rwa [show 2 * (K : ℝ) * ((1 / (2 * (K : ℝ))) * (ε / dpClip21PrivacyP1 d τ α) ^ 2) =
      (ε / dpClip21PrivacyP1 d τ α) ^ 2 by field_simp [hK_pos.ne']] at hm
  have hS_le : Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) ≤ ε / dpClip21PrivacyP1 d τ α :=
    (Real.sqrt_le_sqrt h2K_le).trans_eq (Real.sqrt_sq (by positivity))
  have hL₆_le : L₆ ≤ α * ε / (2 * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ))) := by
    set S := Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ))
    have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have hm := (le_div_iff₀ hP1_pos).1 hS_le
    rw [dpClip21PrivacyP1_def] at hm
    have hm2 : S * (2 * L₆) ≤ α * ε := by
      have := mul_le_mul_of_nonneg_right hm hα0.le
      rwa [show S * (2 * L₆ / α) * α = S * (2 * L₆) by field_simp [hα0.ne'], mul_comm ε α] at this
    linarith
  exact hanti.trans hL₆_le

/-- Repaired Theorem L.1 in terms of `P₁` (transcript form): once the conflicting
`τ ≥ 6 * ν ≥ 6 * σ` cap and `P₂` are removed and `δ ≤ exp(-ε / 8)` is imposed, `s > τ / 6` holds
automatically and `dpClip21BoxDeltaC_anti_scale` yields `(ε, δ)`-DP whenever `0 < d` and
`δ ≥ exp(-(1 / (2 * K)) * (ε / dpClip21PrivacyP1 d τ α) ^ 2)`. -/
theorem isDifferentiallyPrivate_dpClip21BoxTranscript_of_P1 {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ s α ε δ : ℝ} {K : ℕ}
    (hd : 0 < d) (hτ : 0 < τ) (hs : 0 < s) (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d))
    (hs_min : dpClip21SigmaMinSq τ α ε δ K ≤ s ^ 2)
    (hδ_P1 : Real.exp (-(1 / (2 * (K : ℝ))) * (ε / dpClip21PrivacyP1 d τ α) ^ 2) ≤ δ) :
    InformationTheory.IsDifferentiallyPrivate
      (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K) ε δ :=
  isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin clientObj γ hτ hs hα1 hε0 hδ0 hδ_le hK
    x₀ vInit hs_min
    (log_deltaC_le_of_P1_lower_bound hd hτ hs hα0 hα1 hε0 hε1 hδ0 hδ_le hK hs_min hδ_P1)

/-- Repaired Theorem L.1 in terms of `P₁` (final-iterate form). -/
theorem isDifferentiallyPrivate_dpClip21BoxFinalIter_of_P1 {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ s α ε δ : ℝ} {K : ℕ}
    (hd : 0 < d) (hτ : 0 < τ) (hs : 0 < s) (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d))
    (hs_min : dpClip21SigmaMinSq τ α ε δ K ≤ s ^ 2)
    (hδ_P1 : Real.exp (-(1 / (2 * (K : ℝ))) * (ε / dpClip21PrivacyP1 d τ α) ^ 2) ≤ δ) :
    InformationTheory.IsDifferentiallyPrivate
      (dpClip21BoxFinalIterMeasure clientObj γ τ s x₀ vInit K) ε δ :=
  isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin clientObj γ hτ hs hα1 hε0 hδ0 hδ_le hK
    x₀ vInit hs_min
    (log_deltaC_le_of_P1_lower_bound hd hτ hs hα0 hα1 hε0 hε1 hδ0 hδ_le hK hs_min hδ_P1)

private lemma log_deltaC_le_of_one_third_le_alpha {d : ℕ} (hd : 0 < d) {τ s α ε δ : ℝ} {K : ℕ}
    (hτ : 0 < τ) (hs : 0 < s) (hα_low : 1 / 3 ≤ α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K)
    (hs_min : dpClip21SigmaMinSq τ α ε δ K ≤ s ^ 2) :
    Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) ≤
      α * ε / (2 * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ))) := by
  have hlogD : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) ≤ 3 * τ ^ 2 / s ^ 2 :=
    (log_dpClip21BoxDeltaC_optShift_le_min hd hτ hs).trans (min_le_right _ _)
  have hδ1 : δ < 1 := hδ_le.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).2 hδ1)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  set S := Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ))
  have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hden_pos : 0 < (1 - α) * ε := mul_pos (sub_pos.2 hα1) hε0
  rw [dpClip21SigmaMinSq_def] at hs_min
  have hmul : 12 * τ ^ 2 * S ≤ s ^ 2 * ((1 - α) * ε) := (div_le_iff₀ hden_pos).1 hs_min
  have h3_le : 3 * τ ^ 2 / s ^ 2 ≤ α * ε / (2 * S) := by
    rw [div_le_div_iff₀ hs2 (by positivity)]
    have hα_cmp : (1 - α) * ε ≤ 2 * α * ε := by nlinarith
    calc 3 * τ ^ 2 * (2 * S) = (12 * τ ^ 2 * S) / 2 := by ring
      _ ≤ (s ^ 2 * ((1 - α) * ε)) / 2 := by linarith
      _ ≤ (s ^ 2 * (2 * α * ε)) / 2 := by nlinarith
      _ = α * ε * s ^ 2 := by ring
  exact hlogD.trans h3_le

/-- Dimension-free repaired Theorem L.1 (transcript form): for any `1 / 3 ≤ α < 1`
(such as `α = 1 / 2`), `0 < d`, `0 < τ`, `0 < ε`, `0 < δ ≤ exp(-ε / 8)`, `0 < K`, `0 < s`, and
`s ^ 2 ≥ dpClip21SigmaMinSq τ α ε δ K`, `dpClip21BoxTranscriptMeasure` is `(ε, δ)`-differentially
private **with no lower bound on `δ` and no dimension constraint**. -/
theorem isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin_unconditional {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ s α ε δ : ℝ} {K : ℕ}
    (hd : 0 < d) (hτ : 0 < τ) (hs : 0 < s) (hα_low : 1 / 3 ≤ α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d))
    (hs_min : dpClip21SigmaMinSq τ α ε δ K ≤ s ^ 2) :
    InformationTheory.IsDifferentiallyPrivate
      (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K) ε δ :=
  isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin clientObj γ hτ hs hα1 hε0 hδ0 hδ_le hK
    x₀ vInit hs_min
    (log_deltaC_le_of_one_third_le_alpha hd hτ hs hα_low hα1 hε0 hδ0 hδ_le hK hs_min)

/-- Dimension-free repaired Theorem L.1 (final-iterate form): for any `1 / 3 ≤ α < 1`,
`0 < d`, `0 < τ`, `0 < ε`, `0 < δ ≤ exp(-ε / 8)`, `0 < K`, `0 < s`, and
`s ^ 2 ≥ dpClip21SigmaMinSq τ α ε δ K`, `dpClip21BoxFinalIterMeasure` is `(ε, δ)`-differentially
private with no lower bound on `δ`. -/
theorem isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin_unconditional {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ s α ε δ : ℝ} {K : ℕ}
    (hd : 0 < d) (hτ : 0 < τ) (hs : 0 < s) (hα_low : 1 / 3 ≤ α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d))
    (hs_min : dpClip21SigmaMinSq τ α ε δ K ≤ s ^ 2) :
    InformationTheory.IsDifferentiallyPrivate
      (dpClip21BoxFinalIterMeasure clientObj γ τ s x₀ vInit K) ε δ :=
  isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin clientObj γ hτ hs hα1 hε0 hδ0 hδ_le hK
    x₀ vInit hs_min
    (log_deltaC_le_of_one_third_le_alpha hd hτ hs hα_low hα1 hε0 hδ0 hδ_le hK hs_min)

/-- Non-vacuity witness for the repaired differential privacy guarantees on `EuclideanSpace ℝ`:
concrete `n = 2` workers, dimension `d = 2`, `K = 2` rounds, smooth strongly convex client losses
parameterized by `Z = EuclideanSpace ℝ (Fin 2)`, distinct adjacent datasets `S ≠ S'`, and explicit
parameters `(τ = 2, α = 1 / 2, ε = 1 / 2, δ = 10⁻⁵)` jointly satisfying all hypotheses of both
transcript and final-iterate `(ε, δ)`-DP theorems, plus non-vacuity of the `P₁` lower-bound
regime. -/
theorem dpClip21_privacy_nonvacuity_witness :
    (∃ (clientObj : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (S S' : Fin 2 → EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      (∀ i z, TauCeti.HasLipschitzGrad 1 (clientObj i z) (gradient (clientObj i z))) ∧
      S ≠ S' ∧ InformationTheory.AdjacentDatasets S S' ∧
      0 < s ∧ dpClip21SigmaMinSq 2 (1 / 2) (1 / 2) (1 / 100000) 2 ≤ s ^ 2 ∧
      InformationTheory.IsDifferentiallyPrivate
        (dpClip21BoxTranscriptMeasure clientObj (1 / 8) 2 s 0 0 2) (1 / 2) (1 / 100000) ∧
      InformationTheory.IsDifferentiallyPrivate
        (dpClip21BoxFinalIterMeasure clientObj (1 / 8) 2 s 0 0 2) (1 / 2) (1 / 100000)) ∧
    (∃ (clientObj1 : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
        (s1 δ1 : ℝ),
      0 < δ1 ∧ δ1 ≤ Real.exp (-(9 / 10 : ℝ) / 8) ∧
      Real.exp (-(1 / (2 * ((1 : ℕ) : ℝ))) *
        ((9 / 10 : ℝ) / dpClip21PrivacyP1 1 2 (19 / 20)) ^ 2) ≤ δ1 ∧
      InformationTheory.IsDifferentiallyPrivate
        (dpClip21BoxFinalIterMeasure clientObj1 (1 / 8) 2 s1 0 0 1) (9 / 10) δ1) := by
  refine ⟨?_, ?_⟩
  · let clientObj : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ z ↦ shiftedQuadLoss (-z)
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let S : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let S' : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then e0 else 0
    have hne : S ≠ S' := fun h ↦ by
      have h0 : (S 0) 0 = (S' 0) 0 := congrArg (fun T ↦ (T 0) 0) h
      simp [S, S', e0] at h0
    have hadj : InformationTheory.AdjacentDatasets S S' := by
      rw [InformationTheory.adjacentDatasets_iff]
      exact ⟨0, fun j hj ↦ by simp [S, S', hj]⟩
    have hδ_le : (1 / 100000 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) / 8) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) / 8)]
    let s := Real.sqrt (dpClip21SigmaMinSq 2 (1 / 2) (1 / 2) (1 / 100000) 2)
    have hs_pos : 0 < s := Real.sqrt_pos.2 (dpClip21SigmaMinSq_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide))
    have hs_sq : dpClip21SigmaMinSq 2 (1 / 2) (1 / 2) (1 / 100000) 2 ≤ s ^ 2 :=
      (Real.sq_sqrt (dpClip21SigmaMinSq_nonneg 2 (by norm_num) (by norm_num) _ 2)).ge
    refine ⟨clientObj, S, S', s, fun _ _ ↦ hasLipschitzGrad_shiftedQuadLoss _, hne, hadj,
      hs_pos, hs_sq,
      isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin_unconditional clientObj (1 / 8)
        (by decide) (by norm_num) hs_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hδ_le (by decide) 0 0 hs_sq,
      isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin_unconditional clientObj (1 / 8)
        (by decide) (by norm_num) hs_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hδ_le (by decide) 0 0 hs_sq⟩
  · let clientObj1 : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ z ↦ shiftedQuadLoss (-z)
    let δ1 : ℝ := Real.exp (-(9 / 10 : ℝ) / 8)
    let s1 : ℝ := Real.sqrt (dpClip21SigmaMinSq 2 (19 / 20) (9 / 10) δ1 1)
    have hδ1_pos : 0 < δ1 := Real.exp_pos _
    have hδ1_lt1 : δ1 < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have hs1_pos : 0 < s1 := Real.sqrt_pos.2 (dpClip21SigmaMinSq_pos (by norm_num) (by norm_num)
      (by norm_num) hδ1_pos hδ1_lt1 (by decide))
    have hs1_sq : dpClip21SigmaMinSq 2 (19 / 20) (9 / 10) δ1 1 ≤ s1 ^ 2 :=
      (Real.sq_sqrt (dpClip21SigmaMinSq_nonneg 2 (by norm_num) (by norm_num) _ 1)).ge
    have hlog2_le : Real.log 2 ≤ 3 / 4 := by
      have h32 : (35 / 32 : ℝ) ≤ Real.exp (3 / 32) := by
        linarith [Real.add_one_le_exp (3 / 32 : ℝ)]
      have hpow : (2 : ℝ) ≤ Real.exp (3 / 4) :=
        le_trans (by norm_num : (2 : ℝ) ≤ (35 / 32) ^ 8)
          ((pow_le_pow_left₀ (by norm_num) h32 8).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
      exact (Real.log_le_log (by norm_num) hpow).trans_eq (Real.log_exp _)
    have hP1_le : dpClip21PrivacyP1 1 2 (19 / 20) ≤ 30 / 19 := by
      rw [dpClip21PrivacyP1_def]
      have hlogD := (log_dpClip21BoxDeltaC_optShift_le_min (by decide : 0 < 1)
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2 / 6)).trans (min_le_left _ _)
      linarith
    have hP1_nn : 0 ≤ dpClip21PrivacyP1 1 2 (19 / 20) := by
      rw [dpClip21PrivacyP1_def]
      exact div_nonneg (mul_nonneg zero_le_two
        (Real.log_nonneg (one_le_dpClip21BoxDeltaC_optShift 1 (by norm_num) (2 / 6))))
        (by norm_num)
    have hP1_bound : Real.exp (-(1 / (2 * ((1 : ℕ) : ℝ))) *
        ((9 / 10 : ℝ) / dpClip21PrivacyP1 1 2 (19 / 20)) ^ 2) ≤ δ1 := by
      rcases eq_or_lt_of_le hP1_nn with h0 | hpos
      · exfalso
        have hI_lt : dpClip21CoordIntegral 2 (2 / 6) (-2) < dpClip21CoordIntegral 2 (2 / 6) 0 := by
          have hrat := coordIntegral_ratio_eq_std (by norm_num : (0 : ℝ) < 2)
            (by norm_num : (0 : ℝ) < 2 / 6)
          have hgt1 : 1 < (∫ x in (0 : ℝ)..(2 / (2 / 6)), Real.exp (-x ^ 2)) /
              (∫ x in (0 : ℝ)..(2 / (2 / 6)), Real.exp (-4 * x ^ 2)) := by
            set A := ∫ x in (0 : ℝ)..6, Real.exp (-x ^ 2)
            set B := ∫ x in (0 : ℝ)..6, Real.exp (-4 * x ^ 2)
            rw [show (2 : ℝ) / (2 / 6) = 6 by norm_num]
            have hB_pos : 0 < B := by
              have hc : ∫ _x in (0 : ℝ)..6, Real.exp (-144) ≤ B :=
                intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
                  ((by fun_prop : Continuous fun x : ℝ ↦
                    Real.exp (-4 * x ^ 2)).intervalIntegrable 0 6)
                  fun x hx ↦ Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hx.1 hx.2 2])
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hc
              exact lt_of_lt_of_le (by positivity) hc
            rw [one_lt_div hB_pos]
            have hf1 : ∀ a b, IntervalIntegrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume a b :=
              fun a b ↦
                (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2)).intervalIntegrable a b
            have hf4 : ∀ a b, IntervalIntegrable (fun x : ℝ ↦ Real.exp (-4 * x ^ 2)) volume a b :=
              fun a b ↦
                (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-4 * x ^ 2)).intervalIntegrable a b
            have hAs : A = (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2)) +
                ∫ x in (1 : ℝ)..6, Real.exp (-x ^ 2) :=
              (intervalIntegral.integral_add_adjacent_intervals (hf1 0 1) (hf1 1 6)).symm
            have hBs : B = (∫ x in (0 : ℝ)..1, Real.exp (-4 * x ^ 2)) +
                ∫ x in (1 : ℝ)..6, Real.exp (-4 * x ^ 2) :=
              (intervalIntegral.integral_add_adjacent_intervals (hf4 0 1) (hf4 1 6)).symm
            have hm0 : (∫ x in (0 : ℝ)..1, Real.exp (-4 * x ^ 2)) ≤
                ∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2) :=
              intervalIntegral.integral_mono_on (by norm_num) (hf4 0 1) (hf1 0 1)
                fun x _ ↦ Real.exp_le_exp.2 (by nlinarith [sq_nonneg x])
            have hm1 : Real.exp 3 * (∫ x in (1 : ℝ)..6, Real.exp (-4 * x ^ 2)) ≤
                ∫ x in (1 : ℝ)..6, Real.exp (-x ^ 2) := by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_mono_on (by norm_num)
                ((by fun_prop : Continuous fun x : ℝ ↦
                  Real.exp 3 * Real.exp (-4 * x ^ 2)).intervalIntegrable 1 6) (hf1 1 6)
                fun x hx ↦ by
                  rw [← Real.exp_add]
                  exact Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ (by norm_num) hx.1 2])
            have hb1_pos : 0 < ∫ x in (1 : ℝ)..6, Real.exp (-4 * x ^ 2) := by
              have hc : ∫ _x in (1 : ℝ)..6, Real.exp (-144) ≤
                  ∫ x in (1 : ℝ)..6, Real.exp (-4 * x ^ 2) :=
                intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hf4 1 6)
                  fun x hx ↦ Real.exp_le_exp.2
                    (by nlinarith [pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2])
              rw [intervalIntegral.integral_const, smul_eq_mul] at hc
              exact lt_of_lt_of_le (by positivity) hc
            have he3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
            nlinarith
          rw [← hrat] at hgt1
          exact (one_lt_div (dpClip21CoordIntegral_pos (by norm_num) (2 / 6) (-2))).1 hgt1
        have hD_gt1 : 1 < dpClip21BoxDeltaC 1 2 (2 / 6) (dpClip21BoxOptShift 1 2) := by
          rw [dpClip21BoxDeltaC_optShift_eq_pow 1 (by norm_num) (2 / 6), pow_one,
            dpClip21BoxRadius_one]
          exact (one_lt_div (dpClip21CoordIntegral_pos (by norm_num) (2 / 6) (-2))).2 hI_lt
        have hlog_pos := Real.log_pos hD_gt1
        rw [dpClip21PrivacyP1_def] at h0
        have : 0 < 2 * Real.log (dpClip21BoxDeltaC 1 2 (2 / 6) (dpClip21BoxOptShift 1 2)) /
            (19 / 20) := by positivity
        linarith
      · have hdiv_ge : (9 / 10 : ℝ) / (30 / 19) ≤
            (9 / 10 : ℝ) / dpClip21PrivacyP1 1 2 (19 / 20) :=
          div_le_div_of_nonneg_left (by norm_num) hpos hP1_le
        have hsq_ge : ((9 / 10 : ℝ) / (30 / 19)) ^ 2 ≤
            ((9 / 10 : ℝ) / dpClip21PrivacyP1 1 2 (19 / 20)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hdiv_ge 2
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith
    refine ⟨clientObj1, s1, δ1, hδ1_pos, le_rfl, hP1_bound,
      isDifferentiallyPrivate_dpClip21BoxFinalIter_of_P1 clientObj1 (1 / 8) (by decide)
        (by norm_num) hs1_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ1_pos
        le_rfl (by decide) 0 0 hs1_sq hP1_bound⟩

end DPClipPrivacyRepaired

end Papers.arxiv_2305_18929

end
