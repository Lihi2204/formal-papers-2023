module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.SmallAFourierBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Small-`a` Four-Point and Six-Point Interpolant Bounds (`0 < a ≤ π²`)

Formalizes the smoothness and partial-derivative APIs for the small-`a` rescaled factors and
interpolants together with the four-point and six-point parameter estimates from Appendix C.2 and
Appendix C.3 (`0 < a ≤ π²`, equivalently `d := π² / a ≥ 1`) of Hardin and Tenpas, *Universally
Optimal Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean
axioms. Re-exports the Fourier truncation toolkit from `SmallAFourierBounds`.

## Main declarations

* `Papers.arxiv_2307_15822.contDiff_f1Small`, `Papers.arxiv_2307_15822.contDiff_f2Small`,
  `Papers.arxiv_2307_15822.f1Small_pos`, `Papers.arxiv_2307_15822.f2Small_pos`,
  `Papers.arxiv_2307_15822.iteratedDeriv_f1Small_pos`,
  `Papers.arxiv_2307_15822.iteratedDeriv_f2Small_pos`,
  `Papers.arxiv_2307_15822.deriv_f1Small_pos`, `Papers.arxiv_2307_15822.deriv_f2Small_pos`:
  smoothness and strict absolute monotonicity of `f1Small` and `f2Small` on `[-1, 1]`.
* `Papers.arxiv_2307_15822.deriv_potA2Small_fst`,
  `Papers.arxiv_2307_15822.deriv_potA2Small_snd`,
  `Papers.arxiv_2307_15822.mixed_deriv_potA2Small`,
  `Papers.arxiv_2307_15822.third_deriv_potA2Small_fst_snd_sq`,
  `Papers.arxiv_2307_15822.evenpartials_potA2Small`,
  `Papers.arxiv_2307_15822.deriv_g6Small_fst`, `Papers.arxiv_2307_15822.deriv_g6Small_snd`,
  `Papers.arxiv_2307_15822.deriv_phiSmall`,
  `Papers.arxiv_2307_15822.iteratedDeriv_two_phiSmall`,
  `Papers.arxiv_2307_15822.iteratedDeriv_three_phiSmall`: partial and iterated derivative
  identities for `potA2Small`, `g6Small`, and `phiSmall`.
* `Papers.arxiv_2307_15822.third_order_partial_small_a`,
  `Papers.arxiv_2307_15822.inequality_string_small_a`,
  `Papers.arxiv_2307_15822.inequality_string_printed_rhs_false_at_pi_sq`: Appendix C.2
  four-point third-order partial positivity, boundary inequality string, and errata verification
  at `a = π²`.
* `Papers.arxiv_2307_15822.necConds_small_a`,
  `Papers.arxiv_2307_15822.phithirdderiv_strong_small_a`,
  `Papers.arxiv_2307_15822.phithirdderiv_small_a`,
  `Papers.arxiv_2307_15822.ABCLemma_small_a`: Appendix C.3 six-point boundary derivative
  conditions, third-derivative sign on `phiSmall`, and quadratic Taylor discriminant inequality
  for `0 < a ≤ π²`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 3.3 (Corollary `\label{evenpartials}`, lines 879–886): `evenpartials_potA2Small`.
* Section 4.1 and Appendix C.2 (Lemmas `\label{3rdorderpartial}` and `\label{inequalitystring}`
  for `0 < a ≤ π²`, lines 1213–1250 and 2201–2303): `third_order_partial_small_a`,
  `inequality_string_small_a`.
* Section 5.2–5.3 and Appendix C.3 (Lemmas `\label{necConds}`, and
  `\label{ABCLemma}` for `0 < a ≤ π²`, lines 1535–1544, 1660–1680, and 2307–2425):
  `necConds_small_a`, `phithirdderiv_strong_small_a`, `phithirdderiv_small_a`,
  `ABCLemma_small_a`.

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`):
* Line 1248 of Lemma `\label{inequalitystring}` and line 2235 print
  `\partial^2(\tilde{F} - \tilde{g}) / (\partial t_1 \partial t_2)(-1, 1/2)` on the right-hand
  side where `\partial^2 \tilde{F} / (\partial t_1 \partial t_2)(-1, 1/2)` is proved in lines
  2246–2252 and used in line 1275; `inequality_string_printed_rhs_false_at_pi_sq` verifies that
  subtracting `b_1 = 2 \partial_1 \tilde{F}(-1, 1/2)` reverses the inequality at `a = π²`.
* Line 2370 writes `\tilde{f}_1'(1)\tilde{f}_2'(1/2)` in the expansion of `B = \phi'(-1/2)` where
  `a_{0,2} - \tilde{f}_1'(1)\tilde{f}_2'(-1/2)` holds (matching lines 2369 and 2402).
* Lines 2385–2388 and 2407 label `A_l` as a lower bound for `2A` rather than `A`; `A_l` bounds
  `A = \phi(-1/2)` directly from below across all `0 < a ≤ π²`, establishing `B^2 - 2 A C < 0` in
  `ABCLemma_small_a`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

open Filter Real Set Topology
open scoped ContDiff

/-! ### 1. Smoothness, Positivity, and Partial-Derivative APIs (`0 < a`) -/

/-- Smoothness (`C^⊤`) of `f1Small a` for `0 < a`. -/
theorem contDiff_f1Small {a : ℝ} (ha : 0 < a) : ContDiff ℝ ⊤ (f1Small a) := by
  rw [funext (f1Small_def a)]
  exact contDiff_thetaTilde (div_pos Real.pi_pos ha)

/-- Smoothness (`C^⊤`) of `f2Small a` for `0 < a`. -/
theorem contDiff_f2Small {a : ℝ} (ha : 0 < a) : ContDiff ℝ ⊤ (f2Small a) := by
  rw [funext (f2Small_def a)]
  exact contDiff_thetaTilde (div_pos Real.pi_pos (by positivity))

/-- Strict positivity of `f1Small a` on `[-1, ∞)` for `0 < a`. -/
theorem f1Small_pos {a : ℝ} (ha : 0 < a) {t₁ : ℝ} (ht₁ : -1 ≤ t₁) : 0 < f1Small a t₁ := by
  rw [f1Small_def]
  exact thetaTilde_pos (div_pos Real.pi_pos ha) ht₁

/-- Strict positivity of `f2Small a` on `[-1, ∞)` for `0 < a`. -/
theorem f2Small_pos {a : ℝ} (ha : 0 < a) {t₂ : ℝ} (ht₂ : -1 ≤ t₂) : 0 < f2Small a t₂ := by
  rw [f2Small_def]
  exact thetaTilde_pos (div_pos Real.pi_pos (by positivity)) ht₂

/-- Strict positivity of every iterated derivative of `f1Small a` on `[-1, 1]` for `0 < a`. -/
theorem iteratedDeriv_f1Small_pos {a : ℝ} (ha : 0 < a) (n : ℕ) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) : 0 < iteratedDeriv n (f1Small a) t₁ := by
  rw [funext (f1Small_def a)]
  exact iteratedDeriv_thetaTilde_pos (div_pos Real.pi_pos ha) n ht₁

/-- Strict positivity of every iterated derivative of `f2Small a` on `[-1, 1]` for `0 < a`. -/
theorem iteratedDeriv_f2Small_pos {a : ℝ} (ha : 0 < a) (n : ℕ) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) : 0 < iteratedDeriv n (f2Small a) t₂ := by
  rw [funext (f2Small_def a)]
  exact iteratedDeriv_thetaTilde_pos (div_pos Real.pi_pos (by positivity)) n ht₂

/-- Strict positivity of `deriv (f1Small a)` on `[-1, 1]` for `0 < a`. -/
theorem deriv_f1Small_pos {a : ℝ} (ha : 0 < a) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) :
    0 < deriv (f1Small a) t₁ := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_f1Small_pos ha 1 ht₁

/-- Strict positivity of `deriv (f2Small a)` on `[-1, 1]` for `0 < a`. -/
theorem deriv_f2Small_pos {a : ℝ} (ha : 0 < a) {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    0 < deriv (f2Small a) t₂ := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_f2Small_pos ha 1 ht₂

private lemma differentiable_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_iterate]
  exact ((hf.of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)).iterate_deriv n).differentiable (by simp)

private lemma iteratedDeriv_comp_neg {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s ↦ f (-s)) t = (-1 : ℝ) ^ n * iteratedDeriv n f (-t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
    have hd := ((differentiable_iteratedDeriv hf n (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).const_mul ((-1 : ℝ) ^ n)
    exact hd.congr_deriv (by rw [pow_succ]; ring) |>.deriv

private lemma iteratedDeriv_linear_comb_neg {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (c₁ c₂ : ℝ)
    (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s ↦ c₁ * f s + c₂ * f (-s)) t =
      c₁ * iteratedDeriv n f t + (-1 : ℝ) ^ n * c₂ * iteratedDeriv n f (-t) := by
  have h1 : ContDiffAt ℝ n (fun s ↦ c₁ * f s) t :=
    (contDiff_const.mul hf).contDiffAt.of_le (by simp)
  have h2 : ContDiffAt ℝ n (fun s ↦ c₂ * f (-s)) t :=
    (contDiff_const.mul (hf.comp contDiff_neg)).contDiffAt.of_le (by simp)
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_neg hf n t]
  ring

private lemma iteratedDeriv_potA2Small_snd {a : ℝ} (ha : 0 < a) (l₂ : ℕ) (t₁ t₂ : ℝ) :
    iteratedDeriv l₂ (fun s₂ ↦ potA2Small a (t₁, s₂)) t₂ =
      f1Small a t₁ * iteratedDeriv l₂ (f2Small a) t₂ +
        (-1 : ℝ) ^ l₂ * f1Small a (-t₁) * iteratedDeriv l₂ (f2Small a) (-t₂) := by
  rw [funext fun s₂ ↦ potA2Small_def a (t₁, s₂)]
  exact iteratedDeriv_linear_comb_neg (contDiff_f2Small ha) (f1Small a t₁) (f1Small a (-t₁)) l₂ t₂

private lemma iteratedDeriv_potA2Small {a : ℝ} (ha : 0 < a) (l₁ l₂ : ℕ) (t₁ t₂ : ℝ) :
    iteratedDeriv l₁ (fun s₁ ↦ iteratedDeriv l₂ (fun s₂ ↦ potA2Small a (s₁, s₂)) t₂) t₁ =
      iteratedDeriv l₁ (f1Small a) t₁ * iteratedDeriv l₂ (f2Small a) t₂ +
        (-1 : ℝ) ^ (l₁ + l₂) * iteratedDeriv l₁ (f1Small a) (-t₁) *
          iteratedDeriv l₂ (f2Small a) (-t₂) := by
  have hrew : (fun s₁ ↦ iteratedDeriv l₂ (fun s₂ ↦ potA2Small a (s₁, s₂)) t₂) =
      fun s₁ ↦ iteratedDeriv l₂ (f2Small a) t₂ * f1Small a s₁ +
        ((-1 : ℝ) ^ l₂ * iteratedDeriv l₂ (f2Small a) (-t₂)) * f1Small a (-s₁) :=
    funext fun s₁ ↦ by rw [iteratedDeriv_potA2Small_snd ha l₂ s₁ t₂]; ring
  rw [hrew, iteratedDeriv_linear_comb_neg (contDiff_f1Small ha) _ _ l₁ t₁, pow_add]
  ring

/-- **Positivity of Even-Order Partial Derivatives** (Corollary `\label{evenpartials}`): for
`0 < a` and `l₁ + l₂` even, `∂₁^{l₁} ∂₂^{l₂} potA2Small a` is strictly positive on `[-1, 1]²`. -/
theorem evenpartials_potA2Small {a : ℝ} (ha : 0 < a) {l₁ l₂ : ℕ} (heven : Even (l₁ + l₂))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    0 < iteratedDeriv l₁ (fun s₁ ↦ iteratedDeriv l₂ (fun s₂ ↦ potA2Small a (s₁, s₂)) t₂) t₁ := by
  rw [iteratedDeriv_potA2Small ha l₁ l₂ t₁ t₂, heven.neg_one_pow, one_mul]
  have hnt₁ : -t₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
  have hnt₂ : -t₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
  exact add_pos
    (mul_pos (iteratedDeriv_f1Small_pos ha l₁ ht₁) (iteratedDeriv_f2Small_pos ha l₂ ht₂))
    (mul_pos (iteratedDeriv_f1Small_pos ha l₁ hnt₁) (iteratedDeriv_f2Small_pos ha l₂ hnt₂))

/-- First partial derivative of `potA2Small a` with respect to `t₁` for `0 < a`. -/
theorem deriv_potA2Small_fst {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₁ ↦ potA2Small a (s₁, t₂)) t₁ =
      deriv (f1Small a) t₁ * f2Small a t₂ - deriv (f1Small a) (-t₁) * f2Small a (-t₂) := by
  have h := iteratedDeriv_potA2Small ha 1 0 t₁ t₂
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.add_zero, pow_one] at h
  linarith

/-- First partial derivative of `potA2Small a` with respect to `t₂` for `0 < a`. -/
theorem deriv_potA2Small_snd {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₂ ↦ potA2Small a (t₁, s₂)) t₂ =
      f1Small a t₁ * deriv (f2Small a) t₂ - f1Small a (-t₁) * deriv (f2Small a) (-t₂) := by
  have h := iteratedDeriv_potA2Small_snd ha 1 t₁ t₂
  simp only [iteratedDeriv_one, pow_one] at h
  linarith

/-- Mixed second partial derivative `∂₂ ∂₁ potA2Small a` for `0 < a`. -/
theorem mixed_deriv_potA2Small {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Small a (s₁, s₂)) t₁) t₂ =
      deriv (f1Small a) t₁ * deriv (f2Small a) t₂ +
        deriv (f1Small a) (-t₁) * deriv (f2Small a) (-t₂) := by
  rw [funext fun s₂ ↦ deriv_potA2Small_fst ha t₁ s₂]
  have hd1 := (differentiable_iteratedDeriv (contDiff_f2Small ha) 0 t₂).hasDerivAt
  have hd2 := (differentiable_iteratedDeriv (contDiff_f2Small ha) 0 (-t₂)).hasDerivAt.comp t₂
    (hasDerivAt_neg t₂)
  simp only [iteratedDeriv_zero] at hd1 hd2
  exact ((hd1.const_mul (deriv (f1Small a) t₁)).sub
    (hd2.const_mul (deriv (f1Small a) (-t₁)))).congr_deriv (by ring) |>.deriv

/-- Third-order partial derivative `∂₁ ∂₂² potA2Small a` for `0 < a`. -/
theorem third_deriv_potA2Small_fst_snd_sq {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₁ ↦ iteratedDeriv 2 (fun s₂ ↦ potA2Small a (s₁, s₂)) t₂) t₁ =
      deriv (f1Small a) t₁ * iteratedDeriv 2 (f2Small a) t₂ -
        deriv (f1Small a) (-t₁) * iteratedDeriv 2 (f2Small a) (-t₂) := by
  have h := iteratedDeriv_potA2Small ha 1 2 t₁ t₂
  rw [iteratedDeriv_one] at h
  norm_num at h
  linarith

/-- First partial derivative of `g6Small a` with respect to `t₁`. -/
theorem deriv_g6Small_fst (a t₁ t₂ : ℝ) :
    deriv (fun s₁ ↦ g6Small a (s₁, t₂)) t₁ = a10Small a + a02Small a * t₂ := by
  rw [funext fun s₁ ↦ g6Small_def a (s₁, t₂)]
  have h1 : HasDerivAt (fun s₁ : ℝ ↦ a00Small a + a10Small a * s₁ + a01Small a * t₂)
      (a10Small a) t₁ :=
    (((hasDerivAt_const t₁ (a00Small a)).add
      ((hasDerivAt_id t₁).const_mul (a10Small a))).add
      (hasDerivAt_const t₁ (a01Small a * t₂))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s₁ : ℝ ↦ a02Small a * (s₁ * t₂ + t₂ ^ 2 + 1 / 4))
      (a02Small a * t₂) t₁ :=
    ((((hasDerivAt_id t₁).mul_const t₂).add (hasDerivAt_const t₁ (t₂ ^ 2))).add
      (hasDerivAt_const t₁ (1 / 4 : ℝ))).const_mul (a02Small a) |>.congr_deriv (by ring)
  exact (h1.add h2).deriv

/-- First partial derivative of `g6Small a` with respect to `t₂`. -/
theorem deriv_g6Small_snd (a t₁ t₂ : ℝ) :
    deriv (fun s₂ ↦ g6Small a (t₁, s₂)) t₂ =
      a01Small a + a02Small a * (t₁ + 2 * t₂) := by
  rw [funext fun s₂ ↦ g6Small_def a (t₁, s₂)]
  dsimp only
  have h1 : HasDerivAt (fun s₂ : ℝ ↦ a00Small a + a10Small a * t₁ + a01Small a * s₂)
      (a01Small a) t₂ :=
    ((hasDerivAt_const t₂ (a00Small a + a10Small a * t₁)).add
      ((hasDerivAt_id t₂).const_mul (a01Small a))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s₂ : ℝ ↦ a02Small a * (t₁ * s₂ + s₂ ^ 2 + 1 / 4))
      (a02Small a * (t₁ + 2 * t₂)) t₂ :=
    ((((hasDerivAt_id t₂).const_mul t₁).add (hasDerivAt_pow 2 t₂)).add
      (hasDerivAt_const t₂ (1 / 4 : ℝ))).const_mul (a02Small a) |>.congr_deriv
      (by push_cast; ring)
  exact (h1.add h2).deriv

private lemma deriv_f1Small_mul_f2Small_sub_g6Small_fst {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₁ ↦ f1Small a s₁ * f2Small a t₂ - g6Small a (s₁, t₂)) t₁ =
      deriv (f1Small a) t₁ * f2Small a t₂ - (a10Small a + a02Small a * t₂) := by
  have hd1 := ((differentiable_iteratedDeriv (contDiff_f1Small ha) 0 t₁).hasDerivAt).mul_const
    (f2Small a t₂)
  simp only [iteratedDeriv_zero] at hd1
  have hdiff_g : DifferentiableAt ℝ (fun s₁ ↦ g6Small a (s₁, t₂)) t₁ := by
    rw [funext fun s₁ ↦ g6Small_def a (s₁, t₂)]; fun_prop
  have hd2 : HasDerivAt (fun s₁ ↦ g6Small a (s₁, t₂)) (a10Small a + a02Small a * t₂) t₁ := by
    simpa only [deriv_g6Small_fst] using hdiff_g.hasDerivAt
  exact (hd1.sub hd2).deriv

/-- First derivative of the six-point critical-region slice `phiSmall a` for `0 < a`. -/
theorem deriv_phiSmall {a : ℝ} (ha : 0 < a) (t₂ : ℝ) :
    deriv (phiSmall a) t₂ =
      (f1Small a 1 - deriv (f1Small a) 1) * deriv (f2Small a) t₂ -
        a01Small a - 2 * a02Small a * t₂ := by
  have hrew : phiSmall a = fun s₂ ↦
      (f1Small a 1 - deriv (f1Small a) 1) * f2Small a s₂ -
        (a00Small a + a01Small a * s₂ + a02Small a * (s₂ ^ 2 + 1 / 4)) :=
    funext fun s₂ ↦ by rw [phiSmall_def]; ring
  rw [hrew]
  have hdf2 := ((differentiable_iteratedDeriv (contDiff_f2Small ha) 0 t₂).hasDerivAt).const_mul
    (f1Small a 1 - deriv (f1Small a) 1)
  simp only [iteratedDeriv_zero] at hdf2
  have hlin : HasDerivAt (fun s₂ : ℝ ↦ a00Small a + a01Small a * s₂ +
      a02Small a * (s₂ ^ 2 + 1 / 4)) (a01Small a + 2 * a02Small a * t₂) t₂ :=
    (((hasDerivAt_const t₂ (a00Small a)).add ((hasDerivAt_id t₂).const_mul (a01Small a))).add
      (((hasDerivAt_pow 2 t₂).add (hasDerivAt_const t₂ (1 / 4 : ℝ))).const_mul
        (a02Small a))).congr_deriv (by push_cast; ring)
  exact (hdf2.sub hlin).congr_deriv (by ring) |>.deriv

/-- Second derivative of `phiSmall a` for `0 < a`. -/
theorem iteratedDeriv_two_phiSmall {a : ℝ} (ha : 0 < a) (t₂ : ℝ) :
    iteratedDeriv 2 (phiSmall a) t₂ =
      (f1Small a 1 - deriv (f1Small a) 1) * iteratedDeriv 2 (f2Small a) t₂ -
        2 * a02Small a := by
  have hrew : deriv (phiSmall a) = fun s₂ ↦
      (f1Small a 1 - deriv (f1Small a) 1) * deriv (f2Small a) s₂ -
        (a01Small a + 2 * a02Small a * s₂) :=
    funext fun s₂ ↦ by rw [deriv_phiSmall ha]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hrew]
  have hdf2 := ((differentiable_iteratedDeriv (contDiff_f2Small ha) 1 t₂).hasDerivAt).const_mul
    (f1Small a 1 - deriv (f1Small a) 1)
  rw [← iteratedDeriv_succ, iteratedDeriv_one] at hdf2
  have hlin : HasDerivAt (fun s₂ : ℝ ↦ a01Small a + 2 * a02Small a * s₂) (2 * a02Small a) t₂ :=
    ((hasDerivAt_const t₂ (a01Small a)).add
      ((hasDerivAt_id t₂).const_mul (2 * a02Small a))).congr_deriv (by ring)
  exact (hdf2.sub hlin).deriv

/-- Third derivative of `phiSmall a` for `0 < a`. -/
theorem iteratedDeriv_three_phiSmall {a : ℝ} (ha : 0 < a) (t₂ : ℝ) :
    iteratedDeriv 3 (phiSmall a) t₂ =
      (f1Small a 1 - deriv (f1Small a) 1) * iteratedDeriv 3 (f2Small a) t₂ := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_two_phiSmall ha)]
  have hdf2 := ((differentiable_iteratedDeriv (contDiff_f2Small ha) 2 t₂).hasDerivAt).const_mul
    (f1Small a 1 - deriv (f1Small a) 1)
  rw [← iteratedDeriv_succ] at hdf2
  exact (hdf2.sub (hasDerivAt_const t₂ (2 * a02Small a))).congr_deriv (by ring) |>.deriv

/-! ### 2. Consolidated `q`-Polynomial Node Enclosures and Monotonicity Helpers -/

private lemma mul_lt_mul_pos {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) : a₁ * b₁ < a₂ * b₂ :=
  lt_trans (mul_lt_mul_of_pos_right ha hb₁) (mul_lt_mul_of_pos_left hb (lt_trans ha₁ ha))

private lemma mul_lt_mul_of_pos_left_pos_right {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (ha₁ : 0 < a₁) (hb₂ : 0 < b₂) :
    a₁ * b₁ < a₂ * b₂ := by
  rcases le_or_gt b₁ 0 with hb₁ | hb₁
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha₁.le hb₁)
      (mul_pos (lt_trans ha₁ ha) hb₂)
  · exact mul_lt_mul_pos ha hb ha₁ hb₁

private lemma q_small_bounds {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    0 < q ∧ q ≤ Real.exp (-1 / 3) ∧ q < 43 / 60 := by
  dsimp only
  have hd : 1 ≤ Real.pi ^ 2 / a := (one_le_div ha0).mpr ha
  have hle : Real.exp (-(Real.pi ^ 2 / a) / 3) ≤ Real.exp (-1 / 3) :=
    Real.exp_le_exp.mpr (by linarith)
  exact ⟨Real.exp_pos _, hle,
    lt_of_le_of_lt hle (lt_trans exp_neg_one_div_three_bounds.2 (by norm_num))⟩

private lemma exp_eq_exp_neg_div_three_pow (d c : ℝ) (n : ℕ) (hc : c = -(n : ℝ) * d / 3) :
    Real.exp c = Real.exp (-d / 3) ^ n := by
  rw [← Real.exp_nat_mul, hc]; congr 1; ring

private lemma exp_small_tails_eq_q_pow (a : ℝ) :
    let d := Real.pi ^ 2 / a
    let q := Real.exp (-d / 3)
    Real.exp (-4 * d) = q ^ 12 ∧
      Real.exp (-16 * d / 3) = q ^ 16 ∧
      Real.exp (-25 * d / 3) = q ^ 25 :=
  ⟨exp_eq_exp_neg_div_three_pow _ _ 12 (by push_cast; ring),
    exp_eq_exp_neg_div_three_pow _ _ 16 (by push_cast; ring),
    exp_eq_exp_neg_div_three_pow _ _ 25 (by push_cast; ring)⟩

private lemma pos_of_deriv_nonpos_on_Icc {P P' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt P (P' x) x)
    {b q : ℝ} (hq0 : 0 ≤ q) (hqb : q ≤ b) (hPb : 0 < P b)
    (hP' : ∀ x ∈ Set.Icc 0 b, P' x ≤ 0) : 0 < P q := by
  have hant : AntitoneOn P (Set.Icc 0 b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt)
      (fun x hx ↦ hP' x (interior_subset hx))
  exact lt_of_lt_of_le hPb (hant ⟨hq0, hqb⟩ ⟨by linarith, le_rfl⟩ hqb)

private lemma hasDerivAt_four_term_poly {P : ℝ → ℝ} (c₀ c₁ c₂ c₃ : ℝ) (m₁ m₂ m₃ : ℕ)
    (hP : ∀ s, P s = c₀ + c₁ * s ^ m₁ + c₂ * s ^ m₂ + c₃ * s ^ m₃) (x : ℝ) :
    HasDerivAt P (c₁ * (m₁ : ℝ) * x ^ (m₁ - 1) + c₂ * (m₂ : ℝ) * x ^ (m₂ - 1) +
      c₃ * (m₃ : ℝ) * x ^ (m₃ - 1)) x := by
  rw [funext hP]
  have h1 := (hasDerivAt_pow m₁ x).const_mul c₁
  have h2 := (hasDerivAt_pow m₂ x).const_mul c₂
  have h3 := (hasDerivAt_pow m₃ x).const_mul c₃
  exact (((hasDerivAt_const x c₀).add h1).add h2).add h3 |>.congr_deriv (by ring)

private lemma poly_deg_3_4_7_pos {c₀ c₁ c₂ c₃ q : ℝ} (hq0 : 0 ≤ q) (hqb : q ≤ 43 / 60)
    (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hPb : 0 < c₀ - c₁ * (43 / 60 : ℝ) ^ 3 + c₂ * (43 / 60 : ℝ) ^ 4 + c₃ * (43 / 60 : ℝ) ^ 7)
    (hDb : -3 * c₁ + 4 * c₂ * (43 / 60 : ℝ) + 7 * c₃ * (43 / 60 : ℝ) ^ 4 ≤ 0) :
    0 < c₀ - c₁ * q ^ 3 + c₂ * q ^ 4 + c₃ * q ^ 7 := by
  refine pos_of_deriv_nonpos_on_Icc
    (hasDerivAt_four_term_poly (P := fun s ↦ c₀ - c₁ * s ^ 3 + c₂ * s ^ 4 + c₃ * s ^ 7)
      c₀ (-c₁) c₂ c₃ 3 4 7 fun s ↦ by ring) hq0 hqb hPb fun x hx ↦ ?_
  have h1 : 4 * c₂ * x ≤ 4 * c₂ * (43 / 60 : ℝ) :=
    mul_le_mul_of_nonneg_left hx.2 (by linarith)
  have h2 : 7 * c₃ * x ^ 4 ≤ 7 * c₃ * (43 / 60 : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 4) (by linarith)
  have hrew : -c₁ * (3 : ℕ) * x ^ (3 - 1) + c₂ * (4 : ℕ) * x ^ (4 - 1) +
      c₃ * (7 : ℕ) * x ^ (7 - 1) = x ^ 2 * (-3 * c₁ + 4 * c₂ * x + 7 * c₃ * x ^ 4) := by
    push_cast; ring
  rw [hrew]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith)

private lemma q_cubed_mul_49_4_sub_4_le {q : ℝ} (hq0 : 0 ≤ q) (hqb : q ≤ 43 / 60) :
    q ^ 3 * ((49 / 4 : ℝ) * q ^ 2 - 4) ≤
      (43 / 60 : ℝ) ^ 3 * ((49 / 4 : ℝ) * (43 / 60) ^ 2 - 4) := by
  rcases le_or_gt ((49 / 4 : ℝ) * q ^ 2 - 4) 0 with hnp | hpos
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq0 3) hnp) (by norm_num)
  · have hq3 : q ^ 3 ≤ (43 / 60 : ℝ) ^ 3 := pow_le_pow_left₀ hq0 hqb 3
    have hq2 : (49 / 4 : ℝ) * q ^ 2 - 4 ≤ (49 / 4 : ℝ) * (43 / 60) ^ 2 - 4 := by
      gcongr
    exact mul_le_mul hq3 hq2 hpos.le (by norm_num)

private lemma f1Small_q_two_bounds {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    (1 + 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12 < f1Small a 1 ∧
      f1Small a 1 < 1 + 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) ∧
    (1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12 < f1Small a (-1) ∧
      f1Small a (-1) < 1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) ∧
    (2 * q ^ 3 + (63 / 8 : ℝ) * q ^ 12 < deriv (f1Small a) 1 ∧
      deriv (f1Small a) 1 < 2 * q ^ 3 + (65 / 8 : ℝ) * q ^ 12) ∧
    (2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12 < deriv (f1Small a) (-1) ∧
      deriv (f1Small a) (-1) < 2 * q ^ 3 - (63 / 8 : ℝ) * q ^ 12) ∧
    0 < 1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12 ∧
    0 < 2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12 := by
  dsimp only
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨he12, -, -⟩ := exp_small_tails_eq_q_pow a
  obtain ⟨hT1, hTm1, -, -, hU1, hUm1, -, -⟩ := f1SmallTrunc_eval_pm_one a
  have hb1 := f1Small_trunc_two_bounds ha0 ha ⟨by norm_num, le_rfl⟩
  have hbm1 := f1Small_trunc_two_bounds ha0 ha ⟨le_rfl, by norm_num⟩
  have hdb1 := deriv_f1Small_trunc_two_bounds ha0 ha ⟨by norm_num, le_rfl⟩
  have hdbm1 := deriv_f1Small_trunc_two_bounds ha0 ha ⟨le_rfl, by norm_num⟩
  rw [hT1, he12] at hb1; rw [hTm1, he12] at hbm1
  rw [hU1, he12] at hdb1; rw [hUm1, he12] at hdbm1
  have hq3 : q ^ 3 < (43 / 60 : ℝ) ^ 3 := pow_lt_pow_left₀ hqb hq0.le (by norm_num)
  have hq9 : q ^ 9 < (43 / 60 : ℝ) ^ 9 := pow_lt_pow_left₀ hqb hq0.le (by norm_num)
  have hpos_m1 : 0 < 1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12 := by
    have hq12 : 0 < q ^ 12 := pow_pos hq0 12
    linarith
  have hpos_dm1 : 0 < 2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12 := by
    rw [show 2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12 = q ^ 3 * (2 - (65 / 8 : ℝ) * q ^ 9) by ring]
    exact mul_pos (pow_pos hq0 3) (by linarith)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hpos_m1, hpos_dm1⟩

private lemma f2Small_q_four_bounds {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    f2Small a 1 < 1 + 2 * q + 2 * q ^ 4 + 2 * q ^ 9 + (11 / 5 : ℝ) * q ^ 16 ∧
    f2Small a (-1) < 1 - 2 * q + 2 * q ^ 4 - 2 * q ^ 9 + (11 / 5 : ℝ) * q ^ 16 ∧
    (1 + q - q ^ 4 - 2 * q ^ 9 - (6 / 5 : ℝ) * q ^ 16 < f2Small a (1 / 2) ∧
      f2Small a (1 / 2) < 1 + q - q ^ 4 - 2 * q ^ 9 - (4 / 5 : ℝ) * q ^ 16) ∧
    (1 - q - q ^ 4 + 2 * q ^ 9 - (6 / 5 : ℝ) * q ^ 16 < f2Small a (-1 / 2) ∧
      f2Small a (-1 / 2) < 1 - q - q ^ 4 + 2 * q ^ 9 - (4 / 5 : ℝ) * q ^ 16) := by
  dsimp only
  obtain ⟨-, he16, -⟩ := exp_small_tails_eq_q_pow a
  obtain ⟨h1, hm1, hhp, hhm, -, -, -, -, -, -, -⟩ := f2SmallTrunc_eval_nodes a
  have hb1 := (f2Small_trunc_four_bounds ha0 ha ⟨by norm_num, le_rfl⟩).2
  have hbm1 := (f2Small_trunc_four_bounds ha0 ha ⟨le_rfl, by norm_num⟩).2
  have hbhp := f2Small_trunc_four_bounds ha0 ha (t₂ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hbhm := f2Small_trunc_four_bounds ha0 ha (t₂ := -1 / 2) ⟨by norm_num, by norm_num⟩
  rw [h1, he16] at hb1; rw [hm1, he16] at hbm1
  rw [hhp, he16] at hbhp; rw [hhm, he16] at hbhm
  exact ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma f2Small_q_five_bounds {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    (1 - 2 * q + 2 * q ^ 4 - 2 * q ^ 9 + 2 * q ^ 16 - (21 / 10 : ℝ) * q ^ 25 <
        f2Small a (-1) ∧
      f2Small a (-1) <
        1 - 2 * q + 2 * q ^ 4 - 2 * q ^ 9 + 2 * q ^ 16 - (19 / 10 : ℝ) * q ^ 25) ∧
    (1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + (9 / 10 : ℝ) * q ^ 25 < f2Small a (1 / 2) ∧
      f2Small a (1 / 2) < 1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + (11 / 10 : ℝ) * q ^ 25) ∧
    (1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 - (11 / 10 : ℝ) * q ^ 25 < f2Small a (-1 / 2) ∧
      f2Small a (-1 / 2) < 1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 - (9 / 10 : ℝ) * q ^ 25) ∧
    deriv (f2Small a) 1 < 2 * q + 8 * q ^ 4 + 18 * q ^ 9 + 32 * q ^ 16 + 54 * q ^ 25 ∧
    2 * q - 8 * q ^ 4 + 18 * q ^ 9 - 32 * q ^ 16 + 46 * q ^ 25 < deriv (f2Small a) (-1) ∧
    (2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 14 * q ^ 25 < deriv (f2Small a) (1 / 2) ∧
      deriv (f2Small a) (1 / 2) < 2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 6 * q ^ 25) ∧
    (2 * q - 4 * q ^ 4 + 8 * q ^ 16 - 14 * q ^ 25 < deriv (f2Small a) (-1 / 2) ∧
      deriv (f2Small a) (-1 / 2) < 2 * q - 4 * q ^ 4 + 8 * q ^ 16 - 6 * q ^ 25) ∧
    8 * q ^ 4 + 24 * q ^ 9 + 16 * q ^ 16 - 45 * q ^ 25 <
      iteratedDeriv 2 (f2Small a) (1 / 2) ∧
    (8 * q ^ 4 - 24 * q ^ 9 + 16 * q ^ 16 + 35 * q ^ 25 <
        iteratedDeriv 2 (f2Small a) (-1 / 2) ∧
      iteratedDeriv 2 (f2Small a) (-1 / 2) <
        8 * q ^ 4 - 24 * q ^ 9 + 16 * q ^ 16 + 45 * q ^ 25) := by
  dsimp only
  obtain ⟨-, -, he25⟩ := exp_small_tails_eq_q_pow a
  obtain ⟨-, -, -, -, hm1, hhp, hhm, hd1, hdm1, hdhp, hdhm⟩ := f2SmallTrunc_eval_nodes a
  obtain ⟨hddhp, hddhm⟩ := f2SmallSecondDerivTrunc_eval_pm_half a
  have hbm1 := f2Small_trunc_five_bounds ha0 ha ⟨le_rfl, by norm_num⟩
  have hbhp := f2Small_trunc_five_bounds ha0 ha (t₂ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hbhm := f2Small_trunc_five_bounds ha0 ha (t₂ := -1 / 2) ⟨by norm_num, by norm_num⟩
  have hdb1 := (deriv_f2Small_trunc_five_bounds ha0 ha ⟨by norm_num, le_rfl⟩).2
  have hdbm1 := (deriv_f2Small_trunc_five_bounds ha0 ha ⟨le_rfl, by norm_num⟩).1
  have hdbhp := deriv_f2Small_trunc_five_bounds ha0 ha (t₂ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hdbhm := deriv_f2Small_trunc_five_bounds ha0 ha (t₂ := -1 / 2) ⟨by norm_num, by norm_num⟩
  have hddbhp := (iteratedDeriv_two_f2Small_half_bounds ha0 ha).1
  have hddbhm := iteratedDeriv_two_f2Small_neg_half_bounds ha0 ha
  rw [hm1, he25] at hbm1; rw [hhp, he25] at hbhp; rw [hhm, he25] at hbhm
  rw [hd1, he25] at hdb1; rw [hdm1, he25] at hdbm1
  rw [hdhp, he25] at hdbhp; rw [hdhm, he25] at hdbhm
  rw [hddhp, he25] at hddbhp; rw [hddhm, he25] at hddbhm
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, ⟨by linarith, by linarith⟩⟩

/-! ### 3. Appendix C.2 — Four-Point Small-`a` Estimates (`0 < a ≤ π²`) -/

private lemma third_order_partial_small_a_corner {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    0 < deriv (fun s₁ ↦ iteratedDeriv 2 (fun s₂ ↦ potA2Small a (s₁, s₂)) (1 / 2)) (-1) := by
  rw [third_deriv_potA2Small_fst_snd_sq ha0 (-1) (1 / 2), neg_neg,
    show -(1 / 2 : ℝ) = -1 / 2 by ring]
  set d := Real.pi ^ 2 / a
  set q := Real.exp (-d / 3)
  obtain ⟨_, _, hdf1_1, hdf1_m1, _, hpos_dm1⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨_, _, _, _, _, _, _, hddf2_hp, hddf2_hm⟩ := f2Small_q_five_bounds ha0 ha
  have hp1 := mul_lt_mul_of_pos_left_pos_right hdf1_m1.1 hddf2_hp hpos_dm1
    (iteratedDeriv_f2Small_pos ha0 2 ⟨by norm_num, by norm_num⟩)
  have hp2 := mul_lt_mul_pos hdf1_1.2 hddf2_hm.2
    (deriv_f1Small_pos ha0 ⟨by norm_num, le_rfl⟩)
    (iteratedDeriv_f2Small_pos ha0 2 ⟨by norm_num, by norm_num⟩)
  have hpoly : (2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12) *
        (8 * q ^ 4 + 24 * q ^ 9 + 16 * q ^ 16 - 45 * q ^ 25) -
      (2 * q ^ 3 + (65 / 8 : ℝ) * q ^ 12) *
        (8 * q ^ 4 - 24 * q ^ 9 + 16 * q ^ 16 + 45 * q ^ 25) =
      ∑ i : Fin 3, (![(-440 : ℝ), -130, 96] i) *
        Real.exp ((![(-28 / 3 : ℝ), -16 / 3, -4] i) * d) := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd28 := exp_eq_exp_neg_div_three_pow d (-28 / 3 * d) 28 (by push_cast; ring)
    have hd16 := exp_eq_exp_neg_div_three_pow d (-16 / 3 * d) 16 (by push_cast; ring)
    have hd12 := exp_eq_exp_neg_div_three_pow d (-4 * d) 12 (by push_cast; ring)
    rw [hd28, hd16, hd12]; ring
  have hexp_pos : 0 < ∑ i : Fin 3, (![(-440 : ℝ), -130, 96] i) *
      Real.exp ((![(-28 / 3 : ℝ), -16 / 3, -4] i) * d) := by
    refine (smallaexponentialhelper (j := 2)
      (fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp at hik ⊢ <;> norm_num)
      (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num)
      (fun i hi ↦ by fin_cases i <;> omega)).mpr ?_ d ((one_le_div ha0).mpr ha)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one]
    set q₁ := Real.exp (-1 / 3)
    have hq1_pos : 0 < q₁ := Real.exp_pos _
    have hq1_lt : q₁ < 43 / 60 := lt_trans exp_neg_one_div_three_bounds.2 (by norm_num)
    have hrw : (-440 : ℝ) * Real.exp (-28 / 3) + -130 * Real.exp (-16 / 3) +
        96 * Real.exp (-4) = q₁ ^ 12 * (96 - 130 * q₁ ^ 4 - 440 * q₁ ^ 16) := by
      have h28 := exp_eq_exp_neg_div_three_pow 1 (-28 / 3) 28 (by norm_num)
      have h16 := exp_eq_exp_neg_div_three_pow 1 (-16 / 3) 16 (by norm_num)
      have h12 := exp_eq_exp_neg_div_three_pow 1 (-4) 12 (by norm_num)
      rw [h28, h16, h12]; ring
    rw [hrw]
    have hp4 := pow_lt_pow_left₀ hq1_lt hq1_pos.le (n := 4) (by norm_num)
    have hp16 := pow_lt_pow_left₀ hq1_lt hq1_pos.le (n := 16) (by norm_num)
    exact mul_pos (pow_pos hq1_pos 12) (by linarith)
  linarith

private lemma third_deriv_potA2Small_mono {a : ℝ} (ha0 : 0 < a) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    deriv (fun s₁ ↦ iteratedDeriv 2 (fun s₂ ↦ potA2Small a (s₁, s₂)) (1 / 2)) (-1) ≤
      deriv (fun s₁ ↦ iteratedDeriv 2 (fun s₂ ↦ potA2Small a (s₁, s₂)) t₂) t₁ := by
  let H : ℝ → ℝ → ℝ := fun s₁ s₂ ↦
    deriv (fun u₁ ↦ iteratedDeriv 2 (fun u₂ ↦ potA2Small a (u₁, u₂)) s₂) s₁
  have hH_eq : ∀ s₁ s₂, H s₁ s₂ =
      deriv (f1Small a) s₁ * iteratedDeriv 2 (f2Small a) s₂ -
        deriv (f1Small a) (-s₁) * iteratedDeriv 2 (f2Small a) (-s₂) :=
    fun s₁ s₂ ↦ third_deriv_potA2Small_fst_snd_sq ha0 s₁ s₂
  have hmono2 : MonotoneOn (H (-1)) (Set.Icc (1 / 2) 1) := by
    have hderiv2 : ∀ s₂, HasDerivAt (H (-1))
        (deriv (f1Small a) (-1) * iteratedDeriv 3 (f2Small a) s₂ +
          deriv (f1Small a) 1 * iteratedDeriv 3 (f2Small a) (-s₂)) s₂ := fun s₂ ↦ by
      have hfun : H (-1) = fun u₂ ↦ deriv (f1Small a) (-1) * iteratedDeriv 2 (f2Small a) u₂ -
          deriv (f1Small a) 1 * iteratedDeriv 2 (f2Small a) (-u₂) :=
        funext fun u₂ ↦ by rw [hH_eq (-1) u₂, neg_neg]
      rw [hfun]
      have hd1 :=
        ((differentiable_iteratedDeriv (contDiff_f2Small ha0) 2 s₂).hasDerivAt).const_mul
          (deriv (f1Small a) (-1))
      have hd2 := (((differentiable_iteratedDeriv (contDiff_f2Small ha0) 2 (-s₂)).hasDerivAt).comp
        s₂ (hasDerivAt_neg s₂)).const_mul (deriv (f1Small a) 1)
      rw [← iteratedDeriv_succ] at hd1 hd2
      exact (hd1.sub hd2).congr_deriv (by ring)
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (1 / 2) 1)
      (fun s₂ _ ↦ (hderiv2 s₂).continuousAt.continuousWithinAt)
      (fun s₂ _ ↦ (hderiv2 s₂).hasDerivWithinAt) fun s₂ hs₂ ↦ by
        have hs₂' : s₂ ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [(interior_subset hs₂).1], (interior_subset hs₂).2⟩
        have hns₂ : -s₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs₂'.2], by linarith [hs₂'.1]⟩
        exact (add_pos
          (mul_pos (deriv_f1Small_pos ha0 ⟨le_rfl, by norm_num⟩)
            (iteratedDeriv_f2Small_pos ha0 3 hs₂'))
          (mul_pos (deriv_f1Small_pos ha0 ⟨by norm_num, le_rfl⟩)
            (iteratedDeriv_f2Small_pos ha0 3 hns₂))).le
  have hmono1 : MonotoneOn (fun s₁ ↦ H s₁ t₂) (Set.Icc (-1) 1) := by
    have hderiv1 : ∀ s₁, HasDerivAt (fun u₁ ↦ H u₁ t₂)
        (iteratedDeriv 2 (fun u₁ ↦ iteratedDeriv 2 (fun u₂ ↦ potA2Small a (u₁, u₂)) t₂) s₁)
        s₁ := fun s₁ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hcd : ContDiff ℝ ∞ (fun u₁ ↦ H u₁ t₂) := by
        rw [funext fun u₁ ↦ hH_eq u₁ t₂]
        have hd : ContDiff ℝ ∞ (deriv (f1Small a)) :=
          ((contDiff_f1Small ha0).of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)).iterate_deriv 1
        exact (hd.mul contDiff_const).sub ((hd.comp contDiff_neg).mul contDiff_const)
      exact (hcd.differentiable (by simp) s₁).hasDerivAt
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1) 1)
      (fun s₁ _ ↦ (hderiv1 s₁).continuousAt.continuousWithinAt)
      (fun s₁ _ ↦ (hderiv1 s₁).hasDerivWithinAt) fun s₁ hs₁ ↦
        (evenpartials_potA2Small ha0 (by decide : Even (2 + 2)) (interior_subset hs₁)
          ⟨by linarith [ht₂.1], ht₂.2⟩).le
  exact le_trans (hmono2 ⟨le_rfl, by norm_num⟩ ht₂ ht₂.1)
    (hmono1 ⟨le_rfl, by norm_num⟩ ht₁ ht₁.1)

/-- **Small-`a` Third-Order Partial Derivative Positivity** (Lemma `\label{3rdorderpartial}` for
`0 < a ≤ π²`): `∂₁ ∂₂² potA2Small a` is strictly positive at `(-1, 1/2)` and throughout
`[-1, 1] × [1/2, 1]`. -/
theorem third_order_partial_small_a {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    0 < deriv (fun s₁ ↦ iteratedDeriv 2 (fun s₂ ↦ potA2Small a (s₁, s₂)) (1 / 2)) (-1) ∧
      ∀ t₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ t₂ ∈ Set.Icc (1 / 2 : ℝ) 1,
        0 < deriv (fun s₁ ↦ iteratedDeriv 2 (fun s₂ ↦ potA2Small a (s₁, s₂)) t₂) t₁ := by
  have hcorner := third_order_partial_small_a_corner ha0 ha
  exact ⟨hcorner, fun t₁ ht₁ t₂ ht₂ ↦
    lt_of_lt_of_le hcorner (third_deriv_potA2Small_mono ha0 ht₁ ht₂)⟩

private lemma inequality_string_small_part1 {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    deriv (fun s₂ ↦ potA2Small a (-1, s₂)) 1 <
      2 * deriv (fun s₁ ↦ potA2Small a (s₁, 1 / 2)) (-1) := by
  rw [deriv_potA2Small_snd ha0 (-1) 1, deriv_potA2Small_fst ha0 (-1) (1 / 2), neg_neg,
    show -(1 / 2 : ℝ) = -1 / 2 by ring]
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨hf1_1, hf1_m1, hdf1_1, hdf1_m1, _, hpos_dm1⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨_, _, hf2_hp, hf2_hm⟩ := f2Small_q_four_bounds ha0 ha
  obtain ⟨_, _, _, hdf2_1, hdf2_m1, _, _, _, _⟩ := f2Small_q_five_bounds ha0 ha
  have hp_d1a := mul_lt_mul_of_pos_left_pos_right hdf1_m1.1 hf2_hp.1 hpos_dm1
    (f2Small_pos ha0 (by norm_num))
  have hp_d1b := mul_lt_mul_pos hdf1_1.2 hf2_hm.2
    (deriv_f1Small_pos ha0 ⟨by norm_num, le_rfl⟩) (f2Small_pos ha0 (by norm_num))
  have hp_d2a := mul_lt_mul_pos hf1_m1.2 hdf2_1
    (f1Small_pos ha0 le_rfl) (deriv_f2Small_pos ha0 ⟨by norm_num, le_rfl⟩)
  have hp_d2b := mul_lt_mul_of_pos_left_pos_right hf1_1.1 hdf2_m1 (by positivity)
    (deriv_f2Small_pos ha0 ⟨le_rfl, by norm_num⟩)
  have hid : 2 * ((2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12) *
          (1 + q - q ^ 4 - 2 * q ^ 9 - (6 / 5 : ℝ) * q ^ 16) -
        (2 * q ^ 3 + (65 / 8 : ℝ) * q ^ 12) *
          (1 - q - q ^ 4 + 2 * q ^ 9 - (4 / 5 : ℝ) * q ^ 16)) -
      ((1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          (2 * q + 8 * q ^ 4 + 18 * q ^ 9 + 32 * q ^ 16 + 54 * q ^ 25) -
        (1 + 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
          (2 * q - 8 * q ^ 4 + 18 * q ^ 9 - 32 * q ^ 16 + 46 * q ^ 25)) =
      q ^ 12 * (47 / 2 - (2 / 25 : ℝ) * q - (127 / 2 : ℝ) * q ^ 4 - (8 / 5 : ℝ) * q ^ 7 -
        (18 / 25 : ℝ) * q ^ 9 - 8 * q ^ 13 - 18 * q ^ 25) + (209 / 2 : ℝ) * q ^ 28 := by ring
  have hinner : 0 < 47 / 2 - (2 / 25 : ℝ) * q - (127 / 2 : ℝ) * q ^ 4 - (8 / 5 : ℝ) * q ^ 7 -
      (18 / 25 : ℝ) * q ^ 9 - 8 * q ^ 13 - 18 * q ^ 25 := by
    have hp4 := pow_lt_pow_left₀ hqb hq0.le (n := 4) (by norm_num)
    have hp7 := pow_lt_pow_left₀ hqb hq0.le (n := 7) (by norm_num)
    have hp9 := pow_lt_pow_left₀ hqb hq0.le (n := 9) (by norm_num)
    have hp13 := pow_lt_pow_left₀ hqb hq0.le (n := 13) (by norm_num)
    have hp25 := pow_lt_pow_left₀ hqb hq0.le (n := 25) (by norm_num)
    linarith
  have hpos_rhs : 0 < q ^ 12 * (47 / 2 - (2 / 25 : ℝ) * q - (127 / 2 : ℝ) * q ^ 4 -
      (8 / 5 : ℝ) * q ^ 7 - (18 / 25 : ℝ) * q ^ 9 - 8 * q ^ 13 - 18 * q ^ 25) +
      (209 / 2 : ℝ) * q ^ 28 :=
    add_pos (mul_pos (pow_pos hq0 12) hinner) (by positivity)
  linarith

private lemma inequality_string_small_part2 {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    4 * (potA2Small a (-1, 1) - potA2Small a (-1, 1 / 2)) <
      2 * deriv (fun s₁ ↦ potA2Small a (s₁, 1 / 2)) (-1) := by
  rw [potA2Small_def, potA2Small_def, deriv_potA2Small_fst ha0 (-1) (1 / 2)]
  dsimp only
  rw [neg_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring]
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨hf1_1, hf1_m1, hdf1_1, hdf1_m1, hpos_m1, hpos_dm1⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨hf2_1, hf2_m1, hf2_hp, hf2_hm⟩ := f2Small_q_four_bounds ha0 ha
  have hp_d1a := mul_lt_mul_of_pos_left_pos_right hdf1_m1.1 hf2_hp.1 hpos_dm1
    (f2Small_pos ha0 (by norm_num))
  have hp_d1b := mul_lt_mul_pos hdf1_1.2 hf2_hm.2
    (deriv_f1Small_pos ha0 ⟨by norm_num, le_rfl⟩) (f2Small_pos ha0 (by norm_num))
  have hp_f1 := mul_lt_mul_pos hf1_m1.2 hf2_1 (f1Small_pos ha0 le_rfl)
    (f2Small_pos ha0 (by norm_num))
  have hp_f2 := mul_lt_mul_pos hf1_1.2 hf2_m1 (f1Small_pos ha0 (by norm_num))
    (f2Small_pos ha0 le_rfl)
  have hp_f3 := mul_lt_mul_of_pos_left_pos_right hf1_m1.1 hf2_hp.1 hpos_m1
    (f2Small_pos ha0 (by norm_num))
  have hp_f4 := mul_lt_mul_of_pos_left_pos_right hf1_1.1 hf2_hm.1 (by positivity)
    (f2Small_pos ha0 (by norm_num))
  have hid : 2 * ((2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12) *
          (1 + q - q ^ 4 - 2 * q ^ 9 - (6 / 5 : ℝ) * q ^ 16) -
        (2 * q ^ 3 + (65 / 8 : ℝ) * q ^ 12) *
          (1 - q - q ^ 4 + 2 * q ^ 9 - (4 / 5 : ℝ) * q ^ 16)) -
      4 * (((1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          (1 + 2 * q + 2 * q ^ 4 + 2 * q ^ 9 + (11 / 5 : ℝ) * q ^ 16) +
        (1 + 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          (1 - 2 * q + 2 * q ^ 4 - 2 * q ^ 9 + (11 / 5 : ℝ) * q ^ 16)) -
        ((1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
          (1 + q - q ^ 4 - 2 * q ^ 9 - (6 / 5 : ℝ) * q ^ 16) +
        (1 + 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
          (1 - q - q ^ 4 + 2 * q ^ 9 - (6 / 5 : ℝ) * q ^ 16))) =
      q ^ 12 * (759 / 50 - (2143 / 50 : ℝ) * q ^ 4 - (8 / 5 : ℝ) * q ^ 7 -
        (1103 / 50 : ℝ) * q ^ 16) := by ring
  have hp4 := pow_lt_pow_left₀ hqb hq0.le (n := 4) (by norm_num)
  have hp7 := pow_lt_pow_left₀ hqb hq0.le (n := 7) (by norm_num)
  have hp16 := pow_lt_pow_left₀ hqb hq0.le (n := 16) (by norm_num)
  have hpos_rhs : 0 < q ^ 12 * (759 / 50 - (2143 / 50 : ℝ) * q ^ 4 - (8 / 5 : ℝ) * q ^ 7 -
      (1103 / 50 : ℝ) * q ^ 16) :=
    mul_pos (pow_pos hq0 12) (by linarith)
  linarith

private lemma inequality_string_small_part3 {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    2 * deriv (fun s₁ ↦ potA2Small a (s₁, 1 / 2)) (-1) <
      deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Small a (s₁, s₂)) (-1)) (1 / 2) := by
  rw [deriv_potA2Small_fst ha0 (-1) (1 / 2), mixed_deriv_potA2Small ha0 (-1) (1 / 2), neg_neg,
    show -(1 / 2 : ℝ) = -1 / 2 by ring]
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨_, _, hdf1_1, hdf1_m1, _, hpos_dm1⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨_, _, hf2_hp, hf2_hm⟩ := f2Small_q_four_bounds ha0 ha
  obtain ⟨_, _, _, _, _, hdf2_hp, hdf2_hm, _, _⟩ := f2Small_q_five_bounds ha0 ha
  have hp_m1 := mul_lt_mul_of_pos_left_pos_right hdf1_m1.1 hdf2_hp.1 hpos_dm1
    (deriv_f2Small_pos ha0 ⟨by norm_num, by norm_num⟩)
  have hp_m2 := mul_lt_mul_of_pos_left_pos_right hdf1_1.1 hdf2_hm.1 (by positivity)
    (deriv_f2Small_pos ha0 ⟨by norm_num, by norm_num⟩)
  have hp_d1a := mul_lt_mul_pos hdf1_m1.2 hf2_hp.2
    (deriv_f1Small_pos ha0 ⟨le_rfl, by norm_num⟩) (f2Small_pos ha0 (by norm_num))
  have hp_d1b := mul_lt_mul_of_pos_left_pos_right hdf1_1.1 hf2_hm.1 (by positivity)
    (f2Small_pos ha0 (by norm_num))
  have hid : ((2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12) *
          (2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 14 * q ^ 25) +
        (2 * q ^ 3 + (63 / 8 : ℝ) * q ^ 12) * (2 * q - 4 * q ^ 4 + 8 * q ^ 16 - 14 * q ^ 25)) -
      2 * ((2 * q ^ 3 - (63 / 8 : ℝ) * q ^ 12) *
          (1 + q - q ^ 4 - 2 * q ^ 9 - (4 / 5 : ℝ) * q ^ 16) -
        (2 * q ^ 3 + (63 / 8 : ℝ) * q ^ 12) *
          (1 - q - q ^ 4 + 2 * q ^ 9 - (6 / 5 : ℝ) * q ^ 16)) =
      q ^ 12 * (95 / 2 - (1 / 2 : ℝ) * q - (191 / 2 : ℝ) * q ^ 4 - (8 / 5 : ℝ) * q ^ 7) +
        (81 / 2 : ℝ) * q ^ 28 + (7 / 2 : ℝ) * q ^ 37 := by ring
  have hp4 := pow_lt_pow_left₀ hqb hq0.le (n := 4) (by norm_num)
  have hp7 := pow_lt_pow_left₀ hqb hq0.le (n := 7) (by norm_num)
  have hpos_rhs : 0 < q ^ 12 * (95 / 2 - (1 / 2 : ℝ) * q - (191 / 2 : ℝ) * q ^ 4 -
      (8 / 5 : ℝ) * q ^ 7) + (81 / 2 : ℝ) * q ^ 28 + (7 / 2 : ℝ) * q ^ 37 :=
    add_pos (add_pos (mul_pos (pow_pos hq0 12) (by linarith)) (by positivity)) (by positivity)
  linarith

/-- **Small-`a` Four-Point Inequality String** (Lemma `\label{inequalitystring}` for
`0 < a ≤ π²`):
`∂₂ F̃(-1, 1) < 2 ∂₁ F̃(-1, 1/2)`, `4 (F̃(-1, 1) - F̃(-1, 1/2)) < 2 ∂₁ F̃(-1, 1/2)`, and
`2 ∂₁ F̃(-1, 1/2) < ∂₂ ∂₁ F̃(-1, 1/2)`. -/
theorem inequality_string_small_a {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    deriv (fun s₂ ↦ potA2Small a (-1, s₂)) 1 <
        2 * deriv (fun s₁ ↦ potA2Small a (s₁, 1 / 2)) (-1) ∧
      4 * (potA2Small a (-1, 1) - potA2Small a (-1, 1 / 2)) <
        2 * deriv (fun s₁ ↦ potA2Small a (s₁, 1 / 2)) (-1) ∧
      2 * deriv (fun s₁ ↦ potA2Small a (s₁, 1 / 2)) (-1) <
        deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Small a (s₁, s₂)) (-1)) (1 / 2) :=
  ⟨inequality_string_small_part1 ha0 ha, inequality_string_small_part2 ha0 ha,
    inequality_string_small_part3 ha0 ha⟩

/-- **Errata Counterexample at `a = π²`**: at `a = π²` (`d = 1`),
`∂₂ ∂₁ potA2Small (π²) (-1, 1/2) < 4 * ∂₁ potA2Small (π²) (-1, 1/2)`, confirming that subtracting
`b₁ = 2 ∂₁ potA2Small a (-1, 1/2)` on the right-hand side of the four-point inequality string
reverses the inequality. -/
theorem inequality_string_printed_rhs_false_at_pi_sq :
    0 < Real.pi ^ 2 ∧ Real.pi ^ 2 ≤ Real.pi ^ 2 ∧
      deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Small (Real.pi ^ 2) (s₁, s₂)) (-1)) (1 / 2) <
        4 * deriv (fun s₁ ↦ potA2Small (Real.pi ^ 2) (s₁, 1 / 2)) (-1) := by
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  refine ⟨hpi2, le_rfl, ?_⟩
  rw [mixed_deriv_potA2Small hpi2 (-1) (1 / 2), deriv_potA2Small_fst hpi2 (-1) (1 / 2), neg_neg,
    show -(1 / 2 : ℝ) = -1 / 2 by ring]
  set q := Real.exp (-(Real.pi ^ 2 / Real.pi ^ 2) / 3)
  have hq_eq : q = Real.exp (-1 / 3) := by
    dsimp only [q]; rw [div_self hpi2.ne']
  have hq_lo : (71 / 100 : ℝ) < q := by
    rw [hq_eq]; linarith [exp_neg_one_div_three_bounds.1]
  have hq_hi : q < 72 / 100 := by
    rw [hq_eq]; linarith [exp_neg_one_div_three_bounds.2]
  have hq0 : 0 < q := by linarith
  obtain ⟨_, _, hdf1_1, hdf1_m1, _, hpos_dm1⟩ := f1Small_q_two_bounds hpi2 le_rfl
  obtain ⟨_, _, hf2_hp, hf2_hm⟩ := f2Small_q_four_bounds hpi2 le_rfl
  obtain ⟨_, _, _, _, _, hdf2_hp, hdf2_hm, _, _⟩ := f2Small_q_five_bounds hpi2 le_rfl
  have hp_d1a := mul_lt_mul_of_pos_left_pos_right hdf1_m1.1 hf2_hp.1 hpos_dm1
    (f2Small_pos hpi2 (by norm_num))
  have hp_d1b := mul_lt_mul_pos hdf1_1.2 hf2_hm.2
    (deriv_f1Small_pos hpi2 ⟨by norm_num, le_rfl⟩) (f2Small_pos hpi2 (by norm_num))
  have hp_m1 := mul_lt_mul_pos hdf1_m1.2 hdf2_hp.2
    (deriv_f1Small_pos hpi2 ⟨le_rfl, by norm_num⟩)
    (deriv_f2Small_pos hpi2 ⟨by norm_num, by norm_num⟩)
  have hp_m2 := mul_lt_mul_pos hdf1_1.2 hdf2_hm.2
    (deriv_f1Small_pos hpi2 ⟨by norm_num, le_rfl⟩)
    (deriv_f2Small_pos hpi2 ⟨by norm_num, by norm_num⟩)
  have hid : 4 * ((2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12) *
          (1 + q - q ^ 4 - 2 * q ^ 9 - (6 / 5 : ℝ) * q ^ 16) -
        (2 * q ^ 3 + (65 / 8 : ℝ) * q ^ 12) *
          (1 - q - q ^ 4 + 2 * q ^ 9 - (4 / 5 : ℝ) * q ^ 16)) -
      ((2 * q ^ 3 - (63 / 8 : ℝ) * q ^ 12) * (2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 6 * q ^ 25) +
        (2 * q ^ 3 + (65 / 8 : ℝ) * q ^ 12) * (2 * q - 4 * q ^ 4 + 8 * q ^ 16 - 6 * q ^ 25)) =
      (8 * q ^ 4 - 97 * q ^ 12 - (1 / 2 : ℝ) * q ^ 13 - (16 / 5 : ℝ) * q ^ 19 - 39 * q ^ 28) +
        129 * q ^ 16 + (3 / 2 : ℝ) * q ^ 37 := by ring
  have hlo4 : (71 / 100 : ℝ) ^ 4 < q ^ 4 :=
    pow_lt_pow_left₀ hq_lo (by norm_num) (by norm_num)
  have hhi12 := pow_lt_pow_left₀ hq_hi hq0.le (n := 12) (by norm_num)
  have hhi13 := pow_lt_pow_left₀ hq_hi hq0.le (n := 13) (by norm_num)
  have hhi19 := pow_lt_pow_left₀ hq_hi hq0.le (n := 19) (by norm_num)
  have hhi28 := pow_lt_pow_left₀ hq_hi hq0.le (n := 28) (by norm_num)
  have hpos_core : 0 < 8 * q ^ 4 - 97 * q ^ 12 - (1 / 2 : ℝ) * q ^ 13 -
      (16 / 5 : ℝ) * q ^ 19 - 39 * q ^ 28 := by linarith
  have hpos_all : 0 < (8 * q ^ 4 - 97 * q ^ 12 - (1 / 2 : ℝ) * q ^ 13 -
      (16 / 5 : ℝ) * q ^ 19 - 39 * q ^ 28) + 129 * q ^ 16 + (3 / 2 : ℝ) * q ^ 37 :=
    add_pos (add_pos hpos_core (by positivity)) (by positivity)
  linarith

/-! ### 4. Appendix C.3 — Six-Point Small-`a` Estimates (`0 < a ≤ π²`) -/

private lemma a10Small_a02Small_q_bounds {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    ((1 + 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
        (1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 - (11 / 10 : ℝ) * q ^ 25) -
      (1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
        (1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + (11 / 10 : ℝ) * q ^ 25) +
      (1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
        (2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 14 * q ^ 25)) / 2 < a10Small a ∧
    a10Small a <
      ((1 + 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          (1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 - (9 / 10 : ℝ) * q ^ 25) -
        (1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
          (1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + (9 / 10 : ℝ) * q ^ 25) +
        (1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          (2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 6 * q ^ 25)) / 2 ∧
    (4 / 9 : ℝ) * (1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
        (9 * q ^ 4 - 9 * q ^ 16 - (121 / 5 : ℝ) * q ^ 25) < a02Small a ∧
    a02Small a <
      (4 / 9 : ℝ) * (1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
        (9 * q ^ 4 - 9 * q ^ 16 - (59 / 5 : ℝ) * q ^ 25) := by
  dsimp only
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨hf1_1, hf1_m1, _, _, hpos_m1, _⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨hf2_m1, hf2_hp, hf2_hm, _, _, hdf2_hp, _, _, _⟩ := f2Small_q_five_bounds ha0 ha
  have hp1_l := mul_lt_mul_of_pos_left_pos_right hf1_1.1 hf2_hm.1 (by positivity)
    (f2Small_pos ha0 (by norm_num))
  have hp1_u := mul_lt_mul_pos hf1_1.2 hf2_hm.2 (f1Small_pos ha0 (by norm_num))
    (f2Small_pos ha0 (by norm_num))
  have hp2_l := mul_lt_mul_of_pos_left_pos_right hf1_m1.1 hf2_hp.1 hpos_m1
    (f2Small_pos ha0 (by norm_num))
  have hp2_u := mul_lt_mul_pos hf1_m1.2 hf2_hp.2 (f1Small_pos ha0 le_rfl)
    (f2Small_pos ha0 (by norm_num))
  have hp3_l := mul_lt_mul_of_pos_left_pos_right hf1_m1.1 hdf2_hp.1 hpos_m1
    (deriv_f2Small_pos ha0 ⟨by norm_num, by norm_num⟩)
  have hp3_u := mul_lt_mul_pos hf1_m1.2 hdf2_hp.2 (f1Small_pos ha0 le_rfl)
    (deriv_f2Small_pos ha0 ⟨by norm_num, by norm_num⟩)
  have ha10_rw : a10Small a =
      (f1Small a 1 * f2Small a (-1 / 2) - f1Small a (-1) * f2Small a (1 / 2) +
        f1Small a (-1) * deriv (f2Small a) (1 / 2)) / 2 := by
    rw [a10Small_def, a01Small_def]; ring
  have hinner_l : 9 * q ^ 4 - 9 * q ^ 16 - (121 / 5 : ℝ) * q ^ 25 <
      f2Small a (-1) - f2Small a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Small a) (1 / 2) := by
    linarith [hf2_m1.1, hf2_hp.2, hdf2_hp.1]
  have hinner_u : f2Small a (-1) - f2Small a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Small a) (1 / 2) <
      9 * q ^ 4 - 9 * q ^ 16 - (59 / 5 : ℝ) * q ^ 25 := by
    linarith [hf2_m1.2, hf2_hp.1, hdf2_hp.2]
  have hinner_pos : 0 < 9 * q ^ 4 - 9 * q ^ 16 - (121 / 5 : ℝ) * q ^ 25 := by
    rw [show 9 * q ^ 4 - 9 * q ^ 16 - (121 / 5 : ℝ) * q ^ 25 =
      q ^ 4 * (9 - 9 * q ^ 12 - (121 / 5 : ℝ) * q ^ 21) by ring]
    have hp12 := pow_lt_pow_left₀ hqb hq0.le (n := 12) (by norm_num)
    have hp21 := pow_lt_pow_left₀ hqb hq0.le (n := 21) (by norm_num)
    exact mul_pos (pow_pos hq0 4) (by linarith)
  have ha02_l := mul_lt_mul_pos
    (mul_lt_mul_of_pos_left hf1_m1.1 (by norm_num : (0 : ℝ) < 4 / 9)) hinner_l
    (by positivity) hinner_pos
  have ha02_u := mul_lt_mul_pos
    (mul_lt_mul_of_pos_left hf1_m1.2 (by norm_num : (0 : ℝ) < 4 / 9)) hinner_u
    (mul_pos (by norm_num) (f1Small_pos ha0 le_rfl)) (lt_trans hinner_pos hinner_l)
  rw [ha10_rw, a02Small_def]
  exact ⟨by linarith, by linarith, ha02_l, ha02_u⟩

private lemma necConds_small_part1 {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    0 < deriv (fun s₁ ↦ f1Small a s₁ * f2Small a (-1) - g6Small a (s₁, -1)) (-1) := by
  rw [deriv_f1Small_mul_f2Small_sub_g6Small_fst ha0 (-1) (-1)]
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨_, _, _, hdf1_m1, _, hpos_dm1⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨hf2_m1, _, _, _, _, _, _, _, _⟩ := f2Small_q_five_bounds ha0 ha
  obtain ⟨_, ha10_u, ha02_l, _⟩ := a10Small_a02Small_q_bounds ha0 ha
  have hp := mul_lt_mul_of_pos_left_pos_right hdf1_m1.1 hf2_m1.1 hpos_dm1
    (f2Small_pos ha0 le_rfl)
  have hrem_pos : 0 ≤ q ^ 13 * (5 - (247 / 20 : ℝ) * q ^ 3 - (617 / 90 : ℝ) * q ^ 12) +
      q ^ 19 * (6 - (4283 / 900 : ℝ) * q ^ 9) + (49 / 4 : ℝ) * q ^ 21 +
      (7253 / 2000 : ℝ) * q ^ 37 := by
    have hp3 := pow_lt_pow_left₀ hqb hq0.le (n := 3) (by norm_num)
    have hp9 := pow_lt_pow_left₀ hqb hq0.le (n := 9) (by norm_num)
    have hp12 := pow_lt_pow_left₀ hqb hq0.le (n := 12) (by norm_num)
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) (by positivity)) (by positivity)
    · exact mul_nonneg (pow_nonneg hq0.le 13) (by linarith)
    · exact mul_nonneg (pow_nonneg hq0.le 19) (by linarith)
  have hpap_pos : 0 < 2 - 2 * q ^ 2 - (2429 / 200 : ℝ) * q ^ 5 + (1123 / 100 : ℝ) * q ^ 6 := by
    refine pos_of_deriv_nonpos_on_Icc
      (hasDerivAt_four_term_poly
        (P := fun s ↦ 2 - 2 * s ^ 2 - (2429 / 200 : ℝ) * s ^ 5 + (1123 / 100 : ℝ) * s ^ 6)
        2 (-2) (-2429 / 200) (1123 / 100) 2 5 6 fun s ↦ by ring)
      hq0.le hqb.le (by norm_num) fun x hx ↦ ?_
    have hinner : 0 ≤ (12145 / 200 : ℝ) - (6738 / 100 : ℝ) * x := by linarith [hx.2]
    have hmul : 0 ≤ x ^ 4 * ((12145 / 200 : ℝ) - (6738 / 100 : ℝ) * x) :=
      mul_nonneg (pow_nonneg hx.1 4) hinner
    have hrew : (-2 : ℝ) * (2 : ℕ) * x ^ (2 - 1) + (-2429 / 200) * (5 : ℕ) * x ^ (5 - 1) +
        (1123 / 100) * (6 : ℕ) * x ^ (6 - 1) =
        -4 * x - x ^ 4 * ((12145 / 200 : ℝ) - (6738 / 100 : ℝ) * x) := by push_cast; ring
    rw [hrew]; linarith [hx.1]
  have hid : (2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12) *
        (1 - 2 * q + 2 * q ^ 4 - 2 * q ^ 9 + 2 * q ^ 16 - (21 / 10 : ℝ) * q ^ 25) -
      (((1 + 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          (1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 - (9 / 10 : ℝ) * q ^ 25) -
        (1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
          (1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + (9 / 10 : ℝ) * q ^ 25) +
        (1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          (2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 6 * q ^ 25)) / 2) +
      (4 / 9 : ℝ) * (1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
        (9 * q ^ 4 - 9 * q ^ 16 - (121 / 5 : ℝ) * q ^ 25) =
      q ^ 7 * (2 - 2 * q ^ 2 - (2429 / 200 : ℝ) * q ^ 5 + (1123 / 100 : ℝ) * q ^ 6) +
        (q ^ 13 * (5 - (247 / 20 : ℝ) * q ^ 3 - (617 / 90 : ℝ) * q ^ 12) +
          q ^ 19 * (6 - (4283 / 900 : ℝ) * q ^ 9) + (49 / 4 : ℝ) * q ^ 21 +
          (7253 / 2000 : ℝ) * q ^ 37) := by ring
  have hmain_pos : 0 < q ^ 7 *
      (2 - 2 * q ^ 2 - (2429 / 200 : ℝ) * q ^ 5 + (1123 / 100 : ℝ) * q ^ 6) :=
    mul_pos (pow_pos hq0 7) hpap_pos
  linarith

private lemma necConds_small_part2 {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    0 < deriv (fun s₁ ↦ f1Small a s₁ * f2Small a (1 / 2) - g6Small a (s₁, 1 / 2)) (-1) := by
  rw [deriv_f1Small_mul_f2Small_sub_g6Small_fst ha0 (-1) (1 / 2)]
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨_, _, _, hdf1_m1, _, hpos_dm1⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨_, hf2_hp, _, _, _, _, _, _, _⟩ := f2Small_q_five_bounds ha0 ha
  obtain ⟨_, ha10_u, _, ha02_u⟩ := a10Small_a02Small_q_bounds ha0 ha
  have hp := mul_lt_mul_of_pos_left_pos_right hdf1_m1.1 hf2_hp.1 hpos_dm1
    (f2Small_pos ha0 (by norm_num))
  have hp2 := pow_lt_pow_left₀ hqb hq0.le (n := 2) (by norm_num)
  have hp3 := pow_lt_pow_left₀ hqb hq0.le (n := 3) (by norm_num)
  have hp5 := pow_lt_pow_left₀ hqb hq0.le (n := 5) (by norm_num)
  have hp6 := pow_lt_pow_left₀ hqb hq0.le (n := 6) (by norm_num)
  have hrem_nn : 0 ≤ q ^ 16 * ((1213 / 200 : ℝ) - 12 * q ^ 3) + (49 / 4 : ℝ) * q ^ 21 +
      (587 / 90 : ℝ) * q ^ 25 + (19477 / 1800 : ℝ) * q ^ 28 + (105199 / 18000 : ℝ) * q ^ 37 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (pow_nonneg hq0.le 16) (by linarith)) (by positivity))
      (by positivity)) (by positivity)) (by positivity)
  have hid : (2 * q ^ 3 - (65 / 8 : ℝ) * q ^ 12) *
        (1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + (9 / 10 : ℝ) * q ^ 25) -
      (((1 + 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          (1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 - (9 / 10 : ℝ) * q ^ 25) -
        (1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
          (1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + (9 / 10 : ℝ) * q ^ 25) +
        (1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          (2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 6 * q ^ 25)) / 2) -
      ((4 / 9 : ℝ) * (1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
        (9 * q ^ 4 - 9 * q ^ 16 - (59 / 5 : ℝ) * q ^ 25)) / 2 =
      q ^ 7 * (8 - 2 * q ^ 2 - (2429 / 200 : ℝ) * q ^ 5 - (1629 / 200 : ℝ) * q ^ 6) +
        (q ^ 16 * ((1213 / 200 : ℝ) - 12 * q ^ 3) + (49 / 4 : ℝ) * q ^ 21 +
          (587 / 90 : ℝ) * q ^ 25 + (19477 / 1800 : ℝ) * q ^ 28 +
          (105199 / 18000 : ℝ) * q ^ 37) := by ring
  have hpap_pos : 0 < q ^ 7 *
      (8 - 2 * q ^ 2 - (2429 / 200 : ℝ) * q ^ 5 - (1629 / 200 : ℝ) * q ^ 6) :=
    mul_pos (pow_pos hq0 7) (by linarith)
  linarith

private lemma necConds_small_part3 {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    deriv (fun s₁ ↦ f1Small a s₁ * f2Small a (-1 / 2) - g6Small a (s₁, -1 / 2)) 1 < 0 := by
  rw [deriv_f1Small_mul_f2Small_sub_g6Small_fst ha0 1 (-1 / 2)]
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨_, _, hdf1_1, _, _, _⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨_, _, hf2_hm, _, _, _, _, _, _⟩ := f2Small_q_five_bounds ha0 ha
  obtain ⟨ha10_l, _, _, ha02_u⟩ := a10Small_a02Small_q_bounds ha0 ha
  have hp := mul_lt_mul_pos hdf1_1.2 hf2_hm.2
    (deriv_f1Small_pos ha0 ⟨by norm_num, le_rfl⟩) (f2Small_pos ha0 (by norm_num))
  have hrem_nn : 0 ≤ q ^ 16 * ((88 / 45 : ℝ) - q ^ 3 * ((49 / 4 : ℝ) * q ^ 2 - 4) -
      (493 / 90 : ℝ) * q ^ 9 - (62111 / 18000 : ℝ) * q ^ 21) +
      (26677 / 1800 : ℝ) * q ^ 28 := by
    have h49 := q_cubed_mul_49_4_sub_4_le hq0.le hqb.le
    have hp9 := pow_lt_pow_left₀ hqb hq0.le (n := 9) (by norm_num)
    have hp21 := pow_lt_pow_left₀ hqb hq0.le (n := 21) (by norm_num)
    exact add_nonneg (mul_nonneg (pow_nonneg hq0.le 16) (by linarith)) (by positivity)
  have hpap_pos : 0 < 2 - (2429 / 200 : ℝ) * q ^ 3 + (1621 / 200 : ℝ) * q ^ 4 +
      (7397 / 1800 : ℝ) * q ^ 7 :=
    poly_deg_3_4_7_pos hq0.le hqb.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (((1 + 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
          (1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 - (11 / 10 : ℝ) * q ^ 25) -
        (1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          (1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + (11 / 10 : ℝ) * q ^ 25) +
        (1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
          (2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 14 * q ^ 25)) / 2 -
      ((4 / 9 : ℝ) * (1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
        (9 * q ^ 4 - 9 * q ^ 16 - (59 / 5 : ℝ) * q ^ 25)) / 2) -
      (2 * q ^ 3 + (65 / 8 : ℝ) * q ^ 12) *
        (1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 - (9 / 10 : ℝ) * q ^ 25) =
      q ^ 9 * (2 - (2429 / 200 : ℝ) * q ^ 3 + (1621 / 200 : ℝ) * q ^ 4 +
        (7397 / 1800 : ℝ) * q ^ 7) +
      (q ^ 16 * ((88 / 45 : ℝ) - q ^ 3 * ((49 / 4 : ℝ) * q ^ 2 - 4) -
        (493 / 90 : ℝ) * q ^ 9 - (62111 / 18000 : ℝ) * q ^ 21) +
        (26677 / 1800 : ℝ) * q ^ 28) := by ring
  have hmain_pos : 0 < q ^ 9 * (2 - (2429 / 200 : ℝ) * q ^ 3 + (1621 / 200 : ℝ) * q ^ 4 +
      (7397 / 1800 : ℝ) * q ^ 7) := mul_pos (pow_pos hq0 9) hpap_pos
  linarith

/-- **Small-`a` Six-Point Boundary Derivative Conditions** (Lemma `\label{necConds}` for
`0 < a ≤ π²`):
`∂₁(f̃₁ f̃₂ - g̃)(-1, -1) > 0`, `∂₁(f̃₁ f̃₂ - g̃)(-1, 1/2) > 0`, and
`∂₁(f̃₁ f̃₂ - g̃)(1, -1/2) < 0`. -/
theorem necConds_small_a {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    0 < deriv (fun s₁ ↦ f1Small a s₁ * f2Small a (-1) - g6Small a (s₁, -1)) (-1) ∧
      0 < deriv (fun s₁ ↦ f1Small a s₁ * f2Small a (1 / 2) - g6Small a (s₁, 1 / 2)) (-1) ∧
      deriv (fun s₁ ↦ f1Small a s₁ * f2Small a (-1 / 2) - g6Small a (s₁, -1 / 2)) 1 < 0 :=
  ⟨necConds_small_part1 ha0 ha, necConds_small_part2 ha0 ha, necConds_small_part3 ha0 ha⟩

/-- **Stronger Small-`a` Coefficient Bound on `f1Small`** (`0 < a ≤ π²`):
`0 < f1Small a 1 - 2 * deriv (f1Small a) 1` (and specifically
`1 - 2 q^3 - (1427 / 100) q^12 < f1Small a 1 - 2 * deriv (f1Small a) 1`). -/
theorem phithirdderiv_strong_small_a {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    0 < f1Small a 1 - 2 * deriv (f1Small a) 1 := by
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨hf1_1, _, hdf1_1, _, _, _⟩ := f1Small_q_two_bounds ha0 ha
  have hp3 := pow_lt_pow_left₀ hqb hq0.le (n := 3) (by norm_num)
  have hp12 := pow_lt_pow_left₀ hqb hq0.le (n := 12) (by norm_num)
  linarith [hf1_1.1, hdf1_1.2]

/-- **Positivity of `f1Small a 1 - deriv (f1Small a) 1`** (Lemma `\label{phithirdderiv}` for
`0 < a ≤ π²`). -/
theorem phithirdderiv_small_a {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    0 < f1Small a 1 - deriv (f1Small a) 1 := by
  linarith [phithirdderiv_strong_small_a ha0 ha, deriv_f1Small_pos ha0 ⟨by norm_num, le_rfl⟩]

private lemma phiSmall_neg_half_gt {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    let uA := 2 - (2429 / 200 : ℝ) * q ^ 3 + (4879 / 600 : ℝ) * q ^ 4 + (2951 / 600 : ℝ) * q ^ 7
    0 < uA ∧ q ^ 9 * uA < phiSmall a (-1 / 2) := by
  dsimp only
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨hf1_1, hf1_m1, hdf1_1, _, _, _⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨hf2_m1, hf2_hp, hf2_hm, _, _, hdf2_hp, _, _, _⟩ := f2Small_q_five_bounds ha0 ha
  have hp3 := pow_lt_pow_left₀ hqb hq0.le (n := 3) (by norm_num)
  have hp9 := pow_lt_pow_left₀ hqb hq0.le (n := 9) (by norm_num)
  have hp12 := pow_lt_pow_left₀ hqb hq0.le (n := 12) (by norm_num)
  have huA_pos : 0 < 2 - (2429 / 200 : ℝ) * q ^ 3 + (4879 / 600 : ℝ) * q ^ 4 +
      (2951 / 600 : ℝ) * q ^ 7 :=
    poly_deg_3_4_7_pos hq0.le hqb.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2A_eq : 2 * phiSmall a (-1 / 2) =
      (f1Small a 1 - 2 * deriv (f1Small a) 1) * f2Small a (-1 / 2) +
        ((1 / 3 : ℝ) * f1Small a (-1)) * deriv (f2Small a) (1 / 2) -
        f1Small a (-1) * ((4 / 9 : ℝ) * f2Small a (-1) + (5 / 9 : ℝ) * f2Small a (1 / 2)) := by
    rw [phiSmall_def, a00Small_def, a01Small_def, a02Small_def]; ring
  have hstrong_l : 1 - 2 * q ^ 3 - (1427 / 100 : ℝ) * q ^ 12 <
      f1Small a 1 - 2 * deriv (f1Small a) 1 := by linarith [hf1_1.1, hdf1_1.2]
  have hstrong_pos : 0 < 1 - 2 * q ^ 3 - (1427 / 100 : ℝ) * q ^ 12 := by linarith
  have hpA1 := mul_lt_mul_of_pos_left_pos_right hstrong_l hf2_hm.1 hstrong_pos
    (f2Small_pos ha0 (by norm_num))
  have hpA2 := mul_lt_mul_of_pos_left_pos_right
    (mul_lt_mul_of_pos_left hf1_m1.1 (by norm_num : (0 : ℝ) < 1 / 3)) hdf2_hp.1
    (by positivity) (deriv_f2Small_pos ha0 ⟨by norm_num, by norm_num⟩)
  have hcomb_u : (4 / 9 : ℝ) * f2Small a (-1) + (5 / 9 : ℝ) * f2Small a (1 / 2) <
      (4 / 9 : ℝ) * (1 - 2 * q + 2 * q ^ 4 - 2 * q ^ 9 + 2 * q ^ 16 - (19 / 10 : ℝ) * q ^ 25) +
        (5 / 9 : ℝ) * (1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + (11 / 10 : ℝ) * q ^ 25) := by
    linarith [hf2_m1.2, hf2_hp.2]
  have hpA3 := mul_lt_mul_pos hf1_m1.2 hcomb_u (f1Small_pos ha0 le_rfl)
    (add_pos (mul_pos (by norm_num) (f2Small_pos ha0 le_rfl))
      (mul_pos (by norm_num) (f2Small_pos ha0 (by norm_num))))
  have hremA_nn : 0 ≤ q ^ 16 * ((6 / 5 : ℝ) - q ^ 3 * ((49 / 4 : ℝ) * q ^ 2 - 4) -
      (83 / 30 : ℝ) * q ^ 9) + (1163 / 120 : ℝ) * q ^ 28 + (4157 / 1200 : ℝ) * q ^ 37 := by
    have h49 := q_cubed_mul_49_4_sub_4_le hq0.le hqb.le
    exact add_nonneg (add_nonneg (mul_nonneg (pow_nonneg hq0.le 16) (by linarith))
      (by positivity)) (by positivity)
  have hidA : ((1 - 2 * q ^ 3 - (1427 / 100 : ℝ) * q ^ 12) *
          (1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 - (11 / 10 : ℝ) * q ^ 25) +
        ((1 / 3 : ℝ) * (1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12)) *
          (2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 14 * q ^ 25) -
        (1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
          ((4 / 9 : ℝ) * (1 - 2 * q + 2 * q ^ 4 - 2 * q ^ 9 + 2 * q ^ 16 -
              (19 / 10 : ℝ) * q ^ 25) +
            (5 / 9 : ℝ) * (1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + (11 / 10 : ℝ) * q ^ 25))) / 2 =
      q ^ 9 * (2 - (2429 / 200 : ℝ) * q ^ 3 + (4879 / 600 : ℝ) * q ^ 4 +
        (2951 / 600 : ℝ) * q ^ 7) +
      (q ^ 16 * ((6 / 5 : ℝ) - q ^ 3 * ((49 / 4 : ℝ) * q ^ 2 - 4) -
        (83 / 30 : ℝ) * q ^ 9) + (1163 / 120 : ℝ) * q ^ 28 +
        (4157 / 1200 : ℝ) * q ^ 37) := by ring
  exact ⟨huA_pos, by linarith⟩

private lemma deriv_phiSmall_neg_half_gt {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    let uB := (65 / 4 : ℝ) - (14309 / 450 : ℝ) * q ^ 3
    0 < uB ∧ -(q ^ 13 * uB) < deriv (phiSmall a) (-1 / 2) := by
  dsimp only
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨_, _, hdf1_1, _, _, _⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨_, _, _, _, _, _, hdf2_hm, _, _⟩ := f2Small_q_five_bounds ha0 ha
  obtain ⟨_, _, ha02_l, _⟩ := a10Small_a02Small_q_bounds ha0 ha
  have hp3 := pow_lt_pow_left₀ hqb hq0.le (n := 3) (by norm_num)
  have hp9 := pow_lt_pow_left₀ hqb hq0.le (n := 9) (by norm_num)
  have hp12 := pow_lt_pow_left₀ hqb hq0.le (n := 12) (by norm_num)
  have hB_eq : deriv (phiSmall a) (-1 / 2) =
      a02Small a - deriv (f1Small a) 1 * deriv (f2Small a) (-1 / 2) := by
    rw [deriv_phiSmall ha0 (-1 / 2), a01Small_eq ha0]; ring
  have hpB := mul_lt_mul_pos hdf1_1.2 hdf2_hm.2
    (deriv_f1Small_pos ha0 ⟨by norm_num, le_rfl⟩)
    (deriv_f2Small_pos ha0 ⟨by norm_num, by norm_num⟩)
  have hremB_nn : 0 ≤ q ^ 16 * ((208 / 45 : ℝ) - 8 * q ^ 3 - (484 / 45 : ℝ) * q ^ 9 -
      (8867 / 225 : ℝ) * q ^ 12) + (13727 / 500 : ℝ) * q ^ 37 :=
    add_nonneg (mul_nonneg (pow_nonneg hq0.le 16) (by linarith)) (by positivity)
  have hidB : (4 / 9 : ℝ) * (1 - 2 * q ^ 3 + (99 / 50 : ℝ) * q ^ 12) *
        (9 * q ^ 4 - 9 * q ^ 16 - (121 / 5 : ℝ) * q ^ 25) -
      (2 * q ^ 3 + (65 / 8 : ℝ) * q ^ 12) * (2 * q - 4 * q ^ 4 + 8 * q ^ 16 - 6 * q ^ 25) =
      -(q ^ 13 * ((65 / 4 : ℝ) - (14309 / 450 : ℝ) * q ^ 3)) +
        (q ^ 16 * ((208 / 45 : ℝ) - 8 * q ^ 3 - (484 / 45 : ℝ) * q ^ 9 -
          (8867 / 225 : ℝ) * q ^ 12) + (13727 / 500 : ℝ) * q ^ 37) := by ring
  refine ⟨by linarith, ?_⟩
  rw [hB_eq]; linarith

private lemma iteratedDeriv_two_phiSmall_neg_half_gt {a : ℝ} (ha0 : 0 < a)
    (ha : a ≤ Real.pi ^ 2) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    let uC := 16 - 24 * q ^ 2 - (9377 / 225 : ℝ) * q ^ 9 - (688 / 45 : ℝ) * q ^ 12 +
      (3687 / 25 : ℝ) * q ^ 14
    0 < uC ∧ q ^ 7 * uC < iteratedDeriv 2 (phiSmall a) (-1 / 2) := by
  dsimp only
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨hf1_1, _, hdf1_1, _, _, _⟩ := f1Small_q_two_bounds ha0 ha
  obtain ⟨_, _, _, _, _, _, _, _, hddf2_hm⟩ := f2Small_q_five_bounds ha0 ha
  obtain ⟨_, _, _, ha02_u⟩ := a10Small_a02Small_q_bounds ha0 ha
  have hp2 := pow_lt_pow_left₀ hqb hq0.le (n := 2) (by norm_num)
  have hp3 := pow_lt_pow_left₀ hqb hq0.le (n := 3) (by norm_num)
  have hp9 := pow_lt_pow_left₀ hqb hq0.le (n := 9) (by norm_num)
  have hp12 := pow_lt_pow_left₀ hqb hq0.le (n := 12) (by norm_num)
  have huC_pos : 0 < 16 - 24 * q ^ 2 - (9377 / 225 : ℝ) * q ^ 9 - (688 / 45 : ℝ) * q ^ 12 +
      (3687 / 25 : ℝ) * q ^ 14 := by
    have h14 : 0 < (3687 / 25 : ℝ) * q ^ 14 := by positivity
    linarith
  have hf1_sub_l : 1 - (1229 / 200 : ℝ) * q ^ 12 < f1Small a 1 - deriv (f1Small a) 1 := by
    linarith [hf1_1.1, hdf1_1.2]
  have hf1_sub_pos : 0 < 1 - (1229 / 200 : ℝ) * q ^ 12 := by linarith
  have hpC := mul_lt_mul_of_pos_left_pos_right hf1_sub_l hddf2_hm.1 hf1_sub_pos
    (iteratedDeriv_f2Small_pos ha0 2 ⟨by norm_num, by norm_num⟩)
  have hremC_nn : 0 ≤ (16 / 45 : ℝ) * q ^ 16 * (1 - 2 * q ^ 3) +
      q ^ 25 * ((2047 / 45 : ℝ) - (23206 / 225 : ℝ) * q ^ 3 -
        (1744987 / 9000 : ℝ) * q ^ 12) :=
    add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (pow_nonneg hq0.le 25) (by linarith))
  have hidC : (1 - (1229 / 200 : ℝ) * q ^ 12) *
        (8 * q ^ 4 - 24 * q ^ 9 + 16 * q ^ 16 + 35 * q ^ 25) -
      2 * ((4 / 9 : ℝ) * (1 - 2 * q ^ 3 + (101 / 50 : ℝ) * q ^ 12) *
        (9 * q ^ 4 - 9 * q ^ 16 - (59 / 5 : ℝ) * q ^ 25)) =
      q ^ 7 * (16 - 24 * q ^ 2 - (9377 / 225 : ℝ) * q ^ 9 - (688 / 45 : ℝ) * q ^ 12 +
        (3687 / 25 : ℝ) * q ^ 14) +
      ((16 / 45 : ℝ) * q ^ 16 * (1 - 2 * q ^ 3) +
        q ^ 25 * ((2047 / 45 : ℝ) - (23206 / 225 : ℝ) * q ^ 3 -
          (1744987 / 9000 : ℝ) * q ^ 12)) := by ring
  refine ⟨huC_pos, ?_⟩
  rw [iteratedDeriv_two_phiSmall ha0 (-1 / 2)]; linarith

private lemma abc_discriminant_poly_pos {q : ℝ} (hq0 : 0 < q) (hqb : q < 43 / 60) :
    let uA := 2 - (2429 / 200 : ℝ) * q ^ 3 + (4879 / 600 : ℝ) * q ^ 4 + (2951 / 600 : ℝ) * q ^ 7
    let uB := (65 / 4 : ℝ) - (14309 / 450 : ℝ) * q ^ 3
    let uC := 16 - 24 * q ^ 2 - (9377 / 225 : ℝ) * q ^ 9 - (688 / 45 : ℝ) * q ^ 12 +
      (3687 / 25 : ℝ) * q ^ 14
    4 * q ^ 6 * uB < uC ∧ q ^ 4 * uB < 8 * uA := by
  dsimp only
  constructor
  · have hp3 := pow_lt_pow_left₀ hqb hq0.le (n := 3) (by norm_num)
    have hrem : 0 ≤ q ^ 9 * ((1466 / 225 : ℝ) - (688 / 45 : ℝ) * q ^ 3) :=
      mul_nonneg (pow_nonneg hq0.le 9) (by linarith)
    have hred_pos : 0 < 16 - 24 * q ^ 2 - 65 * q ^ 6 + 79 * q ^ 9 + (3687 / 25 : ℝ) * q ^ 14 := by
      let P : ℝ → ℝ :=
        fun s ↦ 16 - 24 * s ^ 2 - 65 * s ^ 6 + 79 * s ^ 9 + (3687 / 25 : ℝ) * s ^ 14
      let P' : ℝ → ℝ := fun s ↦ -48 * s - 390 * s ^ 5 + 711 * s ^ 8 + (51618 / 25 : ℝ) * s ^ 13
      have hderiv : ∀ x, HasDerivAt P (P' x) x := fun x ↦ by
        have h := hasDerivAt_four_term_poly
          (P := fun s ↦ 16 - 24 * s ^ 2 - 65 * s ^ 6 + 79 * s ^ 9)
          16 (-24) (-65) 79 2 6 9 (fun s ↦ by ring) x
        have h14 := (hasDerivAt_pow 14 x).const_mul (3687 / 25 : ℝ)
        exact (h.add h14).congr_deriv (by dsimp only [P']; push_cast; ring)
      refine pos_of_deriv_nonpos_on_Icc hderiv hq0.le hqb.le (by dsimp only [P]; norm_num)
        fun x hx ↦ ?_
      have hx3 : x ^ 3 ≤ (43 / 60 : ℝ) ^ 3 := pow_le_pow_left₀ hx.1 hx.2 3
      have hx4 : x ^ 4 ≤ (43 / 60 : ℝ) ^ 4 := pow_le_pow_left₀ hx.1 hx.2 4
      have hx8 : x ^ 8 ≤ (43 / 60 : ℝ) ^ 8 := pow_le_pow_left₀ hx.1 hx.2 8
      have hmid : 390 - 711 * x ^ 3 - (51618 / 25 : ℝ) * x ^ 8 ≥ -16 := by linarith
      have hprod : x ^ 4 * (390 - 711 * x ^ 3 - (51618 / 25 : ℝ) * x ^ 8) ≥
          -16 * (43 / 60 : ℝ) ^ 4 := by
        nlinarith [pow_nonneg hx.1 4]
      have hrew : P' x = -x * (48 + x ^ 4 * (390 - 711 * x ^ 3 - (51618 / 25 : ℝ) * x ^ 8)) := by
        dsimp only [P']; ring
      rw [hrew]; nlinarith [hx.1]
    have hid : (16 - 24 * q ^ 2 - (9377 / 225 : ℝ) * q ^ 9 - (688 / 45 : ℝ) * q ^ 12 +
          (3687 / 25 : ℝ) * q ^ 14) -
        4 * q ^ 6 * ((65 / 4 : ℝ) - (14309 / 450 : ℝ) * q ^ 3) =
        (16 - 24 * q ^ 2 - 65 * q ^ 6 + 79 * q ^ 9 + (3687 / 25 : ℝ) * q ^ 14) +
          q ^ 9 * ((1466 / 225 : ℝ) - (688 / 45 : ℝ) * q ^ 3) := by ring
    linarith
  · have hL2 : 0 < 16 - (2429 / 25 : ℝ) * q ^ 3 + (14641 / 300 : ℝ) * q ^ 4 +
        (6403 / 90 : ℝ) * q ^ 7 :=
      poly_deg_3_4_7_pos hq0.le hqb.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : 8 * (2 - (2429 / 200 : ℝ) * q ^ 3 + (4879 / 600 : ℝ) * q ^ 4 +
          (2951 / 600 : ℝ) * q ^ 7) -
        q ^ 4 * ((65 / 4 : ℝ) - (14309 / 450 : ℝ) * q ^ 3) =
        16 - (2429 / 25 : ℝ) * q ^ 3 + (14641 / 300 : ℝ) * q ^ 4 +
          (6403 / 90 : ℝ) * q ^ 7 := by ring
    linarith

/-- **Quadratic Taylor Discriminant Bound on `phiSmall`** (Lemma `\label{ABCLemma}` for
`0 < a ≤ π²`): for `A = phiSmall a (-1/2)`, `B = deriv (phiSmall a) (-1/2)`, and
`C = iteratedDeriv 2 (phiSmall a) (-1/2)`, we have `0 < A`, `0 < C`, and if `B < 0` then
`B ^ 2 - 2 * A * C < 0`. -/
theorem ABCLemma_small_a {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    let A := phiSmall a (-1 / 2)
    let B := deriv (phiSmall a) (-1 / 2)
    let C := iteratedDeriv 2 (phiSmall a) (-1 / 2)
    0 < A ∧ 0 < C ∧ (B < 0 → B ^ 2 - 2 * A * C < 0) := by
  dsimp only
  set q := Real.exp (-(Real.pi ^ 2 / a) / 3)
  obtain ⟨hq0, -, hqb⟩ := q_small_bounds ha0 ha
  obtain ⟨huA_pos, hA_gt⟩ := phiSmall_neg_half_gt ha0 ha
  obtain ⟨huB_pos, hB_gt⟩ := deriv_phiSmall_neg_half_gt ha0 ha
  obtain ⟨huC_pos, hC_gt⟩ := iteratedDeriv_two_phiSmall_neg_half_gt ha0 ha
  obtain ⟨hL1, hL2⟩ := abc_discriminant_poly_pos hq0 hqb
  set uA := 2 - (2429 / 200 : ℝ) * q ^ 3 + (4879 / 600 : ℝ) * q ^ 4 + (2951 / 600 : ℝ) * q ^ 7
  set uB := (65 / 4 : ℝ) - (14309 / 450 : ℝ) * q ^ 3
  set uC := 16 - 24 * q ^ 2 - (9377 / 225 : ℝ) * q ^ 9 - (688 / 45 : ℝ) * q ^ 12 +
    (3687 / 25 : ℝ) * q ^ 14
  have hAl_pos : 0 < q ^ 9 * uA := mul_pos (pow_pos hq0 9) huA_pos
  have hCl_pos : 0 < q ^ 7 * uC := mul_pos (pow_pos hq0 7) huC_pos
  refine ⟨lt_trans hAl_pos hA_gt, lt_trans hCl_pos hC_gt, fun hB_neg ↦ ?_⟩
  have hB_sq : deriv (phiSmall a) (-1 / 2) ^ 2 < (q ^ 13 * uB) ^ 2 := by
    nlinarith [mul_pos (pow_pos hq0 13) huB_pos]
  have hdisc_l : (4 * q ^ 6 * uB) * (q ^ 4 * uB) < uC * (8 * uA) :=
    mul_lt_mul_pos hL1 hL2 (mul_pos (by positivity) huB_pos) (mul_pos (pow_pos hq0 4) huB_pos)
  have hBl_sq : (q ^ 13 * uB) ^ 2 < 2 * (q ^ 9 * uA) * (q ^ 7 * uC) := by
    have hmul := mul_lt_mul_of_pos_left hdisc_l (show 0 < q ^ 16 / 4 by positivity)
    linarith [show q ^ 16 / 4 * ((4 * q ^ 6 * uB) * (q ^ 4 * uB)) = (q ^ 13 * uB) ^ 2 by ring,
      show q ^ 16 / 4 * (uC * (8 * uA)) = 2 * (q ^ 9 * uA) * (q ^ 7 * uC) by ring]
  have hAC : 2 * (q ^ 9 * uA) * (q ^ 7 * uC) <
      2 * phiSmall a (-1 / 2) * iteratedDeriv 2 (phiSmall a) (-1 / 2) := by
    have hp := mul_lt_mul_pos hA_gt hC_gt hAl_pos hCl_pos
    linarith
  linarith

end Papers.arxiv_2307_15822
