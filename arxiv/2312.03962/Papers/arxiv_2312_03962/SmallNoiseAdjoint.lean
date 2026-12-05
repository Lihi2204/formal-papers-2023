module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.SmallNoiseFlow

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Small-Noise First and Second Adjoint PDE Profiles

Formalizes the two-order small-noise adjoint functions `hopfSmallNoiseF1` (`F₀`) and
`hopfSmallNoiseF2` (`F₂`) on `(0, ∞) × AddCircle π`, their smoothness away from `hopfUnstablePsi`,
improper integral representations along `hopfDetFlow`, and exact transport PDEs
`L₀ F₀ = Q` and `L₀ F₂ + L₂ F₀ = (a² + b²) / (2 μ a)` (`arXiv:2312.03962`, Section 9).

## Main declarations
- `Papers.«arxiv-2312.03962».hopfSmallNoiseF1` ,
  `Papers.«arxiv-2312.03962».hopfGen0_hopfSmallNoiseF1` ,
  `Papers.«arxiv-2312.03962».hopfGen2_hopfSmallNoiseF1_mk`,
  `Papers.«arxiv-2312.03962».hopfGen2_hopfSmallNoiseF1_stable`,
  `Papers.«arxiv-2312.03962».integral_Ioi_hopfQ_hopfDetFlow`.
- `Papers.«arxiv-2312.03962».hopfRadialKernelI1`, `Papers.«arxiv-2312.03962».hopfSmallNoiseF2`,
  `Papers.«arxiv-2312.03962».hopfSmallNoiseF2_eq_compact`,
  `Papers.«arxiv-2312.03962».hopfSmallNoiseF2_eq_Ioi`,
  `Papers.«arxiv-2312.03962».hopfGen0_hopfSmallNoiseF2_add_hopfGen2_hopfSmallNoiseF1`.

## Source correspondence
- `StocHopf_Bax.tex`, Section 9: `\eqref{lambda0}`–`\eqref{adj2}`.

## Formalization notes
- `StocHopf_Bax.tex` line 1323 (`\label{lambda2}`): `$\psi_0$` denotes `$\pi/2$`.
- `StocHopf_Bax.tex` line 1406: `$-\lambda_1$` is a typographical slip for `$-\lambda_2$`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

noncomputable section

namespace Papers.arxiv_2312_03962

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-! ### Part 2: First small-noise adjoint `hopfSmallNoiseF1` (`F₀`, `\eqref{F0}`, `\eqref{adj}`) -/

/-- First small-noise adjoint `F₀(r, ψ) = log r - (1/2) log((b cos ψ + a sin ψ)²)`
on `(0, ∞) × AddCircle π` (totalized to `log r` along `ψ = hopfUnstablePsi a b`). -/
def hopfSmallNoiseF1 (a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  Real.log p.1.1 - (1 / 2 : ℝ) * Real.log (hopfWeightSq a b p.2)

/-- Definitional expansion of `hopfSmallNoiseF1`. -/
theorem hopfSmallNoiseF1_def (a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfSmallNoiseF1 a b p = Real.log p.1.1 - (1 / 2 : ℝ) * Real.log (hopfWeightSq a b p.2) := rfl

/-- Evaluation of `hopfSmallNoiseF1` at `(r, (θ : AddCircle Real.pi))`. -/
@[simp, grind =] theorem hopfSmallNoiseF1_mk (a b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfSmallNoiseF1 a b (r, (θ : AddCircle Real.pi)) =
      Real.log r.1 - (1 / 2 : ℝ) * Real.log ((b * Real.cos θ + a * Real.sin θ) ^ 2) := rfl

/-- Equivalent absolute-value form `log r - log |b cos θ + a sin θ|` of `hopfSmallNoiseF1`. -/
theorem hopfSmallNoiseF1_mk_abs (a b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfSmallNoiseF1 a b (r, (θ : AddCircle Real.pi)) =
      Real.log r.1 - Real.log |b * Real.cos θ + a * Real.sin θ| := by
  rw [hopfSmallNoiseF1_mk, ← sq_abs (b * Real.cos θ + a * Real.sin θ), Real.log_pow]; ring

/-- Continuity of `hopfSmallNoiseF1 a b` away from `hopfUnstablePsi a b` (`0 < a`). -/
theorem continuousAt_hopfSmallNoiseF1 {a : ℝ} (ha : 0 < a) (b : ℝ)
    {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi} (hp : p.2 ≠ hopfUnstablePsi a b) :
    ContinuousAt (hopfSmallNoiseF1 a b) p := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with | h θ =>
    have hW : hopfWeightSq a b (θ : AddCircle Real.pi) ≠ 0 := by
      rw [hopfWeightSq_mk]; exact pow_ne_zero 2 ((b_cos_add_a_sin_ne_zero_iff ha b θ).mpr hp)
    change ContinuousAt (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      Real.log q.1.1 - (1 / 2 : ℝ) * Real.log (hopfWeightSq a b q.2)) (r, (θ : AddCircle Real.pi))
    have h_r : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ q.1.1)
        (r, (θ : AddCircle Real.pi)) := (continuous_subtype_val.comp continuous_fst).continuousAt
    have h_w : ContinuousAt (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ hopfWeightSq a b q.2)
        (r, (θ : AddCircle Real.pi)) :=
      ((continuous_hopfWeightSq a b).comp continuous_snd).continuousAt
    exact (h_r.log r.2.ne').sub (continuousAt_const.mul (h_w.log hW))

/-- Smoothness (`C^∞`) of the half-plane lift of `hopfSmallNoiseF1 a b` away from
`hopfUnstablePsi a b` (`0 < a`). -/
theorem contDiffOn_hopfLift_hopfSmallNoiseF1 {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ ↦
        if hr : 0 < q.1 then hopfSmallNoiseF1 a b (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0)
      {q : ℝ × ℝ | 0 < q.1 ∧ (q.2 : AddCircle Real.pi) ≠ hopfUnstablePsi a b} := by
  let g : ℝ × ℝ → ℝ :=
    fun q ↦ Real.log q.1 - (1 / 2 : ℝ) * Real.log ((b * Real.cos q.2 + a * Real.sin q.2) ^ 2)
  refine ContDiffOn.congr (f := g) ?_
    (fun q (hq : 0 < q.1 ∧ _) ↦ by simp [hq.1, g, hopfSmallNoiseF1_mk])
  exact (ContDiffOn.log contDiff_fst.contDiffOn fun q (hq : 0 < q.1 ∧ _) ↦ hq.1.ne').sub
    (contDiffOn_const.mul (ContDiffOn.log (by fun_prop) fun q (hq : 0 < q.1 ∧ _) ↦
      pow_ne_zero 2 ((b_cos_add_a_sin_ne_zero_iff ha b q.2).mpr hq.2)))

/-- Negative witness: for `0 < a`, `hopfSmallNoiseF1 a b` is NOT globally `IsHopfSmooth n`. -/
theorem not_isHopfSmooth_hopfSmallNoiseF1 {a : ℝ} (ha : 0 < a) (b : ℝ) (n : WithTop ℕ∞) :
    ¬ IsHopfSmooth n (hopfSmallNoiseF1 a b) := by
  intro hs; let r₁ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩; let θ₀ := Real.arctan (-b / a)
  let seq : ℕ → Set.Ioi (0 : ℝ) × AddCircle Real.pi :=
    fun k ↦ (r₁, ((θ₀ + 1 / ((k : ℝ) + 1) : ℝ) : AddCircle Real.pi))
  have hθ_lim : Tendsto (fun k : ℕ ↦ θ₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 θ₀) := by
    simpa using (tendsto_const_nhds (x := θ₀)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim := (hs.continuous.tendsto (r₁, hopfUnstablePsi a b)).comp
    (tendsto_const_nhds.prodMk_nhds (by
      rw [hopfUnstablePsi_def]
      exact QuotientAddGroup.continuous_mk.continuousAt.tendsto.comp hθ_lim))
  have hval0 : hopfSmallNoiseF1 a b (r₁, hopfUnstablePsi a b) = 0 := by
    rw [hopfUnstablePsi_def, hopfSmallNoiseF1_mk]
    have hW : b * Real.cos θ₀ + a * Real.sin θ₀ = 0 := by
      rw [b_cos_add_a_sin_eq_sqrt_mul_sin ha]; simp [θ₀]
    simp [r₁, θ₀, hW]
  rw [hval0] at hlim
  have hlarge : ∀ᶠ k in atTop, 1 < hopfSmallNoiseF1 a b (seq k) := by
    let C := Real.sqrt (a ^ 2 + b ^ 2)
    have hC : 0 < C := Real.sqrt_pos.mpr (by positivity : 0 < a ^ 2 + b ^ 2)
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < min (1 / (C * 2 * Real.exp 1)) 1))] with k hk
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hk
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((lt_min_iff.mp hk).2.trans (by linarith [Real.two_le_pi]))
    have hW_abs : |b * Real.cos (θ₀ + 1 / ((k : ℝ) + 1)) + a * Real.sin (θ₀ + 1 / ((k : ℝ) + 1))| =
        C * Real.sin (1 / ((k : ℝ) + 1)) := by
      rw [b_cos_add_a_sin_eq_sqrt_mul_sin ha, show θ₀ + 1 / ((k : ℝ) + 1) - Real.arctan (-b / a) =
        1 / ((k : ℝ) + 1) by dsimp only [θ₀]; ring, abs_mul, abs_of_nonneg hC.le,
        abs_of_pos hsin_pos]
    have hW_lt : C * Real.sin (1 / ((k : ℝ) + 1)) < Real.exp (-1) := by
      have h1 := mul_lt_mul_of_pos_left
        (Real.sin_lt (by positivity : 0 < (1 : ℝ) / ((k : ℝ) + 1))) hC
      have h2 := mul_lt_mul_of_pos_left (lt_min_iff.mp hk).1 hC
      have h3 : C * (1 / (C * 2 * Real.exp 1)) = Real.exp (-1) / 2 := by
        rw [Real.exp_neg 1]; field_simp [hC.ne']
      linarith [Real.exp_pos (-1)]
    dsimp only [seq]; rw [hopfSmallNoiseF1_mk_abs, hW_abs, show Real.log r₁.1 = 0 by simp [r₁],
      zero_sub, lt_neg, ← Real.log_exp (-1)]
    exact Real.log_lt_log (mul_pos hC hsin_pos) hW_lt
  obtain ⟨k, hk1, hk2⟩ :=
    ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and hlarge).exists
  dsimp only [Function.comp_apply] at hk1; linarith

/-- First radial derivative `∂_r F₀ = 1 / r` everywhere on `(0, ∞) × AddCircle π`. -/
@[simp] theorem partialR_hopfSmallNoiseF1 (a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    partialR (hopfSmallNoiseF1 a b) p = 1 / p.1.1 := by
  rw [partialR_def]
  have hev : (fun r : ℝ ↦ if hr : 0 < r then hopfSmallNoiseF1 a b (⟨r, hr⟩, p.2) else 0) =ᶠ[𝓝 p.1.1]
      fun r : ℝ ↦ Real.log r - (1 / 2 : ℝ) * Real.log (hopfWeightSq a b p.2) := by
    filter_upwards [isOpen_Ioi.mem_nhds p.1.2] with r (hr : 0 < r)
    rw [dite_eq_left_of_eq_true (eq_true hr), hopfSmallNoiseF1_def]
  rw [hev.deriv_eq]; simp [((Real.hasDerivAt_log p.1.2.ne').sub_const _).deriv, one_div]

/-- Second radial derivative `∂_{rr} F₀ = -1 / r²` everywhere on `(0, ∞) × AddCircle π`. -/
@[simp] theorem partialRR_hopfSmallNoiseF1 (a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    partialRR (hopfSmallNoiseF1 a b) p = -(1 / p.1.1 ^ 2) := by
  rw [partialRR_def]
  have hev : (fun r : ℝ ↦ if hr : 0 < r then partialR (hopfSmallNoiseF1 a b) (⟨r, hr⟩, p.2) else 0)
      =ᶠ[𝓝 p.1.1] fun r : ℝ ↦ 1 / r := by
    filter_upwards [isOpen_Ioi.mem_nhds p.1.2] with r (hr : 0 < r)
    rw [dite_eq_left_of_eq_true (eq_true hr), partialR_hopfSmallNoiseF1]
  rw [hev.deriv_eq]; simp [(hasDerivAt_inv p.1.2.ne').deriv, one_div]

private lemma hasDerivAt_hopfSmallNoiseF1_angle {a : ℝ} (ha : 0 < a) (b : ℝ)
    (r : Set.Ioi (0 : ℝ)) {θ : ℝ} (hθ : (θ : AddCircle Real.pi) ≠ hopfUnstablePsi a b) :
    HasDerivAt (fun φ : ℝ ↦ hopfSmallNoiseF1 a b (r, (φ : AddCircle Real.pi)))
      ((b * Real.sin θ - a * Real.cos θ) / (b * Real.cos θ + a * Real.sin θ)) θ := by
  rw [show (fun φ : ℝ ↦ hopfSmallNoiseF1 a b (r, (φ : AddCircle Real.pi))) =
    fun φ : ℝ ↦ Real.log r.1 - (1 / 2 : ℝ) * Real.log ((b * Real.cos φ + a * Real.sin φ) ^ 2) from
    funext fun φ ↦ hopfSmallNoiseF1_mk a b r φ]
  have hW_ne := (b_cos_add_a_sin_ne_zero_iff ha b θ).mpr hθ
  have hW_deriv : HasDerivAt (fun φ : ℝ ↦ b * Real.cos φ + a * Real.sin φ)
      (-b * Real.sin θ + a * Real.cos θ) θ :=
    (((Real.hasDerivAt_cos θ).const_mul b).fun_add
      ((Real.hasDerivAt_sin θ).const_mul a)).congr_deriv (by ring)
  have hWsq_deriv : HasDerivAt (fun φ : ℝ ↦ (b * Real.cos φ + a * Real.sin φ) ^ 2)
      (2 * (b * Real.cos θ + a * Real.sin θ) * (-b * Real.sin θ + a * Real.cos θ)) θ := by
    simpa [mul_assoc] using hW_deriv.fun_pow 2
  refine ((hasDerivAt_const θ (Real.log r.1)).fun_sub
    ((hWsq_deriv.log (pow_ne_zero 2 hW_ne)).const_mul (1 / 2 : ℝ))).congr_deriv ?_
  field_simp [hW_ne]; ring

/-- First angular derivative `∂_ψ F₀ = (b sin ψ - a cos ψ) / (b cos ψ + a sin ψ)` off `ψ_*`. -/
theorem partialPsi_hopfSmallNoiseF1_mk {a : ℝ} (ha : 0 < a) (b : ℝ) (r : Set.Ioi (0 : ℝ)) {θ : ℝ}
    (hθ : (θ : AddCircle Real.pi) ≠ hopfUnstablePsi a b) :
    partialPsi (hopfSmallNoiseF1 a b) (r, (θ : AddCircle Real.pi)) =
      (b * Real.sin θ - a * Real.cos θ) / (b * Real.cos θ + a * Real.sin θ) := by
  rw [partialPsi_mk]; exact (hasDerivAt_hopfSmallNoiseF1_angle ha b r hθ).deriv

/-- Second angular derivative `∂_{ψψ} F₀ = (a² + b²) / (b cos ψ + a sin ψ)²` off `ψ_*`. -/
theorem partialPsiPsi_hopfSmallNoiseF1_mk {a : ℝ} (ha : 0 < a) (b : ℝ) (r : Set.Ioi (0 : ℝ)) {θ : ℝ}
    (hθ : (θ : AddCircle Real.pi) ≠ hopfUnstablePsi a b) :
    partialPsiPsi (hopfSmallNoiseF1 a b) (r, (θ : AddCircle Real.pi)) =
      (a ^ 2 + b ^ 2) / (b * Real.cos θ + a * Real.sin θ) ^ 2 := by
  rw [partialPsiPsi_mk]
  have hev : deriv (fun φ : ℝ ↦ hopfSmallNoiseF1 a b (r, (φ : AddCircle Real.pi))) =ᶠ[𝓝 θ]
      fun φ : ℝ ↦ (b * Real.sin φ - a * Real.cos φ) / (b * Real.cos φ + a * Real.sin φ) := by
    filter_upwards [(isOpen_ne.preimage QuotientAddGroup.continuous_mk).mem_nhds hθ] with φ hφ
    exact (hasDerivAt_hopfSmallNoiseF1_angle ha b r hφ).deriv
  rw [hev.deriv_eq]
  have hW_ne := (b_cos_add_a_sin_ne_zero_iff ha b θ).mpr hθ
  have hnum : HasDerivAt (fun φ : ℝ ↦ b * Real.sin φ - a * Real.cos φ)
      (b * Real.cos θ + a * Real.sin θ) θ :=
    (((Real.hasDerivAt_sin θ).const_mul b).fun_sub
      ((Real.hasDerivAt_cos θ).const_mul a)).congr_deriv (by ring)
  have hden : HasDerivAt (fun φ : ℝ ↦ b * Real.cos φ + a * Real.sin φ)
      (-b * Real.sin θ + a * Real.cos θ) θ :=
    (((Real.hasDerivAt_cos θ).const_mul b).fun_add
      ((Real.hasDerivAt_sin θ).const_mul a)).congr_deriv (by ring)
  refine (hnum.fun_div hden hW_ne).deriv.trans ?_
  rw [show (b * Real.cos θ + a * Real.sin θ) * (b * Real.cos θ + a * Real.sin θ) -
      (b * Real.sin θ - a * Real.cos θ) * (-b * Real.sin θ + a * Real.cos θ) = a ^ 2 + b ^ 2 from by
    linear_combination (a ^ 2 + b ^ 2) * Real.cos_sq_add_sin_sq θ]

/-- Exact first-order transport PDE `L₀ F₀ = Q` away from `hopfUnstablePsi a b`. -/
theorem hopfGen0_hopfSmallNoiseF1 (μ : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi} (hp : p.2 ≠ hopfUnstablePsi a b) :
    hopfGen0 μ a b (hopfSmallNoiseF1 a b) p = hopfQ μ a b p := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    have hW_ne := (b_cos_add_a_sin_ne_zero_iff ha b θ).mpr hp
    change hopfGen0 μ a b (hopfSmallNoiseF1 a b) (r, (θ : AddCircle Real.pi)) =
      hopfQ μ a b (r, (θ : AddCircle Real.pi))
    rw [hopfGen0_apply, partialR_hopfSmallNoiseF1, partialPsi_hopfSmallNoiseF1_mk ha b r hp,
      hopfPsiDrift_mk, hopfQ_mk_eq_cos_mul,
      show (μ * r.1 - a * r.1 ^ 3) * (1 / r.1) = μ - a * r.1 ^ 2 by field_simp [r.2.ne'],
      mul_assoc (2 * r.1 ^ 2 * Real.cos θ) (b * Real.cos θ + a * Real.sin θ),
      mul_div_cancel₀ _ hW_ne]

/-- Explicit closed-form expression for `L₂ F₀` away from `hopfUnstablePsi a b` (`0 < a`). -/
theorem hopfGen2_hopfSmallNoiseF1_mk {a : ℝ} (ha : 0 < a) (b : ℝ) (r : Set.Ioi (0 : ℝ)) {θ : ℝ}
    (hθ : (θ : AddCircle Real.pi) ≠ hopfUnstablePsi a b) :
    hopfGen2 (hopfSmallNoiseF1 a b) (r, (θ : AddCircle Real.pi)) =
      (a ^ 2 + b ^ 2) / (2 * r.1 ^ 2 * (b * Real.cos θ + a * Real.sin θ) ^ 2) := by
  have hW_ne := (b_cos_add_a_sin_ne_zero_iff ha b θ).mpr hθ
  rw [hopfGen2_apply, partialR_hopfSmallNoiseF1, partialRR_hopfSmallNoiseF1,
    partialPsiPsi_hopfSmallNoiseF1_mk ha b r hθ]; field_simp [r.2.ne', hW_ne]; ring

/-- Evaluation of `L₂ F₀` at the attracting fixed point:
`L₂ F₀(√(μ/a), [π/2]) = (a² + b²) / (2 μ a) = -λ₂` (`0 < μ`, `0 < a`). -/
theorem hopfGen2_hopfSmallNoiseF1_stable {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) (b : ℝ) :
    hopfGen2 (hopfSmallNoiseF1 a b)
        (⟨Real.sqrt (μ / a), Real.sqrt_pos.mpr (div_pos hμ ha)⟩,
          ((Real.pi / 2 : ℝ) : AddCircle Real.pi)) = (a ^ 2 + b ^ 2) / (2 * μ * a) := by
  have hne : ((Real.pi / 2 : ℝ) : AddCircle Real.pi) ≠ hopfUnstablePsi a b := by
    rw [← b_cos_add_a_sin_ne_zero_iff ha b]; simp [ha.ne']
  rw [hopfGen2_hopfSmallNoiseF1_mk ha b _ hne]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one]
  rw [Real.sq_sqrt (div_pos hμ ha).le]; field_simp [ha.ne', hμ.ne']

/-- Improper integral representation of `hopfSmallNoiseF1` along `hopfDetFlow`:
`hopfQ(Ξ_t p)` is integrable on `(0, ∞)` and `-∫_0^∞ hopfQ(Ξ_t p) dt = F₀(p) - F₀(√(μ/a), [π/2])`
for `0 < μ`, `0 < a`, and `p.2 ≠ hopfUnstablePsi a b`. -/
theorem integral_Ioi_hopfQ_hopfDetFlow {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi} (hp : p.2 ≠ hopfUnstablePsi a b) :
    IntegrableOn (fun t ↦ hopfQ μ a b (hopfDetFlow μ a b t p)) (Set.Ioi (0 : ℝ)) ∧
      -(∫ t in Set.Ioi (0 : ℝ), hopfQ μ a b (hopfDetFlow μ a b t p)) =
        hopfSmallNoiseF1 a b p - hopfSmallNoiseF1 a b
          (⟨Real.sqrt (μ / a), Real.sqrt_pos.mpr (div_pos hμ ha)⟩,
            ((Real.pi / 2 : ℝ) : AddCircle Real.pi)) := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with | h θ =>
    let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ : AddCircle Real.pi))
    let q_st : Set.Ioi (0 : ℝ) × AddCircle Real.pi :=
      (⟨Real.sqrt (μ / a), Real.sqrt_pos.mpr (div_pos hμ ha)⟩,
        ((Real.pi / 2 : ℝ) : AddCircle Real.pi))
    have htend : Tendsto (fun t ↦ hopfSmallNoiseF1 a b (hopfDetFlow μ a b t p₀)) atTop
        (𝓝 (hopfSmallNoiseF1 a b q_st)) :=
      (continuousAt_hopfSmallNoiseF1 ha b
        (by rw [← b_cos_add_a_sin_ne_zero_iff ha b]; simp [ha.ne'])).tendsto.comp
        (tendsto_hopfDetFlow_atTop b hμ ha hp)
    have hcont0 :
        ContinuousWithinAt (fun t ↦ hopfSmallNoiseF1 a b (hopfDetFlow μ a b t p₀)) (Set.Ici 0) 0 :=
      (by rw [hopfDetFlow_zero]; exact continuousAt_hopfSmallNoiseF1 ha b hp :
        ContinuousAt (hopfSmallNoiseF1 a b) (hopfDetFlow μ a b 0 p₀)).tendsto.comp
        (continuousOn_hopfDetFlow b hμ ha p₀ 0 self_mem_Ici)
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun s ↦ hopfSmallNoiseF1 a b (hopfDetFlow μ a b s p₀))
          (hopfQ μ a b (hopfDetFlow μ a b t p₀)) t := fun t ht ↦ by
      have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ (q.2 : AddCircle Real.pi) ≠ hopfUnstablePsi a b} :=
        (isOpen_Ioi.preimage continuous_fst).inter
          (isOpen_ne.preimage (QuotientAddGroup.continuous_mk.comp continuous_snd))
      have hcd := hasDerivAt_comp_hopfDetFlow b hμ ha hopen
        ((contDiffOn_hopfLift_hopfSmallNoiseF1 ha b).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) ht
        fun φ hφ ↦ ⟨(hopfDetFlow μ a b t p₀).1.2, by
          rw [hφ]; exact hopfDetFlow_snd_ne_hopfUnstablePsi b hμ ha ht.le hp⟩
      rwa [hopfGen0_hopfSmallNoiseF1 μ ha b
        (hopfDetFlow_snd_ne_hopfUnstablePsi b hμ ha ht.le hp)] at hcd
    have hint : IntegrableOn (fun t ↦ hopfQ μ a b (hopfDetFlow μ a b t p₀)) (Set.Ioi (0 : ℝ)) := by
      let W₀ := b * Real.cos θ + a * Real.sin θ
      have hW₀ := (b_cos_add_a_sin_ne_zero_iff ha b θ).mpr hp
      let wVec : ℝ → EuclideanSpace ℝ (Fin 2) := hopfDetWVec μ a b r.1 θ
      have hw_cont : Continuous (fun u ↦ ‖wVec u‖) := by
        have heq : (fun u ↦ ‖wVec u‖) = fun u ↦ Real.sqrt ((μ * a * u * Real.cos θ) ^ 2 +
            ((a * r.1 ^ 2 + u * (μ - a * r.1 ^ 2)) * W₀ - μ * u * b * Real.cos θ) ^ 2) := by
          ext u; rw [EuclideanSpace.norm_eq]
          simp [wVec, hopfDetWVec_def, W₀, Real.norm_eq_abs, sq_abs]
        rw [heq]; fun_prop
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hw_cont.continuousOn
      have hcw_pos := hopfDetWVec_pos b hμ ha r hW₀ hu₀_mem.1 hu₀_mem.2
      let dmin := min (a * r.1 ^ 2) μ
      have hdmin_pos : 0 < dmin := lt_min (mul_pos ha (sq_pos_of_pos r.2)) hμ
      let C := μ * |μ - a * r.1 ^ 2| / dmin +
        2 * (μ * r.1 ^ 2 / dmin) * (|b| + |a|) * (μ * a * |Real.cos θ| / ‖wVec u₀‖)
      refine ((integrableOn_exp_mul_Ioi (by linarith : -2 * μ < 0) 0).const_mul C).mono'
        (((continuous_hopfQ μ a b).comp_continuousOn
          ((continuousOn_hopfDetFlow b hμ ha p₀).mono Ioi_subset_Ici_self)).aestronglyMeasurable
          measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs]; let u := Real.exp (-2 * μ * t); have hu_pos : 0 < u := Real.exp_pos _
      have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith); let d := hopfDetDenom μ a r.1 t
      have hd_ge : dmin ≤ d := by
        rw [show d = (1 - u) * (a * r.1 ^ 2) + u * μ from by
          dsimp only [d]; rw [hopfDetDenom_def]; ring]
        nlinarith [mul_le_mul_of_nonneg_left (min_le_left (a * r.1 ^ 2) μ) (sub_nonneg.mpr hu_le),
          mul_le_mul_of_nonneg_left (min_le_right (a * r.1 ^ 2) μ) hu_pos.le]
      have hd_pos : 0 < d := lt_of_lt_of_le hdmin_pos hd_ge
      have hR_sq : (hopfDetFlow μ a b t p₀).1.1 ^ 2 = μ * r.1 ^ 2 / d :=
        hopfDetFlow_fst_sq b hμ ha ht.le p₀
      have hrad_bd :
          |μ - a * (hopfDetFlow μ a b t p₀).1.1 ^ 2| ≤ (μ * |μ - a * r.1 ^ 2| / dmin) * u := by
        have hd_eq : d = a * r.1 ^ 2 + u * (μ - a * r.1 ^ 2) := rfl
        have hd_ne : a * r.1 ^ 2 + u * (μ - a * r.1 ^ 2) ≠ 0 := hd_pos.ne'
        have heq : μ - a * (hopfDetFlow μ a b t p₀).1.1 ^ 2 = μ * u * (μ - a * r.1 ^ 2) / d := by
          rw [hR_sq, hd_eq]; field_simp [hd_ne]; ring
        rw [heq, abs_div, abs_of_pos hd_pos, abs_mul, abs_mul, abs_of_pos hμ, abs_of_pos hu_pos]
        exact (div_le_div_of_nonneg_left (by positivity) hdmin_pos hd_ge).trans_eq (by ring)
      obtain ⟨hφ_eq, _, hcos_w_eq, _⟩ := hopfDetFlow_w_trig (t := t) b hμ ha ht.le r hW₀
      let φ := Complex.arg ⟨(hopfDetVec μ a b r.1 t θ) 0, (hopfDetVec μ a b r.1 t θ) 1⟩
      have hpt_eq : hopfDetFlow μ a b t p₀ =
          ((hopfDetFlow μ a b t p₀).1, (φ : AddCircle Real.pi)) := Prod.ext rfl hφ_eq
      have hcos_bd : |Real.cos φ| ≤ (μ * a * |Real.cos θ| / ‖wVec u₀‖) * u := by
        rw [hcos_w_eq]; exact (div_le_div_of_nonneg_left (by positivity) hcw_pos
          (hu₀_min ⟨hu_pos.le, hu_le⟩)).trans_eq (by ring)
      rw [hpt_eq, hopfQ_mk_eq_cos_mul]
      have hR_le : (hopfDetFlow μ a b t p₀).1.1 ^ 2 ≤ μ * r.1 ^ 2 / dmin :=
        hR_sq ▸ div_le_div_of_nonneg_left (by positivity) hdmin_pos hd_ge
      have htrig_bd : |b * Real.sin φ - a * Real.cos φ| ≤ |b| + |a| := by
        calc |b * Real.sin φ - a * Real.cos φ| ≤ |b * Real.sin φ| + |a * Real.cos φ| := abs_sub _ _
          _ ≤ |b| * 1 + |a| * 1 := by
              rw [abs_mul, abs_mul]
              gcongr <;> [exact Real.abs_sin_le_one φ; exact Real.abs_cos_le_one φ]
          _ = |b| + |a| := by ring
      have hterm2 :
          |2 * (hopfDetFlow μ a b t p₀).1.1 ^ 2 * Real.cos φ * (b * Real.sin φ - a * Real.cos φ)| ≤
            (2 * (μ * r.1 ^ 2 / dmin) * (|b| + |a|) * (μ * a * |Real.cos θ| / ‖wVec u₀‖)) * u := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sq_nonneg _)]
        calc 2 * (hopfDetFlow μ a b t p₀).1.1 ^ 2 * |Real.cos φ| * |b * Real.sin φ - a * Real.cos φ|
          _ ≤ 2 * (μ * r.1 ^ 2 / dmin) * ((μ * a * |Real.cos θ| / ‖wVec u₀‖) * u) *
                (|b| + |a|) := by gcongr
          _ = _ := by ring
      dsimp only [C, u] at *; linarith [abs_add_le (μ - a * (hopfDetFlow μ a b t p₀).1.1 ^ 2)
        (2 * (hopfDetFlow μ a b t p₀).1.1 ^ 2 * Real.cos φ * (b * Real.sin φ - a * Real.cos φ)),
        hrad_bd, hterm2]
    refine ⟨hint, ?_⟩
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hint htend
    rw [hopfDetFlow_zero] at hftc
    change -(∫ t in Set.Ioi (0 : ℝ), hopfQ μ a b (hopfDetFlow μ a b t p₀)) =
      hopfSmallNoiseF1 a b p₀ - hopfSmallNoiseF1 a b q_st; linarith [hftc]

/-! ### Part 3: Second small-noise adjoint `hopfSmallNoiseF2` (`F₂`, `\eqref{F2}`) -/

/-- Radial kernel `I₁(r) = ∫_0^1 u / (a r² + u (μ - a r²)) du` arising in `hopfSmallNoiseF2`. -/
def hopfRadialKernelI1 (μ a r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u / (a * r ^ 2 + u * (μ - a * r ^ 2))

/-- Definitional expansion of `hopfRadialKernelI1`. -/
theorem hopfRadialKernelI1_def (μ a r : ℝ) :
    hopfRadialKernelI1 μ a r = ∫ u in (0 : ℝ)..1, u / (a * r ^ 2 + u * (μ - a * r ^ 2)) := rfl

/-- Evaluation lemma for `hopfRadialKernelI1`. -/
@[simp, grind =] theorem hopfRadialKernelI1_apply (μ a r : ℝ) :
    hopfRadialKernelI1 μ a r = ∫ u in (0 : ℝ)..1, u / (a * r ^ 2 + u * (μ - a * r ^ 2)) := rfl

/-- Smoothness (`C^∞`) of `r ↦ hopfRadialKernelI1 μ a r` on `(0, ∞)` for `0 < μ, 0 < a`. -/
theorem contDiffOn_hopfRadialKernelI1 {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) :
    ContDiffOn ℝ ∞ (hopfRadialKernelI1 μ a) (Set.Ioi (0 : ℝ)) := by
  let F : ℝ → ℝ → ℝ := fun r u ↦ u / (a * r ^ 2 + u * (μ - a * r ^ 2))
  have hF : ContDiffOn ℝ ∞ F.uncurry (Set.Ioi (0 : ℝ) ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine contDiff_snd.contDiffOn.div (by fun_prop) fun q hq ↦ ?_
    rw [Set.mem_prod, Set.uIcc_of_le zero_le_one] at hq
    exact (hopfDetDenom_pos_of_mem_Icc hμ ha hq.1 hq.2.1 hq.2.2).ne'
  exact hF.parametric_intervalIntegral isOpen_Ioi

private lemma hopfRadialKernelI1_pos {μ a r : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hr : 0 < r) :
    0 < hopfRadialKernelI1 μ a r := by
  have hg_cont : ContinuousOn (fun u ↦ u / (a * r ^ 2 + u * (μ - a * r ^ 2))) (Set.Icc 0 1) :=
    continuousOn_id.div (by fun_prop) fun u hu ↦
      (hopfDetDenom_pos_of_mem_Icc hμ ha hr hu.1 hu.2).ne'
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg_cont.integrableOn_Icc)
    (fun u hu ↦ div_pos hu.1 (hopfDetDenom_pos_of_mem_Icc hμ ha hr hu.1.le hu.2.le)) zero_lt_one

/-- Second small-noise adjoint `F₂(r, ψ)` on `(0, ∞) × AddCircle π`. -/
def hopfSmallNoiseF2 (μ a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  ((a ^ 2 + b ^ 2) / (4 * μ ^ 2 * a ^ 2 * p.1.1 ^ 2)) *
    ((μ - a * p.1.1 ^ 2) - 2 * μ * b * hopfCosDivW a b p.2 +
      μ ^ 2 * (a ^ 2 + b ^ 2) * hopfCosDivW a b p.2 ^ 2 * hopfRadialKernelI1 μ a p.1.1)

/-- Definitional expansion of `hopfSmallNoiseF2`. -/
theorem hopfSmallNoiseF2_def (μ a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfSmallNoiseF2 μ a b p =
      ((a ^ 2 + b ^ 2) / (4 * μ ^ 2 * a ^ 2 * p.1.1 ^ 2)) *
        ((μ - a * p.1.1 ^ 2) - 2 * μ * b * hopfCosDivW a b p.2 +
          μ ^ 2 * (a ^ 2 + b ^ 2) * hopfCosDivW a b p.2 ^ 2 * hopfRadialKernelI1 μ a p.1.1) := rfl

/-- Evaluation of `hopfSmallNoiseF2` at `(r, (θ : AddCircle Real.pi))`. -/
@[simp, grind =] theorem hopfSmallNoiseF2_mk (μ a b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfSmallNoiseF2 μ a b (r, (θ : AddCircle Real.pi)) =
      ((a ^ 2 + b ^ 2) / (4 * μ ^ 2 * a ^ 2 * r.1 ^ 2)) *
        ((μ - a * r.1 ^ 2) - 2 * μ * b * (Real.cos θ / (b * Real.cos θ + a * Real.sin θ)) +
          μ ^ 2 * (a ^ 2 + b ^ 2) * (Real.cos θ / (b * Real.cos θ + a * Real.sin θ)) ^ 2 *
            hopfRadialKernelI1 μ a r.1) := rfl

/-- Compact `[0, 1]` integral identity for `hopfSmallNoiseF2` (`0 < μ, 0 < a`). -/
theorem hopfSmallNoiseF2_eq_compact {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (r : Set.Ioi (0 : ℝ)) {θ : ℝ} :
    hopfSmallNoiseF2 μ a b (r, (θ : AddCircle Real.pi)) =
      ((a ^ 2 + b ^ 2) / (4 * μ ^ 2 * a ^ 2 * r.1 ^ 2)) *
        ∫ u in (0 : ℝ)..1,
          ((μ - a * r.1 ^ 2) - 2 * μ * b * (Real.cos θ / (b * Real.cos θ + a * Real.sin θ)) +
            μ ^ 2 * (a ^ 2 + b ^ 2) * (Real.cos θ / (b * Real.cos θ + a * Real.sin θ)) ^ 2 *
              (u / (a * r.1 ^ 2 + u * (μ - a * r.1 ^ 2)))) := by
  let ker : ℝ → ℝ := fun u ↦ u / (a * r.1 ^ 2 + u * (μ - a * r.1 ^ 2))
  have hker_cont : ContinuousOn ker (Set.Icc 0 1) :=
    continuousOn_id.div (by fun_prop) fun u hu ↦
      (hopfDetDenom_pos_of_mem_Icc hμ ha r.2 hu.1 hu.2).ne'
  have hker_int : IntervalIntegrable ker volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hker_cont.integrableOn_Icc
  rw [hopfSmallNoiseF2_mk, hopfRadialKernelI1_apply,
    intervalIntegral.integral_add intervalIntegrable_const (hker_int.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_const_mul]

/-- Improper integral representation of `hopfSmallNoiseF2`: for `0 < μ`, `0 < a`, and
`p.2 ≠ hopfUnstablePsi a b`, `L₂ F₀(Ξ_t p) - (a² + b²) / (2 μ a)` is integrable on `(0, ∞)` and
its improper integral equals `hopfSmallNoiseF2 μ a b p`. -/
theorem hopfSmallNoiseF2_eq_Ioi {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi} (hp : p.2 ≠ hopfUnstablePsi a b) :
    IntegrableOn (fun t ↦ hopfGen2 (hopfSmallNoiseF1 a b) (hopfDetFlow μ a b t p) -
        (a ^ 2 + b ^ 2) / (2 * μ * a)) (Set.Ioi (0 : ℝ)) ∧
      hopfSmallNoiseF2 μ a b p =
        ∫ t in Set.Ioi (0 : ℝ),
          (hopfGen2 (hopfSmallNoiseF1 a b) (hopfDetFlow μ a b t p) -
            (a ^ 2 + b ^ 2) / (2 * μ * a)) := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with | h θ =>
    let W₀ := b * Real.cos θ + a * Real.sin θ
    have hW₀ : W₀ ≠ 0 := (b_cos_add_a_sin_ne_zero_iff ha b θ).mpr hp
    let G : ℝ → ℝ := fun u ↦ ((a ^ 2 + b ^ 2) / (4 * μ ^ 2 * a ^ 2 * r.1 ^ 2)) *
      ((μ - a * r.1 ^ 2) - 2 * μ * b * (Real.cos θ / W₀) +
        μ ^ 2 * (a ^ 2 + b ^ 2) * (Real.cos θ / W₀) ^ 2 *
          (u / (a * r.1 ^ 2 + u * (μ - a * r.1 ^ 2))))
    let f : ℝ → ℝ := fun t ↦ Real.exp (-2 * μ * t)
    have himg : f '' Set.Ioi 0 = Set.Ioo 0 1 := by
      ext u; constructor
      · rintro ⟨t, (ht : 0 < t), rfl⟩
        exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
      · rintro ⟨hu0, hu1⟩
        refine ⟨-Real.log u / (2 * μ),
          div_pos (neg_pos.mpr (Real.log_neg hu0 hu1)) (by positivity), ?_⟩
        dsimp only [f]; rw [show -2 * μ * (-Real.log u / (2 * μ)) = Real.log u by
          field_simp [hμ.ne'], Real.exp_log hu0]
    have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt f (-2 * μ * Real.exp (-2 * μ * t)) (Set.Ioi 0) t :=
      fun t _ ↦ ((by simpa using ((hasDerivAt_id t).const_mul (-2 * μ)).exp :
        HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * μ * s))
          (Real.exp (-2 * μ * t) * (-2 * μ)) t).congr_deriv (by ring)).hasDerivWithinAt
    have hf_inj : Set.InjOn f (Set.Ioi 0) := fun _ _ _ _ h ↦
      mul_left_cancel₀ (by linarith : (-2 * μ : ℝ) ≠ 0) (Real.exp_injective h)
    have hG_int : IntegrableOn G (Set.Ioo 0 1) :=
      (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
        ((continuousOn_id' (Set.Icc (0 : ℝ) 1)).div (by fun_prop) fun u hu ↦
          (hopfDetDenom_pos_of_mem_Icc hμ ha r.2 hu.1 hu.2).ne')))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hfun_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
        hopfGen2 (hopfSmallNoiseF1 a b) (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))) -
          (a ^ 2 + b ^ 2) / (2 * μ * a) = |-2 * μ * Real.exp (-2 * μ * t)| • G (f t) := by
      intro t (ht : 0 < t); let u := Real.exp (-2 * μ * t); let d := hopfDetDenom μ a r.1 t
      have hd_pos : 0 < a * r.1 ^ 2 + u * (μ - a * r.1 ^ 2) :=
        hopfDetDenom_pos (r := r.1) hμ ha ht.le
      obtain ⟨hφ_eq, hw_pos, _, hW_sq⟩ := hopfDetFlow_w_trig (t := t) b hμ ha ht.le r hW₀
      let φ := Complex.arg ⟨(hopfDetVec μ a b r.1 t θ) 0, (hopfDetVec μ a b r.1 t θ) 1⟩
      have hφ_ne : (φ : AddCircle Real.pi) ≠ hopfUnstablePsi a b := by
        rw [← hφ_eq]; exact hopfDetFlow_snd_ne_hopfUnstablePsi b hμ ha ht.le hp
      rw [show hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi)) =
          ((hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))).1, (φ : AddCircle Real.pi)) from
        Prod.ext rfl hφ_eq, hopfGen2_hopfSmallNoiseF1_mk ha b _ hφ_ne,
        hopfDetFlow_fst_sq b hμ ha ht.le, hW_sq,
        show |-2 * μ * Real.exp (-2 * μ * t)| = 2 * μ * u by
          rw [abs_of_neg (by nlinarith [Real.exp_pos (-2 * μ * t)])]; ring, smul_eq_mul]
      have hw_sq_pos :
          0 < (μ * a * u * Real.cos θ) ^ 2 + (d * W₀ - μ * u * b * Real.cos θ) ^ 2 := by
        have h := pow_pos hw_pos 2; rwa [norm_sq_fin2] at h
      have hw_sq_val : ‖hopfDetWVec μ a b r.1 θ u‖ ^ 2 =
          (μ * a * u * Real.cos θ) ^ 2 + (d * W₀ - μ * u * b * Real.cos θ) ^ 2 := by
        rw [norm_sq_fin2]; rfl
      rw [hw_sq_val]; change (a ^ 2 + b ^ 2) / (2 * (μ * r.1 ^ 2 / d) *
          ((a * d * W₀) ^ 2 /
            ((μ * a * u * Real.cos θ) ^ 2 + (d * W₀ - μ * u * b * Real.cos θ) ^ 2))) -
          (a ^ 2 + b ^ 2) / (2 * μ * a) = 2 * μ * u * G u
      have hd_eq : d = a * r.1 ^ 2 + u * (μ - a * r.1 ^ 2) := rfl
      dsimp only [G]; rw [hd_eq] at hw_sq_pos ⊢
      field_simp [hμ.ne', ha.ne', r.2.ne', hd_pos.ne', hW₀, hw_sq_pos.ne']; ring
    have hint : IntegrableOn (fun t ↦ hopfGen2 (hopfSmallNoiseF1 a b)
        (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))) - (a ^ 2 + b ^ 2) / (2 * μ * a))
        (Set.Ioi (0 : ℝ)) :=
      ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj G).mp
        (by rw [himg]; exact hG_int)).congr_fun (fun t ht ↦ (hfun_eq t ht).symm) measurableSet_Ioi
    refine ⟨hint, ?_⟩
    rw [hopfSmallNoiseF2_eq_compact b hμ ha r, ← intervalIntegral.integral_const_mul]
    change (∫ u in (0 : ℝ)..1, G u) = _
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj G]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hfun_eq t ht).symm

/-- Smoothness (`C^∞`) of the half-plane lift of `hopfSmallNoiseF2 μ a b` away from `ψ_*`. -/
theorem contDiffOn_hopfLift_hopfSmallNoiseF2 {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ ↦
        if hr : 0 < q.1 then hopfSmallNoiseF2 μ a b (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0)
      {q : ℝ × ℝ | 0 < q.1 ∧ (q.2 : AddCircle Real.pi) ≠ hopfUnstablePsi a b} := by
  let g : ℝ × ℝ → ℝ := fun q ↦
    ((a ^ 2 + b ^ 2) / (4 * μ ^ 2 * a ^ 2 * q.1 ^ 2)) *
      ((μ - a * q.1 ^ 2) - 2 * μ * b * (Real.cos q.2 / (b * Real.cos q.2 + a * Real.sin q.2)) +
        μ ^ 2 * (a ^ 2 + b ^ 2) * (Real.cos q.2 / (b * Real.cos q.2 + a * Real.sin q.2)) ^ 2 *
          hopfRadialKernelI1 μ a q.1)
  refine ContDiffOn.congr (f := g) ?_
    (fun q (hq : 0 < q.1 ∧ _) ↦ by simp [hq.1, g, hopfSmallNoiseF2_mk])
  have hI1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ hopfRadialKernelI1 μ a q.1)
      {q : ℝ × ℝ | 0 < q.1 ∧ (q.2 : AddCircle Real.pi) ≠ hopfUnstablePsi a b} :=
    (contDiffOn_hopfRadialKernelI1 hμ ha).comp contDiff_fst.contDiffOn fun q hq ↦ hq.1
  have hC : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ Real.cos q.2 / (b * Real.cos q.2 + a * Real.sin q.2))
      {q : ℝ × ℝ | 0 < q.1 ∧ (q.2 : AddCircle Real.pi) ≠ hopfUnstablePsi a b} :=
    (Real.contDiff_cos.comp contDiff_snd).contDiffOn.div (by fun_prop)
      fun q (hq : 0 < q.1 ∧ _) ↦ (b_cos_add_a_sin_ne_zero_iff ha b q.2).mpr hq.2
  have hpre : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (a ^ 2 + b ^ 2) / (4 * μ ^ 2 * a ^ 2 * q.1 ^ 2))
      {q : ℝ × ℝ | 0 < q.1 ∧ (q.2 : AddCircle Real.pi) ≠ hopfUnstablePsi a b} :=
    contDiffOn_const.div (contDiffOn_const.mul (contDiff_fst.pow 2).contDiffOn)
      fun q (hq : 0 < q.1 ∧ _) ↦ mul_ne_zero (by positivity) (pow_ne_zero 2 hq.1.ne')
  exact hpre.mul (((contDiffOn_const.sub (contDiffOn_const.mul (contDiff_fst.pow 2).contDiffOn)).sub
    (contDiffOn_const.mul hC)).add ((contDiffOn_const.mul (hC.pow 2)).mul hI1))

/-- Negative witness: for `0 < μ` and `0 < a`, `hopfSmallNoiseF2 μ a b` blows up as
`ψ → hopfUnstablePsi a b` and is therefore NOT globally `IsHopfSmooth n`. -/
theorem not_isHopfSmooth_hopfSmallNoiseF2 {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (n : WithTop ℕ∞) : ¬ IsHopfSmooth n (hopfSmallNoiseF2 μ a b) := by
  intro hs; let r₁ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩; let θ₀ := Real.arctan (-b / a)
  let seq : ℕ → Set.Ioi (0 : ℝ) × AddCircle Real.pi :=
    fun k ↦ (r₁, ((θ₀ + 1 / ((k : ℝ) + 1) : ℝ) : AddCircle Real.pi))
  have hθ_lim : Tendsto (fun k : ℕ ↦ θ₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 θ₀) := by
    simpa using (tendsto_const_nhds (x := θ₀)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim := (hs.continuous.tendsto (r₁, hopfUnstablePsi a b)).comp
    (tendsto_const_nhds.prodMk_nhds (by
      rw [hopfUnstablePsi_def]
      exact QuotientAddGroup.continuous_mk.continuousAt.tendsto.comp hθ_lim))
  let M := |hopfSmallNoiseF2 μ a b (r₁, hopfUnstablePsi a b)| + 1
  let I1 := hopfRadialKernelI1 μ a r₁.1; have hI1_pos := hopfRadialKernelI1_pos hμ ha r₁.2
  have hcos₀ : 0 < Real.cos θ₀ := by
    rw [show θ₀ = Real.arctan (-b / a) from rfl, Real.cos_arctan]; positivity
  let A₀ := (a ^ 2 + b ^ 2) / (4 * μ ^ 2 * a ^ 2 * r₁.1 ^ 2); let c₂ := μ ^ 2 * (a ^ 2 + b ^ 2) * I1
  have hA₀ : 0 < A₀ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let R := (4 * μ * |b| + 1) / c₂ + Real.sqrt (2 * (|μ - a * r₁.1 ^ 2| + M / A₀ + 1) / c₂) + 1
  have hW_lim : Tendsto (fun k : ℕ ↦ |b * Real.cos (θ₀ + 1 / ((k : ℝ) + 1)) +
      a * Real.sin (θ₀ + 1 / ((k : ℝ) + 1))|) atTop (𝓝 0) := by
    have h0 : b * Real.cos θ₀ + a * Real.sin θ₀ = 0 := by
      rw [b_cos_add_a_sin_eq_sqrt_mul_sin ha]; simp [θ₀]
    rw [← abs_zero, ← h0]
    exact ((continuous_abs.comp (Continuous.add (continuous_const.mul Real.continuous_cos)
      (continuous_const.mul Real.continuous_sin))).tendsto θ₀).comp hθ_lim
  have hcos_ge : ∀ᶠ k : ℕ in atTop, Real.cos θ₀ / 2 ≤ |Real.cos (θ₀ + 1 / ((k : ℝ) + 1))| := by
    filter_upwards [((Real.continuous_cos.tendsto θ₀).comp hθ_lim).eventually
      (lt_mem_nhds (by linarith : Real.cos θ₀ / 2 < Real.cos θ₀))] with k hk
    exact hk.le.trans (le_abs_self _)
  have hpos_ev : ∀ᶠ k : ℕ in atTop, 0 < |b * Real.cos (θ₀ + 1 / ((k : ℝ) + 1)) +
      a * Real.sin (θ₀ + 1 / ((k : ℝ) + 1))| := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < Real.pi / 2))] with k hk
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hk
    rw [b_cos_add_a_sin_eq_sqrt_mul_sin ha, show θ₀ + 1 / ((k : ℝ) + 1) - Real.arctan (-b / a) =
      1 / ((k : ℝ) + 1) by dsimp only [θ₀]; ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (abs_pos.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (hk.trans (by linarith [Real.pi_pos]))).ne')
  have hM_lt : hopfSmallNoiseF2 μ a b (r₁, hopfUnstablePsi a b) < M := by
    dsimp only [M]; linarith [le_abs_self (hopfSmallNoiseF2 μ a b (r₁, hopfUnstablePsi a b))]
  obtain ⟨k, hfk, hpk, hnk, hwk⟩ := ((hlim.eventually (gt_mem_nhds hM_lt)).and
    (hpos_ev.and (hcos_ge.and (hW_lim.eventually (gt_mem_nhds
      (by positivity : (0 : ℝ) < (Real.cos θ₀ / 2) / R)))))).exists
  let x := Real.cos (θ₀ + 1 / ((k : ℝ) + 1)) /
    (b * Real.cos (θ₀ + 1 / ((k : ℝ) + 1)) + a * Real.sin (θ₀ + 1 / ((k : ℝ) + 1)))
  have hx_ge : R ≤ |x| := by
    dsimp only [x]; rw [abs_div]
    calc R = (Real.cos θ₀ / 2) / ((Real.cos θ₀ / 2) / R) := by field_simp [hcos₀.ne']
      _ ≤ _ := by gcongr
  dsimp only [R] at hx_ge
  have h1 : (4 * μ * |b| + 1) / c₂ < |x| := by
    linarith [Real.sqrt_nonneg (2 * (|μ - a * r₁.1 ^ 2| + M / A₀ + 1) / c₂)]
  have h2 : 2 * (|μ - a * r₁.1 ^ 2| + M / A₀ + 1) / c₂ ≤ |x| ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * (|μ - a * r₁.1 ^ 2| + M / A₀ + 1) / c₂)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by linarith [show (0 : ℝ) < (4 * μ * |b| + 1) / c₂ by positivity]) 2
  have hquad1 : 2 * μ * |b| * |x| ≤ c₂ * |x| ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc₂).mp h1).le (abs_nonneg x)
    nlinarith [abs_nonneg x, sq_abs x]
  have hquad2 : |μ - a * r₁.1 ^ 2| + M / A₀ + 1 ≤ c₂ * |x| ^ 2 / 2 := by
    have hmul := (div_le_iff₀ hc₂).mp h2; nlinarith
  have hbx : 2 * μ * b * x ≤ 2 * μ * |b| * |x| := (le_abs_self _).trans <| by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hμ]
  have hseq_k :
      hopfSmallNoiseF2 μ a b (seq k) = A₀ * ((μ - a * r₁.1 ^ 2) - 2 * μ * b * x + c₂ * x ^ 2) := by
    dsimp only [seq, A₀, c₂, x]; rw [hopfSmallNoiseF2_mk]; ring
  have hlow : M / A₀ < (μ - a * r₁.1 ^ 2) - 2 * μ * b * x + c₂ * |x| ^ 2 := by
    have h12 := add_le_add hquad1 hquad2; rw [add_halves] at h12
    have hsum := add_le_add (sub_le_sub (neg_abs_le (μ - a * r₁.1 ^ 2)) hbx) h12
    exact (lt_add_one (M / A₀)).trans_le (by
      rwa [show -|μ - a * r₁.1 ^ 2| - 2 * μ * |b| * |x| +
        (2 * μ * |b| * |x| + (|μ - a * r₁.1 ^ 2| + M / A₀ + 1)) = M / A₀ + 1 by ring] at hsum)
  have hbig : M < hopfSmallNoiseF2 μ a b (seq k) := by
    rw [hseq_k, ← sq_abs x]; calc M = A₀ * (M / A₀) := by field_simp [hA₀.ne']
      _ < A₀ * ((μ - a * r₁.1 ^ 2) - 2 * μ * b * x + c₂ * |x| ^ 2) :=
        mul_lt_mul_of_pos_left hlow hA₀
  dsimp only [Function.comp_apply] at hfk; linarith

/-- Exact second-order transport PDE for `hopfSmallNoiseF2`:
`L₀ F₂ + L₂ F₀ = (a² + b²) / (2 μ a) = -λ₂` away from `hopfUnstablePsi a b` (`0 < μ, 0 < a`). -/
theorem hopfGen0_hopfSmallNoiseF2_add_hopfGen2_hopfSmallNoiseF1 {μ a : ℝ} (b : ℝ)
    (hμ : 0 < μ) (ha : 0 < a) {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi}
    (hp : p.2 ≠ hopfUnstablePsi a b) :
    hopfGen0 μ a b (hopfSmallNoiseF2 μ a b) p + hopfGen2 (hopfSmallNoiseF1 a b) p =
      (a ^ 2 + b ^ 2) / (2 * μ * a) := by
  let g : ℝ → ℝ := fun t ↦
    hopfGen2 (hopfSmallNoiseF1 a b) (hopfDetFlow μ a b t p) - (a ^ 2 + b ^ 2) / (2 * μ * a)
  let g₀ : ℝ → ℝ := fun t ↦ g (max t 0); obtain ⟨hg_int, _⟩ := hopfSmallNoiseF2_eq_Ioi b hμ ha hp
  have hg₀_cont : Continuous g₀ := by
    have heq : g₀ = fun t ↦
        (a ^ 2 + b ^ 2) / (2 * (hopfDetFlow μ a b (max t 0) p).1.1 ^ 2 *
          hopfWeightSq a b (hopfDetFlow μ a b (max t 0) p).2) - (a ^ 2 + b ^ 2) / (2 * μ * a) := by
      ext t; obtain ⟨φ, hφ⟩ := Quotient.exists_rep (hopfDetFlow μ a b (max t 0) p).2
      have hφ' : (φ : AddCircle Real.pi) = (hopfDetFlow μ a b (max t 0) p).2 := hφ
      dsimp only [g₀, g]; rw [show hopfDetFlow μ a b (max t 0) p =
            ((hopfDetFlow μ a b (max t 0) p).1, (φ : AddCircle Real.pi)) from Prod.ext rfl hφ'.symm,
        hopfGen2_hopfSmallNoiseF1_mk ha b _ (by
          rw [hφ']; exact hopfDetFlow_snd_ne_hopfUnstablePsi b hμ ha (le_max_right t 0) hp),
        hopfWeightSq_mk]
    rw [heq]
    have hflow_cont : Continuous (fun t ↦ hopfDetFlow μ a b (max t 0) p) :=
      (continuousOn_hopfDetFlow b hμ ha p).comp_continuous (continuous_id.max continuous_const)
        fun t ↦ le_max_right t 0
    refine Continuous.sub (continuous_const.div ?_ fun t ↦ ?_) continuous_const
    · exact (continuous_const.mul
        ((continuous_subtype_val.comp (continuous_fst.comp hflow_cont)).pow 2)).mul
        ((continuous_hopfWeightSq a b).comp (continuous_snd.comp hflow_cont))
    · obtain ⟨φ, hφ⟩ := Quotient.exists_rep (hopfDetFlow μ a b (max t 0) p).2
      have hφ' : (φ : AddCircle Real.pi) = (hopfDetFlow μ a b (max t 0) p).2 := hφ
      rw [← hφ', hopfWeightSq_mk]; exact mul_ne_zero
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hopfDetFlow μ a b (max t 0) p).1.2.ne'))
        (pow_ne_zero 2 ((b_cos_add_a_sin_ne_zero_iff ha b φ).mpr
          (by rw [hφ']; exact hopfDetFlow_snd_ne_hopfUnstablePsi b hμ ha (le_max_right t 0) hp)))
  have hshift : ∀ s : ℝ, 0 ≤ s → hopfSmallNoiseF2 μ a b (hopfDetFlow μ a b s p) =
      (∫ y in Set.Ioi (0 : ℝ), g y) - ∫ y in (0 : ℝ)..s, g₀ y := by
    intro s hs
    rw [(hopfSmallNoiseF2_eq_Ioi b hμ ha (hopfDetFlow_snd_ne_hopfUnstablePsi b hμ ha hs hp)).2,
      show ∫ t in Set.Ioi (0 : ℝ), (hopfGen2 (hopfSmallNoiseF1 a b)
          (hopfDetFlow μ a b t (hopfDetFlow μ a b s p)) - (a ^ 2 + b ^ 2) / (2 * μ * a)) =
        ∫ t in Set.Ioi (0 : ℝ), g (s + t) from
          setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
            by dsimp only [g]; rw [← hopfDetFlow_add b hμ ha hs ht.le p]]
    have htrans : (∫ t in Set.Ioi (0 : ℝ), g (s + t)) = ∫ y in Set.Ioi s, g y := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_sub_right_eq_self _ s]
      congr 1; ext y; by_cases hy : s < y
      · simp [Set.indicator, hy, show 0 < y - s by linarith, add_sub_cancel]
      · simp [Set.indicator, hy, show ¬ (0 < y - s) by linarith]
    have hunion :
        (∫ y in Set.Ioi (0 : ℝ), g y) = (∫ y in Set.Ioc 0 s, g y) + ∫ y in Set.Ioi s, g y := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hs, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hg_int.mono_set Set.Ioc_subset_Ioi_self)
        (hg_int.mono_set (Set.Ioi_subset_Ioi hs))]
    have hIoc : (∫ y in Set.Ioc 0 s, g y) = ∫ y in (0 : ℝ)..s, g₀ y := by
      rw [intervalIntegral.integral_of_le hs]; exact setIntegral_congr_fun measurableSet_Ioc
        fun y hy ↦ by dsimp only [g₀]; rw [max_eq_left hy.1.le]
    linarith [htrans, hunion, hIoc]
  have hderiv_int : HasDerivWithinAt (fun s ↦ ∫ y in (0 : ℝ)..s, g₀ y) (g₀ 0) (Set.Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
      hg₀_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hg₀_cont.continuousAt.continuousWithinAt
  have hderiv_F2_rhs : HasDerivWithinAt (fun s ↦ hopfSmallNoiseF2 μ a b (hopfDetFlow μ a b s p))
      (-g₀ 0) (Set.Ici 0) 0 :=
    (((hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ))
      (∫ y in Set.Ioi (0 : ℝ), g y)).fun_sub hderiv_int).congr_deriv (zero_sub _)).congr
      (fun s hs ↦ hshift s hs) (hshift 0 le_rfl)
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ (q.2 : AddCircle Real.pi) ≠ hopfUnstablePsi a b} :=
    (isOpen_Ioi.preimage continuous_fst).inter
      (isOpen_ne.preimage (QuotientAddGroup.continuous_mk.comp continuous_snd))
  have hderiv_F2_lhs : HasDerivWithinAt (fun s ↦ hopfSmallNoiseF2 μ a b (hopfDetFlow μ a b s p))
      (hopfGen0 μ a b (hopfSmallNoiseF2 μ a b) p) (Set.Ici 0) 0 := by
    have hcd := hasDerivWithinAt_comp_hopfDetFlow b hμ ha hopen
      ((contDiffOn_hopfLift_hopfSmallNoiseF2 b hμ ha).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
      le_rfl (fun φ hφ ↦ ⟨(hopfDetFlow μ a b 0 p).1.2, by rw [hopfDetFlow_zero] at hφ ⊢; rwa [hφ]⟩)
    rwa [hopfDetFlow_zero] at hcd
  have heq := (hderiv_F2_lhs.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hderiv_F2_rhs.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hg₀0 : g₀ 0 = hopfGen2 (hopfSmallNoiseF1 a b) p - (a ^ 2 + b ^ 2) / (2 * μ * a) := by
    dsimp only [g₀, g]; rw [max_self, hopfDetFlow_zero]
  linarith [heq, hg₀0]

end Papers.arxiv_2312_03962
end
