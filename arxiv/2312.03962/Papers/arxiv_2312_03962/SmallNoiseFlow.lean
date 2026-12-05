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

public import Papers.arxiv_2312_03962.HopfGenerator

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Small-Noise Deterministic Projective-Polar Flow

Formalizes the deterministic (`σ = 0`) projective-polar flow `hopfDetFlow` on
`(0, ∞) × AddCircle π`, its hyperbolic unstable angle `hopfUnstablePsi`, exact semigroup property,
Fréchet chain rule along `hopfGen0`, and convergence to the attracting fixed point
`(√(μ/a), [π/2])` away from `hopfUnstablePsi` (`arXiv:2312.03962`, Section 9).

## Main declarations
- `Papers.«arxiv-2312.03962».hopfUnstablePsi`, `Papers.«arxiv-2312.03962».hopfWeightSq`,
  `Papers.«arxiv-2312.03962».hopfCosDivW`.
- `Papers.«arxiv-2312.03962».hopfDetFlow`, `Papers.«arxiv-2312.03962».hopfDetFlow_add`,
  `Papers.«arxiv-2312.03962».hasDerivWithinAt_comp_hopfDetFlow`,
  `Papers.«arxiv-2312.03962».tendsto_hopfDetFlow_atTop`.

## Source correspondence
- `StocHopf_Bax.tex`, Section 9 (`\label{sec sigma0 proof}`).

## Formalization notes
None.
-/
@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

noncomputable section

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Projective fixed points, angular trigonometry, and deterministic flow -/

private lemma cos_sin_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    (Real.cos (θ + k * Real.pi) = Real.cos θ ∧ Real.sin (θ + k * Real.pi) = Real.sin θ) ∨
      (Real.cos (θ + k * Real.pi) = -Real.cos θ ∧ Real.sin (θ + k * Real.pi) = -Real.sin θ) := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [show θ + ↑(m + m) * Real.pi = θ + m * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; exact ⟨rfl, rfl⟩
  · right; rw [show θ + ↑(2 * m + 1) * Real.pi = (θ + Real.pi) + m * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_add_pi, Real.sin_add_pi]; exact ⟨rfl, rfl⟩
private lemma leftRel_pi_iff {θ₁ θ₂ : ℝ} :
    QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂ ↔
      ∃ k : ℤ, θ₂ = θ₁ + k * Real.pi := by
  rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by
      linarith [show (k : ℝ) * Real.pi = -θ₁ + θ₂ by simpa [zsmul_eq_mul] using hk]⟩,
    fun ⟨k, h⟩ ↦ ⟨k, by rw [h]; simp [zsmul_eq_mul]⟩⟩
private lemma complex_mk_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    (⟨v 0, v 1⟩ : ℂ) ≠ 0 := fun h0 ↦ hv <| by
  ext i; fin_cases i; exacts [congr_arg Complex.re h0, congr_arg Complex.im h0]
private lemma complex_mk_norm {v : EuclideanSpace ℝ (Fin 2)} : ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖ := by
  rw [Complex.norm_def, Complex.normSq_mk, ← sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
    Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)), EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]; ring
private lemma cos_sin_arg_mk {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    Real.cos (Complex.arg ⟨v 0, v 1⟩) = v 0 / ‖v‖ ∧
      Real.sin (Complex.arg ⟨v 0, v 1⟩) = v 1 / ‖v‖ :=
  ⟨by rw [Complex.cos_arg (complex_mk_ne_zero hv), complex_mk_norm],
   by rw [Complex.sin_arg, complex_mk_norm]⟩
private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- Unstable hyperbolic fixed-point angle `ψ_* = [arctan (-b / a)]` in `AddCircle Real.pi`. -/
def hopfUnstablePsi (a b : ℝ) : AddCircle Real.pi :=
  ((Real.arctan (-b / a) : ℝ) : AddCircle Real.pi)

/-- Definitional expansion of `hopfUnstablePsi`. -/
theorem hopfUnstablePsi_def (a b : ℝ) :
    hopfUnstablePsi a b = ((Real.arctan (-b / a) : ℝ) : AddCircle Real.pi) := rfl

/-- When `b = 0`, the unstable projective fixed point is `0 : AddCircle Real.pi`. -/
@[simp, grind =] theorem hopfUnstablePsi_zero_right (a : ℝ) :
    hopfUnstablePsi a 0 = (0 : AddCircle Real.pi) := by simp [hopfUnstablePsi_def]

/-- Exact trigonometric reduction `b cos θ + a sin θ = √(a² + b²) sin(θ - arctan(-b/a))`
for `0 < a`. -/
theorem b_cos_add_a_sin_eq_sqrt_mul_sin {a : ℝ} (ha : 0 < a) (b θ : ℝ) :
    b * Real.cos θ + a * Real.sin θ =
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (θ - Real.arctan (-b / a)) := by
  have hsq : Real.sqrt (1 + (-b / a) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / a := by
    rw [show 1 + (-b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 by field_simp [ha.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  have hpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.sin_sub, Real.cos_arctan, Real.sin_arctan, hsq, one_div_div]
  field_simp [ha.ne', hpos.ne']; ring

/-- Characterization of nonvanishing of `b cos θ + a sin θ` for `0 < a`. -/
theorem b_cos_add_a_sin_ne_zero_iff {a : ℝ} (ha : 0 < a) (b θ : ℝ) :
    b * Real.cos θ + a * Real.sin θ ≠ 0 ↔ (θ : AddCircle Real.pi) ≠ hopfUnstablePsi a b := by
  rw [b_cos_add_a_sin_eq_sqrt_mul_sin ha, mul_ne_zero_iff,
    and_iff_right (Real.sqrt_pos.mpr (by positivity)).ne', not_iff_not, Real.sin_eq_zero_iff,
    hopfUnstablePsi_def, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [zsmul_eq_mul]; linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [zsmul_eq_mul] at hk; linarith⟩⟩

private lemma hopfWeightSqRaw_wellDefined (a b : ℝ) :
    ∀ θ₁ θ₂ : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂ →
      (b * Real.cos θ₁ + a * Real.sin θ₁) ^ 2 = (b * Real.cos θ₂ + a * Real.sin θ₂) ^ 2 := by
  intro θ₁ θ₂ hrel; obtain ⟨k, rfl⟩ := leftRel_pi_iff.mp hrel
  rcases cos_sin_add_int_mul_pi θ₁ k with ⟨hc, hs⟩ | ⟨hc, hs⟩ <;> [rw [hc, hs]; (rw [hc, hs]; ring)]

/-- Projective angular squared weight `(b cos ψ + a sin ψ)²` on `AddCircle Real.pi`. -/
def hopfWeightSq (a b : ℝ) (ψ : AddCircle Real.pi) : ℝ :=
  Quotient.liftOn' ψ (fun θ ↦ (b * Real.cos θ + a * Real.sin θ) ^ 2)
    (fun θ₁ θ₂ hrel ↦ by exact hopfWeightSqRaw_wellDefined a b θ₁ θ₂ hrel)

/-- Definitional expansion of `hopfWeightSq`. -/
theorem hopfWeightSq_def (a b : ℝ) (ψ : AddCircle Real.pi) :
    hopfWeightSq a b ψ = Quotient.liftOn' ψ (fun θ ↦ (b * Real.cos θ + a * Real.sin θ) ^ 2)
      (fun θ₁ θ₂ hrel ↦ by exact hopfWeightSqRaw_wellDefined a b θ₁ θ₂ hrel) := rfl

/-- Evaluation of `hopfWeightSq` at `(θ : AddCircle Real.pi)`. -/
@[simp, grind =] theorem hopfWeightSq_mk (a b θ : ℝ) :
    hopfWeightSq a b (θ : AddCircle Real.pi) = (b * Real.cos θ + a * Real.sin θ) ^ 2 := rfl

/-- Continuity of `hopfWeightSq` on `AddCircle Real.pi`. -/
@[continuity, fun_prop] theorem continuous_hopfWeightSq (a b : ℝ) :
    Continuous (hopfWeightSq a b) := by
  rw [← (QuotientAddGroup.isOpenQuotientMap_mk
    (N := AddSubgroup.zmultiples Real.pi)).continuous_comp_iff]
  change Continuous (fun θ : ℝ ↦ (b * Real.cos θ + a * Real.sin θ) ^ 2); fun_prop

/-- Exact geodesic distance identity `(b cos ψ + a sin ψ)² = (a² + b²) sin²(dist(ψ, ψ_*))`
for `0 < a`. -/
theorem hopfWeightSq_eq_mul_sin_dist_sq {a : ℝ} (ha : 0 < a) (b : ℝ) (ψ : AddCircle Real.pi) :
    hopfWeightSq a b ψ = (a ^ 2 + b ^ 2) * Real.sin (dist ψ (hopfUnstablePsi a b)) ^ 2 := by
  induction ψ using Quotient.inductionOn' with
  | h θ =>
    let α := θ - Real.arctan (-b / a); let m := round (Real.pi⁻¹ * α); let φ := α - m * Real.pi
    have hdist : dist ((θ : AddCircle Real.pi)) (hopfUnstablePsi a b) = |φ| := by
      rw [dist_eq_norm, hopfUnstablePsi_def, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
    have hsin_abs : Real.sin |φ| ^ 2 = Real.sin φ ^ 2 := by
      rcases abs_cases φ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [rw [h1]; rw [h1, Real.sin_neg, neg_sq]]
    have hsin_sq : Real.sin α ^ 2 = Real.sin |φ| ^ 2 := by
      rw [hsin_abs, show α = φ + m * Real.pi by dsimp only [φ]; ring]
      rcases cos_sin_add_int_mul_pi φ m with ⟨_, hs⟩ | ⟨_, hs⟩ <;> [rw [hs]; rw [hs, neg_sq]]
    rw [hopfWeightSq_mk, b_cos_add_a_sin_eq_sqrt_mul_sin ha, mul_pow,
      Real.sq_sqrt (by positivity), hdist, hsin_sq]

/-- Uniform lower bound `a * sin ε ≤ |b cos θ + a sin θ|` when `0 < a`, `0 ≤ ε ≤ π / 2`, and
`ε ≤ dist (θ : AddCircle π) (hopfUnstablePsi a b)`. -/
theorem abs_b_cos_add_a_sin_ge_of_le_dist {a b θ ε : ℝ} (ha : 0 < a) (hε0 : 0 ≤ ε)
    (hεpi : ε ≤ Real.pi / 2) (hdist : ε ≤ dist (θ : AddCircle Real.pi) (hopfUnstablePsi a b)) :
    a * Real.sin ε ≤ |b * Real.cos θ + a * Real.sin θ| := by
  have hd_le : dist (θ : AddCircle Real.pi) (hopfUnstablePsi a b) ≤ Real.pi / 2 := by
    rw [dist_eq_norm]
    exact (AddCircle.norm_le_half_period Real.pi Real.pi_pos.ne').trans_eq
      (by rw [abs_of_pos Real.pi_pos])
  have hsin_ge := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hd_le hdist
  have hsin0 := Real.sin_nonneg_of_nonneg_of_le_pi hε0 (hεpi.trans (by linarith [Real.pi_pos]))
  rw [← sq_le_sq₀ (mul_nonneg ha.le hsin0) (abs_nonneg _), sq_abs,
    ← hopfWeightSq_mk a b θ, hopfWeightSq_eq_mul_sin_dist_sq ha]
  exact (show (a * Real.sin ε) ^ 2 = a ^ 2 * Real.sin ε ^ 2 by ring) ▸
    mul_le_mul (by linarith [sq_nonneg b]) (pow_le_pow_left₀ hsin0 hsin_ge 2)
      (sq_nonneg _) (by positivity)

private lemma hopfCosDivWRaw_wellDefined (a b : ℝ) :
    ∀ θ₁ θ₂ : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂ →
      Real.cos θ₁ / (b * Real.cos θ₁ + a * Real.sin θ₁) =
        Real.cos θ₂ / (b * Real.cos θ₂ + a * Real.sin θ₂) := by
  intro θ₁ θ₂ hrel; obtain ⟨k, rfl⟩ := leftRel_pi_iff.mp hrel
  rcases cos_sin_add_int_mul_pi θ₁ k with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · rw [hc, hs]
  · rw [hc, hs, show b * -Real.cos θ₁ + a * -Real.sin θ₁ = -(b * Real.cos θ₁ + a * Real.sin θ₁)
      by ring, neg_div_neg_eq]

/-- Projective ratio `cos ψ / (b cos ψ + a sin ψ)` on `AddCircle Real.pi` (totalized to `0` at
`hopfUnstablePsi a b`). -/
def hopfCosDivW (a b : ℝ) (ψ : AddCircle Real.pi) : ℝ :=
  Quotient.liftOn' ψ (fun θ ↦ Real.cos θ / (b * Real.cos θ + a * Real.sin θ))
    (fun θ₁ θ₂ hrel ↦ by exact hopfCosDivWRaw_wellDefined a b θ₁ θ₂ hrel)

/-- Definitional expansion of `hopfCosDivW`. -/
theorem hopfCosDivW_def (a b : ℝ) (ψ : AddCircle Real.pi) :
    hopfCosDivW a b ψ = Quotient.liftOn' ψ (fun θ ↦ Real.cos θ / (b * Real.cos θ + a * Real.sin θ))
      (fun θ₁ θ₂ hrel ↦ by exact hopfCosDivWRaw_wellDefined a b θ₁ θ₂ hrel) := rfl

/-- Evaluation of `hopfCosDivW` at `(θ : AddCircle Real.pi)`. -/
@[simp, grind =] theorem hopfCosDivW_mk (a b θ : ℝ) :
    hopfCosDivW a b (θ : AddCircle Real.pi) = Real.cos θ / (b * Real.cos θ + a * Real.sin θ) := rfl

/-- Continuity of `hopfCosDivW` away from `hopfUnstablePsi a b` (`0 < a`). -/
theorem continuousAt_hopfCosDivW {a : ℝ} (ha : 0 < a) (b : ℝ) {ψ : AddCircle Real.pi}
    (hψ : ψ ≠ hopfUnstablePsi a b) : ContinuousAt (hopfCosDivW a b) ψ := by
  induction ψ using Quotient.inductionOn' with
  | h θ =>
    rw [← (QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples Real.pi)).continuousAt_comp_iff]
    change ContinuousAt (fun φ : ℝ ↦ Real.cos φ / (b * Real.cos φ + a * Real.sin φ)) θ
    fun_prop (disch := exact (b_cos_add_a_sin_ne_zero_iff ha b θ).mpr hψ)

/-- Radial denominator `a r² + e^{-2 μ t} (μ - a r²)` of the noiseless Hopf flow. -/
def hopfDetDenom (μ a r t : ℝ) : ℝ := a * r ^ 2 + Real.exp (-2 * μ * t) * (μ - a * r ^ 2)

theorem hopfDetDenom_def (μ a r t : ℝ) :
    hopfDetDenom μ a r t = a * r ^ 2 + Real.exp (-2 * μ * t) * (μ - a * r ^ 2) := rfl

/-- Exponential factor `1 + (a r² / μ) (e^{2 μ t} - 1)` of the noiseless Hopf flow. -/
def hopfDetExpA (μ a r t : ℝ) : ℝ := 1 + (a * r ^ 2 / μ) * (Real.exp (2 * μ * t) - 1)
/-- Unnormalized planar tangent vector governing the noiseless angular trajectory. -/
def hopfDetVec (μ a b r t θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ,
  hopfDetExpA μ a r t * Real.sin θ + (b / a) * (hopfDetExpA μ a r t - 1) * Real.cos θ]
/-- Rescaled planar vector in variable `u = e^{-2 μ t}` governing the noiseless angle. -/
def hopfDetWVec (μ a b r θ u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[μ * a * u * Real.cos θ,
    (a * r ^ 2 + u * (μ - a * r ^ 2)) * (b * Real.cos θ + a * Real.sin θ) - μ * u * b * Real.cos θ]

theorem hopfDetWVec_def (μ a b r θ u : ℝ) :
    hopfDetWVec μ a b r θ u =
      !₂[μ * a * u * Real.cos θ,
        (a * r ^ 2 + u * (μ - a * r ^ 2)) * (b * Real.cos θ + a * Real.sin θ) -
          μ * u * b * Real.cos θ] := rfl
/-- Strict positivity of `a r² + u (μ - a r²)` for `0 < μ`, `0 < a`, `0 < r`, and `u ∈ [0, 1]`. -/
theorem hopfDetDenom_pos_of_mem_Icc {μ a r u : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hr : 0 < r) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 < a * r ^ 2 + u * (μ - a * r ^ 2) := by
  rw [show a * r ^ 2 + u * (μ - a * r ^ 2) = (1 - u) * (a * r ^ 2) + u * μ by ring]
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · positivity
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (mul_pos ha (sq_pos_of_pos hr)).le,
      mul_pos hu_pos hμ]
/-- Strict positivity of `hopfDetDenom μ a r t` for `0 < μ`, `0 < a`, and `0 ≤ t`. -/
theorem hopfDetDenom_pos {μ a r t : ℝ} (hμ : 0 < μ) (ha : 0 < a) (ht : 0 ≤ t) :
    0 < a * r ^ 2 + Real.exp (-2 * μ * t) * (μ - a * r ^ 2) := by
  have h1 : Real.exp (-2 * μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [show a * r ^ 2 + Real.exp (-2 * μ * t) * (μ - a * r ^ 2) =
    (1 - Real.exp (-2 * μ * t)) * (a * r ^ 2) + Real.exp (-2 * μ * t) * μ by ring]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg ha.le (sq_nonneg r)),
    mul_pos (Real.exp_pos (-2 * μ * t)) hμ]
private lemma hopfDetPsiRaw_wellDefined (a b eA : ℝ) :
    ∀ θ₁ θ₂ : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂ →
      projectiveAngle !₂[Real.cos θ₁, eA * Real.sin θ₁ + (b / a) * (eA - 1) * Real.cos θ₁] =
        projectiveAngle !₂[Real.cos θ₂, eA * Real.sin θ₂ + (b / a) * (eA - 1) * Real.cos θ₂] := by
  intro θ₁ θ₂ hrel; obtain ⟨k, rfl⟩ := leftRel_pi_iff.mp hrel
  rcases cos_sin_add_int_mul_pi θ₁ k with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · rw [hc, hs]
  · have hv : !₂[Real.cos (θ₁ + k * Real.pi),
        eA * Real.sin (θ₁ + k * Real.pi) + (b / a) * (eA - 1) * Real.cos (θ₁ + k * Real.pi)] =
        (-1 : ℝ) • !₂[Real.cos θ₁, eA * Real.sin θ₁ + (b / a) * (eA - 1) * Real.cos θ₁] := by
      ext i; fin_cases i <;> [simp [hc]; (simp [hc, hs]; ring)]
    rw [hv, projectiveAngle_smul (by norm_num)]

/-- Explicit deterministic Hopf projective-polar flow `Ξ_t(r, ψ) = (R_t, Ψ_t)` solving
`dR_t / dt = μ R_t - a R_t³` and `dΨ_t / dt = 2 R_t² cos Ψ_t (b cos Ψ_t + a sin Ψ_t)` for
`0 < μ`, `0 < a`, and `0 ≤ t` (defaulting to `p` outside this domain). -/
def hopfDetFlow (μ a b t : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    Set.Ioi (0 : ℝ) × AddCircle Real.pi :=
  if h : 0 < μ ∧ 0 < a ∧ 0 ≤ t then
    let r := p.1.1; let d := a * r ^ 2 + Real.exp (-2 * μ * t) * (μ - a * r ^ 2)
    let eA := 1 + (a * r ^ 2 / μ) * (Real.exp (2 * μ * t) - 1)
    (⟨Real.sqrt (μ * r ^ 2 / d),
        Real.sqrt_pos.mpr (div_pos (mul_pos h.1 (sq_pos_of_pos p.1.2))
          (by exact hopfDetDenom_pos h.1 h.2.1 h.2.2))⟩,
      Quotient.liftOn' p.2
        (fun θ ↦ projectiveAngle !₂[Real.cos θ,
          eA * Real.sin θ + (b / a) * (eA - 1) * Real.cos θ])
        (fun θ₁ θ₂ hrel ↦ by exact hopfDetPsiRaw_wellDefined a b eA θ₁ θ₂ hrel))
  else p

/-- Definitional expansion of `hopfDetFlow`. -/
theorem hopfDetFlow_def (μ a b t : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfDetFlow μ a b t p =
      if h : 0 < μ ∧ 0 < a ∧ 0 ≤ t then
        let r := p.1.1; let d := a * r ^ 2 + Real.exp (-2 * μ * t) * (μ - a * r ^ 2)
        let eA := 1 + (a * r ^ 2 / μ) * (Real.exp (2 * μ * t) - 1)
        (⟨Real.sqrt (μ * r ^ 2 / d),
            Real.sqrt_pos.mpr (div_pos (mul_pos h.1 (sq_pos_of_pos p.1.2))
              (by exact hopfDetDenom_pos h.1 h.2.1 h.2.2))⟩,
          Quotient.liftOn' p.2
            (fun θ ↦ projectiveAngle !₂[Real.cos θ,
              eA * Real.sin θ + (b / a) * (eA - 1) * Real.cos θ])
            (fun θ₁ θ₂ hrel ↦ by exact hopfDetPsiRaw_wellDefined a b eA θ₁ θ₂ hrel))
      else p := rfl

/-- Evaluation of `hopfDetFlow` on `(r, (θ : AddCircle Real.pi))` for
`0 < μ, 0 < a, 0 ≤ t`. -/
@[simp, grind =] theorem hopfDetFlow_mk {μ a : ℝ} (b : ℝ) {t : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (ht : 0 ≤ t) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi)) =
      (⟨Real.sqrt (μ * r.1 ^ 2 / (a * r.1 ^ 2 + Real.exp (-2 * μ * t) * (μ - a * r.1 ^ 2))),
          Real.sqrt_pos.mpr (div_pos (mul_pos hμ (sq_pos_of_pos r.2))
            (by exact hopfDetDenom_pos hμ ha ht))⟩,
        projectiveAngle
          !₂[Real.cos θ, (1 + (a * r.1 ^ 2 / μ) * (Real.exp (2 * μ * t) - 1)) * Real.sin θ +
            (b / a) * ((a * r.1 ^ 2 / μ) * (Real.exp (2 * μ * t) - 1)) * Real.cos θ]) := by
  rw [hopfDetFlow_def, dite_eq_left_of_eq_true (eq_true ⟨hμ, ha, ht⟩)]
  refine Prod.ext rfl ?_; change projectiveAngle !₂[Real.cos θ, _] = _
  congr 2; ext i; fin_cases i <;> simp

private lemma hopfDetFlow_mk_vec {μ a : ℝ} (b : ℝ) {t : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (ht : 0 ≤ t) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))).2 =
      projectiveAngle (hopfDetVec μ a b r.1 t θ) := by
  rw [hopfDetFlow_mk b hμ ha ht]; dsimp only
  congr 1; ext i; fin_cases i <;> simp [hopfDetVec, hopfDetExpA]

/-- Squared radial coordinate along `hopfDetFlow`. -/
theorem hopfDetFlow_fst_sq {μ a : ℝ} (b : ℝ) {t : ℝ} (hμ : 0 < μ) (ha : 0 < a) (ht : 0 ≤ t)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    (hopfDetFlow μ a b t p).1.1 ^ 2 =
      μ * p.1.1 ^ 2 / (a * p.1.1 ^ 2 + Real.exp (-2 * μ * t) * (μ - a * p.1.1 ^ 2)) := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with | h θ =>
    change (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))).1.1 ^ 2 = _
    rw [hopfDetFlow_mk b hμ ha ht]
    exact Real.sq_sqrt (div_pos (mul_pos hμ (sq_pos_of_pos r.2)) (hopfDetDenom_pos hμ ha ht)).le

/-- Identity law `hopfDetFlow μ a b 0 p = p`. -/
@[simp] theorem hopfDetFlow_zero (μ a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfDetFlow μ a b 0 p = p := by
  by_cases h : 0 < μ ∧ 0 < a
  · obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with | h θ =>
      change hopfDetFlow μ a b 0 (r, (θ : AddCircle Real.pi)) = (r, (θ : AddCircle Real.pi))
      rw [hopfDetFlow_mk b h.1 h.2 le_rfl]; refine Prod.ext ?_ ?_
      · ext; simp [mul_div_cancel_left₀ _ h.1.ne', Real.sqrt_sq r.2.le]
      · simp only [mul_zero, Real.exp_zero, sub_self, zero_mul, add_zero]
        simpa using projectiveAngle_smul_unit one_ne_zero θ
  · rw [hopfDetFlow_def, dite_eq_right_of_eq_false (eq_false fun h' ↦ h ⟨h'.1, h'.2.1⟩)]

private lemma hopfDetVec_ne_zero {μ a : ℝ} (b : ℝ) {t : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (ht : 0 ≤ t) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) : hopfDetVec μ a b r.1 t θ ≠ 0 := by
  intro hv; have h0 : Real.cos θ = 0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hv
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hv
  dsimp only [hopfDetVec] at h1; rw [h0, mul_zero, add_zero] at h1
  have hexp : 1 ≤ Real.exp (2 * μ * t) := Real.one_le_exp (by positivity)
  have heA : 1 ≤ hopfDetExpA μ a r.1 t := by
    have hmul : 0 ≤ (a * r.1 ^ 2 / μ) * (Real.exp (2 * μ * t) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hexp)
    dsimp only [hopfDetExpA]; linarith
  rcases mul_eq_zero.mp h1 with hA0 | hs0
  · linarith
  · linarith [Real.cos_sq_add_sin_sq θ, show Real.cos θ ^ 2 = 0 by rw [h0]; ring,
      show Real.sin θ ^ 2 = 0 by rw [hs0]; ring]
private lemma eA_eq_exp_mul_denom {μ a r t : ℝ} (hμ : 0 < μ) :
    hopfDetExpA μ a r t = Real.exp (2 * μ * t) * hopfDetDenom μ a r t / μ := by
  have hexp : Real.exp (2 * μ * t) * Real.exp (-2 * μ * t) = 1 := by
    rw [← Real.exp_add, show 2 * μ * t + -2 * μ * t = 0 by ring, Real.exp_zero]
  dsimp only [hopfDetExpA, hopfDetDenom]
  rw [mul_add, ← mul_assoc (Real.exp (2 * μ * t)) (Real.exp (-2 * μ * t)),
    show Real.exp (2 * μ * t) * Real.exp (-2 * μ * t) * (μ - a * r ^ 2) = μ - a * r ^ 2
      by rw [hexp, one_mul]]; field_simp [hμ.ne']; ring
private lemma hopfDetFlow_scaled_vec_eq {μ a : ℝ} (b : ℝ) {t : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    (μ * a * Real.exp (-2 * μ * t)) • hopfDetVec μ a b r.1 t θ =
      hopfDetWVec μ a b r.1 θ (Real.exp (-2 * μ * t)) := by
  have hexp : Real.exp (-2 * μ * t) * Real.exp (2 * μ * t) = 1 := by
    rw [← Real.exp_add, show -2 * μ * t + 2 * μ * t = 0 by ring, Real.exp_zero]
  ext i; fin_cases i
  · simp [hopfDetVec, hopfDetWVec, smul_eq_mul]
  · change (μ * a * Real.exp (-2 * μ * t)) *
        (hopfDetExpA μ a r.1 t * Real.sin θ + (b / a) * (hopfDetExpA μ a r.1 t - 1) * Real.cos θ) =
      (a * r.1 ^ 2 + Real.exp (-2 * μ * t) * (μ - a * r.1 ^ 2)) *
        (b * Real.cos θ + a * Real.sin θ) - μ * Real.exp (-2 * μ * t) * b * Real.cos θ
    dsimp only [hopfDetExpA]
    calc (μ * a * Real.exp (-2 * μ * t)) *
          ((1 + a * r.1 ^ 2 / μ * (Real.exp (2 * μ * t) - 1)) * Real.sin θ +
            b / a * (1 + a * r.1 ^ 2 / μ * (Real.exp (2 * μ * t) - 1) - 1) * Real.cos θ)
      _ = (μ * Real.exp (-2 * μ * t) + a * r.1 ^ 2 *
            (Real.exp (-2 * μ * t) * Real.exp (2 * μ * t) - Real.exp (-2 * μ * t))) *
            (b * Real.cos θ + a * Real.sin θ) -
          μ * Real.exp (-2 * μ * t) * b * Real.cos θ := by field_simp [hμ.ne', ha.ne']; ring
      _ = _ := by rw [hexp]; ring
/-- Strict positivity of `‖hopfDetWVec μ a b r.1 θ u‖` away from `hopfUnstablePsi a b` on `[0, 1]`
. -/
theorem hopfDetWVec_pos {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a) (r : Set.Ioi (0 : ℝ))
    {θ : ℝ} (hW₀ : b * Real.cos θ + a * Real.sin θ ≠ 0) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < ‖hopfDetWVec μ a b r.1 θ u‖ := by
  rw [norm_pos_iff]; intro h0; have h0_0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  have h0_1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  dsimp only [hopfDetWVec] at h0_0 h0_1
  have hd_pos := hopfDetDenom_pos_of_mem_Icc hμ ha r.2 hu0 hu1
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp only [mul_zero, zero_mul, add_zero, sub_zero] at h0_1
    exact mul_ne_zero (mul_ne_zero ha.ne' (pow_ne_zero 2 r.2.ne')) hW₀ h0_1
  · rcases eq_or_ne (Real.cos θ) 0 with hc0 | hcne
    · simp only [hc0, mul_zero, sub_zero, zero_add] at h0_1
      exact mul_ne_zero hd_pos.ne' (by simpa [hc0] using hW₀) h0_1
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hμ.ne' ha.ne') hu_pos.ne') hcne h0_0
/-- Explicit trigonometric identities for `(hopfDetFlow μ a b t p).2` in terms of `hopfDetWVec`. -/
theorem hopfDetFlow_w_trig {μ a : ℝ} (b : ℝ) {t : ℝ} (hμ : 0 < μ) (ha : 0 < a) (ht : 0 ≤ t)
    (r : Set.Ioi (0 : ℝ)) {θ : ℝ} (hW₀ : b * Real.cos θ + a * Real.sin θ ≠ 0) :
    let u := Real.exp (-2 * μ * t); let w := hopfDetWVec μ a b r.1 θ u
    let v := hopfDetVec μ a b r.1 t θ; let φ := Complex.arg ⟨v 0, v 1⟩
    (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))).2 = (φ : AddCircle Real.pi) ∧ 0 < ‖w‖ ∧
    |Real.cos φ| = (μ * a * u * |Real.cos θ|) / ‖w‖ ∧
    (b * Real.cos φ + a * Real.sin φ) ^ 2 =
      (a * hopfDetDenom μ a r.1 t * (b * Real.cos θ + a * Real.sin θ)) ^ 2 / ‖w‖ ^ 2 := by
  intro u w v φ; have hu_pos : 0 < u := Real.exp_pos _
  have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hv_ne : v ≠ 0 := hopfDetVec_ne_zero b hμ ha ht r θ
  have hw_pos : 0 < ‖w‖ := hopfDetWVec_pos b hμ ha r hW₀ hu_pos.le hu_le
  have hφ_eq : (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))).2 = (φ : AddCircle Real.pi) :=
    hopfDetFlow_mk_vec b hμ ha ht r θ
  have hw_ang : (φ : AddCircle Real.pi) = projectiveAngle w := by
    rw [← hφ_eq, hopfDetFlow_mk_vec b hμ ha ht r θ,
      ← projectiveAngle_smul (mul_ne_zero (mul_ne_zero hμ.ne' ha.ne') hu_pos.ne'),
      hopfDetFlow_scaled_vec_eq (t := t) b hμ ha r θ]
  obtain ⟨hcos_w, _⟩ := cos_sin_arg_mk (norm_pos_iff.mp hw_pos)
  obtain ⟨hcos_v, hsin_v⟩ := cos_sin_arg_mk hv_ne
  have hcos_eq : |Real.cos φ| = (μ * a * u * |Real.cos θ|) / ‖w‖ := by
    obtain ⟨k, hk⟩ :=
      leftRel_pi_iff.mp (QuotientAddGroup.leftRel_apply.mpr (QuotientAddGroup.eq.mp hw_ang))
    have hcs : |Real.cos φ| = |Real.cos (Complex.arg ⟨w 0, w 1⟩)| := by
      rcases cos_sin_add_int_mul_pi φ k with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
        [rw [hk, hc]; rw [hk, hc, abs_neg]]
    rw [hcs, hcos_w, abs_div, abs_of_pos hw_pos]; congr 1; change |μ * a * u * Real.cos θ| = _
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hμ, abs_of_pos ha, abs_of_pos hu_pos]
  have hsc := hopfDetFlow_scaled_vec_eq (t := t) b hμ ha r θ
  have hv0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsc
  have hv1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hsc
  simp only [PiLp.smul_apply, smul_eq_mul, hopfDetWVec, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hv0 hv1
  have hbv : (μ * a * u) * (b * v 0 + a * v 1) =
      a * hopfDetDenom μ a r.1 t * (b * Real.cos θ + a * Real.sin θ) := by
    calc (μ * a * u) * (b * v 0 + a * v 1)
        = b * ((μ * a * u) * v 0) + a * ((μ * a * u) * v 1) := by ring
      _ = b * (μ * a * u * Real.cos θ) +
            a * (hopfDetDenom μ a r.1 t * (b * Real.cos θ + a * Real.sin θ) -
              μ * u * b * Real.cos θ) := by rw [hv0, hv1]; rfl
      _ = _ := by ring
  have hnv : (μ * a * u) ^ 2 * ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_fin2, norm_sq_fin2, show (μ * a * u) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) =
      ((μ * a * u) * v 0) ^ 2 + ((μ * a * u) * v 1) ^ 2 by ring, hv0, hv1]; rfl
  have hW_sq : (b * Real.cos φ + a * Real.sin φ) ^ 2 =
      (a * hopfDetDenom μ a r.1 t * (b * Real.cos θ + a * Real.sin θ)) ^ 2 / ‖w‖ ^ 2 := by
    rw [show b * Real.cos φ + a * Real.sin φ = (b * v 0 + a * v 1) / ‖v‖ by
        rw [hcos_v, hsin_v]; ring, div_pow, ← hnv, ← hbv, mul_pow]
    field_simp [hμ.ne', ha.ne', hu_pos.ne', (norm_pos_iff.mpr hv_ne).ne']
  exact ⟨hφ_eq, hw_pos, hcos_eq, hW_sq⟩

/-- Along `hopfDetFlow`, points outside `hopfUnstablePsi a b` remain outside `hopfUnstablePsi a b`
for all `t ≥ 0`. -/
theorem hopfDetFlow_snd_ne_hopfUnstablePsi {μ a : ℝ} (b : ℝ) {t : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (ht : 0 ≤ t) {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi} (hp : p.2 ≠ hopfUnstablePsi a b) :
    (hopfDetFlow μ a b t p).2 ≠ hopfUnstablePsi a b := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    have hW₀ := (b_cos_add_a_sin_ne_zero_iff ha b θ).mpr hp
    obtain ⟨hφ_eq, hw_pos, _, hW_sq⟩ := hopfDetFlow_w_trig b hμ ha ht r hW₀
    change (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))).2 ≠ hopfUnstablePsi a b
    rw [hφ_eq, ← b_cos_add_a_sin_ne_zero_iff ha b]
    intro h0; rw [h0, zero_pow two_ne_zero] at hW_sq
    have hden := hopfDetDenom_pos (r := r.1) hμ ha ht
    have hnum := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha.ne' hden.ne') hW₀)
    exact div_ne_zero hnum (pow_ne_zero 2 hw_pos.ne') hW_sq.symm

/-- Fixed-point invariance of `hopfDetFlow` at `(√(μ/a), [π/2])`. -/
theorem hopfDetFlow_stable_fixedPoint {μ a : ℝ} (b : ℝ) {t : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (ht : 0 ≤ t) :
    hopfDetFlow μ a b t (⟨Real.sqrt (μ / a), Real.sqrt_pos.mpr (div_pos hμ ha)⟩,
        ((Real.pi / 2 : ℝ) : AddCircle Real.pi)) =
      (⟨Real.sqrt (μ / a), Real.sqrt_pos.mpr (div_pos hμ ha)⟩,
        ((Real.pi / 2 : ℝ) : AddCircle Real.pi)) := by
  have hr0 : Real.sqrt (μ / a) ^ 2 = μ / a := Real.sq_sqrt (div_pos hμ ha).le
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [hopfDetFlow_mk b hμ ha ht]
    simp [hr0, mul_div_cancel₀ _ ha.ne', mul_div_cancel_left₀ _ hμ.ne']
  · rw [hopfDetFlow_mk_vec b hμ ha ht]
    have hpos : 0 < hopfDetExpA μ a (Real.sqrt (μ / a)) t := by
      have := Real.one_le_exp (by positivity : 0 ≤ 2 * μ * t); dsimp only [hopfDetExpA]; positivity
    have hv : hopfDetVec μ a b (Real.sqrt (μ / a)) t (Real.pi / 2) =
        hopfDetExpA μ a (Real.sqrt (μ / a)) t •
          !₂[Real.cos (Real.pi / 2), Real.sin (Real.pi / 2)] := by
      ext i; fin_cases i <;> simp [hopfDetVec, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hv, projectiveAngle_smul_unit hpos.ne']

/-- Fixed-point invariance of `hopfDetFlow` at `(√(μ/a), hopfUnstablePsi a b)`. -/
theorem hopfDetFlow_unstable_fixedPoint {μ a : ℝ} (b : ℝ) {t : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (ht : 0 ≤ t) :
    hopfDetFlow μ a b t (⟨Real.sqrt (μ / a), Real.sqrt_pos.mpr (div_pos hμ ha)⟩,
        hopfUnstablePsi a b) =
      (⟨Real.sqrt (μ / a), Real.sqrt_pos.mpr (div_pos hμ ha)⟩, hopfUnstablePsi a b) := by
  have hr0 : Real.sqrt (μ / a) ^ 2 = μ / a := Real.sq_sqrt (div_pos hμ ha).le
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [hopfUnstablePsi_def, hopfDetFlow_mk b hμ ha ht]
    simp [hr0, mul_div_cancel₀ _ ha.ne', mul_div_cancel_left₀ _ hμ.ne']
  · rw [hopfUnstablePsi_def, hopfDetFlow_mk_vec b hμ ha ht]
    have hW : b * Real.cos (Real.arctan (-b / a)) + a * Real.sin (Real.arctan (-b / a)) = 0 := by
      rw [b_cos_add_a_sin_eq_sqrt_mul_sin ha]; simp
    have hsin : Real.sin (Real.arctan (-b / a)) = -(b / a) * Real.cos (Real.arctan (-b / a)) := by
      rw [neg_div] at hW ⊢; field_simp [ha.ne']; linarith
    have hv : hopfDetVec μ a b (Real.sqrt (μ / a)) t (Real.arctan (-b / a)) =
        (1 : ℝ) • !₂[Real.cos (Real.arctan (-b / a)), Real.sin (Real.arctan (-b / a))] := by
      ext i; fin_cases i <;> [simp [hopfDetVec]; (simp [hopfDetVec, hsin]; ring)]
    rw [hv, projectiveAngle_smul_unit one_ne_zero]

/-- Semigroup flow property
`hopfDetFlow μ a b (s + t) p = hopfDetFlow μ a b t (hopfDetFlow μ a b s p)`. -/
theorem hopfDetFlow_add {μ a : ℝ} (b : ℝ) {s t : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfDetFlow μ a b (s + t) p = hopfDetFlow μ a b t (hopfDetFlow μ a b s p) := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with | h θ =>
    have hst := add_nonneg hs ht; let d₁ := hopfDetDenom μ a r.1 s
    have hd₁ : 0 < d₁ := hopfDetDenom_pos hμ ha hs
    let R₁ : Set.Ioi (0 : ℝ) := ⟨Real.sqrt (μ * r.1 ^ 2 / d₁),
      Real.sqrt_pos.mpr (div_pos (mul_pos hμ (sq_pos_of_pos r.2)) hd₁)⟩
    let v₁ := hopfDetVec μ a b r.1 s θ; have hv₁_ne := hopfDetVec_ne_zero b hμ ha hs r θ
    let φ := Complex.arg ⟨v₁ 0, v₁ 1⟩; have hnv : ‖v₁‖ ≠ 0 := norm_ne_zero_iff.mpr hv₁_ne
    have hR₁_sq : R₁.1 ^ 2 = μ * r.1 ^ 2 / d₁ :=
      Real.sq_sqrt (div_pos (mul_pos hμ (sq_pos_of_pos r.2)) hd₁).le
    obtain ⟨hcosφ, hsinφ⟩ := cos_sin_arg_mk hv₁_ne
    have hexp_s : Real.exp (-2 * μ * s) * Real.exp (2 * μ * s) = 1 := by
      rw [← Real.exp_add, show -2 * μ * s + 2 * μ * s = 0 by ring, Real.exp_zero]
    have hstep1 :
        hopfDetFlow μ a b s (r, (θ : AddCircle Real.pi)) = (R₁, (φ : AddCircle Real.pi)) :=
      Prod.ext (by rw [hopfDetFlow_mk b hμ ha hs]; rfl) (hopfDetFlow_mk_vec b hμ ha hs r θ)
    change hopfDetFlow μ a b (s + t) (r, (θ : AddCircle Real.pi)) =
      hopfDetFlow μ a b t (hopfDetFlow μ a b s (r, (θ : AddCircle Real.pi)))
    rw [hstep1]; refine Prod.ext (Subtype.ext ?_) ?_
    · rw [← sq_eq_sq₀ (hopfDetFlow μ a b (s + t) _).1.2.le (hopfDetFlow μ a b t _).1.2.le,
        hopfDetFlow_fst_sq b hμ ha hst, hopfDetFlow_fst_sq b hμ ha ht, hR₁_sq,
        show Real.exp (-2 * μ * (s + t)) = Real.exp (-2 * μ * s) * Real.exp (-2 * μ * t) by
          rw [← Real.exp_add]; congr 1; ring]
      change μ * r.1 ^ 2 /
          (a * r.1 ^ 2 + Real.exp (-2 * μ * s) * Real.exp (-2 * μ * t) * (μ - a * r.1 ^ 2)) =
        μ * (μ * r.1 ^ 2 / d₁) / (a * (μ * r.1 ^ 2 / d₁) +
          Real.exp (-2 * μ * t) * (μ - a * (μ * r.1 ^ 2 / d₁)))
      rw [show a * r.1 ^ 2 + Real.exp (-2 * μ * s) * Real.exp (-2 * μ * t) * (μ - a * r.1 ^ 2) =
        a * r.1 ^ 2 + Real.exp (-2 * μ * t) * (d₁ - a * r.1 ^ 2) from by
          dsimp only [d₁, hopfDetDenom]; ring]; field_simp [hμ.ne', hd₁.ne']
    · rw [hopfDetFlow_mk_vec b hμ ha hst, hopfDetFlow_mk_vec b hμ ha ht]
      have heA_prod :
          hopfDetExpA μ a R₁.1 t * hopfDetExpA μ a r.1 s = hopfDetExpA μ a r.1 (s + t) := by
        dsimp only [hopfDetExpA]
        rw [hR₁_sq, show Real.exp (2 * μ * (s + t)) = Real.exp (2 * μ * s) * Real.exp (2 * μ * t) by
            rw [← Real.exp_add]; congr 1; ring,
          show 1 + a * r.1 ^ 2 / μ * (Real.exp (2 * μ * s) - 1) = hopfDetExpA μ a r.1 s from rfl,
          eA_eq_exp_mul_denom (μ := μ) (a := a) (r := r.1) (t := s) hμ]
        have hd₁_mul :
            d₁ * Real.exp (2 * μ * s) = a * r.1 ^ 2 * Real.exp (2 * μ * s) + (μ - a * r.1 ^ 2) := by
          dsimp only [d₁, hopfDetDenom]
          rw [add_mul, mul_assoc (Real.exp (-2 * μ * s)), mul_comm (μ - a * r.1 ^ 2),
            ← mul_assoc (Real.exp (-2 * μ * s)), hexp_s, one_mul, mul_comm (a * r.1 ^ 2)]
        calc (1 + a * (μ * r.1 ^ 2 / d₁) / μ * (Real.exp (2 * μ * t) - 1)) *
              (Real.exp (2 * μ * s) * d₁ / μ)
          _ = (d₁ * Real.exp (2 * μ * s) + a * r.1 ^ 2 * Real.exp (2 * μ * s) *
                (Real.exp (2 * μ * t) - 1)) / μ := by field_simp [hμ.ne', hd₁.ne']
          _ = _ := by rw [hd₁_mul]; field_simp [hμ.ne']; ring
      have hv_eq : hopfDetVec μ a b R₁.1 t φ = (‖v₁‖⁻¹ : ℝ) • hopfDetVec μ a b r.1 (s + t) θ := by
        ext i; fin_cases i
        · change Real.cos φ = ‖v₁‖⁻¹ * Real.cos θ; rw [hcosφ, show v₁ 0 = Real.cos θ from rfl]; ring
        · change hopfDetExpA μ a R₁.1 t * Real.sin φ +
              b / a * (hopfDetExpA μ a R₁.1 t - 1) * Real.cos φ =
            ‖v₁‖⁻¹ * (hopfDetExpA μ a r.1 (s + t) * Real.sin θ +
              b / a * (hopfDetExpA μ a r.1 (s + t) - 1) * Real.cos θ)
          rw [hsinφ, hcosφ]; change hopfDetExpA μ a R₁.1 t * (v₁ 1 / ‖v₁‖) +
            b / a * (hopfDetExpA μ a R₁.1 t - 1) * (v₁ 0 / ‖v₁‖) = _
          have hv1_0 : v₁ 0 = Real.cos θ := rfl
          have hv1_1 : v₁ 1 = hopfDetExpA μ a r.1 s * Real.sin θ +
              (b / a) * (hopfDetExpA μ a r.1 s - 1) * Real.cos θ := rfl
          rw [hv1_0, hv1_1, ← heA_prod]; field_simp [ha.ne', hnv]; ring
      rw [hv_eq, projectiveAngle_smul (inv_ne_zero hnv)]

/-- Derivative of the radial coordinate `t ↦ (hopfDetFlow μ a b t p).1.1` within `[0, ∞)`. -/
theorem hasDerivWithinAt_hopfDetFlow_fst {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (hopfDetFlow μ a b s p).1.1)
      (μ * (hopfDetFlow μ a b t p).1.1 - a * (hopfDetFlow μ a b t p).1.1 ^ 3) (Set.Ici 0) t := by
  let r := p.1.1; let d : ℝ → ℝ := fun s ↦ hopfDetDenom μ a r s
  let R : ℝ → ℝ := fun s ↦ Real.sqrt (μ * r ^ 2 / d s)
  have heq : Set.EqOn (fun s ↦ (hopfDetFlow μ a b s p).1.1) R (Set.Ici 0) := fun s hs ↦ by
    obtain ⟨r₀, ψ⟩ := p; induction ψ using Quotient.inductionOn' with | h θ =>
      change (hopfDetFlow μ a b s (r₀, (θ : AddCircle Real.pi))).1.1 = R s
      rw [hopfDetFlow_mk b hμ ha hs]; rfl
  have hd_pos : 0 < d t := hopfDetDenom_pos (r := r) hμ ha ht
  have hd_deriv : HasDerivAt d (-2 * μ * Real.exp (-2 * μ * t) * (μ - a * r ^ 2)) t :=
    (((by simpa using ((hasDerivAt_id t).const_mul (-2 * μ)).exp :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * μ * s)) (Real.exp (-2 * μ * t) * (-2 * μ)) t).mul_const
      (μ - a * r ^ 2)).const_add (a * r ^ 2)).congr_deriv (by ring)
  have hq_pos : 0 < μ * r ^ 2 / d t := div_pos (mul_pos hμ (sq_pos_of_pos p.1.2)) hd_pos
  have hq_deriv : HasDerivAt (fun s ↦ μ * r ^ 2 / d s)
      (2 * μ * (μ * r ^ 2 / d t) * (Real.exp (-2 * μ * t) * (μ - a * r ^ 2) / d t)) t :=
    ((hasDerivAt_const t (μ * r ^ 2)).div hd_deriv hd_pos.ne').congr_deriv
      (by field_simp [hd_pos.ne']; ring)
  have hR_deriv : HasDerivAt R (μ * R t - a * R t ^ 3) t := by
    refine (hq_deriv.sqrt hq_pos.ne').congr_deriv ?_
    have hR_sq : R t ^ 2 = μ * r ^ 2 / d t := Real.sq_sqrt hq_pos.le
    have hR_pos : 0 < R t := Real.sqrt_pos.mpr hq_pos
    have h_diff : μ - a * R t ^ 2 = μ * (Real.exp (-2 * μ * t) * (μ - a * r ^ 2)) / d t := by
      have hsub : d t - a * r ^ 2 = Real.exp (-2 * μ * t) * (μ - a * r ^ 2) := by
        dsimp only [d, hopfDetDenom]; ring
      rw [hR_sq]
      calc μ - a * (μ * r ^ 2 / d t) = μ * (d t - a * r ^ 2) / d t := by field_simp [hd_pos.ne']
        _ = _ := by rw [hsub]
    rw [show μ * R t - a * R t ^ 3 = R t * (μ - a * R t ^ 2) by ring, h_diff]
    change (2 * μ * (μ * r ^ 2 / d t) *
      (Real.exp (-2 * μ * t) * (μ - a * r ^ 2) / d t)) / (2 * R t) = _
    rw [← hR_sq]; field_simp [hR_pos.ne', hd_pos.ne']
  have hRt : (hopfDetFlow μ a b t p).1.1 = R t := heq ht
  rw [hRt]; exact hR_deriv.hasDerivWithinAt.congr heq hRt

/-- Two-sided derivative of the radial coordinate `t ↦ (hopfDetFlow μ a b t p).1.1` for `0 < t`. -/
theorem hasDerivAt_hopfDetFlow_fst {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (hopfDetFlow μ a b s p).1.1)
      (μ * (hopfDetFlow μ a b t p).1.1 - a * (hopfDetFlow μ a b t p).1.1 ^ 3) t :=
  (hasDerivWithinAt_hopfDetFlow_fst b hμ ha p ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma hasDerivAt_local_angle_lift_ge_zero {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (r : Set.Ioi (0 : ℝ)) (θ₀ : ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∃ α : ℝ → ℝ, (∀ᶠ t in 𝓝[Set.Ici 0] t₀,
        (α t : AddCircle Real.pi) = (hopfDetFlow μ a b t (r, (θ₀ : AddCircle Real.pi))).2) ∧
      HasDerivAt α (hopfPsiDrift a b (hopfDetFlow μ a b t₀ (r, (θ₀ : AddCircle Real.pi)))) t₀ := by
  let u₁ : ℝ → ℝ := fun _ ↦ Real.cos θ₀
  let u₂ : ℝ → ℝ := fun t ↦ hopfDetExpA μ a r.1 t * Real.sin θ₀ +
    (b / a) * (hopfDetExpA μ a r.1 t - 1) * Real.cos θ₀
  let v₀ := hopfDetVec μ a b r.1 t₀ θ₀; have hv₀_ne := hopfDetVec_ne_zero b hμ ha ht₀ r θ₀
  let φ₀ := Complex.arg ⟨v₀ 0, v₀ 1⟩
  let x : ℝ → ℝ := fun t ↦ Real.cos φ₀ * u₁ t + Real.sin φ₀ * u₂ t
  let y : ℝ → ℝ := fun t ↦ -Real.sin φ₀ * u₁ t + Real.cos φ₀ * u₂ t
  let α : ℝ → ℝ := fun t ↦ φ₀ + Real.arctan (y t / x t)
  obtain ⟨hcosφ₀, hsinφ₀⟩ := cos_sin_arg_mk hv₀_ne
  have hnv : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀_ne
  have hx₀ : x t₀ = ‖v₀‖ := by
    dsimp only [x]; rw [hcosφ₀, hsinφ₀]; change (v₀ 0 / ‖v₀‖) * v₀ 0 + (v₀ 1 / ‖v₀‖) * v₀ 1 = ‖v₀‖
    field_simp [hnv]; linarith [norm_sq_fin2 v₀]
  have hy₀ : y t₀ = 0 := by
    dsimp only [y]; rw [hcosφ₀, hsinφ₀]
    change -(v₀ 1 / ‖v₀‖) * v₀ 0 + (v₀ 0 / ‖v₀‖) * v₀ 1 = 0; ring
  have hx_cont : Continuous x := by dsimp only [x, u₁, u₂, hopfDetExpA]; fun_prop
  refine ⟨α, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (hx_cont.continuousAt.eventually (lt_mem_nhds (hx₀ ▸ norm_pos_iff.mpr hv₀_ne)))]
      with t (ht : 0 ≤ t) hxt
    rw [hopfDetFlow_mk_vec b hμ ha ht]
    let γ := Real.arctan (y t / x t); have hcosγ_pos : 0 < Real.cos γ := Real.cos_arctan_pos _
    have hsinγ : Real.sin γ = (y t / x t) * Real.cos γ := by
      dsimp only [γ]; rw [Real.sin_arctan, Real.cos_arctan]; ring
    have hxy_rot :
        hopfDetVec μ a b r.1 t θ₀ = (x t / Real.cos γ) • !₂[Real.cos (α t), Real.sin (α t)] := by
      ext i; fin_cases i
      · change u₁ t = (x t / Real.cos γ) * Real.cos (φ₀ + γ); rw [Real.cos_add]
        rw [show (x t / Real.cos γ) * (Real.cos φ₀ * Real.cos γ - Real.sin φ₀ * Real.sin γ) =
            Real.cos φ₀ * x t - Real.sin φ₀ * y t by rw [hsinγ]; field_simp [hcosγ_pos.ne']]
        dsimp only [x, y]; linear_combination (u₁ t) * (Real.cos_sq_add_sin_sq φ₀).symm
      · change u₂ t = (x t / Real.cos γ) * Real.sin (φ₀ + γ); rw [Real.sin_add]
        rw [show (x t / Real.cos γ) * (Real.sin φ₀ * Real.cos γ + Real.cos φ₀ * Real.sin γ) =
            Real.sin φ₀ * x t + Real.cos φ₀ * y t by rw [hsinγ]; field_simp [hcosγ_pos.ne']]
        dsimp only [x, y]; linear_combination (u₂ t) * (Real.cos_sq_add_sin_sq φ₀).symm
    rw [hxy_rot, projectiveAngle_smul_unit (div_ne_zero hxt.ne' hcosγ_pos.ne')]
  · have heA_deriv : HasDerivAt (fun t ↦ hopfDetExpA μ a r.1 t)
        (2 * a * r.1 ^ 2 * Real.exp (2 * μ * t₀)) t₀ := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * μ * t))
          (Real.exp (2 * μ * t₀) * (2 * μ)) t₀ := by
        simpa using ((hasDerivAt_id t₀).const_mul (2 * μ)).exp
      exact (((hexp.sub_const 1).const_mul (a * r.1 ^ 2 / μ)).const_add 1).congr_deriv
        (by field_simp [hμ.ne'])
    have hu₂_deriv : HasDerivAt u₂
        ((2 * a * r.1 ^ 2 * Real.exp (2 * μ * t₀)) * (Real.sin θ₀ + (b / a) * Real.cos θ₀)) t₀ :=
      ((heA_deriv.mul_const (Real.sin θ₀)).add
        (((heA_deriv.sub_const 1).const_mul (b / a)).mul_const (Real.cos θ₀))).congr_deriv (by ring)
    have hx_deriv : HasDerivAt x (Real.sin φ₀ * ((2 * a * r.1 ^ 2 * Real.exp (2 * μ * t₀)) *
        (Real.sin θ₀ + (b / a) * Real.cos θ₀))) t₀ :=
      (((hasDerivAt_const t₀ (Real.cos θ₀)).const_mul (Real.cos φ₀)).fun_add
        (hu₂_deriv.const_mul (Real.sin φ₀))).congr_deriv (by ring)
    have hy_deriv : HasDerivAt y (Real.cos φ₀ * ((2 * a * r.1 ^ 2 * Real.exp (2 * μ * t₀)) *
        (Real.sin θ₀ + (b / a) * Real.cos θ₀))) t₀ :=
      (((hasDerivAt_const t₀ (Real.cos θ₀)).const_mul (-Real.sin φ₀)).fun_add
        (hu₂_deriv.const_mul (Real.cos φ₀))).congr_deriv (by ring)
    have hdiv_deriv : HasDerivAt (fun t ↦ y t / x t)
        ((Real.cos φ₀ * ((2 * a * r.1 ^ 2 * Real.exp (2 * μ * t₀)) *
          (Real.sin θ₀ + (b / a) * Real.cos θ₀))) / ‖v₀‖) t₀ :=
      (hy_deriv.div hx_deriv (hx₀ ▸ hnv)).congr_deriv (by rw [hy₀, hx₀]; field_simp [hnv]; ring)
    have hα_deriv : HasDerivAt α
        ((Real.cos φ₀ * ((2 * a * r.1 ^ 2 * Real.exp (2 * μ * t₀)) *
          (Real.sin θ₀ + (b / a) * Real.cos θ₀))) / ‖v₀‖) t₀ :=
      (hdiv_deriv.arctan.const_add φ₀).congr_deriv (by rw [hy₀, hx₀]; simp)
    refine hα_deriv.congr_deriv ?_
    have hd_ne : hopfDetDenom μ a r.1 t₀ ≠ 0 := (hopfDetDenom_pos (r := r.1) hμ ha ht₀).ne'
    have hR_sq : (hopfDetFlow μ a b t₀ (r, (θ₀ : AddCircle Real.pi))).1.1 ^ 2 =
        μ * r.1 ^ 2 / hopfDetDenom μ a r.1 t₀ :=
      hopfDetFlow_fst_sq b hμ ha ht₀ (r, (θ₀ : AddCircle Real.pi))
    have hsnd := hopfDetFlow_mk_vec b hμ ha ht₀ r θ₀
    rw [show hopfDetFlow μ a b t₀ (r, (θ₀ : AddCircle Real.pi)) =
        ((hopfDetFlow μ a b t₀ (r, (θ₀ : AddCircle Real.pi))).1, (φ₀ : AddCircle Real.pi)) from
      Prod.ext rfl hsnd, hopfPsiDrift_mk, hR_sq, hcosφ₀, hsinφ₀]
    change (v₀ 0 / ‖v₀‖ *
        (2 * a * r.1 ^ 2 * Real.exp (2 * μ * t₀) * (Real.sin θ₀ + b / a * Real.cos θ₀))) / ‖v₀‖ =
      2 * (μ * r.1 ^ 2 / hopfDetDenom μ a r.1 t₀) * (v₀ 0 / ‖v₀‖) *
        (b * (v₀ 0 / ‖v₀‖) + a * (v₀ 1 / ‖v₀‖))
    have hv₀_0 : v₀ 0 = Real.cos θ₀ := rfl
    have hv₀_1 : v₀ 1 = hopfDetExpA μ a r.1 t₀ * Real.sin θ₀ +
        (b / a) * (hopfDetExpA μ a r.1 t₀ - 1) * Real.cos θ₀ := rfl
    have hcomb : b * (v₀ 0 / ‖v₀‖) + a * (v₀ 1 / ‖v₀‖) =
        hopfDetExpA μ a r.1 t₀ * (b * Real.cos θ₀ + a * Real.sin θ₀) / ‖v₀‖ := by
      rw [hv₀_0, hv₀_1]; field_simp [ha.ne', hnv]; ring
    rw [hcomb, hv₀_0, eA_eq_exp_mul_denom hμ]
    field_simp [hμ.ne', ha.ne', hnv, hd_ne]; ring

/-- Chain rule along `hopfDetFlow` within `[0, ∞)` (including `t₀ = 0`). -/
theorem hasDerivWithinAt_comp_hopfDetFlow {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ if hr : 0 < q.1 then F (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0) U)
    {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hmem : ∀ φ : ℝ, (φ : AddCircle Real.pi) = (hopfDetFlow μ a b t₀ p).2 →
      ((hopfDetFlow μ a b t₀ p).1.1, φ) ∈ U) :
    HasDerivWithinAt (fun t ↦ F (hopfDetFlow μ a b t p))
      (hopfGen0 μ a b F (hopfDetFlow μ a b t₀ p)) (Set.Ici 0) t₀ := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with | h θ₀ =>
    let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ₀ : AddCircle Real.pi))
    obtain ⟨α, hα_eq, hα_deriv⟩ := hasDerivAt_local_angle_lift_ge_zero b hμ ha r θ₀ ht₀
    have hR_deriv := hasDerivWithinAt_hopfDetFlow_fst b hμ ha p₀ ht₀
    let R : ℝ → ℝ := fun t ↦ (hopfDetFlow μ a b t p₀).1.1
    let liftF : ℝ × ℝ → ℝ :=
      fun q ↦ if hr : 0 < q.1 then F (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0
    have hα_t₀ := hα_eq.self_of_nhdsWithin ht₀
    have hdiff : DifferentiableAt ℝ liftF (R t₀, α t₀) :=
      (hF.contDiffAt (hU.mem_nhds (hmem (α t₀) hα_t₀))).differentiableAt one_ne_zero
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivWithinAt t₀
      (HasDerivWithinAt.prodMk hR_deriv hα_deriv.hasDerivWithinAt)
    have hev : (fun t ↦ liftF (R t, α t)) =ᶠ[𝓝[Set.Ici 0] t₀]
        fun t ↦ F (hopfDetFlow μ a b t p₀) := by
      filter_upwards [hα_eq] with t ht
      have hpos : 0 < R t := (hopfDetFlow μ a b t p₀).1.2
      dsimp only [liftF, R]; rw [dite_eq_left_of_eq_true (eq_true hpos), ht]
    refine (hcomp.congr_of_eventuallyEq hev.symm (hev.self_of_nhdsWithin ht₀).symm).congr_deriv ?_
    have hR0 : 0 < R t₀ := (hopfDetFlow μ a b t₀ p₀).1.2
    have hpt_eq : (⟨R t₀, hR0⟩, (α t₀ : AddCircle Real.pi)) = hopfDetFlow μ a b t₀ p₀ :=
      Prod.ext rfl hα_t₀
    have hpR : partialR F (hopfDetFlow μ a b t₀ p₀) = fderiv ℝ liftF (R t₀, α t₀) (1, 0) := by
      rw [← hpt_eq, partialR_def]
      exact (hdiff.hasFDerivAt.comp_hasDerivAt (R t₀)
        ((hasDerivAt_id (R t₀)).prodMk (hasDerivAt_const (R t₀) (α t₀)))).deriv
    have hpPsi : partialPsi F (hopfDetFlow μ a b t₀ p₀) = fderiv ℝ liftF (R t₀, α t₀) (0, 1) := by
      have hfun : (fun φ : ℝ ↦ F (⟨R t₀, hR0⟩, (φ : AddCircle Real.pi))) =
          fun φ : ℝ ↦ liftF (R t₀, φ) :=
        funext fun φ ↦ by dsimp only [liftF]; rw [dite_eq_left_of_eq_true (eq_true hR0)]
      rw [← hpt_eq, partialPsi_mk, hfun]
      exact (hdiff.hasFDerivAt.comp_hasDerivAt (α t₀)
        ((hasDerivAt_const (α t₀) (R t₀)).prodMk (hasDerivAt_id (α t₀)))).deriv
    have hvec : ((μ * R t₀ - a * R t₀ ^ 3, hopfPsiDrift a b (hopfDetFlow μ a b t₀ p₀)) : ℝ × ℝ) =
        (μ * R t₀ - a * R t₀ ^ 3) • ((1 : ℝ), (0 : ℝ)) +
          hopfPsiDrift a b (hopfDetFlow μ a b t₀ p₀) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hpR, ← hpPsi, hopfGen0_apply]

/-- Two-sided chain rule along `hopfDetFlow` for `0 < t₀`. -/
theorem hasDerivAt_comp_hopfDetFlow {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ if hr : 0 < q.1 then F (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0) U)
    {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hmem : ∀ φ : ℝ, (φ : AddCircle Real.pi) = (hopfDetFlow μ a b t₀ p).2 →
      ((hopfDetFlow μ a b t₀ p).1.1, φ) ∈ U) :
    HasDerivAt (fun t ↦ F (hopfDetFlow μ a b t p))
      (hopfGen0 μ a b F (hopfDetFlow μ a b t₀ p)) t₀ :=
  (hasDerivWithinAt_comp_hopfDetFlow b hμ ha hU hF ht₀.le hmem).hasDerivAt (Ici_mem_nhds ht₀)

/-- Continuity of `t ↦ hopfDetFlow μ a b t p` on `[0, ∞)`. -/
theorem continuousOn_hopfDetFlow {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    ContinuousOn (fun t ↦ hopfDetFlow μ a b t p) (Set.Ici 0) := by
  intro t (ht : 0 ≤ t); obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with | h θ₀ =>
    let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ₀ : AddCircle Real.pi))
    have hfst : ContinuousWithinAt (fun s ↦ (hopfDetFlow μ a b s p₀).1) (Set.Ici 0) t :=
      tendsto_subtype_rng.mpr (hasDerivWithinAt_hopfDetFlow_fst b hμ ha p₀ ht).continuousWithinAt
    obtain ⟨α, hα_eq, hα_deriv⟩ := hasDerivAt_local_angle_lift_ge_zero b hμ ha r θ₀ ht
    have hsnd : ContinuousWithinAt (fun s ↦ (hopfDetFlow μ a b s p₀).2) (Set.Ici 0) t :=
      (QuotientAddGroup.continuous_mk.continuousAt.comp
        hα_deriv.continuousAt).continuousWithinAt.congr_of_eventuallyEq
        (EventuallyEq.symm hα_eq) (hα_eq.self_of_nhdsWithin ht).symm
    exact hfst.prodMk hsnd

/-- Asymptotic convergence of `hopfDetFlow μ a b t p` to `(√(μ/a), [π/2])` as `t → ∞` whenever
`0 < μ`, `0 < a`, and `p.2 ≠ hopfUnstablePsi a b`. -/
theorem tendsto_hopfDetFlow_atTop {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi} (hp : p.2 ≠ hopfUnstablePsi a b) :
    Tendsto (fun t ↦ hopfDetFlow μ a b t p) atTop
      (𝓝 (⟨Real.sqrt (μ / a), Real.sqrt_pos.mpr (div_pos hμ ha)⟩,
        ((Real.pi / 2 : ℝ) : AddCircle Real.pi))) := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with | h θ =>
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-2 * μ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * μ < 0)
        |>.congr fun t ↦ by change (-2 * μ) * t = -2 * μ * t; ring)
    have hfst : Tendsto (fun t ↦ (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))).1) atTop
        (𝓝 ⟨Real.sqrt (μ / a), Real.sqrt_pos.mpr (div_pos hμ ha)⟩) := by
      rw [tendsto_subtype_rng]
      have hsub : (fun t ↦ (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))).1.1) =ᶠ[atTop]
          fun t ↦ Real.sqrt (μ * r.1 ^ 2 / hopfDetDenom μ a r.1 t) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [hopfDetFlow_mk b hμ ha ht]; rfl
      refine Tendsto.congr' hsub.symm ?_
      have hden : Tendsto (fun t ↦ hopfDetDenom μ a r.1 t) atTop (𝓝 (a * r.1 ^ 2)) := by
        simpa [hopfDetDenom] using tendsto_const_nhds.add (hexp_lim.mul_const (μ - a * r.1 ^ 2))
      have hdiv : Tendsto (fun t ↦ μ * r.1 ^ 2 / hopfDetDenom μ a r.1 t) atTop (𝓝 (μ / a)) := by
        have h := (tendsto_const_nhds (x := μ * r.1 ^ 2)).div hden
          (mul_ne_zero ha.ne' (pow_ne_zero 2 r.2.ne'))
        rwa [show μ * r.1 ^ 2 / (a * r.1 ^ 2) = μ / a by field_simp [ha.ne', r.2.ne']] at h
      exact Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
    have hsnd : Tendsto (fun t ↦ (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))).2) atTop
        (𝓝 ((Real.pi / 2 : ℝ) : AddCircle Real.pi)) := by
      let W₀ := b * Real.cos θ + a * Real.sin θ
      have hW₀ := (b_cos_add_a_sin_ne_zero_iff ha b θ).mpr hp; let y₀ := a * r.1 ^ 2 * W₀
      have hy₀ := mul_ne_zero (mul_ne_zero ha.ne' (pow_ne_zero 2 r.2.ne')) hW₀
      let w : ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun t ↦ hopfDetWVec μ a b r.1 θ (Real.exp (-2 * μ * t))
      have hev : (fun t ↦ (hopfDetFlow μ a b t (r, (θ : AddCircle Real.pi))).2) =ᶠ[atTop]
          fun t ↦ projectiveAngle (w t) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [hopfDetFlow_mk_vec b hμ ha ht,
          ← projectiveAngle_smul (mul_ne_zero (mul_ne_zero hμ.ne' ha.ne') (Real.exp_ne_zero _)),
          hopfDetFlow_scaled_vec_eq b hμ ha r θ]
      refine Tendsto.congr' hev.symm ?_
      have hlim_vec : projectiveAngle !₂[0, y₀] = ((Real.pi / 2 : ℝ) : AddCircle Real.pi) := by
        have hvec : !₂[(0 : ℝ), y₀] = y₀ • !₂[Real.cos (Real.pi / 2), Real.sin (Real.pi / 2)] := by
          ext i; fin_cases i <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
        rw [hvec, projectiveAngle_smul_unit hy₀]
      rw [← hlim_vec, projectiveAngle_def]
      have hw_re : Tendsto (fun t ↦ (w t) 0) atTop (𝓝 0) := by
        change Tendsto (fun t ↦ μ * a * Real.exp (-2 * μ * t) * Real.cos θ) atTop (𝓝 0)
        simpa [mul_assoc, mul_comm, mul_left_comm] using hexp_lim.const_mul (μ * a * Real.cos θ)
      have hw_im : Tendsto (fun t ↦ (w t) 1) atTop (𝓝 y₀) := by
        change Tendsto (fun t ↦ (a * r.1 ^ 2 + Real.exp (-2 * μ * t) * (μ - a * r.1 ^ 2)) * W₀ -
          μ * Real.exp (-2 * μ * t) * b * Real.cos θ) atTop (𝓝 y₀)
        have h1 : Tendsto (fun t ↦ (a * r.1 ^ 2 + Real.exp (-2 * μ * t) * (μ - a * r.1 ^ 2)) * W₀)
            atTop (𝓝 y₀) := by
          simpa [y₀] using
            (tendsto_const_nhds.add (hexp_lim.mul_const (μ - a * r.1 ^ 2))).mul_const W₀
        have h2 : Tendsto (fun t ↦ μ * Real.exp (-2 * μ * t) * b * Real.cos θ) atTop (𝓝 0) := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using hexp_lim.const_mul (μ * b * Real.cos θ)
        simpa using h1.sub h2
      exact QuotientAddGroup.continuous_mk.continuousAt.tendsto.comp
        ((Complex.continuousAt_arg (Or.inr hy₀)).tendsto.comp
          (Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp
            (hw_re.prodMk_nhds hw_im)))
    exact hfst.prodMk_nhds hsnd

end Papers.arxiv_2312_03962

end
