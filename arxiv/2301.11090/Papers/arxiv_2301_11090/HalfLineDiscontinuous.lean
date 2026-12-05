module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodoros Katsaounis, Ioanna Mousikou,
   Athanasios E. Tzavaras, "Self-similar axisymmetric flows with swirl", arXiv:2301.11090,
   https://arxiv.org/abs/2301.11090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11090.EulerODEUniqueness

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Non-Existence of Single-Point Discontinuous Self-Similar Euler Solutions on $(0, \infty)$

Formalizes Section 3.2.2 ("Existence of Discontinuous Solutions", `\eqref{disc-sol}`, Theorem 1, and
`\eqref{j2}`) of Katsaounis–Mousikou–Tzavaras (`arXiv:2301.11090v1`):
* The auxiliary profile function
  $J(\xi) = \phi(\xi) - \phi(\sigma) - \frac{\phi(\sigma)}{\sigma^2}(\xi^2 - \sigma^2)$ on
  $(0, \sigma)$, satisfying $J(0) = J(\sigma) = 0$, $J'(0) = \phi'(0) = 1 > 0$, $J''(\xi) < 0$, and
  consequently $J(\xi) > 0$ for all $\xi \in (0, \sigma)$.
* The Rankine–Hugoniot jump ratio relation `\eqref{j2}`:
  $(k_- - k_+)\phi'(\sigma) = 2 k_- \frac{\phi(\sigma)}{\sigma}$, equivalently
  $\frac{k_+}{k_-} = 1 - 2 \frac{\phi(\sigma)}{\sigma \phi'(\sigma)} < 0$.
* **Theorem 1** (`theorem_1_no_discontinuous_halfLine_euler` and
  `theorem_1_no_single_point_discontinuous_solution`): non-existence of a weak solution
  $(\theta, V, P, U)$ of `\eqref{theta-eq}`–`\eqref{p-eq}` on $(0, \infty)$ of class
  $\theta \in W^{1,1}_{\mathrm{loc}}((0,\infty))$ and
  $V, P \in BV((0,\infty)) \cap L^\infty((0,\infty))$
  satisfying $\theta(0+) = 0$ and $\theta'(\infty) = 0$ with a single-point discontinuity at
  $\sigma \in (0,\infty)$, deriving the piecewise explicit profile `\eqref{disc-sol}` directly from
  the ODEs via `selfSimilarEulerODE_Ioo_of_bc` and `selfSimilarEulerODE_Ioi_of_bc` and deriving
  `\eqref{jump}` from Proposition 1.

## Main declarations

* `pos_of_eq_zero_of_strictAnti_deriv`, `neg_of_eq_zero_of_strictMono_deriv`: general second-order
  concavity positivity and convexity negativity criteria on open intervals $(a, b)$ with zero
  boundary values.
* `halfLineAuxJ`, `halfLineAuxJ_zero`, `halfLineAuxJ_self`, `deriv_halfLineAuxJ_zero`,
  `deriv2_halfLineAuxJ_neg`, `halfLineAuxJ_pos`: properties of $J(\xi)$ in the proof of Theorem 1.
* `halfLineJumpRatio`, `halfLineJumpRatio_neg`, `jump_relation_j2_iff`: the jump ratio
  $1 - 2\frac{\phi(\sigma)}{\sigma \phi'(\sigma)} < 0$ and equivalence `\eqref{j2}`.
* `IsHalfLineDiscontinuousEulerCandidate`, `theorem_1_no_discontinuous_halfLine_euler`,
  `theorem_1_no_single_point_discontinuous_solution`: **Theorem 1**.

## Source correspondence

* `KMT-HYP2022.tex` (`arXiv:2301.11090v1`), Section 3.2
  (`\eqref{disc}`, `\eqref{disc-sol}`, Theorem 1, `\eqref{j2}`, lines 164–185, 226–271).

## Formalization Notes

See `README.md#formalization-notes` for the $W^{1,1}_{\mathrm{loc}}((0, \infty))$
generalization of the regularity class in Theorem 1.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_11090

open MeasureTheory Set Filter Topology TauCeti.PDE

/-! ### 1. General concavity/convexity sign criteria and the auxiliary profile $J(\xi)$ -/

/-- General concavity positivity lemma: if $f$ is differentiable on $\mathbb{R}$ with strictly
decreasing derivative $f'$ (`StrictAnti (deriv f)`) and $f(a) = f(b) = 0$ for $a < b$, then
$f(x) > 0$ for all $x \in (a, b)$. -/
theorem pos_of_eq_zero_of_strictAnti_deriv {f : ℝ → ℝ} {a b x : ℝ}
    (hf : Differentiable ℝ f) (hanti : StrictAnti (deriv f))
    (ha : f a = 0) (hb : f b = 0) (hx : x ∈ Ioo a b) :
    0 < f x := by
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_deriv_eq_slope f hx.1
    hf.continuous.continuousOn hf.differentiableOn
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_deriv_eq_slope f hx.2
    hf.continuous.continuousOn hf.differentiableOn
  rw [ha, sub_zero] at hc₁_eq
  rw [hb, zero_sub] at hc₂_eq
  have hlt : deriv f c₂ < deriv f c₁ := hanti (hc₁.2.trans hc₂.1)
  rw [hc₁_eq, hc₂_eq] at hlt
  have hxa : 0 < x - a := sub_pos.2 hx.1
  have hbx : 0 < b - x := sub_pos.2 hx.2
  by_contra hle
  push Not at hle
  have h1 : f x / (x - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hxa.le
  have h2 : 0 ≤ -f x / (b - x) := div_nonneg (neg_nonneg.2 hle) hbx.le
  linarith

/-- General convexity negativity lemma: if $f$ is differentiable on $\mathbb{R}$ with strictly
increasing derivative $f'$ (`StrictMono (deriv f)`) and $f(a) = f(b) = 0$ for $a < b$, then
$f(x) < 0$ for all $x \in (a, b)$. -/
theorem neg_of_eq_zero_of_strictMono_deriv {f : ℝ → ℝ} {a b x : ℝ}
    (hf : Differentiable ℝ f) (hmono : StrictMono (deriv f))
    (ha : f a = 0) (hb : f b = 0) (hx : x ∈ Ioo a b) :
    f x < 0 := by
  have hneg : 0 < (-f) x := by
    refine pos_of_eq_zero_of_strictAnti_deriv hf.neg ?_ (by simp [ha]) (by simp [hb]) hx
    intro u v huv
    simp only [deriv.neg]
    exact neg_lt_neg (hmono huv)
  simpa using hneg

/-- The auxiliary profile function
$$J(\xi) = \phi(\xi) - \phi(\sigma) - \frac{\phi(\sigma)}{\sigma^2}(\xi^2 - \sigma^2)$$
on $(0, \sigma)$ in `\eqref{disc-sol}` and the proof of Theorem 1 (Section 3.2.2,
lines 235, 268). -/
def halfLineAuxJ (σ ξ : ℝ) : ℝ :=
  eulerPhi ξ - eulerPhi σ - (eulerPhi σ / σ ^ 2) * (ξ ^ 2 - σ ^ 2)

@[simp, grind =]
theorem halfLineAuxJ_apply (σ ξ : ℝ) :
    halfLineAuxJ σ ξ =
      eulerPhi ξ - eulerPhi σ - (eulerPhi σ / σ ^ 2) * (ξ ^ 2 - σ ^ 2) := by rfl

/-- For $\sigma \neq 0$, $J(\xi) = \phi(\xi) - \frac{\phi(\sigma)}{\sigma^2}\xi^2$. -/
theorem halfLineAuxJ_eq_sub_sq {σ : ℝ} (hσ : σ ≠ 0) (ξ : ℝ) :
    halfLineAuxJ σ ξ = eulerPhi ξ - (eulerPhi σ / σ ^ 2) * ξ ^ 2 := by
  rw [halfLineAuxJ_apply]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]
  ring

/-- Boundary value $J(0) = 0$ for $\sigma \neq 0$ (Section 3.2.2, line 270). -/
theorem halfLineAuxJ_zero {σ : ℝ} (hσ : σ ≠ 0) :
    halfLineAuxJ σ 0 = 0 := by
  rw [halfLineAuxJ_eq_sub_sq hσ]
  simp

/-- Boundary value $J(\sigma) = 0$ (Section 3.2.2, line 270). -/
theorem halfLineAuxJ_self (σ : ℝ) :
    halfLineAuxJ σ σ = 0 := by
  simp [halfLineAuxJ_apply]

/-- First derivative $J'(\xi) = \phi'(\xi) - 2 \frac{\phi(\sigma)}{\sigma^2} \xi$. -/
theorem hasDerivAt_halfLineAuxJ (σ ξ : ℝ) :
    HasDerivAt (halfLineAuxJ σ)
      (deriv eulerPhi ξ - 2 * (eulerPhi σ / σ ^ 2) * ξ) ξ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ eulerPhi s - eulerPhi σ) (deriv eulerPhi ξ) ξ := by
    simpa using (differentiable_eulerPhi ξ).hasDerivAt.sub_const (eulerPhi σ)
  have h2 : HasDerivAt (fun s : ℝ ↦ (eulerPhi σ / σ ^ 2) * (s ^ 2 - σ ^ 2))
      (2 * (eulerPhi σ / σ ^ 2) * ξ) ξ := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 - σ ^ 2) (2 * ξ ^ (2 - 1) * 1) ξ :=
      ((hasDerivAt_id ξ).pow 2).sub_const (σ ^ 2)
    convert hsq.const_mul (eulerPhi σ / σ ^ 2) using 1
    ring
  exact h1.sub h2

theorem differentiable_halfLineAuxJ (σ : ℝ) : Differentiable ℝ (halfLineAuxJ σ) :=
  fun ξ ↦ (hasDerivAt_halfLineAuxJ σ ξ).differentiableAt

@[simp, grind =]
theorem deriv_halfLineAuxJ (σ ξ : ℝ) :
    deriv (halfLineAuxJ σ) ξ = deriv eulerPhi ξ - 2 * (eulerPhi σ / σ ^ 2) * ξ :=
  (hasDerivAt_halfLineAuxJ σ ξ).deriv

/-- Slope at the origin $J'(0) = \phi'(0) = 1 > 0$ (Section 3.2.2, line 270). -/
theorem deriv_halfLineAuxJ_zero (σ : ℝ) :
    deriv (halfLineAuxJ σ) 0 = 1 := by
  simp [deriv_halfLineAuxJ]

/-- Slope at the jump location $J'(\sigma) = \phi'(\sigma) - 2 \frac{\phi(\sigma)}{\sigma}$ for
$\sigma \neq 0$. -/
theorem deriv_halfLineAuxJ_self {σ : ℝ} (hσ : σ ≠ 0) :
    deriv (halfLineAuxJ σ) σ = deriv eulerPhi σ - 2 * eulerPhi σ / σ := by
  rw [deriv_halfLineAuxJ]
  field_simp [hσ]

/-- Second derivative $J''(\xi) = \phi''(\xi) - 2 \frac{\phi(\sigma)}{\sigma^2}$. -/
theorem hasDerivAt_deriv_halfLineAuxJ (σ ξ : ℝ) :
    HasDerivAt (deriv (halfLineAuxJ σ))
      (deriv (deriv eulerPhi) ξ - 2 * (eulerPhi σ / σ ^ 2)) ξ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (eulerPhi σ / σ ^ 2) * s)
      (2 * (eulerPhi σ / σ ^ 2)) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (2 * (eulerPhi σ / σ ^ 2))
  exact ((differentiable_deriv_eulerPhi ξ).hasDerivAt.sub hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ deriv_halfLineAuxJ σ s)

@[simp, grind =]
theorem deriv2_halfLineAuxJ (σ ξ : ℝ) :
    deriv (deriv (halfLineAuxJ σ)) ξ =
      deriv (deriv eulerPhi) ξ - 2 * (eulerPhi σ / σ ^ 2) :=
  (hasDerivAt_deriv_halfLineAuxJ σ ξ).deriv

/-- For $\sigma > 0$, $J''(\xi) < 0$ for all $\xi \in \mathbb{R}$ (Section 3.2.2, line 270). -/
theorem deriv2_halfLineAuxJ_neg {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    deriv (deriv (halfLineAuxJ σ)) ξ < 0 := by
  rw [deriv2_halfLineAuxJ]
  have h1 : deriv (deriv eulerPhi) ξ < 0 := deriv2_eulerPhi_neg ξ
  have h2 : 0 < 2 * (eulerPhi σ / σ ^ 2) := by
    positivity [eulerPhi_pos hσ]
  linarith

/-- For $\sigma > 0$, $J'$ is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_deriv_halfLineAuxJ {σ : ℝ} (hσ : 0 < σ) :
    StrictAnti (deriv (halfLineAuxJ σ)) :=
  strictAnti_of_deriv_neg (deriv2_halfLineAuxJ_neg hσ)

/-- **Positivity of $J(\xi)$ on $(0, \sigma)$** (Section 3.2.2, line 270):
For $\sigma > 0$ and $\xi \in (0, \sigma)$, $J(\xi) > 0$. -/
theorem halfLineAuxJ_pos {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ∈ Ioo 0 σ) :
    0 < halfLineAuxJ σ ξ :=
  pos_of_eq_zero_of_strictAnti_deriv (differentiable_halfLineAuxJ σ)
    (strictAnti_deriv_halfLineAuxJ hσ) (halfLineAuxJ_zero hσ.ne')
    (halfLineAuxJ_self σ) hξ

/-! ### 2. Rankine–Hugoniot jump ratio (`\eqref{j2}`) and Theorem 1 -/

/-- The jump ratio right-hand side $1 - 2 \frac{\phi(\sigma)}{\sigma \phi'(\sigma)}$ in
`\eqref{j2}` (Section 3.2.2, line 263). -/
def halfLineJumpRatio (σ : ℝ) : ℝ :=
  1 - 2 * (eulerPhi σ / (σ * deriv eulerPhi σ))

@[simp, grind =]
theorem halfLineJumpRatio_apply (σ : ℝ) :
    halfLineJumpRatio σ = 1 - 2 * (eulerPhi σ / (σ * deriv eulerPhi σ)) := by rfl

/-- Closed-form evaluation
$1 - 2\frac{\phi(\sigma)}{\sigma \phi'(\sigma)} = -1 - 2\sigma^2 - 2\sigma \sqrt{1+\sigma^2}$
for $\sigma \neq 0$. -/
theorem halfLineJumpRatio_eq {σ : ℝ} (hσ : σ ≠ 0) :
    halfLineJumpRatio σ = -1 - 2 * σ ^ 2 - 2 * σ * Real.sqrt (1 + σ ^ 2) := by
  rw [halfLineJumpRatio_apply, eulerPhi_div_mul_deriv_eulerPhi hσ]
  ring

/-- For $\sigma > 0$, the right-hand side $1 - 2\frac{\phi(\sigma)}{\sigma \phi'(\sigma)}$ of
`\eqref{j2}` is strictly negative (Section 3.2.2, lines 263–265). -/
theorem halfLineJumpRatio_neg {σ : ℝ} (hσ : 0 < σ) :
    halfLineJumpRatio σ < 0 := by
  rw [halfLineJumpRatio_eq hσ.ne']
  have h1 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h2 : 0 < σ * Real.sqrt (1 + σ ^ 2) :=
    mul_pos hσ (Real.sqrt_pos.2 (by positivity))
  linarith

/-- Equivalence of the two forms of the Rankine–Hugoniot jump relation `\eqref{j2}`
(Section 3.2.2, line 263):
$$(k_- - k_+) \phi'(\sigma) = 2 k_- \frac{\phi(\sigma)}{\sigma}
  \iff \frac{k_+}{k_-} = 1 - 2 \frac{\phi(\sigma)}{\sigma \phi'(\sigma)}$$
for $\sigma \neq 0$ and $k_- \neq 0$. -/
theorem jump_relation_j2_iff {σ k_minus k_plus : ℝ} (hσ : σ ≠ 0) (hk : k_minus ≠ 0) :
    (k_minus - k_plus) * deriv eulerPhi σ = 2 * k_minus * (eulerPhi σ / σ) ↔
      k_plus / k_minus = halfLineJumpRatio σ := by
  have hd : deriv eulerPhi σ ≠ 0 := (deriv_eulerPhi_pos σ).ne'
  rw [halfLineJumpRatio_apply]
  constructor
  · intro h
    rw [div_eq_iff hk]
    have h1 : k_plus * deriv eulerPhi σ =
        k_minus * deriv eulerPhi σ - 2 * k_minus * (eulerPhi σ / σ) := by linarith
    have h2 : k_plus =
        (k_minus * deriv eulerPhi σ - 2 * k_minus * (eulerPhi σ / σ)) /
          deriv eulerPhi σ := by
      rw [← h1, mul_div_cancel_right₀ _ hd]
    rw [h2]
    field_simp [hσ, hd]
  · intro h
    have h1 : k_plus = (1 - 2 * (eulerPhi σ / (σ * deriv eulerPhi σ))) * k_minus :=
      (div_eq_iff hk).1 h
    rw [h1]
    field_simp [hσ, hd]
    ring

/-- A single-point discontinuous solution candidate $(\theta, V, P, U)$ on $(0, \infty)$ with jump
at $\sigma \in (0, \infty)$ of the form `\eqref{disc}` / `\eqref{disc-sol}` satisfying the
hypotheses of **Theorem 1** (Section 3.2.2, lines 230–256). -/
structure IsHalfLineDiscontinuousEulerCandidate
    (σ k_minus k_plus : ℝ) (θ V P U : ℝ → ℝ) : Prop where
  /-- Jump location $\sigma \in (0, \infty)$. -/
  sigma_pos : 0 < σ
  /-- Weak solution of `\eqref{theta-eq}`–`\eqref{p-eq}` on $(0, \infty)$ of class
  $\theta \in W^{1,1}_{\mathrm{loc}}((0,\infty))$ and
  $V, P \in BV((0,\infty)) \cap L^\infty((0,\infty))$. -/
  weak_solution : IsWeakSelfSimilarEulerOn 0 θ V P U
  /-- Non-trivial stream profile $\theta(\xi) \neq 0$ on $(0, \sigma)$ and $(\sigma, \infty)$. -/
  theta_ne_zero_left : ∀ ξ ∈ Ioo 0 σ, θ ξ ≠ 0
  theta_ne_zero_right : ∀ ξ ∈ Ioi σ, θ ξ ≠ 0
  /-- Stream-function profile `\eqref{disc-sol}`a on $(0, \sigma)$:
  $\frac{\theta^2(\xi)}{2} = k_- J(\xi)$. -/
  theta_sq_left : ∀ ξ ∈ Ioo 0 σ, (θ ξ) ^ 2 / 2 = k_minus * halfLineAuxJ σ ξ
  /-- Stream-function profile `\eqref{disc-sol}`a on $(\sigma, \infty)$:
  $\frac{\theta^2(\xi)}{2} = k_+ (\phi(\xi) - \phi(\sigma))$. -/
  theta_sq_right : ∀ ξ ∈ Ioi σ, (θ ξ) ^ 2 / 2 = k_plus * (eulerPhi ξ - eulerPhi σ)

/-- For any candidate satisfying `\eqref{disc-sol}`a, the one-sided limits of
$\left(\frac{\theta^2}{2}\right)'$ at $\xi = \sigma$ equal
$k_- \left(\phi'(\sigma) - 2\frac{\phi(\sigma)}{\sigma}\right)$ from the left and
$k_+ \phi'(\sigma)$ from the right. -/
theorem IsHalfLineDiscontinuousEulerCandidate.leftLim_and_rightLim_deriv_half_sq
    {σ k_minus k_plus : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsHalfLineDiscontinuousEulerCandidate σ k_minus k_plus θ V P U) :
    Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ =
      k_minus * (deriv eulerPhi σ - 2 * eulerPhi σ / σ) ∧
    Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ =
      k_plus * deriv eulerPhi σ := by
  have hL_eq : ∀ ξ ∈ Ioo 0 σ,
      deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = k_minus * deriv (halfLineAuxJ σ) ξ := by
    intro ξ hξ
    have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ] (fun s ↦ k_minus * halfLineAuxJ σ s) :=
      Eventually.mono (isOpen_Ioo.mem_nhds hξ) h.theta_sq_left
    rw [hloc.deriv_eq,
      (((differentiable_halfLineAuxJ σ ξ).hasDerivAt).const_mul k_minus).deriv]
  have hR_eq : ∀ ξ ∈ Ioi σ,
      deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = k_plus * deriv eulerPhi ξ := by
    intro ξ hξ
    have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ]
        (fun s ↦ k_plus * (eulerPhi s - eulerPhi σ)) :=
      Eventually.mono (isOpen_Ioi.mem_nhds hξ) h.theta_sq_right
    rw [hloc.deriv_eq,
      ((((differentiable_eulerPhi ξ).hasDerivAt).sub_const (eulerPhi σ)).const_mul k_plus).deriv]
  have hL_tendsto : Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[<] σ)
      (𝓝 (k_minus * (deriv eulerPhi σ - 2 * eulerPhi σ / σ))) := by
    have hcont : Continuous (fun ξ ↦ k_minus * deriv (halfLineAuxJ σ) ξ) := by
      have : (fun ξ ↦ k_minus * deriv (halfLineAuxJ σ) ξ) =
          (fun ξ ↦ k_minus * (deriv eulerPhi ξ - 2 * (eulerPhi σ / σ ^ 2) * ξ)) := by
        ext ξ; rw [deriv_halfLineAuxJ]
      rw [this]
      exact continuous_const.mul
        (differentiable_deriv_eulerPhi.continuous.sub (continuous_const.mul continuous_id))
    have hlim : Tendsto (fun ξ ↦ k_minus * deriv (halfLineAuxJ σ) ξ) (𝓝[<] σ)
        (𝓝 (k_minus * (deriv eulerPhi σ - 2 * eulerPhi σ / σ))) := by
      rw [← deriv_halfLineAuxJ_self h.sigma_pos.ne']
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds h.sigma_pos] with ξ hξ0 hξσ
    exact (hL_eq ξ ⟨hξ0, hξσ⟩).symm
  have hR_tendsto : Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[>] σ)
      (𝓝 (k_plus * deriv eulerPhi σ)) := by
    have hcont : Continuous (fun ξ ↦ k_plus * deriv eulerPhi ξ) :=
      continuous_const.mul differentiable_deriv_eulerPhi.continuous
    have hlim : Tendsto (fun ξ ↦ k_plus * deriv eulerPhi ξ) (𝓝[>] σ)
        (𝓝 (k_plus * deriv eulerPhi σ)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun ξ hξ ↦ (hR_eq ξ hξ).symm
  exact ⟨leftLim_eq_of_tendsto hL_tendsto, rightLim_eq_of_tendsto hR_tendsto⟩

/-- **Theorem 1** (`KMT-HYP2022.tex`, lines 251–271):
There does not exist a weak solution $(\theta, V, P, U)$ of `\eqref{theta-eq}`–`\eqref{p-eq}` on
$(0, \infty)$ of class $\theta \in W^{1,1}_{\mathrm{loc}}((0,\infty))$,
$V, P \in BV((0,\infty)) \cap L^\infty((0,\infty))$ with a single-point discontinuity at
$\sigma \in (0,\infty)$ of the form `\eqref{disc}` / `\eqref{disc-sol}`. The Rankine–Hugoniot
jump conditions `\eqref{jump}` are derived directly from `weak_solution` via Proposition 1. -/
theorem theorem_1_no_discontinuous_halfLine_euler
    (σ k_minus k_plus : ℝ) (θ V P U : ℝ → ℝ) :
    ¬ IsHalfLineDiscontinuousEulerCandidate σ k_minus k_plus θ V P U := by
  intro h
  -- Step 1: Positivity of `k_plus` on `(σ, ∞)` (proof of Theorem 1, line 265)
  have hk_plus_pos : 0 < k_plus := by
    have hmem : σ + 1 ∈ Ioi σ := by simp
    have hsq_pos : 0 < (θ (σ + 1)) ^ 2 / 2 :=
      div_pos (sq_pos_of_ne_zero (h.theta_ne_zero_right (σ + 1) hmem)) zero_lt_two
    rw [h.theta_sq_right (σ + 1) hmem] at hsq_pos
    have hphi_pos : 0 < eulerPhi (σ + 1) - eulerPhi σ :=
      sub_pos.2 (strictMono_eulerPhi (by linarith))
    exact pos_of_mul_pos_left hsq_pos hphi_pos.le
  -- Step 2: Positivity of `k_minus` on `(0, σ)` via `J(ξ) > 0` (proof of Theorem 1, lines 266–270)
  have hk_minus_pos : 0 < k_minus := by
    have hmid : σ / 2 ∈ Ioo 0 σ := ⟨half_pos h.sigma_pos, half_lt_self h.sigma_pos⟩
    have hsq_pos : 0 < (θ (σ / 2)) ^ 2 / 2 :=
      div_pos (sq_pos_of_ne_zero (h.theta_ne_zero_left (σ / 2) hmid)) zero_lt_two
    rw [h.theta_sq_left (σ / 2) hmid] at hsq_pos
    have hJ_pos : 0 < halfLineAuxJ σ (σ / 2) := halfLineAuxJ_pos h.sigma_pos hmid
    exact pos_of_mul_pos_left hsq_pos hJ_pos.le
  -- Step 3: Derive `\eqref{jump}` from Proposition 1 and deduce `\eqref{j2}`
  have hjump : HasEulerJumpConditionsAt θ V P σ :=
    hasEulerJumpConditionsAt_of_isWeakSelfSimilarEulerOn h.weak_solution h.sigma_pos
  obtain ⟨hL, hR⟩ := h.leftLim_and_rightLim_deriv_half_sq
  have heq := hjump.rightLim_deriv_half_sq_eq_leftLim h.sigma_pos.ne'
  rw [hL, hR] at heq
  have hj2 : (k_minus - k_plus) * deriv eulerPhi σ = 2 * k_minus * (eulerPhi σ / σ) := by
    have hring : k_minus * (deriv eulerPhi σ - 2 * eulerPhi σ / σ) =
        k_minus * deriv eulerPhi σ - 2 * k_minus * (eulerPhi σ / σ) := by ring
    linarith
  have hratio : k_plus / k_minus = halfLineJumpRatio σ :=
    (jump_relation_j2_iff h.sigma_pos.ne' hk_minus_pos.ne').1 hj2
  -- Step 4: Sign contradiction `k_plus / k_minus > 0` vs `halfLineJumpRatio σ < 0`
  have hratio_pos : 0 < k_plus / k_minus := div_pos hk_plus_pos hk_minus_pos
  have hratio_neg : halfLineJumpRatio σ < 0 := halfLineJumpRatio_neg h.sigma_pos
  linarith

/-- **Full ODE-derived Theorem 1** (`KMT-HYP2022.tex`,
lines 251–271):
A weak self-similar Euler solution $(\theta, V, P, U)$ on $(0, \infty)$ of class
$\theta \in W^{1,1}_{\mathrm{loc}}((0,\infty))$, $V, P \in BV((0,\infty)) \cap L^\infty((0,\infty))$
satisfying $\theta(0+) = 0$ and $\theta'(\infty) = 0$ cannot have a single-point discontinuity at
any $\sigma > 0$ separating two smooth ODE regions $(0, \sigma)$ and $(\sigma, \infty)$ with
$\theta \neq 0$. The Rankine–Hugoniot jump conditions `\eqref{jump}`, the vanishing
$\theta(\sigma) = 0$, and the explicit piecewise profile `\eqref{disc-sol}` are all derived
directly from the weak formulation and the ODEs. -/
theorem theorem_1_no_single_point_discontinuous_solution
    {θ V P U : ℝ → ℝ}
    (hweak : IsWeakSelfSimilarEulerOn 0 θ V P U)
    (hθ0 : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hθinf : Tendsto (deriv θ) atTop (𝓝 0)) :
    ¬ ∃ σ : ℝ, 0 < σ ∧
        (∀ ξ ∈ Ioo 0 σ, θ ξ ≠ 0 ∧ IsSelfSimilarEulerODEAt θ V P ξ) ∧
        (∀ ξ ∈ Ioi σ, θ ξ ≠ 0 ∧ IsSelfSimilarEulerODEAt θ V P ξ) ∧
        DifferentiableOn ℝ θ (Ioo 0 σ) ∧ DifferentiableOn ℝ V (Ioo 0 σ) ∧
        DifferentiableOn ℝ P (Ioo 0 σ) ∧
        DifferentiableOn ℝ (selfSimilarMomentumFlux θ P) (Ioo 0 σ) ∧
        DifferentiableOn ℝ θ (Ioi σ) ∧ DifferentiableOn ℝ V (Ioi σ) ∧
        DifferentiableOn ℝ P (Ioi σ) ∧
        DifferentiableOn ℝ (selfSimilarMomentumFlux θ P) (Ioi σ) ∧
        (Function.rightLim V σ ≠ Function.leftLim V σ ∨
          Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ ≠
            Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ) := by
  rintro ⟨σ, hσ, hL_ode, hR_ode, hθL, hVL, hPL, hML, hθR, hVR, hPR, hMR, hdisc⟩
  have hjump : HasEulerJumpConditionsAt θ V P σ :=
    hasEulerJumpConditionsAt_of_isWeakSelfSimilarEulerOn hweak hσ
  have hθσ_zero : θ σ = 0 := by
    by_contra hθσ_ne
    have hRlim : Function.rightLim θ σ ≠ 0 := by rwa [hweak.rightLim_theta hσ]
    obtain ⟨_, hVeq, hdeq⟩ := continuous_at_jump_of_stream_ne_zero hjump hσ.ne' hRlim
    exact hdisc.elim (fun h ↦ h hVeq) (fun h ↦ h hdeq)
  have hθ_cont_σ : ContinuousAt θ σ :=
    hweak.continuousOn_theta.continuousAt (isOpen_Ioi.mem_nhds hσ)
  have hθσL : Tendsto θ (𝓝[<] σ) (𝓝 0) := by
    rw [← hθσ_zero]; exact hθ_cont_σ.tendsto.mono_left nhdsWithin_le_nhds
  have hθσR : Tendsto θ (𝓝[>] σ) (𝓝 0) := by
    rw [← hθσ_zero]; exact hθ_cont_σ.tendsto.mono_left nhdsWithin_le_nhds
  have hsq_ne : (0 : ℝ) ^ 2 - σ ^ 2 ≠ 0 := by
    have : 0 < σ ^ 2 := sq_pos_of_pos hσ
    linarith
  obtain ⟨_, k_minus, _, hsqL_raw⟩ := selfSimilarEulerODE_Ioo_of_bc hσ hsq_ne
    hθL hVL hPL hML (fun ξ hξ ↦ (hL_ode ξ hξ).1) (fun ξ hξ ↦ (hL_ode ξ hξ).2) hθ0 hθσL
  obtain ⟨_, k_plus, _, _, hsqR⟩ := selfSimilarEulerODE_Ioi_of_bc
    hθR hVR hPR hMR (fun ξ hξ ↦ (hR_ode ξ hξ).1) (fun ξ hξ ↦ (hR_ode ξ hξ).2) hθσR hθinf
  have hsqL : ∀ ξ ∈ Ioo 0 σ, (θ ξ) ^ 2 / 2 = k_minus * halfLineAuxJ σ ξ := by
    intro ξ hξ
    rw [hsqL_raw ξ hξ, halfLineAuxJ_apply, eulerPhi_zero]
    ring
  exact theorem_1_no_discontinuous_halfLine_euler σ k_minus k_plus θ V P U
    ⟨hσ, hweak, fun ξ hξ ↦ (hL_ode ξ hξ).1, fun ξ hξ ↦ (hR_ode ξ hξ).1, hsqL, hsqR⟩

end Papers.arxiv_2301_11090
end
