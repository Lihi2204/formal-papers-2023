module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Wu, Nianhua Li, "Backlund
   transformation of the Geng-Xue system", arXiv:2301.02495 (v1),
   https://arxiv.org/abs/2301.02495. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02495.DarbouxAndBacklund
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 1-Soliton Solutions of the Geng–Xue System

Formalization of Section 4 (constant background seed and Example 1) of Wu and Li
(`arXiv:2301.02495v1`) under standard Lean axioms (Example 2 appears in
`Papers.arxiv_2301_02495.TwoSolitons`): constant-background scalar spectral reduction
(`(666)–(686)`), `tanh`- and `coth`-type 1-solitons (`\eqref{s1}`–`\eqref{s2}`), global bijectivity
of `x_{[1]}` on `1 < |ν₁| < 2 / √3`, singularity of `\eqref{s2}`, and
`erratum_s1_v_factor_counterexample` (`Geng-Xue-2023-1-6.tex`, line 695; see
`Papers/arxiv_2301_02495/README.md` `## Formalization Notes`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2301_02495

/-! ### 1. Constant background, cubic dispersion relation & scalar spectral system -/

noncomputable section SpectralSeed

/-- Any constant pair `(u₀, v₀)` satisfies the pointwise Geng–Xue jet equations. -/
theorem gx_constant_is_gx_jet (u0 v0 : ℝ) : IsGXJet u0 0 0 v0 0 0 u0 0 0 v0 0 0 :=
  ⟨by ring, by ring, by ring, by ring⟩
/-- Any constant pair `(u₀, v₀)` is an analytic solution of the Geng–Xue system on `Ω`. -/
theorem gx_constant_is_gx_solution (Ω : Set (ℝ × ℝ)) (u0 v0 : ℝ) :
    IsGXSolution Ω (fun _ _ ↦ u0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ v0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ u0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ v0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  fun x t _ ↦ ⟨⟨hasDerivAt_const x u0, hasDerivAt_const x 0, hasDerivAt_const t u0⟩,
    ⟨hasDerivAt_const x v0, hasDerivAt_const x 0, hasDerivAt_const t v0⟩,
    ⟨hasDerivAt_const x u0, hasDerivAt_const t u0⟩,
    ⟨hasDerivAt_const x v0, hasDerivAt_const t v0⟩, gx_constant_is_gx_jet u0 v0⟩
/-- Vieta relations for the cubic dispersion relation `γ^3 - γ - λ^2 u₀ v₀ = 0`. -/
theorem cubic_dispersion_vieta {lam u0 v0 α β : ℝ}
    (hα : α ^ 3 - α - lam ^ 2 * u0 * v0 = 0) (hβ : β ^ 3 - β - lam ^ 2 * u0 * v0 = 0)
    (hαβ : α ≠ β) :
    α + β + (-α - β) = 0 ∧ α * β - (α + β) ^ 2 = -1 ∧ -(α * β * (α + β)) = lam ^ 2 * u0 * v0 := by
  have h2 : α * β - (α + β) ^ 2 + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination -hα + hβ :
      (α - β) * (α * β - (α + β) ^ 2 + 1) = 0)).resolve_left (sub_ne_zero.mpr hαβ)
  exact ⟨by ring, by linarith, by linear_combination hα + α * h2⟩
/-- Converse Vieta factorization: `α, β, -α - β` all solve `γ^3 - γ - λ^2 u₀ v₀ = 0`. -/
theorem cubic_dispersion_roots_of_vieta {lam u0 v0 α β : ℝ}
    (h2 : α * β - (α + β) ^ 2 = -1) (h3 : -(α * β * (α + β)) = lam ^ 2 * u0 * v0) :
    (α ^ 3 - α - lam ^ 2 * u0 * v0 = 0) ∧ (β ^ 3 - β - lam ^ 2 * u0 * v0 = 0) ∧
      ((-α - β) ^ 3 - (-α - β) - lam ^ 2 * u0 * v0 = 0) :=
  ⟨by linear_combination -α * h2 + h3, by linear_combination -β * h2 + h3,
    by linear_combination (α + β) * h2 + h3⟩
/-- Soliton parameterization `(ν, μ)`: `ν = α + β`, `μ = α - β` satisfy `μ^2 = 4 - 3 ν^2`. -/
theorem cubic_dispersion_nu_mu_params {lam u0 v0 α β : ℝ}
    (h2 : α * β - (α + β) ^ 2 = -1) (h3 : -(α * β * (α + β)) = lam ^ 2 * u0 * v0) :
    let ν := α + β; let μ := α - β
    μ ^ 2 = 4 - 3 * ν ^ 2 ∧ lam ^ 2 * u0 * v0 = ν * (1 - ν ^ 2) :=
  ⟨by linear_combination -4 * h2, by linear_combination -h3 - (α + β) * h2⟩
/-- Cubic discriminant `27 λ^4 u₀^2 v₀^2 - 4 = -μ^2 (3 - μ^2)^2 < 0` for distinct roots. -/
theorem cubic_dispersion_discriminant {lam u0 v0 α β : ℝ}
    (h2 : α * β - (α + β) ^ 2 = -1) (h3 : -(α * β * (α + β)) = lam ^ 2 * u0 * v0) :
    let μ := α - β
    27 * lam ^ 4 * u0 ^ 2 * v0 ^ 2 - 4 = -(μ ^ 2 * (3 - μ ^ 2) ^ 2) ∧
      (α ≠ β → α ≠ -α - β → β ≠ -α - β → 27 * lam ^ 4 * u0 ^ 2 * v0 ^ 2 - 4 < 0) := by
  obtain ⟨hμ, hlam⟩ := cubic_dispersion_nu_mu_params h2 h3
  have hdisc : 27 * lam ^ 4 * u0 ^ 2 * v0 ^ 2 - 4 = -((α - β) ^ 2 * (3 - (α - β) ^ 2) ^ 2) := by
    rw [show 27 * lam ^ 4 * u0 ^ 2 * v0 ^ 2 - 4 = 27 * (lam ^ 2 * u0 * v0) ^ 2 - 4 by ring,
      hlam, hμ]; ring
  refine ⟨hdisc, fun h1 h2a h3a ↦ ?_⟩
  rw [hdisc, show 3 - (α - β) ^ 2 = (2 * α + β) * (α + 2 * β) by linear_combination 3 * h2]
  have hne : (2 * α + β) * (α + 2 * β) ≠ 0 :=
    mul_ne_zero (fun h ↦ h2a (by linear_combination h)) (fun h ↦ h3a (by linear_combination h))
  linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)) (sq_pos_of_ne_zero hne)]
/-- Equivalence between `1 < |ν| < 2 / √3` and `0 < μ^2 < 1` when `μ^2 = 4 - 3 ν^2`. -/
theorem soliton_param_interval_iff {ν μ : ℝ} (hμ : μ ^ 2 = 4 - 3 * ν ^ 2) :
    (1 < |ν| ∧ |ν| < 2 / Real.sqrt 3) ↔ (0 < μ ^ 2 ∧ μ ^ 2 < 1) := by
  have h2sq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < 2 / Real.sqrt 3 := by positivity
  rw [hμ]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by nlinarith [abs_nonneg ν, sq_abs ν, h2sq],
      by nlinarith [abs_nonneg ν, sq_abs ν]⟩
  · exact ⟨by nlinarith [abs_nonneg ν, sq_abs ν],
      by nlinarith [abs_nonneg ν, sq_abs ν, hpos, h2sq]⟩
/-- First scalar third-order spectral PDE operator `φ_{xxx} - φ_x - λ^2 u₀ v₀ φ` (`(668)`). -/
def gxScalarSpectralOp1 (lam u0 v0 φ φx φxxx : ℝ) : ℝ := φxxx - φx - lam ^ 2 * u0 * v0 * φ
/-- Second scalar spectral PDE operator `φ_t - λ^{-2} φ_{xx} + u₀ v₀ φ_x + λ^{-2} φ` (`(668)`). -/
def gxScalarSpectralOp2 (lam u0 v0 φ φx φxx φt : ℝ) : ℝ :=
  φt - (1 / lam ^ 2) * φxx + u0 * v0 * φx + (1 / lam ^ 2) * φ
/-- Elimination of `ψ₁, ψ₂` from the constant-background GX Lax pair
`ψ_x = U(λ, u₀, v₀) ψ`, `ψ_t = V(λ, u₀, 0, v₀, 0, u₀, v₀) ψ`: `ψ₃` satisfies
`HasPartials3x1t` and solves the scalar third-order spectral system `(668)`. -/
theorem gx_constant_lax_to_scalar {lam u0 v0 : ℝ} (hlam : lam ≠ 0)
    {ψ ψx : ℝ → ℝ → Fin 3 → ℝ} {ψt : Fin 3 → ℝ} {x t : ℝ}
    (hx : ∀ᶠ s in nhds x, (∀ i : Fin 3, HasDerivAt (fun r ↦ ψ r t i) (ψx s t i) s) ∧
      ψx s t = gxLaxU lam u0 v0 *ᵥ ψ s t)
    (ht : HasDerivAt (fun r ↦ ψ x r 2) (ψt 2) t ∧ ψt = gxLaxV lam u0 0 v0 0 u0 v0 *ᵥ ψ x t) :
    let ψ3 : ℝ → ℝ → ℝ := fun s r ↦ ψ s r 2; let ψ3x : ℝ → ℝ → ℝ := fun s r ↦ ψx s r 2
    let ψ3xx : ℝ → ℝ → ℝ := fun s r ↦ lam * u0 * ψ s r 1 + ψ s r 2
    let ψ3xxx : ℝ → ℝ → ℝ := fun s r ↦ lam ^ 2 * u0 * v0 * ψ s r 2 + ψx s r 2
    HasPartials3x1t ψ3 ψ3x ψ3xx ψ3xxx (fun _ _ ↦ ψt 2) x t ∧
      gxScalarSpectralOp1 lam u0 v0 (ψ3 x t) (ψ3x x t) (ψ3xxx x t) = 0 ∧
      gxScalarSpectralOp2 lam u0 v0 (ψ3 x t) (ψ3x x t) (ψ3xx x t) (ψt 2) = 0 := by
  have hx_c : ∀ s, ψx s t = gxLaxU lam u0 v0 *ᵥ ψ s t →
      ψx s t 0 = lam * u0 * ψ s t 1 + ψ s t 2 ∧ ψx s t 1 = lam * v0 * ψ s t 2 ∧
        ψx s t 2 = ψ s t 0 := fun s hs ↦ by
    have h0 := congrFun hs 0; have h1 := congrFun hs 1; have h2 := congrFun hs 2
    simp only [mulVec, dotProduct, Fin.sum_univ_three, gxLaxU_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two] at h0 h1 h2
    exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩
  have hxeq := hx.self_of_nhds; obtain ⟨hx0, hx1, hx2⟩ := hx_c x hxeq.2
  have hψ3t : ψt 2 = -(u0 * v0) * ψ x t 0 + (u0 / lam) * ψ x t 1 := by
    have ht2 := congrFun ht.2 2
    simp only [mulVec, dotProduct, Fin.sum_univ_three, gxLaxV_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two] at ht2; linear_combination ht2
  exact ⟨⟨hxeq.1 2, (hx0 ▸ hxeq.1 0).congr_of_eventuallyEq (hx.mono fun s hs ↦ (hx_c s hs.2).2.2),
      by convert ((hxeq.1 1).const_mul (lam * u0)).add (hxeq.1 2) using 1; rw [hx1]; ring, ht.1⟩,
    by dsimp only [gxScalarSpectralOp1]; ring,
    by dsimp only [gxScalarSpectralOp2]; rw [hψ3t, hx2]; field_simp [hlam]; ring⟩
/-- Exponential mode `exp(γ x - (λ^2 u₀^2 v₀^2 / γ^2) t + c)` on constant background. -/
def gxScalarExp (lam u0 v0 γ c x t : ℝ) : ℝ :=
  Real.exp (γ * x - (lam ^ 2 * u0 ^ 2 * v0 ^ 2 / γ ^ 2) * t + c)
/-- Partial derivatives `HasPartials3x1t` of `gxScalarExp`. -/
theorem gx_scalar_exp_hasPartials (lam u0 v0 γ c x t : ℝ) :
    let φ := gxScalarExp lam u0 v0 γ c
    HasPartials3x1t φ (fun s r ↦ γ * φ s r) (fun s r ↦ γ ^ 2 * φ s r)
      (fun s r ↦ γ ^ 3 * φ s r) (fun s r ↦ -(lam ^ 2 * u0 ^ 2 * v0 ^ 2 / γ ^ 2) * φ s r) x t := by
  set k := lam ^ 2 * u0 ^ 2 * v0 ^ 2 / γ ^ 2
  have hx0 : HasDerivAt (fun s ↦ gxScalarExp lam u0 v0 γ c s t)
      (γ * gxScalarExp lam u0 v0 γ c x t) x := by
    change HasDerivAt (fun s ↦ Real.exp (γ * s - k * t + c)) _ x
    convert ((((hasDerivAt_id' x).const_mul γ).sub_const (k * t)).add_const c).exp using 1
    dsimp only [gxScalarExp, k]; ring
  have ht0 : HasDerivAt (fun r ↦ gxScalarExp lam u0 v0 γ c x r)
      (-k * gxScalarExp lam u0 v0 γ c x t) t := by
    change HasDerivAt (fun r ↦ Real.exp (γ * x - k * r + c)) _ t
    convert ((((hasDerivAt_id' t).const_mul k).const_sub (γ * x)).add_const c).exp using 1
    dsimp only [gxScalarExp, k]; ring
  exact ⟨hx0, by convert hx0.const_mul γ using 1; ring,
    by convert hx0.const_mul (γ ^ 2) using 1; ring, ht0⟩
/-- Exponential solution of the scalar third-order spectral system (`(668)`). -/
theorem gx_scalar_exp_solves_spectral {lam u0 v0 γ : ℝ} (c x t : ℝ)
    (hlam : lam ≠ 0) (hγ : γ ≠ 0) (hdisp : γ ^ 3 - γ - lam ^ 2 * u0 * v0 = 0) :
    let φ := gxScalarExp lam u0 v0 γ c x t
    gxScalarSpectralOp1 lam u0 v0 φ (γ * φ) (γ ^ 3 * φ) = 0 ∧
      gxScalarSpectralOp2 lam u0 v0 φ (γ * φ) (γ ^ 2 * φ)
        (-(lam ^ 2 * u0 ^ 2 * v0 ^ 2 / γ ^ 2) * φ) = 0 := by
  dsimp only [gxScalarSpectralOp1, gxScalarSpectralOp2]
  have hfac : -(lam ^ 2 * u0 ^ 2 * v0 ^ 2 / γ ^ 2) - (1 / lam ^ 2) * γ ^ 2 +
      u0 * v0 * γ + 1 / lam ^ 2 = 0 := by
    field_simp [hlam, hγ]; linear_combination -(γ - lam ^ 2 * u0 * v0) * hdisp
  exact ⟨by linear_combination (gxScalarExp lam u0 v0 γ c x t) * hdisp,
    by linear_combination (gxScalarExp lam u0 v0 γ c x t) * hfac⟩
/-- Soliton phase `θ_j = (μ_j / 2) (x + u₀ v₀ (4 - μ_j^2)/(μ_j^2 - 1) t) + θ_{j0}` (`(680)`). -/
def gxSolitonTheta (u0 v0 μ θ0 x t : ℝ) : ℝ :=
  (μ / 2) * (x + u0 * v0 * (4 - μ ^ 2) / (μ ^ 2 - 1) * t) + θ0
theorem gxSolitonTheta_def (u0 v0 μ θ0 x t : ℝ) :
    gxSolitonTheta u0 v0 μ θ0 x t =
      (μ / 2) * (x + u0 * v0 * (4 - μ ^ 2) / (μ ^ 2 - 1) * t) + θ0 := rfl
/-- Spatial and temporal derivatives of `gxSolitonTheta`. -/
theorem gx_soliton_theta_hasPartials (u0 v0 μ θ0 x t : ℝ) :
    HasPartials1 (gxSolitonTheta u0 v0 μ θ0) (fun _ _ ↦ μ / 2)
      (fun _ _ ↦ (μ / 2) * (u0 * v0 * (4 - μ ^ 2) / (μ ^ 2 - 1))) x t := by
  set c := u0 * v0 * (4 - μ ^ 2) / (μ ^ 2 - 1)
  exact ⟨by simpa [gxSolitonTheta, c] using
      (((hasDerivAt_id' x).add_const (c * t)).const_mul (μ / 2)).add_const θ0,
    by simpa [gxSolitonTheta, c] using
      ((((hasDerivAt_id' t).const_mul c).const_add x).const_mul (μ / 2)).add_const θ0⟩
/-- Spatial divergence `θ(x, t) → ±∞` as `x → ±∞` whenever `0 < μ`. -/
theorem gxSolitonTheta_tendsto (u0 v0 θ0 t : ℝ) {μ : ℝ} (hμ_pos : 0 < μ) :
    Filter.Tendsto (fun x ↦ gxSolitonTheta u0 v0 μ θ0 x t) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x ↦ gxSolitonTheta u0 v0 μ θ0 x t) Filter.atBot Filter.atBot := by
  set c0 := (μ / 2) * (u0 * v0 * (4 - μ ^ 2) / (μ ^ 2 - 1) * t) + θ0
  refine ⟨((Filter.Tendsto.const_mul_atTop (by positivity : 0 < μ / 2) Filter.tendsto_id).atTop_add
      (tendsto_const_nhds (x := c0))).congr fun x ↦ by dsimp [gxSolitonTheta, c0]; ring,
    ((Filter.Tendsto.const_mul_atBot (by positivity : 0 < μ / 2) Filter.tendsto_id).atBot_add
      (tendsto_const_nhds (x := c0))).congr fun x ↦ by dsimp [gxSolitonTheta, c0]; ring⟩
/-- Two-mode scalar spectral seed `f₁ = exp((ξ₁ + η₁)/2) (exp θ₁ + δ₁ exp(-θ₁))` (`(677)`). -/
def gxSolitonSeedF1 (lam1 u0 v0 α1 β1 ξ10 η10 δ1 x t : ℝ) : ℝ :=
  let ξ1 := α1 * x - (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / α1 ^ 2) * t + ξ10
  let η1 := β1 * x - (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / β1 ^ 2) * t + η10
  let θ1 := gxSolitonTheta u0 v0 (α1 - β1) ((ξ10 - η10) / 2) x t
  Real.exp ((ξ1 + η1) / 2) * (Real.exp θ1 + δ1 * Real.exp (-θ1))
/-- Phase-difference identity `(ξ₁ - η₁) / 2 = θ₁` (`(680)`). -/
theorem gx_soliton_half_phase_diff {lam1 u0 v0 ν1 μ1 ξ10 η10 : ℝ}
    (hα : (ν1 + μ1) / 2 ≠ 0) (hβ : (ν1 - μ1) / 2 ≠ 0)
    (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2) (hμ1 : μ1 ^ 2 - 1 ≠ 0)
    (hlam : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2)) (x t : ℝ) :
    let α1 := (ν1 + μ1) / 2; let β1 := (ν1 - μ1) / 2
    let ξ1 := α1 * x - (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / α1 ^ 2) * t + ξ10
    let η1 := β1 * x - (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / β1 ^ 2) * t + η10
    (ξ1 - η1) / 2 = gxSolitonTheta u0 v0 μ1 ((ξ10 - η10) / 2) x t := by
  dsimp only [gxSolitonTheta]
  have h1mν : 1 - ν1 ^ 2 ≠ 0 := fun h ↦ hμ1 (by linear_combination hμ + 3 * h)
  have hαβ_sq : ((ν1 + μ1) / 2) ^ 2 * ((ν1 - μ1) / 2) ^ 2 = (1 - ν1 ^ 2) ^ 2 := by
    rw [← mul_pow, show ((ν1 + μ1) / 2) * ((ν1 - μ1) / 2) = -(1 - ν1 ^ 2) by
      linear_combination -hμ / 4, neg_sq]
  have hinv :
      1 / ((ν1 + μ1) / 2) ^ 2 - 1 / ((ν1 - μ1) / 2) ^ 2 = -(ν1 * μ1) / (1 - ν1 ^ 2) ^ 2 := by
    rw [div_sub_div _ _ (pow_ne_zero 2 hα) (pow_ne_zero 2 hβ), hαβ_sq]; field_simp [h1mν]; ring
  have ht_id : (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / ((ν1 + μ1) / 2) ^ 2 -
      lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / ((ν1 - μ1) / 2) ^ 2) / 2 =
      -(μ1 / 2) * (u0 * v0 * (4 - μ1 ^ 2) / (μ1 ^ 2 - 1)) := by
    rw [show (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / ((ν1 + μ1) / 2) ^ 2 -
          lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / ((ν1 - μ1) / 2) ^ 2) / 2 = (lam1 ^ 2 * u0 * v0) *
        (u0 * v0) * (1 / ((ν1 + μ1) / 2) ^ 2 - 1 / ((ν1 - μ1) / 2) ^ 2) / 2 by ring, hlam, hinv,
      show 4 - μ1 ^ 2 = 3 * ν1 ^ 2 by linear_combination -hμ,
      show μ1 ^ 2 - 1 = 3 * (1 - ν1 ^ 2) by linear_combination hμ]; field_simp [h1mν]
  linear_combination -t * ht_id
private lemma exp_ratio_linear (ν1 μ1 E p m : ℝ) (hE : E ≠ 0) (hp : p ≠ 0) :
    ((ν1 / 2) * (E * p) + (μ1 / 2) * E * m) / (E * p) = (ν1 + μ1 * (m / p)) / 2 := by
  field_simp [hE, hp]
private lemma exp_tanh_ratio (θ : ℝ) :
    (Real.exp θ - Real.exp (-θ)) / (Real.exp θ + 1 * Real.exp (-θ)) = Real.tanh θ := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right₀ (by norm_num), one_mul]
private lemma exp_coth_ratio (θ : ℝ) :
    (Real.exp θ + Real.exp (-θ)) / (Real.exp θ + (-1) * Real.exp (-θ)) = Real.coth θ := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ (by norm_num),
    neg_one_mul, ← sub_eq_add_neg]
/-- Logarithmic derivative `a₁ = f_{1,x} / f₁ = (ν₁ + μ₁ tanh θ₁) / 2` for `δ₁ = 1` (`(685)`). -/
theorem gx_soliton_riccati_a1_tanh (lam1 u0 v0 ν1 μ1 ξ10 η10 x t : ℝ) :
    let α1 := (ν1 + μ1) / 2; let β1 := (ν1 - μ1) / 2
    let θ1 := gxSolitonTheta u0 v0 μ1 ((ξ10 - η10) / 2) x t
    let f1 := gxSolitonSeedF1 lam1 u0 v0 α1 β1 ξ10 η10 1 x t
    f1 ≠ 0 ∧
      ((ν1 / 2) * f1 + (μ1 / 2) * Real.exp
        (((α1 * x - (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / α1 ^ 2) * t + ξ10) +
          (β1 * x - (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / β1 ^ 2) * t + η10)) / 2) *
          (Real.exp θ1 - Real.exp (-θ1))) / f1 = (ν1 + μ1 * Real.tanh θ1) / 2 := by
  dsimp only [gxSolitonSeedF1]; rw [show (ν1 + μ1) / 2 - (ν1 - μ1) / 2 = μ1 by ring]
  set θ1 := gxSolitonTheta u0 v0 μ1 ((ξ10 - η10) / 2) x t
  have hsum : Real.exp θ1 + 1 * Real.exp (-θ1) ≠ 0 := by positivity
  exact ⟨mul_ne_zero (Real.exp_ne_zero _) hsum,
    by rw [exp_ratio_linear _ _ _ _ _ (Real.exp_ne_zero _) hsum, exp_tanh_ratio]⟩
/-- Logarithmic derivative `a₁ = f_{1,x} / f₁ = (ν₁ + μ₁ coth θ₁) / 2` for `δ₁ = -1` (`(686)`). -/
theorem gx_soliton_riccati_a1_coth {lam1 u0 v0 ν1 μ1 ξ10 η10 x t : ℝ}
    (hθ : gxSolitonTheta u0 v0 μ1 ((ξ10 - η10) / 2) x t ≠ 0) :
    let α1 := (ν1 + μ1) / 2; let β1 := (ν1 - μ1) / 2
    let θ1 := gxSolitonTheta u0 v0 μ1 ((ξ10 - η10) / 2) x t
    let f1 := gxSolitonSeedF1 lam1 u0 v0 α1 β1 ξ10 η10 (-1) x t
    f1 ≠ 0 ∧
      ((ν1 / 2) * f1 + (μ1 / 2) * Real.exp
        (((α1 * x - (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / α1 ^ 2) * t + ξ10) +
          (β1 * x - (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / β1 ^ 2) * t + η10)) / 2) *
          (Real.exp θ1 + Real.exp (-θ1))) / f1 = (ν1 + μ1 * Real.coth θ1) / 2 := by
  dsimp only [gxSolitonSeedF1]; rw [show (ν1 + μ1) / 2 - (ν1 - μ1) / 2 = μ1 by ring]
  set θ1 := gxSolitonTheta u0 v0 μ1 ((ξ10 - η10) / 2) x t
  have hdiff : Real.exp θ1 + (-1) * Real.exp (-θ1) ≠ 0 := fun h ↦
    Real.sinh_ne_zero.mpr hθ (by rw [Real.sinh_eq]; linear_combination h / 2)
  exact ⟨mul_ne_zero (Real.exp_ne_zero _) hdiff,
    by rw [exp_ratio_linear _ _ _ _ _ (Real.exp_ne_zero _) hdiff, exp_coth_ratio]⟩
private lemma seed_alpha_beta_nonzero {ν1 μ1 : ℝ} (hν1 : 1 - ν1 ^ 2 ≠ 0)
    (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2) :
    (ν1 + μ1) / 2 ≠ 0 ∧ (ν1 - μ1) / 2 ≠ 0 ∧ μ1 ^ 2 - 1 ≠ 0 := by
  have hprod : ((ν1 + μ1) / 2) * ((ν1 - μ1) / 2) = -(1 - ν1 ^ 2) := by linear_combination -hμ / 4
  exact ⟨left_ne_zero_of_mul (by rw [hprod]; exact neg_ne_zero.mpr hν1),
    right_ne_zero_of_mul (by rw [hprod]; exact neg_ne_zero.mpr hν1),
    fun h ↦ hν1 (by linear_combination (h - hμ) / 3)⟩
/-- Expansion of `gxSolitonSeedF1` as `gxScalarExp ... α₁ ξ₁₀ + δ₁ * gxScalarExp ... β₁ η₁₀`. -/
theorem gxSolitonSeedF1_eq_sum_scalarExp {lam1 u0 v0 ν1 μ1 : ℝ} (ξ10 η10 δ1 x t : ℝ)
    (hν1 : 1 - ν1 ^ 2 ≠ 0) (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2)
    (hlam : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2)) :
    let α1 := (ν1 + μ1) / 2; let β1 := (ν1 - μ1) / 2
    gxSolitonSeedF1 lam1 u0 v0 α1 β1 ξ10 η10 δ1 x t =
      gxScalarExp lam1 u0 v0 α1 ξ10 x t + δ1 * gxScalarExp lam1 u0 v0 β1 η10 x t := by
  obtain ⟨hα, hβ, hμ1⟩ := seed_alpha_beta_nonzero hν1 hμ
  have hdiff := gx_soliton_half_phase_diff hα hβ hμ hμ1 hlam (ξ10 := ξ10) (η10 := η10) x t
  dsimp only [gxSolitonSeedF1, gxScalarExp]
  set ξ1 := (ν1 + μ1) / 2 * x - lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / ((ν1 + μ1) / 2) ^ 2 * t + ξ10
  set η1 := (ν1 - μ1) / 2 * x - lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / ((ν1 - μ1) / 2) ^ 2 * t + η10
  rw [show (ν1 + μ1) / 2 - (ν1 - μ1) / 2 = μ1 by ring, ← hdiff, mul_add, mul_left_comm,
    ← Real.exp_add, ← Real.exp_add, show (ξ1 + η1) / 2 + (ξ1 - η1) / 2 = ξ1 by ring,
    show (ξ1 + η1) / 2 + -((ξ1 - η1) / 2) = η1 by ring]
/-- Partial derivatives `HasPartials3x1t` of `gxSolitonSeedF1` and its `HasDerivAt`
logarithmic derivatives `f_{1,x} / f₁` for `δ₁ = 1` (`tanh`) and `δ₁ = -1` (`coth`). -/
theorem gxSolitonSeedF1_hasPartials {lam1 u0 v0 ν1 μ1 : ℝ} (ξ10 η10 δ1 x t : ℝ)
    (hν1 : 1 - ν1 ^ 2 ≠ 0) (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2)
    (hlam : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2)) :
    let α1 := (ν1 + μ1) / 2; let β1 := (ν1 - μ1) / 2
    let e1 := gxScalarExp lam1 u0 v0 α1 ξ10; let e2 := gxScalarExp lam1 u0 v0 β1 η10
    let f1 := gxSolitonSeedF1 lam1 u0 v0 α1 β1 ξ10 η10 δ1
    let f1x : ℝ → ℝ → ℝ := fun s r ↦ α1 * e1 s r + δ1 * (β1 * e2 s r)
    let f1xx : ℝ → ℝ → ℝ := fun s r ↦ α1 ^ 2 * e1 s r + δ1 * (β1 ^ 2 * e2 s r)
    let f1xxx : ℝ → ℝ → ℝ := fun s r ↦ α1 ^ 3 * e1 s r + δ1 * (β1 ^ 3 * e2 s r)
    let f1t : ℝ → ℝ → ℝ := fun s r ↦ -(lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / α1 ^ 2) * e1 s r +
      δ1 * (-(lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / β1 ^ 2) * e2 s r)
    let θ1 := gxSolitonTheta u0 v0 μ1 ((ξ10 - η10) / 2) x t
    HasPartials3x1t f1 f1x f1xx f1xxx f1t x t ∧
      (δ1 = 1 → f1 x t ≠ 0 ∧ f1x x t / f1 x t = (ν1 + μ1 * Real.tanh θ1) / 2) ∧
      (δ1 = -1 → θ1 ≠ 0 → f1 x t ≠ 0 ∧ f1x x t / f1 x t = (ν1 + μ1 * Real.coth θ1) / 2) := by
  obtain ⟨hα, hβ, hμ1⟩ := seed_alpha_beta_nonzero hν1 hμ
  set α1 := (ν1 + μ1) / 2; set β1 := (ν1 - μ1) / 2
  set e1 := gxScalarExp lam1 u0 v0 α1 ξ10; set e2 := gxScalarExp lam1 u0 v0 β1 η10
  have heq : ∀ s r, gxSolitonSeedF1 lam1 u0 v0 α1 β1 ξ10 η10 δ1 s r = e1 s r + δ1 * e2 s r :=
    fun s r ↦ gxSolitonSeedF1_eq_sum_scalarExp ξ10 η10 δ1 s r hν1 hμ hlam
  have h1 := gx_scalar_exp_hasPartials lam1 u0 v0 α1 ξ10 x t
  have h2 := gx_scalar_exp_hasPartials lam1 u0 v0 β1 η10 x t
  have hdiff := gx_soliton_half_phase_diff hα hβ hμ hμ1 hlam (ξ10 := ξ10) (η10 := η10) x t
  set ξ1 := α1 * x - (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / α1 ^ 2) * t + ξ10
  set η1 := β1 * x - (lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / β1 ^ 2) * t + η10
  set θ1 := gxSolitonTheta u0 v0 μ1 ((ξ10 - η10) / 2) x t; set E := Real.exp ((ξ1 + η1) / 2)
  have hE1 : E * Real.exp θ1 = e1 x t := by
    dsimp only [E, e1, gxScalarExp]; change _ = Real.exp ξ1
    rw [← hdiff, ← Real.exp_add]; congr 1; ring
  have hE2 : E * Real.exp (-θ1) = e2 x t := by
    dsimp only [E, e2, gxScalarExp]; change _ = Real.exp η1
    rw [← hdiff, ← Real.exp_add]; congr 1; ring
  have hf_rew : ∀ d : ℝ,
      gxSolitonSeedF1 lam1 u0 v0 α1 β1 ξ10 η10 d x t = E * (Real.exp θ1 + d * Real.exp (-θ1)) :=
    fun d ↦ by dsimp only [gxSolitonSeedF1, E, θ1, ξ1, η1]
               rw [show α1 - β1 = μ1 by dsimp only [α1, β1]; ring]
  have hfx_rew : ∀ d : ℝ, α1 * e1 x t + d * (β1 * e2 x t) =
      (ν1 / 2) * (E * (Real.exp θ1 + d * Real.exp (-θ1))) +
        (μ1 / 2) * E * (Real.exp θ1 - d * Real.exp (-θ1)) := fun d ↦ by
    rw [← hE1, ← hE2]; dsimp only [α1, β1]; ring
  refine ⟨⟨(h1.1.add (h2.1.const_mul δ1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ heq s t),
      h1.2.1.add (h2.2.1.const_mul δ1), h1.2.2.1.add (h2.2.2.1.const_mul δ1),
      (h1.2.2.2.add (h2.2.2.2.const_mul δ1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ heq x r)⟩, fun hd ↦ ?_, fun hd hθ ↦ ?_⟩
  · subst hd; have hsum : Real.exp θ1 + 1 * Real.exp (-θ1) ≠ 0 := by positivity
    exact ⟨by rw [hf_rew]; exact mul_ne_zero (Real.exp_ne_zero _) hsum, by
      dsimp only; rw [hf_rew, hfx_rew, exp_ratio_linear _ _ _ _ _ (Real.exp_ne_zero _) hsum,
        show (Real.exp θ1 - 1 * Real.exp (-θ1)) / (Real.exp θ1 + 1 * Real.exp (-θ1)) =
          (Real.exp θ1 - Real.exp (-θ1)) / (Real.exp θ1 + 1 * Real.exp (-θ1)) by ring,
        exp_tanh_ratio]⟩
  · subst hd; have hdiff' : Real.exp θ1 + (-1) * Real.exp (-θ1) ≠ 0 := fun h ↦
      Real.sinh_ne_zero.mpr hθ (by rw [Real.sinh_eq]; linear_combination h / 2)
    exact ⟨by rw [hf_rew]; exact mul_ne_zero (Real.exp_ne_zero _) hdiff', by
      dsimp only; rw [hf_rew, hfx_rew, exp_ratio_linear _ _ _ _ _ (Real.exp_ne_zero _) hdiff',
        show Real.exp θ1 - (-1) * Real.exp (-θ1) = Real.exp θ1 + Real.exp (-θ1) by ring,
        exp_coth_ratio]⟩
/-- Two-mode seed `gxSolitonSeedF1` solves the scalar third-order spectral system `(668)`. -/
theorem gxSolitonSeedF1_solves_spectral {lam1 u0 v0 ν1 μ1 : ℝ} (ξ10 η10 δ1 x t : ℝ)
    (hlam1 : lam1 ≠ 0) (hν1 : 1 - ν1 ^ 2 ≠ 0) (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2)
    (hlam : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2)) :
    let α1 := (ν1 + μ1) / 2; let β1 := (ν1 - μ1) / 2
    let e1 := gxScalarExp lam1 u0 v0 α1 ξ10; let e2 := gxScalarExp lam1 u0 v0 β1 η10
    let f1 := gxSolitonSeedF1 lam1 u0 v0 α1 β1 ξ10 η10 δ1 x t
    let f1x := α1 * e1 x t + δ1 * (β1 * e2 x t)
    let f1xx := α1 ^ 2 * e1 x t + δ1 * (β1 ^ 2 * e2 x t)
    let f1xxx := α1 ^ 3 * e1 x t + δ1 * (β1 ^ 3 * e2 x t)
    let f1t := -(lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / α1 ^ 2) * e1 x t +
      δ1 * (-(lam1 ^ 2 * u0 ^ 2 * v0 ^ 2 / β1 ^ 2) * e2 x t)
    gxScalarSpectralOp1 lam1 u0 v0 f1 f1x f1xxx = 0 ∧
      gxScalarSpectralOp2 lam1 u0 v0 f1 f1x f1xx f1t = 0 := by
  obtain ⟨hα, hβ, _⟩ := seed_alpha_beta_nonzero hν1 hμ
  obtain ⟨hdisp1, hdisp2, _⟩ := cubic_dispersion_roots_of_vieta (lam := lam1) (u0 := u0)
    (v0 := v0) (α := (ν1 + μ1) / 2) (β := (ν1 - μ1) / 2)
    (by linear_combination -hμ / 4) (by rw [hlam]; ring_nf; rw [hμ]; ring)
  obtain ⟨h1a, h1b⟩ := gx_scalar_exp_solves_spectral ξ10 x t hlam1 hα hdisp1
  obtain ⟨h2a, h2b⟩ := gx_scalar_exp_solves_spectral η10 x t hlam1 hβ hdisp2
  dsimp only; rw [gxSolitonSeedF1_eq_sum_scalarExp ξ10 η10 δ1 x t hν1 hμ hlam]
  dsimp only [gxScalarSpectralOp1, gxScalarSpectralOp2] at h1a h1b h2a h2b ⊢
  exact ⟨by linear_combination h1a + δ1 * h2a, by linear_combination h1b + δ1 * h2b⟩
private lemma gx_backlund_riccati_of_param {lam1 u0 v0 ν1 μ1 T : ℝ}
    (hlam1 : lam1 ≠ 0) (hu0 : u0 ≠ 0) (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2) (hν1 : 1 - ν1 ^ 2 ≠ 0)
    (hlam : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2)) :
    let a1 := (ν1 + μ1 * T) / 2; let a1x := (μ1 ^ 2 / 4) * (1 - T ^ 2)
    let a1xx := -(μ1 ^ 3 / 4) * T * (1 - T ^ 2)
    let a1t := (μ1 ^ 2 / 4) * (u0 * v0 * (4 - μ1 ^ 2) / (μ1 ^ 2 - 1)) * (1 - T ^ 2)
    IsGXBacklundRiccati lam1 u0 0 v0 0 u0 0 v0 a1 a1x a1xx a1t := by
  have hμ3 : μ1 ^ 3 = μ1 * (4 - 3 * ν1 ^ 2) := by rw [show μ1 ^ 3 = μ1 * μ1 ^ 2 by ring, hμ]
  have huv : u0 * v0 = ν1 * (1 - ν1 ^ 2) / lam1 ^ 2 := by
    field_simp [hlam1]; linear_combination hlam
  exact ⟨by rw [hlam]; ring_nf; rw [hμ3, hμ]; ring,
    by rw [show 4 - μ1 ^ 2 = 3 * ν1 ^ 2 by linear_combination -hμ,
        show μ1 ^ 2 - 1 = 3 * (1 - ν1 ^ 2) by linear_combination hμ, huv]
       field_simp [hlam1, hu0, hν1]; ring_nf; rw [hμ3, hμ]; ring⟩
/-- Verification of the Bäcklund and Darboux Riccati systems on constant background `(u₀, v₀)`. -/
theorem gx_soliton_riccati_equations {lam1 u0 v0 q ν1 μ1 T : ℝ}
    (hlam1 : lam1 ≠ 0) (hu0 : u0 ≠ 0) (hq : q ≠ 0)
    (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2) (hν1 : 1 - ν1 ^ 2 ≠ 0)
    (hlam : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2)) (hq3 : q ^ 3 = u0 * v0) :
    let a1 := (ν1 + μ1 * T) / 2; let a1x := (μ1 ^ 2 / 4) * (1 - T ^ 2)
    let a1xx := -(μ1 ^ 3 / 4) * T * (1 - T ^ 2)
    let a1t := (μ1 ^ 2 / 4) * (u0 * v0 * (4 - μ1 ^ 2) / (μ1 ^ 2 - 1)) * (1 - T ^ 2)
    let b1 := -(ν1 * (ν1 - μ1 * T)) / (2 * lam1 * u0)
    let b1x := (ν1 * μ1 ^ 2 / (4 * lam1 * u0)) * (1 - T ^ 2)
    let b1t := (ν1 * μ1 ^ 2 / (4 * lam1 * u0)) * (u0 * v0 * (4 - μ1 ^ 2) / (μ1 ^ 2 - 1)) *
      (1 - T ^ 2)
    IsGXBacklundRiccati lam1 u0 0 v0 0 u0 0 v0 a1 a1x a1xx a1t ∧
      IsAGXDarbouxRiccati lam1 (u0 / q) q u0 0 v0 0 a1 (a1x / q) (a1t + u0 * v0 * a1x)
        b1 (b1x / q) (b1t + u0 * v0 * b1x) := by
  have hv0_eq : v0 = ν1 * (1 - ν1 ^ 2) / (lam1 ^ 2 * u0) := by
    field_simp [hlam1, hu0]; linear_combination hlam
  have h4 : 4 - μ1 ^ 2 = 3 * ν1 ^ 2 := by linear_combination -hμ
  have hm1 : μ1 ^ 2 - 1 = 3 * (1 - ν1 ^ 2) := by linear_combination hμ
  refine ⟨gx_backlund_riccati_of_param hlam1 hu0 hμ hν1 hlam,
    ⟨by field_simp [hlam1, hu0, hq]; ring_nf; rw [hμ]; ring,
     by field_simp [hlam1, hu0, hq]; rw [hq3]; ring_nf
        rw [show lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2) from hlam, hμ]; ring,
     by rw [h4, hm1, hv0_eq]; field_simp [hlam1, hu0, hν1]; ring_nf; rw [hμ]; ring,
     by rw [h4, hm1, hv0_eq]; field_simp [hlam1, hu0, hν1]; ring_nf; rw [hμ]; ring⟩⟩
/-- Analytic `HasPartials2x1t` and `IsGXBacklundRiccati` verification for
`a₁(x, t) = (ν₁ + μ₁ tanh θ₁(x, t)) / 2`. -/
theorem gxSoliton_tanh_riccati_analytic {lam1 u0 v0 ν1 μ1 θ10 : ℝ}
    (hlam1 : lam1 ≠ 0) (hu0 : u0 ≠ 0) (hν1 : 1 - ν1 ^ 2 ≠ 0) (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2)
    (hlam : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2)) (x t : ℝ) :
    let θ1 : ℝ → ℝ → ℝ := gxSolitonTheta u0 v0 μ1 θ10
    let a1 : ℝ → ℝ → ℝ := fun s r ↦ (ν1 + μ1 * Real.tanh (θ1 s r)) / 2
    let a1x : ℝ → ℝ → ℝ := fun s r ↦ (μ1 ^ 2 / 4) * (1 - Real.tanh (θ1 s r) ^ 2)
    let a1xx : ℝ → ℝ → ℝ :=
      fun s r ↦ -(μ1 ^ 3 / 4) * Real.tanh (θ1 s r) * (1 - Real.tanh (θ1 s r) ^ 2)
    let a1t : ℝ → ℝ → ℝ := fun s r ↦
      (μ1 ^ 2 / 4) * (u0 * v0 * (4 - μ1 ^ 2) / (μ1 ^ 2 - 1)) * (1 - Real.tanh (θ1 s r) ^ 2)
    HasPartials2x1t a1 a1x a1xx a1t x t ∧
      IsGXBacklundRiccati lam1 u0 0 v0 0 u0 0 v0 (a1 x t) (a1x x t) (a1xx x t) (a1t x t) := by
  have hθ := gx_soliton_theta_hasPartials u0 v0 μ1 θ10 x t
  have htx : HasDerivAt (fun s ↦ Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 s t))
      ((1 - Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t) ^ 2) * (μ1 / 2)) x := by
    simpa [Function.comp_def, Real.one_sub_tanh_sq] using
      (Real.hasDerivAt_tanh (gxSolitonTheta u0 v0 μ1 θ10 x t)).comp x hθ.1
  have htt : HasDerivAt (fun r ↦ Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x r))
      ((1 - Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t) ^ 2) *
        ((μ1 / 2) * (u0 * v0 * (4 - μ1 ^ 2) / (μ1 ^ 2 - 1)))) t := by
    simpa [Function.comp_def, Real.one_sub_tanh_sq] using
      (Real.hasDerivAt_tanh (gxSolitonTheta u0 v0 μ1 θ10 x t)).comp t hθ.2
  exact ⟨⟨by convert ((htx.const_mul μ1).const_add ν1).div_const 2 using 1; ring,
    by convert ((hasDerivAt_const x 1).sub (htx.pow 2)).const_mul (μ1 ^ 2 / 4) using 1; ring,
    by convert ((htt.const_mul μ1).const_add ν1).div_const 2 using 1; ring⟩,
    gx_backlund_riccati_of_param hlam1 hu0 hμ hν1 hlam⟩

end SpectralSeed

/-! ### 2. Example 1: 1-soliton solutions (`\eqref{s1}`, `\eqref{s2}`) & regularity -/

noncomputable section OneSoliton

/-- Parametric spatial coordinate `x_{[1]}` of a 1-soliton in terms of profile `T`. -/
def gxOneSolitonXOf (μ1 ν1 T x : ℝ) : ℝ :=
  x - (1 / 2) * Real.log |(ν1 + 2 + μ1 * T) / (ν1 - 2 + μ1 * T)|
/-- Parametric field `u_{[1]}` of a 1-soliton in terms of profile `T`. -/
def gxOneSolitonUOf (u0 μ1 ν1 T : ℝ) : ℝ := u0 * (ν1 + μ1 * T) / Real.sqrt |(ν1 + μ1 * T) ^ 2 - 4|
/-- Parametric field `v_{[1]}` of a 1-soliton in terms of profile `T`. -/
def gxOneSolitonVOf (v0 μ1 ν1 T : ℝ) : ℝ :=
  -(v0 * ν1 * (ν1 ^ 2 - 2 + μ1 * ν1 * T) * Real.sqrt |(ν1 + μ1 * T) ^ 2 - 4|) /
    ((1 - ν1 ^ 2) * ((ν1 + μ1 * T) ^ 2 - 4))
theorem gxOneSolitonVOf_def (v0 μ1 ν1 T : ℝ) :
    gxOneSolitonVOf v0 μ1 ν1 T =
      -(v0 * ν1 * (ν1 ^ 2 - 2 + μ1 * ν1 * T) * Real.sqrt |(ν1 + μ1 * T) ^ 2 - 4|) /
        ((1 - ν1 ^ 2) * ((ν1 + μ1 * T) ^ 2 - 4)) := rfl
/-- Spatial coordinate `x_{[1]}` of the `tanh`-type 1-soliton (`\eqref{s1}`). -/
def gxOneSolitonTanhX (u0 v0 μ1 ν1 θ10 x t : ℝ) : ℝ :=
  gxOneSolitonXOf μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t)) x
/-- Field `u_{[1]}` of the `tanh`-type 1-soliton (`\eqref{s1}`). -/
def gxOneSolitonTanhU (u0 v0 μ1 ν1 θ10 x t : ℝ) : ℝ :=
  gxOneSolitonUOf u0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
/-- Field `v_{[1]}` of the `tanh`-type 1-soliton (`\eqref{s1}`, corrected `μ₁ * ν₁ * tanh θ₁`). -/
def gxOneSolitonTanhV (u0 v0 μ1 ν1 θ10 x t : ℝ) : ℝ :=
  gxOneSolitonVOf v0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
theorem gxOneSolitonTanhV_def (u0 v0 μ1 ν1 θ10 x t : ℝ) :
    gxOneSolitonTanhV u0 v0 μ1 ν1 θ10 x t =
      gxOneSolitonVOf v0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t)) := rfl
/-- Spatial coordinate `x_{[1]}` of the `coth`-type 1-soliton (`\eqref{s2}`). -/
def gxOneSolitonCothX (u0 v0 μ1 ν1 θ10 x t : ℝ) : ℝ :=
  gxOneSolitonXOf μ1 ν1 (Real.coth (gxSolitonTheta u0 v0 μ1 θ10 x t)) x
/-- Field `u_{[1]}` of the `coth`-type 1-soliton (`\eqref{s2}`). -/
def gxOneSolitonCothU (u0 v0 μ1 ν1 θ10 x t : ℝ) : ℝ :=
  gxOneSolitonUOf u0 μ1 ν1 (Real.coth (gxSolitonTheta u0 v0 μ1 θ10 x t))
/-- Field `v_{[1]}` of the `coth`-type 1-soliton (`\eqref{s2}`). -/
def gxOneSolitonCothV (u0 v0 μ1 ν1 θ10 x t : ℝ) : ℝ :=
  gxOneSolitonVOf v0 μ1 ν1 (Real.coth (gxSolitonTheta u0 v0 μ1 θ10 x t))
private theorem prop2_constant_bg_of_param {lam1 u0 v0 μ1 ν1 : ℝ} (T x : ℝ)
    (hlam1 : lam1 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) (hν1 : 1 - ν1 ^ 2 ≠ 0)
    (hA : (ν1 + μ1 * T) ^ 2 - 4 ≠ 0) (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2)
    (hlam : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2)) :
    let a1 := (ν1 + μ1 * T) / 2; let a1x := (μ1 ^ 2 / 4) * (1 - T ^ 2)
    let c1 := gxDarbouxC a1
    gxBtX x a1 = gxOneSolitonXOf μ1 ν1 T x ∧
      gxBtU u0 0 a1 c1 = gxOneSolitonUOf u0 μ1 ν1 T ∧
      gxBtV v0 0 u0 lam1 a1 a1x c1 = gxOneSolitonVOf v0 μ1 ν1 T := by
  have hc_eq : Real.sqrt |((ν1 + μ1 * T) / 2) ^ 2 - 1| = Real.sqrt |(ν1 + μ1 * T) ^ 2 - 4| / 2 := by
    rw [show ((ν1 + μ1 * T) / 2) ^ 2 - 1 = ((ν1 + μ1 * T) ^ 2 - 4) / 4 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), Real.sqrt_div (abs_nonneg _),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt_ne : Real.sqrt |(ν1 + μ1 * T) ^ 2 - 4| ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hA))
  refine ⟨?_, ?_, ?_⟩
  · rw [gxBtX_def]; dsimp only [gxOneSolitonXOf]; congr 4
    rw [div_add_one (by norm_num), div_sub_one (by norm_num),
      div_div_div_cancel_right₀ (by norm_num)]
    congr 1 <;> ring
  · rw [gxBtU_def, gxDarbouxC_def]; dsimp only [gxOneSolitonUOf]
    rw [hc_eq]; field_simp [hsqrt_ne]; ring
  · rw [gxBtV_def, gxDarbouxC_def]; dsimp only [gxOneSolitonVOf]
    have hν0 : ν1 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hlam; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam1) hu0) hv0 hlam
    have hlam2_u0 : lam1 ^ 2 * u0 = ν1 * (1 - ν1 ^ 2) / v0 := by
      field_simp [hv0]; linear_combination hlam
    rw [hc_eq, show (μ1 ^ 2 / 4) * (1 - T ^ 2) + ((ν1 + μ1 * T) / 2) ^ 2 - 1 =
        -(ν1 * (ν1 - μ1 * T)) / 2 by linear_combination hμ / 4,
      show ((ν1 + μ1 * T) / 2) ^ 2 - 1 = ((ν1 + μ1 * T) ^ 2 - 4) / 4 by ring, hlam2_u0]
    field_simp [hν0, hν1, hv0, hA]; ring
/-- Derivation of the `tanh`-type 1-soliton (`\eqref{s1}`) from Proposition 2. -/
theorem prop2_yields_one_soliton_tanh {lam1 u0 v0 μ1 ν1 θ10 x t : ℝ}
    (hlam1 : lam1 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) (hν1 : 1 - ν1 ^ 2 ≠ 0)
    (hA : (ν1 + μ1 * Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t)) ^ 2 - 4 ≠ 0)
    (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2) (hlam : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2)) :
    let θ1 := gxSolitonTheta u0 v0 μ1 θ10 x t; let a1 := (ν1 + μ1 * Real.tanh θ1) / 2
    let a1x := (μ1 ^ 2 / 4) * (1 - Real.tanh θ1 ^ 2); let c1 := gxDarbouxC a1
    gxBtX x a1 = gxOneSolitonTanhX u0 v0 μ1 ν1 θ10 x t ∧
      gxBtU u0 0 a1 c1 = gxOneSolitonTanhU u0 v0 μ1 ν1 θ10 x t ∧
      gxBtV v0 0 u0 lam1 a1 a1x c1 = gxOneSolitonTanhV u0 v0 μ1 ν1 θ10 x t :=
  prop2_constant_bg_of_param _ x hlam1 hu0 hv0 hν1 hA hμ hlam
/-- Derivation of the `coth`-type 1-soliton (`\eqref{s2}`) from Proposition 2. -/
theorem prop2_yields_one_soliton_coth {lam1 u0 v0 μ1 ν1 θ10 x t : ℝ}
    (hlam1 : lam1 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) (hν1 : 1 - ν1 ^ 2 ≠ 0)
    (hA : (ν1 + μ1 * Real.coth (gxSolitonTheta u0 v0 μ1 θ10 x t)) ^ 2 - 4 ≠ 0)
    (hμ : μ1 ^ 2 = 4 - 3 * ν1 ^ 2) (hlam : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2)) :
    let θ1 := gxSolitonTheta u0 v0 μ1 θ10 x t; let a1 := (ν1 + μ1 * Real.coth θ1) / 2
    let a1x := (μ1 ^ 2 / 4) * (1 - Real.coth θ1 ^ 2); let c1 := gxDarbouxC a1
    gxBtX x a1 = gxOneSolitonCothX u0 v0 μ1 ν1 θ10 x t ∧
      gxBtU u0 0 a1 c1 = gxOneSolitonCothU u0 v0 μ1 ν1 θ10 x t ∧
      gxBtV v0 0 u0 lam1 a1 a1x c1 = gxOneSolitonCothV u0 v0 μ1 ν1 θ10 x t :=
  prop2_constant_bg_of_param _ x hlam1 hu0 hv0 hν1 hA hμ hlam
/-- Sharp bounds on `μ₁ = √(4 - 3 ν₁^2)` in the soliton band `1 < |ν₁| < 2 / √3`. -/
theorem sqrt_band_bounds {ν1 μ1 : ℝ}
    (hlo : 1 < |ν1|) (hhi : |ν1| < 2 / Real.sqrt 3) (hμ : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) :
    μ1 ^ 2 = 4 - 3 * ν1 ^ 2 ∧ 0 < μ1 ∧ μ1 < 1 ∧ |ν1| + μ1 < 2 := by
  have hpos' : 0 < 2 / Real.sqrt 3 := by positivity
  have h4_nn : 0 ≤ 4 - 3 * ν1 ^ 2 := by
    have hhi' : |ν1| ^ 2 < (2 / Real.sqrt 3) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hpos'])
    rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at hhi'; linarith
  have hμ_sq : μ1 ^ 2 = 4 - 3 * ν1 ^ 2 := by rw [hμ]; exact Real.sq_sqrt h4_nn
  obtain ⟨hpos, hlt⟩ := (soliton_param_interval_iff hμ_sq).mp ⟨hlo, hhi⟩
  have hμ_pos : 0 < μ1 := by rw [hμ]; exact Real.sqrt_pos.mpr (by linarith)
  have h2s : 2 / Real.sqrt 3 < 2 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3),
      Real.sqrt_one]
  have hdiff_pos : 0 < (2 - |ν1|) ^ 2 - μ1 ^ 2 := by
    rw [show (2 - |ν1|) ^ 2 - μ1 ^ 2 = 4 * |ν1| * (|ν1| - 1) by rw [hμ_sq, ← sq_abs ν1]; ring]
    exact mul_pos (by positivity) (by linarith)
  exact ⟨hμ_sq, hμ_pos, by nlinarith, by nlinarith⟩
/-- Strict bound `|Real.tanh θ| < 1` for all `θ : ℝ`. -/
theorem abs_tanh_lt_one (θ : ℝ) : |Real.tanh θ| < 1 := by
  rw [abs_lt, Real.tanh_eq_sinh_div_cosh]
  have hc : 0 < Real.cosh θ := Real.cosh_pos θ
  rw [lt_div_iff₀ hc, div_lt_iff₀ hc]
  exact ⟨by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos θ],
    by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-θ)]⟩
/-- Combined band properties for `(ν₁, μ₁)` on `1 < |ν₁| < 2 / √3`. -/
theorem band_nu_props {ν1 μ1 : ℝ}
    (hlo : 1 < |ν1|) (hhi : |ν1| < 2 / Real.sqrt 3) (hμ : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) :
    μ1 ^ 2 = 4 - 3 * ν1 ^ 2 ∧ 0 < μ1 ∧ μ1 < 1 ∧ ν1 ≠ 0 ∧ 1 < ν1 ^ 2 ∧ 1 - ν1 ^ 2 ≠ 0 := by
  obtain ⟨hμ_sq, hμ_pos, hμ_lt, _⟩ := sqrt_band_bounds hlo hhi hμ
  have hν_ne : ν1 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlo; linarith
  have hν_sq_gt : 1 < ν1 ^ 2 := by
    simpa [sq_abs] using sq_lt_sq.mpr (by simpa [abs_one] using hlo : |(1 : ℝ)| < |ν1|)
  exact ⟨hμ_sq, hμ_pos, hμ_lt, hν_ne, hν_sq_gt, by linarith⟩
/-- Non-singularity of `\eqref{s1}`: `(ν₁ + μ₁ tanh θ₁)^2 - 4 < 0` on `1 < |ν₁| < 2 / √3`. -/
theorem gxOneSolitonTanh_denom_neg {ν1 μ1 : ℝ}
    (hlo : 1 < |ν1|) (hhi : |ν1| < 2 / Real.sqrt 3) (hμ : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2))
    (θ1 : ℝ) :
    |ν1 + μ1 * Real.tanh θ1| < 2 ∧ (ν1 + μ1 * Real.tanh θ1) ^ 2 - 4 < 0 := by
  obtain ⟨_, hμ_pos, _, hsum_lt⟩ := sqrt_band_bounds hlo hhi hμ
  have habs_lt : |ν1 + μ1 * Real.tanh θ1| < 2 := by
    calc |ν1 + μ1 * Real.tanh θ1| ≤ |ν1| + μ1 * |Real.tanh θ1| := by
          simpa [abs_mul, abs_of_pos hμ_pos] using abs_add_le ν1 (μ1 * Real.tanh θ1)
      _ < 2 := by nlinarith [abs_tanh_lt_one θ1]
  exact ⟨habs_lt, by
    nlinarith [sq_abs (ν1 + μ1 * Real.tanh θ1), abs_nonneg (ν1 + μ1 * Real.tanh θ1)]⟩
/-- Strict spatial monotonicity (`dx_{[1]}/dx > 0`) of `\eqref{s1}` on `1 < |ν₁| < 2 / √3`. -/
theorem gxOneSolitonTanh_x_deriv_pos (u0 v0 θ10 t : ℝ) {ν1 μ1 : ℝ}
    (hlo : 1 < |ν1|) (hhi : |ν1| < 2 / Real.sqrt 3) (hμ : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2))
    (x : ℝ) :
    let θ1 := gxSolitonTheta u0 v0 μ1 θ10 x t
    HasDerivAt (fun s ↦ gxOneSolitonTanhX u0 v0 μ1 ν1 θ10 s t)
      (2 * ν1 * (ν1 - μ1 * Real.tanh θ1) / (4 - (ν1 + μ1 * Real.tanh θ1) ^ 2)) x ∧
      0 < 2 * ν1 * (ν1 - μ1 * Real.tanh θ1) / (4 - (ν1 + μ1 * Real.tanh θ1) ^ 2) := by
  dsimp only [gxOneSolitonTanhX, gxOneSolitonXOf]
  obtain ⟨hμ_sq, hμ_pos, _, _⟩ := sqrt_band_bounds hlo hhi hμ
  set θ := fun s ↦ gxSolitonTheta u0 v0 μ1 θ10 s t; set t1 := Real.tanh (θ x)
  have ha1_deriv : HasDerivAt (fun s ↦ (ν1 + μ1 * Real.tanh (θ s)) / 2)
      ((μ1 ^ 2 / 4) * (1 - t1 ^ 2)) x := by
    have h0 : HasDerivAt (fun s ↦ Real.tanh (θ s)) ((1 - t1 ^ 2) * (μ1 / 2)) x := by
      simpa [Function.comp_def, Real.one_sub_tanh_sq, t1] using
        (Real.hasDerivAt_tanh (θ x)).comp x (gx_soliton_theta_hasPartials u0 v0 μ1 θ10 x t).1
    convert ((h0.const_mul μ1).const_add ν1).div_const 2 using 1
    ring
  have hbt : (fun s ↦ gxBtX s ((ν1 + μ1 * Real.tanh (θ s)) / 2)) =
      (fun s ↦ s - (1 / 2) * Real.log |(ν1 + 2 + μ1 * Real.tanh (θ s)) /
        (ν1 - 2 + μ1 * Real.tanh (θ s))|) := by
    ext s; rw [gxBtX_def]; congr 4; field_simp; congr 1 <;> ring
  obtain ⟨habs_lt, _⟩ := gxOneSolitonTanh_denom_neg hlo hhi hμ (θ x)
  have hderiv := gx_backlund_x_deriv (by linarith [(abs_lt.mp habs_lt).1])
    (by linarith [(abs_lt.mp habs_lt).2]) ha1_deriv
  rw [hbt] at hderiv
  rw [show 1 + ((μ1 ^ 2 / 4) * (1 - t1 ^ 2)) / (((ν1 + μ1 * t1) / 2) ^ 2 - 1) =
      2 * ν1 * (ν1 - μ1 * t1) / (4 - (ν1 + μ1 * t1) ^ 2) by
    rw [show ((ν1 + μ1 * t1) / 2) ^ 2 - 1 = -((4 - (ν1 + μ1 * t1) ^ 2) / 4) by ring]
    field_simp [show 4 - (ν1 + μ1 * t1) ^ 2 ≠ 0 by linarith]; ring_nf; rw [hμ_sq]; ring] at hderiv
  have hμt_abs : |μ1 * t1| < 1 := by
    rw [abs_mul, abs_of_pos hμ_pos]; nlinarith [abs_tanh_lt_one (θ x), abs_nonneg t1]
  have hnum_pos : 0 < 2 * ν1 * (ν1 - μ1 * t1) := by
    rcases lt_or_gt_of_ne (show ν1 ≠ 0 by intro h0; rw [h0, abs_zero] at hlo; linarith) with h | h
    · have : ν1 < -1 := by linarith [abs_of_neg h]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith [(abs_lt.mp hμt_abs).1])
    · have : 1 < ν1 := by linarith [abs_of_pos h]
      exact mul_pos (by linarith) (by linarith [(abs_lt.mp hμt_abs).2])
  exact ⟨hderiv, div_pos hnum_pos (by linarith)⟩
private lemma gxOneSolitonTanh_shift_bounded (u0 v0 θ10 : ℝ) {ν1 μ1 : ℝ}
    (hlo : 1 < |ν1|) (hhi : |ν1| < 2 / Real.sqrt 3) (hμ : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) :
    ∃ M : ℝ, ∀ x t : ℝ, |gxOneSolitonTanhX u0 v0 μ1 ν1 θ10 x t - x| ≤ M := by
  obtain ⟨_, hμ_pos, _, hsum_lt⟩ := sqrt_band_bounds hlo hhi hμ
  set δ := 2 - (|ν1| + μ1); have hδ : 0 < δ := by linarith
  refine ⟨(1 / 2) * max |Real.log (δ / 4)| |Real.log (4 / δ)|, fun x t ↦ ?_⟩
  dsimp only [gxOneSolitonTanhX, gxOneSolitonXOf]; set θ := gxSolitonTheta u0 v0 μ1 θ10 x t
  have hA_abs : |ν1 + μ1 * Real.tanh θ| ≤ |ν1| + μ1 :=
    (abs_add_le ν1 (μ1 * Real.tanh θ)).trans <| by
      simpa [abs_mul, abs_of_pos hμ_pos] using mul_le_of_le_one_right (le_of_lt hμ_pos)
        (le_of_lt (abs_tanh_lt_one θ))
  have hA := abs_le.mp hA_abs; set R := |(ν1 + 2 + μ1 * Real.tanh θ) / (ν1 - 2 + μ1 * Real.tanh θ)|
  have hR : δ / 4 ≤ R ∧ R ≤ 4 / δ := by
    dsimp [R]; rw [abs_div, abs_of_pos (by linarith), abs_of_neg (by linarith)]
    exact ⟨by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith,
      by rw [div_le_div_iff₀ (by linarith) hδ]; nlinarith⟩
  have habs_log : |Real.log R| ≤ max |Real.log (δ / 4)| |Real.log (4 / δ)| :=
    abs_le.mpr ⟨by linarith [Real.log_le_log (by positivity) hR.1,
        (abs_le.mp (le_max_left |Real.log (δ / 4)| |Real.log (4 / δ)|)).1],
      by linarith [Real.log_le_log (lt_of_lt_of_le (by positivity) hR.1) hR.2,
        (abs_le.mp (le_max_right |Real.log (δ / 4)| |Real.log (4 / δ)|)).2]⟩
  rw [show x - (1 / 2) * Real.log R - x = -((1 / 2) * Real.log R) by ring, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; gcongr
/-- Asymptotics & global bijectivity of `x ↦ x_{[1]}(x, t)` in `\eqref{s1}` on `1 < |ν₁| < 2 / √3`.
-/
theorem gxOneSolitonTanh_x_bijective (u0 v0 θ10 t : ℝ) {ν1 μ1 : ℝ}
    (hlo : 1 < |ν1|) (hhi : |ν1| < 2 / Real.sqrt 3) (hμ : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) :
    Filter.Tendsto (fun x ↦ gxOneSolitonTanhX u0 v0 μ1 ν1 θ10 x t) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x ↦ gxOneSolitonTanhX u0 v0 μ1 ν1 θ10 x t) Filter.atBot Filter.atBot ∧
      Function.Bijective (fun x ↦ gxOneSolitonTanhX u0 v0 μ1 ν1 θ10 x t) := by
  obtain ⟨M, hM⟩ := gxOneSolitonTanh_shift_bounded u0 v0 θ10 hlo hhi hμ
  have htop : Filter.Tendsto (fun x ↦ gxOneSolitonTanhX u0 v0 μ1 ν1 θ10 x t)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun x ↦ by have := (abs_le.mp (hM x t)).1; dsimp; linarith)
      (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := -M)))
  have hbot : Filter.Tendsto (fun x ↦ gxOneSolitonTanhX u0 v0 μ1 ν1 θ10 x t)
      Filter.atBot Filter.atBot :=
    Filter.tendsto_atBot_mono (fun x ↦ by have := (abs_le.mp (hM x t)).2; dsimp; linarith)
      (Filter.tendsto_id.atBot_add (tendsto_const_nhds (x := M)))
  have hmono : StrictMono (fun x ↦ gxOneSolitonTanhX u0 v0 μ1 ν1 θ10 x t) :=
    strictMono_of_deriv_pos fun x ↦
      (gxOneSolitonTanh_x_deriv_pos u0 v0 θ10 t hlo hhi hμ x).1.deriv ▸
        (gxOneSolitonTanh_x_deriv_pos u0 v0 θ10 t hlo hhi hμ x).2
  have hcont : Continuous (fun x ↦ gxOneSolitonTanhX u0 v0 μ1 ν1 θ10 x t) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (gxOneSolitonTanh_x_deriv_pos u0 v0 θ10 t hlo hhi hμ x).1.continuousAt
  refine ⟨htop, hbot, hmono.injective, fun y ↦ ?_⟩
  obtain ⟨a, ha⟩ := (Filter.tendsto_atBot.mp hbot y).exists
  obtain ⟨b, hb⟩ := (Filter.tendsto_atTop.mp htop y).exists
  by_cases hab : a ≤ b
  · exact ⟨_, (intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩).choose_spec.2⟩
  · push Not at hab; linarith [hmono hab]
/-- Counterexample refuting the literal `\mu_1 \mu_1 \tanh \theta_1` factor printed in
`v_{[1]}` of `\eqref{s1}` (`Geng-Xue-2023-1-6.tex`, line 695) under all Example 1 hypotheses. -/
theorem erratum_s1_v_factor_counterexample :
    let u0 : ℝ := 1; let v0 : ℝ := 1; let ν1 : ℝ := -11 / 10
    let μ1 : ℝ := Real.sqrt (4 - 3 * ν1 ^ 2); let lam1 : ℝ := Real.sqrt (231 / 1000)
    let θ10 : ℝ := 0; let x : ℝ := 2 / μ1; let t : ℝ := 0
    let α1 := (ν1 + μ1) / 2; let β1 := (ν1 - μ1) / 2
    let θ1 := gxSolitonTheta u0 v0 μ1 θ10 x t; let a1 := (ν1 + μ1 * Real.tanh θ1) / 2
    let a1x := (μ1 ^ 2 / 4) * (1 - Real.tanh θ1 ^ 2)
    let a1xx := -(μ1 ^ 3 / 4) * Real.tanh θ1 * (1 - Real.tanh θ1 ^ 2)
    let a1t := (μ1 ^ 2 / 4) * (u0 * v0 * (4 - μ1 ^ 2) / (μ1 ^ 2 - 1)) * (1 - Real.tanh θ1 ^ 2)
    u0 * v0 ≠ 0 ∧
      IsGXSolution Set.univ (fun _ _ ↦ u0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ v0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ u0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ v0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      lam1 ≠ 0 ∧ (1 < |ν1| ∧ |ν1| < 2 / Real.sqrt 3) ∧ 0 < μ1 ∧ μ1 ^ 2 = 4 - 3 * ν1 ^ 2 ∧
      lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2) ∧ 27 * lam1 ^ 4 * u0 ^ 2 * v0 ^ 2 - 4 < 0 ∧
      (α1 ≠ β1 ∧ α1 ≠ -α1 - β1 ∧ β1 ≠ -α1 - β1) ∧
      (α1 ^ 3 - α1 - lam1 ^ 2 * u0 * v0 = 0 ∧ β1 ^ 3 - β1 - lam1 ^ 2 * u0 * v0 = 0 ∧
        (-α1 - β1) ^ 3 - (-α1 - β1) - lam1 ^ 2 * u0 * v0 = 0) ∧
      a1 ^ 2 - 1 ≠ 0 ∧ IsGXBacklundRiccati lam1 u0 0 v0 0 u0 0 v0 a1 a1x a1xx a1t ∧
      gxBtV v0 0 u0 lam1 a1 a1x (gxDarbouxC a1) ≠
        -(v0 * ν1 * (ν1 ^ 2 - 2 + μ1 * μ1 * Real.tanh θ1) *
            Real.sqrt |(ν1 + μ1 * Real.tanh θ1) ^ 2 - 4|) /
          ((1 - ν1 ^ 2) * ((ν1 + μ1 * Real.tanh θ1) ^ 2 - 4)) := by
  intro u0 v0 ν1 μ1 lam1 θ10 x t α1 β1 θ1 a1 a1x a1xx a1t
  have hlo : 1 < |ν1| := by norm_num [ν1]
  have hhi : |ν1| < 2 / Real.sqrt 3 := by
    rw [show |ν1| = 11 / 10 by norm_num [ν1], lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hμ_rfl : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2) := rfl
  obtain ⟨hμ_sq, hμ_pos, _, hν_ne, _, h1mν⟩ := band_nu_props hlo hhi hμ_rfl
  have hlam1 : lam1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hlam2 : lam1 ^ 2 = 231 / 1000 := Real.sq_sqrt (by norm_num)
  have hdisp : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2) := by rw [hlam2]; norm_num [u0, v0, ν1]
  have h3ν : ∀ s : ℝ, s = 1 ∨ s = -1 → 3 * ν1 + s * μ1 ≠ 0 := fun s hs h ↦ by
    have hsq : μ1 ^ 2 = (3 * ν1) ^ 2 := by
      rcases hs with rfl | rfl
      · rw [show μ1 = -(3 * ν1) by linarith]; ring
      · rw [show μ1 = 3 * ν1 by linarith]
    rw [hμ_sq] at hsq; norm_num [ν1] at hsq
  have hA := ne_of_lt (gxOneSolitonTanh_denom_neg hlo hhi hμ_rfl θ1).2
  have htanh_ne : Real.tanh θ1 ≠ 0 := by
    have hθ1 : θ1 = 1 := by
      dsimp only [θ1, gxSolitonTheta, x, t, θ10]; field_simp [ne_of_gt hμ_pos]; ring
    rw [hθ1, Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (ne_of_gt (Real.sinh_pos_iff.mpr one_pos)) (ne_of_gt (Real.cosh_pos 1))
  have hbt := (prop2_yields_one_soliton_tanh hlam1 (by norm_num [u0]) (by norm_num [v0])
    h1mν hA hμ_sq hdisp).2.2
  rw [gxOneSolitonTanhV_def, gxOneSolitonVOf_def] at hbt
  refine ⟨by norm_num [u0, v0], gx_constant_is_gx_solution Set.univ u0 v0, hlam1, ⟨hlo, hhi⟩,
    hμ_pos, hμ_sq, hdisp, by rw [show lam1 ^ 4 = (lam1 ^ 2) ^ 2 by ring, hlam2]; norm_num [u0, v0],
    ⟨fun h ↦ ne_of_gt hμ_pos (by dsimp only [α1, β1] at h; linarith),
      fun h ↦ h3ν 1 (Or.inl rfl) (by dsimp only [α1, β1] at h; linarith),
      fun h ↦ h3ν (-1) (Or.inr rfl) (by dsimp only [α1, β1] at h; linarith)⟩,
    cubic_dispersion_roots_of_vieta (by dsimp only [α1, β1]; linear_combination -hμ_sq / 4)
      (by dsimp only [α1, β1]; rw [hdisp]; ring_nf; rw [hμ_sq]; ring),
    by rw [show a1 ^ 2 - 1 = ((ν1 + μ1 * Real.tanh θ1) ^ 2 - 4) / 4 by dsimp only [a1]; ring]
       exact div_ne_zero hA (by norm_num),
    (gxSoliton_tanh_riccati_analytic hlam1 (by norm_num [u0]) h1mν hμ_sq hdisp x t).2, fun heq ↦ ?_⟩
  have hmul : v0 * ν1 * Real.sqrt |(ν1 + μ1 * Real.tanh θ1) ^ 2 - 4| * μ1 * Real.tanh θ1 *
      (ν1 - μ1) / ((1 - ν1 ^ 2) * ((ν1 + μ1 * Real.tanh θ1) ^ 2 - 4)) = 0 := by
    linear_combination -(hbt.symm.trans heq)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [v0]) hν_ne)
    (ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hA)))) (ne_of_gt hμ_pos)) htanh_ne)
    (ne_of_lt (sub_neg.mpr (lt_trans (by norm_num [ν1] : ν1 < 0) hμ_pos)))
    ((div_eq_zero_iff.mp hmul).resolve_right (mul_ne_zero h1mν hA))
private lemma coth_eq_of_one_lt_abs {y : ℝ} (hy : 1 < |y|) : ∃ θ : ℝ, θ ≠ 0 ∧ Real.coth θ = y := by
  have hpos_aux : ∀ z : ℝ, 1 < z → ∃ θ : ℝ, θ ≠ 0 ∧ Real.coth θ = z := fun z hz ↦ by
    set θ := (1 / 2) * Real.log ((z + 1) / (z - 1)); have hden : 0 < z - 1 := by linarith
    have hlog := Real.log_pos ((one_lt_div hden).mpr (by linarith : z - 1 < z + 1))
    have hexp : Real.exp θ = Real.exp (-θ) * ((z + 1) / (z - 1)) := by
      rw [← Real.exp_log (div_pos (by linarith) hden),
        show Real.log ((z + 1) / (z - 1)) = 2 * θ by dsimp [θ]; ring, ← Real.exp_add]; congr 1; ring
    refine ⟨θ, ne_of_gt (by dsimp [θ]; linarith), ?_⟩
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, hexp]
    field_simp [Real.exp_ne_zero (-θ), ne_of_gt hden]; ring
  rcases lt_or_gt_of_ne (show y ≠ 0 by intro h0; rw [h0, abs_zero] at hy; linarith) with h | h
  · obtain ⟨θ, hθ, hc⟩ := hpos_aux (-y) (by linarith [abs_of_neg h])
    exact ⟨-θ, neg_ne_zero.mpr hθ, by rw [Real.coth_neg, hc, neg_neg]⟩
  · exact hpos_aux y (by rwa [abs_of_pos h] at hy)
/-- Singularity of the `coth`-type 1-soliton `\eqref{s2}` at finite `(x, t)` for every `t`. -/
theorem gxOneSolitonCoth_singular (u0 v0 θ10 t : ℝ) {ν1 μ1 : ℝ}
    (hlo : 1 < |ν1|) (hhi : |ν1| < 2 / Real.sqrt 3) (hμ : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) :
    ∃ x : ℝ, gxSolitonTheta u0 v0 μ1 θ10 x t ≠ 0 ∧
      (ν1 + μ1 * Real.coth (gxSolitonTheta u0 v0 μ1 θ10 x t)) ^ 2 - 4 = 0 := by
  obtain ⟨_, hμ_pos, _, hsum_lt⟩ := sqrt_band_bounds hlo hhi hμ
  have hν_ne : ν1 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlo; linarith
  set s : ℝ := if 0 < ν1 then -2 else 2
  have hs_sub : μ1 < |s - ν1| := by
    dsimp [s]; split_ifs with hpos
    · rw [abs_of_neg (by linarith [abs_of_pos hpos])]; linarith [abs_of_pos hpos]
    · push Not at hpos; have hneg := lt_of_le_of_ne hpos hν_ne
      rw [abs_of_pos (by linarith [abs_of_neg hneg])]; linarith [abs_of_neg hneg]
  obtain ⟨θ, hθ_ne, hcoth⟩ := coth_eq_of_one_lt_abs
    (show 1 < |(s - ν1) / μ1| by rw [abs_div, abs_of_pos hμ_pos, one_lt_div hμ_pos]; exact hs_sub)
  set x := 2 * (θ - θ10) / μ1 - u0 * v0 * (4 - μ1 ^ 2) / (μ1 ^ 2 - 1) * t
  have hθ_eq : gxSolitonTheta u0 v0 μ1 θ10 x t = θ := by
    dsimp [gxSolitonTheta, x]; field_simp [ne_of_gt hμ_pos]; ring
  refine ⟨x, by rwa [hθ_eq], ?_⟩
  rw [hθ_eq, hcoth, show ν1 + μ1 * ((s - ν1) / μ1) = s by field_simp [ne_of_gt hμ_pos]; ring]
  dsimp [s]; split_ifs <;> norm_num
/-- Spatial asymptotics `x_{[1]}(x, t) → ±∞` as `x → ±∞` for the `coth`-type 1-soliton
`\eqref{s2}` on `1 < |ν₁| < 2 / √3`. -/
theorem gxOneSolitonCoth_x_tendsto (u0 v0 θ10 t : ℝ) {ν1 μ1 : ℝ}
    (hlo : 1 < |ν1|) (hhi : |ν1| < 2 / Real.sqrt 3) (hμ : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) :
    Filter.Tendsto (fun x ↦ gxOneSolitonCothX u0 v0 μ1 ν1 θ10 x t) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x ↦ gxOneSolitonCothX u0 v0 μ1 ν1 θ10 x t) Filter.atBot Filter.atBot := by
  obtain ⟨_, hμ_pos, _, hsum_lt⟩ := sqrt_band_bounds hlo hhi hμ
  obtain ⟨hθ_top, hθ_bot⟩ := gxSolitonTheta_tendsto u0 v0 θ10 t hμ_pos
  have hlim : ∀ {l : Filter ℝ} {c : ℝ},
      Filter.Tendsto (fun x ↦ Real.coth (gxSolitonTheta u0 v0 μ1 θ10 x t)) l (nhds c) → |c| ≤ 1 →
      ∃ L : ℝ, Filter.Tendsto (fun x ↦ -(1 / 2) * Real.log
        |(ν1 + 2 + μ1 * Real.coth (gxSolitonTheta u0 v0 μ1 θ10 x t)) /
          (ν1 - 2 + μ1 * Real.coth (gxSolitonTheta u0 v0 μ1 θ10 x t))|) l (nhds L) := by
    intro l c hc hcb
    have hc_abs : |ν1 + μ1 * c| < 2 := by
      calc |ν1 + μ1 * c| ≤ |ν1| + μ1 * |c| := by
            simpa [abs_mul, abs_of_pos hμ_pos] using abs_add_le ν1 (μ1 * c)
        _ < 2 := by nlinarith
    have hden : ν1 - 2 + μ1 * c ≠ 0 := by linarith [(abs_lt.mp hc_abs).2]
    have hnum : ν1 + 2 + μ1 * c ≠ 0 := by linarith [(abs_lt.mp hc_abs).1]
    exact ⟨-(1 / 2) * Real.log |(ν1 + 2 + μ1 * c) / (ν1 - 2 + μ1 * c)|,
      ((Real.continuousAt_log (abs_ne_zero.mpr (div_ne_zero hnum hden))).tendsto.comp
        (((tendsto_const_nhds.add (hc.const_mul μ1)).div
          (tendsto_const_nhds.add (hc.const_mul μ1)) hden).abs)).const_mul (-(1 / 2))⟩
  obtain ⟨L_top, hL_top⟩ := hlim (Real.tendsto_coth_atTop.comp hθ_top) (by norm_num)
  obtain ⟨L_bot, hL_bot⟩ := hlim (Real.tendsto_coth_atBot.comp hθ_bot) (by norm_num)
  exact ⟨by simpa [gxOneSolitonCothX, gxOneSolitonXOf, sub_eq_add_neg] using
      Filter.tendsto_id.atTop_add hL_top,
    by simpa [gxOneSolitonCothX, gxOneSolitonXOf, sub_eq_add_neg] using
      Filter.tendsto_id.atBot_add hL_bot⟩

end OneSoliton

end Papers.arxiv_2301_02495
