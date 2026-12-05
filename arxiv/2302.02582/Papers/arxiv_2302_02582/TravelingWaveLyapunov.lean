module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2302_02582.Defs

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Goh–Volterra Lyapunov Asymptotics in the Traveling-Wave Wedge

This module establishes forward-time asymptotic convergence `Φ(t) → ℰ_* = (u_*, u_*, v_*, v_*)`
as `t → +∞` for trajectories of the four-dimensional traveling-wave ODE system `travWaveField`
confined to Huang's bounded wedge sector `ODE.huangWedge` (`arXiv:2302.02582v1`, §5.1).

The proof constructs a four-dimensional Goh–Volterra Lyapunov functional `gohVolterraLyapunov`
whose coupling weight `gohVolterraWeight` identically cancels the `(X - u_*)(W - v_*)` cross term
along `travWaveField`, proves a uniform lower bound inside the wedge sector `W / 2 ≤ Z ≤ m W`
uniformly as `W → 0⁺`, bounds the second derivatives `X''` and `W''`, and applies the generalized
Barbalat vanishing criterion `ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn`.

## Main declarations

* `gohVolterraWeight`, `gohVolterraWeight_def`, `gohVolterraWeight_apply`, `gohVolterraWeight_pos`:
  coupling weight `κ = (α + u_*) / (γ (α + β v_*))` canceling the prey–predator cross term.
* `gohVolterraLyapunov`, `gohVolterraLyapunov_def`, `gohVolterraLyapunov_apply`:
  four-dimensional Goh–Volterra Lyapunov functional `Ψ(X, Y, W, Z)`.
* `gohVolterraEps`, `gohVolterraEps_def`, `gohVolterraEps_apply`, `gohVolterraEps_pos`,
  `gohVolterraRate`, `gohVolterraRate_def`, `gohVolterraRate_apply`, `gohVolterraRate_pos`:
  explicit quadratic dissipation rates on the bounded wedge sector `a ≤ X ≤ u₁`, `0 < W ≤ W_max`.
* `hasDerivAt_gohVolterraLyapunov_exact`, `hasDerivAt_gohVolterraLyapunov_le`:
  exact derivative identity along `travWaveField` and negative-definite quadratic dissipation
  inequalities.
* `gohVolterraLowerBound`, `gohVolterraLowerBound_def`, `gohVolterraLowerBound_apply`,
  `le_gohVolterraLyapunov_of_bounds`:
  uniform lower bound on `gohVolterraLyapunov` inside `a ≤ X ≤ u₁`, `|Y| ≤ B`, `0 < W ≤ W_max`,
  `W / 2 ≤ Z ≤ m W`.
* `hasDerivAt_travWave_secondDeriv_bounds`, `tendsto_travWaveEquilibriumCoexist_of_wedge`:
  uniform bounds on `X''` and `W''` and full Barbalat convergence `Φ(t) → ℰ_*` as `t → +∞`.

## Source correspondence

* Source file: `main.tex` (`arXiv:2302.02582v1`), §5.1
  (`\label{TRWS}`, lines 812–862).
* System `(25)`: `hasDerivAt_gohVolterraLyapunov_exact`,
  `hasDerivAt_gohVolterraLyapunov_le`, `hasDerivAt_travWave_secondDeriv_bounds`.
* Forward-time limit `Φ(t) → ℰ_*` in Proposition 3(i) (`main.tex`, line 859):
  `le_gohVolterraLyapunov_of_bounds`, `tendsto_travWaveEquilibriumCoexist_of_wedge`.

## Formalization Notes

Proposition 3(i) (`main.tex`, line 859) states `Φ(t) → ℰ_*` for `c ≥ 2 d √M` without recording the
wedge barrier and coexistence stability conditions assumed qualitatively at the start of §5.1
(`main.tex`, line 788); `tendsto_travWaveEquilibriumCoexist_of_wedge` supplies the explicit
Goh–Volterra dissipation condition on `[a, u₁]` (see `TravelingWave.lean` and
`README.md#formalization-notes` for the
rational counterexample when `E_*` is unstable).
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### 1. Goh–Volterra Coupling Weight and Four-Dimensional Lyapunov Functional -/

section Definitions

/-- Goh–Volterra coupling constant `κ = (α + u_*) / (γ (α + β v_*))` canceling the
`(X - u_*)(W - v_*)` cross term along `travWaveField`. -/
def gohVolterraWeight (α β γ uStar vStar : ℝ) : ℝ :=
  (α + uStar) / (γ * (α + β * vStar))

/-- Function-level unfolding of `gohVolterraWeight`. -/
theorem gohVolterraWeight_def (α β γ : ℝ) :
    gohVolterraWeight α β γ = fun uStar vStar ↦ (α + uStar) / (γ * (α + β * vStar)) := by rfl

/-- Pointwise evaluation of `gohVolterraWeight`. -/
@[simp]
theorem gohVolterraWeight_apply (α β γ uStar vStar : ℝ) :
    gohVolterraWeight α β γ uStar vStar = (α + uStar) / (γ * (α + β * vStar)) := by rfl

/-- Positivity of `gohVolterraWeight` for positive `α, γ` and nonnegative `β, u_*, v_*`. -/
theorem gohVolterraWeight_pos {α β γ uStar vStar : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hu : 0 ≤ uStar) (hv : 0 ≤ vStar) :
    0 < gohVolterraWeight α β γ uStar vStar := by
  rw [gohVolterraWeight_apply]
  have h1 : 0 < α + uStar := by linarith
  have h2 : 0 ≤ β * vStar := mul_nonneg hβ hv
  have h3 : 0 < α + β * vStar := by linarith
  positivity

/-- Four-dimensional Goh–Volterra Lyapunov functional
`Ψ(X, Y, W, Z) = (X - u_* - u_* log(X / u_*) - (1 - u_* / X)(X - Y)) +`
`κ * (W - v_* - v_* log(W / v_*) - (1 - v_* / W)(W - Z))`. -/
def gohVolterraLyapunov (α β γ uStar vStar : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - uStar - uStar * Real.log (p.1 / uStar) - (1 - uStar / p.1) * (p.1 - p.2.1)) +
    gohVolterraWeight α β γ uStar vStar *
      (p.2.2.1 - vStar - vStar * Real.log (p.2.2.1 / vStar) -
        (1 - vStar / p.2.2.1) * (p.2.2.1 - p.2.2.2))

/-- Function-level unfolding of `gohVolterraLyapunov`. -/
theorem gohVolterraLyapunov_def (α β γ uStar vStar : ℝ) :
    gohVolterraLyapunov α β γ uStar vStar = fun p ↦
      (p.1 - uStar - uStar * Real.log (p.1 / uStar) - (1 - uStar / p.1) * (p.1 - p.2.1)) +
        gohVolterraWeight α β γ uStar vStar *
          (p.2.2.1 - vStar - vStar * Real.log (p.2.2.1 / vStar) -
            (1 - vStar / p.2.2.1) * (p.2.2.1 - p.2.2.2)) := by rfl

/-- Pointwise evaluation of `gohVolterraLyapunov`. -/
@[simp]
theorem gohVolterraLyapunov_apply (α β γ uStar vStar : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    gohVolterraLyapunov α β γ uStar vStar p =
      (p.1 - uStar - uStar * Real.log (p.1 / uStar) - (1 - uStar / p.1) * (p.1 - p.2.1)) +
        gohVolterraWeight α β γ uStar vStar *
          (p.2.2.1 - vStar - vStar * Real.log (p.2.2.1 / vStar) -
            (1 - vStar / p.2.2.1) * (p.2.2.1 - p.2.2.2)) := by rfl

end Definitions

/-! ### 2. Exact Derivative Identity and Quadratic Dissipation Bounds -/

section LyapunovDerivative

private lemma isInteriorEquilibrium_nullclines {σ η α β γ uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    0 < uStar ∧ 0 < vStar ∧
      σ * uStar * (1 - uStar) - η - vStar / (α + uStar + β * vStar) = 0 ∧
      γ * uStar = α + uStar + β * vStar := by
  rw [isInteriorEquilibrium_iff, temporalField_apply, Prod.mk.injEq,
    reactionF₁_apply, reactionF₂_apply] at hE
  obtain ⟨hu, hv, hF₁, hF₂⟩ := hE
  have hbw : 0 ≤ β * vStar := mul_nonneg hβ hv.le
  have hDs : 0 < α + uStar + β * vStar := by linarith
  have hDs_ne : α + uStar + β * vStar ≠ 0 := hDs.ne'
  have heq₁ : σ * uStar * (1 - uStar) - η - vStar / (α + uStar + β * vStar) = 0 := by
    have hmul : uStar * (σ * uStar * (1 - uStar) - η - vStar / (α + uStar + β * vStar)) = 0 := by
      have hcalc : uStar * (σ * uStar * (1 - uStar) - η - vStar / (α + uStar + β * vStar)) =
          (σ * uStar ^ 2 * (1 - uStar) - η * uStar) -
            uStar * vStar / (α + uStar + β * vStar) := by
        field_simp [hDs_ne]
      rw [hcalc]
      exact hF₁
    exact (mul_eq_zero.mp hmul).resolve_left hu.ne'
  have heq₂ : γ * uStar = α + uStar + β * vStar := by
    have hmul : vStar * (γ * uStar - (α + uStar + β * vStar)) = 0 := by
      have hcalc : γ * uStar * vStar / (α + uStar + β * vStar) - vStar =
          vStar * (γ * uStar - (α + uStar + β * vStar)) / (α + uStar + β * vStar) := by
        field_simp [hDs_ne]
      rw [hcalc, div_eq_zero_iff] at hF₂
      exact hF₂.resolve_right hDs_ne
    linarith [(mul_eq_zero.mp hmul).resolve_left hv.ne']
  exact ⟨hu, hv, heq₁, heq₂⟩

private lemma hasDerivAt_travWaveField_proj₁ {σ η α β γ c d : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ} {t : ℝ}
    (hΦ : HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t) :
    HasDerivAt (fun s ↦ (Φ s).1) (c ^ 2 * ((Φ t).1 - (Φ t).2.1)) t := by
  rw [travWaveField_apply] at hΦ
  exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hΦ

private lemma hasDerivAt_travWaveField_proj₂ {σ η α β γ c d : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ} {t : ℝ}
    (hΦ : HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t) :
    HasDerivAt (fun s ↦ (Φ s).2.1) (reactionF₁ σ η α β (Φ t).1 (Φ t).2.2.1) t := by
  rw [travWaveField_apply] at hΦ
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hΦ
  exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2

private lemma hasDerivAt_travWaveField_proj₃ {σ η α β γ c d : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ} {t : ℝ}
    (hΦ : HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t) :
    HasDerivAt (fun s ↦ (Φ s).2.2.1) ((c ^ 2 / d) * ((Φ t).2.2.1 - (Φ t).2.2.2)) t := by
  rw [travWaveField_apply] at hΦ
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hΦ
  have h3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h3

private lemma hasDerivAt_travWaveField_proj₄ {σ η α β γ c d : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ} {t : ℝ}
    (hΦ : HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t) :
    HasDerivAt (fun s ↦ (Φ s).2.2.2) (reactionF₂ α β γ (Φ t).1 (Φ t).2.2.1) t := by
  rw [travWaveField_apply] at hΦ
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hΦ
  have h3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h3

private lemma hasDerivAt_gohBlock {f g : ℝ → ℝ} {f' g' r t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hft : f t ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun s ↦ f s - r - r * Real.log (f s / r) - (1 - r / f s) * (f s - g s))
      (-(r / f t ^ 2) * f' * (f t - g t) + (1 - r / f t) * g') t := by
  have hdiv : HasDerivAt (fun s ↦ f s / r) (f' / r) t := hf.div_const r
  have hlog : HasDerivAt (fun s ↦ Real.log (f s / r)) ((f' / r) / (f t / r)) t :=
    hdiv.log (div_ne_zero hft hr)
  have hterm₁ : HasDerivAt (fun s ↦ f s - r - r * Real.log (f s / r))
      (f' - r * ((f' / r) / (f t / r))) t :=
    (hf.sub_const r).sub (hlog.const_mul r)
  have hinv : HasDerivAt (fun s ↦ 1 - r / f s) (0 - (0 * f t - r * f') / f t ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_const t r).div hf hft)
  have hterm₂ : HasDerivAt (fun s ↦ (1 - r / f s) * (f s - g s))
      ((0 - (0 * f t - r * f') / f t ^ 2) * (f t - g t) + (1 - r / f t) * (f' - g')) t :=
    hinv.mul (hf.sub hg)
  refine (hterm₁.sub hterm₂).congr_deriv ?_
  field_simp [hft, hr]
  ring

/-- **Exact Goh–Volterra derivative identity** along `travWaveField`. At an interior coexistence
equilibrium `(u_*, v_*)`, the weight `κ = gohVolterraWeight α β γ uStar vStar` cancels the
`(X - u_*)(W - v_*)` cross term identically, leaving four pure quadratic terms. -/
theorem hasDerivAt_gohVolterraLyapunov_exact {σ η α β γ c d uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hd : 0 < d)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ} {t : ℝ}
    (hΦ : HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t)
    (hXt : 0 < (Φ t).1) (hWt : 0 < (Φ t).2.2.1) :
    let X := (Φ t).1
    let Y := (Φ t).2.1
    let W := (Φ t).2.2.1
    let Z := (Φ t).2.2.2
    let D := α + X + β * W
    let Ds := α + uStar + β * vStar
    let κ := gohVolterraWeight α β γ uStar vStar
    HasDerivAt (fun s ↦ gohVolterraLyapunov α β γ uStar vStar (Φ s))
      (-(uStar * c ^ 2 / X ^ 2) * (X - Y) ^ 2 -
        κ * (vStar * c ^ 2 / (d * W ^ 2)) * (W - Z) ^ 2 +
        (σ * (1 - X - uStar) + vStar / (D * Ds)) * (X - uStar) ^ 2 -
        ((α + uStar) * β * uStar / ((α + β * vStar) * D * Ds)) * (W - vStar) ^ 2) t := by
  intro X Y W Z D Ds κ
  obtain ⟨hu, hv, heq₁, heq₂⟩ := isInteriorEquilibrium_nullclines hα hβ hE
  have hX := hasDerivAt_travWaveField_proj₁ hΦ
  have hY := hasDerivAt_travWaveField_proj₂ hΦ
  have hW := hasDerivAt_travWaveField_proj₃ hΦ
  have hZ := hasDerivAt_travWaveField_proj₄ hΦ
  have hblk₁ := hasDerivAt_gohBlock hX hY hXt.ne' hu.ne'
  have hblk₂ := (hasDerivAt_gohBlock hW hZ hWt.ne' hv.ne').const_mul κ
  have hsum := hblk₁.add hblk₂
  have heq_comb :
      (fun s ↦ gohVolterraLyapunov α β γ uStar vStar (Φ s)) =
        fun s ↦
          ((Φ s).1 - uStar - uStar * Real.log ((Φ s).1 / uStar) -
            (1 - uStar / (Φ s).1) * ((Φ s).1 - (Φ s).2.1)) +
          κ * ((Φ s).2.2.1 - vStar - vStar * Real.log ((Φ s).2.2.1 / vStar) -
            (1 - vStar / (Φ s).2.2.1) * ((Φ s).2.2.1 - (Φ s).2.2.2)) := by
    funext s
    rw [gohVolterraLyapunov_apply]
  rw [heq_comb]
  refine hsum.congr_deriv ?_
  have hbw : 0 ≤ β * W := mul_nonneg hβ hWt.le
  have hbv : 0 ≤ β * vStar := mul_nonneg hβ hv.le
  have hD_pos : 0 < α + X + β * W := by linarith
  have hDs_pos : 0 < α + uStar + β * vStar := by linarith
  have hDen_pos : 0 < α + β * vStar := by linarith
  have hXne : X ≠ 0 := hXt.ne'
  have hWne : W ≠ 0 := hWt.ne'
  have hDne : α + X + β * W ≠ 0 := hD_pos.ne'
  have hDsne : α + uStar + β * vStar ≠ 0 := hDs_pos.ne'
  have hDenne : α + β * vStar ≠ 0 := hDen_pos.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hd0 : d ≠ 0 := hd.ne'
  have hη : η = σ * uStar * (1 - uStar) - vStar / (α + uStar + β * vStar) := by linarith
  have hblk₁_eq :
      -(uStar / X ^ 2) * (c ^ 2 * (X - Y)) * (X - Y) +
        (1 - uStar / X) * reactionF₁ σ η α β X W =
      -(uStar * c ^ 2 / X ^ 2) * (X - Y) ^ 2 +
        (σ * (1 - X - uStar) + vStar / (D * Ds)) * (X - uStar) ^ 2 -
        (α + uStar) / (D * Ds) * (X - uStar) * (W - vStar) := by
    dsimp only [D, Ds]
    rw [reactionF₁_apply, hη]
    field_simp [hXne, hDne, hDsne]
    ring
  have hblk₂_eq :
      κ * (-(vStar / W ^ 2) * (c ^ 2 / d * (W - Z)) * (W - Z) +
        (1 - vStar / W) * reactionF₂ α β γ X W) =
      -(κ * (vStar * c ^ 2 / (d * W ^ 2)) * (W - Z) ^ 2) +
        (α + uStar) / (D * Ds) * (X - uStar) * (W - vStar) -
        ((α + uStar) * β * uStar / ((α + β * vStar) * D * Ds)) * (W - vStar) ^ 2 := by
    dsimp only [κ, D, Ds]
    rw [reactionF₂_apply, gohVolterraWeight_apply]
    have hfrac : γ * X / (α + X + β * W) - 1 =
        (γ * (α + β * vStar) * (X - uStar) - γ * β * uStar * (W - vStar)) /
          ((α + X + β * W) * (α + uStar + β * vStar)) := by
      calc γ * X / (α + X + β * W) - 1
        = (γ * X * (α + uStar + β * vStar) - (α + X + β * W) * (α + uStar + β * vStar)) /
            ((α + X + β * W) * (α + uStar + β * vStar)) := by
            field_simp [hDne, hDsne]
      _ = (γ * X * (α + uStar + β * vStar) - (α + X + β * W) * (γ * uStar)) /
            ((α + X + β * W) * (α + uStar + β * vStar)) := by rw [← heq₂]
      _ = (γ * (α + β * vStar) * (X - uStar) - γ * β * uStar * (W - vStar)) /
            ((α + X + β * W) * (α + uStar + β * vStar)) := by ring
    have hfactor : (1 - vStar / W) * (γ * X * W / (α + X + β * W) - W) =
        (W - vStar) * (γ * X / (α + X + β * W) - 1) := by
      field_simp [hWne, hDne]
    rw [hfactor, hfrac]
    field_simp [hWne, hDne, hDsne, hDenne, hγ0, hd0]
    ring
  calc -(uStar / X ^ 2) * (c ^ 2 * (X - Y)) * (X - Y) +
        (1 - uStar / X) * reactionF₁ σ η α β X W +
        κ * (-(vStar / W ^ 2) * (c ^ 2 / d * (W - Z)) * (W - Z) +
          (1 - vStar / W) * reactionF₂ α β γ X W)
      = (-(uStar * c ^ 2 / X ^ 2) * (X - Y) ^ 2 +
          (σ * (1 - X - uStar) + vStar / (D * Ds)) * (X - uStar) ^ 2 -
          (α + uStar) / (D * Ds) * (X - uStar) * (W - vStar)) +
        (-(κ * (vStar * c ^ 2 / (d * W ^ 2)) * (W - Z) ^ 2) +
          (α + uStar) / (D * Ds) * (X - uStar) * (W - vStar) -
          ((α + uStar) * β * uStar / ((α + β * vStar) * D * Ds)) * (W - vStar) ^ 2) := by
            rw [hblk₁_eq, hblk₂_eq]
    _ = _ := by ring

/-- Quadratic dissipation rate `ε₀` for `(X - u_*)² + (W - v_*)²` inside the wedge sector
`a ≤ X ≤ u₁`, `0 < W ≤ W_max`. -/
def gohVolterraEps (σ α β γ a u₁ uStar vStar Wmax : ℝ) : ℝ :=
  min (-(σ * (1 - a - uStar) + vStar / ((α + a) * γ * uStar)))
    ((α + uStar) * β / ((α + β * vStar) * γ * (α + u₁ + β * Wmax)))

/-- Function-level unfolding of `gohVolterraEps`. -/
theorem gohVolterraEps_def (σ α β γ a u₁ uStar vStar : ℝ) :
    gohVolterraEps σ α β γ a u₁ uStar vStar = fun Wmax ↦
      min (-(σ * (1 - a - uStar) + vStar / ((α + a) * γ * uStar)))
        ((α + uStar) * β / ((α + β * vStar) * γ * (α + u₁ + β * Wmax))) := by rfl

/-- Pointwise evaluation of `gohVolterraEps`. -/
@[simp]
theorem gohVolterraEps_apply (σ α β γ a u₁ uStar vStar Wmax : ℝ) :
    gohVolterraEps σ α β γ a u₁ uStar vStar Wmax =
      min (-(σ * (1 - a - uStar) + vStar / ((α + a) * γ * uStar)))
        ((α + uStar) * β / ((α + β * vStar) * γ * (α + u₁ + β * Wmax))) := by rfl

/-- Strict positivity of `gohVolterraEps` under the wedge dissipation and positivity hypotheses. -/
theorem gohVolterraEps_pos {σ α β γ a u₁ uStar vStar Wmax : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ha : 0 < a) (hau : a < u₁)
    (hu : 0 < uStar) (hv : 0 < vStar) (hWmax : 0 ≤ Wmax)
    (hstab : σ * (1 - a - uStar) + vStar / ((α + a) * γ * uStar) < 0) :
    0 < gohVolterraEps σ α β γ a u₁ uStar vStar Wmax := by
  rw [gohVolterraEps_apply]
  have hu₁ : 0 < u₁ := ha.trans hau
  refine lt_min (neg_pos.mpr hstab) ?_
  positivity

/-- Joint quadratic dissipation rate `η₀` controlling all four squared error terms
`(X - u_*)² + (W - v_*)² + (X - Y)² + (W - Z)²` on `a ≤ X ≤ u₁`, `0 < W ≤ W_max`. -/
def gohVolterraRate (σ α β γ c d a u₁ uStar vStar Wmax : ℝ) : ℝ :=
  min (gohVolterraEps σ α β γ a u₁ uStar vStar Wmax)
    (min (uStar * c ^ 2 / u₁ ^ 2)
      (gohVolterraWeight α β γ uStar vStar * (vStar * c ^ 2 / (d * Wmax ^ 2))))

/-- Function-level unfolding of `gohVolterraRate`. -/
theorem gohVolterraRate_def (σ α β γ c d a u₁ uStar vStar : ℝ) :
    gohVolterraRate σ α β γ c d a u₁ uStar vStar = fun Wmax ↦
      min (gohVolterraEps σ α β γ a u₁ uStar vStar Wmax)
        (min (uStar * c ^ 2 / u₁ ^ 2)
          (gohVolterraWeight α β γ uStar vStar * (vStar * c ^ 2 / (d * Wmax ^ 2)))) := by rfl

/-- Pointwise evaluation of `gohVolterraRate`. -/
@[simp]
theorem gohVolterraRate_apply (σ α β γ c d a u₁ uStar vStar Wmax : ℝ) :
    gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax =
      min (gohVolterraEps σ α β γ a u₁ uStar vStar Wmax)
        (min (uStar * c ^ 2 / u₁ ^ 2)
          (gohVolterraWeight α β γ uStar vStar * (vStar * c ^ 2 / (d * Wmax ^ 2)))) := by rfl

/-- Strict positivity of `gohVolterraRate`. -/
theorem gohVolterraRate_pos {σ α β γ c d a u₁ uStar vStar Wmax : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c) (hd : 0 < d)
    (ha : 0 < a) (hau : a < u₁) (hu : 0 < uStar) (hv : 0 < vStar) (hWmax : 0 < Wmax)
    (hstab : σ * (1 - a - uStar) + vStar / ((α + a) * γ * uStar) < 0) :
    0 < gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax := by
  rw [gohVolterraRate_apply]
  have hu₁ : 0 < u₁ := ha.trans hau
  have hε := gohVolterraEps_pos hα hβ hγ ha hau hu hv hWmax.le hstab
  have hκ := gohVolterraWeight_pos hα hβ.le hγ hu.le hv.le
  exact lt_min hε (lt_min (by positivity) (by positivity))

/-- **Quadratic Lyapunov dissipation bounds** along `travWaveField`: inside `a ≤ X ≤ u₁`,
`0 < W ≤ W_max`, the derivative of `gohVolterraLyapunov` along `Φ` is bounded above by both
`-ε₀ ((X - u_*)² + (W - v_*)²)` and `-η₀ ((X - u_*)² + (W - v_*)² + (X - Y)² + (W - Z)²)`. -/
theorem hasDerivAt_gohVolterraLyapunov_le {σ η α β γ c d a u₁ uStar vStar Wmax : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hd : 0 < d) (ha : 0 < a)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ} {t : ℝ}
    (hΦ : HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t)
    (hXa : a ≤ (Φ t).1) (hXu : (Φ t).1 ≤ u₁) (hWpos : 0 < (Φ t).2.2.1)
    (hWmax : (Φ t).2.2.1 ≤ Wmax) :
    ∃ ψ' : ℝ, HasDerivAt (fun s ↦ gohVolterraLyapunov α β γ uStar vStar (Φ s)) ψ' t ∧
      ψ' ≤ -(gohVolterraEps σ α β γ a u₁ uStar vStar Wmax *
        (((Φ t).1 - uStar) ^ 2 + ((Φ t).2.2.1 - vStar) ^ 2)) ∧
      ψ' ≤ -(gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax *
        (((Φ t).1 - uStar) ^ 2 + ((Φ t).2.2.1 - vStar) ^ 2 +
          ((Φ t).1 - (Φ t).2.1) ^ 2 + ((Φ t).2.2.1 - (Φ t).2.2.2) ^ 2)) := by
  obtain ⟨hu, hv, _, heq₂⟩ := isInteriorEquilibrium_nullclines hα hβ.le hE
  have hXpos : 0 < (Φ t).1 := ha.trans_le hXa
  have hWmax_pos : 0 < Wmax := hWpos.trans_le hWmax
  have hu₁_pos : 0 < u₁ := hXpos.trans_le hXu
  have hexact := hasDerivAt_gohVolterraLyapunov_exact hα hβ.le hγ hd hE hΦ hXpos hWpos
  have hD_ge : (α + a) * (γ * uStar) ≤
      (α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar) := by
    rw [← heq₂]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [hXa, hWpos, hβ]) (mul_pos hγ hu).le
  have hv_le : vStar / ((α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar)) ≤
      vStar / ((α + a) * γ * uStar) := by
    rw [mul_assoc (α + a) γ uStar]
    exact div_le_div_of_nonneg_left hv.le (by positivity) hD_ge
  have hσ_le : σ * (1 - (Φ t).1 - uStar) ≤ σ * (1 - a - uStar) := by nlinarith [hσ, hXa]
  have hD_le : α + (Φ t).1 + β * (Φ t).2.2.1 ≤ α + u₁ + β * Wmax := by
    nlinarith [hXu, hWmax, hβ]
  have hW_eq : (α + uStar) * β * uStar /
        ((α + β * vStar) * (α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar)) =
      (α + uStar) * β / ((α + β * vStar) * γ * (α + (Φ t).1 + β * (Φ t).2.2.1)) := by
    rw [← heq₂]
    have hne₁ : α + β * vStar ≠ 0 := by positivity
    have hne₂ : α + (Φ t).1 + β * (Φ t).2.2.1 ≠ 0 := by positivity
    have hne₃ : γ ≠ 0 := hγ.ne'
    have hne₄ : uStar ≠ 0 := hu.ne'
    field_simp [hne₁, hne₂, hne₃, hne₄]
  have hW_ge : (α + uStar) * β / ((α + β * vStar) * γ * (α + u₁ + β * Wmax)) ≤
      (α + uStar) * β * uStar /
        ((α + β * vStar) * (α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar)) := by
    rw [hW_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hD_le (by positivity))
  have hκ_nn : 0 ≤ gohVolterraWeight α β γ uStar vStar :=
    (gohVolterraWeight_pos hα hβ.le hγ hu.le hv.le).le
  refine ⟨_, hexact, ?_, ?_⟩
  · have hcoeffX : σ * (1 - (Φ t).1 - uStar) +
          vStar / ((α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar)) ≤
        -gohVolterraEps σ α β γ a u₁ uStar vStar Wmax := by
      rw [gohVolterraEps_apply]
      linarith [min_le_left (-(σ * (1 - a - uStar) + vStar / ((α + a) * γ * uStar)))
        ((α + uStar) * β / ((α + β * vStar) * γ * (α + u₁ + β * Wmax)))]
    have hcoeffW : gohVolterraEps σ α β γ a u₁ uStar vStar Wmax ≤
        (α + uStar) * β * uStar /
          ((α + β * vStar) * (α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar)) := by
      rw [gohVolterraEps_apply]
      exact (min_le_right _ _).trans hW_ge
    have ht₁ : -(uStar * c ^ 2 / (Φ t).1 ^ 2) * ((Φ t).1 - (Φ t).2.1) ^ 2 ≤ 0 := by
      rw [neg_mul]; exact neg_nonpos.mpr (by positivity)
    have ht₂ : -(gohVolterraWeight α β γ uStar vStar *
        (vStar * c ^ 2 / (d * (Φ t).2.2.1 ^ 2)) * ((Φ t).2.2.1 - (Φ t).2.2.2) ^ 2) ≤ 0 :=
      neg_nonpos.mpr (by positivity)
    have ht₃ : (σ * (1 - (Φ t).1 - uStar) +
          vStar / ((α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar))) *
          ((Φ t).1 - uStar) ^ 2 ≤
        -(gohVolterraEps σ α β γ a u₁ uStar vStar Wmax * ((Φ t).1 - uStar) ^ 2) := by
      linarith [mul_le_mul_of_nonneg_right hcoeffX (sq_nonneg ((Φ t).1 - uStar))]
    have ht₄ : -((α + uStar) * β * uStar /
          ((α + β * vStar) * (α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar)) *
          ((Φ t).2.2.1 - vStar) ^ 2) ≤
        -(gohVolterraEps σ α β γ a u₁ uStar vStar Wmax * ((Φ t).2.2.1 - vStar) ^ 2) := by
      linarith [mul_le_mul_of_nonneg_right hcoeffW (sq_nonneg ((Φ t).2.2.1 - vStar))]
    linarith
  · have hrate_le_eps : gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax ≤
        gohVolterraEps σ α β γ a u₁ uStar vStar Wmax := by
      rw [gohVolterraRate_apply]; exact min_le_left _ _
    have hrate_le_d₁ : gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax ≤
        uStar * c ^ 2 / u₁ ^ 2 := by
      rw [gohVolterraRate_apply]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hrate_le_d₂ : gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax ≤
        gohVolterraWeight α β γ uStar vStar * (vStar * c ^ 2 / (d * Wmax ^ 2)) := by
      rw [gohVolterraRate_apply]; exact (min_le_right _ _).trans (min_le_right _ _)
    have hd₁_ge : uStar * c ^ 2 / u₁ ^ 2 ≤ uStar * c ^ 2 / (Φ t).1 ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hXpos)
        (sq_le_sq' (by linarith [hXpos, hXu]) hXu)
    have hd₂_ge : gohVolterraWeight α β γ uStar vStar * (vStar * c ^ 2 / (d * Wmax ^ 2)) ≤
        gohVolterraWeight α β γ uStar vStar * (vStar * c ^ 2 / (d * (Φ t).2.2.1 ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hκ_nn
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hd (sq_pos_of_pos hWpos))
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hWpos, hWmax]) hWmax) hd.le)
    have hcoeffX : σ * (1 - (Φ t).1 - uStar) +
          vStar / ((α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar)) ≤
        -gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax := by
      rw [gohVolterraEps_apply] at hrate_le_eps
      linarith [min_le_left (-(σ * (1 - a - uStar) + vStar / ((α + a) * γ * uStar)))
        ((α + uStar) * β / ((α + β * vStar) * γ * (α + u₁ + β * Wmax)))]
    have hcoeffW : gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax ≤
        (α + uStar) * β * uStar /
          ((α + β * vStar) * (α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar)) := by
      refine hrate_le_eps.trans ?_
      rw [gohVolterraEps_apply]
      exact (min_le_right _ _).trans hW_ge
    have ht₁ : -(uStar * c ^ 2 / (Φ t).1 ^ 2) * ((Φ t).1 - (Φ t).2.1) ^ 2 ≤
        -(gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax *
          ((Φ t).1 - (Φ t).2.1) ^ 2) := by
      have h := mul_le_mul_of_nonneg_right (hrate_le_d₁.trans hd₁_ge)
        (sq_nonneg ((Φ t).1 - (Φ t).2.1))
      linarith
    have ht₂ : -(gohVolterraWeight α β γ uStar vStar *
          (vStar * c ^ 2 / (d * (Φ t).2.2.1 ^ 2)) * ((Φ t).2.2.1 - (Φ t).2.2.2) ^ 2) ≤
        -(gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax *
          ((Φ t).2.2.1 - (Φ t).2.2.2) ^ 2) := by
      have h := mul_le_mul_of_nonneg_right (hrate_le_d₂.trans hd₂_ge)
        (sq_nonneg ((Φ t).2.2.1 - (Φ t).2.2.2))
      linarith
    have ht₃ : (σ * (1 - (Φ t).1 - uStar) +
          vStar / ((α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar))) *
          ((Φ t).1 - uStar) ^ 2 ≤
        -(gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax *
          ((Φ t).1 - uStar) ^ 2) := by
      linarith [mul_le_mul_of_nonneg_right hcoeffX (sq_nonneg ((Φ t).1 - uStar))]
    have ht₄ : -((α + uStar) * β * uStar /
          ((α + β * vStar) * (α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar)) *
          ((Φ t).2.2.1 - vStar) ^ 2) ≤
        -(gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax *
          ((Φ t).2.2.1 - vStar) ^ 2) := by
      linarith [mul_le_mul_of_nonneg_right hcoeffW (sq_nonneg ((Φ t).2.2.1 - vStar))]
    linarith

end LyapunovDerivative

/-! ### 3. Uniform Lower Bound on the Goh–Volterra Functional Inside the Wedge -/

section LowerBound

private lemma sub_mul_log_div_nonneg {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    0 ≤ x - r - r * Real.log (x / r) := by
  have hlog : Real.log (x / r) ≤ x / r - 1 := Real.log_le_sub_one_of_pos (div_pos hx hr)
  have hmul := mul_le_mul_of_nonneg_left hlog hr.le
  rw [mul_sub, mul_div_cancel₀ _ hr.ne', mul_one] at hmul
  linarith

/-- Explicit uniform lower bound for `gohVolterraLyapunov` on the bounded wedge sector
`a ≤ X ≤ u₁`, `|Y| ≤ B`, `0 < W ≤ W_max`, `W / 2 ≤ Z ≤ m * W`. -/
def gohVolterraLowerBound (α β γ a u₁ uStar vStar Wmax m B : ℝ) : ℝ :=
  -((1 + uStar / a) * (u₁ + B) +
    gohVolterraWeight α β γ uStar vStar * (Wmax + vStar) * max (1 / 2) (m - 1))

/-- Function-level unfolding of `gohVolterraLowerBound`. -/
theorem gohVolterraLowerBound_def (α β γ a u₁ uStar vStar Wmax m : ℝ) :
    gohVolterraLowerBound α β γ a u₁ uStar vStar Wmax m = fun B ↦
      -((1 + uStar / a) * (u₁ + B) +
        gohVolterraWeight α β γ uStar vStar * (Wmax + vStar) * max (1 / 2) (m - 1)) := by rfl

/-- Pointwise evaluation of `gohVolterraLowerBound`. -/
@[simp]
theorem gohVolterraLowerBound_apply (α β γ a u₁ uStar vStar Wmax m B : ℝ) :
    gohVolterraLowerBound α β γ a u₁ uStar vStar Wmax m B =
      -((1 + uStar / a) * (u₁ + B) +
        gohVolterraWeight α β γ uStar vStar * (Wmax + vStar) * max (1 / 2) (m - 1)) := by rfl

/-- **Uniform lower bound** on `gohVolterraLyapunov α β γ uStar vStar p` for `p = (X, Y, W, Z)`
satisfying `a ≤ X ≤ u₁`, `|Y| ≤ B`, `0 < W ≤ W_max`, and `W / 2 ≤ Z ≤ m * W`. Crucially,
`|(1 - v_* / W)(W - Z)| ≤ (W_max + v_*) * max (1 / 2) (m - 1)` remains bounded as `W → 0⁺`. -/
theorem le_gohVolterraLyapunov_of_bounds {α β γ a u₁ uStar vStar Wmax m B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ) (ha : 0 < a) (hu : 0 < uStar) (hv : 0 < vStar)
    {p : ℝ × ℝ × ℝ × ℝ}
    (hXa : a ≤ p.1) (hXu : p.1 ≤ u₁) (hY : |p.2.1| ≤ B)
    (hWpos : 0 < p.2.2.1) (hWmax : p.2.2.1 ≤ Wmax)
    (hZlo : p.2.2.1 / 2 ≤ p.2.2.2) (hZhi : p.2.2.2 ≤ m * p.2.2.1) :
    gohVolterraLowerBound α β γ a u₁ uStar vStar Wmax m B ≤
      gohVolterraLyapunov α β γ uStar vStar p := by
  have hXpos : 0 < p.1 := ha.trans_le hXa
  have hlog₁ : 0 ≤ p.1 - uStar - uStar * Real.log (p.1 / uStar) :=
    sub_mul_log_div_nonneg hXpos hu
  have hlog₂ : 0 ≤ p.2.2.1 - vStar - vStar * Real.log (p.2.2.1 / vStar) :=
    sub_mul_log_div_nonneg hWpos hv
  have hfac₁ : |1 - uStar / p.1| ≤ 1 + uStar / a := by
    calc |1 - uStar / p.1| ≤ |1| + |uStar / p.1| := abs_sub _ _
      _ = 1 + uStar / p.1 := by rw [abs_one, abs_of_pos (div_pos hu hXpos)]
      _ ≤ 1 + uStar / a := add_le_add le_rfl (div_le_div_of_nonneg_left hu.le ha hXa)
  have hdiff₁ : |p.1 - p.2.1| ≤ u₁ + B := by
    calc |p.1 - p.2.1| ≤ |p.1| + |p.2.1| := abs_sub _ _
      _ = p.1 + |p.2.1| := by rw [abs_of_pos hXpos]
      _ ≤ u₁ + B := add_le_add hXu hY
  have hbd₁ : (1 - uStar / p.1) * (p.1 - p.2.1) ≤ (1 + uStar / a) * (u₁ + B) := by
    calc (1 - uStar / p.1) * (p.1 - p.2.1)
        ≤ |(1 - uStar / p.1) * (p.1 - p.2.1)| := le_abs_self _
      _ = |1 - uStar / p.1| * |p.1 - p.2.1| := abs_mul _ _
      _ ≤ (1 + uStar / a) * (u₁ + B) :=
          mul_le_mul hfac₁ hdiff₁ (abs_nonneg _) (by positivity)
  have hdiffW_abs : |p.2.2.1 - p.2.2.2| ≤ max (1 / 2) (m - 1) * p.2.2.1 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · calc -(max (1 / 2) (m - 1) * p.2.2.1)
          ≤ -((m - 1) * p.2.2.1) :=
              neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) hWpos.le)
        _ ≤ p.2.2.1 - p.2.2.2 := by linarith
    · calc p.2.2.1 - p.2.2.2
          ≤ (1 / 2) * p.2.2.1 := by linarith
        _ ≤ max (1 / 2) (m - 1) * p.2.2.1 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hWpos.le
  have hbd₂ : (1 - vStar / p.2.2.1) * (p.2.2.1 - p.2.2.2) ≤
      (Wmax + vStar) * max (1 / 2) (m - 1) := by
    have hWne : p.2.2.1 ≠ 0 := hWpos.ne'
    have hmul_eq : |(1 - vStar / p.2.2.1) * (p.2.2.1 - p.2.2.2)| =
        |p.2.2.1 - vStar| * |p.2.2.1 - p.2.2.2| / p.2.2.1 := by
      rw [abs_mul, show |1 - vStar / p.2.2.1| = |p.2.2.1 - vStar| / p.2.2.1 by
        rw [show 1 - vStar / p.2.2.1 = (p.2.2.1 - vStar) / p.2.2.1 by field_simp [hWne],
          abs_div, abs_of_pos hWpos]]
      ring
    have hWv : |p.2.2.1 - vStar| ≤ Wmax + vStar := by
      calc |p.2.2.1 - vStar| ≤ |p.2.2.1| + |vStar| := abs_sub _ _
        _ = p.2.2.1 + vStar := by rw [abs_of_pos hWpos, abs_of_pos hv]
        _ ≤ Wmax + vStar := add_le_add hWmax le_rfl
    calc (1 - vStar / p.2.2.1) * (p.2.2.1 - p.2.2.2)
        ≤ |(1 - vStar / p.2.2.1) * (p.2.2.1 - p.2.2.2)| := le_abs_self _
      _ = |p.2.2.1 - vStar| * |p.2.2.1 - p.2.2.2| / p.2.2.1 := hmul_eq
      _ ≤ (Wmax + vStar) * (max (1 / 2) (m - 1) * p.2.2.1) / p.2.2.1 :=
          div_le_div_of_nonneg_right (mul_le_mul hWv hdiffW_abs (abs_nonneg _)
            (by linarith [hWpos, hWmax, hv])) hWpos.le
      _ = (Wmax + vStar) * max (1 / 2) (m - 1) := by field_simp [hWne]
  have hκ_pos : 0 < gohVolterraWeight α β γ uStar vStar :=
    gohVolterraWeight_pos hα hβ hγ hu.le hv.le
  rw [gohVolterraLowerBound_apply, gohVolterraLyapunov_apply]
  nlinarith

end LowerBound

/-! ### 4. Second-Derivative Bounds and Barbalat Convergence to Coexistence -/

section BarbalatConvergence

/-- Uniform bounds on the second derivatives `X'' = c² (X' - Y')` and `W'' = (c² / d)(W' - Z')`
for any forward solution of `travWaveField` inside the bounded wedge sector. -/
theorem hasDerivAt_travWave_secondDeriv_bounds {σ η α β γ c d a u₁ Wmax m B : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hc : 0 < c) (hd : 0 < d) (ha : 0 < a) (hau : a < u₁) (hWmax : 0 < Wmax) (hB : 0 ≤ B)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t ≥ 0, HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t)
    (hbound : ∀ t ≥ 0, a ≤ (Φ t).1 ∧ (Φ t).1 ≤ u₁ ∧ |(Φ t).2.1| ≤ B ∧
      0 < (Φ t).2.2.1 ∧ (Φ t).2.2.1 ≤ Wmax ∧ (Φ t).2.2.1 / 2 ≤ (Φ t).2.2.2 ∧
      (Φ t).2.2.2 ≤ m * (Φ t).2.2.1) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ t ≥ 0,
        HasDerivAt (fun s ↦ c ^ 2 * ((Φ s).1 - (Φ s).2.1))
          (c ^ 2 * (c ^ 2 * ((Φ t).1 - (Φ t).2.1) -
            reactionF₁ σ η α β (Φ t).1 (Φ t).2.2.1)) t ∧
        |c ^ 2 * (c ^ 2 * ((Φ t).1 - (Φ t).2.1) -
            reactionF₁ σ η α β (Φ t).1 (Φ t).2.2.1)| ≤ M₁ ∧
        HasDerivAt (fun s ↦ (c ^ 2 / d) * ((Φ s).2.2.1 - (Φ s).2.2.2))
          ((c ^ 2 / d) * ((c ^ 2 / d) * ((Φ t).2.2.1 - (Φ t).2.2.2) -
            reactionF₂ α β γ (Φ t).1 (Φ t).2.2.1)) t ∧
        |(c ^ 2 / d) * ((c ^ 2 / d) * ((Φ t).2.2.1 - (Φ t).2.2.2) -
            reactionF₂ α β γ (Φ t).1 (Φ t).2.2.1)| ≤ M₂ := by
  have hu₁ : 0 < u₁ := ha.trans hau
  let MF₁ : ℝ := σ * u₁ ^ 2 * (1 + u₁) + η * u₁ + u₁ * Wmax / α
  let MF₂ : ℝ := γ * u₁ * Wmax / α + Wmax
  let M₁ : ℝ := c ^ 2 * (c ^ 2 * (u₁ + B) + MF₁)
  let M₂ : ℝ := (c ^ 2 / d) * ((c ^ 2 / d) * (max (1 / 2) (m - 1) * Wmax) + MF₂)
  have hM₁ : 0 ≤ M₁ := by positivity
  have hM₂ : 0 ≤ M₂ := by
    have hm1 : 0 ≤ max (1 / 2 : ℝ) (m - 1) := le_max_of_le_left (by norm_num)
    positivity
  refine ⟨M₁, M₂, hM₁, hM₂, fun t ht ↦ ?_⟩
  obtain ⟨hXa, hXu, hY, hWpos, hWle, hZlo, hZhi⟩ := hbound t ht
  have hXpos : 0 < (Φ t).1 := ha.trans_le hXa
  have hX := hasDerivAt_travWaveField_proj₁ (hΦ t ht)
  have hY' := hasDerivAt_travWaveField_proj₂ (hΦ t ht)
  have hW := hasDerivAt_travWaveField_proj₃ (hΦ t ht)
  have hZ := hasDerivAt_travWaveField_proj₄ (hΦ t ht)
  have hbw : 0 ≤ β * (Φ t).2.2.1 := mul_nonneg hβ hWpos.le
  have hden : α ≤ α + (Φ t).1 + β * (Φ t).2.2.1 := by linarith
  have hF₁_bd : |reactionF₁ σ η α β (Φ t).1 (Φ t).2.2.1| ≤ MF₁ := by
    rw [reactionF₁_apply]
    have h1 : |σ * (Φ t).1 ^ 2 * (1 - (Φ t).1)| ≤ σ * u₁ ^ 2 * (1 + u₁) := by
      rw [abs_mul, abs_mul, abs_of_pos hσ, abs_of_pos (sq_pos_of_pos hXpos)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith) hXu) hσ.le) ?_ (abs_nonneg _) (by positivity)
      calc |1 - (Φ t).1| ≤ |1| + |(Φ t).1| := abs_sub _ _
        _ = 1 + (Φ t).1 := by rw [abs_one, abs_of_pos hXpos]
        _ ≤ 1 + u₁ := add_le_add le_rfl hXu
    have h2 : |η * (Φ t).1| ≤ η * u₁ := by
      rw [abs_mul, abs_of_pos hη, abs_of_pos hXpos]
      exact mul_le_mul_of_nonneg_left hXu hη.le
    have h3 : |(Φ t).1 * (Φ t).2.2.1 / (α + (Φ t).1 + β * (Φ t).2.2.1)| ≤ u₁ * Wmax / α := by
      rw [abs_of_pos (div_pos (mul_pos hXpos hWpos) (hα.trans_le hden))]
      exact div_le_div₀ (by positivity) (mul_le_mul hXu hWle hWpos.le hu₁.le) hα hden
    calc |(σ * (Φ t).1 ^ 2 * (1 - (Φ t).1) - η * (Φ t).1) -
            (Φ t).1 * (Φ t).2.2.1 / (α + (Φ t).1 + β * (Φ t).2.2.1)|
        ≤ |σ * (Φ t).1 ^ 2 * (1 - (Φ t).1) - η * (Φ t).1| +
            |(Φ t).1 * (Φ t).2.2.1 / (α + (Φ t).1 + β * (Φ t).2.2.1)| := abs_sub _ _
      _ ≤ (|σ * (Φ t).1 ^ 2 * (1 - (Φ t).1)| + |η * (Φ t).1|) +
            u₁ * Wmax / α := add_le_add (abs_sub _ _) h3
      _ ≤ MF₁ := by dsimp only [MF₁]; linarith
  have hF₂_bd : |reactionF₂ α β γ (Φ t).1 (Φ t).2.2.1| ≤ MF₂ := by
    rw [reactionF₂_apply]
    have h1 : |γ * (Φ t).1 * (Φ t).2.2.1 / (α + (Φ t).1 + β * (Φ t).2.2.1)| ≤
        γ * u₁ * Wmax / α := by
      rw [abs_of_pos (div_pos (mul_pos (mul_pos hγ hXpos) hWpos) (hα.trans_le hden))]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hXu hγ.le) hWle hWpos.le (by positivity))
        hα hden
    have h2 : |(Φ t).2.2.1| ≤ Wmax := by rw [abs_of_pos hWpos]; exact hWle
    calc |γ * (Φ t).1 * (Φ t).2.2.1 / (α + (Φ t).1 + β * (Φ t).2.2.1) - (Φ t).2.2.1|
        ≤ |γ * (Φ t).1 * (Φ t).2.2.1 / (α + (Φ t).1 + β * (Φ t).2.2.1)| + |(Φ t).2.2.1| :=
          abs_sub _ _
      _ ≤ MF₂ := by dsimp only [MF₂]; linarith
  have hXY_bd : |(Φ t).1 - (Φ t).2.1| ≤ u₁ + B := by
    calc |(Φ t).1 - (Φ t).2.1| ≤ |(Φ t).1| + |(Φ t).2.1| := abs_sub _ _
      _ = (Φ t).1 + |(Φ t).2.1| := by rw [abs_of_pos hXpos]
      _ ≤ u₁ + B := add_le_add hXu hY
  have hWZ_bd : |(Φ t).2.2.1 - (Φ t).2.2.2| ≤ max (1 / 2) (m - 1) * Wmax := by
    rw [abs_le]
    have h1 : -(max (1 / 2) (m - 1) * Wmax) ≤ -(max (1 / 2) (m - 1) * (Φ t).2.2.1) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hWle (le_max_of_le_left (by norm_num)))
    have h2 : max (1 / 2) (m - 1) * (Φ t).2.2.1 ≤ max (1 / 2) (m - 1) * Wmax :=
      mul_le_mul_of_nonneg_left hWle (le_max_of_le_left (by norm_num))
    refine ⟨?_, ?_⟩
    · have hml : (m - 1) * (Φ t).2.2.1 ≤ max (1 / 2) (m - 1) * (Φ t).2.2.1 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hWpos.le
      linarith
    · have hhl : (1 / 2 : ℝ) * (Φ t).2.2.1 ≤ max (1 / 2) (m - 1) * (Φ t).2.2.1 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hWpos.le
      linarith
  refine ⟨(hX.sub hY').const_mul (c ^ 2), ?_, (hW.sub hZ).const_mul (c ^ 2 / d), ?_⟩
  · rw [abs_mul, abs_of_pos (sq_pos_of_pos hc)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    calc |c ^ 2 * ((Φ t).1 - (Φ t).2.1) - reactionF₁ σ η α β (Φ t).1 (Φ t).2.2.1|
        ≤ |c ^ 2 * ((Φ t).1 - (Φ t).2.1)| + |reactionF₁ σ η α β (Φ t).1 (Φ t).2.2.1| :=
          abs_sub _ _
      _ = c ^ 2 * |(Φ t).1 - (Φ t).2.1| + |reactionF₁ σ η α β (Φ t).1 (Φ t).2.2.1| := by
          rw [abs_mul, abs_of_pos (sq_pos_of_pos hc)]
      _ ≤ c ^ 2 * (u₁ + B) + MF₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hXY_bd (sq_nonneg c)) hF₁_bd
  · rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hc) hd)]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos (sq_pos_of_pos hc) hd).le
    calc |c ^ 2 / d * ((Φ t).2.2.1 - (Φ t).2.2.2) - reactionF₂ α β γ (Φ t).1 (Φ t).2.2.1|
        ≤ |c ^ 2 / d * ((Φ t).2.2.1 - (Φ t).2.2.2)| +
            |reactionF₂ α β γ (Φ t).1 (Φ t).2.2.1| := abs_sub _ _
      _ = c ^ 2 / d * |(Φ t).2.2.1 - (Φ t).2.2.2| + |reactionF₂ α β γ (Φ t).1 (Φ t).2.2.1| := by
          rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hc) hd)]
      _ ≤ c ^ 2 / d * (max (1 / 2) (m - 1) * Wmax) + MF₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hWZ_bd (div_pos (sq_pos_of_pos hc) hd).le) hF₂_bd

private lemma uniformContinuousOn_Ici_of_abs_deriv_le {u u' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ t ≥ 0, HasDerivAt u (u' t) t) (hbd : ∀ t ≥ 0, |u' t| ≤ M) :
    UniformContinuousOn u (Ici 0) := by
  have hlip : ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), |u x - u y| ≤ M * |x - y| := by
    intro x hx y hy
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hu t ht).hasDerivWithinAt) (fun t ht ↦ hbd t ht) hy hx
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε / (M + 1), by positivity, fun x hx y hy hxy ↦ ?_⟩
  have h1 : |u x - u y| ≤ M * |x - y| := hlip x hx y hy
  have h2 : |x - y| < ε / (M + 1) := by simpa [Real.dist_eq] using hxy
  have h3 : M * |x - y| < ε := by
    have hpos : (0 : ℝ) < M + 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left h2 hpos
    have hEq : (M + 1) * (ε / (M + 1)) = ε := by field_simp [hpos.ne']
    nlinarith [abs_nonneg (x - y)]
  simpa [Real.dist_eq] using h1.trans_lt h3

private lemma tendsto_zero_of_sq_le_of_deriv_le {s f f' : ℝ → ℝ} {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs_int : IntegrableOn s (Ici (0 : ℝ)) volume)
    (hf_le : ∀ t ≥ 0, f t ^ 2 ≤ s t)
    (hf_deriv : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hf_bd : ∀ t ≥ 0, |f t| ≤ C) (hf'_bd : ∀ t ≥ 0, |f' t| ≤ D) :
    Tendsto f atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ f t ^ 2
  have hf_cont : ContinuousOn f (Ici 0) :=
    fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Ici 0) := hf_cont.pow 2
  have hg_int : IntegrableOn g (Ici 0) volume :=
    hs_int.mono' (hg_cont.aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hf_le t ht))
  have hg_uc : UniformContinuousOn g (Ici 0) := by
    refine uniformContinuousOn_Ici_of_abs_deriv_le (M := 2 * C * D)
      (u' := fun t ↦ 2 * f t * f' t) (by positivity) ?_ ?_
    · intro t ht
      have hd := hf_deriv t ht
      simpa only [g, ← sq] using (hd.fun_mul hd).congr_deriv (by ring)
    · intro t ht
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd t ht) zero_le_two)
        (hf'_bd t ht) (abs_nonneg _) (by positivity)
  have hg_lim := ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hg_int hg_uc
  rw [Metric.tendsto_atTop] at hg_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hg_lim (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun t ht ↦ ?_⟩
  have hlt : f t ^ 2 < ε ^ 2 := by
    have h := hN t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (f t))] at h
  rw [Real.dist_eq, sub_zero]
  have habs := sq_lt_sq.mp hlt
  rwa [abs_of_pos hε] at habs

/-- **Goh–Volterra asymptotic convergence inside Huang's wedge**: any forward trajectory `Φ(t)` of
`travWaveField` remaining in `ODE.huangWedge u₁ (ODE.huangWedgeSlope c d)` with `a ≤ X(t) ≤ u₁`,
`|Y(t)| ≤ B`, and `0 < W(t) ≤ W_max` converges to `travWaveEquilibriumCoexist uStar vStar` as
`t → +∞` whenever `(u_*, v_*)` is an interior coexistence equilibrium satisfying the `[a, u₁]`
Goh–Volterra dissipation condition. -/
theorem tendsto_travWaveEquilibriumCoexist_of_wedge
    {σ η α β γ c d a u₁ uStar vStar Wmax B : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hc : 0 < c) (hd : 0 < d) (ha : 0 < a) (hau : a < u₁)
    (hWmax : 0 < Wmax) (hB : 0 ≤ B)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hstab : σ * (1 - a - uStar) + vStar / ((α + a) * γ * uStar) < 0)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t ≥ 0, HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t)
    (hWedge : ∀ t ≥ 0, Φ t ∈ ODE.huangWedge u₁ (ODE.huangWedgeSlope c d) ∧
      a ≤ (Φ t).1 ∧ 0 < (Φ t).2.2.1 ∧ (Φ t).2.2.1 ≤ Wmax ∧ |(Φ t).2.1| ≤ B) :
    Tendsto Φ atTop (𝓝 (travWaveEquilibriumCoexist uStar vStar)) := by
  rw [travWaveEquilibriumCoexist_eq]
  obtain ⟨hu, hv, _, _⟩ := isInteriorEquilibrium_nullclines hα hβ.le hE
  have hu₁ : 0 < u₁ := ha.trans hau
  let m : ℝ := ODE.huangWedgeSlope c d
  have hbound : ∀ t ≥ 0, a ≤ (Φ t).1 ∧ (Φ t).1 ≤ u₁ ∧ |(Φ t).2.1| ≤ B ∧
      0 < (Φ t).2.2.1 ∧ (Φ t).2.2.1 ≤ Wmax ∧ (Φ t).2.2.1 / 2 ≤ (Φ t).2.2.2 ∧
      (Φ t).2.2.2 ≤ m * (Φ t).2.2.1 := fun t ht ↦ by
    obtain ⟨hw, hXa, hWp, hWm, hY⟩ := hWedge t ht
    rw [ODE.mem_huangWedge_iff] at hw
    exact ⟨hXa, hw.2.1, hY, hWp, hWm, hw.2.2.2.1, hw.2.2.2.2⟩
  let η₀ : ℝ := gohVolterraRate σ α β γ c d a u₁ uStar vStar Wmax
  have hη₀ : 0 < η₀ := gohVolterraRate_pos hα hβ hγ hc hd ha hau hu hv hWmax hstab
  let ψ : ℝ → ℝ := fun t ↦ gohVolterraLyapunov α β γ uStar vStar (Φ t)
  let s : ℝ → ℝ := fun t ↦
    ((Φ t).1 - uStar) ^ 2 + ((Φ t).2.2.1 - vStar) ^ 2 +
      ((Φ t).1 - (Φ t).2.1) ^ 2 + ((Φ t).2.2.1 - (Φ t).2.2.2) ^ 2
  have hs_nn : ∀ t ≥ 0, 0 ≤ s t := fun t _ ↦ by dsimp only [s]; positivity
  have hΦ_cont : ContinuousOn Φ (Ici 0) :=
    fun t ht ↦ (hΦ t ht).continuousAt.continuousWithinAt
  have hX_c : ContinuousOn (fun t ↦ (Φ t).1) (Ici 0) := continuous_fst.comp_continuousOn hΦ_cont
  have hY_c : ContinuousOn (fun t ↦ (Φ t).2.1) (Ici 0) :=
    continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hΦ_cont)
  have hW_c : ContinuousOn (fun t ↦ (Φ t).2.2.1) (Ici 0) :=
    continuous_fst.comp_continuousOn
      (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hΦ_cont))
  have hZ_c : ContinuousOn (fun t ↦ (Φ t).2.2.2) (Ici 0) :=
    continuous_snd.comp_continuousOn
      (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hΦ_cont))
  have hs_cont : ContinuousOn s (Ici 0) := by
    dsimp only [s]
    fun_prop
  have hψ_deriv : ∀ t ≥ 0, ∃ ψ' : ℝ, HasDerivAt ψ ψ' t ∧ ψ' ≤ -(η₀ * s t) := by
    intro t ht
    obtain ⟨hXa, hXu, _, hWp, hWm, _, _⟩ := hbound t ht
    obtain ⟨ψ', hψ'd, _, hle⟩ := hasDerivAt_gohVolterraLyapunov_le hσ hα hβ hγ hd ha hE
      (hΦ t ht) hXa hXu hWp hWm
    exact ⟨ψ', hψ'd, hle⟩
  let ψ' : ℝ → ℝ := fun t ↦ deriv ψ t
  have hψ'_deriv : ∀ t ≥ 0, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    obtain ⟨dψ, hdψ, _⟩ := hψ_deriv t ht
    rwa [show ψ' t = dψ from hdψ.deriv]
  have hψ'_le : ∀ t ≥ 0, ψ' t ≤ -(η₀ * s t) := fun t ht ↦ by
    obtain ⟨dψ, hdψ, hle⟩ := hψ_deriv t ht
    rwa [show ψ' t = dψ from hdψ.deriv]
  have hL_bd : ∀ t ≥ 0, gohVolterraLowerBound α β γ a u₁ uStar vStar Wmax m B ≤ ψ t := by
    intro t ht
    obtain ⟨hXa, hXu, hY, hWp, hWm, hZlo, hZhi⟩ := hbound t ht
    exact le_gohVolterraLyapunov_of_bounds hα hβ.le hγ ha hu hv hXa hXu hY hWp hWm hZlo hZhi
  let Lbd : ℝ := gohVolterraLowerBound α β γ a u₁ uStar vStar Wmax m B
  have hψ'_cont : ContinuousOn ψ' (Ici 0) := by
    let f : ℝ → ℝ := fun t ↦
      -(uStar * c ^ 2 / (Φ t).1 ^ 2) * ((Φ t).1 - (Φ t).2.1) ^ 2 -
        gohVolterraWeight α β γ uStar vStar * (vStar * c ^ 2 / (d * (Φ t).2.2.1 ^ 2)) *
          ((Φ t).2.2.1 - (Φ t).2.2.2) ^ 2 +
        (σ * (1 - (Φ t).1 - uStar) +
          vStar / ((α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar))) *
          ((Φ t).1 - uStar) ^ 2 -
        ((α + uStar) * β * uStar /
          ((α + β * vStar) * (α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar))) *
          ((Φ t).2.2.1 - vStar) ^ 2
    have hf_eq : EqOn ψ' f (Ici 0) := fun t ht ↦ by
      obtain ⟨hXa, _, _, hWp, _, _, _⟩ := hbound t ht
      have hXpos : 0 < (Φ t).1 := ha.trans_le hXa
      exact (hasDerivAt_gohVolterraLyapunov_exact hα hβ.le hγ hd hE (hΦ t ht)
        hXpos hWp).deriv
    have hf_cont : ContinuousOn f (Ici 0) := by
      have hdenX : ∀ t ∈ Ici (0 : ℝ), (Φ t).1 ^ 2 ≠ 0 := fun t ht ↦
        (sq_pos_of_pos (ha.trans_le (hbound t ht).1)).ne'
      have hdenW : ∀ t ∈ Ici (0 : ℝ), d * (Φ t).2.2.1 ^ 2 ≠ 0 := fun t ht ↦
        (mul_pos hd (sq_pos_of_pos (hbound t ht).2.2.2.1)).ne'
      have hdenD : ∀ t ∈ Ici (0 : ℝ),
          (α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar) ≠ 0 := fun t ht ↦ by
        have h1 : 0 < (Φ t).1 := ha.trans_le (hbound t ht).1
        have h2 : 0 < (Φ t).2.2.1 := (hbound t ht).2.2.2.1
        positivity
      have hdenD₂ : ∀ t ∈ Ici (0 : ℝ),
          (α + β * vStar) * (α + (Φ t).1 + β * (Φ t).2.2.1) * (α + uStar + β * vStar) ≠ 0 :=
        fun t ht ↦ by
          have h1 : 0 < (Φ t).1 := ha.trans_le (hbound t ht).1
          have h2 : 0 < (Φ t).2.2.1 := (hbound t ht).2.2.2.1
          positivity
      dsimp only [f]
      fun_prop (disch := assumption)
    exact hf_cont.congr hf_eq
  have hs_int : IntegrableOn s (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((ψ 0 - Lbd) / η₀) 0
      (fun b ↦ ?_) tendsto_id (eventually_of_mem (Ici_mem_atTop 0) fun T (hT : 0 ≤ T) ↦ ?_)
    · dsimp only [id_eq]
      by_cases hb : 0 < b
      · exact ((hs_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty hb]; exact integrableOn_empty
    · dsimp only [id_eq]
      have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
      have hint_s : IntervalIntegrable s volume 0 T :=
        (hs_cont.mono hsub).intervalIntegrable_of_Icc hT
      have hint_ψ' : IntervalIntegrable ψ' volume 0 T :=
        (hψ'_cont.mono hsub).intervalIntegrable_of_Icc hT
      have hftc : ∫ t in (0 : ℝ)..T, ψ' t = ψ T - ψ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hψ'_deriv t ((uIcc_of_le hT ▸ ht).1)) hint_ψ'
      have hmono : ∫ t in (0 : ℝ)..T, η₀ * s t ≤ ∫ t in (0 : ℝ)..T, (-ψ' t) :=
        intervalIntegral.integral_mono_on hT (hint_s.const_mul η₀) hint_ψ'.neg
          fun t ht ↦ by linarith [hψ'_le t ht.1]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hftc] at hmono
      have hnorm : ∫ t in (0 : ℝ)..T, ‖s t‖ = ∫ t in (0 : ℝ)..T, s t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hs_nn t (uIcc_of_le hT ▸ ht).1)]
      rw [hnorm, le_div_iff₀ hη₀, mul_comm]
      linarith [hL_bd T hT]
  obtain ⟨M₁, M₂, hM₁, hM₂, h2nd⟩ := hasDerivAt_travWave_secondDeriv_bounds
    hσ hη hα hβ.le hγ hc hd ha hau hWmax hB hΦ hbound
  have hXY_bd : ∀ t ≥ 0, |(Φ t).1 - (Φ t).2.1| ≤ u₁ + B := fun t ht ↦ by
    obtain ⟨hXa, hXu, hY, _, _, _, _⟩ := hbound t ht
    calc |(Φ t).1 - (Φ t).2.1| ≤ |(Φ t).1| + |(Φ t).2.1| := abs_sub _ _
      _ = (Φ t).1 + |(Φ t).2.1| := by rw [abs_of_pos (ha.trans_le hXa)]
      _ ≤ u₁ + B := add_le_add hXu hY
  have hm1 : 0 ≤ max (1 / 2 : ℝ) (m - 1) := le_max_of_le_left (by norm_num)
  have hWZ_bd : ∀ t ≥ 0, |(Φ t).2.2.1 - (Φ t).2.2.2| ≤ max (1 / 2) (m - 1) * Wmax := fun t ht ↦ by
    obtain ⟨_, _, _, hWp, hWm, hZlo, hZhi⟩ := hbound t ht
    have hle : max (1 / 2 : ℝ) (m - 1) * (Φ t).2.2.1 ≤ max (1 / 2) (m - 1) * Wmax :=
      mul_le_mul_of_nonneg_left hWm hm1
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_right (le_max_right (1 / 2 : ℝ) (m - 1)) hWp.le]
    · linarith [mul_le_mul_of_nonneg_right (le_max_left (1 / 2 : ℝ) (m - 1)) hWp.le]
  have hX_sub_lim : Tendsto (fun t ↦ (Φ t).1 - uStar) atTop (𝓝 0) :=
    tendsto_zero_of_sq_le_of_deriv_le (f := fun t ↦ (Φ t).1 - uStar)
      (C := u₁ + uStar) (D := c ^ 2 * (u₁ + B))
      (by positivity) (by positivity) hs_int
      (fun t _ ↦ by
        dsimp only [s]
        linarith [sq_nonneg ((Φ t).2.2.1 - vStar), sq_nonneg ((Φ t).1 - (Φ t).2.1),
          sq_nonneg ((Φ t).2.2.1 - (Φ t).2.2.2)])
      (fun t ht ↦ (hasDerivAt_travWaveField_proj₁ (hΦ t ht)).sub_const uStar)
      (fun t ht ↦ by
        obtain ⟨hXa, hXu, _, _, _, _, _⟩ := hbound t ht
        calc |(Φ t).1 - uStar| ≤ |(Φ t).1| + |uStar| := abs_sub _ _
          _ = (Φ t).1 + uStar := by rw [abs_of_pos (ha.trans_le hXa), abs_of_pos hu]
          _ ≤ u₁ + uStar := add_le_add hXu le_rfl)
      (fun t ht ↦ by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hc)]
        exact mul_le_mul_of_nonneg_left (hXY_bd t ht) (sq_nonneg c))
  have hW_sub_lim : Tendsto (fun t ↦ (Φ t).2.2.1 - vStar) atTop (𝓝 0) :=
    tendsto_zero_of_sq_le_of_deriv_le (f := fun t ↦ (Φ t).2.2.1 - vStar)
      (C := Wmax + vStar) (D := (c ^ 2 / d) * (max (1 / 2) (m - 1) * Wmax))
      (by positivity) (by positivity) hs_int
      (fun t _ ↦ by
        dsimp only [s]
        linarith [sq_nonneg ((Φ t).1 - uStar), sq_nonneg ((Φ t).1 - (Φ t).2.1),
          sq_nonneg ((Φ t).2.2.1 - (Φ t).2.2.2)])
      (fun t ht ↦ (hasDerivAt_travWaveField_proj₃ (hΦ t ht)).sub_const vStar)
      (fun t ht ↦ by
        obtain ⟨_, _, _, hWp, hWm, _, _⟩ := hbound t ht
        calc |(Φ t).2.2.1 - vStar| ≤ |(Φ t).2.2.1| + |vStar| := abs_sub _ _
          _ = (Φ t).2.2.1 + vStar := by rw [abs_of_pos hWp, abs_of_pos hv]
          _ ≤ Wmax + vStar := add_le_add hWm le_rfl)
      (fun t ht ↦ by
        rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hc) hd)]
        exact mul_le_mul_of_nonneg_left (hWZ_bd t ht) (div_pos (sq_pos_of_pos hc) hd).le)
  let X'' : ℝ → ℝ := fun t ↦
    c ^ 2 * (c ^ 2 * ((Φ t).1 - (Φ t).2.1) - reactionF₁ σ η α β (Φ t).1 (Φ t).2.2.1)
  let W'' : ℝ → ℝ := fun t ↦
    (c ^ 2 / d) * ((c ^ 2 / d) * ((Φ t).2.2.1 - (Φ t).2.2.2) -
      reactionF₂ α β γ (Φ t).1 (Φ t).2.2.1)
  have hXY_lim : Tendsto (fun t ↦ (Φ t).1 - (Φ t).2.1) atTop (𝓝 0) :=
    tendsto_zero_of_sq_le_of_deriv_le (f := fun t ↦ (Φ t).1 - (Φ t).2.1)
      (f' := fun t ↦ X'' t / c ^ 2) (C := u₁ + B) (D := M₁ / c ^ 2)
      (by positivity) (by positivity) hs_int
      (fun t _ ↦ by
        dsimp only [s]
        linarith [sq_nonneg ((Φ t).1 - uStar), sq_nonneg ((Φ t).2.2.1 - vStar),
          sq_nonneg ((Φ t).2.2.1 - (Φ t).2.2.2)])
      (fun t ht ↦ by
        have h := (h2nd t ht).1.div_const (c ^ 2)
        simpa only [X'', mul_div_cancel_left₀ _ (sq_pos_of_pos hc).ne'] using h)
      hXY_bd
      (fun t ht ↦ by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hc)]
        exact div_le_div_of_nonneg_right (h2nd t ht).2.1 (sq_nonneg c))
  have hWZ_lim : Tendsto (fun t ↦ (Φ t).2.2.1 - (Φ t).2.2.2) atTop (𝓝 0) :=
    tendsto_zero_of_sq_le_of_deriv_le (f := fun t ↦ (Φ t).2.2.1 - (Φ t).2.2.2)
      (f' := fun t ↦ W'' t / (c ^ 2 / d))
      (C := max (1 / 2) (m - 1) * Wmax) (D := M₂ / (c ^ 2 / d))
      (by positivity) (by positivity) hs_int
      (fun t _ ↦ by
        dsimp only [s]
        linarith [sq_nonneg ((Φ t).1 - uStar), sq_nonneg ((Φ t).2.2.1 - vStar),
          sq_nonneg ((Φ t).1 - (Φ t).2.1)])
      (fun t ht ↦ by
        have h := (h2nd t ht).2.2.1.div_const (c ^ 2 / d)
        simpa only [W'', mul_div_cancel_left₀ _ (div_pos (sq_pos_of_pos hc) hd).ne'] using h)
      hWZ_bd
      (fun t ht ↦ by
        rw [abs_div, abs_of_pos (div_pos (sq_pos_of_pos hc) hd)]
        exact div_le_div_of_nonneg_right (h2nd t ht).2.2.2 (div_pos (sq_pos_of_pos hc) hd).le)
  have hX_lim : Tendsto (fun t ↦ (Φ t).1) atTop (𝓝 uStar) := by
    simpa only [sub_add_cancel, zero_add] using hX_sub_lim.add (tendsto_const_nhds (x := uStar))
  have hW_lim : Tendsto (fun t ↦ (Φ t).2.2.1) atTop (𝓝 vStar) := by
    simpa only [sub_add_cancel, zero_add] using hW_sub_lim.add (tendsto_const_nhds (x := vStar))
  have hY_lim : Tendsto (fun t ↦ (Φ t).2.1) atTop (𝓝 uStar) := by
    simpa only [sub_sub_cancel, sub_zero] using hX_lim.sub hXY_lim
  have hZ_lim : Tendsto (fun t ↦ (Φ t).2.2.2) atTop (𝓝 vStar) := by
    simpa only [sub_sub_cancel, sub_zero] using hW_lim.sub hWZ_lim
  exact hX_lim.prodMk_nhds (hY_lim.prodMk_nhds (hW_lim.prodMk_nhds hZ_lim))

end BarbalatConvergence

end Papers.arxiv_2302_02582
