module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.RealDegree
public import Papers.arxiv_2307_09599.RegularizedAveraging

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2307_09599.LiftHelpers
public import Papers.arxiv_2307_09599.TwoZoneFlow
import Papers.arxiv_2307_09599.TwoZoneUniqueness

/-!
# Regularized Liénard Polar Bounds, Derivative Formula, and Radial Uniqueness

Establishes polar-Cartesian Jacobian identities, first-order remainder decomposition, uniform
annulus bounds, continuity of the regularized $\theta$-reparametrized system, differentiation
under the integral sign for the regularized first-order averaged function $F_{0,w}$, and local
uniqueness of $2\pi$-periodic regularized radial solutions near simple zeros of $F_{0,w}$ for
the Sotomayor–Teixeira regularized generalized Liénard system `\eqref{miranda-syst2}`.

## Main declarations

* `Papers.«arxiv-2307.09599».IsRegularizedRadialSol`,
  `Papers.«arxiv-2307.09599».isRegularizedRadialSol_def`,
  `Papers.«arxiv-2307.09599».isRegularizedRadialSol_iff`: $2\pi$-periodic radial solutions of the
  regularized $\theta$-reparametrized system.
* `Papers.«arxiv-2307.09599».reg_polar_cart_jacobian_fst`,
  `Papers.«arxiv-2307.09599».reg_polar_cart_jacobian_snd`: polar-to-Cartesian Jacobian identities
  for the regularized Liénard vector field.
* `Papers.«arxiv-2307.09599».regularizedThetaReparamRHS_eq_firstOrder_add_remainder`,
  `Papers.«arxiv-2307.09599».exists_reg_annulus_bounds`,
  `Papers.«arxiv-2307.09599».reg_continuousOn_thetaReparamRHS`: first-order Taylor expansion and
  uniform Lipschitz/nondegeneracy bounds on compact radial annuli.
* `Papers.«arxiv-2307.09599».isRegularizedRadialSol_of_twoZonePeriodicSol`: promotes two-zone
  periodic solutions of `regularizedThetaReparamRHS` to `IsRegularizedRadialSol`.
* `Papers.«arxiv-2307.09599».regularized_radial_uniqueness_near_simple_root`: local uniqueness of
  $2\pi$-periodic regularized radial solutions near a simple zero of $F_{0,w}$.

## Source correspondence

* `main.tex` (`arXiv:2307.09599`), `\eqref{miranda-syst2}` and
  Theorem 1 `\label{martins-mereu}` (`main.tex:90-102`).

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Real Set
open scoped Interval NNReal Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Regularized Radial Solutions and Uniform Annulus Bounds -/

/-- A continuous $2\pi$-periodic function $\rho : \mathbb{R} \to \mathbb{R}$ is a radial solution
of the regularized $\theta$-reparametrized Liénard system when
$\frac{d\rho}{d\theta} = \mathrm{regularizedThetaReparamRHS}(f, g, w, \varepsilon, \rho(\theta),
\theta)$ everywhere on $\mathbb{R}$. -/
@[expose] def IsRegularizedRadialSol (f g : ℝ[X]) (w ε : ℝ) (ρ : ℝ → ℝ) : Prop :=
  Continuous ρ ∧
    (∀ θ : ℝ, HasDerivAt ρ (regularizedThetaReparamRHS f g w ε (ρ θ) θ) θ) ∧
    (∀ θ : ℝ, ρ (θ + 2 * Real.pi) = ρ θ)

theorem isRegularizedRadialSol_def (f g : ℝ[X]) (w ε : ℝ) (ρ : ℝ → ℝ) :
    IsRegularizedRadialSol f g w ε ρ =
      (Continuous ρ ∧
        (∀ θ : ℝ, HasDerivAt ρ (regularizedThetaReparamRHS f g w ε (ρ θ) θ) θ) ∧
        (∀ θ : ℝ, ρ (θ + 2 * Real.pi) = ρ θ)) := rfl

@[simp] theorem isRegularizedRadialSol_iff {f g : ℝ[X]} {w ε : ℝ} {ρ : ℝ → ℝ} :
    IsRegularizedRadialSol f g w ε ρ ↔
      Continuous ρ ∧
        (∀ θ : ℝ, HasDerivAt ρ (regularizedThetaReparamRHS f g w ε (ρ θ) θ) θ) ∧
        (∀ θ : ℝ, ρ (θ + 2 * Real.pi) = ρ θ) := Iff.rfl

private lemma periodic_int_shift {T : ℝ} (f' : ℝ → ℝ) (hp : ∀ s : ℝ, f' (s + T) = f' s)
    (m : ℤ) (s : ℝ) : f' (s + (m : ℝ) * T) = f' s := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
      push_cast at ih ⊢
      rw [show s + ((i : ℝ) + 1) * T = (s + (i : ℝ) * T) + T by ring, hp, ih]
  | pred i ih =>
      push_cast at ih ⊢
      rw [← hp (s + (-(i : ℝ) - 1) * T),
        show s + (-(i : ℝ) - 1) * T + T = s + (-(i : ℝ)) * T by ring, ih]

/-- First coordinate of the polar-to-Cartesian Jacobian transformation for the regularized system.
-/
lemma reg_polar_cart_jacobian_fst (f g : ℝ[X]) {w ε r θ : ℝ} (hr : r ≠ 0) :
    regularizedRadialRHS f g w ε r θ * Real.cos θ -
      r * Real.sin θ * regularizedAngularRHS f g w ε r θ = r * Real.sin θ := by
  simp only [regularizedRadialRHS_apply, regularizedAngularRHS_apply]; field_simp [hr]; ring

/-- Second coordinate of the polar-to-Cartesian Jacobian transformation for the regularized system.
-/
lemma reg_polar_cart_jacobian_snd (f g : ℝ[X]) {w ε r θ : ℝ} (hr : r ≠ 0) :
    regularizedRadialRHS f g w ε r θ * Real.sin θ +
      r * Real.cos θ * regularizedAngularRHS f g w ε r θ =
      -r * Real.cos θ - ε * regularizedPerturbation f g w r θ := by
  simp only [regularizedRadialRHS_apply, regularizedAngularRHS_apply]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  field_simp [hr]; rw [hsc]; ring

/-- Exact first-order Taylor plus remainder decomposition of `regularizedThetaReparamRHS`. -/
lemma regularizedThetaReparamRHS_eq_firstOrder_add_remainder {f g : ℝ[X]} {w ε r θ : ℝ}
    (hr : r ≠ 0) (hden : r + ε * Real.cos θ * regularizedPerturbation f g w r θ ≠ 0) :
    regularizedThetaReparamRHS f g w ε r θ =
      ε * regularizedAvgIntegrand f g w r θ + ε ^ 2 * regularizedRemainder f g w ε r θ := by
  have hang : -1 - ε / r * Real.cos θ * regularizedPerturbation f g w r θ ≠ 0 := by
    intro h0; apply hden
    have hm := congrArg (fun x : ℝ ↦ -r * x) h0
    have hid : -r * (-1 - ε / r * Real.cos θ * regularizedPerturbation f g w r θ) =
        r + ε * Real.cos θ * regularizedPerturbation f g w r θ := by
      field_simp [hr]; ring
    linarith
  have hd3 : -r - ε * regularizedPerturbation f g w r θ * Real.cos θ ≠ 0 :=
    fun h ↦ hden (by linarith)
  have hd4 : r + ε * regularizedPerturbation f g w r θ * Real.cos θ ≠ 0 :=
    fun h ↦ hden (by linarith)
  simp only [regularizedThetaReparamRHS_apply, regularizedRadialRHS_apply,
    regularizedAngularRHS_apply, regularizedAvgIntegrand_apply, regularizedRemainder_apply]
  field_simp [hr, hden, hang, hd3, hd4]; ring

private lemma reg_exists_poly_bound_abs (p : ℝ[X]) (R : ℝ) :
    ∃ M ≥ 0, ∀ x : ℝ, |x| ≤ R → |p.eval x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have h := hM₀ x (abs_le.mp hx); rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)

private lemma poly_lip_on_Icc (p : ℝ[X]) {Mdp R : ℝ} (_hMdp : 0 ≤ Mdp)
    (hp_bd : ∀ x : ℝ, |x| ≤ R → |p.derivative.eval x| ≤ Mdp) :
    ∀ x₁ x₂ : ℝ, |x₁| ≤ R → |x₂| ≤ R → |p.eval x₁ - p.eval x₂| ≤ Mdp * |x₁ - x₂| := by
  have hle : ∀ {a b : ℝ}, |a| ≤ R → |b| ≤ R → a ≤ b → |p.eval b - p.eval a| ≤ Mdp * |b - a| :=
    fun {a b} ha hb hab ↦ by
      have hftc : p.eval b - p.eval a = ∫ t in a..b, p.derivative.eval t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ p.hasDerivAt t)
          (p.derivative.continuous.intervalIntegrable a b)).symm
      rw [hftc, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Mdp) fun t ht ↦ ?_).trans_eq
        rfl
      rw [Set.uIoc_of_le hab] at ht; rw [Real.norm_eq_abs]
      exact hp_bd t (abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, ht.1],
        by linarith [(abs_le.mp hb).2, ht.2]⟩)
  intro x₁ x₂ h1 h2
  rcases le_total x₂ x₁ with hle' | hle'
  · exact hle h2 h1 hle'
  · rw [abs_sub_comm, abs_sub_comm x₁ x₂]; exact hle h1 h2 hle'

private lemma reg_quot_lip {u₁ u₂ D₁ D₂ r_half U Dmax Mdu Mdd Δ : ℝ}
    (hr : 0 < r_half) (hU : 0 ≤ U) (hDmax : 0 ≤ Dmax) (hMdu : 0 ≤ Mdu) (hMdd : 0 ≤ Mdd)
    (hΔ : 0 ≤ Δ) (hD₁ : r_half ≤ D₁) (hD₂ : r_half ≤ D₂) (hu₁ : |u₁| ≤ U) (hD₁_ub : |D₁| ≤ Dmax)
    (hdu : |u₁ - u₂| ≤ Mdu * Δ) (hdD : |D₂ - D₁| ≤ Mdd * Δ) :
    |u₁ / D₁ - u₂ / D₂| ≤ ((U * Mdd + Mdu * Dmax) / r_half ^ 2) * Δ := by
  have h1 : D₁ ≠ 0 := by linarith
  have h2 : D₂ ≠ 0 := by linarith
  rw [show u₁ / D₁ - u₂ / D₂ = (u₁ * (D₂ - D₁) + (u₁ - u₂) * D₁) / (D₁ * D₂) by
    field_simp [h1, h2]; ring, abs_div]
  have hnum : |u₁ * (D₂ - D₁) + (u₁ - u₂) * D₁| ≤ (U * Mdd + Mdu * Dmax) * Δ := by
    calc |u₁ * (D₂ - D₁) + (u₁ - u₂) * D₁|
        ≤ |u₁| * |D₂ - D₁| + |u₁ - u₂| * |D₁| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ U * (Mdd * Δ) + (Mdu * Δ) * Dmax := add_le_add
          (mul_le_mul hu₁ hdD (abs_nonneg _) hU)
          (mul_le_mul hdu hD₁_ub (abs_nonneg _) (by positivity))
      _ = (U * Mdd + Mdu * Dmax) * Δ := by ring
  have hden : r_half ^ 2 ≤ |D₁ * D₂| := by
    rw [abs_mul, sq]
    exact mul_le_mul (hD₁.trans (le_abs_self _)) (hD₂.trans (le_abs_self _)) hr.le (abs_nonneg _)
  exact (div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr) hden).trans_eq
    (div_mul_eq_mul_div _ _ _).symm

/-- Uniform boundedness, Lipschitz, nondegeneracy, and Cartesian bounds on `[rmin, rmax]`. -/
lemma exists_reg_annulus_bounds (f g : ℝ[X]) {w rmin rmax : ℝ}
    (hw : 0 < w) (hrmin : 0 < rmin) (hrmax : rmin < rmax) :
    ∃ ε₁ > 0, ∃ MA ≥ 0, ∃ MdA ≥ 0, ∃ L ≥ 0, ∃ KR ≥ 0,
      ε₁ ≤ rmin / (2 * (MA + 1)) ∧
      (∀ r θ : ℝ, r ∈ Set.Icc rmin rmax → |regularizedPerturbation f g w r θ| ≤ MA) ∧
      (∀ θ : ℝ, ∀ r₁ ∈ Set.Icc rmin rmax, ∀ r₂ ∈ Set.Icc rmin rmax,
        |regularizedPerturbation f g w r₁ θ - regularizedPerturbation f g w r₂ θ| ≤
          MdA * |r₁ - r₂|) ∧
      (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ rmax ^ 2 →
        |x * f.eval x * y + regularizedSign w y * x * g.eval x| ≤
          Real.sqrt (x ^ 2 + y ^ 2) * MA) ∧
      (∀ ε r θ : ℝ, |ε| < ε₁ → r ∈ Set.Icc rmin rmax →
        regularizedAngularRHS f g w ε r θ ≤ -1 / 2 ∧
          1 / 2 ≤ -regularizedAngularRHS f g w ε r θ ∧
          -regularizedAngularRHS f g w ε r θ ≤ 1 + (ε₁ / rmin) * MA ∧
          rmin / 2 ≤ r + ε * Real.cos θ * regularizedPerturbation f g w r θ ∧
          r + ε * Real.cos θ * regularizedPerturbation f g w r θ ≠ 0) ∧
      (∀ ε θ r₁ r₂ : ℝ, |ε| < ε₁ →
        r₁ ∈ Set.Icc rmin rmax → r₂ ∈ Set.Icc rmin rmax →
        |regularizedThetaReparamRHS f g w ε r₁ θ - regularizedThetaReparamRHS f g w ε r₂ θ| ≤
          L * |r₁ - r₂|) ∧
      (∀ ε θ, |ε| < ε₁ → ∀ r₁ ∈ Set.Icc rmin rmax, ∀ r₂ ∈ Set.Icc rmin rmax,
        |regularizedRemainder f g w ε r₁ θ - regularizedRemainder f g w ε r₂ θ| ≤
          KR * |r₁ - r₂|) := by
  have hrmax_nn : 0 ≤ rmax := (hrmin.trans hrmax).le
  obtain ⟨Mf, hMf, hf_bd⟩ := reg_exists_poly_bound_abs f rmax
  obtain ⟨Mg, hMg, hg_bd⟩ := reg_exists_poly_bound_abs g rmax
  obtain ⟨Mdf, hMdf, hdf_bd⟩ := reg_exists_poly_bound_abs f.derivative rmax
  obtain ⟨Mdg, hMdg, hdg_bd⟩ := reg_exists_poly_bound_abs g.derivative rmax
  let MA := Mf * rmax + Mg
  let MdA := Mdf * rmax + Mf + (1 / w) * Mg + Mdg
  let ε₁ := rmin / (2 * (MA + 1))
  have hMA : 0 ≤ MA := by positivity
  have hMdA : 0 ≤ MdA := by positivity
  have hε₁ : 0 < ε₁ := by positivity
  have hrc_bd : ∀ {r : ℝ} (θ : ℝ), r ∈ Set.Icc rmin rmax → |r * Real.cos θ| ≤ rmax :=
    fun θ hr ↦ by
      rw [abs_mul, abs_of_pos (hrmin.trans_le hr.1)]
      exact (mul_le_mul hr.2 (Real.abs_cos_le_one θ) (abs_nonneg _) hrmax_nn).trans_eq (mul_one _)
  have hMA_bd : ∀ r θ : ℝ, r ∈ Set.Icc rmin rmax → |regularizedPerturbation f g w r θ| ≤ MA :=
    fun r θ hr ↦ by
      rw [regularizedPerturbation_apply]
      calc |f.eval (r * Real.cos θ) * (r * Real.sin θ) +
            regularizedSign w (r * Real.sin θ) * g.eval (r * Real.cos θ)|
          ≤ |f.eval (r * Real.cos θ)| * (|r| * |Real.sin θ|) +
              |regularizedSign w (r * Real.sin θ)| * |g.eval (r * Real.cos θ)| := by
            rw [← abs_mul, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ Mf * (rmax * 1) + 1 * Mg := by
            gcongr
            · exact hf_bd _ (hrc_bd θ hr)
            · exact abs_le.mpr ⟨by linarith [hrmin, hr.1], hr.2⟩
            · exact Real.abs_sin_le_one θ
            · exact abs_regularizedSign_le_one hw _
            · exact hg_bd _ (hrc_bd θ hr)
        _ = MA := by dsimp [MA]; ring
  have hMdA_lip : ∀ θ : ℝ, ∀ r₁ ∈ Set.Icc rmin rmax, ∀ r₂ ∈ Set.Icc rmin rmax,
      |regularizedPerturbation f g w r₁ θ - regularizedPerturbation f g w r₂ θ| ≤
        MdA * |r₁ - r₂| := fun θ r₁ hr₁ r₂ hr₂ ↦ by
    have hf_lip := poly_lip_on_Icc f hMdf hdf_bd _ _ (hrc_bd θ hr₁) (hrc_bd θ hr₂)
    have hg_lip := poly_lip_on_Icc g hMdg hdg_bd _ _ (hrc_bd θ hr₁) (hrc_bd θ hr₂)
    have hrc_diff : |r₁ * Real.cos θ - r₂ * Real.cos θ| ≤ |r₁ - r₂| := by
      rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    have hrs_diff : |r₁ * Real.sin θ - r₂ * Real.sin θ| ≤ |r₁ - r₂| := by
      rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)
    have hrs1 : |r₁ * Real.sin θ| ≤ rmax := by
      rw [abs_mul, abs_of_pos (hrmin.trans_le hr₁.1)]
      exact (mul_le_mul hr₁.2 (Real.abs_sin_le_one θ) (abs_nonneg _) hrmax_nn).trans_eq (mul_one _)
    have hp1 : |f.eval (r₁ * Real.cos θ) * (r₁ * Real.sin θ) -
        f.eval (r₂ * Real.cos θ) * (r₂ * Real.sin θ)| ≤ (Mdf * rmax + Mf) * |r₁ - r₂| := by
      rw [show f.eval (r₁ * Real.cos θ) * (r₁ * Real.sin θ) -
          f.eval (r₂ * Real.cos θ) * (r₂ * Real.sin θ) =
          (f.eval (r₁ * Real.cos θ) - f.eval (r₂ * Real.cos θ)) * (r₁ * Real.sin θ) +
            f.eval (r₂ * Real.cos θ) * (r₁ * Real.sin θ - r₂ * Real.sin θ) by ring]
      calc |_ + _| ≤ |f.eval (r₁ * Real.cos θ) - f.eval (r₂ * Real.cos θ)| * |r₁ * Real.sin θ| +
            |f.eval (r₂ * Real.cos θ)| * |r₁ * Real.sin θ - r₂ * Real.sin θ| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (Mdf * |r₁ - r₂|) * rmax + Mf * |r₁ - r₂| := by
            gcongr
            · exact hf_lip.trans (mul_le_mul_of_nonneg_left hrc_diff hMdf)
            · exact hf_bd _ (hrc_bd θ hr₂)
        _ = (Mdf * rmax + Mf) * |r₁ - r₂| := by ring
    have hp2 : |regularizedSign w (r₁ * Real.sin θ) * g.eval (r₁ * Real.cos θ) -
        regularizedSign w (r₂ * Real.sin θ) * g.eval (r₂ * Real.cos θ)| ≤
        ((1 / w) * Mg + Mdg) * |r₁ - r₂| := by
      rw [show regularizedSign w (r₁ * Real.sin θ) * g.eval (r₁ * Real.cos θ) -
          regularizedSign w (r₂ * Real.sin θ) * g.eval (r₂ * Real.cos θ) =
          (regularizedSign w (r₁ * Real.sin θ) - regularizedSign w (r₂ * Real.sin θ)) *
              g.eval (r₁ * Real.cos θ) +
            regularizedSign w (r₂ * Real.sin θ) *
              (g.eval (r₁ * Real.cos θ) - g.eval (r₂ * Real.cos θ)) by ring]
      calc |_ + _| ≤ |regularizedSign w (r₁ * Real.sin θ) - regularizedSign w (r₂ * Real.sin θ)| *
              |g.eval (r₁ * Real.cos θ)| +
            |regularizedSign w (r₂ * Real.sin θ)| *
              |g.eval (r₁ * Real.cos θ) - g.eval (r₂ * Real.cos θ)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ((1 / w) * |r₁ - r₂|) * Mg + 1 * (Mdg * |r₁ - r₂|) := by
            gcongr
            · exact (regularizedSign_lipschitz hw _ _).trans
                (mul_le_mul_of_nonneg_left hrs_diff (by positivity))
            · exact hg_bd _ (hrc_bd θ hr₁)
            · exact abs_regularizedSign_le_one hw _
            · exact hg_lip.trans (mul_le_mul_of_nonneg_left hrc_diff hMdg)
        _ = ((1 / w) * Mg + Mdg) * |r₁ - r₂| := by ring
    rw [regularizedPerturbation_apply, regularizedPerturbation_apply,
      show f.eval (r₁ * Real.cos θ) * (r₁ * Real.sin θ) +
          regularizedSign w (r₁ * Real.sin θ) * g.eval (r₁ * Real.cos θ) -
          (f.eval (r₂ * Real.cos θ) * (r₂ * Real.sin θ) +
            regularizedSign w (r₂ * Real.sin θ) * g.eval (r₂ * Real.cos θ)) =
          (f.eval (r₁ * Real.cos θ) * (r₁ * Real.sin θ) -
            f.eval (r₂ * Real.cos θ) * (r₂ * Real.sin θ)) +
          (regularizedSign w (r₁ * Real.sin θ) * g.eval (r₁ * Real.cos θ) -
            regularizedSign w (r₂ * Real.sin θ) * g.eval (r₂ * Real.cos θ)) by ring]
    exact (abs_add_le _ _).trans (by linarith [hp1, hp2])
  have hcart_bd : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ rmax ^ 2 →
      |x * f.eval x * y + regularizedSign w y * x * g.eval x| ≤
        Real.sqrt (x ^ 2 + y ^ 2) * MA := fun x y hxy ↦ by
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr_le : r ≤ rmax := (Real.sqrt_le_sqrt hxy).trans_eq (Real.sqrt_sq hrmax_nn)
    have hx_le : |x| ≤ r := (Real.sqrt_sq_eq_abs x).symm.le.trans
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg y]))
    have hy_le : |y| ≤ r := (Real.sqrt_sq_eq_abs y).symm.le.trans
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg x]))
    have hinner : 0 ≤ |f.eval x| * |y| + |regularizedSign w y| * |g.eval x| := by positivity
    calc |x * f.eval x * y + regularizedSign w y * x * g.eval x|
        ≤ |x * f.eval x * y| + |regularizedSign w y * x * g.eval x| := abs_add_le _ _
      _ = |x| * (|f.eval x| * |y| + |regularizedSign w y| * |g.eval x|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
      _ ≤ r * (Mf * rmax + 1 * Mg) := mul_le_mul hx_le (add_le_add
          (mul_le_mul (hf_bd x (hx_le.trans hr_le)) (hy_le.trans hr_le) (abs_nonneg _) hMf)
          (mul_le_mul (abs_regularizedSign_le_one hw y) (hg_bd x (hx_le.trans hr_le))
            (abs_nonneg _) zero_le_one)) hinner (Real.sqrt_nonneg _)
      _ = r * MA := by dsimp [MA]; ring
  have hprod_le : ∀ {ε r θ : ℝ}, |ε| < ε₁ → r ∈ Set.Icc rmin rmax →
      |ε * Real.cos θ * regularizedPerturbation f g w r θ| ≤ rmin / 2 ∧
        |ε * Real.cos θ * regularizedPerturbation f g w r θ| ≤ ε₁ * MA := fun {ε r θ} hε hr ↦ by
    have h1 : |ε * Real.cos θ * regularizedPerturbation f g w r θ| ≤ |ε| * MA := by
      rw [abs_mul, abs_mul]
      calc |ε| * |Real.cos θ| * |regularizedPerturbation f g w r θ| ≤ |ε| * 1 * MA := by
            gcongr
            · exact Real.abs_cos_le_one θ
            · exact hMA_bd r θ hr
        _ = |ε| * MA := by ring
    have hε_lt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (MA + 1))).mp hε
    exact ⟨by nlinarith [abs_nonneg ε], h1.trans (mul_le_mul_of_nonneg_right hε.le hMA)⟩
  have hang_bd : ∀ ε r θ : ℝ, |ε| < ε₁ → r ∈ Set.Icc rmin rmax →
      regularizedAngularRHS f g w ε r θ ≤ -1 / 2 ∧ 1 / 2 ≤ -regularizedAngularRHS f g w ε r θ ∧
        -regularizedAngularRHS f g w ε r θ ≤ 1 + (ε₁ / rmin) * MA ∧
        rmin / 2 ≤ r + ε * Real.cos θ * regularizedPerturbation f g w r θ ∧
        r + ε * Real.cos θ * regularizedPerturbation f g w r θ ≠ 0 := fun ε r θ hε hr ↦ by
    have hr_pos : 0 < r := hrmin.trans_le hr.1
    obtain ⟨hp_half, hp_eps⟩ := hprod_le hε hr
    have hrew : (ε / r) * Real.cos θ * regularizedPerturbation f g w r θ =
        (ε * Real.cos θ * regularizedPerturbation f g w r θ) / r := by ring
    have hdiv_abs : |(ε / r) * Real.cos θ * regularizedPerturbation f g w r θ| ≤
        (ε₁ / rmin) * MA := by
      rw [hrew, abs_div, abs_of_pos hr_pos]
      exact (div_le_div₀ (by positivity) hp_eps hrmin hr.1).trans_eq (by ring)
    have hdiv_half : |(ε / r) * Real.cos θ * regularizedPerturbation f g w r θ| ≤ 1 / 2 := by
      rw [hrew, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; linarith [hr.1]
    have hD : rmin / 2 ≤ r + ε * Real.cos θ * regularizedPerturbation f g w r θ :=
      by linarith [hr.1, (abs_le.mp hp_half).1]
    rw [regularizedAngularRHS_apply]
    exact ⟨by linarith [(abs_le.mp hdiv_half).1], by linarith [(abs_le.mp hdiv_half).1],
      by linarith [(abs_le.mp hdiv_abs).2], hD, by linarith⟩
  have hD_aux : ∀ {ε θ r₁ r₂ : ℝ}, |ε| < ε₁ →
      r₁ ∈ Set.Icc rmin rmax → r₂ ∈ Set.Icc rmin rmax →
      rmin / 2 ≤ r₁ + ε * Real.cos θ * regularizedPerturbation f g w r₁ θ ∧
        rmin / 2 ≤ r₂ + ε * Real.cos θ * regularizedPerturbation f g w r₂ θ ∧
        |r₁ + ε * Real.cos θ * regularizedPerturbation f g w r₁ θ| ≤ rmax + ε₁ * MA ∧
        |(r₂ + ε * Real.cos θ * regularizedPerturbation f g w r₂ θ) -
          (r₁ + ε * Real.cos θ * regularizedPerturbation f g w r₁ θ)| ≤
          (1 + ε₁ * MdA) * |r₁ - r₂| := fun {ε θ r₁ r₂} hε hr₁ hr₂ ↦ by
    set A₁ := regularizedPerturbation f g w r₁ θ
    set A₂ := regularizedPerturbation f g w r₂ θ
    have hD₁ := (hang_bd ε r₁ θ hε hr₁).2.2.2.1
    have hD₂ := (hang_bd ε r₂ θ hε hr₂).2.2.2.1
    have hD₁_ub : |r₁ + ε * Real.cos θ * A₁| ≤ rmax + ε₁ * MA :=
      (abs_add_le _ _).trans
        (add_le_add (abs_le.mpr ⟨by linarith [hr₁.1], hr₁.2⟩) (hprod_le hε hr₁).2)
    have hD_diff : |(r₂ + ε * Real.cos θ * A₂) - (r₁ + ε * Real.cos θ * A₁)| ≤
        (1 + ε₁ * MdA) * |r₁ - r₂| := by
      have h1 : |ε * Real.cos θ * (A₂ - A₁)| ≤ ε₁ * (MdA * |r₁ - r₂|) := by
        rw [abs_mul, abs_mul, abs_sub_comm A₂]
        calc |ε| * |Real.cos θ| * |A₁ - A₂| ≤ ε₁ * 1 * (MdA * |r₁ - r₂|) := by
              gcongr
              · exact Real.abs_cos_le_one θ
              · exact hMdA_lip θ r₁ hr₁ r₂ hr₂
          _ = ε₁ * (MdA * |r₁ - r₂|) := by ring
      rw [show (r₂ + ε * Real.cos θ * A₂) - (r₁ + ε * Real.cos θ * A₁) =
          (r₂ - r₁) + ε * Real.cos θ * (A₂ - A₁) by ring]
      calc |(r₂ - r₁) + ε * Real.cos θ * (A₂ - A₁)| ≤ |r₂ - r₁| + |ε * Real.cos θ * (A₂ - A₁)| :=
            abs_add_le _ _
        _ ≤ |r₁ - r₂| + ε₁ * (MdA * |r₁ - r₂|) := by rw [abs_sub_comm]; linarith
        _ = (1 + ε₁ * MdA) * |r₁ - r₂| := by ring
    exact ⟨hD₁, hD₂, hD₁_ub, hD_diff⟩
  let L := (ε₁ * rmax * MA * (1 + ε₁ * MdA) + ε₁ * (MA + rmax * MdA) * (rmax + ε₁ * MA)) /
    (rmin / 2) ^ 2
  let KR := (MA ^ 2 * (1 + ε₁ * MdA) + 2 * MA * MdA * (rmax + ε₁ * MA)) / (rmin / 2) ^ 2
  refine ⟨ε₁, hε₁, MA, hMA, MdA, hMdA, L, by positivity, KR, by positivity,
    le_rfl, hMA_bd, hMdA_lip, hcart_bd, hang_bd, ?_, ?_⟩
  · intro ε θ r₁ r₂ hε hr₁ hr₂
    obtain ⟨hD₁, hD₂, hD₁_ub, hD_diff⟩ := hD_aux hε hr₁ hr₂
    set A₁ := regularizedPerturbation f g w r₁ θ; set A₂ := regularizedPerturbation f g w r₂ θ
    set D₁ := r₁ + ε * Real.cos θ * A₁; set D₂ := r₂ + ε * Real.cos θ * A₂
    have hang₁ : regularizedAngularRHS f g w ε r₁ θ ≠ 0 :=
      (hang_bd ε r₁ θ hε hr₁).1.trans_lt (by norm_num) |>.ne
    have hang₂ : regularizedAngularRHS f g w ε r₂ θ ≠ 0 :=
      (hang_bd ε r₂ θ hε hr₂).1.trans_lt (by norm_num) |>.ne
    have hrhs₁ : regularizedThetaReparamRHS f g w ε r₁ θ = (ε * r₁ * Real.sin θ * A₁) / D₁ := by
      simp only [regularizedThetaReparamRHS_apply, regularizedRadialRHS_apply,
        regularizedAngularRHS_apply] at hang₁ ⊢
      rw [div_eq_div_iff hang₁ (by linarith)]; dsimp [D₁, A₁]
      field_simp [(hrmin.trans_le hr₁.1).ne']; ring
    have hrhs₂ : regularizedThetaReparamRHS f g w ε r₂ θ = (ε * r₂ * Real.sin θ * A₂) / D₂ := by
      simp only [regularizedThetaReparamRHS_apply, regularizedRadialRHS_apply,
        regularizedAngularRHS_apply] at hang₂ ⊢
      rw [div_eq_div_iff hang₂ (by linarith)]; dsimp [D₂, A₂]
      field_simp [(hrmin.trans_le hr₂.1).ne']; ring
    have hu₁ : |ε * r₁ * Real.sin θ * A₁| ≤ ε₁ * rmax * MA := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |ε| * |r₁| * |Real.sin θ| * |A₁| ≤ ε₁ * rmax * 1 * MA := by
            gcongr
            · exact abs_le.mpr ⟨by linarith [hr₁.1], hr₁.2⟩
            · exact Real.abs_sin_le_one θ
            · exact hMA_bd r₁ θ hr₁
        _ = ε₁ * rmax * MA := by ring
    have hdu : |ε * r₁ * Real.sin θ * A₁ - ε * r₂ * Real.sin θ * A₂| ≤
        ε₁ * (MA + rmax * MdA) * |r₁ - r₂| := by
      rw [show ε * r₁ * Real.sin θ * A₁ - ε * r₂ * Real.sin θ * A₂ =
          (ε * Real.sin θ) * ((r₁ - r₂) * A₁ + r₂ * (A₁ - A₂)) by ring, abs_mul]
      have hs1 : |ε * Real.sin θ| ≤ ε₁ := by
        rw [abs_mul]; calc |ε| * |Real.sin θ| ≤ ε₁ * 1 := by gcongr; exact Real.abs_sin_le_one θ
          _ = ε₁ := mul_one _
      have hs2 : |(r₁ - r₂) * A₁ + r₂ * (A₁ - A₂)| ≤ (MA + rmax * MdA) * |r₁ - r₂| := by
        calc |_ + _| ≤ |r₁ - r₂| * |A₁| + |r₂| * |A₁ - A₂| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |r₁ - r₂| * MA + rmax * (MdA * |r₁ - r₂|) := by
              gcongr
              · exact hMA_bd r₁ θ hr₁
              · exact abs_le.mpr ⟨by linarith [hr₂.1], hr₂.2⟩
              · exact hMdA_lip θ r₁ hr₁ r₂ hr₂
          _ = (MA + rmax * MdA) * |r₁ - r₂| := by ring
      exact (mul_le_mul hs1 hs2 (abs_nonneg _) hε₁.le).trans_eq (by ring)
    rw [hrhs₁, hrhs₂]
    exact reg_quot_lip (half_pos hrmin) (by positivity) (by positivity) (by positivity)
      (by positivity) (abs_nonneg _) hD₁ hD₂ hu₁ hD₁_ub hdu hD_diff
  · intro ε θ hε r₁ hr₁ r₂ hr₂
    obtain ⟨hD₁, hD₂, hD₁_ub, hD_diff⟩ := hD_aux hε hr₁ hr₂
    set A₁ := regularizedPerturbation f g w r₁ θ; set A₂ := regularizedPerturbation f g w r₂ θ
    have hu₁ : |-(Real.sin θ * Real.cos θ * A₁ ^ 2)| ≤ MA ^ 2 := by
      rw [abs_neg, abs_mul, abs_mul, abs_pow]
      calc |Real.sin θ| * |Real.cos θ| * |A₁| ^ 2 ≤ 1 * 1 * MA ^ 2 := by
            gcongr
            · exact Real.abs_sin_le_one θ
            · exact Real.abs_cos_le_one θ
            · exact hMA_bd r₁ θ hr₁
        _ = MA ^ 2 := by ring
    have hdu : |-(Real.sin θ * Real.cos θ * A₁ ^ 2) - -(Real.sin θ * Real.cos θ * A₂ ^ 2)| ≤
        2 * MA * MdA * |r₁ - r₂| := by
      rw [show -(Real.sin θ * Real.cos θ * A₁ ^ 2) - -(Real.sin θ * Real.cos θ * A₂ ^ 2) =
          -(Real.sin θ * Real.cos θ) * (A₁ + A₂) * (A₁ - A₂) by ring,
        abs_mul, abs_mul, abs_neg, abs_mul]
      calc |Real.sin θ| * |Real.cos θ| * |A₁ + A₂| * |A₁ - A₂| ≤
            1 * 1 * (2 * MA) * (MdA * |r₁ - r₂|) := by
            gcongr
            · exact Real.abs_sin_le_one θ
            · exact Real.abs_cos_le_one θ
            · linarith [abs_add_le A₁ A₂, hMA_bd r₁ θ hr₁, hMA_bd r₂ θ hr₂]
            · exact hMdA_lip θ r₁ hr₁ r₂ hr₂
        _ = 2 * MA * MdA * |r₁ - r₂| := by ring
    rw [regularizedRemainder_apply, regularizedRemainder_apply]
    exact reg_quot_lip (half_pos hrmin) (sq_nonneg MA) (by positivity) (by positivity)
      (by positivity) (abs_nonneg _) hD₁ hD₂ hu₁ hD₁_ub hdu hD_diff

/-- Joint continuity of the regularized perturbation $(r, \theta) \mapsto A_w(r, \theta)$. -/
lemma reg_continuous_perturbation (f g : ℝ[X]) {w : ℝ} (hw : 0 < w) :
    Continuous (fun p : ℝ × ℝ ↦ regularizedPerturbation f g w p.1 p.2) := by
  simp_rw [regularizedPerturbation_apply]
  exact ((f.continuous.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))).mul
    (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).add
    (((regularizedSign_continuous hw).comp (continuous_fst.mul
      (Real.continuous_sin.comp continuous_snd))).mul
      (g.continuous.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))))

/-- Continuity of `regularizedThetaReparamRHS` on `[rmin, rmax] × ℝ` when angular velocity stays
nonzero. -/
lemma reg_continuousOn_thetaReparamRHS {f g : ℝ[X]} {w ε rmin rmax : ℝ} (hw : 0 < w)
    (hrmin : 0 < rmin)
    (hang_ne : ∀ r ∈ Set.Icc rmin rmax, ∀ θ : ℝ, regularizedAngularRHS f g w ε r θ ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ regularizedThetaReparamRHS f g w ε p.1 p.2)
      (Set.Icc rmin rmax ×ˢ Set.univ) := by
  have hpert := reg_continuous_perturbation f g hw
  have hrad : Continuous (fun p : ℝ × ℝ ↦ regularizedRadialRHS f g w ε p.1 p.2) := by
    simp_rw [regularizedRadialRHS_apply]
    exact (continuous_const.mul (Real.continuous_sin.comp continuous_snd)).mul hpert
  have hang : ContinuousOn (fun p : ℝ × ℝ ↦ regularizedAngularRHS f g w ε p.1 p.2)
      (Set.Icc rmin rmax ×ˢ Set.univ) := by
    simp_rw [regularizedAngularRHS_apply]
    exact continuousOn_const.sub (((continuousOn_const.div
      (continuousOn_fst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Set.Icc rmin rmax ×ˢ Set.univ))
      fun p hp ↦ (hrmin.trans_le hp.1.1).ne').mul
      (Real.continuous_cos.comp continuous_snd).continuousOn).mul hpert.continuousOn)
  simp_rw [regularizedThetaReparamRHS_apply]
  exact hrad.continuousOn.div hang fun p hp ↦ hang_ne p.1 hp.1 p.2

/-- Promotes a two-zone periodic solution of `regularizedThetaReparamRHS` to a everywhere-$C^1$
`IsRegularizedRadialSol`. -/
lemma isRegularizedRadialSol_of_twoZonePeriodicSol {f g : ℝ[X]} {w ε rmin rmax : ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ regularizedThetaReparamRHS f g w ε p.1 p.2)
      (Set.Icc rmin rmax ×ˢ Set.univ))
    {ρ : ℝ → ℝ} (hmem : ∀ θ : ℝ, ρ θ ∈ Set.Icc rmin rmax)
    (htz : IsTwoZonePeriodicSol (fun ε θ r ↦ regularizedThetaReparamRHS f g w ε r θ)
      (fun ε θ r ↦ regularizedThetaReparamRHS f g w ε r θ) Real.pi (2 * Real.pi) ε ρ) :
    IsRegularizedRadialSol f g w ε ρ := by
  let G : ℝ → ℝ := fun θ ↦ regularizedThetaReparamRHS f g w ε (ρ θ) θ
  have hG_c : Continuous G := by
    change Continuous ((fun p : ℝ × ℝ ↦ regularizedThetaReparamRHS f g w ε p.1 p.2) ∘
      fun θ ↦ (ρ θ, θ))
    exact hG_cont.comp_continuous (htz.1.prodMk continuous_id) fun θ ↦ ⟨hmem θ, Set.mem_univ θ⟩
  have hG_per : ∀ θ : ℝ, G (θ + 2 * Real.pi) = G θ := fun θ ↦ by
    dsimp only [G]
    rw [htz.2.2.2 θ]
    simp only [regularizedThetaReparamRHS_apply, regularizedRadialRHS_apply,
      regularizedAngularRHS_apply, regularizedPerturbation_apply, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  have hftc_0_2pi : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ρ θ - ρ 0 = ∫ s in (0 : ℝ)..θ, G s := fun θ hθ ↦ by
    rcases le_or_gt θ Real.pi with hle | hgt
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1 htz.1.continuousOn
        (fun s hs ↦ htz.2.1 s ⟨hs.1, hs.2.trans_le hle⟩) (hG_c.intervalIntegrable 0 θ)).symm
    · have h1 := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
        htz.1.continuousOn htz.2.1 (hG_c.intervalIntegrable 0 Real.pi)).symm
      have h2 := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hgt.le
        htz.1.continuousOn (fun s hs ↦ htz.2.2.1 s ⟨hs.1, hs.2.trans_le hθ.2⟩)
        (hG_c.intervalIntegrable Real.pi θ)).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hG_c.intervalIntegrable 0 Real.pi) (hG_c.intervalIntegrable Real.pi θ)]
      linarith
  let F : ℝ → ℝ := fun θ ↦ ρ 0 + ∫ s in (0 : ℝ)..θ, G s
  have hF_deriv : ∀ θ : ℝ, HasDerivAt F (G θ) θ := fun θ ↦ by
    have hp := intervalIntegral.integral_hasDerivAt_right (hG_c.intervalIntegrable 0 θ)
      (hG_c.stronglyMeasurableAtFilter volume (𝓝 θ)) hG_c.continuousAt
    simpa [F] using hp.const_add (ρ 0)
  have hF_per : ∀ θ : ℝ, F (θ + 2 * Real.pi) = F θ := fun θ ↦ by
    have h2pi_int : ∫ s in (0 : ℝ)..(2 * Real.pi), G s = 0 := by
      have h1 := hftc_0_2pi (2 * Real.pi) ⟨by positivity, le_rfl⟩
      have h2 := htz.2.2.2 0; rw [zero_add] at h2; linarith
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hG_c.intervalIntegrable 0 θ) (hG_c.intervalIntegrable θ (θ + 2 * Real.pi))
    have hcomp := intervalIntegral.integral_comp_add_right G θ (a := 0) (b := 2 * Real.pi)
    have hcongr : (∫ s in (0 : ℝ)..(2 * Real.pi), G (s + θ)) =
        ∫ s in (0 : ℝ)..(2 * Real.pi), G s := by
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hG_c.intervalIntegrable 0 (2 * Real.pi))
        (hG_c.intervalIntegrable (2 * Real.pi) (2 * Real.pi + θ))
      have htail : (∫ s in (2 * Real.pi)..(2 * Real.pi + θ), G s) = ∫ s in (0 : ℝ)..θ, G s := by
        have hsub := intervalIntegral.integral_comp_add_right G (2 * Real.pi) (a := 0) (b := θ)
        have hcg : (∫ s in (0 : ℝ)..θ, G (s + 2 * Real.pi)) = ∫ s in (0 : ℝ)..θ, G s :=
          intervalIntegral.integral_congr fun s _ ↦ hG_per s
        rw [zero_add, hcg] at hsub; simpa [add_comm] using hsub.symm
      have hcomp0 := intervalIntegral.integral_comp_add_right G θ (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) θ] at hcomp0
      rw [add_comm (2 * Real.pi) θ] at hadd2 htail
      linarith [hadj, hadd2, htail, hcomp0]
    rw [zero_add, add_comm] at hcomp
    dsimp [F]; linarith [hadj, hcomp, hcongr, h2pi_int]
  have hρ_eq_F : ρ = F := funext fun θ ↦ by
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let s : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hs : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by have := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp [s]; linarith,
       by have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          dsimp [s]; linarith⟩
    rw [show θ = s + (k : ℝ) * (2 * Real.pi) by dsimp [s]; ring,
      periodic_int_shift ρ htz.2.2.2 k s, periodic_int_shift F hF_per k s]
    have := hftc_0_2pi s hs; dsimp [F]; linarith
  refine ⟨htz.1, fun θ ↦ ?_, htz.2.2.2⟩
  have hG_eq : G θ = regularizedThetaReparamRHS f g w ε (F θ) θ := by dsimp [G]; rw [hρ_eq_F]
  rw [hρ_eq_F]; exact (hF_deriv θ).congr_deriv hG_eq

/-! ### 2. Smooth-Lipschitz Averaging, Regularized Derivative, and Radial Uniqueness -/

/-- Uniform bound on `regularizedRemainder` over the annulus `[rmin, rmax]`. -/
lemma regularizedRemainder_bound {f g : ℝ[X]} {w rmin rmax ε MA : ℝ}
    (hrmin : 0 < rmin)
    (hMA_bd : ∀ r θ : ℝ, r ∈ Set.Icc rmin rmax → |regularizedPerturbation f g w r θ| ≤ MA)
    (hden : ∀ r ∈ Set.Icc rmin rmax, ∀ θ : ℝ,
      rmin / 2 ≤ r + ε * Real.cos θ * regularizedPerturbation f g w r θ)
    {θ r : ℝ} (hr : r ∈ Set.Icc rmin rmax) :
    |regularizedRemainder f g w ε r θ| ≤ MA ^ 2 / (rmin / 2) := by
  rw [regularizedRemainder_apply, abs_div, abs_neg, abs_mul, abs_mul, abs_pow]
  have hnum : |Real.sin θ| * |Real.cos θ| * |regularizedPerturbation f g w r θ| ^ 2 ≤ MA ^ 2 := by
    calc |Real.sin θ| * |Real.cos θ| * |regularizedPerturbation f g w r θ| ^ 2
        ≤ 1 * 1 * MA ^ 2 := by
          gcongr
          · exact Real.abs_sin_le_one θ
          · exact Real.abs_cos_le_one θ
          · exact hMA_bd r θ hr
      _ = MA ^ 2 := by ring
  exact div_le_div₀ (sq_nonneg _) hnum (half_pos hrmin) ((hden r hr θ).trans (le_abs_self _))

private lemma sin_eq_const_finite_Icc (c : ℝ) :
    (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {θ : ℝ | Real.sin θ = c}).Finite := by
  have hsub : ∀ s : Set ℝ, (∀ x ∈ s, ∀ y ∈ s, Real.sin x = Real.sin y → x = y) →
      (s ∩ {θ : ℝ | Real.sin θ = c}).Finite := fun s hs ↦
    Set.Subsingleton.finite fun x hx y hy ↦ hs x hx.1 y hy.1 (hx.2.trans hy.2.symm)
  have h1 : (Set.Icc (0 : ℝ) (Real.pi / 2) ∩ {θ : ℝ | Real.sin θ = c}).Finite :=
    hsub _ fun x hx y hy hxy ↦ Real.strictMonoOn_sin.injOn
      ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩ ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩ hxy
  have h2 : (Set.Icc (Real.pi / 2) (3 * Real.pi / 2) ∩ {θ : ℝ | Real.sin θ = c}).Finite :=
    hsub _ fun x hx y hy hxy ↦ by
      have hm1 : Real.pi - x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hm2 : Real.pi - y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
      linarith [Real.strictMonoOn_sin.injOn hm1 hm2
        (by rw [Real.sin_pi_sub, Real.sin_pi_sub, hxy])]
  have h3 : (Set.Icc (3 * Real.pi / 2) (2 * Real.pi) ∩ {θ : ℝ | Real.sin θ = c}).Finite :=
    hsub _ fun x hx y hy hxy ↦ by
      have hm1 : x - 2 * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩
      have hm2 : y - 2 * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hy.1], by linarith [hy.2, Real.pi_pos]⟩
      linarith [Real.strictMonoOn_sin.injOn hm1 hm2
        (by rw [Real.sin_sub_two_pi, Real.sin_sub_two_pi, hxy])]
  refine ((h1.union h2).union h3).subset fun θ hθ ↦ ?_
  rcases le_total θ (Real.pi / 2) with hle1 | hge1
  · exact Or.inl (Or.inl ⟨⟨hθ.1.1, hle1⟩, hθ.2⟩)
  · rcases le_total θ (3 * Real.pi / 2) with hle2 | hge2
    · exact Or.inl (Or.inr ⟨⟨hge1, hle2⟩, hθ.2⟩)
    · exact Or.inr ⟨⟨hge2, hθ.1.2⟩, hθ.2⟩

private def regDA_smooth (f : ℝ[X]) (r θ : ℝ) : ℝ :=
  (f.derivative.eval (r * Real.cos θ) * Real.cos θ) * (r * Real.sin θ) +
    f.eval (r * Real.cos θ) * Real.sin θ

private def regDF_plus (f g : ℝ[X]) (θ r : ℝ) : ℝ :=
  Real.sin θ * (regDA_smooth f r θ + g.derivative.eval (r * Real.cos θ) * Real.cos θ)

private def regDF_minus (f g : ℝ[X]) (θ r : ℝ) : ℝ :=
  Real.sin θ * (regDA_smooth f r θ - g.derivative.eval (r * Real.cos θ) * Real.cos θ)

private def regDF_mid (f g : ℝ[X]) (w θ r : ℝ) : ℝ :=
  Real.sin θ * (regDA_smooth f r θ + (Real.sin θ / w) * g.eval (r * Real.cos θ) +
    (r * Real.sin θ / w) * (g.derivative.eval (r * Real.cos θ) * Real.cos θ))

private def regDF (f g : ℝ[X]) (w r θ : ℝ) : ℝ :=
  if r * Real.sin θ < -w then regDF_minus f g θ r
  else if r * Real.sin θ ≤ w then regDF_mid f g w θ r
  else regDF_plus f g θ r

private lemma regDF_eq_minus_of_lt {f g : ℝ[X]} {w r θ : ℝ} (h : r * Real.sin θ < -w) :
    regDF f g w r θ = regDF_minus f g θ r := by simp [regDF, h]

private lemma regDF_eq_mid_of_abs_lt {f g : ℝ[X]} {w r θ : ℝ} (h : |r * Real.sin θ| < w) :
    regDF f g w r θ = regDF_mid f g w θ r := by
  have hab := abs_lt.mp h; simp [regDF, not_lt.mpr hab.1.le, hab.2.le]

private lemma regDF_eq_plus_of_gt {f g : ℝ[X]} {w r θ : ℝ} (hw : 0 < w) (h : w < r * Real.sin θ) :
    regDF f g w r θ = regDF_plus f g θ r := by
  have h1 : ¬ r * Real.sin θ < -w := by linarith
  have h2 : ¬ r * Real.sin θ ≤ w := by linarith
  simp [regDF, h1, h2]

private lemma regDF_branches_cont (f g : ℝ[X]) (w : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ regDF_plus f g p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ regDF_minus f g p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ regDF_mid f g w p.1 p.2) := by
  have hcos : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have hsin : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  have hrc : Continuous (fun p : ℝ × ℝ ↦ p.2 * Real.cos p.1) := continuous_snd.mul hcos
  have hrs : Continuous (fun p : ℝ × ℝ ↦ p.2 * Real.sin p.1) := continuous_snd.mul hsin
  have hDA : Continuous (fun p : ℝ × ℝ ↦ regDA_smooth f p.2 p.1) :=
    (((f.derivative.continuous.comp hrc).mul hcos).mul hrs).add ((f.continuous.comp hrc).mul hsin)
  have hdg : Continuous (fun p : ℝ × ℝ ↦ g.derivative.eval (p.2 * Real.cos p.1) * Real.cos p.1) :=
    (g.derivative.continuous.comp hrc).mul hcos
  refine ⟨hsin.mul (hDA.add hdg), hsin.mul (hDA.sub hdg), ?_⟩
  exact hsin.mul ((hDA.add ((hsin.div_const w).mul (g.continuous.comp hrc))).add
    ((hrs.div_const w).mul hdg))

private lemma measurable_regDF (f g : ℝ[X]) (w r : ℝ) :
    Measurable (fun θ : ℝ ↦ regDF f g w r θ) := by
  obtain ⟨hp, hm, h0⟩ := regDF_branches_cont f g w
  have hrs : Continuous (fun θ : ℝ ↦ r * Real.sin θ) := continuous_const.mul Real.continuous_sin
  exact Measurable.ite (hrs.measurable measurableSet_Iio)
    (hm.comp (continuous_id.prodMk continuous_const)).measurable
    (Measurable.ite (hrs.measurable measurableSet_Iic)
      (h0.comp (continuous_id.prodMk continuous_const)).measurable
      (hp.comp (continuous_id.prodMk continuous_const)).measurable)

private lemma regAvgIntegrand_hasDerivAt_of_abs_ne (f g : ℝ[X]) {w r θ : ℝ} (hw : 0 < w)
    (hne : |r * Real.sin θ| ≠ w) :
    HasDerivAt (fun t ↦ regularizedAvgIntegrand f g w t θ) (regDF f g w r θ) r := by
  have hc : HasDerivAt (fun t : ℝ ↦ t * Real.cos θ) (1 * Real.cos θ) r :=
    (hasDerivAt_id r).mul_const _
  have hs : HasDerivAt (fun t : ℝ ↦ t * Real.sin θ) (1 * Real.sin θ) r :=
    (hasDerivAt_id r).mul_const _
  have hf1 := (f.hasDerivAt (r * Real.cos θ)).comp r hc
  have hg1 := (g.hasDerivAt (r * Real.cos θ)).comp r hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [regDF_eq_mid_of_abs_lt hlt]
    have hd := ((hf1.mul hs).add ((hs.div_const w).mul hg1)).const_mul (Real.sin θ)
    have hopen : IsOpen {t : ℝ | |t * Real.sin θ| < w} :=
      isOpen_Iio.preimage ((continuous_id.mul continuous_const).abs)
    refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hlt)
      fun t ht ↦ ?_)).congr_deriv (by dsimp [regDF_mid, regDA_smooth]; ring)
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, regularizedAvgIntegrand_apply,
      regularizedPerturbation_apply, regularizedSign_eq_div_of_abs_le ht.le]
  · rcases lt_or_gt_of_ne (abs_pos.mp (hw.trans hgt)) with hneg | hpos
    · rw [abs_of_neg hneg] at hgt
      have hlt : r * Real.sin θ < -w := by linarith
      rw [regDF_eq_minus_of_lt hlt]
      have hd := ((hf1.mul hs).add (hg1.const_mul (-1))).const_mul (Real.sin θ)
      have hopen : IsOpen {t : ℝ | t * Real.sin θ < -w} :=
        isOpen_Iio.preimage (continuous_id.mul continuous_const)
      refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hlt)
        fun t ht ↦ ?_)).congr_deriv (by dsimp [regDF_minus, regDA_smooth]; ring)
      simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, regularizedAvgIntegrand_apply,
        regularizedPerturbation_apply, regularizedSign_eq_neg_one_of_le hw ht.le]
    · rw [abs_of_pos hpos] at hgt
      rw [regDF_eq_plus_of_gt hw hgt]
      have hd := ((hf1.mul hs).add (hg1.const_mul 1)).const_mul (Real.sin θ)
      have hopen : IsOpen {t : ℝ | w < t * Real.sin θ} :=
        isOpen_Ioi.preimage (continuous_id.mul continuous_const)
      refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hgt)
        fun t ht ↦ ?_)).congr_deriv (by dsimp [regDF_plus, regDA_smooth]; ring)
      simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, regularizedAvgIntegrand_apply,
        regularizedPerturbation_apply, regularizedSign_eq_one_of_le hw ht.le]

private lemma regAvgIntegrand_deriv_integral_eq {f g : ℝ[X]} {w a f' : ℝ} (hw : 0 < w)
    (ha_pos : 0 < a) (hd : HasDerivAt (regularizedAveragedFunc f g w) f' a) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), regDF f g w a θ = f' := by
  obtain ⟨_, _, _, _, MdA, _, _, _, _, _, _, _, hMdA_lip, _⟩ :=
    exists_reg_annulus_bounds f g hw (half_pos ha_pos) (by linarith : a / 2 < 3 * a / 2)
  let q : ℝ → ℝ → ℝ := fun t θ ↦
    (regularizedAvgIntegrand f g w t θ - regularizedAvgIntegrand f g w a θ) / (t - a)
  have hq_cont : ∀ t : ℝ, Continuous (q t) := fun t ↦ by
    simp only [q, regularizedAvgIntegrand_apply]
    exact ((Real.continuous_sin.mul ((reg_continuous_perturbation f g hw).comp
      (continuous_const.prodMk continuous_id))).sub
      (Real.continuous_sin.mul ((reg_continuous_perturbation f g hw).comp
        (continuous_const.prodMk continuous_id)))).div_const _
  have hmeas : ∀ᶠ t in 𝓝[≠] a,
      AEStronglyMeasurable (q t) (volume.restrict (Ι (0 : ℝ) (2 * Real.pi))) :=
    Filter.Eventually.of_forall fun t ↦ (hq_cont t).aestronglyMeasurable
  have hbound : ∀ᶠ t in 𝓝[≠] a, ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) → ‖q t θ‖ ≤ MdA := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a (half_pos ha_pos)),
      self_mem_nhdsWithin] with t ht ht_ne
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_mem : t ∈ Set.Icc (a / 2) (3 * a / 2) := ⟨by linarith, by linarith⟩
    have ha_mem : a ∈ Set.Icc (a / 2) (3 * a / 2) := ⟨by linarith, by linarith⟩
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    rw [Real.norm_eq_abs]; dsimp only [q]
    rw [regularizedAvgIntegrand_apply, regularizedAvgIntegrand_apply, ← mul_sub, abs_div, abs_mul]
    have hnum : |Real.sin θ| * |regularizedPerturbation f g w t θ -
        regularizedPerturbation f g w a θ| ≤ MdA * |t - a| :=
      (mul_le_mul (Real.abs_sin_le_one θ) (hMdA_lip θ t ht_mem a ha_mem) (abs_nonneg _)
        zero_le_one).trans_eq (by ring)
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ht_ne))).mpr hnum
  let E : Set ℝ := (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {θ : ℝ | Real.sin θ = w / a}) ∪
    (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {θ : ℝ | Real.sin θ = -(w / a)})
  have hE_fin : E.Finite :=
    (sin_eq_const_finite_Icc (w / a)).union (sin_eq_const_finite_Icc (-(w / a)))
  have hlim : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) →
      Tendsto (fun t ↦ q t θ) (𝓝[≠] a) (𝓝 (regDF f g w a θ)) := by
    have hE_ae : ∀ᵐ θ ∂volume, θ ∉ E :=
      ae_iff.mpr (by simpa using hE_fin.measure_zero volume)
    filter_upwards [hE_ae] with θ hθ_notE hθ_Ioc
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ_Ioc
    have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := Set.Ioc_subset_Icc_self hθ_Ioc
    have hne : |a * Real.sin θ| ≠ w := fun heq ↦ by
      rcases abs_eq hw.le |>.mp heq with h1 | h2
      · exact hθ_notE
          (Or.inl ⟨hθ_Icc, by rw [Set.mem_ofPred_eq, eq_div_iff ha_pos.ne']; linarith⟩)
      · exact hθ_notE
          (Or.inr ⟨hθ_Icc, by rw [Set.mem_ofPred_eq, ← neg_div, eq_div_iff ha_pos.ne']; linarith⟩)
    refine (hasDerivAt_iff_tendsto_slope.mp
      (regAvgIntegrand_hasDerivAt_of_abs_ne f g hw hne)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [slope_def_field]
  have htend := (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ MdA) hmeas hbound intervalIntegrable_const hlim).const_mul (1 / (2 * Real.pi))
  have htend_slope : Tendsto (slope (regularizedAveragedFunc f g w) a) (𝓝[≠] a)
      (𝓝 ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), regDF f g w a θ)) := by
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht_ne
    have hi_t : IntervalIntegrable (fun θ ↦ regularizedAvgIntegrand f g w t θ) volume
        0 (2 * Real.pi) := by
      simp_rw [regularizedAvgIntegrand_apply]
      exact (Real.continuous_sin.mul ((reg_continuous_perturbation f g hw).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hi_a : IntervalIntegrable (fun θ ↦ regularizedAvgIntegrand f g w a θ) volume
        0 (2 * Real.pi) := by
      simp_rw [regularizedAvgIntegrand_apply]
      exact (Real.continuous_sin.mul ((reg_continuous_perturbation f g hw).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hsub : (∫ θ in (0 : ℝ)..(2 * Real.pi), q t θ) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), regularizedAvgIntegrand f g w t θ) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi), regularizedAvgIntegrand f g w a θ) / (t - a) := by
      dsimp only [q]; simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hi_t hi_a,
        ← div_eq_mul_inv]
    rw [hsub, slope_def_field, regularizedAveragedFunc_def, regularizedAveragedFunc_def]
    field_simp [Real.pi_ne_zero, sub_ne_zero.mpr ht_ne]
  exact tendsto_nhds_unique htend_slope (hasDerivAt_iff_tendsto_slope.mp hd)

private lemma hmvt_branch {f g : ℝ[X]} {w a δu η : ℝ} (hw : 0 < w) (_hη : 0 ≤ η)
    (h_uc_p : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r ∈ Set.Icc (a - δu) (a + δu),
      |regDF_plus f g θ r - regDF_plus f g θ a| ≤ η)
    (h_uc_m : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r ∈ Set.Icc (a - δu) (a + δu),
      |regDF_minus f g θ r - regDF_minus f g θ a| ≤ η)
    (h_uc_0 : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r ∈ Set.Icc (a - δu) (a + δu),
      |regDF_mid f g w θ r - regDF_mid f g w θ a| ≤ η)
    {n₀ : ℕ} (hδu_n : δu < 1 / ((n₀ : ℝ) + 1))
    {θ r₁ r₂ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi))
    (hnot : 1 / ((n₀ : ℝ) + 1) < abs (|a * Real.sin θ| - w))
    (hr₁ : r₁ ∈ Set.Icc (a - δu) (a + δu)) (hr₂ : r₂ ∈ Set.Icc (a - δu) (a + δu)) :
    |regularizedAvgIntegrand f g w r₁ θ - regularizedAvgIntegrand f g w r₂ θ -
      regDF f g w a θ * (r₁ - r₂)| ≤ η * |r₁ - r₂| := by
  have ha_mem : a ∈ Set.Icc (a - δu) (a + δu) := by
    have hδ : 0 ≤ δu := by linarith [hr₁.1, hr₁.2]
    exact ⟨by linarith, by linarith⟩
  have hmvt : ∀ (hder : ∀ r ∈ Set.Icc (a - δu) (a + δu),
        HasDerivAt (fun x ↦ regularizedAvgIntegrand f g w x θ) (regDF f g w r θ) r)
      (hbd : ∀ r ∈ Set.Icc (a - δu) (a + δu), |regDF f g w r θ - regDF f g w a θ| ≤ η),
      |regularizedAvgIntegrand f g w r₁ θ - regularizedAvgIntegrand f g w r₂ θ -
        regDF f g w a θ * (r₁ - r₂)| ≤ η * |r₁ - r₂| := fun hder hbd ↦ by
    have h := (convex_Icc (a - δu) (a + δu)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ regularizedAvgIntegrand f g w r θ - regDF f g w a θ * r)
      (f' := fun r ↦ regDF f g w r θ - regDF f g w a θ)
      (fun r hr ↦ ((hder r hr).sub
        ((hasDerivAt_id r).const_mul _ |>.congr_deriv (by ring))).hasDerivWithinAt)
      (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hbd r hr) hr₂ hr₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have hrew : (regularizedAvgIntegrand f g w r₁ θ - regDF f g w a θ * r₁) -
        (regularizedAvgIntegrand f g w r₂ θ - regDF f g w a θ * r₂) =
        regularizedAvgIntegrand f g w r₁ θ - regularizedAvgIntegrand f g w r₂ θ -
          regDF f g w a θ * (r₁ - r₂) := by ring
    rwa [hrew] at h
  have hdiff_le : ∀ r ∈ Set.Icc (a - δu) (a + δu),
      |r * Real.sin θ - a * Real.sin θ| < 1 / ((n₀ : ℝ) + 1) := fun r hr ↦ by
    rw [← sub_mul, abs_mul]
    calc |r - a| * |Real.sin θ| ≤ δu * 1 :=
          mul_le_mul (abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (Real.abs_sin_le_one θ) (abs_nonneg _) (by linarith [hr.1, hr.2])
      _ < 1 / ((n₀ : ℝ) + 1) := by linarith
  rcases lt_abs.mp hnot with h1 | h2
  · have hbig : w + 1 / ((n₀ : ℝ) + 1) < |a * Real.sin θ| := by linarith
    have hab_pos : 0 < |a * Real.sin θ| :=
      by linarith [hw, show (0 : ℝ) < 1 / ((n₀ : ℝ) + 1) by positivity]
    rcases lt_or_gt_of_ne (abs_pos.mp hab_pos) with hneg | hpos
    · rw [abs_of_neg hneg] at hbig
      have hr_neg : ∀ r ∈ Set.Icc (a - δu) (a + δu), r * Real.sin θ < -w := fun r hr ↦ by
        linarith [(abs_lt.mp (hdiff_le r hr)).2]
      refine hmvt (fun r hr ↦ regAvgIntegrand_hasDerivAt_of_abs_ne f g hw ?_) fun r hr ↦ ?_
      · rw [abs_of_neg (by linarith [hr_neg r hr])]; linarith [hr_neg r hr]
      · rw [regDF_eq_minus_of_lt (hr_neg r hr), regDF_eq_minus_of_lt (hr_neg a ha_mem)]
        exact h_uc_m θ hθ r hr
    · rw [abs_of_pos hpos] at hbig
      have hr_pos : ∀ r ∈ Set.Icc (a - δu) (a + δu), w < r * Real.sin θ := fun r hr ↦ by
        linarith [(abs_lt.mp (hdiff_le r hr)).1]
      refine hmvt (fun r hr ↦ regAvgIntegrand_hasDerivAt_of_abs_ne f g hw ?_) fun r hr ↦ ?_
      · rw [abs_of_pos (hw.trans (hr_pos r hr))]; exact (hr_pos r hr).ne'
      · rw [regDF_eq_plus_of_gt hw (hr_pos r hr), regDF_eq_plus_of_gt hw (hr_pos a ha_mem)]
        exact h_uc_p θ hθ r hr
  · have hsmall : |a * Real.sin θ| < w - 1 / ((n₀ : ℝ) + 1) := by linarith
    have hr_lt : ∀ r ∈ Set.Icc (a - δu) (a + δu), |r * Real.sin θ| < w := fun r hr ↦ by
      have htri := abs_add_le (a * Real.sin θ) (r * Real.sin θ - a * Real.sin θ)
      rw [add_sub_cancel] at htri; linarith [hdiff_le r hr]
    refine hmvt (fun r hr ↦ regAvgIntegrand_hasDerivAt_of_abs_ne f g hw (hr_lt r hr).ne)
      fun r hr ↦ ?_
    rw [regDF_eq_mid_of_abs_lt (hr_lt r hr), regDF_eq_mid_of_abs_lt (hr_lt a ha_mem)]
    exact h_uc_0 θ hθ r hr

private lemma reg_bad_set_tendsto_zero (w a : ℝ) (hw : 0 < w) (ha_pos : 0 < a) :
    let S : ℕ → Set ℝ := fun n ↦
      Set.Ioc 0 (2 * Real.pi) ∩ {θ : ℝ | abs (|a * Real.sin θ| - w) ≤ 1 / ((n : ℝ) + 1)}
    (∀ n : ℕ, MeasurableSet (S n)) ∧
    Tendsto (fun n : ℕ ↦ volume.real (S n)) atTop (𝓝 0) := by
  intro S
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦ measurableSet_Ioc.inter
    (isClosed_Iic.preimage (((continuous_const.mul Real.continuous_sin).abs.sub
      continuous_const).abs) |>.measurableSet)
  have hS_anti : Antitone S := fun m n hmn θ hθ ↦ ⟨hθ.1, hθ.2.trans
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1))⟩
  have hIoc_fin : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := measure_Ioc_lt_top
  have hS0_ne : volume (S 0) ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt hIoc_fin).ne
  have hInter_zero : volume (⋂ n : ℕ, S n) = 0 := by
    let E : Set ℝ := (Set.Icc 0 (2 * Real.pi) ∩ {θ : ℝ | Real.sin θ = w / a}) ∪
      (Set.Icc 0 (2 * Real.pi) ∩ {θ : ℝ | Real.sin θ = -(w / a)})
    have hsub : (⋂ n : ℕ, S n) ⊆ E := fun θ hθ ↦ by
      rw [Set.mem_iInter] at hθ
      have h0 : abs (|a * Real.sin θ| - w) = 0 := le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ by
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          have hmem : abs (|a * Real.sin θ| - w) ≤ 1 / ((n : ℝ) + 1) := (hθ n).2
          linarith)
        (abs_nonneg _)
      have habs : |a * Real.sin θ| = w := sub_eq_zero.mp (abs_eq_zero.mp h0)
      have hIcc := Set.Ioc_subset_Icc_self (hθ 0).1
      rcases abs_eq hw.le |>.mp habs with h1 | h2
      · exact Or.inl ⟨hIcc, by rw [Set.mem_ofPred_eq, eq_div_iff ha_pos.ne']; linarith⟩
      · exact Or.inr ⟨hIcc, by rw [Set.mem_ofPred_eq, ← neg_div, eq_div_iff ha_pos.ne']; linarith⟩
    exact measure_mono_null hsub (((sin_eq_const_finite_Icc (w / a)).union
      (sin_eq_const_finite_Icc (-(w / a)))).measure_zero volume)
  have hS_lim : Tendsto (fun n : ℕ ↦ (volume (S n)).toReal) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hS_meas n).nullMeasurableSet) hS_anti
      ⟨0, hS0_ne⟩
    rw [hInter_zero] at ht
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  exact ⟨hS_meas, by simpa only [Measure.real_def] using hS_lim⟩

private lemma reg_uniqueness_contra {f g : ℝ[X]}
    {w a δmax δu εdom MdA MdF KR C₀ C₁ C₂ M_bad η f' ε : ℝ} {n₀ : ℕ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hw : 0 < w) (hδmax : 0 < δmax) (hrmin_pos : 0 < a - δmax) (hεdom : 0 < εdom)
    (hMdA : 0 ≤ MdA) (hMdF_nn : 0 ≤ MdF) (hKR : 0 ≤ KR)
    (hη_pos : 0 < η) (hC₀_pos : 0 < C₀) (hC₁_eq : C₁ = C₀ * (MdA + εdom * KR))
    (hC₂_eq : C₂ = MdF * C₁ * (2 * Real.pi) + KR * C₀) (hM_bad_eq : M_bad = MdA * C₀ + MdF)
    (hηC : η * C₀ = |f'| / 4) (hε_ne : 0 < |ε|) (hε_dom : |ε| < εdom)
    (hεC2 : |ε| * C₂ < |f'| / 4)
    (hSn₀_meas : MeasurableSet (Set.Ioc 0 (2 * Real.pi) ∩
      {θ : ℝ | abs (|a * Real.sin θ| - w) ≤ 1 / ((n₀ : ℝ) + 1)}))
    (hSn₀_bd : volume.real (Set.Ioc 0 (2 * Real.pi) ∩
      {θ : ℝ | abs (|a * Real.sin θ| - w) ≤ 1 / ((n₀ : ℝ) + 1)}) <
      (2 * Real.pi * |f'|) / (4 * (M_bad + 1)))
    (hδu_n : δu < 1 / ((n₀ : ℝ) + 1)) (hδu_half : δu < δmax / 2)
    (hMdA_lip : ∀ θ : ℝ, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
      |regularizedPerturbation f g w r₁ θ - regularizedPerturbation f g w r₂ θ| ≤ MdA * |r₁ - r₂|)
    (hang_den : ∀ ε r θ : ℝ, |ε| < εdom → r ∈ Set.Icc (a - δmax) (a + δmax) →
      regularizedAngularRHS f g w ε r θ ≠ 0 ∧
      r + ε * Real.cos θ * regularizedPerturbation f g w r θ ≠ 0)
    (hR_lip : ∀ ε θ, |ε| < εdom → ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
      |regularizedRemainder f g w ε r₁ θ - regularizedRemainder f g w ε r₂ θ| ≤ KR * |r₁ - r₂|)
    (hMdF_reg : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r ∈ Set.Icc (a - δmax) (a + δmax),
      |regDF f g w r θ| ≤ MdF)
    (h_uc_p : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r ∈ Set.Icc (a - δu) (a + δu),
      |regDF_plus f g θ r - regDF_plus f g θ a| ≤ η)
    (h_uc_m : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r ∈ Set.Icc (a - δu) (a + δu),
      |regDF_minus f g θ r - regDF_minus f g θ a| ≤ η)
    (h_uc_0 : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r ∈ Set.Icc (a - δu) (a + δu),
      |regDF_mid f g w θ r - regDF_mid f g w θ a| ≤ η)
    (hf'_eq : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), regDF f g w a θ = f')
    (hs₁ : IsRegularizedRadialSol f g w ε ρ₁) (hs₂ : IsRegularizedRadialSol f g w ε ρ₂)
    (hm₁ : ∀ θ : ℝ, ρ₁ θ ∈ Set.Icc (a - δu) (a + δu))
    (hm₂ : ∀ θ : ℝ, ρ₂ θ ∈ Set.Icc (a - δu) (a + δu))
    (hC₀_bd : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), |ρ₁ θ - ρ₂ θ| ≤ C₀ * |ρ₁ 0 - ρ₂ 0|) :
    ρ₁ 0 = ρ₂ 0 := by
  by_contra hzne
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by positivity
  let z₁ : ℝ := ρ₁ 0; let z₂ : ℝ := ρ₂ 0
  have hz_pos : 0 < |z₁ - z₂| := abs_pos.mpr (sub_ne_zero.mpr hzne)
  have hm₁_max : ∀ θ : ℝ, ρ₁ θ ∈ Set.Icc (a - δmax) (a + δmax) := fun θ ↦
    ⟨by linarith only [(hm₁ θ).1, hδu_half, hδmax], by linarith only [(hm₁ θ).2, hδu_half, hδmax]⟩
  have hm₂_max : ∀ θ : ℝ, ρ₂ θ ∈ Set.Icc (a - δmax) (a + δmax) := fun θ ↦
    ⟨by linarith only [(hm₂ θ).1, hδu_half, hδmax], by linarith only [(hm₂ θ).2, hδu_half, hδmax]⟩
  have ha_box : a ∈ Set.Icc (a - δmax) (a + δmax) :=
    ⟨by linarith only [hδmax], by linarith only [hδmax]⟩
  have hG_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax),
      regularizedThetaReparamRHS f g w ε r s =
        ε * regularizedAvgIntegrand f g w r s + ε ^ 2 * regularizedRemainder f g w ε r s :=
    fun s _ r hr ↦ regularizedThetaReparamRHS_eq_firstOrder_add_remainder
      (hrmin_pos.trans_le hr.1).ne' (hang_den ε r s hε_dom hr).2
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ regularizedThetaReparamRHS f g w ε p.1 p.2)
      (Set.Icc (a - δmax) (a + δmax) ×ˢ Set.univ) :=
    reg_continuousOn_thetaReparamRHS hw hrmin_pos fun r hr θ ↦ (hang_den ε r θ hε_dom hr).1
  have hF_lip : ∀ θ : ℝ, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
      |regularizedAvgIntegrand f g w r₁ θ - regularizedAvgIntegrand f g w r₂ θ| ≤
        MdA * |r₁ - r₂| := fun θ r₁ hr₁ r₂ hr₂ ↦ by
    rw [regularizedAvgIntegrand_apply, regularizedAvgIntegrand_apply, ← mul_sub, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one θ) (hMdA_lip θ r₁ hr₁ r₂ hr₂) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have hG_lip : ∀ θ ∈ Set.Icc (0 : ℝ) T,
      LipschitzOnWith (Real.toNNReal (|ε| * (MdA + εdom * KR)))
        (fun r ↦ regularizedThetaReparamRHS f g w ε r θ) (Set.Icc (a - δmax) (a + δmax)) :=
    fun θ hθ ↦ twoZone_G_lip (G := fun ε' θ' r' ↦ regularizedThetaReparamRHS f g w ε' r' θ')
      (F := fun θ' r' ↦ regularizedAvgIntegrand f g w r' θ')
      (R := fun ε' θ' r' ↦ regularizedRemainder f g w ε' r' θ')
      hεdom hMdA hKR (fun _ _ _ hε' _ hr ↦ regularizedThetaReparamRHS_eq_firstOrder_add_remainder
        (hrmin_pos.trans_le hr.1).ne' (hang_den _ _ _ hε' hr).2)
      (fun s _ ↦ hF_lip s) (fun ε' s hε' _ ↦ hR_lip ε' s hε') hε_dom hθ
  have hint_G : IntervalIntegrable (fun s ↦ regularizedThetaReparamRHS f g w ε (ρ₁ s) s -
      regularizedThetaReparamRHS f g w ε (ρ₂ s) s) volume 0 T :=
    ((hG_cont.comp (hs₁.1.continuousOn.prodMk continuousOn_id) fun s _ ↦
      ⟨hm₁_max s, Set.mem_univ s⟩).sub
      (hG_cont.comp (hs₂.1.continuousOn.prodMk continuousOn_id) fun s _ ↦
        ⟨hm₂_max s, Set.mem_univ s⟩)).intervalIntegrable_of_Icc hT.le
  have hshift : ∀ θ ∈ Set.Icc 0 T, |(ρ₁ θ - ρ₂ θ) - (z₁ - z₂)| ≤ |ε| * C₁ * T * |z₁ - z₂| :=
    fun θ hθ ↦ by
      have hftc : (ρ₁ θ - ρ₂ θ) - (z₁ - z₂) = ∫ s in (0 : ℝ)..θ,
          (regularizedThetaReparamRHS f g w ε (ρ₁ s) s -
            regularizedThetaReparamRHS f g w ε (ρ₂ s) s) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1 (hs₁.1.sub hs₂.1).continuousOn
          (fun s _ ↦ (hs₁.2.1 s).sub (hs₂.2.1 s)) (hint_G.mono_set (by
            rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le hθ.1]
            exact Set.Icc_subset_Icc_right hθ.2))).symm
      rw [hftc, ← Real.norm_eq_abs]
      calc ‖∫ s in (0 : ℝ)..θ, (regularizedThetaReparamRHS f g w ε (ρ₁ s) s -
            regularizedThetaReparamRHS f g w ε (ρ₂ s) s)‖
          ≤ (|ε| * C₁ * |z₁ - z₂|) * |θ - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
              rw [Set.uIoc_of_le hθ.1] at hs; rw [Real.norm_eq_abs]
              have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans hθ.2⟩
              have hl := (hG_lip s hsT).dist_le_mul (ρ₁ s) (hm₁_max s) (ρ₂ s) (hm₂_max s)
              rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hl
              exact hl.trans ((mul_le_mul_of_nonneg_left (hC₀_bd s hsT) (by positivity)).trans_eq
                (by rw [hC₁_eq]; ring))
        _ ≤ |ε| * C₁ * T * |z₁ - z₂| := by
            rw [sub_zero, abs_of_nonneg hθ.1]
            have hC₁_nn : 0 ≤ C₁ := by rw [hC₁_eq]; positivity
            have : 0 ≤ |ε| * C₁ := by positivity
            calc |ε| * C₁ * |z₁ - z₂| * θ ≤ |ε| * C₁ * |z₁ - z₂| * T := by gcongr; exact hθ.2
              _ = _ := by ring
  let Sn₀ := Set.Ioc 0 T ∩ {θ : ℝ | abs (|a * Real.sin θ| - w) ≤ 1 / ((n₀ : ℝ) + 1)}
  let h_int : ℝ → ℝ := fun θ ↦ regularizedAvgIntegrand f g w (ρ₁ θ) θ -
    regularizedAvgIntegrand f g w (ρ₂ θ) θ - regDF f g w a θ * (z₁ - z₂)
  have hIoc_fin : volume (Set.Ioc 0 T) < ⊤ := measure_Ioc_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hIoc_fin⟩
  have hdf_intOn : IntegrableOn (fun θ ↦ regDF f g w a θ * (z₁ - z₂)) (Set.Ioc 0 T) volume :=
    Integrable.of_bound ((measurable_regDF f g w a).mul_const _).aestronglyMeasurable
      (MdF * |z₁ - z₂|) ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun θ hθ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hMdF_reg θ (Set.Ioc_subset_Icc_self hθ) a ha_box)
            (abs_nonneg _)))
  have hF_c : Continuous (fun θ ↦ regularizedAvgIntegrand f g w (ρ₁ θ) θ -
      regularizedAvgIntegrand f g w (ρ₂ θ) θ) := by
    simp_rw [regularizedAvgIntegrand_apply]
    exact (Real.continuous_sin.mul ((reg_continuous_perturbation f g hw).comp
      (hs₁.1.prodMk continuous_id))).sub
      (Real.continuous_sin.mul ((reg_continuous_perturbation f g hw).comp
        (hs₂.1.prodMk continuous_id)))
  have hh_int : IntegrableOn h_int (Set.Ioc 0 T) volume :=
    (hF_c.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).sub hdf_intOn
  have hSn₀_meas' : MeasurableSet Sn₀ := by dsimp only [Sn₀, T]; exact hSn₀_meas
  have hsplit : (∫ θ in Set.Ioc 0 T, h_int θ) =
      (∫ θ in Sn₀, h_int θ) + (∫ θ in Set.Ioc 0 T \ Sn₀, h_int θ) := by
    have h := (integral_inter_add_sdiff hSn₀_meas' hh_int).symm
    rwa [Set.inter_eq_self_of_subset_right Set.inter_subset_left] at h
  have hM_bad_nn : 0 ≤ M_bad := by rw [hM_bad_eq]; positivity
  have hbad_int : |∫ θ in Sn₀, h_int θ| ≤ (T * |f'| / 4) * |z₁ - z₂| := by
    have h1 := norm_setIntegral_le_of_norm_le_const (s := Sn₀) (C := M_bad * |z₁ - z₂|)
      ((measure_mono (Set.inter_subset_left : Sn₀ ⊆ Set.Ioc 0 T)).trans_lt hIoc_fin)
      fun θ hθ ↦ by
        rw [Real.norm_eq_abs]
        have hθI : θ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hθ.1
        calc |regularizedAvgIntegrand f g w (ρ₁ θ) θ - regularizedAvgIntegrand f g w (ρ₂ θ) θ -
              regDF f g w a θ * (z₁ - z₂)|
            ≤ |regularizedAvgIntegrand f g w (ρ₁ θ) θ - regularizedAvgIntegrand f g w (ρ₂ θ) θ| +
                |regDF f g w a θ| * |z₁ - z₂| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ MdA * (C₀ * |z₁ - z₂|) + MdF * |z₁ - z₂| := add_le_add
              ((hF_lip θ (ρ₁ θ) (hm₁_max θ) (ρ₂ θ) (hm₂_max θ)).trans
                (mul_le_mul_of_nonneg_left (hC₀_bd θ hθI) hMdA))
              (mul_le_mul_of_nonneg_right (hMdF_reg θ hθI a ha_box) (abs_nonneg _))
          _ = M_bad * |z₁ - z₂| := by rw [hM_bad_eq]; ring
    rw [Real.norm_eq_abs] at h1
    calc |∫ θ in Sn₀, h_int θ| ≤ M_bad * |z₁ - z₂| * volume.real Sn₀ := h1
      _ ≤ (M_bad + 1) * ((T * |f'|) / (4 * (M_bad + 1))) * |z₁ - z₂| := by
          have hmv := mul_le_mul (by linarith only : M_bad ≤ M_bad + 1) hSn₀_bd.le
            measureReal_nonneg (by positivity)
          exact (mul_le_mul_of_nonneg_right hmv hz_pos.le).trans_eq' (by ring)
      _ = (T * |f'| / 4) * |z₁ - z₂| := by
          have hmb : M_bad + 1 ≠ 0 := by positivity
          field_simp [hmb]
  have hgood_int : |∫ θ in Set.Ioc 0 T \ Sn₀, h_int θ| ≤
      T * (η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂| := by
    have h1 := norm_setIntegral_le_of_norm_le_const (s := Set.Ioc 0 T \ Sn₀)
      (C := (η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂|)
      ((measure_mono (Set.sdiff_subset : Set.Ioc 0 T \ Sn₀ ⊆ Set.Ioc 0 T)).trans_lt hIoc_fin)
      fun θ hθ ↦ by
        rw [Real.norm_eq_abs]
        have hθI : θ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hθ.1
        have hnot : 1 / ((n₀ : ℝ) + 1) < abs (|a * Real.sin θ| - w) :=
          lt_of_not_ge fun hle ↦ hθ.2 (show θ ∈ Sn₀ from ⟨hθ.1, hle⟩)
        have hb := hmvt_branch hw hη_pos.le h_uc_p h_uc_m h_uc_0 hδu_n hθI hnot (hm₁ θ) (hm₂ θ)
        calc |regularizedAvgIntegrand f g w (ρ₁ θ) θ - regularizedAvgIntegrand f g w (ρ₂ θ) θ -
              regDF f g w a θ * (z₁ - z₂)|
            = |(regularizedAvgIntegrand f g w (ρ₁ θ) θ - regularizedAvgIntegrand f g w (ρ₂ θ) θ -
                regDF f g w a θ * (ρ₁ θ - ρ₂ θ)) +
                regDF f g w a θ * ((ρ₁ θ - ρ₂ θ) - (z₁ - z₂))| := by ring_nf
          _ ≤ |regularizedAvgIntegrand f g w (ρ₁ θ) θ - regularizedAvgIntegrand f g w (ρ₂ θ) θ -
                regDF f g w a θ * (ρ₁ θ - ρ₂ θ)| +
                |regDF f g w a θ| * |(ρ₁ θ - ρ₂ θ) - (z₁ - z₂)| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ η * (C₀ * |z₁ - z₂|) + MdF * (|ε| * C₁ * T * |z₁ - z₂|) := add_le_add
              (hb.trans (mul_le_mul_of_nonneg_left (hC₀_bd θ hθI) hη_pos.le))
              (mul_le_mul (hMdF_reg θ hθI a ha_box) (hshift θ hθI) (abs_nonneg _) hMdF_nn)
          _ = (η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂| := by ring
    rw [Real.norm_eq_abs] at h1
    have hmeas_le : volume.real (Set.Ioc 0 T \ Sn₀) ≤ T :=
      (measureReal_mono Set.sdiff_subset hIoc_fin.ne).trans_eq
        (by simp [Measure.real_def, Real.volume_Ioc, hT.le])
    have hC₁_nn : 0 ≤ C₁ := by rw [hC₁_eq]; positivity
    have hnn : 0 ≤ (η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂| := by positivity
    exact h1.trans ((mul_le_mul_of_nonneg_left hmeas_le hnn).trans_eq (by ring))
  have hR_cont : ∀ {ρ : ℝ → ℝ}, Continuous ρ →
      (∀ θ : ℝ, ρ θ ∈ Set.Icc (a - δmax) (a + δmax)) →
      Continuous (fun s ↦ regularizedRemainder f g w ε (ρ s) s) := fun {ρ} hρc hρm ↦ by
    have hpc := (reg_continuous_perturbation f g hw).comp (hρc.prodMk continuous_id)
    simp_rw [regularizedRemainder_apply]
    exact (((Real.continuous_sin.mul Real.continuous_cos).mul (hpc.pow 2)).neg).div
      (hρc.add ((continuous_const.mul Real.continuous_cos).mul hpc)) fun s ↦
      (hang_den ε (ρ s) s hε_dom (hρm s)).2
  have hint_R : IntervalIntegrable (fun s ↦ regularizedRemainder f g w ε (ρ₁ s) s -
      regularizedRemainder f g w ε (ρ₂ s) s) volume 0 T :=
    ((hR_cont hs₁.1 hm₁_max).sub (hR_cont hs₂.1 hm₂_max)).intervalIntegrable _ _
  have hF_i : IntervalIntegrable (fun s ↦ regularizedAvgIntegrand f g w (ρ₁ s) s -
      regularizedAvgIntegrand f g w (ρ₂ s) s) volume 0 T := hF_c.intervalIntegrable _ _
  have hregDF_i : IntervalIntegrable (fun s ↦ regDF f g w a s * (z₁ - z₂)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hdf_intOn
  have hper1 : ρ₁ T = z₁ := by simpa [zero_add, T] using hs₁.2.2 0
  have hper2 : ρ₂ T = z₂ := by simpa [zero_add, T] using hs₂.2.2 0
  have hftc_0T : (0 : ℝ) = ∫ s in (0 : ℝ)..T, (regularizedThetaReparamRHS f g w ε (ρ₁ s) s -
      regularizedThetaReparamRHS f g w ε (ρ₂ s) s) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (hs₁.1.sub hs₂.1).continuousOn (fun s _ ↦ (hs₁.2.1 s).sub (hs₂.2.1 s)) hint_G
    simp only [Pi.sub_apply, hper1, hper2] at h
    have hz0 : z₁ - z₂ - (ρ₁ 0 - ρ₂ 0) = 0 := by dsimp [z₁, z₂]; ring
    exact (h.trans hz0).symm
  have hid_sum : -(ε * T * f' * (z₁ - z₂)) = ε * (∫ s in Set.Ioc 0 T, h_int s) +
      ε ^ 2 * (∫ s in (0 : ℝ)..T, (regularizedRemainder f g w ε (ρ₁ s) s -
        regularizedRemainder f g w ε (ρ₂ s) s)) := by
    have hG_split : (∫ s in (0 : ℝ)..T, (regularizedThetaReparamRHS f g w ε (ρ₁ s) s -
          regularizedThetaReparamRHS f g w ε (ρ₂ s) s)) =
        ε * (∫ s in (0 : ℝ)..T, (regularizedAvgIntegrand f g w (ρ₁ s) s -
          regularizedAvgIntegrand f g w (ρ₂ s) s)) +
        ε ^ 2 * (∫ s in (0 : ℝ)..T, (regularizedRemainder f g w ε (ρ₁ s) s -
          regularizedRemainder f g w ε (ρ₂ s) s)) := by
      have hcongr : (∫ s in (0 : ℝ)..T, (regularizedThetaReparamRHS f g w ε (ρ₁ s) s -
            regularizedThetaReparamRHS f g w ε (ρ₂ s) s)) =
          ∫ s in (0 : ℝ)..T, (ε * (regularizedAvgIntegrand f g w (ρ₁ s) s -
              regularizedAvgIntegrand f g w (ρ₂ s) s) +
            ε ^ 2 * (regularizedRemainder f g w ε (ρ₁ s) s -
              regularizedRemainder f g w ε (ρ₂ s) s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hT.le] at hs
          rw [hG_eq s hs (ρ₁ s) (hm₁_max s), hG_eq s hs (ρ₂ s) (hm₂_max s)]; ring
      have hadd := intervalIntegral.integral_add (hF_i.const_mul ε) (hint_R.const_mul (ε ^ 2))
      rw [hcongr, hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hh_eq : (∫ s in Set.Ioc 0 T, h_int s) =
        (∫ s in (0 : ℝ)..T, (regularizedAvgIntegrand f g w (ρ₁ s) s -
          regularizedAvgIntegrand f g w (ρ₂ s) s)) -
          (∫ s in (0 : ℝ)..T, regDF f g w a s * (z₁ - z₂)) := by
      rw [← intervalIntegral.integral_of_le hT.le]
      exact intervalIntegral.integral_sub hF_i hregDF_i
    have hreg_mul : (∫ s in (0 : ℝ)..T, regDF f g w a s * (z₁ - z₂)) = T * f' * (z₁ - z₂) := by
      rw [intervalIntegral.integral_mul_const]
      have hf'T : (∫ s in (0 : ℝ)..T, regDF f g w a s) = T * f' := by
        dsimp [T] at hf'_eq ⊢; rw [← hf'_eq]; field_simp [Real.pi_ne_zero]
      rw [hf'T]
    have hdist : ε * ((∫ s in (0 : ℝ)..T, (regularizedAvgIntegrand f g w (ρ₁ s) s -
        regularizedAvgIntegrand f g w (ρ₂ s) s)) - T * f' * (z₁ - z₂)) =
        ε * (∫ s in (0 : ℝ)..T, (regularizedAvgIntegrand f g w (ρ₁ s) s -
          regularizedAvgIntegrand f g w (ρ₂ s) s)) - ε * T * f' * (z₁ - z₂) := by ring
    rw [hh_eq, hreg_mul, hdist]
    linarith only [hftc_0T, hG_split]
  have hR_bd : |∫ s in (0 : ℝ)..T, (regularizedRemainder f g w ε (ρ₁ s) s -
      regularizedRemainder f g w ε (ρ₂ s) s)| ≤ T * (KR * C₀) * |z₁ - z₂| := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := KR * C₀ * |z₁ - z₂|)
      fun s hs ↦ ?_).trans_eq (by rw [sub_zero, abs_of_nonneg hT.le]; ring)
    rw [Set.uIoc_of_le hT.le] at hs; rw [Real.norm_eq_abs]
    exact (hR_lip ε s hε_dom (ρ₁ s) (hm₁_max s) (ρ₂ s) (hm₂_max s)).trans
      ((mul_le_mul_of_nonneg_left (hC₀_bd s (Set.Ioc_subset_Icc_self hs)) hKR).trans_eq (by ring))
  have hcontr : |ε * T * f' * (z₁ - z₂)| ≤
      |ε| * T * (|f'| / 4 + η * C₀ + |ε| * C₂) * |z₁ - z₂| := by
    have h1 : |ε * T * f' * (z₁ - z₂)| ≤ |ε| * |∫ s in Set.Ioc 0 T, h_int s| +
        |ε| ^ 2 * |∫ s in (0 : ℝ)..T, (regularizedRemainder f g w ε (ρ₁ s) s -
          regularizedRemainder f g w ε (ρ₂ s) s)| := by
      rw [← abs_neg, hid_sum]
      have habs := abs_add_le (ε * (∫ s in Set.Ioc 0 T, h_int s))
        (ε ^ 2 * (∫ s in (0 : ℝ)..T, (regularizedRemainder f g w ε (ρ₁ s) s -
          regularizedRemainder f g w ε (ρ₂ s) s)))
      rwa [abs_mul, abs_mul, abs_pow] at habs
    have hh_tot : |∫ s in Set.Ioc 0 T, h_int s| ≤
        ((T * |f'| / 4) + T * (η * C₀ + MdF * (|ε| * C₁ * T))) * |z₁ - z₂| := by
      rw [hsplit]
      refine (abs_add_le _ _).trans ((add_le_add hbad_int hgood_int).trans_eq ?_)
      ring
    have hsq : |ε| ^ 2 * (T * (KR * C₀) * |z₁ - z₂|) =
        |ε| * T * (|ε| * (KR * C₀)) * |z₁ - z₂| := by ring
    calc |ε * T * f' * (z₁ - z₂)|
        ≤ |ε| * (((T * |f'| / 4) + T * (η * C₀ + MdF * (|ε| * C₁ * T))) * |z₁ - z₂|) +
            |ε| ^ 2 * (T * (KR * C₀) * |z₁ - z₂|) :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left hh_tot (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hR_bd (sq_nonneg _)))
      _ = |ε| * T * (|f'| / 4 + η * C₀ + |ε| * C₂) * |z₁ - z₂| := by
          rw [hC₂_eq, hsq]; ring
  have hlhs : |ε * T * f' * (z₁ - z₂)| = |ε| * T * |f'| * |z₁ - z₂| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hT.le]
  have hf'_pos : 0 < |f'| := by linarith only [mul_pos hη_pos hC₀_pos, hηC]
  have hsum_lt : |f'| / 4 + η * C₀ + |ε| * C₂ < |f'| := by linarith only [hηC, hεC2, hf'_pos]
  have hpos_fac : 0 < |ε| * T * |z₁ - z₂| := mul_pos (mul_pos hε_ne hT) hz_pos
  have hlt := mul_lt_mul_of_pos_left hsum_lt hpos_fac
  linarith only [hcontr, hlhs, hlt]

/-- Local uniqueness of $2\pi$-periodic regularized radial solutions near a simple zero $a$ of the
regularized averaged function $F_{0,w}$, on any annulus satisfying uniform perturbation and
remainder Lipschitz bounds. -/
lemma regularized_radial_uniqueness_near_simple_root {f g : ℝ[X]} {w a δmax εdom MdA KR f' : ℝ}
    (hw : 0 < w) (hδmax : 0 < δmax) (hrmin_pos : 0 < a - δmax) (hεdom : 0 < εdom)
    (hMdA : 0 ≤ MdA) (hKR : 0 ≤ KR)
    (hMdA_lip : ∀ θ : ℝ, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
      |regularizedPerturbation f g w r₁ θ - regularizedPerturbation f g w r₂ θ| ≤ MdA * |r₁ - r₂|)
    (hang_den : ∀ ε r θ : ℝ, |ε| < εdom → r ∈ Set.Icc (a - δmax) (a + δmax) →
      regularizedAngularRHS f g w ε r θ ≠ 0 ∧
      r + ε * Real.cos θ * regularizedPerturbation f g w r θ ≠ 0)
    (hR_lip : ∀ ε θ, |ε| < εdom → ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
      |regularizedRemainder f g w ε r₁ θ - regularizedRemainder f g w ε r₂ θ| ≤ KR * |r₁ - r₂|)
    (hd : HasDerivAt (regularizedAveragedFunc f g w) f' a) (hf'_ne : f' ≠ 0) :
    ∃ δu ∈ Set.Ioo 0 (δmax / 2), ∃ εu > 0,
      ∀ ε : ℝ, 0 < |ε| → |ε| < εu →
        ∀ ρ₁ ρ₂ : ℝ → ℝ, IsRegularizedRadialSol f g w ε ρ₁ → IsRegularizedRadialSol f g w ε ρ₂ →
          (∀ θ : ℝ, ρ₁ θ ∈ Set.Icc (a - δu) (a + δu)) →
          (∀ θ : ℝ, ρ₂ θ ∈ Set.Icc (a - δu) (a + δu)) → ρ₁ = ρ₂ := by
  have ha_pos : 0 < a := by linarith
  have hf'_eq : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), regDF f g w a θ = f' :=
    regAvgIntegrand_deriv_integral_eq hw ha_pos hd
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by positivity
  let KG : ℝ := MdA + εdom * KR
  have hKG_nn : 0 ≤ KG := by positivity
  have hG_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ regularizedThetaReparamRHS f g w ε p.2 p.1)
        (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)) := fun ε hε ↦
    (reg_continuousOn_thetaReparamRHS hw hrmin_pos
      fun r hr θ ↦ (hang_den ε r θ hε hr).1).comp (continuousOn_snd.prodMk continuousOn_fst)
      fun p hp ↦ ⟨hp.2, Set.mem_univ _⟩
  have hG_lip : ∀ {ε θ}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG))
        (fun r ↦ regularizedThetaReparamRHS f g w ε r θ) (Set.Icc (a - δmax) (a + δmax)) :=
    fun hε hθ ↦ twoZone_G_lip (G := fun ε' θ' r' ↦ regularizedThetaReparamRHS f g w ε' r' θ')
      (F := fun θ' r' ↦ regularizedAvgIntegrand f g w r' θ')
      (R := fun ε' θ' r' ↦ regularizedRemainder f g w ε' r' θ')
      hεdom hMdA hKR (fun _ _ _ hε' _ hr ↦ regularizedThetaReparamRHS_eq_firstOrder_add_remainder
        (hrmin_pos.trans_le hr.1).ne' (hang_den _ _ _ hε' hr).2)
      (fun s _ r₁ hr₁ r₂ hr₂ ↦ by
        rw [regularizedAvgIntegrand_apply, regularizedAvgIntegrand_apply, ← mul_sub, abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one s) (hMdA_lip s r₁ hr₁ r₂ hr₂) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _))
      (fun ε' s hε' _ ↦ hR_lip ε' s hε') hε hθ
  let C₀ : ℝ := Real.exp (2 * (εdom * KG * T))
  have hC₀_pos : 0 < C₀ := Real.exp_pos _
  have hf'_pos : 0 < |f'| := abs_pos.mpr hf'_ne
  let η : ℝ := |f'| / (4 * C₀)
  have hη_pos : 0 < η := by positivity
  let K_box : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)
  have hcomp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨hcp, hcm, hc0⟩ := regDF_branches_cont f g w
  obtain ⟨Mp, hMp⟩ := hcomp.exists_bound_of_continuousOn hcp.continuousOn
  obtain ⟨Mm, hMm⟩ := hcomp.exists_bound_of_continuousOn hcm.continuousOn
  obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn hc0.continuousOn
  let MdF : ℝ := max (max Mp Mm) (max M0 0)
  have hMdF_nn : 0 ≤ MdF := (le_max_right _ _).trans (le_max_right _ _)
  have hMdF_reg : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax),
      |regDF f g w r θ| ≤ MdF := fun θ hθ r hr ↦ by
    dsimp only [regDF]; split_ifs
    · have h := hMm (θ, r) ⟨hθ, hr⟩; rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h := hM0 (θ, r) ⟨hθ, hr⟩; rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h := hMp (θ, r) ⟨hθ, hr⟩; rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  let M_bad : ℝ := MdA * C₀ + MdF
  have hM_bad : 0 ≤ M_bad := by positivity
  obtain ⟨hS_meas, hS_lim⟩ := reg_bad_set_tendsto_zero w a hw ha_pos
  obtain ⟨n₀, hn₀⟩ :=
    Metric.tendsto_atTop.mp hS_lim ((T * |f'|) / (4 * (M_bad + 1))) (by positivity)
  have hSn₀_bd : volume.real (Set.Ioc 0 T ∩
      {θ : ℝ | abs (|a * Real.sin θ| - w) ≤ 1 / ((n₀ : ℝ) + 1)}) <
      (T * |f'|) / (4 * (M_bad + 1)) := by
    have h := hn₀ n₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  have huc_p := hcomp.uniformContinuousOn_of_continuous hcp.continuousOn
  have huc_m := hcomp.uniformContinuousOn_of_continuous hcm.continuousOn
  have huc_0 := hcomp.uniformContinuousOn_of_continuous hc0.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_p huc_m huc_0
  obtain ⟨δp, hδp, huc_p'⟩ := huc_p η hη_pos
  obtain ⟨δm, hδm, huc_m'⟩ := huc_m η hη_pos
  obtain ⟨δ0, hδ0, huc_0'⟩ := huc_0 η hη_pos
  let δu : ℝ := min (1 / (2 * ((n₀ : ℝ) + 1)))
    (min (min (δp / 2) (δm / 2)) (min (δ0 / 2) (δmax / 4)))
  have hδu_pos : 0 < δu := lt_min (by positivity)
    (lt_min (lt_min (half_pos hδp) (half_pos hδm)) (lt_min (half_pos hδ0) (by linarith)))
  have hδu_half : δu < δmax / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _) |>.trans_lt
      (by linarith)
  have hδu_n : δu < 1 / ((n₀ : ℝ) + 1) := (min_le_left _ _).trans_lt
    ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
  let C₁ : ℝ := C₀ * KG
  let C₂ : ℝ := MdF * C₁ * T + KR * C₀
  let εu : ℝ := min εdom (|f'| / (4 * (C₂ + 1)))
  refine ⟨δu, ⟨hδu_pos, hδu_half⟩, εu, lt_min hεdom (by positivity),
    fun ε hε_ne hε_lt ρ₁ ρ₂ hs₁ hs₂ hm₁ hm₂ ↦ ?_⟩
  have hε_dom : |ε| < εdom := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_c2 : |ε| < |f'| / (4 * (C₂ + 1)) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hm₁_max : ∀ θ : ℝ, ρ₁ θ ∈ Set.Icc (a - δmax) (a + δmax) := fun θ ↦
    ⟨by linarith [(hm₁ θ).1, hδu_half, hδmax], by linarith [(hm₁ θ).2, hδu_half, hδmax]⟩
  have hm₂_max : ∀ θ : ℝ, ρ₂ θ ∈ Set.Icc (a - δmax) (a + δmax) := fun θ ↦
    ⟨by linarith [(hm₂ θ).1, hδu_half, hδmax], by linarith [(hm₂ θ).2, hδu_half, hδmax]⟩
  have hlip_all := twoZone_init_lip
    (G₁ := fun ε' θ' r' ↦ regularizedThetaReparamRHS f g w ε' r' θ')
    (G₂ := fun ε' θ' r' ↦ regularizedThetaReparamRHS f g w ε' r' θ')
    (τ := Real.pi) (T := T) Real.pi_pos
    (by dsimp [T]; linarith [Real.pi_pos]) hKG_nn hG_cont hG_cont hG_lip hG_lip hε_dom
    rfl rfl hs₁.1.continuousOn hs₂.1.continuousOn (fun θ _ ↦ hs₁.2.1 θ) (fun θ _ ↦ hs₂.2.1 θ)
    (fun θ _ ↦ hm₁_max θ) (fun θ _ ↦ hm₂_max θ) rfl rfl hs₁.1.continuousOn hs₂.1.continuousOn
    (fun θ _ ↦ hs₁.2.1 θ) (fun θ _ ↦ hs₂.2.1 θ) (fun θ _ ↦ hm₁_max θ) (fun θ _ ↦ hm₂_max θ)
  have hC₀_bd : ∀ θ ∈ Set.Icc 0 T, |ρ₁ θ - ρ₂ θ| ≤ C₀ * |ρ₁ 0 - ρ₂ 0| := fun θ hθ ↦ by
    have h1 : |ε| * KG * T ≤ εdom * KG * T := by gcongr
    have h2 : εdom * KG * T ≤ 2 * (εdom * KG * T) :=
      le_mul_of_one_le_left (mul_nonneg (mul_nonneg hεdom.le hKG_nn) hT.le) one_le_two
    have hexp := Real.exp_le_exp.mpr (h1.trans h2)
    have hexp2 := Real.exp_le_exp.mpr (by gcongr : 2 * (|ε| * KG * T) ≤ 2 * (εdom * KG * T))
    rcases le_total θ Real.pi with h1 | h2
    · exact (hlip_all.1 θ ⟨hθ.1, h1⟩).trans (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
    · exact (hlip_all.2 θ ⟨h2, hθ.2⟩).trans (mul_le_mul_of_nonneg_right hexp2 (abs_nonneg _))
  have ha_box : a ∈ Set.Icc (a - δmax) (a + δmax) := ⟨by linarith, by linarith⟩
  have huc_mk : ∀ {fn : ℝ → ℝ → ℝ} {δf : ℝ}, (∀ x ∈ K_box, ∀ y ∈ K_box,
      dist x y < δf → dist (fn x.1 x.2) (fn y.1 y.2) < η) → δu ≤ δf / 2 → 0 < δf →
      ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δu) (a + δu), |fn θ r - fn θ a| ≤ η :=
    fun huc hδf _ θ hθ r hr ↦ by
      have h := huc (θ, r) ⟨hθ, ⟨by linarith [hr.1, hδu_half, hδmax],
        by linarith [hr.2, hδu_half, hδmax]⟩⟩ (θ, a) ⟨hθ, ha_box⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      rw [Real.dist_eq] at h; exact h.le
  have hηC : η * C₀ = |f'| / 4 := by dsimp [η]; field_simp [hC₀_pos.ne']
  have hεC2 : |ε| * C₂ < |f'| / 4 := by
    have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂, C₁]; positivity
    have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C₂ + 1))).mp hε_c2
    nlinarith [abs_nonneg ε]
  have hz_eq : ρ₁ 0 = ρ₂ 0 := reg_uniqueness_contra hw hδmax hrmin_pos hεdom hMdA hMdF_nn hKR
    hη_pos hC₀_pos (by dsimp only [C₁, KG]) (by dsimp only [C₂, T]) (by dsimp only [M_bad])
    hηC hε_ne hε_dom hεC2 (hS_meas n₀) hSn₀_bd hδu_n hδu_half
    hMdA_lip hang_den hR_lip hMdF_reg
    (huc_mk huc_p' ((min_le_right _ _ |>.trans (min_le_left _ _)).trans (min_le_left _ _)) hδp)
    (huc_mk huc_m' ((min_le_right _ _ |>.trans (min_le_left _ _)).trans (min_le_right _ _)) hδm)
    (huc_mk huc_0' ((min_le_right _ _ |>.trans (min_le_right _ _)).trans (min_le_left _ _)) hδ0)
    hf'_eq hs₁ hs₂ hm₁ hm₂ hC₀_bd
  funext θ
  let k : ℤ := ⌊θ / T⌋
  let s := θ - (k : ℝ) * T
  have hs_mem : s ∈ Set.Icc 0 T :=
    ⟨by have := (le_div_iff₀ hT).mp (Int.floor_le (θ / T)); dsimp [s]; linarith,
     by have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (θ / T)); dsimp [s]; linarith⟩
  rw [show θ = s + (k : ℝ) * T by dsimp [s]; ring,
    periodic_int_shift ρ₁ hs₁.2.2 k s, periodic_int_shift ρ₂ hs₂.2.2 k s]
  have h := hC₀_bd s hs_mem
  rwa [hz_eq, sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h

end Papers.arxiv_2307_09599
