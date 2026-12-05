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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2307_09599.AveragedPoly
public import Papers.arxiv_2307_09599.Defs
public import Papers.arxiv_2307_09599.PolarReduction

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sotomayor–Teixeira Regularized Liénard Averaging and $C^k$ Convergence

Formalizes the polar-coordinate first-order averaging theory for the Sotomayor–Teixeira
regularized generalized Liénard system `\eqref{miranda-syst2}` (`main.tex:90-101`):
$$\dot{x} = y, \qquad \dot{y} = -x - \varepsilon\bigl(f(x) y + \varphi_w(y) g(x)\bigr),$$
for linear $g(x) = k_1 x + k_2$ ($\deg g \le 1$): exact evaluation of the regularized averaged
function $F_{0,w}(r)$, $O(w^2)$ $C^k$-convergence to $F_0(r)$ on compact subsets of $(0, \infty)$,
the small-$w$ upper bound $\lfloor \deg f / 2 \rfloor + 1$ on positive zeros, and the explicit
$w = 1, \deg f = 2$ counterexample showing that the bound fails at fixed $w > 0$.

## Main declarations

* `Papers.«arxiv-2307.09599».regularizedPerturbation`,
  `Papers.«arxiv-2307.09599».regularizedRadialRHS`,
  `Papers.«arxiv-2307.09599».regularizedAngularRHS`,
  `Papers.«arxiv-2307.09599».regularizedThetaReparamRHS`,
  `Papers.«arxiv-2307.09599».regularizedAvgIntegrand`,
  `Papers.«arxiv-2307.09599».regularizedRemainder`,
  `Papers.«arxiv-2307.09599».regularizedAveragedFunc`: polar-coordinate $\theta$-reparametrized
  system and first-order averaged function $F_{0,w}(r)$.
* `Papers.«arxiv-2307.09599».IsRegularizedLienardSol`,
  `Papers.«arxiv-2307.09599».IsRegularizedPeriodicOrbit`,
  `Papers.«arxiv-2307.09599».IsRegularizedLimitCycle`,
  `Papers.«arxiv-2307.09599».RegularizedBifurcatesFromCenterCircle`: trajectories, periodic
  orbits, limit cycles, and center-circle bifurcation for `regularizedLienardVectorField`.
* `Papers.«arxiv-2307.09599».regEvenUnitIntegral`,
  `Papers.«arxiv-2307.09599».regularizedAveragedFunc_eq_of_deg_le_one`,
  `Papers.«arxiv-2307.09599».regEvenUnitIntegral_le`,
  `Papers.«arxiv-2307.09599».regEvenUnitIntegral_gt`,
  `Papers.«arxiv-2307.09599».regularizedAveragedFunc_iteratedDeriv_converges`: exact formula and
  uniform $O(w^2)$ $C^k$-convergence of $F_{0,w}$ to $F_0$.
* `Papers.«arxiv-2307.09599».regularizedAveragedFunc_pos_zeros_card_le_of_small_w`,
  `Papers.«arxiv-2307.09599».regularizedAveragedFunc_isolated_zeros_le_of_small_w`: small-$w$
  root-count bounds for linear $g$.
* `Papers.«arxiv-2307.09599».ceF`, `Papers.«arxiv-2307.09599».ceG`,
  `Papers.«arxiv-2307.09599».ce_three_simple_pos_roots`: three simple positive roots at
  $w = 1, \deg f = 2$.

## Source correspondence

* `main.tex` (`arXiv:2307.09599`), `\eqref{miranda-syst2}` and
  Theorem 1 `\label{martins-mereu}` (`main.tex:90-101`).

## Formalization notes

* Theorem 1 (`main.tex:99-101`) omits the small-$w$ hypothesis (`0 < w < w₀`) on system
  `\eqref{miranda-syst2}`; `ce_three_simple_pos_roots` exhibits a degree-$(2, 1)$ system at $w = 1$
  whose regularized averaged function has $3 > \lfloor 2/2 \rfloor + 1 = 2$ simple positive zeros.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Polar-Coordinate Regularized System and Orbit Predicates -/

/-- Polar perturbation $A_w(r, \theta) = f(r\cos\theta) r\sin\theta +
\varphi_w(r\sin\theta) g(r\cos\theta)$. -/
def regularizedPerturbation (f g : ℝ[X]) (w r θ : ℝ) : ℝ :=
  f.eval (r * Real.cos θ) * (r * Real.sin θ) +
    regularizedSign w (r * Real.sin θ) * g.eval (r * Real.cos θ)

theorem regularizedPerturbation_def (f g : ℝ[X]) (w r θ : ℝ) :
    regularizedPerturbation f g w r θ = f.eval (r * Real.cos θ) * (r * Real.sin θ) +
      regularizedSign w (r * Real.sin θ) * g.eval (r * Real.cos θ) := by rfl

@[simp] theorem regularizedPerturbation_apply (f g : ℝ[X]) (w r θ : ℝ) :
    regularizedPerturbation f g w r θ = f.eval (r * Real.cos θ) * (r * Real.sin θ) +
      regularizedSign w (r * Real.sin θ) * g.eval (r * Real.cos θ) := by rfl

/-- Regularized radial right-hand side $\dot{r} = -\varepsilon \sin\theta \cdot A_w(r, \theta)$. -/
def regularizedRadialRHS (f g : ℝ[X]) (w ε r θ : ℝ) : ℝ :=
  -ε * Real.sin θ * regularizedPerturbation f g w r θ

theorem regularizedRadialRHS_def (f g : ℝ[X]) (w ε r θ : ℝ) :
    regularizedRadialRHS f g w ε r θ = -ε * Real.sin θ * regularizedPerturbation f g w r θ := by
  rfl

@[simp] theorem regularizedRadialRHS_apply (f g : ℝ[X]) (w ε r θ : ℝ) :
    regularizedRadialRHS f g w ε r θ = -ε * Real.sin θ * regularizedPerturbation f g w r θ := by
  rfl

/-- Regularized angular right-hand side
$\dot{\theta} = -1 - \frac{\varepsilon}{r} \cos\theta \cdot A_w(r, \theta)$. -/
def regularizedAngularRHS (f g : ℝ[X]) (w ε r θ : ℝ) : ℝ :=
  -1 - (ε / r) * Real.cos θ * regularizedPerturbation f g w r θ

theorem regularizedAngularRHS_def (f g : ℝ[X]) (w ε r θ : ℝ) :
    regularizedAngularRHS f g w ε r θ =
      -1 - (ε / r) * Real.cos θ * regularizedPerturbation f g w r θ := by rfl

@[simp] theorem regularizedAngularRHS_apply (f g : ℝ[X]) (w ε r θ : ℝ) :
    regularizedAngularRHS f g w ε r θ =
      -1 - (ε / r) * Real.cos θ * regularizedPerturbation f g w r θ := by rfl

/-- Regularized $\theta$-reparametrized radial vector field $\frac{dr}{d\theta} =
\dot{r}/\dot{\theta}$. -/
def regularizedThetaReparamRHS (f g : ℝ[X]) (w ε r θ : ℝ) : ℝ :=
  regularizedRadialRHS f g w ε r θ / regularizedAngularRHS f g w ε r θ

theorem regularizedThetaReparamRHS_def (f g : ℝ[X]) (w ε r θ : ℝ) :
    regularizedThetaReparamRHS f g w ε r θ =
      regularizedRadialRHS f g w ε r θ / regularizedAngularRHS f g w ε r θ := by rfl

@[simp] theorem regularizedThetaReparamRHS_apply (f g : ℝ[X]) (w ε r θ : ℝ) :
    regularizedThetaReparamRHS f g w ε r θ =
      regularizedRadialRHS f g w ε r θ / regularizedAngularRHS f g w ε r θ := by rfl

/-- Regularized first-order averaging integrand $F_w(r, \theta) = \sin\theta \cdot A_w(r, \theta)$.
-/
def regularizedAvgIntegrand (f g : ℝ[X]) (w r θ : ℝ) : ℝ :=
  Real.sin θ * regularizedPerturbation f g w r θ

theorem regularizedAvgIntegrand_def (f g : ℝ[X]) (w r θ : ℝ) :
    regularizedAvgIntegrand f g w r θ = Real.sin θ * regularizedPerturbation f g w r θ := by rfl

@[simp] theorem regularizedAvgIntegrand_apply (f g : ℝ[X]) (w r θ : ℝ) :
    regularizedAvgIntegrand f g w r θ = Real.sin θ * regularizedPerturbation f g w r θ := by rfl

/-- Second-order Taylor remainder $R_w(r, \theta, \varepsilon)$ for `regularizedThetaReparamRHS`.
-/
def regularizedRemainder (f g : ℝ[X]) (w ε r θ : ℝ) : ℝ :=
  -(Real.sin θ * Real.cos θ * (regularizedPerturbation f g w r θ) ^ 2) /
    (r + ε * Real.cos θ * regularizedPerturbation f g w r θ)

theorem regularizedRemainder_def (f g : ℝ[X]) (w ε r θ : ℝ) :
    regularizedRemainder f g w ε r θ =
      -(Real.sin θ * Real.cos θ * (regularizedPerturbation f g w r θ) ^ 2) /
        (r + ε * Real.cos θ * regularizedPerturbation f g w r θ) := by rfl

@[simp] theorem regularizedRemainder_apply (f g : ℝ[X]) (w ε r θ : ℝ) :
    regularizedRemainder f g w ε r θ =
      -(Real.sin θ * Real.cos θ * (regularizedPerturbation f g w r θ) ^ 2) /
        (r + ε * Real.cos θ * regularizedPerturbation f g w r θ) := by rfl

/-- Regularized first-order averaged function
$F_{0,w}(r) = \frac{1}{2\pi} \int_0^{2\pi} F_w(r, \theta)\,d\theta$. -/
def regularizedAveragedFunc (f g : ℝ[X]) (w r : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), regularizedAvgIntegrand f g w r θ

theorem regularizedAveragedFunc_def (f g : ℝ[X]) (w r : ℝ) :
    regularizedAveragedFunc f g w r = (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), regularizedAvgIntegrand f g w r θ := by rfl

/-- Classical $C^1$ trajectory of the Sotomayor–Teixeira regularized Liénard system
`\eqref{miranda-syst2}`. -/
@[expose] def IsRegularizedLienardSol (f g : ℝ[X]) (w ε : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  Continuous γ ∧ ∀ t : ℝ, HasDerivAt γ (regularizedLienardVectorField f g w ε (γ t)) t

theorem isRegularizedLienardSol_def (f g : ℝ[X]) (w ε : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsRegularizedLienardSol f g w ε γ = (Continuous γ ∧
      ∀ t : ℝ, HasDerivAt γ (regularizedLienardVectorField f g w ε (γ t)) t) := rfl

@[simp] theorem isRegularizedLienardSol_iff {f g : ℝ[X]} {w ε : ℝ} {γ : ℝ → ℝ × ℝ} :
    IsRegularizedLienardSol f g w ε γ ↔ Continuous γ ∧
      ∀ t : ℝ, HasDerivAt γ (regularizedLienardVectorField f g w ε (γ t)) t := Iff.rfl

/-- Non-constant periodic orbit trace of `regularizedLienardVectorField`. -/
@[expose] def IsRegularizedPeriodicOrbit (f g : ℝ[X]) (w ε : ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ IsRegularizedLienardSol f g w ε γ ∧
    Function.Periodic γ T ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧ Set.range γ = Γ

theorem isRegularizedPeriodicOrbit_def (f g : ℝ[X]) (w ε : ℝ) (Γ : Set (ℝ × ℝ)) :
    IsRegularizedPeriodicOrbit f g w ε Γ = (∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧
      IsRegularizedLienardSol f g w ε γ ∧ Function.Periodic γ T ∧
      (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧ Set.range γ = Γ) := rfl

/-- Isolated periodic orbit (limit cycle) of `regularizedLienardVectorField`. -/
@[expose] def IsRegularizedLimitCycle (f g : ℝ[X]) (w ε : ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsRegularizedPeriodicOrbit f g w ε Γ ∧ ∃ W : Set (ℝ × ℝ), IsOpen W ∧ Γ ⊆ W ∧
    ∀ Γ' : Set (ℝ × ℝ), IsRegularizedPeriodicOrbit f g w ε Γ' → Γ' ⊆ W → Γ' = Γ

theorem isRegularizedLimitCycle_def (f g : ℝ[X]) (w ε : ℝ) (Γ : Set (ℝ × ℝ)) :
    IsRegularizedLimitCycle f g w ε Γ = (IsRegularizedPeriodicOrbit f g w ε Γ ∧
      ∃ W : Set (ℝ × ℝ), IsOpen W ∧ Γ ⊆ W ∧
        ∀ Γ' : Set (ℝ × ℝ), IsRegularizedPeriodicOrbit f g w ε Γ' → Γ' ⊆ W → Γ' = Γ) := rfl

/-- Family of regularized limit cycles bifurcating from `centerCircle r₀` as $\varepsilon \to 0$.
-/
@[expose] def RegularizedBifurcatesFromCenterCircle
    (f g : ℝ[X]) (w r₀ : ℝ) (Γ : ℝ → Set (ℝ × ℝ)) : Prop :=
  ∀ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
    IsRegularizedLimitCycle f g w ε (Γ ε) ∧
      ∀ p ∈ Γ ε, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - r₀| < δ

theorem regularizedBifurcatesFromCenterCircle_def
    (f g : ℝ[X]) (w r₀ : ℝ) (Γ : ℝ → Set (ℝ × ℝ)) :
    RegularizedBifurcatesFromCenterCircle f g w r₀ Γ =
      (∀ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        IsRegularizedLimitCycle f g w ε (Γ ε) ∧
          ∀ p ∈ Γ ε, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - r₀| < δ) := rfl

/-! ### 2. Elementary Properties of `regularizedSign` -/

theorem regularizedSign_eq_max_min {w : ℝ} (hw : 0 < w) (y : ℝ) :
    regularizedSign w y = max (-1) (min 1 (y / w)) := by
  rw [regularizedSign_apply]
  split_ifs with h1 h2
  · have : y / w < -1 := (div_lt_iff₀ hw).mpr (by linarith)
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_right ((div_le_iff₀ hw).mpr (by linarith)),
      max_eq_right ((le_div_iff₀ hw).mpr (by linarith))]
  · rw [min_eq_left ((le_div_iff₀ hw).mpr (by linarith)), max_eq_right (by norm_num)]

theorem abs_regularizedSign_le_one {w : ℝ} (hw : 0 < w) (y : ℝ) :
    |regularizedSign w y| ≤ 1 := by
  rw [regularizedSign_eq_max_min hw y, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem regularizedSign_neg {w : ℝ} (hw : 0 < w) (y : ℝ) :
    regularizedSign w (-y) = -regularizedSign w y := by
  rw [regularizedSign_eq_max_min hw, regularizedSign_eq_max_min hw, neg_div]
  rcases le_total (y / w) (-1) with h1 | h1
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ -(y / w)), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      min_eq_right (by linarith : y / w ≤ 1), max_eq_left h1]; norm_num
  · rcases le_total (y / w) 1 with h2 | h2
    · rw [min_eq_right (by linarith : -(y / w) ≤ 1), max_eq_right (by linarith : -1 ≤ -(y / w)),
        min_eq_right h2, max_eq_right h1]
    · rw [min_eq_right (by linarith : -(y / w) ≤ 1), max_eq_left (by linarith : -(y / w) ≤ -1),
        min_eq_left h2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

theorem regularizedSign_mono {w : ℝ} (hw : 0 < w) : Monotone (regularizedSign w) := fun x y hxy ↦ by
  rw [regularizedSign_eq_max_min hw x, regularizedSign_eq_max_min hw y]
  exact max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right hxy hw.le))

theorem regularizedSign_lipschitz {w : ℝ} (hw : 0 < w) (y₁ y₂ : ℝ) :
    |regularizedSign w y₁ - regularizedSign w y₂| ≤ (1 / w) * |y₁ - y₂| := by
  rw [regularizedSign_eq_max_min hw y₁, regularizedSign_eq_max_min hw y₂]
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp [ha, hb, abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmax : ∀ a b : ℝ, |max (-1) a - max (-1) b| ≤ |a - b| := fun a b ↦ by
    rcases le_total a (-1) with ha | ha <;> rcases le_total b (-1) with hb | hb <;>
      simp [ha, hb, abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  calc |max (-1) (min 1 (y₁ / w)) - max (-1) (min 1 (y₂ / w))|
      ≤ |min 1 (y₁ / w) - min 1 (y₂ / w)| := hmax _ _
    _ ≤ |y₁ / w - y₂ / w| := hmin _ _
    _ = (1 / w) * |y₁ - y₂| := by rw [← sub_div, abs_div, abs_of_pos hw]; ring

theorem regularizedSign_continuous {w : ℝ} (hw : 0 < w) : Continuous (regularizedSign w) := by
  rw [show regularizedSign w = fun y ↦ max (-1) (min 1 (y / w)) from
    funext (regularizedSign_eq_max_min hw)]
  exact continuous_const.max (continuous_const.min (continuous_id.div_const w))

theorem regularizedSign_eq_div_of_abs_le {w y : ℝ} (hy : |y| ≤ w) :
    regularizedSign w y = y / w := by
  rw [regularizedSign_apply]; have hab := abs_le.mp hy; simp [not_lt.mpr hab.1, hab.2]

theorem regularizedSign_eq_one_of_le {w y : ℝ} (hw : 0 < w) (hy : w ≤ y) :
    regularizedSign w y = 1 := by
  rw [regularizedSign_apply]
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp [show ¬ w < -w by linarith, hw.ne']
  · simp [show ¬ y < -w by linarith, not_le.mpr hlt]

theorem regularizedSign_eq_neg_one_of_le {w y : ℝ} (hw : 0 < w) (hy : y ≤ -w) :
    regularizedSign w y = -1 := by
  rw [← neg_neg y, regularizedSign_neg hw, regularizedSign_eq_one_of_le hw (by linarith)]

/-! ### 3. Exact Formula and Evaluation of `regEvenUnitIntegral` -/

/-- Unit regularized even trigonometric integral
$I_{w}(r) = \int_0^\pi \varphi_w(r\sin\theta)\sin\theta\,d\theta$. -/
@[expose] def regEvenUnitIntegral (w r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, regularizedSign w (r * Real.sin θ) * Real.sin θ

theorem regEvenUnitIntegral_def (w r : ℝ) :
    regEvenUnitIntegral w r =
      ∫ θ in (0 : ℝ)..Real.pi, regularizedSign w (r * Real.sin θ) * Real.sin θ := rfl

private lemma intervalIntegrable_regSign_cos_sin (w r a b : ℝ) (hw : 0 < w) :
    IntervalIntegrable
      (fun θ ↦ regularizedSign w (r * Real.sin θ) * (r * Real.cos θ) * Real.sin θ) volume a b :=
  (((regularizedSign_continuous hw).comp (continuous_const.mul Real.continuous_sin)).mul
    (continuous_const.mul Real.continuous_cos) |>.mul Real.continuous_sin).intervalIntegrable _ _

private lemma intervalIntegrable_regSign_sin (w r a b : ℝ) (hw : 0 < w) :
    IntervalIntegrable (fun θ ↦ regularizedSign w (r * Real.sin θ) * Real.sin θ) volume a b :=
  (((regularizedSign_continuous hw).comp (continuous_const.mul Real.continuous_sin)).mul
    Real.continuous_sin).intervalIntegrable _ _

/-- Odd-in-$\cos\theta$ cancellation: for every $w > 0$ and $r \in \mathbb{R}$,
$\int_0^{2\pi} \varphi_w(r\sin\theta)(r\cos\theta)\sin\theta\,d\theta = 0$. -/
theorem integral_regularizedSign_cos_sin_zero {w : ℝ} (hw : 0 < w) (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      regularizedSign w (r * Real.sin θ) * (r * Real.cos θ) * Real.sin θ = 0 := by
  let h : ℝ → ℝ := fun θ ↦ regularizedSign w (r * Real.sin θ) * (r * Real.cos θ) * Real.sin θ
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, h θ = 0 := by
    have hrefl := intervalIntegral.integral_comp_sub_left h Real.pi (a := 0) (b := Real.pi)
    have hsimp : (∫ θ in (0 : ℝ)..Real.pi, h (Real.pi - θ)) = ∫ θ in (0 : ℝ)..Real.pi, -h θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp only [h]; rw [Real.sin_pi_sub, Real.cos_pi_sub]; ring
    rw [sub_self, sub_zero, hsimp, intervalIntegral.integral_neg] at hrefl; linarith
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), h θ = 0 := by
    have hshift := intervalIntegral.integral_comp_add_right h Real.pi (a := 0) (b := Real.pi)
    have hsimp : (∫ θ in (0 : ℝ)..Real.pi, h (θ + Real.pi)) = ∫ θ in (0 : ℝ)..Real.pi, -h θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp only [h]; rw [Real.sin_add_pi, Real.cos_add_pi,
          show r * -Real.sin θ = -(r * Real.sin θ) by ring, regularizedSign_neg hw]; ring
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring, hsimp,
      intervalIntegral.integral_neg] at hshift; linarith [h1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_regSign_cos_sin w r 0 Real.pi hw)
    (intervalIntegrable_regSign_cos_sin w r Real.pi (2 * Real.pi) hw), h1, h2, add_zero]

/-- For linear $g(x) = k_1 x + k_2$ ($\deg g \le 1$) and $w > 0$:
$$F_{0,w}(r) = \frac{1}{2\pi}\bigl(I(f, r) + 2 g(0)\, I_w(r)\bigr).$$ -/
theorem regularizedAveragedFunc_eq_of_deg_le_one {f g : ℝ[X]} (hg : g.natDegree ≤ 1)
    {w r : ℝ} (hw : 0 < w) :
    regularizedAveragedFunc f g w r =
      (1 / (2 * Real.pi)) * (oddPolarIntegral f r + 2 * g.coeff 0 * regEvenUnitIntegral w r) := by
  have hg_eval : ∀ x : ℝ, g.eval x = g.coeff 1 * x + g.coeff 0 := fun x ↦ by
    have h := congrArg (Polynomial.eval x) (Polynomial.eq_X_add_C_of_natDegree_le_one hg)
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using h
  rw [regularizedAveragedFunc_def]; congr 1
  have hf_int : IntervalIntegrable (fun θ ↦ f.eval (r * Real.cos θ) * r * Real.sin θ ^ 2)
      volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  have h1_int := (intervalIntegrable_regSign_cos_sin w r 0 (2 * Real.pi) hw).const_mul (g.coeff 1)
  have h2_int := (intervalIntegrable_regSign_sin w r 0 (2 * Real.pi) hw).const_mul (g.coeff 0)
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), regularizedAvgIntegrand f g w r θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((f.eval (r * Real.cos θ) * r * Real.sin θ ^ 2 +
          g.coeff 1 * (regularizedSign w (r * Real.sin θ) * (r * Real.cos θ) * Real.sin θ)) +
          g.coeff 0 * (regularizedSign w (r * Real.sin θ) * Real.sin θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [regularizedAvgIntegrand_apply, regularizedPerturbation_apply, hg_eval]; ring
  rw [hcongr, intervalIntegral.integral_add (hf_int.add h1_int) h2_int,
    intervalIntegral.integral_add hf_int h1_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← oddPolarIntegral_def,
    integral_regularizedSign_cos_sin_zero hw r, mul_zero, add_zero]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun θ ↦ regularizedSign w (r * Real.sin θ) * Real.sin θ) Real.pi (a := 0) (b := Real.pi)
  have hper : (∫ θ in (0 : ℝ)..Real.pi,
      regularizedSign w (r * Real.sin (θ + Real.pi)) * Real.sin (θ + Real.pi)) =
      regEvenUnitIntegral w r := by
    rw [regEvenUnitIntegral_def]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [Real.sin_add_pi, show r * -Real.sin θ = -(r * Real.sin θ) by ring,
        regularizedSign_neg hw]; ring
  rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring, hper] at hshift
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_regSign_sin w r 0 Real.pi hw)
    (intervalIntegrable_regSign_sin w r Real.pi (2 * Real.pi) hw)).symm
  rw [hsplit, ← regEvenUnitIntegral_def, ← hshift]; ring

/-- For $0 < r \le w$, $I_w(r) = \frac{\pi r}{2 w}$. -/
theorem regEvenUnitIntegral_le {w r : ℝ} (hw : 0 < w) (hr : 0 < r) (hrw : r ≤ w) :
    regEvenUnitIntegral w r = Real.pi * r / (2 * w) := by
  rw [regEvenUnitIntegral_def]
  have hcongr : (∫ θ in (0 : ℝ)..Real.pi, regularizedSign w (r * Real.sin θ) * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi, (r / w) * Real.sin θ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have habs : |r * Real.sin θ / w| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hw]
      exact (div_le_one hw).mpr ((mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)).trans hrw)
    have hbd := abs_le.mp habs
    rw [regularizedSign_eq_max_min hw, min_eq_right hbd.2, max_eq_right hbd.1]; ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi, sub_zero]; ring

/-- For $0 < w < r$, $I_w(r) = \frac{r}{w}\arcsin\bigl(\frac{w}{r}\bigr) +
\sqrt{1 - \bigl(\frac{w}{r}\bigr)^2}$. -/
theorem regEvenUnitIntegral_gt {w r : ℝ} (hw : 0 < w) (hwr : w < r) :
    regEvenUnitIntegral w r =
      (r / w) * Real.arcsin (w / r) + Real.sqrt (1 - (w / r) ^ 2) := by
  have hr : 0 < r := hw.trans hwr
  set α := Real.arcsin (w / r)
  have hα_pos : 0 < α := Real.arcsin_pos.mpr (div_pos hw hr)
  have hα_lt : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hr).mpr hwr)
  have hsinα : Real.sin α = w / r :=
    Real.sin_arcsin (by linarith [div_pos hw hr]) ((div_lt_one hr).mpr hwr).le
  have hcosα : Real.cos α = Real.sqrt (1 - (w / r) ^ 2) := by rw [← hsinα, Real.cos_arcsin, hsinα]
  let F : ℝ → ℝ := fun θ ↦ regularizedSign w (r * Real.sin θ) * Real.sin θ
  have hsplit : regEvenUnitIntegral w r =
      (∫ θ in (0 : ℝ)..α, F θ) + (∫ θ in α..(Real.pi - α), F θ) +
        ∫ θ in (Real.pi - α)..Real.pi, F θ := by
    rw [regEvenUnitIntegral_def]
    have ha := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_regSign_sin w r 0 α hw)
      (intervalIntegrable_regSign_sin w r α Real.pi hw)).symm
    have hb := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_regSign_sin w r α (Real.pi - α) hw)
      (intervalIntegrable_regSign_sin w r (Real.pi - α) Real.pi hw)).symm
    change ∫ θ in (0 : ℝ)..Real.pi, F θ = _ at ha; change ∫ θ in α..Real.pi, F θ = _ at hb; linarith
  have hI1 : ∫ θ in (0 : ℝ)..α, F θ = (r / w) * (α / 2 - Real.sin α * Real.cos α / 2) := by
    have hc : ∫ θ in (0 : ℝ)..α, F θ = ∫ θ in (0 : ℝ)..α, (r / w) * Real.sin θ ^ 2 := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le hα_pos.le] at hθ
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
      have hsin_le := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
        ⟨by linarith [Real.pi_pos], hα_lt.le⟩ hθ.2
      have habs : |r * Real.sin θ| ≤ w := by
        rw [abs_mul, abs_of_pos hr, abs_of_nonneg hsin_nn]
        calc r * Real.sin θ ≤ r * Real.sin α := mul_le_mul_of_nonneg_left hsin_le hr.le
          _ = w := by rw [hsinα, mul_div_cancel₀ w hr.ne']
      dsimp only [F]; rw [regularizedSign_eq_div_of_abs_le habs]; ring
    rw [hc, intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_zero, Real.cos_zero, mul_one, sub_zero]; ring
  have hI3 : ∫ θ in (Real.pi - α)..Real.pi, F θ = ∫ θ in (0 : ℝ)..α, F θ := by
    have hrefl := intervalIntegral.integral_comp_sub_left F Real.pi (a := 0) (b := α)
    have hsimp : (∫ θ in (0 : ℝ)..α, F (Real.pi - θ)) = ∫ θ in (0 : ℝ)..α, F θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [F]; rw [Real.sin_pi_sub]
    rw [sub_zero, hsimp] at hrefl; exact hrefl.symm
  have hI2 : ∫ θ in α..(Real.pi - α), F θ = 2 * Real.cos α := by
    have hc : ∫ θ in α..(Real.pi - α), F θ = ∫ θ in α..(Real.pi - α), Real.sin θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith : α ≤ Real.pi - α)] at hθ
      have hsin_ge : Real.sin α ≤ Real.sin θ := by
        rcases le_total θ (Real.pi / 2) with hle | hge
        · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hα_lt.le⟩
            ⟨by linarith [hθ.1, Real.pi_pos], hle⟩ hθ.1
        · rw [← Real.sin_pi_sub θ]
          exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hα_lt.le⟩
            ⟨by linarith [hθ.2], by linarith⟩ (by linarith [hθ.2])
      have hle_w : w ≤ r * Real.sin θ := by
        calc w = r * Real.sin α := by rw [hsinα, mul_div_cancel₀ w hr.ne']
          _ ≤ r * Real.sin θ := mul_le_mul_of_nonneg_left hsin_ge hr.le
      dsimp only [F]; rw [regularizedSign_eq_one_of_le hw hle_w, one_mul]
    rw [hc, integral_sin, Real.cos_pi_sub]; ring
  rw [hsplit, hI3, hI1, hI2, hsinα, hcosα]; field_simp [hw.ne', hr.ne']; ring

/-! ### 4. Derivatives and $O(w^2)$ $C^k$-Convergence -/

/-- Explicit first derivative of `regEvenUnitIntegral w` on $(w, \infty)$:
$\frac{1}{w}\arcsin(w/r) - \frac{\sqrt{r^2 - w^2}}{r^2}$. -/
@[expose] def regEvenUnitIntegralDeriv (w r : ℝ) : ℝ :=
  (1 / w) * Real.arcsin (w / r) - Real.sqrt (r ^ 2 - w ^ 2) / r ^ 2

theorem regEvenUnitIntegralDeriv_def (w r : ℝ) :
    regEvenUnitIntegralDeriv w r =
      (1 / w) * Real.arcsin (w / r) - Real.sqrt (r ^ 2 - w ^ 2) / r ^ 2 := rfl

private lemma sqrt_one_sub_div_sq {w r : ℝ} (hw : 0 < w) (hwr : w < r) :
    Real.sqrt (1 - (w / r) ^ 2) = Real.sqrt (r ^ 2 - w ^ 2) / r := by
  have hr : 0 < r := hw.trans hwr
  rw [show 1 - (w / r) ^ 2 = (r ^ 2 - w ^ 2) / r ^ 2 by field_simp [hr.ne'],
    Real.sqrt_div (by nlinarith [hw, hwr]), Real.sqrt_sq hr.le]

theorem hasDerivAt_regEvenUnitIntegral_of_lt {w r : ℝ} (hw : 0 < w) (hwr : w < r) :
    HasDerivAt (regEvenUnitIntegral w) (regEvenUnitIntegralDeriv w r) r := by
  have hr : 0 < r := hw.trans hwr
  have hsq_pos : 0 < r ^ 2 - w ^ 2 := by nlinarith
  have hsq_ne : Real.sqrt (r ^ 2 - w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have hsq2 : Real.sqrt (r ^ 2 - w ^ 2) ^ 2 = r ^ 2 - w ^ 2 := Real.sq_sqrt hsq_pos.le
  have hd_inv : HasDerivAt (fun t : ℝ ↦ w / t) (-w / r ^ 2) r :=
    ((hasDerivAt_inv hr.ne').const_mul w).congr_deriv (by ring)
  have hd_arc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (w / r) ^ 2)) (w / r) :=
    Real.hasDerivAt_arcsin (by have := div_pos hw hr; linarith) ((div_lt_one hr).mpr hwr).ne
  have h1 : HasDerivAt (fun t : ℝ ↦ (t / w) * Real.arcsin (w / t))
      ((1 / w) * Real.arcsin (w / r) - 1 / Real.sqrt (r ^ 2 - w ^ 2)) r := by
    refine (((hasDerivAt_id' r).div_const w).mul (hd_arc.comp r hd_inv)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [sqrt_one_sub_div_sq hw hwr]; field_simp [hw.ne', hr.ne', hsq_ne]; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - w ^ 2) / t)
      (w ^ 2 / (r ^ 2 * Real.sqrt (r ^ 2 - w ^ 2))) r := by
    have hd_sq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - w ^ 2))
        (2 * r / (2 * Real.sqrt (r ^ 2 - w ^ 2))) r :=
      (((hasDerivAt_pow 2 r).congr_deriv (by simp)).sub_const (w ^ 2)).sqrt hsq_pos.ne'
    refine (hd_sq.div (hasDerivAt_id' r) hr.ne').congr_deriv ?_
    field_simp [hr.ne', hsq_ne]; nlinarith [hsq2]
  have hsum : HasDerivAt (fun t : ℝ ↦ (t / w) * Real.arcsin (w / t) +
      Real.sqrt (t ^ 2 - w ^ 2) / t) (regEvenUnitIntegralDeriv w r) r := by
    refine (h1.add h2).congr_deriv ?_
    rw [regEvenUnitIntegralDeriv_def]; field_simp [hw.ne', hr.ne', hsq_ne]; nlinarith [hsq2]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hwr] with t ht
  rw [regEvenUnitIntegral_gt hw ht, sqrt_one_sub_div_sq hw ht]

theorem hasDerivAt_regEvenUnitIntegralDeriv_of_lt {w r : ℝ} (hw : 0 < w) (hwr : w < r) :
    HasDerivAt (regEvenUnitIntegralDeriv w)
      (-2 * w ^ 2 / (r ^ 3 * Real.sqrt (r ^ 2 - w ^ 2))) r := by
  have hr : 0 < r := hw.trans hwr
  have hsq_pos : 0 < r ^ 2 - w ^ 2 := by nlinarith
  have hsq_ne : Real.sqrt (r ^ 2 - w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have hsq2 : Real.sqrt (r ^ 2 - w ^ 2) ^ 2 = r ^ 2 - w ^ 2 := Real.sq_sqrt hsq_pos.le
  have hd_inv : HasDerivAt (fun t : ℝ ↦ w / t) (-w / r ^ 2) r :=
    ((hasDerivAt_inv hr.ne').const_mul w).congr_deriv (by ring)
  have hd_arc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (w / r) ^ 2)) (w / r) :=
    Real.hasDerivAt_arcsin (by have := div_pos hw hr; linarith) ((div_lt_one hr).mpr hwr).ne
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / w) * Real.arcsin (w / t))
      (-1 / (r * Real.sqrt (r ^ 2 - w ^ 2))) r := by
    refine ((hd_arc.comp r hd_inv).const_mul (1 / w)).congr_deriv ?_
    rw [sqrt_one_sub_div_sq hw hwr]; field_simp [hw.ne', hr.ne', hsq_ne]
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - w ^ 2) / t ^ 2)
      ((-r ^ 2 + 2 * w ^ 2) / (r ^ 3 * Real.sqrt (r ^ 2 - w ^ 2))) r := by
    have hd_sq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - w ^ 2))
        (2 * r / (2 * Real.sqrt (r ^ 2 - w ^ 2))) r :=
      (((hasDerivAt_pow 2 r).congr_deriv (by simp)).sub_const (w ^ 2)).sqrt hsq_pos.ne'
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r :=
      (hasDerivAt_pow 2 r).congr_deriv (by simp)
    refine (hd_sq.div hpow (pow_ne_zero 2 hr.ne')).congr_deriv ?_
    field_simp [hr.ne', hsq_ne]; nlinarith [hsq2]
  refine (hd1.sub hd2).congr_deriv ?_
  field_simp [hr.ne', hsq_ne]; ring

private lemma ftc_nonneg_le_mul_cube {f f' : ℝ → ℝ} {u K : ℝ} (hu : 0 ≤ u)
    (hf0 : f 0 = 0) (hf'c : ContinuousOn f' (Set.Icc 0 u))
    (hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Icc 0 u, 0 ≤ f' t ∧ f' t ≤ K * u ^ 2) :
    0 ≤ f u ∧ f u ≤ K * u ^ 3 := by
  have hftc : f u = ∫ t in (0 : ℝ)..u, f' t := by
    have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
      (hf'c.intervalIntegrable_of_Icc hu)).symm
    linarith
  rw [hftc]
  refine ⟨intervalIntegral.integral_nonneg hu fun t ht ↦ (hbd t ht).1, ?_⟩
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := K * u ^ 2) fun t ht ↦ by
    have hm := hbd t (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hu ▸ ht))
    rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu] at hnorm
  calc ∫ t in (0 : ℝ)..u, f' t ≤ |∫ t in (0 : ℝ)..u, f' t| := le_abs_self _
    _ ≤ K * u ^ 2 * u := hnorm
    _ = K * u ^ 3 := by ring

private lemma sqrt_one_sub_sq_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    1 / 2 ≤ Real.sqrt (1 - t ^ 2) ∧ Real.sqrt (1 - t ^ 2) ≤ 1 ∧ 0 < Real.sqrt (1 - t ^ 2) := by
  have hge : 1 / 2 ≤ Real.sqrt (1 - t ^ 2) := by
    have h := Real.sqrt_le_sqrt (by nlinarith : (1 / 2 : ℝ) ^ 2 ≤ 1 - t ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  exact ⟨hge, Real.sqrt_le_one.mpr (by nlinarith), by linarith⟩

theorem regEvenUnitIntegralDeriv_bounds {w r : ℝ} (hw : 0 < w) (h2wr : 2 * w ≤ r) :
    0 ≤ regEvenUnitIntegralDeriv w r ∧ regEvenUnitIntegralDeriv w r ≤ 4 * w ^ 2 / r ^ 3 := by
  have hr : 0 < r := by linarith
  have hwr : w < r := by linarith
  let u := w / r
  have hu_nn : 0 ≤ u := div_nonneg hw.le hr.le
  have hu_le : u ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  let ψ : ℝ → ℝ := fun t ↦ Real.arcsin t - t * Real.sqrt (1 - t ^ 2)
  let dψ : ℝ → ℝ := fun t ↦ 2 * t ^ 2 / Real.sqrt (1 - t ^ 2)
  have hψ_d : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt ψ (dψ t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu_le]
    have hsq_ne := (Real.sqrt_pos.mpr h1t).ne'
    have hsq2 := Real.sq_sqrt h1t.le
    have ha := Real.hasDerivAt_arcsin (by linarith [ht.1] : t ≠ -1) (by linarith [ht.2, hu_le])
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by norm_num)
    have hb : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t :=
      (hsub.sqrt h1t.ne').congr_deriv (by field_simp [hsq_ne])
    refine (ha.sub ((hasDerivAt_id' t).mul hb)).congr_deriv ?_
    dsimp [dψ]; field_simp [hsq_ne]; nlinarith [hsq2]
  have hdψ_c : ContinuousOn dψ (Set.Icc 0 u) :=
    ContinuousOn.div (by fun_prop) (Continuous.continuousOn (by fun_prop)) fun t ht ↦
      (sqrt_one_sub_sq_bounds ht.1 (ht.2.trans hu_le)).2.2.ne'
  have hftc := ftc_nonneg_le_mul_cube (K := 4) hu_nn (by simp [ψ]) hdψ_c hψ_d fun t ht ↦ by
    obtain ⟨hge, _, hpos⟩ := sqrt_one_sub_sq_bounds ht.1 (ht.2.trans hu_le)
    refine ⟨div_nonneg (by positivity) hpos.le, (div_le_iff₀ hpos).mpr ?_⟩
    have h2 : 2 * t ^ 2 ≤ 2 * u ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2)
      zero_le_two
    nlinarith [sq_nonneg u]
  have heq : regEvenUnitIntegralDeriv w r = (1 / w) * ψ u := by
    rw [regEvenUnitIntegralDeriv_def,
      show Real.sqrt (r ^ 2 - w ^ 2) / r ^ 2 = (Real.sqrt (r ^ 2 - w ^ 2) / r) / r by ring,
      ← sqrt_one_sub_div_sq hw hwr]
    dsimp [ψ, u]; field_simp [hw.ne', hr.ne']
  rw [heq]
  refine ⟨mul_nonneg (one_div_nonneg.mpr hw.le) hftc.1, ?_⟩
  calc (1 / w) * ψ u ≤ (1 / w) * (4 * u ^ 3) :=
        mul_le_mul_of_nonneg_left hftc.2 (one_div_nonneg.mpr hw.le)
    _ = 4 * w ^ 2 / r ^ 3 := by dsimp [u]; field_simp [hw.ne', hr.ne']

private lemma regEvenUnitIntegral_error_zero {w r : ℝ} (hw : 0 < w) (h2wr : 2 * w ≤ r) :
    |regEvenUnitIntegral w r - 2| ≤ 3 * (w / r) ^ 2 := by
  have hr : 0 < r := by linarith
  have hwr : w < r := by linarith
  let u := w / r
  have hu_nn : 0 ≤ u := div_nonneg hw.le hr.le
  have hu_le : u ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  let φ : ℝ → ℝ := fun t ↦ Real.arcsin t - t
  let dφ : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (1 - t ^ 2) - 1
  have hφ_d : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt φ (dφ t) t := fun t ht ↦
    (Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2, hu_le])).sub (hasDerivAt_id t)
  have hdφ_c : ContinuousOn dφ (Set.Icc 0 u) :=
    ContinuousOn.sub (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
      fun t ht ↦ (sqrt_one_sub_sq_bounds ht.1 (ht.2.trans hu_le)).2.2.ne') continuousOn_const
  have hftc := ftc_nonneg_le_mul_cube (K := 2) hu_nn (by simp [φ]) hdφ_c hφ_d fun t ht ↦ by
    obtain ⟨hge, hle, hpos⟩ := sqrt_one_sub_sq_bounds ht.1 (ht.2.trans hu_le)
    have hsq2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
      Real.sq_sqrt (by nlinarith [ht.1, ht.2, hu_le])
    have h1_sub : 1 - Real.sqrt (1 - t ^ 2) ≤ u ^ 2 := by nlinarith [ht.1, ht.2]
    refine ⟨by rw [sub_nonneg, le_div_iff₀ hpos]; linarith, ?_⟩
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]; nlinarith
  have hsq_abs : |Real.sqrt (1 - u ^ 2) - 1| ≤ u ^ 2 := by
    obtain ⟨hge, hle, _⟩ := sqrt_one_sub_sq_bounds hu_nn hu_le
    have hsq2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith [hu_nn, hu_le])
    rw [abs_of_nonpos (by linarith)]; nlinarith
  have hterm1 : |(r / w) * Real.arcsin u - 1| ≤ 2 * u ^ 2 := by
    have heq1 : (r / w) * Real.arcsin u - 1 = (1 / u) * φ u := by
      dsimp [φ, u]; field_simp [hw.ne', hr.ne']
    rw [heq1, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hu_nn), abs_of_nonneg hftc.1]
    have hu_pos : 0 < u := div_pos hw hr
    calc (1 / u) * φ u ≤ (1 / u) * (2 * u ^ 3) :=
          mul_le_mul_of_nonneg_left hftc.2 (one_div_nonneg.mpr hu_nn)
      _ = 2 * u ^ 2 := by field_simp [hu_pos.ne']
  rw [regEvenUnitIntegral_gt hw hwr]
  change |(r / w) * Real.arcsin u + Real.sqrt (1 - u ^ 2) - 2| ≤ 3 * u ^ 2
  rw [show (r / w) * Real.arcsin u + Real.sqrt (1 - u ^ 2) - 2 =
    ((r / w) * Real.arcsin u - 1) + (Real.sqrt (1 - u ^ 2) - 1) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma regEvenUnitIntegral_iteratedDeriv_eq {w r : ℝ} (hw : 0 < w) (hwr : w < r)
    (m : ℕ) :
    iteratedDeriv (m + 2) (regEvenUnitIntegral w) r =
      w ^ 2 * iteratedDeriv m
        (fun t ↦ -2 * (t ^ 3)⁻¹ * (Real.sqrt (t ^ 2 - w ^ 2))⁻¹) r := by
  have hev1 : deriv (regEvenUnitIntegral w) =ᶠ[𝓝 r] regEvenUnitIntegralDeriv w := by
    filter_upwards [Ioi_mem_nhds hwr] with t ht
    exact (hasDerivAt_regEvenUnitIntegral_of_lt hw ht).deriv
  have hev2 : deriv (regEvenUnitIntegralDeriv w) =ᶠ[𝓝 r]
      fun t ↦ -2 * w ^ 2 * ((t ^ 3)⁻¹ * (Real.sqrt (t ^ 2 - w ^ 2))⁻¹) := by
    filter_upwards [Ioi_mem_nhds hwr] with t ht
    rw [(hasDerivAt_regEvenUnitIntegralDeriv_of_lt hw ht).deriv]; ring
  rw [iteratedDeriv_succ', hev1.iteratedDeriv_eq _, iteratedDeriv_succ', hev2.iteratedDeriv_eq _]
  have hfun : (fun t ↦ -2 * w ^ 2 * ((t ^ 3)⁻¹ * (Real.sqrt (t ^ 2 - w ^ 2))⁻¹)) =
      fun t ↦ w ^ 2 * (-2 * (t ^ 3)⁻¹ * (Real.sqrt (t ^ 2 - w ^ 2))⁻¹) := by ext t; ring
  rw [hfun, iteratedDeriv_const_mul_field]

private def partialX (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ G p (1, 0)

private lemma contDiffOn_partialX {U : Set (ℝ × ℝ)} (hU : IsOpen U) {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) : ContDiffOn ℝ (⊤ : ℕ∞) (partialX G) U :=
  (hG.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private lemma iteratedDeriv_partialX_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    ∀ (m : ℕ) (G : ℝ × ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) G U →
      ∀ (r s : ℝ), (r, s) ∈ U →
        iteratedDeriv m (fun t ↦ G (t, s)) r = (partialX^[m] G) (r, s) := by
  intro m
  induction m with
  | zero => intro G _ r s _; simp
  | succ m ih =>
      intro G hG r s hrs
      have hev : (fun t ↦ deriv (fun u ↦ G (u, s)) t) =ᶠ[𝓝 r] fun t ↦ partialX G (t, s) := by
        have hopen_t : IsOpen {t : ℝ | (t, s) ∈ U} :=
          hU.preimage (continuous_id.prodMk continuous_const)
        filter_upwards [hopen_t.mem_nhds hrs] with t hts
        have hd : DifferentiableAt ℝ G (t, s) :=
          (hG.contDiffAt (hU.mem_nhds hts)).differentiableAt (by simp)
        exact (hd.hasFDerivAt.comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t s))).deriv
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m]
      exact ih (partialX G) (contDiffOn_partialX hU hG) r s hrs

private lemma contDiff_poly_eval (p : ℝ[X]) : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ p.eval t) := by
  have h : (fun t ↦ p.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i :=
    funext p.eval_eq_sum_range
  rw [h]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma contDiffAt_regularizedAveragedFunc_gt {f g : ℝ[X]} (hg : g.natDegree ≤ 1)
    {w r : ℝ} (hw : 0 < w) (hwr : w < r) :
    ContDiffAt ℝ (⊤ : ℕ∞) (regularizedAveragedFunc f g w) r := by
  have hfun : regularizedAveragedFunc f g w =ᶠ[𝓝 r] fun t ↦ (1 / (2 * Real.pi)) *
      (oddPolarIntegral f t + 2 * g.coeff 0 *
        ((t / w) * Real.arcsin (w / t) + Real.sqrt (1 - (w / t) ^ 2))) := by
    filter_upwards [Ioi_mem_nhds hwr] with t ht
    rw [regularizedAveragedFunc_eq_of_deg_le_one hg hw, regEvenUnitIntegral_gt hw ht]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hfun
  have hr_pos : 0 < r := hw.trans hwr
  have hodd_cd : ContDiffAt ℝ (⊤ : ℕ∞) (oddPolarIntegral f) r := by
    rw [show oddPolarIntegral f = fun t ↦ ∑ i ∈ Finset.range (f.natDegree / 2 + 1),
        Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i * t ^ (2 * i + 1) from
      funext (oddPolarIntegral_eq_sum f)]
    exact (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)).contDiffAt
  have harc_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ Real.arcsin (w / t)) r :=
    (Real.contDiffAt_arcsin (by have := div_pos hw hr_pos; linarith)
      ((div_lt_one hr_pos).mpr hwr).ne).comp r (contDiffAt_const.div contDiffAt_id hr_pos.ne')
  have hsq_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ Real.sqrt (1 - (w / t) ^ 2)) r := by
    have hpos : 0 < 1 - (w / r) ^ 2 := by
      have := div_pos hw hr_pos; have := (div_lt_one hr_pos).mpr hwr; nlinarith
    have hsqrt_id : ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt (1 - (w / r) ^ 2) :=
      (ContDiffOn.sqrt (contDiffOn_id (s := Set.Ioi (0 : ℝ)))
        fun _ hx ↦ hx.ne').contDiffAt (Ioi_mem_nhds hpos)
    exact hsqrt_id.comp r
      (contDiffAt_const.sub ((contDiffAt_const.div contDiffAt_id hr_pos.ne').pow 2))
  exact contDiffAt_const.mul (hodd_cd.add (contDiffAt_const.mul
    (((contDiffAt_id.div_const w).mul harc_cd).add hsq_cd)))

theorem continuous_regularizedAveragedFunc (f g : ℝ[X]) {w : ℝ} (hw : 0 < w) :
    Continuous (regularizedAveragedFunc f g w) := by
  rw [show regularizedAveragedFunc f g w = fun r ↦ (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), regularizedAvgIntegrand f g w r θ from
    funext (regularizedAveragedFunc_def f g w)]
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 _)
  exact (Real.continuous_sin.comp continuous_snd).mul
    (((f.continuous.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))).mul
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).add
      (((regularizedSign_continuous hw).comp
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).mul
        (g.continuous.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)))))

theorem hasDerivAt_regularizedAveragedFunc_gt {f g : ℝ[X]} (hg : g.natDegree ≤ 1)
    {w r : ℝ} (hw : 0 < w) (hwr : w < r) :
    HasDerivAt (regularizedAveragedFunc f g w) (deriv (regularizedAveragedFunc f g w) r) r :=
  ((contDiffAt_regularizedAveragedFunc_gt hg hw hwr).differentiableAt (by simp)).hasDerivAt

/-- Uniform $O(w^2)$ $C^k$-convergence of `regularizedAveragedFunc f g w` to `averagedFunc f g`
on compact subintervals $[2 r_{\min}, R_{\max}]$ when $\deg g \le 1$. -/
theorem regularizedAveragedFunc_iteratedDeriv_converges {f g : ℝ[X]} (hg : g.natDegree ≤ 1)
    {rmin Rmax : ℝ} (hrmin : 0 < rmin) (_hRmax : 2 * rmin ≤ Rmax) :
    ∀ k : ℕ, ∃ Ck ≥ 0, ∀ w ∈ Set.Ioo 0 rmin, ∀ r ∈ Set.Icc (2 * rmin) Rmax,
      |iteratedDeriv k (regularizedAveragedFunc f g w) r -
        iteratedDeriv k (averagedFunc f g) r| ≤ Ck * w ^ 2 := by
  have heq_diff : ∀ w : ℝ, 0 < w → ∀ r : ℝ, 0 < r →
      (fun t ↦ regularizedAveragedFunc f g w t - averagedFunc f g t) =ᶠ[𝓝 r]
        fun t ↦ (g.coeff 0 / Real.pi) * (regEvenUnitIntegral w t - 2) := by
    intro w hw r hr
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [regularizedAveragedFunc_eq_of_deg_le_one hg hw,
      averagedFunc_eq_odd_add_even ht, evenPolarIntegral_eq_sum,
      show g.natDegree / 2 + 1 = 1 by omega]
    simp only [Finset.sum_range_one, mul_zero, pow_zero, mul_one, Nat.cast_zero, zero_add, div_one]
    field_simp [Real.pi_ne_zero]; ring
  have havg_smooth : ∀ {r : ℝ}, 0 < r → ContDiffAt ℝ (⊤ : ℕ∞) (averagedFunc f g) r := fun hr ↦
    (contDiff_poly_eval (averagedPoly f g)).contDiffAt.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with t ht; exact averagedFunc_eq_eval_averagedPoly ht)
  have hsub_eq : ∀ (k : ℕ) {w r : ℝ}, 0 < w → w < r →
      iteratedDeriv k (regularizedAveragedFunc f g w) r - iteratedDeriv k (averagedFunc f g) r =
        iteratedDeriv k (fun t ↦ regularizedAveragedFunc f g w t - averagedFunc f g t) r :=
    fun k {w r} hw hwr ↦ (iteratedDeriv_sub
      ((contDiffAt_regularizedAveragedFunc_gt hg hw hwr).of_le (by simp))
      ((havg_smooth (hw.trans hwr)).of_le (by simp))).symm
  intro k; rcases k with _ | _ | m
  · refine ⟨|g.coeff 0 / Real.pi| * (3 / (4 * rmin ^ 2)), by positivity, fun w hw r hr ↦ ?_⟩
    have hr_pos : 0 < r := by linarith [hr.1]
    simp only [iteratedDeriv_zero]; rw [(heq_diff w hw.1 r hr_pos).eq_of_nhds, abs_mul]
    have hfrac : (w / r) ^ 2 ≤ w ^ 2 / (4 * rmin ^ 2) := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hr_pos) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hr.1, hrmin]) (sq_nonneg w)
    have hbd := (regEvenUnitIntegral_error_zero (r := r) hw.1 (by linarith [hw.2, hr.1])).trans
      (mul_le_mul_of_nonneg_left hfrac (by norm_num))
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_eq (by ring)
  · refine ⟨|g.coeff 0 / Real.pi| * (4 / (8 * rmin ^ 3)), by positivity, fun w hw r hr ↦ ?_⟩
    have hr_pos : 0 < r := by linarith [hr.1]
    have h2wr : 2 * w ≤ r := by linarith [hw.2, hr.1]
    have hwr : w < r := by linarith [hw.1, h2wr]
    have hd_sub := (hasDerivAt_regEvenUnitIntegral_of_lt hw.1 hwr).sub_const 2
    rw [hsub_eq 1 hw.1 hwr, (heq_diff w hw.1 r hr_pos).iteratedDeriv_eq 1, iteratedDeriv_one,
      deriv_const_mul _ hd_sub.differentiableAt, hd_sub.deriv, abs_mul]
    have hbd := regEvenUnitIntegralDeriv_bounds hw.1 h2wr
    rw [abs_of_nonneg hbd.1]
    have hle : 4 * w ^ 2 / r ^ 3 ≤ 4 * w ^ 2 / (8 * rmin ^ 3) := by
      have : (2 * rmin) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hr.1 3
      rw [div_le_div_iff₀ (pow_pos hr_pos 3) (by positivity)]; nlinarith [sq_nonneg w]
    exact (mul_le_mul_of_nonneg_left (hbd.2.trans hle) (abs_nonneg _)).trans_eq (by ring)
  · let U : Set (ℝ × ℝ) := Set.Ioi (3 * rmin / 2) ×ˢ Set.Iio (2 * rmin ^ 2)
    have hU : IsOpen U := isOpen_Ioi.prod isOpen_Iio
    let Φ : ℝ × ℝ → ℝ := fun p ↦ -2 * (p.1 ^ 3)⁻¹ * (Real.sqrt (p.1 ^ 2 - p.2))⁻¹
    have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U := by
      have hp1_ne : ∀ p ∈ U, p.1 ^ 3 ≠ 0 := fun p hp ↦ by
        rw [Set.mem_prod, Set.mem_Ioi, Set.mem_Iio] at hp
        exact pow_ne_zero 3 (by linarith [hp.1, hrmin] : 0 < p.1).ne'
      have hsub_pos : ∀ p ∈ U, 0 < p.1 ^ 2 - p.2 := fun p hp ↦ by
        rw [Set.mem_prod, Set.mem_Ioi, Set.mem_Iio] at hp; nlinarith [hp.1, hp.2, hrmin]
      exact (contDiffOn_const.mul (((contDiff_fst.pow 3).contDiffOn).inv hp1_ne)).mul
        ((ContDiffOn.sqrt ((contDiff_fst.pow 2).sub contDiff_snd).contDiffOn
          fun p hp ↦ (hsub_pos p hp).ne').inv fun p hp ↦ (Real.sqrt_pos.mpr (hsub_pos p hp)).ne')
    have hiter_cd : ContDiffOn ℝ (⊤ : ℕ∞) (partialX^[m] Φ) U := by
      clear heq_diff havg_smooth hsub_eq; induction m with
      | zero => exact hΦ_cd
      | succ k ih => rw [Function.iterate_succ_apply']; exact contDiffOn_partialX hU ih
    let K : Set (ℝ × ℝ) := Set.Icc (2 * rmin) Rmax ×ˢ Set.Icc 0 (rmin ^ 2)
    have hK_sub : K ⊆ U := fun p hp ↦ by
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hp
      rw [Set.mem_prod, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨by linarith [hp.1.1, hrmin], by linarith [hp.2.2, sq_pos_of_pos hrmin]⟩
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hiter_cd.continuousOn.mono hK_sub)
    refine ⟨|g.coeff 0 / Real.pi| * max M₀ 0, mul_nonneg (abs_nonneg _) (le_max_right _ _),
      fun w hw r hr ↦ ?_⟩
    have hr_pos : 0 < r := by linarith [hr.1]
    have hwr : w < r := by linarith [hw.1, hw.2, hr.1]
    have hconst : iteratedDeriv (m + 2) (fun t : ℝ ↦ regEvenUnitIntegral w t - 2) r =
        iteratedDeriv (m + 2) (regEvenUnitIntegral w) r := by
      rw [iteratedDeriv_succ', show deriv (fun t : ℝ ↦ regEvenUnitIntegral w t - 2) =
        deriv (regEvenUnitIntegral w) from funext fun _ ↦ deriv_sub_const 2, ← iteratedDeriv_succ']
    have hrs_mem : (r, w ^ 2) ∈ K := ⟨hr, ⟨sq_nonneg w, by nlinarith [hw.1, hw.2]⟩⟩
    rw [hsub_eq (m + 2) hw.1 hwr, (heq_diff w hw.1 r hr_pos).iteratedDeriv_eq (m + 2),
      iteratedDeriv_const_mul_field, hconst, regEvenUnitIntegral_iteratedDeriv_eq hw.1 hwr m,
      iteratedDeriv_partialX_eq hU m Φ hΦ_cd r (w ^ 2) (hK_sub hrs_mem),
      abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w)]
    have hbd_val : |(partialX^[m] Φ) (r, w ^ 2)| ≤ max M₀ 0 := by
      have h := hM₀ (r, w ^ 2) hrs_mem; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd_val (sq_nonneg w))
      (abs_nonneg _)).trans_eq (by ring)

/-! ### 5. Small-$w$ Upper Bound on Positive Zeros via $k$-Fold Rolle -/

private lemma card_le_of_no_strictMono {T : Set ℝ} {M : ℕ}
    (hno : ∀ s : Fin (M + 1) → ℝ, StrictMono s → (∀ i, s i ∈ T) → False) :
    T.Finite ∧ Nat.card T ≤ M := by
  have hfin : T.Finite := by
    by_contra hinf
    let emb := Set.Infinite.natEmbedding T hinf
    let F : Finset ℝ := (Finset.range (M + 1)).image (fun k ↦ (emb k).1)
    have hF : F.card = M + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ emb.injective (Subtype.ext h)),
        Finset.card_range]
    let e := F.orderIsoOfFin hF
    refine hno (fun i ↦ (e i).1) ((Subtype.strictMono_coe _).comp e.strictMono) (fun i ↦ ?_)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e i).2; exact hk ▸ (emb k).2
  have := hfin.fintype; refine ⟨hfin, ?_⟩
  by_contra hgt; push Not at hgt
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card T] at hgt
  let e := T.toFinset.orderIsoOfFin rfl
  exact hno (fun i ↦ (e ⟨i.1, Nat.lt_of_lt_of_le i.2 hgt⟩).1)
    (fun _ _ hij ↦ e.strictMono (Fin.mk_lt_mk.mpr hij))
    fun i ↦ Set.mem_toFinset.mp (e ⟨i.1, Nat.lt_of_lt_of_le i.2 hgt⟩).2

private lemma rolle_k_fold_card_le {u v : ℝ} :
    ∀ (m : ℕ) (ϕ : ℝ → ℝ), (∀ r ∈ Set.Icc u v, ContDiffAt ℝ m ϕ r) →
      (∀ r ∈ Set.Icc u v, iteratedDeriv m ϕ r ≠ 0) →
      ∀ (K : ℕ) (s : Fin K → ℝ), StrictMono s → (∀ i, s i ∈ Set.Icc u v) →
        (∀ i, ϕ (s i) = 0) → K ≤ m := by
  intro m; induction m with
  | zero =>
      intro ϕ _ hne K s _ hs_mem hs_zero; by_contra hK
      have hk0 : 0 < K := by omega
      exact hne (s ⟨0, hk0⟩) (hs_mem ⟨0, hk0⟩) (by simpa using hs_zero ⟨0, hk0⟩)
  | succ m ih =>
      intro ϕ hcd hne K s hs_mono hs_mem hs_zero
      by_cases hK : K ≤ 1
      · omega
      have hsub : ∀ i : Fin (K - 1),
          ∃ c ∈ Set.Ioo (s ⟨i.1, by omega⟩) (s ⟨i.1 + 1, by omega⟩), deriv ϕ c = 0 := fun i ↦
        exists_deriv_eq_zero (hs_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
          (fun r hr ↦ ((hcd r ⟨(hs_mem _).1.trans hr.1,
            hr.2.trans (hs_mem _).2⟩).continuousAt).continuousWithinAt)
          ((hs_zero ⟨i.1, by omega⟩).trans (hs_zero ⟨i.1 + 1, by omega⟩).symm)
      choose c hc_mem hc_zero using hsub
      have hc_mono : StrictMono c := fun i j hij ↦
        ((hc_mem i).2.trans_le
          (hs_mono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij)))).trans (hc_mem j).1
      have hle := ih (deriv ϕ) (fun r hr ↦ (hcd r hr).derivWithin (by norm_cast))
        (fun r hr ↦ by rw [← iteratedDeriv_succ']; exact hne r hr) (K - 1) c hc_mono
        (fun i ↦ ⟨(hs_mem _).1.trans (hc_mem i).1.le, (hc_mem i).2.le.trans (hs_mem _).2⟩) hc_zero
      omega

private lemma iteratedDeriv_poly_eval (p : ℝ[X]) :
    ∀ (k : ℕ) (r : ℝ),
      iteratedDeriv k (fun t ↦ p.eval t) r = (Polynomial.derivative^[k] p).eval r := by
  intro k; induction k generalizing p with
  | zero => intro r; simp
  | succ k ih =>
      intro r
      rw [iteratedDeriv_succ', show deriv (fun t ↦ p.eval t) = fun t ↦ p.derivative.eval t from
        funext fun t ↦ (p.hasDerivAt t).deriv, ih p.derivative, Function.iterate_succ_apply]

private lemma iteratedDeriv_poly_rootMultiplicity_ne_zero {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    iteratedDeriv (p.rootMultiplicity a) (fun t ↦ p.eval t) a ≠ 0 := by
  rw [iteratedDeriv_poly_eval, Polynomial.eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) fun hroot ↦ ?_
  have h2 := mul_dvd_mul_left ((Polynomial.X - Polynomial.C a) ^ p.rootMultiplicity a)
    (Polynomial.dvd_iff_isRoot.mpr hroot)
  rw [Polynomial.pow_mul_divByMonic_rootMultiplicity_eq, ← pow_succ] at h2
  exact Polynomial.pow_rootMultiplicity_not_dvd hp a h2

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (r : ℝ) :
    (∑ i ∈ s, p i).eval r = ∑ i ∈ s, (p i).eval r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, ih]

private lemma oddPolarIntegral_eq_mul_poly (f : ℝ[X]) (r : ℝ) :
    let Q : ℝ[X] := ∑ i ∈ Finset.range (f.natDegree / 2 + 1),
      Polynomial.monomial (2 * i) (Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i)
    oddPolarIntegral f r = r * Q.eval r := by
  intro Q
  rw [oddPolarIntegral_eq_sum]
  simp only [Q, eval_finset_sum, Polynomial.eval_monomial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring

private lemma regEvenUnitIntegral_nonneg {w r : ℝ} (hw : 0 < w) (hr : 0 ≤ r) :
    0 ≤ regEvenUnitIntegral w r := by
  rw [regEvenUnitIntegral_def]
  refine intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦ ?_
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hsgn : 0 ≤ regularizedSign w (r * Real.sin θ) := by
    rw [← show regularizedSign w 0 = 0 by simp [regularizedSign_apply, hw.le]]
    exact regularizedSign_mono hw (mul_nonneg hr hsin)
  exact mul_nonneg hsgn hsin

private lemma regEvenUnitIntegral_ge_pi_div_two {w r : ℝ} (hw : 0 < w) (hwr : w ≤ r) :
    Real.pi / 2 ≤ regEvenUnitIntegral w r := by
  have hww : regEvenUnitIntegral w w = Real.pi / 2 := by
    rw [regEvenUnitIntegral_le hw hw le_rfl]; field_simp [hw.ne']
  rw [← hww, regEvenUnitIntegral_def, regEvenUnitIntegral_def]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (intervalIntegrable_regSign_sin w w 0 _ hw)
    (intervalIntegrable_regSign_sin w r 0 Real.pi hw) fun θ hθ ↦ ?_
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  exact mul_le_mul_of_nonneg_right
    (regularizedSign_mono hw (mul_le_mul_of_nonneg_right hwr hsin)) hsin

private lemma regEvenUnitIntegral_abs_le_two {w : ℝ} (hw : 0 < w) (r : ℝ) :
    |regEvenUnitIntegral w r| ≤ 2 := by
  rw [regEvenUnitIntegral_def, ← Real.norm_eq_abs]
  calc ‖∫ θ in (0 : ℝ)..Real.pi, regularizedSign w (r * Real.sin θ) * Real.sin θ‖
      ≤ ∫ θ in (0 : ℝ)..Real.pi, ‖regularizedSign w (r * Real.sin θ) * Real.sin θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le
    _ ≤ ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := intervalIntegral.integral_mono_on Real.pi_pos.le
        (intervalIntegrable_regSign_sin w r 0 Real.pi hw).norm
        (Real.continuous_sin.intervalIntegrable _ _) fun θ hθ ↦ by
          have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsin]
          exact mul_le_of_le_one_left hsin (abs_regularizedSign_le_one hw _)
    _ = 2 := by rw [integral_sin]; norm_num

private lemma card_finset_rootMultiplicity_le {p : ℝ[X]} (S : Finset ℝ)
    (hS : ∀ a ∈ S, 0 < a ∧ p.eval a = 0) :
    ∑ a ∈ S, p.rootMultiplicity a ≤ p.roots.countP (0 < ·) := by
  let M : Multiset ℝ := ∑ a ∈ S, Multiset.replicate (p.rootMultiplicity a) a
  have hcountM : M.countP (0 < ·) = ∑ a ∈ S, p.rootMultiplicity a := by
    dsimp [M]; induction S using Finset.cons_induction with
    | empty => simp
    | cons a S _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Multiset.countP_add, ih fun b hb ↦
          hS b (Finset.mem_cons_of_mem hb), Multiset.countP_eq_card_filter,
          Multiset.filter_eq_self.mpr fun y hy ↦ (Multiset.mem_replicate.mp hy).2 ▸
            (hS a (Finset.mem_cons_self _ _)).1, Multiset.card_replicate]
  have hle : M ≤ p.roots := by
    rw [Multiset.le_iff_count]; intro x; rw [Polynomial.count_roots p, Multiset.count_sum']
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [Multiset.count_replicate, hyx])
        (fun hnot ↦ absurd hx hnot)]; simp
    · rw [Finset.sum_eq_zero fun a ha ↦ by
        simp [Multiset.count_replicate, show a ≠ x from fun h ↦ hx (h ▸ ha)]]
      exact Nat.zero_le _
  rw [← hcountM]; simp only [Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.filter_le_filter _ hle)

/-- For linear $g(x) = k_1 x + k_2$ ($\deg g \le 1$) and `averagedPoly f g ≠ 0`, for all
sufficiently small $w > 0$ the regularized averaged function `regularizedAveragedFunc f g w` has
finitely many positive zeros, at most $\lfloor \deg f / 2 \rfloor + 1$. -/
theorem regularizedAveragedFunc_pos_zeros_card_le_of_small_w {f g : ℝ[X]}
    (hg : g.natDegree ≤ 1) (hp : averagedPoly f g ≠ 0) :
    ∃ w₀ > 0, ∀ w ∈ Set.Ioo 0 w₀,
      Set.Finite {r : ℝ | 0 < r ∧ regularizedAveragedFunc f g w r = 0} ∧
        Nat.card {r : ℝ | 0 < r ∧ regularizedAveragedFunc f g w r = 0} ≤ f.natDegree / 2 + 1 := by
  have hg_div : g.natDegree / 2 = 0 := Nat.div_eq_of_lt (by omega)
  have hdeg_le : (averagedPoly f g).roots.countP (0 < ·) ≤ f.natDegree / 2 + 1 := by
    have h := card_pos_roots_averagedPoly_le f g; omega
  by_cases hb0 : g.coeff 0 = 0
  · refine ⟨1, zero_lt_one, fun w hw ↦ ?_⟩
    have hsub : {r : ℝ | 0 < r ∧ regularizedAveragedFunc f g w r = 0} ⊆
        ((averagedPoly f g).roots.filter (0 < ·)).toFinset := fun r hr ↦ by
      have heq : regularizedAveragedFunc f g w r = (averagedPoly f g).eval r := by
        rw [regularizedAveragedFunc_eq_of_deg_le_one hg hw.1, hb0,
          ← averagedFunc_eq_eval_averagedPoly hr.1, averagedFunc_eq_odd_add_even hr.1,
          evenPolarIntegral_eq_sum]
        simp [show g.natDegree / 2 + 1 = 1 by omega, hb0]
      rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨(Polynomial.mem_roots hp).mpr (heq.symm.trans hr.2), hr.1⟩
    have hfin := (Finset.finite_toSet _).subset hsub; have := hfin.fintype
    refine ⟨hfin, ?_⟩
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact (Finset.card_le_card fun x hx ↦ hsub (Set.mem_toFinset.mp hx)).trans
      ((Multiset.toFinset_card_le _).trans
        ((Multiset.countP_eq_card_filter _ _).symm.trans_le hdeg_le))
  · let P_odd : ℝ[X] := ∑ i ∈ Finset.range (f.natDegree / 2 + 1),
      Polynomial.monomial (2 * i + 1) (Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i)
    let Q_odd : ℝ[X] := ∑ i ∈ Finset.range (f.natDegree / 2 + 1),
      Polynomial.monomial (2 * i) (Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i)
    have hPodd_eq : ∀ r : ℝ, oddPolarIntegral f r = P_odd.eval r := fun r ↦ by
      rw [oddPolarIntegral_eq_sum]; simp only [P_odd, eval_finset_sum, Polynomial.eval_monomial]
    have hPQ_eq : ∀ r : ℝ, P_odd.eval r = r * Q_odd.eval r := fun r ↦ by
      rw [← hPodd_eq]; exact oddPolarIntegral_eq_mul_poly f r
    by_cases hP0 : P_odd = 0
    · refine ⟨1, zero_lt_one, fun w hw ↦ ?_⟩
      have hemp : {r : ℝ | 0 < r ∧ regularizedAveragedFunc f g w r = 0} = ∅ := by
        ext r; refine ⟨fun ⟨hr, h0⟩ ↦ ?_, False.elim⟩
        rw [regularizedAveragedFunc_eq_of_deg_le_one hg hw.1, hPodd_eq, hP0,
          Polynomial.eval_zero, zero_add] at h0
        have hpos : 0 < regEvenUnitIntegral w r := by
          rcases le_or_gt r w with hrw | hwr
          · rw [regEvenUnitIntegral_le hw.1 hr hrw]
            exact div_pos (mul_pos Real.pi_pos hr) (mul_pos two_pos hw.1)
          · linarith [regEvenUnitIntegral_ge_pi_div_two hw.1 hwr.le, Real.pi_pos]
        exact (mul_ne_zero (one_div_ne_zero (by positivity))
          (mul_ne_zero (mul_ne_zero two_ne_zero hb0) hpos.ne')) h0
      rw [hemp]; exact ⟨Set.finite_empty, by simp⟩
    obtain ⟨MQ₀, hMQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn Q_odd.continuous.continuousOn
    let MQ := max MQ₀ 0; have hMQ_nn : 0 ≤ MQ := le_max_right _ _
    have hMQ_bd : ∀ r ∈ Set.Icc (-1 : ℝ) 1, |Q_odd.eval r| ≤ MQ := fun r hr ↦ by
      have h := hMQ₀ r hr; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    let rmin := min (1 / 4 : ℝ) (|g.coeff 0| / (4 * (MQ + 1)))
    have hrmin : 0 < rmin := lt_min (by norm_num) (div_pos (abs_pos.mpr hb0) (by positivity))
    have hrmin_le : rmin ≤ 1 / 4 := min_le_left _ _
    have hP_small : ∀ r ∈ Set.Icc (0 : ℝ) (2 * rmin), |P_odd.eval r| ≤ |g.coeff 0| / 2 := by
      intro r hr
      have hle : rmin * (4 * (MQ + 1)) ≤ |g.coeff 0| :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have h2 : 2 * rmin * MQ ≤ |g.coeff 0| / 2 := by nlinarith [hrmin.le, abs_nonneg (g.coeff 0)]
      rw [hPQ_eq, abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_mul hr.2 (hMQ_bd r ⟨by linarith [hr.1], by linarith [hr.2, hrmin_le]⟩)
        (abs_nonneg _) (by linarith [hrmin])).trans h2
    let w_small := min rmin (Real.pi * |g.coeff 0| / (2 * (MQ + 1)))
    have hw_small : 0 < w_small := lt_min hrmin
      (div_pos (mul_pos Real.pi_pos (abs_pos.mpr hb0)) (by positivity))
    have hno_small : ∀ w ∈ Set.Ioo 0 w_small, ∀ r ∈ Set.Ioc 0 (2 * rmin),
        regularizedAveragedFunc f g w r ≠ 0 := fun w hw r hr h0 ↦ by
      have hw_rmin : w < rmin := hw.2.trans_le (min_le_left _ _)
      rw [regularizedAveragedFunc_eq_of_deg_le_one hg hw.1, hPodd_eq] at h0
      have hsum0 := (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (by positivity))
      rcases le_or_gt r w with hrw | hwr
      · rw [regEvenUnitIntegral_le hw.1 hr.1 hrw, hPQ_eq] at hsum0
        have hfac : r * (Q_odd.eval r + Real.pi * g.coeff 0 / w) = 0 := by
          convert hsum0 using 1; field_simp [hw.1.ne']
        have hzero := (mul_eq_zero.mp hfac).resolve_left hr.1.ne'
        have hq := hMQ_bd r ⟨by linarith [hr.1], by linarith [hrw, hw_rmin, hrmin_le]⟩
        have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (MQ + 1))).mp
          (hw.2.trans_le (min_le_right _ _))
        have hbig : MQ < |Real.pi * g.coeff 0 / w| := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hw.1, lt_div_iff₀ hw.1]
          nlinarith [hw.1, hMQ_nn]
        rw [show Q_odd.eval r = -(Real.pi * g.coeff 0 / w) by linarith, abs_neg] at hq; linarith
      · have hge := regEvenUnitIntegral_ge_pi_div_two hw.1 hwr.le
        have hbd1 : Real.pi * |g.coeff 0| ≤ |2 * g.coeff 0 * regEvenUnitIntegral w r| := by
          rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
            abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ regEvenUnitIntegral w r)]
          nlinarith [mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 2 * |g.coeff 0|)]
        have hbd2 := hP_small r ⟨hr.1.le, hr.2⟩
        rw [show P_odd.eval r = -(2 * g.coeff 0 * regEvenUnitIntegral w r) by linarith,
          abs_neg] at hbd2
        nlinarith [abs_pos.mpr hb0, Real.pi_gt_three]
    have hPodd_deg : 0 < P_odd.degree := by
      rw [← Polynomial.natDegree_pos_iff_degree_pos]; by_contra h0
      have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : P_odd.natDegree = 0)
      have h0val : P_odd.eval 0 = 0 := by rw [hPQ_eq 0, zero_mul]
      rw [hC, Polynomial.eval_C] at h0val; rw [h0val, map_zero] at hC; exact hP0 hC
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp ((Polynomial.tendsto_norm_atTop P_odd hPodd_deg
      tendsto_norm_atTop_atTop).eventually_ge_atTop (4 * |g.coeff 0| + 1))
    let Rmax := max (2 * rmin + 1) R₀
    have hRmax : 2 * rmin ≤ Rmax := by linarith [le_max_left (2 * rmin + 1) R₀]
    have hno_large : ∀ w > 0, ∀ r ≥ Rmax, regularizedAveragedFunc f g w r ≠ 0 :=
      fun w hw r hr h0 ↦ by
      rw [regularizedAveragedFunc_eq_of_deg_le_one hg hw, hPodd_eq] at h0
      have hsum0 := (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (by positivity))
      have hP_ge : 4 * |g.coeff 0| + 1 ≤ |P_odd.eval r| := by
        simpa [Real.norm_eq_abs] using hR₀ r ((le_max_right _ _).trans hr)
      have hreg_bd : |2 * g.coeff 0 * regEvenUnitIntegral w r| ≤ 4 * |g.coeff 0| := by
        rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        nlinarith [mul_le_mul_of_nonneg_left (regEvenUnitIntegral_abs_le_two hw r)
          (by positivity : 0 ≤ 2 * |g.coeff 0|)]
      rw [show P_odd.eval r = -(2 * g.coeff 0 * regEvenUnitIntegral w r) by linarith,
        abs_neg] at hP_ge; linarith
    let Z : Finset ℝ := ((averagedPoly f g).roots.filter (0 < ·)).toFinset
    have hZ_in : ∀ a ∈ Z, a ∈ Set.Ioo (2 * rmin) Rmax := fun a ha ↦ by
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at ha; have ha_pos := ha.2
      have hsplit : averagedFunc f g a = (1 / (2 * Real.pi)) * (P_odd.eval a + 4 * g.coeff 0) := by
        rw [averagedFunc_eq_odd_add_even ha_pos, hPodd_eq, evenPolarIntegral_eq_sum]
        simp [show g.natDegree / 2 + 1 = 1 by omega]; ring
      rw [averagedFunc_eq_eval_averagedPoly ha_pos, (Polynomial.mem_roots hp).mp ha.1] at hsplit
      have h2 : P_odd.eval a = -(4 * g.coeff 0) := by
        linarith [(mul_eq_zero.mp hsplit.symm).resolve_left (one_div_ne_zero (by positivity))]
      refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
      · have h1 := hP_small a ⟨ha_pos.le, not_lt.mp hle⟩
        rw [h2, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
        linarith [abs_pos.mpr hb0]
      · have hP_ge : 4 * |g.coeff 0| + 1 ≤ |P_odd.eval a| := by
          simpa [Real.norm_eq_abs] using hR₀ a ((le_max_right _ _).trans (not_lt.mp hge))
        rw [h2, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hP_ge; linarith
    have ha_loc : ∀ a : Z, ∃ δ ∈ Set.Ioo 0 (min (a.1 - 2 * rmin) (Rmax - a.1) / 2),
        ∃ wa ∈ Set.Ioo 0 rmin, ∀ w ∈ Set.Ioo 0 wa,
          {r ∈ Set.Icc (a.1 - δ) (a.1 + δ) | regularizedAveragedFunc f g w r = 0}.Finite ∧
          Nat.card {r ∈ Set.Icc (a.1 - δ) (a.1 + δ) | regularizedAveragedFunc f g w r = 0} ≤
            (averagedPoly f g).rootMultiplicity a.1 := by
      intro a; obtain ⟨ha_lo, ha_hi⟩ := hZ_in a.1 a.2
      have ha_pos : 0 < a.1 := (mul_pos two_pos hrmin).trans ha_lo
      let k := (averagedPoly f g).rootMultiplicity a.1
      have hiter_ne : iteratedDeriv k (averagedFunc f g) a.1 ≠ 0 := by
        rw [Filter.EventuallyEq.iteratedDeriv_eq k (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ha_pos)
          fun t ht ↦ averagedFunc_eq_eval_averagedPoly ht)]
        exact iteratedDeriv_poly_rootMultiplicity_ne_zero hp a.1
      have hiter_cont : ContinuousAt (iteratedDeriv k (averagedFunc f g)) a.1 := by
        have hc : ContinuousAt (iteratedDeriv k (fun t ↦ (averagedPoly f g).eval t)) a.1 := by
          rw [show iteratedDeriv k (fun t ↦ (averagedPoly f g).eval t) =
              fun t ↦ (Polynomial.derivative^[k] (averagedPoly f g)).eval t from
            funext (iteratedDeriv_poly_eval _ k)]
          exact (Polynomial.derivative^[k] (averagedPoly f g)).continuous.continuousAt
        exact hc.congr (Filter.eventually_of_mem (Ioi_mem_nhds ha_pos) fun t (ht : 0 < t) ↦
          Filter.EventuallyEq.iteratedDeriv_eq k (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
            fun s hs ↦ (averagedFunc_eq_eval_averagedPoly (f := f) (g := g) hs).symm))
      let η := |iteratedDeriv k (averagedFunc f g) a.1| / 2
      have hη : 0 < η := half_pos (abs_pos.mpr hiter_ne)
      obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousAt_iff.mp hiter_cont η hη
      let δmax := min (a.1 - 2 * rmin) (Rmax - a.1) / 2
      have hδmax : 0 < δmax := half_pos (lt_min (sub_pos.mpr ha_lo) (sub_pos.mpr ha_hi))
      let δ := min (δ₁ / 2) (δmax / 2)
      obtain ⟨Ck, hCk_nn, hCk⟩ :=
        regularizedAveragedFunc_iteratedDeriv_converges (f := f) hg hrmin hRmax k
      let wa := min (rmin / 2) (Real.sqrt (η / (2 * (Ck + 1))))
      refine ⟨δ, ⟨lt_min (half_pos hδ₁_pos) (half_pos hδmax),
          (min_le_right _ _).trans_lt (half_lt_self hδmax)⟩,
        wa, ⟨lt_min (half_pos hrmin) (Real.sqrt_pos.mpr (by positivity)),
          (min_le_left _ _).trans_lt (half_lt_self hrmin)⟩, fun w hw ↦ ?_⟩
      have hw_rmin : w ∈ Set.Ioo 0 rmin :=
        ⟨hw.1, hw.2.trans_le ((min_le_left _ _).trans (by linarith [hrmin]))⟩
      have hδ_le : δ ≤ δmax / 2 := min_le_right _ _
      have hdm_lo : 2 * δmax ≤ a.1 - 2 * rmin := by
        dsimp [δmax]; linarith [min_le_left (a.1 - 2 * rmin) (Rmax - a.1)]
      have hdm_hi : 2 * δmax ≤ Rmax - a.1 := by
        dsimp [δmax]; linarith [min_le_right (a.1 - 2 * rmin) (Rmax - a.1)]
      have hIcc_sub : Set.Icc (a.1 - δ) (a.1 + δ) ⊆ Set.Icc (2 * rmin) Rmax := fun r hr ↦
        ⟨by linarith [hr.1, hδ_le, hdm_lo, hδmax], by linarith [hr.2, hδ_le, hdm_hi, hδmax]⟩
      have hne_all : ∀ r ∈ Set.Icc (a.1 - δ) (a.1 + δ),
          iteratedDeriv k (regularizedAveragedFunc f g w) r ≠ 0 := fun r hr h0 ↦ by
        have hle : δ ≤ δ₁ / 2 := min_le_left _ _
        have hclose : |iteratedDeriv k (averagedFunc f g) r -
            iteratedDeriv k (averagedFunc f g) a.1| < η := by
          simpa [Real.dist_eq] using hδ₁_ball
            (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
        have htri := abs_sub_abs_le_abs_sub (iteratedDeriv k (averagedFunc f g) a.1)
          (iteratedDeriv k (averagedFunc f g) r)
        rw [abs_sub_comm] at htri
        have hw_sq : w ^ 2 < η / (2 * (Ck + 1)) := by
          have hsq := pow_lt_pow_left₀ (hw.2.trans_le (min_le_right _ _))
            hw.1.le (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt (by positivity)] at hsq
        have hconv := hCk w hw_rmin r (hIcc_sub hr)
        rw [h0, zero_sub, abs_neg] at hconv
        have ha1 := mul_le_mul_of_nonneg_left hw_sq.le hCk_nn
        have ha2 : Ck * (η / (2 * (Ck + 1))) < η := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
        dsimp [η] at hclose htri ha2; linarith
      refine card_le_of_no_strictMono fun s hs_mono hs_mem ↦ ?_
      have hle := rolle_k_fold_card_le k (regularizedAveragedFunc f g w)
        (fun r hr ↦ (contDiffAt_regularizedAveragedFunc_gt hg hw.1
          (by linarith [hw_rmin.2, (hIcc_sub hr).1])).of_le (by simp))
        hne_all (k + 1) s hs_mono (fun i ↦ (hs_mem i).1) (fun i ↦ (hs_mem i).2)
      omega
    choose δ hδ_spec wa hwa_spec ha_card using ha_loc
    let K_out : Set ℝ := Set.Icc (2 * rmin) Rmax \ ⋃ a : Z, Set.Ioo (a.1 - δ a) (a.1 + δ a)
    have hK_nozero : ∀ r ∈ K_out, averagedFunc f g r ≠ 0 := fun r hr h0 ↦ by
      have hr_pos : 0 < r := by linarith [hr.1.1]
      rw [averagedFunc_eq_eval_averagedPoly hr_pos] at h0
      have hrZ : r ∈ Z := (Multiset.mem_toFinset).mpr
        (Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hp).mpr h0, hr_pos⟩)
      exact hr.2 (Set.mem_iUnion.mpr ⟨⟨r, hrZ⟩, ⟨by linarith [(hδ_spec ⟨r, hrZ⟩).1],
        by linarith [(hδ_spec ⟨r, hrZ⟩).1]⟩⟩)
    obtain ⟨m_out, hm_out, hm_out_bd⟩ : ∃ m_out > 0, ∀ r ∈ K_out, m_out ≤ |averagedFunc f g r| := by
      by_cases hne : K_out.Nonempty
      · have hcont : ContinuousOn (fun r ↦ |averagedFunc f g r|) K_out :=
          ((averagedPoly f g).continuous.continuousOn.congr fun r hr ↦
            averagedFunc_eq_eval_averagedPoly (f := f) (g := g) (r := r) (by linarith [hr.1.1])).abs
        obtain ⟨r₀, hr₀, hmin⟩ :=
          (isCompact_Icc.diff (isOpen_iUnion fun _ : Z ↦ isOpen_Ioo)).exists_isMinOn hne hcont
        exact ⟨|averagedFunc f g r₀|, abs_pos.mpr (hK_nozero r₀ hr₀), fun r hr ↦ hmin hr⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun r hr ↦ False.elim (by rw [hne] at hr; exact hr)⟩
    obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
      regularizedAveragedFunc_iteratedDeriv_converges (f := f) hg hrmin hRmax 0
    let w_out := min (rmin / 2) (Real.sqrt (m_out / (2 * (C₀ + 1))))
    have hw_out : 0 < w_out := lt_min (half_pos hrmin) (Real.sqrt_pos.mpr (by positivity))
    obtain ⟨w_in, hw_in, hwa_le⟩ : ∃ w_in > 0, ∀ a : Z, w_in ≤ wa a := by
      by_cases hZ : (Finset.univ : Finset Z).Nonempty
      · exact ⟨Finset.univ.inf' hZ wa, (Finset.lt_inf'_iff hZ).mpr fun a _ ↦ (hwa_spec a).1,
          fun a ↦ Finset.inf'_le wa (Finset.mem_univ a)⟩
      · exact ⟨rmin / 2, half_pos hrmin, fun a ↦ False.elim (hZ ⟨a, Finset.mem_univ a⟩)⟩
    refine ⟨min w_small (min w_out w_in), lt_min hw_small (lt_min hw_out hw_in), fun w hw ↦ ?_⟩
    have hw_s : w ∈ Set.Ioo 0 w_small := ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
    have hw_o : w ∈ Set.Ioo 0 w_out :=
      ⟨hw.1, hw.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hw_o_rmin : w ∈ Set.Ioo 0 rmin :=
      ⟨hw.1, hw_o.2.trans_le ((min_le_left _ _).trans (by linarith))⟩
    have hno_out : ∀ r ∈ K_out, regularizedAveragedFunc f g w r ≠ 0 := fun r hr h0 ↦ by
      have hconv := hC₀ w hw_o_rmin r hr.1
      simp only [iteratedDeriv_zero] at hconv; rw [h0, zero_sub, abs_neg] at hconv
      have hw_sq : w ^ 2 < m_out / (2 * (C₀ + 1)) := by
        have hsq := pow_lt_pow_left₀ (hw_o.2.trans_le (min_le_right _ _))
          hw.1.le (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have ha1 := mul_le_mul_of_nonneg_left hw_sq.le hC₀_nn
      have ha2 : C₀ * (m_out / (2 * (C₀ + 1))) < m_out := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
      linarith [hm_out_bd r hr]
    let S : Z → Set ℝ := fun a ↦
      {r ∈ Set.Icc (a.1 - δ a) (a.1 + δ a) | regularizedAveragedFunc f g w r = 0}
    have hS_spec : ∀ a : Z,
        (S a).Finite ∧ Nat.card (S a) ≤ (averagedPoly f g).rootMultiplicity a.1 := fun a ↦
      ha_card a w ⟨hw.1, (hw.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans_le
        (hwa_le a)⟩
    have hsub_union : {r : ℝ | 0 < r ∧ regularizedAveragedFunc f g w r = 0} ⊆ ⋃ a : Z, S a := by
      intro r hr; by_contra hnot
      have hr_gt : 2 * rmin < r :=
        by_contra fun hle ↦ hno_small w hw_s r ⟨hr.1, not_lt.mp hle⟩ hr.2
      have hr_lt : r < Rmax := by_contra fun hge ↦ hno_large w hw.1 r (not_lt.mp hge) hr.2
      exact hno_out r ⟨⟨hr_gt.le, hr_lt.le⟩, fun hmem ↦ by
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hmem
        exact hnot (Set.mem_iUnion.mpr ⟨a, ⟨⟨ha.1.le, ha.2.le⟩, hr.2⟩⟩)⟩ hr.2
    have hunion_fin : (⋃ a : Z, S a).Finite := Set.finite_iUnion fun a ↦ (hS_spec a).1
    have := hunion_fin.to_subtype; have := hunion_fin.fintype
    have : ∀ a : Z, Fintype (S a) := fun a ↦ (hS_spec a).1.fintype
    refine ⟨hunion_fin.subset hsub_union, ?_⟩
    have hcard1 := Nat.card_le_card_of_injective (Set.inclusion hsub_union)
      (Set.inclusion_injective hsub_union)
    have hcard2 : Nat.card (⋃ a : Z, S a) ≤ ∑ a : Z, Nat.card (S a) := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (⋃ a : Z, S a),
        show (⋃ a : Z, S a).toFinset = Finset.univ.biUnion fun a : Z ↦ (S a).toFinset from by
          ext x; simp]
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ ↦ by
        rw [Set.toFinset_card (S a), ← Nat.card_eq_fintype_card])
    have hcard3 : ∑ a : Z, Nat.card (S a) ≤ ∑ a ∈ Z, (averagedPoly f g).rootMultiplicity a := by
      rw [← Finset.sum_attach Z fun a ↦ (averagedPoly f g).rootMultiplicity a]
      exact Finset.sum_le_sum fun a _ ↦ (hS_spec a).2
    have hcard4 := card_finset_rootMultiplicity_le Z fun a ha ↦ by
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at ha
      exact ⟨ha.2, (Polynomial.mem_roots hp).mp ha.1⟩
    omega

/-- For ALL $f, g \in \mathbb{R}[X]$ with $\deg g \le 1$, for sufficiently small $w > 0$ any
strictly monotone tuple of isolated positive zeros of `regularizedAveragedFunc f g w` has length
at most $\lfloor \deg f / 2 \rfloor + 1$. -/
theorem regularizedAveragedFunc_isolated_zeros_le_of_small_w {f g : ℝ[X]} (hg : g.natDegree ≤ 1) :
    ∃ w₀ > 0, ∀ w ∈ Set.Ioo 0 w₀, ∀ (N : ℕ) (r : Fin N → ℝ),
      StrictMono r → (∀ i, 0 < r i) →
      (∀ i, regularizedAveragedFunc f g w (r i) = 0 ∧
        ∃ δ > 0, ∀ s ∈ Set.Ioo (r i - δ) (r i + δ) \ {r i},
          regularizedAveragedFunc f g w s ≠ 0) →
      N ≤ f.natDegree / 2 + 1 := by
  by_cases hp : averagedPoly f g = 0
  · have hb0 : g.coeff 0 = 0 := by
      have hodd_cont : Continuous (oddPolarIntegral f) := by
        rw [show oddPolarIntegral f = fun r ↦ ∑ i ∈ Finset.range (f.natDegree / 2 + 1),
            Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i * r ^ (2 * i + 1) from
          funext (oddPolarIntegral_eq_sum f)]; fun_prop
      have hodd0 : oddPolarIntegral f 0 = 0 := by
        rw [oddPolarIntegral_eq_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [pow_succ]
      have hc : ∀ r ∈ Set.Ioi (0 : ℝ), oddPolarIntegral f r = -(4 * g.coeff 0) := fun r hr ↦ by
        have h0 : averagedFunc f g r = 0 := by
          rw [averagedFunc_eq_eval_averagedPoly hr, hp, Polynomial.eval_zero]
        rw [averagedFunc_eq_odd_add_even hr, evenPolarIntegral_eq_sum] at h0
        simp only [show g.natDegree / 2 + 1 = 1 by omega, Finset.sum_range_one, mul_zero,
          pow_zero, mul_one, Nat.cast_zero, zero_add, div_one] at h0
        linarith [(mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (by positivity))]
      have ht : Tendsto (oddPolarIntegral f) (𝓝[>] 0) (𝓝 (-(4 * g.coeff 0))) :=
        tendsto_const_nhds.congr'
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ (hc r hr).symm)
      linarith [tendsto_nhds_unique ht
        ((hodd_cont.continuousWithinAt (s := Set.Ioi 0)).tendsto.trans (by rw [hodd0]))]
    refine ⟨1, zero_lt_one, fun w hw N r _ hr_pos hr_iso ↦ ?_⟩
    by_cases hN : N = 0; · omega
    exfalso; have h0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    obtain ⟨δ, hδ, hne⟩ := (hr_iso h0).2
    let hm := min (r h0 / 2) (δ / 2)
    have hhm : 0 < hm := lt_min (half_pos (hr_pos h0)) (half_pos hδ)
    refine hne (r h0 + hm) ⟨⟨by linarith, by linarith [min_le_right (r h0 / 2) (δ / 2)]⟩,
      fun h ↦ by simp only [Set.mem_singleton_iff] at h; linarith⟩ ?_
    rw [regularizedAveragedFunc_eq_of_deg_le_one hg hw.1, hb0]
    have havg := averagedFunc_eq_odd_add_even (f := f) (g := g) (by linarith [hr_pos h0] :
      0 < r h0 + hm)
    rw [averagedFunc_eq_eval_averagedPoly (by linarith [hr_pos h0]), hp, Polynomial.eval_zero,
      evenPolarIntegral_eq_sum] at havg
    simp only [show g.natDegree / 2 + 1 = 1 by omega, Finset.sum_range_one, mul_zero, pow_zero,
      mul_one, Nat.cast_zero, zero_add, div_one, hb0, zero_mul, add_zero] at havg ⊢
    exact havg.symm
  · obtain ⟨w₀, hw₀, hcard⟩ := regularizedAveragedFunc_pos_zeros_card_le_of_small_w hg hp
    refine ⟨w₀, hw₀, fun w hw N r hr_mono hr_pos hr_iso ↦ ?_⟩
    have := (hcard w hw).1.to_subtype
    calc N = Nat.card (Fin N) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ Nat.card {x : ℝ | 0 < x ∧ regularizedAveragedFunc f g w x = 0} :=
          Nat.card_le_card_of_injective (fun i ↦ ⟨r i, hr_pos i, (hr_iso i).1⟩)
            fun _ _ h ↦ hr_mono.injective (congrArg Subtype.val h)
      _ ≤ f.natDegree / 2 + 1 := (hcard w hw).2

/-! ### 6. Fixed-$w$ Counterexample ($w = 1$, $\deg f = 2$) with Three Simple Zeros -/

/-- Counterexample polynomial $f_{\mathrm{ce}}(x) = (-10\pi - 1/2) + 8 x^2$ of degree $2$. -/
@[expose] def ceF : ℝ[X] :=
  Polynomial.C (-10 * Real.pi - 1 / 2) + Polynomial.C 8 * Polynomial.X ^ 2

theorem ceF_def : ceF = Polynomial.C (-10 * Real.pi - 1 / 2) + Polynomial.C 8 * Polynomial.X ^ 2 :=
  rfl

/-- Counterexample linear polynomial $g_{\mathrm{ce}}(x) = x + 10\pi$ of degree $1$. -/
@[expose] def ceG : ℝ[X] := Polynomial.X + Polynomial.C (10 * Real.pi)

theorem ceG_def : ceG = Polynomial.X + Polynomial.C (10 * Real.pi) := rfl

theorem ceF_natDegree : ceF.natDegree = 2 := by
  rw [ceF_def, Polynomial.natDegree_add_eq_right_of_natDegree_lt,
    Polynomial.natDegree_C_mul_X_pow 2 8 (by norm_num)]
  rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow 2 8 (by norm_num)]; norm_num

theorem ceG_natDegree : ceG.natDegree = 1 := by rw [ceG_def]; exact Polynomial.natDegree_X_add_C _

private lemma evenCosSinSqCoeff_zero : evenCosSinSqCoeff 0 = 1 := by
  have h1 := oddPolarIntegral_eq_sum (1 : ℝ[X]) 1; rw [oddPolarIntegral_def] at h1
  have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 : ℝ[X]).eval (1 * Real.cos θ) * 1 * Real.sin θ ^ 2 = Real.pi := by
    simp only [Polynomial.eval_one, one_mul, mul_one, integral_sin_sq, Real.sin_zero,
      Real.sin_two_pi, sub_zero]; ring
  rw [h2, Polynomial.natDegree_one] at h1
  simp only [Nat.zero_div, zero_add, Finset.sum_range_one, mul_zero,
    AddMonoidAlgebra.coeff_one_zero, mul_one, pow_one] at h1
  exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)

theorem regularizedAveragedFunc_ce_eq {r : ℝ} :
    regularizedAveragedFunc ceF ceG 1 r =
      (-5 * Real.pi - 1 / 4) * r + r ^ 3 + 10 * regEvenUnitIntegral 1 r := by
  have hdeg : ceG.natDegree ≤ 1 := by rw [ceG_natDegree]
  rw [regularizedAveragedFunc_eq_of_deg_le_one hdeg one_pos, oddPolarIntegral_eq_sum, ceF_natDegree]
  simp only [show 2 / 2 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    mul_zero, pow_one, mul_one, ceF_def, ceG_def, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X]
  norm_num; rw [evenCosSinSqCoeff_zero, erratum_oddPolarIntegral_index_counterexample.1]
  field_simp [Real.pi_ne_zero]; ring

/-- At $w = 1$, `regularizedAveragedFunc ceF ceG 1` has three simple positive zeros
$1/2 < r_1 < 2 < r_2 < 5$, exceeding $\lfloor \deg f_{\mathrm{ce}} / 2 \rfloor + 1 = 2$. -/
theorem ce_three_simple_pos_roots :
    ∃ (r : Fin 3 → ℝ) (f' : Fin 3 → ℝ),
      StrictMono r ∧ (∀ i, 0 < r i) ∧ (∀ i, r i ≠ 1) ∧
      (∀ i, regularizedAveragedFunc ceF ceG 1 (r i) = 0) ∧
      (∀ i, HasDerivAt (regularizedAveragedFunc ceF ceG 1) (f' i) (r i)) ∧
      (∀ i, f' i ≠ 0) := by
  let F := regularizedAveragedFunc ceF ceG 1
  let F' : ℝ → ℝ := fun r ↦ -5 * Real.pi - 1 / 4 + 3 * r ^ 2 + 10 * regEvenUnitIntegralDeriv 1 r
  let F'' : ℝ → ℝ := fun r ↦ 6 * r - 20 / (r ^ 3 * Real.sqrt (r ^ 2 - 1))
  have hF_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1, F r = r ^ 3 - r / 4 := fun r hr ↦ by
    dsimp [F]; rw [regularizedAveragedFunc_ce_eq, regEvenUnitIntegral_le one_pos hr.1 hr.2.le]; ring
  have hF_half : F (1 / 2) = 0 := by rw [hF_le (1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
  have hF_deriv_half : HasDerivAt F (1 / 2) (1 / 2) := by
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 3 - r / 4) (1 / 2) (1 / 2) :=
      ((hasDerivAt_pow 3 (1 / 2 : ℝ)).sub ((hasDerivAt_id' (1 / 2 : ℝ)).div_const 4)).congr_deriv
        (by norm_num)
    exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)) hF_le)
  have hF_1 : F 1 = 3 / 4 := by
    dsimp [F]; rw [regularizedAveragedFunc_ce_eq, regEvenUnitIntegral_le one_pos one_pos le_rfl]
    ring
  have hF_2 : F 2 < 0 := by
    dsimp [F]; rw [regularizedAveragedFunc_ce_eq, regEvenUnitIntegral_gt one_pos (by norm_num)]
    have harc : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have hsq3 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 2 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq3_lt : Real.sqrt 3 < 7 / 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    rw [harc, hsq3]; linarith [Real.pi_gt_three]
  have hF_5 : 0 < F 5 := by
    dsimp [F]; rw [regularizedAveragedFunc_ce_eq]
    linarith [regEvenUnitIntegral_nonneg one_pos (by norm_num : (0 : ℝ) ≤ 5), Real.pi_lt_four]
  have hF_cont : ContinuousOn F (Set.Ici 1) :=
    (continuous_regularizedAveragedFunc ceF ceG one_pos).continuousOn
  have hF_d1 : ∀ r ∈ Set.Ioi (1 : ℝ), HasDerivAt F (F' r) r := fun r hr ↦ by
    have ha := ((hasDerivAt_id r).const_mul (-5 * Real.pi - 1 / 4)).add (hasDerivAt_pow 3 r)
    exact ((ha.add ((hasDerivAt_regEvenUnitIntegral_of_lt one_pos hr).const_mul 10)).congr_deriv
      (by dsimp [F']; ring)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Ioi_mem_nhds hr) fun t _ ↦ by dsimp only [F]; exact regularizedAveragedFunc_ce_eq)
  have hF'_d2 : ∀ r ∈ Set.Ioi (1 : ℝ), HasDerivAt F' (F'' r) r := fun r hr ↦ by
    have ha := (hasDerivAt_const r (-5 * Real.pi - 1 / 4)).add ((hasDerivAt_pow 2 r).const_mul 3)
    exact (ha.add ((hasDerivAt_regEvenUnitIntegralDeriv_of_lt one_pos hr).const_mul 10)).congr_deriv
      (by dsimp [F'']; simp only [one_pow]; ring)
  have hF''_mono : StrictMonoOn F'' (Set.Ioi 1) := fun x (hx : 1 < x) y _ hxy ↦ by
    have hx_pos : 0 < x := one_pos.trans hx; have hy_pos : 0 < y := hx_pos.trans hxy
    have hsqx : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hprod : x ^ 3 * Real.sqrt (x ^ 2 - 1) < y ^ 3 * Real.sqrt (y ^ 2 - 1) :=
      mul_lt_mul (pow_lt_pow_left₀ hxy hx_pos.le (by norm_num))
        (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)).le hsqx (by positivity)
    have hfrac := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 20)
      (mul_pos (pow_pos hx_pos 3) hsqx) hprod
    dsimp [F'']; linarith
  have hF'_max_two : ∀ x y z : ℝ, 1 < x → x < y → y < z →
      F' x = 0 → F' y = 0 → F' z = 0 → False := fun x y z hx hxy hyz hfx hfy hfz ↦ by
    obtain ⟨u, hu, hdu⟩ := exists_deriv_eq_zero hxy (fun r hr ↦
      (hF'_d2 r (hx.trans_le hr.1)).continuousAt.continuousWithinAt) (hfx.trans hfy.symm)
    obtain ⟨v, hv, hdv⟩ := exists_deriv_eq_zero hyz (fun r hr ↦
      (hF'_d2 r ((hx.trans hxy).trans_le hr.1)).continuousAt.continuousWithinAt)
      (hfy.trans hfz.symm)
    rw [(hF'_d2 u (hx.trans hu.1)).deriv] at hdu
    rw [(hF'_d2 v ((hx.trans hxy).trans hv.1)).deriv] at hdv
    linarith [hF''_mono (hx.trans hu.1) ((hx.trans hxy).trans hv.1) (hu.2.trans hv.1)]
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2)
    (hF_cont.mono fun _ hx ↦ hx.1) ⟨hF_2, by linarith [hF_1]⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 5)
    (hF_cont.mono fun _ hx ↦ le_trans (by norm_num) hx.1) ⟨hF_2, hF_5⟩
  have hr₁_gt1 : 1 < r₁ := hr₁_mem.1; have hr₂_gt1 : 1 < r₂ := by linarith [hr₂_mem.1]
  have hr₁₂ : r₁ < r₂ := hr₁_mem.2.trans hr₂_mem.1
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_deriv_eq_zero hr₁₂ (fun r hr ↦
    (hF_d1 r (hr₁_gt1.trans_le hr.1)).continuousAt.continuousWithinAt) (hr₁_eq.trans hr₂_eq.symm)
  rw [(hF_d1 c₂ (hr₁_gt1.trans hc₂_mem.1)).deriv] at hc₂_eq
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_hasDerivAt_eq_slope F F' hr₁_gt1
    (hF_cont.mono fun _ hx ↦ hx.1) fun r hr ↦ hF_d1 r hr.1
  have hξ_neg : F' ξ < 0 := by
    rw [hr₁_eq, hF_1] at hξ_deriv; rw [show F' ξ = -(3 / 4) / (r₁ - 1) by linarith]
    exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hr₁_gt1)
  have hF'_cont1 : ContinuousAt F' 1 := by
    rw [show F' = fun r ↦ -5 * Real.pi - 1 / 4 + 3 * r ^ 2 +
        10 * (Real.arcsin (1 / r) - Real.sqrt (r ^ 2 - 1) / r ^ 2) from funext fun r ↦ by
      simp only [F', regEvenUnitIntegralDeriv_def, one_div_one, one_mul, one_pow]]
    have hsq : ContinuousAt (fun r : ℝ ↦ Real.sqrt (r ^ 2 - 1)) 1 :=
      Real.continuous_sqrt.continuousAt.comp ((continuousAt_id.pow 2).sub continuousAt_const)
    exact ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
      (continuousAt_const.mul ((Real.continuous_arcsin.continuousAt.comp
        (continuousAt_const.div continuousAt_id one_ne_zero)).sub
        (hsq.div (continuousAt_id.pow 2) (by norm_num)))))
  have hF'_1 : F' 1 = 11 / 4 := by
    simp only [F', regEvenUnitIntegralDeriv_def, one_div_one, one_mul, one_pow, sub_self,
      Real.sqrt_zero, zero_div, sub_zero, Real.arcsin_one]; ring
  obtain ⟨η₀, hη₀, hball⟩ := Metric.continuousAt_iff.mp hF'_cont1 (1 : ℝ) zero_lt_one
  let η : ℝ := 1 + min (η₀ / 2) ((ξ - 1) / 2)
  have hη_gt1 : 1 < η := by linarith [lt_min (half_pos hη₀) (half_pos (sub_pos.mpr hξ_mem.1))]
  have hη_ltξ : η < ξ := by linarith [min_le_right (η₀ / 2) ((ξ - 1) / 2), hξ_mem.1]
  have hη_pos : 0 < F' η := by
    have hdist : dist η 1 < η₀ := by
      dsimp only [η]; rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_left (η₀ / 2) ((ξ - 1) / 2)],
        by linarith [min_le_left (η₀ / 2) ((ξ - 1) / 2)]⟩
    have hbd := hball hdist; rw [Real.dist_eq, hF'_1, abs_lt] at hbd; linarith
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := intermediate_value_Ioo' hη_ltξ.le
    (fun r hr ↦ (hF'_d2 r (hη_gt1.trans_le hr.1)).continuousAt.continuousWithinAt) ⟨hξ_neg, hη_pos⟩
  have hfr₁_ne : F' r₁ ≠ 0 := fun h0 ↦ hF'_max_two c₁ r₁ c₂
    (hη_gt1.trans hc₁_mem.1) (hc₁_mem.2.trans hξ_mem.2) hc₂_mem.1 hc₁_eq h0 hc₂_eq
  have hfr₂_ne : F' r₂ ≠ 0 := fun h0 ↦ hF'_max_two c₁ c₂ r₂ (hη_gt1.trans hc₁_mem.1)
    ((hc₁_mem.2.trans hξ_mem.2).trans hc₂_mem.1) hc₂_mem.2 hc₁_eq hc₂_eq h0
  refine ⟨![1 / 2, r₁, r₂], ![1 / 2, F' r₁, F' r₂],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith [hr₁_gt1, hr₁₂],
    fun i ↦ by fin_cases i <;> simp <;> linarith [hr₁_gt1, hr₂_gt1],
    fun i ↦ by fin_cases i <;> simp <;> linarith [hr₁_gt1, hr₂_gt1],
    fun i ↦ by
      fin_cases i
      · exact hF_half
      · exact hr₁_eq
      · exact hr₂_eq,
    fun i ↦ by
      fin_cases i
      · exact hF_deriv_half
      · exact hF_d1 r₁ hr₁_gt1
      · exact hF_d1 r₂ hr₂_gt1,
    fun i ↦ by fin_cases i <;> simp [hfr₁_ne, hfr₂_ne]⟩

end Papers.arxiv_2307_09599
