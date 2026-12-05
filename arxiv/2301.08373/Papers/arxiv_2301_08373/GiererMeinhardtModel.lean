module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob C. Vandenberg, Mark B. Flegg, "Turing
   pattern or system heterogeneity? A numerical continuation approach to assessing the role of
   Turing instabilities in heterogeneous reaction-diffusion systems", arXiv:2301.08373 (v1),
   https://arxiv.org/abs/2301.08373v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NeumannBVP.Spectral
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2301_08373.IntervalBridge

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Heterogeneous Gierer–Meinhardt Model and Modal Dispersion Analysis

Formalization of the parameterized heterogeneous Gierer–Meinhardt reaction-diffusion system on
`TauCeti.PDE.intervalDomain 0 1`, its positive-inhibitor domain, canonical spatial-average
decomposition, unique nonzero-inhibitor homogeneous base state, reaction Jacobian, modal
dispersion quadratic, Turing instability at default benchmark parameters, resonant Fredholm
continuation obstruction, and odd-mode spatial reflection symmetry from Vandenberg and Flegg
(`arXiv:2301.08373v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08373.giererMeinhardtDiff`, `giererMeinhardtPosDomain`,
  `isOpen_giererMeinhardtPosDomain`, `giererMeinhardtProd`, `giererMeinhardtReaction`,
  `giererMeinhardtHomReaction`, `giererMeinhardtFluctuation`,
  `giererMeinhardtReaction_eq_hom_add_fluctuation`, `avgReaction_giererMeinhardt`,
  `hetFluctuation_giererMeinhardt`.
* `Papers.arxiv_2301_08373.giererMeinhardtBaseState0`, `giererMeinhardtBaseState0_mem_posDomain`,
  `isHomogeneousSteadyState_giererMeinhardt_iff`, `giererMeinhardt_zero_inhibitor_junk_root`,
  `giererMeinhardtJacobian`, `giererMeinhardtJacobian0`,
  `hasFDerivAt_giererMeinhardtHomReaction`, `hasFDerivAt_giererMeinhardtHomReaction_baseState0`,
  `det_giererMeinhardtJacobian0`, `trace_giererMeinhardtJacobian0`.
* `Papers.arxiv_2301_08373.giererMeinhardtModeMatrix`, `trace_giererMeinhardtModeMatrix`,
  `det_giererMeinhardtModeMatrix`, `giererMeinhardtModeMatrix_charpoly_re_iff`,
  `giererMeinhardt_default_diffusionless_stable`,
  `exists_pos_roots_giererMeinhardt_default_mode_one`,
  `det_giererMeinhardtModeMatrix_default_fifty_lt_zero`,
  `isInvertible_neumannLinearOp_giererMeinhardt_default_one`.
* `Papers.arxiv_2301_08373.giererMeinhardtAdjointNullVec`, `giererMeinhardtAdjointMode`,
  `neumannLinearOp_transpose_giererMeinhardtAdjointMode`,
  `integral_dotProduct_giererMeinhardtFluctuation_adjointMode`,
  `not_exists_giererMeinhardt_hasDerivAt_continuation_at_resonance`,
  `isParameterizedSteadyState_giererMeinhardt_reflect_odd`.

## Source correspondence

* , – (`main.tex:434–445`):
  `giererMeinhardtDiff`, `giererMeinhardtPosDomain`, `giererMeinhardtProd`,
  `giererMeinhardtReaction`, `giererMeinhardtHomReaction`, `giererMeinhardtFluctuation`,
  `giererMeinhardtReaction_eq_hom_add_fluctuation`, `avgReaction_giererMeinhardt`,
  `hetFluctuation_giererMeinhardt`.
* Homogeneous base state and default parameters (`main.tex:632, 663`):
  `giererMeinhardtBaseState0`, `isHomogeneousSteadyState_giererMeinhardt_iff`,
  `giererMeinhardtJacobian0`, `det_giererMeinhardtJacobian0`, `trace_giererMeinhardtJacobian0`,
  `giererMeinhardt_default_diffusionless_stable`,
  `exists_pos_roots_giererMeinhardt_default_mode_one`,
  `det_giererMeinhardtModeMatrix_default_fifty_lt_zero`,
  `isParameterizedSteadyState_giererMeinhardt_reflect_odd`.
* Dispersion curves $\Lambda_m = 0$ and resonant Fredholm obstruction (`main.tex:790–792`):
  `giererMeinhardtModeMatrix`, `det_giererMeinhardtModeMatrix`,
  `giererMeinhardtModeMatrix_at_most_two_roots`, `giererMeinhardtAdjointMode`,
  `integral_dotProduct_giererMeinhardtFluctuation_adjointMode`,
  `not_exists_giererMeinhardt_hasDerivAt_continuation_at_resonance`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08373

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Matrix Real Topology

/-! ### 1. Model definitions, positive-inhibitor domain, and spatial-average decomposition -/

section ModelDefs

/-- Two-species diffusion vector `![1, d]` for the dimensionless Gierer–Meinhardt system. -/
def giererMeinhardtDiff (d : ℝ) : Fin 2 → ℝ := ![1, d]

theorem giererMeinhardtDiff_def (d : ℝ) : giererMeinhardtDiff d = ![1, d] := by rfl

@[simp, grind =]
theorem giererMeinhardtDiff_zero (d : ℝ) : giererMeinhardtDiff d 0 = 1 := by rfl

@[simp, grind =]
theorem giererMeinhardtDiff_one (d : ℝ) : giererMeinhardtDiff d 1 = d := by rfl

/-- Open domain `{u : Fin 2 → ℝ | 0 < u 1}` of states with strictly positive inhibitor
concentration $v = u_1 > 0$. -/
def giererMeinhardtPosDomain : Set (Fin 2 → ℝ) := {u : Fin 2 → ℝ | 0 < u 1}

theorem giererMeinhardtPosDomain_def :
    giererMeinhardtPosDomain = {u : Fin 2 → ℝ | 0 < u 1} := by rfl

@[simp, grind =]
theorem mem_giererMeinhardtPosDomain_iff (u : Fin 2 → ℝ) :
    u ∈ giererMeinhardtPosDomain ↔ 0 < u 1 := by rfl

/-- `giererMeinhardtPosDomain` is an open subset of `Fin 2 → ℝ`. -/
theorem isOpen_giererMeinhardtPosDomain : IsOpen giererMeinhardtPosDomain :=
  isOpen_lt continuous_const (continuous_apply 1)

/-- Spatially heterogeneous activator production rate
$a(x) = a_0 (1 + \theta \cos(n \pi x))$. -/
def giererMeinhardtProd (a0 θ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a0 * (1 + θ * Real.cos ((n : ℝ) * π * x))

theorem giererMeinhardtProd_def (a0 θ : ℝ) (n : ℕ) (x : ℝ) :
    giererMeinhardtProd a0 θ n x = a0 * (1 + θ * Real.cos ((n : ℝ) * π * x)) := by rfl

@[simp, grind =]
theorem giererMeinhardtProd_apply (a0 θ : ℝ) (n : ℕ) (x : ℝ) :
    giererMeinhardtProd a0 θ n x = a0 * (1 + θ * Real.cos ((n : ℝ) * π * x)) := by rfl

/-- At zero heterogeneity amplitude $\theta = 0$, `giererMeinhardtProd a0 0 n x = a0`. -/
theorem giererMeinhardtProd_zero_theta (a0 : ℝ) (n : ℕ) (x : ℝ) :
    giererMeinhardtProd a0 0 n x = a0 := by simp

/-- Full parameterized heterogeneous Gierer–Meinhardt reaction field
$\mathbf{F}(u, v, x) = (u^2 / v - b u + a(x), u^2 - v)$. -/
def giererMeinhardtReaction (b a0 θ : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![u 0 ^ 2 / u 1 - b * u 0 + giererMeinhardtProd a0 θ n (x 0), u 0 ^ 2 - u 1]

theorem giererMeinhardtReaction_def (b a0 θ : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    giererMeinhardtReaction b a0 θ n u x =
      ![u 0 ^ 2 / u 1 - b * u 0 + giererMeinhardtProd a0 θ n (x 0), u 0 ^ 2 - u 1] := by rfl

@[simp, grind =]
theorem giererMeinhardtReaction_zero (b a0 θ : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    giererMeinhardtReaction b a0 θ n u x 0 =
      u 0 ^ 2 / u 1 - b * u 0 + giererMeinhardtProd a0 θ n (x 0) := by rfl

@[simp, grind =]
theorem giererMeinhardtReaction_one (b a0 θ : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    giererMeinhardtReaction b a0 θ n u x 1 = u 0 ^ 2 - u 1 := by rfl

/-- Spatially homogeneous Gierer–Meinhardt reaction kinetics
$\hat{\mathbf{F}}(u, v) = (u^2 / v - b u + a_0, u^2 - v)$. -/
def giererMeinhardtHomReaction (b a0 : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0 ^ 2 / u 1 - b * u 0 + a0, u 0 ^ 2 - u 1]

theorem giererMeinhardtHomReaction_def (b a0 : ℝ) (u : Fin 2 → ℝ) :
    giererMeinhardtHomReaction b a0 u = ![u 0 ^ 2 / u 1 - b * u 0 + a0, u 0 ^ 2 - u 1] := by rfl

@[simp, grind =]
theorem giererMeinhardtHomReaction_zero (b a0 : ℝ) (u : Fin 2 → ℝ) :
    giererMeinhardtHomReaction b a0 u 0 = u 0 ^ 2 / u 1 - b * u 0 + a0 := by rfl

@[simp, grind =]
theorem giererMeinhardtHomReaction_one (b a0 : ℝ) (u : Fin 2 → ℝ) :
    giererMeinhardtHomReaction b a0 u 1 = u 0 ^ 2 - u 1 := by rfl

/-- Unit-amplitude heterogeneous production fluctuation
$\mathbf{G}(u, x) = (a_0 \cos(n \pi x), 0)$. -/
def giererMeinhardtFluctuation (a0 : ℝ) (n : ℕ) (_u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![a0 * Real.cos ((n : ℝ) * π * x 0), 0]

theorem giererMeinhardtFluctuation_def (a0 : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    giererMeinhardtFluctuation a0 n u x = ![a0 * Real.cos ((n : ℝ) * π * x 0), 0] := by rfl

@[simp, grind =]
theorem giererMeinhardtFluctuation_zero (a0 : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    giererMeinhardtFluctuation a0 n u x 0 = a0 * Real.cos ((n : ℝ) * π * x 0) := by rfl

@[simp, grind =]
theorem giererMeinhardtFluctuation_one (a0 : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    giererMeinhardtFluctuation a0 n u x 1 = 0 := by rfl

/-- Exact decomposition $\mathbf{F}_\theta(u, x) = \hat{\mathbf{F}}(u) + \theta \mathbf{G}(u, x)$
for the parameterized Gierer–Meinhardt reaction. -/
theorem giererMeinhardtReaction_eq_hom_add_fluctuation (b a0 θ : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    giererMeinhardtReaction b a0 θ n u x =
      giererMeinhardtHomReaction b a0 u + θ • giererMeinhardtFluctuation a0 n u x := by
  ext i
  fin_cases i
  · simp; ring
  · simp

private lemma integrableOn_giererMeinhardtFluctuation (a0 : ℝ) (n : ℕ) (u : Fin 2 → ℝ) :
    IntegrableOn (giererMeinhardtFluctuation a0 n u)
      (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (![a0 * Real.cos ((n : ℝ) * π * t), 0] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  exact integrableOn_intervalDomain_zero_one_of_continuousOn hcont.continuousOn

private lemma integral_giererMeinhardtFluctuation_eq_zero (a0 : ℝ) {n : ℕ} (hn : 0 < n)
    (u : Fin 2 → ℝ) :
    ∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      giererMeinhardtFluctuation a0 n u x = 0 := by
  have hint := integrable_pi_iff.mp (integrableOn_giererMeinhardtFluctuation a0 n u)
  have hω : (n : ℝ) * π ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') Real.pi_ne_zero
  ext i
  fin_cases i
  · dsimp
    rw [eval_integral hint]
    change ∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      a0 * Real.cos (((n : ℝ) * π) * x 0) = 0
    rw [setIntegral_intervalDomain_zero_one (fun t ↦ a0 * Real.cos (((n : ℝ) * π) * t)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f := Real.cos) hω, integral_cos,
      mul_zero, mul_one, Real.sin_zero, Real.sin_nat_mul_pi]
    simp
  · dsimp
    rw [eval_integral hint]
    simp

/-- For every spatial frequency $n \ge 1$, the canonical spatial average `avgReaction` of the
full heterogeneous Gierer–Meinhardt reaction ($\theta = 1$) on `(0, 1)` equals
`giererMeinhardtHomReaction b a0`. -/
theorem avgReaction_giererMeinhardt (b a0 : ℝ) {n : ℕ} (hn : 0 < n) (u : Fin 2 → ℝ) :
    avgReaction (TauCeti.PDE.intervalDomain 0 1) (giererMeinhardtReaction b a0 1 n) u =
      giererMeinhardtHomReaction b a0 u := by
  have hvol : 0 < (volume (TauCeti.PDE.intervalDomain 0 1 :
      Set (EuclideanSpace ℝ (Fin 1)))).toReal := by
    rw [toReal_volume_intervalDomain_zero_one]; norm_num
  refine avgReaction_of_additive hvol (integrableOn_giererMeinhardtFluctuation a0 n u)
    (integral_giererMeinhardtFluctuation_eq_zero a0 hn u) fun x _ ↦ ?_
  simpa using giererMeinhardtReaction_eq_hom_add_fluctuation b a0 1 n u x

/-- For every spatial frequency $n \ge 1$, the canonical spatial fluctuation `hetFluctuation` of
the full heterogeneous Gierer–Meinhardt reaction ($\theta = 1$) on `(0, 1)` equals
`giererMeinhardtFluctuation a0 n`. -/
theorem hetFluctuation_giererMeinhardt (b a0 : ℝ) {n : ℕ} (hn : 0 < n) (u : Fin 2 → ℝ)
    {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :
    hetFluctuation (TauCeti.PDE.intervalDomain 0 1) (giererMeinhardtReaction b a0 1 n) u x =
      giererMeinhardtFluctuation a0 n u x := by
  have hvol : 0 < (volume (TauCeti.PDE.intervalDomain 0 1 :
      Set (EuclideanSpace ℝ (Fin 1)))).toReal := by
    rw [toReal_volume_intervalDomain_zero_one]; norm_num
  refine hetFluctuation_of_additive (F0 := giererMeinhardtHomReaction b a0) hvol
    (integrableOn_giererMeinhardtFluctuation a0 n u)
    (integral_giererMeinhardtFluctuation_eq_zero a0 hn u) (fun y _ ↦ ?_) hx
  simpa using giererMeinhardtReaction_eq_hom_add_fluctuation b a0 1 n u y

end ModelDefs

/-! ### 2. Unique nonzero-inhibitor steady state and reaction Jacobian -/

section SteadyStateAndJacobian

/-- Homogeneous steady state $\mathbf{u}_0 = ((a_0 + 1) / b, ((a_0 + 1) / b)^2)$ of the
Gierer–Meinhardt reaction kinetics. -/
def giererMeinhardtBaseState0 (b a0 : ℝ) : Fin 2 → ℝ :=
  ![(a0 + 1) / b, ((a0 + 1) / b) ^ 2]

theorem giererMeinhardtBaseState0_def (b a0 : ℝ) :
    giererMeinhardtBaseState0 b a0 = ![(a0 + 1) / b, ((a0 + 1) / b) ^ 2] := by rfl

@[simp, grind =]
theorem giererMeinhardtBaseState0_zero (b a0 : ℝ) :
    giererMeinhardtBaseState0 b a0 0 = (a0 + 1) / b := by rfl

@[simp, grind =]
theorem giererMeinhardtBaseState0_one (b a0 : ℝ) :
    giererMeinhardtBaseState0 b a0 1 = ((a0 + 1) / b) ^ 2 := by rfl

/-- When $b > 0$ and $a_0 > -1$, the homogeneous activator concentration is strictly positive. -/
theorem giererMeinhardtBaseState0_zero_pos {b a0 : ℝ} (hb : 0 < b) (ha0 : -1 < a0) :
    0 < giererMeinhardtBaseState0 b a0 0 := by
  rw [giererMeinhardtBaseState0_zero]
  exact div_pos (by linarith) hb

/-- Whenever $b \ne 0$ and $a_0 + 1 \ne 0$, `giererMeinhardtBaseState0 b a0` has strictly positive
inhibitor concentration. -/
theorem giererMeinhardtBaseState0_mem_posDomain_of_ne_zero {b a0 : ℝ} (hb : b ≠ 0)
    (ha0 : a0 + 1 ≠ 0) : giererMeinhardtBaseState0 b a0 ∈ giererMeinhardtPosDomain := by
  rw [mem_giererMeinhardtPosDomain_iff, giererMeinhardtBaseState0_one]
  exact sq_pos_of_ne_zero (div_ne_zero ha0 hb)

/-- When $b > 0$ and $a_0 > -1$, `giererMeinhardtBaseState0 b a0` lies in
`giererMeinhardtPosDomain`. -/
theorem giererMeinhardtBaseState0_mem_posDomain {b a0 : ℝ} (hb : 0 < b) (ha0 : -1 < a0) :
    giererMeinhardtBaseState0 b a0 ∈ giererMeinhardtPosDomain :=
  giererMeinhardtBaseState0_mem_posDomain_of_ne_zero hb.ne' (by linarith)

/-- **Unique nonzero-inhibitor homogeneous steady state**: for $b \ne 0$ and $a_0 + 1 \ne 0$,
`giererMeinhardtBaseState0 b a0` is the unique state $u$ with $u_1 \ne 0$ satisfying
`IsHomogeneousSteadyState (giererMeinhardtHomReaction b a0) u`. -/
theorem isHomogeneousSteadyState_giererMeinhardt_iff {b a0 : ℝ} (hb : b ≠ 0) (ha0 : a0 + 1 ≠ 0)
    (u : Fin 2 → ℝ) :
    (u 1 ≠ 0 ∧ IsHomogeneousSteadyState (giererMeinhardtHomReaction b a0) u) ↔
      u = giererMeinhardtBaseState0 b a0 := by
  refine ⟨fun ⟨hu1, hss⟩ ↦ ?_, fun hu ↦ ?_⟩
  · rw [isHomogeneousSteadyState_iff_forall] at hss
    have h0 := hss 0
    have h1 := hss 1
    simp only [giererMeinhardtHomReaction_zero, giererMeinhardtHomReaction_one] at h0 h1
    have hu1_eq : u 1 = u 0 ^ 2 := by linarith
    have hu0_sq_ne : u 0 ^ 2 ≠ 0 := by rwa [← hu1_eq]
    rw [hu1_eq, div_self hu0_sq_ne] at h0
    have hu0 : u 0 = (a0 + 1) / b := by
      rw [eq_div_iff hb]
      linarith
    ext i
    fin_cases i
    · simpa using hu0
    · simp [hu1_eq, hu0]
  · subst hu
    have hmem := giererMeinhardtBaseState0_mem_posDomain_of_ne_zero hb ha0
    refine ⟨(mem_giererMeinhardtPosDomain_iff _).mp hmem |>.ne', ?_⟩
    rw [isHomogeneousSteadyState_iff_forall]
    intro i
    fin_cases i
    · change giererMeinhardtHomReaction b a0 (giererMeinhardtBaseState0 b a0) 0 = 0
      simp only [giererMeinhardtHomReaction_zero, giererMeinhardtBaseState0_zero,
        giererMeinhardtBaseState0_one]
      have hdiv : (a0 + 1) / b ≠ 0 := div_ne_zero ha0 hb
      rw [div_self (pow_ne_zero 2 hdiv), mul_div_cancel₀ _ hb]
      ring
    · simp

/-- Sharpness of the denominator guard `u 1 ≠ 0` in
`isHomogeneousSteadyState_giererMeinhardt_iff`: at $a_0 = 0$, the origin $u = 0$ lies on the
singular locus $u_1 = 0$ where totalized division $0 / 0 = 0$ makes
`giererMeinhardtHomReaction b 0 0 = 0`, even though $0 \ne \mathbf{u}_0 = (1/b, 1/b^2)$. -/
theorem giererMeinhardt_zero_inhibitor_junk_root {b : ℝ} (hb : b ≠ 0) :
    (0 : Fin 2 → ℝ) 1 = 0 ∧
    IsHomogeneousSteadyState (giererMeinhardtHomReaction b 0) 0 ∧
    (0 : Fin 2 → ℝ) ≠ giererMeinhardtBaseState0 b 0 := by
  refine ⟨rfl, ?_, fun h ↦ ?_⟩
  · rw [isHomogeneousSteadyState_iff_forall]
    intro i
    fin_cases i <;> simp
  · have h0 := congrFun h 0
    simp only [Pi.zero_apply, giererMeinhardtBaseState0_zero, zero_add] at h0
    exact one_div_ne_zero hb h0.symm

/-- Reaction Jacobian matrix of `giererMeinhardtHomReaction b a0` at an arbitrary state $u$ with
$u_1 \ne 0$. -/
def giererMeinhardtJacobian (b : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * u 0 / u 1 - b, -(u 0 ^ 2 / u 1 ^ 2)], ![2 * u 0, -1]]

theorem giererMeinhardtJacobian_def (b : ℝ) (u : Fin 2 → ℝ) :
    giererMeinhardtJacobian b u =
      Matrix.of ![![2 * u 0 / u 1 - b, -(u 0 ^ 2 / u 1 ^ 2)], ![2 * u 0, -1]] := by rfl

/-- Reaction Jacobian matrix of `giererMeinhardtHomReaction b a0` evaluated at the uniform base
state `giererMeinhardtBaseState0 b a0`. -/
def giererMeinhardtJacobian0 (b a0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b * (1 - a0) / (a0 + 1), -((b / (a0 + 1)) ^ 2)], ![2 * (a0 + 1) / b, -1]]

theorem giererMeinhardtJacobian0_def (b a0 : ℝ) :
    giererMeinhardtJacobian0 b a0 =
      Matrix.of ![![b * (1 - a0) / (a0 + 1), -((b / (a0 + 1)) ^ 2)], ![2 * (a0 + 1) / b, -1]] := by
  rfl

/-- At `giererMeinhardtBaseState0 b a0` (for $b \ne 0$ and $a_0 + 1 \ne 0$),
`giererMeinhardtJacobian` simplifies to `giererMeinhardtJacobian0`. -/
theorem giererMeinhardtJacobian_baseState0 {b a0 : ℝ} (hb : b ≠ 0) (ha0 : a0 + 1 ≠ 0) :
    giererMeinhardtJacobian b (giererMeinhardtBaseState0 b a0) =
      giererMeinhardtJacobian0 b a0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, giererMeinhardtJacobian_def, giererMeinhardtJacobian0_def,
      giererMeinhardtBaseState0_zero, giererMeinhardtBaseState0_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · field_simp [hb, ha0]
    ring
  · field_simp [hb, ha0]
  · ring

/-- Strict Fréchet derivative of `giererMeinhardtHomReaction b a0` at any state in
`giererMeinhardtPosDomain`. -/
theorem hasStrictFDerivAt_giererMeinhardtHomReaction (b a0 : ℝ) {u : Fin 2 → ℝ}
    (hu : u ∈ giererMeinhardtPosDomain) :
    HasStrictFDerivAt (giererMeinhardtHomReaction b a0)
      (Matrix.toLin' (giererMeinhardtJacobian b u)).toContinuousLinearMap u := by
  have hu1 : u 1 ≠ 0 := ((mem_giererMeinhardtPosDomain_iff u).mp hu).ne'
  let L := (Matrix.toLin' (giererMeinhardtJacobian b u)).toContinuousLinearMap
  let L_coord : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp L
  have hpi : HasStrictFDerivAt (fun x i ↦ giererMeinhardtHomReaction b a0 x i)
      (ContinuousLinearMap.pi L_coord) u := by
    rw [hasStrictFDerivAt_pi]
    intro i
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hsq : HasStrictFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 2) (u 0 • p0 + u 0 • p0) u := by
      refine (p0.hasStrictFDerivAt (x := u) |>.pow 2).congr_fderiv ?_
      ext v
      simp [p0]; ring
    fin_cases i
    · have hinv : HasStrictFDerivAt (fun w : Fin 2 → ℝ ↦ (w 1)⁻¹)
          ((ContinuousLinearMap.toSpanSingleton ℝ (-(u 1 ^ 2)⁻¹)).comp p1) u :=
        (hasStrictFDerivAt_inv hu1).comp u p1.hasStrictFDerivAt
      have hdiv := hsq.mul hinv
      have hdiv' : HasStrictFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 2 / w 1) _ u :=
        hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _))
      have h0 := (hdiv'.sub (p0.hasStrictFDerivAt.const_mul b)).add_const a0
      refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      ext v
      simp only [Fin.zero_eta, L_coord, L, giererMeinhardtJacobian_def, FunLike.coe_add,
        FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.toSpanSingleton_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, p0, p1, smul_eq_mul]
      field_simp [hu1]
      ring
    · have h1 := hsq.sub p1.hasStrictFDerivAt
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      ext v
      simp only [Fin.mk_one, L_coord, L, giererMeinhardtJacobian_def, FunLike.coe_sub,
        FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, p0, p1, smul_eq_mul]
      ring
  exact hpi.congr_fderiv (by ext v i; rfl)

/-- Fréchet derivative of `giererMeinhardtHomReaction b a0` on `giererMeinhardtPosDomain`. -/
theorem hasFDerivAt_giererMeinhardtHomReaction (b a0 : ℝ) {u : Fin 2 → ℝ}
    (hu : u ∈ giererMeinhardtPosDomain) :
    HasFDerivAt (giererMeinhardtHomReaction b a0)
      (Matrix.toLin' (giererMeinhardtJacobian b u)).toContinuousLinearMap u :=
  (hasStrictFDerivAt_giererMeinhardtHomReaction b a0 hu).hasFDerivAt

/-- Strict Fréchet derivative of `giererMeinhardtHomReaction b a0` at
`giererMeinhardtBaseState0 b a0` when $b > 0$ and $a_0 > -1$. -/
theorem hasStrictFDerivAt_giererMeinhardtHomReaction_baseState0 {b a0 : ℝ} (hb : 0 < b)
    (ha0 : -1 < a0) :
    HasStrictFDerivAt (giererMeinhardtHomReaction b a0)
      (Matrix.toLin' (giererMeinhardtJacobian0 b a0)).toContinuousLinearMap
      (giererMeinhardtBaseState0 b a0) := by
  rw [← giererMeinhardtJacobian_baseState0 hb.ne' (by linarith)]
  exact hasStrictFDerivAt_giererMeinhardtHomReaction b a0
    (giererMeinhardtBaseState0_mem_posDomain hb ha0)

/-- Fréchet derivative of `giererMeinhardtHomReaction b a0` at `giererMeinhardtBaseState0 b a0`
when $b > 0$ and $a_0 > -1$. -/
theorem hasFDerivAt_giererMeinhardtHomReaction_baseState0 {b a0 : ℝ} (hb : 0 < b)
    (ha0 : -1 < a0) :
    HasFDerivAt (giererMeinhardtHomReaction b a0)
      (Matrix.toLin' (giererMeinhardtJacobian0 b a0)).toContinuousLinearMap
      (giererMeinhardtBaseState0 b a0) :=
  (hasStrictFDerivAt_giererMeinhardtHomReaction_baseState0 hb ha0).hasFDerivAt

/-- Exact determinant of the Gierer–Meinhardt reaction Jacobian at the base state:
$\det \mathsf{J}_{\hat{\mathbf{F}}}(\mathbf{u}_0) = b$ whenever $b \ne 0$ and $a_0 + 1 \ne 0$. -/
theorem det_giererMeinhardtJacobian0 {b a0 : ℝ} (hb : b ≠ 0) (ha0 : a0 + 1 ≠ 0) :
    (giererMeinhardtJacobian0 b a0).det = b := by
  rw [giererMeinhardtJacobian0_def, Matrix.det_fin_two_of]
  field_simp
  ring

/-- When $b > 0$ and $a_0 + 1 \ne 0$, `(giererMeinhardtJacobian0 b a0).det > 0`. -/
theorem det_giererMeinhardtJacobian0_pos {b a0 : ℝ} (hb : 0 < b) (ha0 : a0 + 1 ≠ 0) :
    0 < (giererMeinhardtJacobian0 b a0).det := by
  rw [det_giererMeinhardtJacobian0 hb.ne' ha0]
  exact hb

/-- Nonsingularity of `giererMeinhardtJacobian0 b a0` whenever $b \ne 0$ and $a_0 + 1 \ne 0$. -/
theorem isUnit_det_giererMeinhardtJacobian0 {b a0 : ℝ} (hb : b ≠ 0) (ha0 : a0 + 1 ≠ 0) :
    IsUnit (giererMeinhardtJacobian0 b a0).det := by
  rw [det_giererMeinhardtJacobian0 hb ha0]
  exact hb.isUnit

/-- Exact trace of the Gierer–Meinhardt reaction Jacobian at the base state. -/
@[simp]
theorem trace_giererMeinhardtJacobian0 (b a0 : ℝ) :
    (giererMeinhardtJacobian0 b a0).trace = b * (1 - a0) / (a0 + 1) - 1 := by
  rw [giererMeinhardtJacobian0_def, Matrix.trace_fin_two_of]
  ring

/-- For $a_0 > -1$, the base-state reaction Jacobian has strictly negative trace iff
$b (1 - a_0) < a_0 + 1$. -/
theorem trace_giererMeinhardtJacobian0_lt_zero_iff {b a0 : ℝ} (ha0 : -1 < a0) :
    (giererMeinhardtJacobian0 b a0).trace < 0 ↔ b * (1 - a0) < a0 + 1 := by
  have hpos : 0 < a0 + 1 := by linarith
  rw [trace_giererMeinhardtJacobian0, sub_lt_zero, div_lt_one hpos]

end SteadyStateAndJacobian

/-! ### 3. Modal dispersion matrix, default parameters, Fredholm obstruction, and symmetry -/

section DispersionAndBifurcation

/-- $m$-th Neumann Fourier modal matrix
$\mathsf{A}_m = -(m \pi)^2 \mathrm{diag}(1, d) + \gamma \mathsf{J}_{\hat{\mathbf{F}}}(\mathbf{u}_0)$
for the linearized Gierer–Meinhardt operator on `[0, 1]`. -/
def giererMeinhardtModeMatrix (d γ b a0 : ℝ) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ODE.neumannModeMatrix 0 1 2 (giererMeinhardtDiff d) (γ • giererMeinhardtJacobian0 b a0) m

theorem giererMeinhardtModeMatrix_def (d γ b a0 : ℝ) (m : ℕ) :
    giererMeinhardtModeMatrix d γ b a0 m =
      ODE.neumannModeMatrix 0 1 2 (giererMeinhardtDiff d) (γ • giererMeinhardtJacobian0 b a0) m :=
  by rfl

@[simp]
theorem giererMeinhardtModeMatrix_zero (d γ b a0 : ℝ) :
    giererMeinhardtModeMatrix d γ b a0 0 = γ • giererMeinhardtJacobian0 b a0 :=
  ODE.neumannModeMatrix_zero 0 1 2 (giererMeinhardtDiff d) (γ • giererMeinhardtJacobian0 b a0)

/-- Exact trace of the $m$-th Gierer–Meinhardt modal matrix $\mathsf{A}_m$. -/
theorem trace_giererMeinhardtModeMatrix (d γ b a0 : ℝ) (m : ℕ) :
    (giererMeinhardtModeMatrix d γ b a0 m).trace =
      -(1 + d) * ((m : ℝ) * π) ^ 2 + γ * (b * (1 - a0) / (a0 + 1) - 1) := by
  rw [giererMeinhardtModeMatrix_def, Matrix.trace_fin_two]
  simp only [ODE.neumannModeMatrix_apply, giererMeinhardtDiff_zero, giererMeinhardtDiff_one,
    giererMeinhardtJacobian0_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte, sub_zero, div_one]
  ring

/-- Under diffusionless trace stability ($b (1 - a_0) < a_0 + 1$ with $a_0 > -1$), every modal
matrix $\mathsf{A}_m$ has strictly negative trace for $d \ge 0$ and $\gamma > 0$. -/
theorem trace_giererMeinhardtModeMatrix_lt_zero {d γ b a0 : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ)
    (ha0 : -1 < a0) (htr : b * (1 - a0) < a0 + 1) (m : ℕ) :
    (giererMeinhardtModeMatrix d γ b a0 m).trace < 0 := by
  have htr0 : b * (1 - a0) / (a0 + 1) - 1 < 0 := by
    rw [← trace_giererMeinhardtJacobian0, trace_giererMeinhardtJacobian0_lt_zero_iff ha0]
    exact htr
  have hdiff : -(1 + d) * ((m : ℝ) * π) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  rw [trace_giererMeinhardtModeMatrix]
  nlinarith

/-- **Quadratic modal dispersion determinant**: for $a_0 + 1 \ne 0$, $\det \mathsf{A}_m$ is a
quadratic polynomial in $\gamma$ with leading coefficient $b$. -/
theorem det_giererMeinhardtModeMatrix {d γ b a0 : ℝ} (ha0 : a0 + 1 ≠ 0) (m : ℕ) :
    (giererMeinhardtModeMatrix d γ b a0 m).det =
      b * γ ^ 2 - (d * b * (1 - a0) / (a0 + 1) - 1) * ((m : ℝ) * π) ^ 2 * γ +
        d * ((m : ℝ) * π) ^ 4 := by
  rw [giererMeinhardtModeMatrix_def, Matrix.det_fin_two]
  simp only [ODE.neumannModeMatrix_apply, giererMeinhardtDiff_zero, giererMeinhardtDiff_one,
    giererMeinhardtJacobian0_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte, Fin.zero_eq_one_iff,
    Fin.one_eq_zero_iff, Nat.succ_ne_self, sub_zero, div_one, zero_add]
  field_simp [ha0]
  ring

/-- Because $\det \mathsf{A}_m$ is quadratic in $\gamma$ with nonzero leading coefficient $b$,
at most two values of $\gamma$ can solve $\det \mathsf{A}_m = 0$ for fixed parameters. -/
theorem giererMeinhardtModeMatrix_at_most_two_roots {d b a0 : ℝ} (hb : b ≠ 0) (ha0 : a0 + 1 ≠ 0)
    (m : ℕ) {γ₁ γ₂ γ₃ : ℝ}
    (h1 : (giererMeinhardtModeMatrix d γ₁ b a0 m).det = 0)
    (h2 : (giererMeinhardtModeMatrix d γ₂ b a0 m).det = 0)
    (h3 : (giererMeinhardtModeMatrix d γ₃ b a0 m).det = 0) :
    γ₁ = γ₂ ∨ γ₁ = γ₃ ∨ γ₂ = γ₃ := by
  by_contra h
  push Not at h
  rcases h with ⟨h12, h13, h23⟩
  rw [det_giererMeinhardtModeMatrix ha0] at h1 h2 h3
  have hd12 : (γ₁ - γ₂) * (b * (γ₁ + γ₂) -
      (d * b * (1 - a0) / (a0 + 1) - 1) * ((m : ℝ) * π) ^ 2) = 0 := by linarith
  have hd13 : (γ₁ - γ₃) * (b * (γ₁ + γ₃) -
      (d * b * (1 - a0) / (a0 + 1) - 1) * ((m : ℝ) * π) ^ 2) = 0 := by linarith
  have eq12 := (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
  have eq13 := (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
  have hdiff : b * (γ₂ - γ₃) = 0 := by linarith
  exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hb))

/-- When $b > 0$ and $a_0 + 1 \ne 0$, $\det \mathsf{A}_m < 0$ strictly between any two distinct
roots $\gamma_1 < \gamma_2$ of $\det \mathsf{A}_m = 0$. -/
theorem det_giererMeinhardtModeMatrix_lt_zero_between_roots {d b a0 : ℝ} (hb : 0 < b)
    (ha0 : a0 + 1 ≠ 0) (m : ℕ) {γ₁ γ₂ γ : ℝ}
    (h1 : (giererMeinhardtModeMatrix d γ₁ b a0 m).det = 0)
    (h2 : (giererMeinhardtModeMatrix d γ₂ b a0 m).det = 0)
    (hγ : γ ∈ Ioo γ₁ γ₂) :
    (giererMeinhardtModeMatrix d γ b a0 m).det < 0 := by
  have hlt : γ₁ < γ₂ := hγ.1.trans hγ.2
  rw [det_giererMeinhardtModeMatrix ha0] at h1 h2 ⊢
  have hd12 : (γ₂ - γ₁) * (b * (γ₂ + γ₁) -
      (d * b * (1 - a0) / (a0 + 1) - 1) * ((m : ℝ) * π) ^ 2) = 0 := by linarith
  have hsum := (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr hlt.ne')
  have hfac : b * γ ^ 2 - (d * b * (1 - a0) / (a0 + 1) - 1) * ((m : ℝ) * π) ^ 2 * γ +
      d * ((m : ℝ) * π) ^ 4 = b * (γ - γ₁) * (γ - γ₂) := by
    calc b * γ ^ 2 - (d * b * (1 - a0) / (a0 + 1) - 1) * ((m : ℝ) * π) ^ 2 * γ +
          d * ((m : ℝ) * π) ^ 4
        = (b * γ ^ 2 - (d * b * (1 - a0) / (a0 + 1) - 1) * ((m : ℝ) * π) ^ 2 * γ +
            d * ((m : ℝ) * π) ^ 4) -
          (b * γ₁ ^ 2 - (d * b * (1 - a0) / (a0 + 1) - 1) * ((m : ℝ) * π) ^ 2 * γ₁ +
            d * ((m : ℝ) * π) ^ 4) := by rw [h1, sub_zero]
      _ = (γ - γ₁) * (b * (γ + γ₁) -
            (d * b * (1 - a0) / (a0 + 1) - 1) * ((m : ℝ) * π) ^ 2) := by ring
      _ = (γ - γ₁) * (b * (γ + γ₁) - b * (γ₂ + γ₁)) := by rw [sub_eq_zero.mp hsum]
      _ = b * (γ - γ₁) * (γ - γ₂) := by ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg (mul_pos hb (sub_pos.mpr hγ.1)) (sub_neg.mpr hγ.2)

/-- **Absence of purely imaginary eigenvalues and Hurwitz sign criterion**: for any $2 \times 2$
real matrix $M$ with $\mathrm{tr}(M) < 0$, complex roots $\mu \in \mathbb{C}$ of the
characteristic quadratic $\mu^2 - \mathrm{tr}(M) \mu + \det(M) = 0$ never have nonzero purely
imaginary values ($\Re(\mu) = 0 \iff \det(M) = 0 \wedge \mu = 0$), admit an unstable root
$\Re(\mu) > 0$ iff $\det(M) < 0$, and satisfy $\Re(\mu) < 0$ for all roots iff $\det(M) > 0$. -/
theorem giererMeinhardtModeMatrix_charpoly_re_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) :
    (∀ μ : ℂ, μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0 →
      (μ.re = 0 ↔ M.det = 0 ∧ μ = 0)) ∧
    ((∃ μ : ℂ, μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0 ∧ 0 < μ.re) ↔ M.det < 0) ∧
    ((∀ μ : ℂ, μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0 → μ.re < 0) ↔ 0 < M.det) := by
  have hquad (μ : ℂ) (hμ : μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0) :
      (μ.re ^ 2 - μ.im ^ 2 - M.trace * μ.re + M.det = 0) ∧
      (2 * μ.re - M.trace) * μ.im = 0 := by
    have hre := congrArg Complex.re hμ
    have him := congrArg Complex.im hμ
    simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, add_zero, Complex.zero_im] at hre him
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun μ hμ ↦ ⟨fun hre0 ↦ ?_, fun ⟨_, hμ0⟩ ↦ by simp [hμ0]⟩,
    ⟨fun ⟨μ, hμ, hpos⟩ ↦ ?_, fun hneg ↦ ?_⟩,
    ⟨fun hall ↦ ?_, fun hpos μ hμ ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hquad μ hμ
    rw [hre0] at h1 h2
    have him0 : μ.im = 0 := (mul_eq_zero.mp h2).resolve_left (by linarith)
    have hμ0 : μ = 0 := Complex.ext hre0 him0
    exact ⟨by linarith [sq_eq_zero_iff.mpr him0], hμ0⟩
  · obtain ⟨h1, h2⟩ := hquad μ hμ
    have him0 : μ.im = 0 := (mul_eq_zero.mp h2).resolve_left (by linarith)
    rw [him0] at h1
    nlinarith
  · let r : ℝ := (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
    have hdisc : M.trace ^ 2 < M.trace ^ 2 - 4 * M.det := by linarith
    have hsqrt_gt : -M.trace < Real.sqrt (M.trace ^ 2 - 4 * M.det) := by
      have habs : -M.trace = Real.sqrt (M.trace ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_neg htr]
      rw [habs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
    have hr_pos : 0 < r := by simp only [r]; linarith
    refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
    have hr_eq : r ^ 2 - M.trace * r + M.det = 0 := by
      have hsq : Real.sqrt (M.trace ^ 2 - 4 * M.det) ^ 2 = M.trace ^ 2 - 4 * M.det :=
        Real.sq_sqrt (by nlinarith)
      simp only [r]
      nlinarith
    exact_mod_cast hr_eq
  · by_contra hle
    push Not at hle
    let r : ℝ := (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
    have hdisc_ge : M.trace ^ 2 ≤ M.trace ^ 2 - 4 * M.det := by linarith
    have hsqrt_ge : -M.trace ≤ Real.sqrt (M.trace ^ 2 - 4 * M.det) := by
      have habs : -M.trace = Real.sqrt (M.trace ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_neg htr]
      rw [habs]
      exact Real.sqrt_le_sqrt hdisc_ge
    have hr_nonneg : 0 ≤ r := by simp only [r]; linarith
    have hr_eq : (r : ℂ) ^ 2 - (M.trace : ℂ) * (r : ℂ) + (M.det : ℂ) = 0 := by
      have hsq : Real.sqrt (M.trace ^ 2 - 4 * M.det) ^ 2 = M.trace ^ 2 - 4 * M.det :=
        Real.sq_sqrt (by nlinarith)
      have hreal : r ^ 2 - M.trace * r + M.det = 0 := by simp only [r]; nlinarith
      exact_mod_cast hreal
    have hlt := hall (r : ℂ) hr_eq
    simp only [Complex.ofReal_re] at hlt
    linarith
  · obtain ⟨h1, h2⟩ := hquad μ hμ
    by_cases him : μ.im = 0
    · rw [him] at h1
      by_contra hge
      push Not at hge
      nlinarith [sq_nonneg μ.re]
    · have hre_eq : 2 * μ.re - M.trace = 0 := (mul_eq_zero.mp h2).resolve_right him
      linarith

/-- **Default benchmark diffusionless stability** ($d = 20, b = 1, a_0 = 1 / 10$): the uniform
base state $(11 / 10, 121 / 100)$ lies in `giererMeinhardtPosDomain` and its reaction Jacobian has
strictly negative trace ($-2 / 11 < 0$) and strictly positive determinant ($1 > 0$). -/
theorem giererMeinhardt_default_diffusionless_stable :
    giererMeinhardtBaseState0 1 (1 / 10) ∈ giererMeinhardtPosDomain ∧
    (giererMeinhardtJacobian0 1 (1 / 10)).trace < 0 ∧
    0 < (giererMeinhardtJacobian0 1 (1 / 10)).det := by
  refine ⟨giererMeinhardtBaseState0_mem_posDomain zero_lt_one (by norm_num), ?_,
    det_giererMeinhardtJacobian0_pos zero_lt_one (by norm_num)⟩
  rw [trace_giererMeinhardtJacobian0]
  norm_num

/-- **Turing instability interval for the first mode at default benchmark parameters**
($d = 20, b = 1, a_0 = 1 / 10, m = 1$): there exist two strictly positive roots
$0 < \gamma_1 < \gamma_2$ of $\det \mathsf{A}_1 = 0$ such that $\det \mathsf{A}_1 < 0$ if and only
if $\gamma \in (\gamma_1, \gamma_2)$. -/
theorem exists_pos_roots_giererMeinhardt_default_mode_one :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ γ₁ < γ₂ ∧
      (giererMeinhardtModeMatrix 20 γ₁ 1 (1 / 10) 1).det = 0 ∧
      (giererMeinhardtModeMatrix 20 γ₂ 1 (1 / 10) 1).det = 0 ∧
      ∀ γ : ℝ, (giererMeinhardtModeMatrix 20 γ 1 (1 / 10) 1).det < 0 ↔ γ ∈ Ioo γ₁ γ₂ := by
  let γ₁ : ℝ := (169 - Real.sqrt 18881) / 22 * π ^ 2
  let γ₂ : ℝ := (169 + Real.sqrt 18881) / 22 * π ^ 2
  have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  have hsq : Real.sqrt 18881 ^ 2 = 18881 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 18881 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 18881 < 169 := by
    rw [show (169 : ℝ) = Real.sqrt (169 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfac (γ : ℝ) : (giererMeinhardtModeMatrix 20 γ 1 (1 / 10) 1).det =
      (γ - γ₁) * (γ - γ₂) := by
    rw [det_giererMeinhardtModeMatrix (by norm_num)]
    simp only [Nat.cast_one, γ₁, γ₂]
    calc 1 * γ ^ 2 - (20 * 1 * (1 - 1 / 10) / (1 / 10 + 1) - 1) * (1 * π) ^ 2 * γ +
          20 * (1 * π) ^ 4
        = γ ^ 2 - 169 / 11 * π ^ 2 * γ +
            (169 ^ 2 - Real.sqrt 18881 ^ 2) / 484 * π ^ 4 := by rw [hsq]; ring
      _ = (γ - (169 - Real.sqrt 18881) / 22 * π ^ 2) *
            (γ - (169 + Real.sqrt 18881) / 22 * π ^ 2) := by ring
  have hγ₁_pos : 0 < γ₁ := mul_pos (div_pos (by linarith) (by norm_num)) hpi2
  have hγ_lt : γ₁ < γ₂ := by
    simp only [γ₁, γ₂]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) (by norm_num)) hpi2
  refine ⟨γ₁, γ₂, hγ₁_pos, hγ_lt, ?_, ?_, fun γ ↦ ?_⟩
  · rw [hfac, sub_self, zero_mul]
  · rw [hfac, sub_self, mul_zero]
  · rw [hfac, mul_neg_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨sub_pos.mpr h.1, sub_neg.mpr h.2⟩⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨sub_pos.mp h1, sub_neg.mp h2⟩
    · exfalso; linarith

/-- Explicit Turing instability witness at $d = 20, b = 1, a_0 = 1 / 10, \gamma = 50$: the first
non-constant Neumann mode $m = 1$ has $\det \mathsf{A}_1 < 0$ (hence a positive real eigenvalue),
while $\mathrm{tr}(\mathsf{A}_0) < 0$ and $\det(\mathsf{A}_0) > 0$. -/
theorem det_giererMeinhardtModeMatrix_default_fifty_lt_zero :
    (giererMeinhardtModeMatrix 20 50 1 (1 / 10) 1).det < 0 := by
  rw [det_giererMeinhardtModeMatrix (by norm_num)]
  have hpi_gt : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have hpi2_gt : 3.14 ^ 2 < π ^ 2 := sq_lt_sq' (by linarith) hpi_gt
  have hpi2_lt : π ^ 2 < 3.15 ^ 2 := sq_lt_sq' (by linarith [Real.pi_pos]) hpi_lt
  have hpi4_lt : π ^ 4 < (3.15 ^ 2) ^ 2 := by
    rw [show π ^ 4 = (π ^ 2) ^ 2 by ring]
    exact sq_lt_sq' (by nlinarith) hpi2_lt
  simp only [Nat.cast_one, one_mul]
  nlinarith

/-- Non-vacuity witness for Banach-space invertibility at $d = 20, b = 1, a_0 = 1 / 10,
\gamma = 1$: below the critical domain scale, every Neumann mode $m \in \mathbb{N}$ is
nonsingular, so `ODE.neumannLinearOp` is continuously invertible. -/
theorem isInvertible_neumannLinearOp_giererMeinhardt_default_one :
    (ODE.neumannLinearOp 0 1 zero_le_one 2 (giererMeinhardtDiff 20)
      ((1 : ℝ) • giererMeinhardtJacobian0 1 (1 / 10))).IsInvertible := by
  have hD : ∀ i : Fin 2, giererMeinhardtDiff 20 i ≠ 0 := by
    intro i; fin_cases i <;> simp
  refine (ODE.isInvertible_neumannLinearOp_iff zero_lt_one 2 (giererMeinhardtDiff 20) hD
    ((1 : ℝ) • giererMeinhardtJacobian0 1 (1 / 10))).mpr fun m ↦ ?_
  change (giererMeinhardtModeMatrix 20 1 1 (1 / 10) m).det ≠ 0
  rw [det_giererMeinhardtModeMatrix (by norm_num)]
  rcases eq_or_ne m 0 with rfl | hm
  · norm_num
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hpi_gt : (3.14 : ℝ) < π := Real.pi_gt_d2
    have hk_gt : 3.14 < (m : ℝ) * π := by nlinarith
    have hk2_gt : 3.14 ^ 2 < ((m : ℝ) * π) ^ 2 := sq_lt_sq' (by linarith) hk_gt
    have hpos : 0 < 1 * 1 ^ 2 - (20 * 1 * (1 - 1 / 10) / (1 / 10 + 1) - 1) * ((m : ℝ) * π) ^ 2 *
        1 + 20 * ((m : ℝ) * π) ^ 4 := by
      have hrew : ((m : ℝ) * π) ^ 4 = (((m : ℝ) * π) ^ 2) ^ 2 := by ring
      rw [hrew]
      nlinarith
    exact hpos.ne'

/-- Explicit adjoint nullvector amplitude
$c^\star = (d (n \pi)^2 + \gamma, -\gamma (b / (a_0 + 1))^2)$ for the transposed modal matrix
$\mathsf{A}_n^\top$ on the resonant curve $\det \mathsf{A}_n = 0$. -/
def giererMeinhardtAdjointNullVec (d γ b a0 : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  ![d * ((n : ℝ) * π) ^ 2 + γ, -γ * (b / (a0 + 1)) ^ 2]

theorem giererMeinhardtAdjointNullVec_def (d γ b a0 : ℝ) (n : ℕ) :
    giererMeinhardtAdjointNullVec d γ b a0 n =
      ![d * ((n : ℝ) * π) ^ 2 + γ, -γ * (b / (a0 + 1)) ^ 2] := by rfl

@[simp, grind =]
theorem giererMeinhardtAdjointNullVec_zero (d γ b a0 : ℝ) (n : ℕ) :
    giererMeinhardtAdjointNullVec d γ b a0 n 0 = d * ((n : ℝ) * π) ^ 2 + γ := by rfl

@[simp, grind =]
theorem giererMeinhardtAdjointNullVec_one (d γ b a0 : ℝ) (n : ℕ) :
    giererMeinhardtAdjointNullVec d γ b a0 n 1 = -γ * (b / (a0 + 1)) ^ 2 := by rfl

/-- Explicit resonant adjoint cosine mode $v(x) = \cos(n \pi x) c^\star$ in
`ODE.C2Interval 0 1 (Fin 2 → ℝ)`. -/
def giererMeinhardtAdjointMode (d γ b a0 : ℝ) (n : ℕ) : ODE.C2Interval 0 1 (Fin 2 → ℝ) :=
  ODE.C2Interval.cosineMode 0 1 zero_lt_one n (giererMeinhardtAdjointNullVec d γ b a0 n)

theorem giererMeinhardtAdjointMode_def (d γ b a0 : ℝ) (n : ℕ) :
    giererMeinhardtAdjointMode d γ b a0 n =
      ODE.C2Interval.cosineMode 0 1 zero_lt_one n
        (giererMeinhardtAdjointNullVec d γ b a0 n) := by rfl

@[simp, grind =]
theorem giererMeinhardtAdjointMode_apply (d γ b a0 : ℝ) (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    giererMeinhardtAdjointMode d γ b a0 n x =
      Real.cos ((n : ℝ) * π * ((x : ℝ) - 0) / (1 - 0)) •
        giererMeinhardtAdjointNullVec d γ b a0 n := by rfl

/-- When $d \ge 0$ and $\gamma > 0$, `giererMeinhardtAdjointMode d γ b a0 n` is nonzero. -/
theorem giererMeinhardtAdjointMode_ne_zero {d γ : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ) (b a0 : ℝ)
    (n : ℕ) : giererMeinhardtAdjointMode d γ b a0 n ≠ 0 := by
  intro h
  have hval := congrArg (fun v : ODE.C2Interval 0 1 (Fin 2 → ℝ) ↦
    v ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ 0) h
  simp only [giererMeinhardtAdjointMode_apply, sub_zero, mul_zero, zero_div, Real.cos_zero,
    one_smul, giererMeinhardtAdjointNullVec_zero, ODE.C2Interval.zero_apply, Pi.zero_apply] at hval
  have hpos : 0 < d * ((n : ℝ) * π) ^ 2 + γ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hd (sq_nonneg _)) hγ
  linarith

/-- Whenever $\det \mathsf{A}_n = 0$, `giererMeinhardtAdjointMode d γ b a0 n` lies in the kernel
of the adjoint linearized Neumann operator on `[0, 1]`. -/
theorem neumannLinearOp_transpose_giererMeinhardtAdjointMode {d γ b a0 : ℝ} {n : ℕ}
    (hdet : (giererMeinhardtModeMatrix d γ b a0 n).det = 0) :
    ODE.neumannLinearOp 0 1 zero_le_one 2 (giererMeinhardtDiff d)
      (γ • giererMeinhardtJacobian0 b a0)ᵀ (giererMeinhardtAdjointMode d γ b a0 n) = 0 := by
  rw [giererMeinhardtAdjointMode_def]
  refine ODE.neumannLinearOp_cosineMode_eq_zero_of_mulVec_eq_zero zero_lt_one 2
    (giererMeinhardtDiff d) (γ • giererMeinhardtJacobian0 b a0)ᵀ n ?_
  rw [← ODE.neumannModeMatrix_transpose, ← giererMeinhardtModeMatrix_def]
  rw [Matrix.det_fin_two] at hdet
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      giererMeinhardtModeMatrix_def, ODE.neumannModeMatrix_apply, giererMeinhardtDiff_zero,
      giererMeinhardtDiff_one, giererMeinhardtJacobian0_def, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte,
      Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.succ_ne_self, sub_zero, div_one, zero_add,
      giererMeinhardtAdjointNullVec_zero, giererMeinhardtAdjointNullVec_one, Pi.zero_apply]
      at hdet ⊢
    linarith
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      giererMeinhardtModeMatrix_def, ODE.neumannModeMatrix_apply, giererMeinhardtDiff_one,
      giererMeinhardtJacobian0_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte, Fin.zero_eq_one_iff,
      Nat.succ_ne_self, sub_zero, div_one, zero_add, giererMeinhardtAdjointNullVec_zero,
      giererMeinhardtAdjointNullVec_one, Pi.zero_apply]
    ring

/-- **Resonant Fredholm inner product**: for $n \ge 1$, the unit-amplitude Gierer–Meinhardt
fluctuation has exact $L^2(0, 1)$ pairing $a_0 (d (n \pi)^2 + \gamma) / 2$ against
`giererMeinhardtAdjointMode`, which is nonzero whenever $d \ge 0$, $\gamma > 0$, and $a_0 \ne 0$. -/
theorem integral_dotProduct_giererMeinhardtFluctuation_adjointMode (d γ b a0 : ℝ) {n : ℕ}
    (hn : 0 < n) (u0 : Fin 2 → ℝ) :
    ∫ x in (0 : ℝ)..1,
      dotProduct (giererMeinhardtFluctuation a0 n u0 (lineEquiv1D x))
        (giererMeinhardtAdjointMode d γ b a0 n (Set.projIcc 0 1 zero_le_one x)) =
      a0 * (d * ((n : ℝ) * π) ^ 2 + γ) / 2 := by
  have hcongr :
      ∫ x in (0 : ℝ)..1,
        dotProduct (giererMeinhardtFluctuation a0 n u0 (lineEquiv1D x))
          (giererMeinhardtAdjointMode d γ b a0 n (Set.projIcc 0 1 zero_le_one x)) =
      ∫ x in (0 : ℝ)..1,
        (a0 * (d * ((n : ℝ) * π) ^ 2 + γ)) *
          Real.cos ((n : ℝ) * π * (x - 0) / (1 - 0)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [giererMeinhardtFluctuation_def, lineEquiv1D_apply_zero,
      giererMeinhardtAdjointMode_apply, Set.projIcc_of_mem zero_le_one hx, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul, giererMeinhardtAdjointNullVec_zero,
      giererMeinhardtAdjointNullVec_one, zero_mul, add_zero, sub_zero, div_one]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    TauCeti.integral_cos_sq_pos (a := 0) (b := 1) hn]
  ring

/-- Non-vanishing of the resonant Fredholm pairing when $d \ge 0$, $\gamma > 0$, $a_0 \ne 0$, and
$n \ge 1$. -/
theorem integral_dotProduct_giererMeinhardtFluctuation_adjointMode_ne_zero {d γ : ℝ} (hd : 0 ≤ d)
    (hγ : 0 < γ) (b : ℝ) {a0 : ℝ} (ha0 : a0 ≠ 0) {n : ℕ} (hn : 0 < n) (u0 : Fin 2 → ℝ) :
    ∫ x in (0 : ℝ)..1,
      dotProduct (giererMeinhardtFluctuation a0 n u0 (lineEquiv1D x))
        (giererMeinhardtAdjointMode d γ b a0 n (Set.projIcc 0 1 zero_le_one x)) ≠ 0 := by
  rw [integral_dotProduct_giererMeinhardtFluctuation_adjointMode d γ b a0 hn u0]
  have hpos : 0 < d * ((n : ℝ) * π) ^ 2 + γ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hd (sq_nonneg _)) hγ
  exact div_ne_zero (mul_ne_zero ha0 hpos.ne') two_ne_zero

/-- **Linearized resonant Fredholm obstruction**: when $n \ge 1$, $d \ge 0$, $\gamma > 0$,
$a_0 \ne 0$, and $\det \mathsf{A}_n = 0$, the first-order $\theta$-sensitivity BVP at $\theta = 0$
admits no homogeneous-Neumann solution in `ODE.C2Interval 0 1 (Fin 2 → ℝ)`. -/
theorem not_exists_giererMeinhardt_linearized_sol_at_resonance {d γ b a0 : ℝ} (hd : 0 ≤ d)
    (hγ : 0 < γ) (ha0 : a0 ≠ 0) {n : ℕ} (hn : 0 < n)
    (hdet : (giererMeinhardtModeMatrix d γ b a0 n).det = 0) :
    ¬ ∃ w : ODE.C2Interval 0 1 (Fin 2 → ℝ),
      ODE.C2Interval.neumannBCL zero_le_one w = (0, 0) ∧
      ∀ x : Set.Icc (0 : ℝ) 1,
        (ODE.neumannLinearOp 0 1 zero_le_one 2 (giererMeinhardtDiff d)
          (γ • giererMeinhardtJacobian0 b a0) w).1 x =
        -(γ • giererMeinhardtFluctuation a0 n (giererMeinhardtBaseState0 b a0)
          (lineEquiv1D (x : ℝ))) := by
  rintro ⟨w, hw_bc, hw_eq⟩
  have hadj : ODE.neumannLinearOp 0 1 zero_le_one 2 (giererMeinhardtDiff d)
      (γ • giererMeinhardtJacobian0 b a0)ᵀ (giererMeinhardtAdjointMode d γ b a0 n) = (0, 0, 0) :=
    neumannLinearOp_transpose_giererMeinhardtAdjointMode hdet
  have hfred := ODE.integral_dotProduct_neumannLinearOp_eq_zero zero_lt_one
    (giererMeinhardtDiff d) (γ • giererMeinhardtJacobian0 b a0) hadj hw_bc
  have hcongr :
      ∫ x in (0 : ℝ)..1,
        dotProduct
          ((ODE.neumannLinearOp 0 1 zero_le_one 2 (giererMeinhardtDiff d)
            (γ • giererMeinhardtJacobian0 b a0) w).1 (Set.projIcc 0 1 zero_le_one x))
          (giererMeinhardtAdjointMode d γ b a0 n (Set.projIcc 0 1 zero_le_one x)) =
      -γ * ∫ x in (0 : ℝ)..1,
        dotProduct (giererMeinhardtFluctuation a0 n (giererMeinhardtBaseState0 b a0)
          (lineEquiv1D x))
          (giererMeinhardtAdjointMode d γ b a0 n (Set.projIcc 0 1 zero_le_one x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [hw_eq (Set.projIcc 0 1 zero_le_one x), Set.projIcc_of_mem zero_le_one hx,
      neg_dotProduct, smul_dotProduct, smul_eq_mul, neg_mul_eq_neg_mul]
  rw [hcongr] at hfred
  have hne := integral_dotProduct_giererMeinhardtFluctuation_adjointMode_ne_zero hd hγ b ha0 hn
    (giererMeinhardtBaseState0 b a0)
  exact hne ((mul_eq_zero.mp hfred).resolve_left (neg_ne_zero.mpr hγ.ne'))

/-- **Nonlinear resonant continuation obstruction**: on the resonant dispersion curve
$\det \mathsf{A}_n = 0$ (with $n \ge 1$, $d \ge 0$, $\gamma > 0$, $b > 0$, $a_0 > -1$, and
$a_0 \ne 0$), no continuation branch $u : \mathbb{R} \to \mathrm{C2Interval}\,0\,1\,(\mathrm{Fin}\,2
\to \mathbb{R})$ anchored at `giererMeinhardtBaseState0 b a0` can be differentiable at
$\theta = 0$ while satisfying the parameterized Gierer–Meinhardt steady-state BVP near
$\theta = 0$. -/
theorem not_exists_giererMeinhardt_hasDerivAt_continuation_at_resonance {d γ b a0 : ℝ}
    (hd : 0 ≤ d) (hγ : 0 < γ) (hb : 0 < b) (ha0_gt : -1 < a0) (ha0 : a0 ≠ 0) {n : ℕ}
    (hn : 0 < n) (hdet : (giererMeinhardtModeMatrix d γ b a0 n).det = 0) :
    ¬ ∃ (u : ℝ → ODE.C2Interval 0 1 (Fin 2 → ℝ)) (u' : ODE.C2Interval 0 1 (Fin 2 → ℝ)),
      HasDerivAt u u' 0 ∧
      (∀ x : Set.Icc (0 : ℝ) 1, u 0 x = giererMeinhardtBaseState0 b a0) ∧
      (∀ᶠ θ in 𝓝 (0 : ℝ), ODE.C2Interval.neumannBCL zero_le_one (u θ) = (0, 0)) ∧
      (∀ᶠ θ in 𝓝 (0 : ℝ), ∀ (x : Set.Icc (0 : ℝ) 1) (i : Fin 2),
        giererMeinhardtDiff d i * (u θ).secondDerivMap x i +
          γ * giererMeinhardtReaction b a0 θ n (u θ x) (lineEquiv1D (x : ℝ)) i = 0) := by
  rintro ⟨u, u', hu, hu0, hbc, hsol⟩
  refine not_exists_giererMeinhardt_linearized_sol_at_resonance hd hγ ha0 hn hdet ⟨u', ?_, ?_⟩
  · have h1 := (ODE.C2Interval.neumannBCL (E := Fin 2 → ℝ) zero_le_one).hasFDerivAt.comp_hasDerivAt
      0 hu
    have h2 : HasDerivAt (fun θ ↦ ODE.C2Interval.neumannBCL zero_le_one (u θ)) (0, 0) 0 :=
      (hasDerivAt_const (0 : ℝ) ((0, 0) : (Fin 2 → ℝ) × (Fin 2 → ℝ))).congr_of_eventuallyEq hbc
    exact h1.unique h2
  · intro x
    ext i
    have heval : HasDerivAt (fun θ ↦ u θ x) (u' x) 0 :=
      (ODE.C2Interval.evalCLM (E := Fin 2 → ℝ) x).hasFDerivAt.comp_hasDerivAt 0 hu
    have hF0 : HasFDerivAt (giererMeinhardtHomReaction b a0)
        (Matrix.toLin' (giererMeinhardtJacobian0 b a0)).toContinuousLinearMap
        (u 0 x) := by
      rw [hu0 x]
      exact hasFDerivAt_giererMeinhardtHomReaction_baseState0 hb ha0_gt
    have hhom_i : HasDerivAt (fun θ ↦ giererMeinhardtHomReaction b a0 (u θ x) i)
        ((giererMeinhardtJacobian0 b a0 *ᵥ u' x) i) 0 := by
      have hvec := hF0.comp_hasDerivAt 0 heval
      have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivAt 0 hvec
      exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp [Matrix.toLin'_apply])
    have hfluc_i : HasDerivAt
        (fun θ ↦ θ * giererMeinhardtFluctuation a0 n (giererMeinhardtBaseState0 b a0)
          (lineEquiv1D (x : ℝ)) i)
        (giererMeinhardtFluctuation a0 n (giererMeinhardtBaseState0 b a0)
          (lineEquiv1D (x : ℝ)) i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const
        (giererMeinhardtFluctuation a0 n (giererMeinhardtBaseState0 b a0)
          (lineEquiv1D (x : ℝ)) i)
    have hdd_i : HasDerivAt (fun θ ↦ (u θ).secondDerivMap x i) (u'.secondDerivMap x i) 0 :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (ContinuousMap.evalCLM ℝ x)).comp
          (ODE.C2Interval.secondDerivL (a := 0) (b := 1)
            (E := Fin 2 → ℝ))).hasFDerivAt.comp_hasDerivAt 0 hu
    have htot : HasDerivAt
        (fun θ ↦ giererMeinhardtDiff d i * (u θ).secondDerivMap x i +
          γ * giererMeinhardtReaction b a0 θ n (u θ x) (lineEquiv1D (x : ℝ)) i)
        (giererMeinhardtDiff d i * u'.secondDerivMap x i +
          γ * ((giererMeinhardtJacobian0 b a0 *ᵥ u' x) i +
            giererMeinhardtFluctuation a0 n (giererMeinhardtBaseState0 b a0)
              (lineEquiv1D (x : ℝ)) i)) 0 := by
      refine ((hdd_i.const_mul (giererMeinhardtDiff d i)).add
        ((hhom_i.add hfluc_i).const_mul γ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ ↦ ?_)
      simp only [giererMeinhardtReaction_eq_hom_add_fluctuation, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, giererMeinhardtFluctuation_def]
    have hzero : HasDerivAt
        (fun θ ↦ giererMeinhardtDiff d i * (u θ).secondDerivMap x i +
          γ * giererMeinhardtReaction b a0 θ n (u θ x) (lineEquiv1D (x : ℝ)) i) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hsol.mono fun θ hθ ↦ hθ x i)
    have hid := htot.unique hzero
    simp only [ODE.neumannLinearOp_fst_coord_apply, Matrix.smul_mulVec, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith

private lemma deriv_comp_one_sub (h : ℝ → ℝ) (y : ℝ) :
    deriv (fun z ↦ h (1 - z)) y = -deriv h (1 - y) := by
  by_cases hd : DifferentiableAt ℝ h (1 - y)
  · have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
    have hc := hd.hasDerivAt.comp y hsub
    simpa [Function.comp_def] using hc.deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ h (1 - z)) y := by
      intro hd'
      apply hd
      have h1 : DifferentiableAt ℝ (fun z : ℝ ↦ 1 - z) (1 - y) :=
        differentiableAt_id.const_sub (1 : ℝ)
      have h'' : DifferentiableAt ℝ (fun z ↦ h (1 - z)) (1 - (1 - y)) := by
        rwa [sub_sub_cancel]
      simpa [Function.comp_def, sub_sub_cancel] using h''.comp (1 - y) h1
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, neg_zero]

private lemma iteratedDeriv_two_comp_one_sub (h : ℝ → ℝ) (y : ℝ) :
    iteratedDeriv 2 (fun z ↦ h (1 - z)) y = iteratedDeriv 2 h (1 - y) := by
  have hneg : (fun w : ℝ ↦ -deriv h (1 - w)) = -(fun w : ℝ ↦ deriv h (1 - w)) := rfl
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun z ↦ h (1 - z)) = fun w ↦ -deriv h (1 - w) from funext (deriv_comp_one_sub h),
    hneg, deriv.neg, deriv_comp_one_sub (deriv h) y, neg_neg]
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma cos_odd_mul_pi_one_sub {n : ℕ} (hn : Odd n) (s : ℝ) :
    Real.cos ((n : ℝ) * π * (1 - s)) = -Real.cos ((n : ℝ) * π * s) := by
  rw [show (n : ℝ) * π * (1 - s) = (n : ℝ) * π - (n : ℝ) * π * s by ring,
    Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, hn.neg_one_pow]
  ring

private lemma isParameterizedSteadyState_giererMeinhardt_reflect_odd_imp (d γ b a0 θ : ℝ)
    {n : ℕ} (hn : Odd n) {u : EuclideanSpace ℝ (Fin 1) → (Fin 2 → ℝ)}
    (hu : IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D
      (giererMeinhardtDiff d) γ (giererMeinhardtHomReaction b a0)
      (giererMeinhardtFluctuation a0 n) θ u) :
    IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D
      (giererMeinhardtDiff d) γ (giererMeinhardtHomReaction b a0)
      (giererMeinhardtFluctuation a0 n) (-θ) (fun x ↦ u (lineEquiv1D (1 - x 0))) := by
  have hu_eq : u = fun x ↦ u (lineEquiv1D (x 0)) :=
    funext fun x ↦ by rw [lineEquiv1D_apply_symm_eq]
  rw [hu_eq] at hu
  obtain ⟨hreg, hpde, hbc⟩ := (isParameterizedSteadyState_intervalDomain_iff
    (giererMeinhardtDiff d) γ (giererMeinhardtHomReaction b a0)
    (giererMeinhardtFluctuation a0 n) θ (fun s ↦ u (lineEquiv1D s))).mp hu
  refine (isParameterizedSteadyState_intervalDomain_iff (giererMeinhardtDiff d) γ
    (giererMeinhardtHomReaction b a0) (giererMeinhardtFluctuation a0 n) (-θ)
    (fun s ↦ u (lineEquiv1D (1 - s)))).mpr ⟨fun i ↦ ?_, fun s hs i ↦ ?_, fun i ↦ ?_⟩
  · exact (hreg i).comp ((contDiff_const.sub contDiff_id).contDiffOn)
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hfluc : (-θ) * giererMeinhardtFluctuation a0 n (u (lineEquiv1D (1 - s)))
        (lineEquiv1D s) i =
        θ * giererMeinhardtFluctuation a0 n (u (lineEquiv1D (1 - s)))
          (lineEquiv1D (1 - s)) i := by
      fin_cases i
      · simp only [Fin.zero_eta, giererMeinhardtFluctuation_zero, lineEquiv1D_apply_zero,
          cos_odd_mul_pi_one_sub hn s]
        ring
      · simp
    rw [iteratedDeriv_two_comp_one_sub (fun y ↦ u (lineEquiv1D y) i) s, hfluc]
    exact hpde (1 - s) hs' i
  · obtain ⟨hd0, h0, hd1, h1⟩ := hbc i
    have hd_zero : DifferentiableAt ℝ (fun y : ℝ ↦ u (lineEquiv1D (1 - y)) i) 0 := by
      have h1_sub : DifferentiableAt ℝ (fun y : ℝ ↦ 1 - y) 0 :=
        (differentiableAt_const (1 : ℝ)).sub differentiableAt_id
      exact DifferentiableAt.comp (g := fun z : ℝ ↦ u (lineEquiv1D z) i) 0
        (by simpa using hd1) h1_sub
    have hd_one : DifferentiableAt ℝ (fun y : ℝ ↦ u (lineEquiv1D (1 - y)) i) 1 := by
      have h1_sub : DifferentiableAt ℝ (fun y : ℝ ↦ 1 - y) 1 :=
        (differentiableAt_const (1 : ℝ)).sub differentiableAt_id
      exact DifferentiableAt.comp (g := fun z : ℝ ↦ u (lineEquiv1D z) i) 1
        (by simpa using hd0) h1_sub
    refine ⟨hd_zero, ?_, hd_one, ?_⟩
    · rw [deriv_comp_one_sub (fun y ↦ u (lineEquiv1D y) i) 0, sub_zero, h1, neg_zero]
    · rw [deriv_comp_one_sub (fun y ↦ u (lineEquiv1D y) i) 1, sub_self, h0, neg_zero]

/-- **Odd-$n$ spatial reflection symmetry** ($\theta \mapsto -\theta$): for odd spatial frequency
$n$, reflecting `[0, 1]` via $x \mapsto 1 - x$ maps steady states at heterogeneity amplitude
$\theta$ bijectively onto steady states at $-\theta$ while preserving $\sup_{x \in [0, 1]} u(x)_0$.
-/
theorem isParameterizedSteadyState_giererMeinhardt_reflect_odd (d γ b a0 θ : ℝ) {n : ℕ}
    (hn : Odd n) (u : EuclideanSpace ℝ (Fin 1) → (Fin 2 → ℝ)) :
    (IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D
      (giererMeinhardtDiff d) γ (giererMeinhardtHomReaction b a0)
      (giererMeinhardtFluctuation a0 n) (-θ) (fun x ↦ u (lineEquiv1D (1 - x 0))) ↔
    IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D
      (giererMeinhardtDiff d) γ (giererMeinhardtHomReaction b a0)
      (giererMeinhardtFluctuation a0 n) θ u) ∧
    sSup ((fun s : ℝ ↦ u (lineEquiv1D (1 - s)) 0) '' Icc 0 1) =
      sSup ((fun s : ℝ ↦ u (lineEquiv1D s) 0) '' Icc 0 1) := by
  refine ⟨⟨fun h ↦ ?_, isParameterizedSteadyState_giererMeinhardt_reflect_odd_imp d γ b a0 θ hn⟩,
    congrArg sSup ?_⟩
  · have h2 := isParameterizedSteadyState_giererMeinhardt_reflect_odd_imp d γ b a0 (-θ) hn h
    have hinvol : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        u (lineEquiv1D (1 - (lineEquiv1D (1 - x 0)) 0))) = u := by
      ext x i
      rw [lineEquiv1D_apply_zero, sub_sub_cancel, lineEquiv1D_apply_symm_eq]
    rwa [neg_neg, hinvol] at h2
  · ext val
    simp only [mem_image]
    exact ⟨fun ⟨s, hs, hval⟩ ↦ ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hval⟩,
      fun ⟨s, hs, hval⟩ ↦ ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        by rwa [sub_sub_cancel]⟩⟩

end DispersionAndBifurcation

end Papers.arxiv_2301_08373
