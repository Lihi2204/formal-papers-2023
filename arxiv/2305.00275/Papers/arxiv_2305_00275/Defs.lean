module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Core Definitions and Variational Spaces for the NNLIF Fokker-Planck Equation

Foundational definitions for Sections 1 and 2 of Pei Zhang, Yanli Wang, and Zhennan Zhou,
*A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
networks with learning rules* (`arXiv:2305.00275v1`):

- Drift, diffusion, and self-consistent mean firing rate for the Nonlinear Noisy Leaky
  Integrate-and-Fire (NNLIF) Fokker-Planck equation.
- Canonical 1D Sobolev spaces `H¹(V_min, V_F)` and `H¹₀(V_min, V_F)` built on `TauCeti.W1p` and
  `TauCeti.W1p0`, together with continuous interval evaluation and the zero-endpoint trace
  characterization `H¹₀(V_min, V_F) = {p ∈ H¹(V_min, V_F) : p(V_min) = p(V_F) = 0}`.
- Classical solutions (Definition 1), the left-boundary Neumann condition `∂_v p(V_min, t) = 0`,
  and weak solutions (Definition 2) of the truncated Fokker-Planck boundary value problem.

## Main declarations

- `Papers.arxiv_2305_00275.driftCoeff`, `Papers.arxiv_2305_00275.diffusionCoeff`,
  `Papers.arxiv_2305_00275.firingRateFromSlope`, `Papers.arxiv_2305_00275.firingRate`.
- `Papers.arxiv_2305_00275.H1Space`, `Papers.arxiv_2305_00275.H1ZeroSubmodule`,
  `Papers.arxiv_2305_00275.H1ZeroSpace`, `Papers.arxiv_2305_00275.h1Eval`,
  `Papers.arxiv_2305_00275.mem_h1ZeroSubmodule_iff_endpoints_eq_zero`.
- `Papers.arxiv_2305_00275.PiecewiseSpaceTimeReg`,
  `Papers.arxiv_2305_00275.IsClassicalSolution`,
  `Papers.arxiv_2305_00275.SatisfiesLeftNeumann`,
  `Papers.arxiv_2305_00275.variationalForm`,
  `Papers.arxiv_2305_00275.IsWeakSolution`,
  `Papers.arxiv_2305_00275.IsWeakSolutionOnIoc`.

## Source correspondence

- `introduction.tex`:
  - Eqs. (1.2)–(1.3): `driftCoeff`, `diffusionCoeff`,
    `firingRateFromSlope`, `firingRate_eq_iff`.
- `weak_formulation.tex`:
  - Eq. (2.1), Eq. (2.3), Definition 1
    (`\label{class_solution}`, lines 33–43): `PiecewiseSpaceTimeReg`, `IsClassicalSolution`,
    `SatisfiesLeftNeumann`.
  - Eq. (2.6), Eq. (2.7), Definition 2
    (`\label{weak_solution}`, lines 67–74): `H1Space`, `H1ZeroSubmodule`, `H1ZeroSpace`,
    `h1Eval`, `mem_h1ZeroSubmodule_iff_endpoints_eq_zero`, `variationalForm`, `IsWeakSolution`,
    `IsWeakSolutionOnIoc`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set Filter Topology

/-! ### NNLIF Drift, Diffusion, and Self-Consistent Mean Firing Rate -/

/-- Drift coefficient `h(v, N) = -v + b * N` of the NNLIF Fokker-Planck equation, where `-v`
models leaky voltage relaxation and `b` represents average synaptic connectivity. -/
def driftCoeff (b N v : ℝ) : ℝ :=
  -v + b * N

lemma driftCoeff_def (b N v : ℝ) : driftCoeff b N v = -v + b * N := by
  rfl

@[simp]
lemma driftCoeff_zero_conn (N v : ℝ) : driftCoeff 0 N v = -v := by
  simp [driftCoeff]

/-- Diffusion (noise amplitude) coefficient `a(N) = a₀ + a₁ * N` of the NNLIF model. -/
def diffusionCoeff (a₀ a₁ N : ℝ) : ℝ :=
  a₀ + a₁ * N

lemma diffusionCoeff_def (a₀ a₁ N : ℝ) : diffusionCoeff a₀ a₁ N = a₀ + a₁ * N := by
  rfl

@[simp]
lemma diffusionCoeff_zero_slope (a₀ N : ℝ) : diffusionCoeff a₀ 0 N = a₀ := by
  simp [diffusionCoeff]

/-- Strict positivity of `diffusionCoeff a₀ a₁ N` when `a₀ > 0`, `a₁ ≥ 0`, and `N ≥ 0`. -/
lemma diffusionCoeff_pos {a₀ a₁ N : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (hN : 0 ≤ N) :
    0 < diffusionCoeff a₀ a₁ N := by
  rw [diffusionCoeff_def]
  exact add_pos_of_pos_of_nonneg ha₀ (mul_nonneg ha₁ hN)

/-- Self-consistent mean firing rate `N = -(a₀ * λ₃) / (1 + a₁ * λ₃)` solved from the implicit
boundary flux law `N = -(a₀ + a₁ * N) * λ₃` where `λ₃ = ∂_v p(V_F^-, t)`. -/
def firingRateFromSlope (a₀ a₁ slopeVF : ℝ) : ℝ :=
  -(a₀ * slopeVF) / (1 + a₁ * slopeVF)

lemma firingRateFromSlope_def (a₀ a₁ slopeVF : ℝ) :
    firingRateFromSlope a₀ a₁ slopeVF = -(a₀ * slopeVF) / (1 + a₁ * slopeVF) := by
  rfl

@[simp]
lemma firingRateFromSlope_zero_a₁ (a₀ slopeVF : ℝ) :
    firingRateFromSlope a₀ 0 slopeVF = -(a₀ * slopeVF) := by
  simp [firingRateFromSlope]

/-- Equivalence between the implicit firing-rate relation `N = -a(N) * slopeVF` and the explicit
rational formula `N = firingRateFromSlope a₀ a₁ slopeVF` whenever `1 + a₁ * slopeVF ≠ 0`. -/
theorem firingRate_eq_iff {a₀ a₁ slopeVF N : ℝ} (hden : 1 + a₁ * slopeVF ≠ 0) :
    N = -diffusionCoeff a₀ a₁ N * slopeVF ↔ N = firingRateFromSlope a₀ a₁ slopeVF := by
  rw [diffusionCoeff_def, firingRateFromSlope_def]
  constructor
  · intro h
    have hlin : N * (1 + a₁ * slopeVF) = -(a₀ * slopeVF) := by linarith
    exact (eq_div_iff hden).2 hlin
  · intro h
    have hlin : N * (1 + a₁ * slopeVF) = -(a₀ * slopeVF) := (eq_div_iff hden).1 h
    linarith

/-- Diffusion evaluated at `firingRateFromSlope a₀ a₁ slopeVF` simplifies to
`a₀ / (1 + a₁ * slopeVF)` when `1 + a₁ * slopeVF ≠ 0`. -/
theorem diffusionCoeff_firingRateFromSlope {a₀ a₁ slopeVF : ℝ}
    (hden : 1 + a₁ * slopeVF ≠ 0) :
    diffusionCoeff a₀ a₁ (firingRateFromSlope a₀ a₁ slopeVF) = a₀ / (1 + a₁ * slopeVF) := by
  rw [diffusionCoeff_def, firingRateFromSlope_def]
  field_simp [hden]
  ring

/-- Strict positivity of `diffusionCoeff a₀ a₁ (firingRateFromSlope a₀ a₁ slopeVF)` when
`0 < a₀` and `0 < 1 + a₁ * slopeVF`. -/
lemma diffusionCoeff_firingRateFromSlope_pos {a₀ a₁ slopeVF : ℝ}
    (ha₀ : 0 < a₀) (hden : 0 < 1 + a₁ * slopeVF) :
    0 < diffusionCoeff a₀ a₁ (firingRateFromSlope a₀ a₁ slopeVF) := by
  rw [diffusionCoeff_firingRateFromSlope hden.ne']
  exact div_pos ha₀ hden

/-- Left-sided voltage derivative `∂_v p(V_F^-, t)` of a space-time profile `p(v, t)` at the
firing threshold `V_F`. -/
def boundarySlopeVF (V_F : ℝ) (p : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun v ↦ p v t) (Iic V_F) V_F

lemma boundarySlopeVF_def (V_F : ℝ) (p : ℝ → ℝ → ℝ) (t : ℝ) :
    boundarySlopeVF V_F p t = derivWithin (fun v ↦ p v t) (Iic V_F) V_F := by
  rfl

/-- Mean firing rate `N(t)` induced by a space-time density `p(v, t)` via its left-sided boundary
slope at `V_F`. -/
def firingRate (V_F a₀ a₁ : ℝ) (p : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  firingRateFromSlope a₀ a₁ (boundarySlopeVF V_F p t)

lemma firingRate_def (V_F a₀ a₁ : ℝ) (p : ℝ → ℝ → ℝ) (t : ℝ) :
    firingRate V_F a₀ a₁ p t = firingRateFromSlope a₀ a₁ (boundarySlopeVF V_F p t) := by
  rfl

/-! ### Canonical 1D Sobolev Spaces `H¹(V_min, V_F)` and `H¹₀(V_min, V_F)` -/

/-- The open voltage domain `(V_min, V_F)` as an element of `TopologicalSpace.Opens ℝ`. -/
abbrev intervalOpens (V_min V_F : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo V_min V_F, isOpen_Ioo⟩

/-- Canonical Hilbert Sobolev space `H¹(V_min, V_F) = W^{1,2}(V_min, V_F)` on the truncated
voltage interval `(V_min, V_F)`. -/
abbrev H1Space (V_min V_F : ℝ) : Type :=
  TauCeti.W1p volume (intervalOpens V_min V_F) 2

/-- Closed submodule `H¹₀(V_min, V_F) ≤ H¹(V_min, V_F)` of Sobolev functions with vanishing
boundary trace at `V_min` and `V_F`. -/
abbrev H1ZeroSubmodule (V_min V_F : ℝ) :=
  TauCeti.w1p0Submodule volume (intervalOpens V_min V_F) 2

/-- Canonical Hilbert Sobolev space `H¹₀(V_min, V_F) = W^{1,2}_0(V_min, V_F)` with homogeneous
Dirichlet boundary conditions at `V_min` and `V_F`. -/
abbrev H1ZeroSpace (V_min V_F : ℝ) : Type :=
  TauCeti.W1p0 volume (intervalOpens V_min V_F) 2

/-- Continuous point evaluation on `[V_min, V_F]` (extended constantly outside `[V_min, V_F]` by
`Set.projIcc`) of a Sobolev function `φ ∈ H¹(V_min, V_F)`. -/
def h1Eval {V_min V_F : ℝ} (hV : V_min < V_F) (φ : H1Space V_min V_F) (v : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL hV φ (projIcc V_min V_F hV.le v)

lemma h1Eval_def {V_min V_F : ℝ} (hV : V_min < V_F) (φ : H1Space V_min V_F) (v : ℝ) :
    h1Eval hV φ v = TauCeti.W1p.intervalRepresentativeL hV φ (projIcc V_min V_F hV.le v) := by
  rfl

lemma h1Eval_of_mem_Icc {V_min V_F : ℝ} (hV : V_min < V_F) (φ : H1Space V_min V_F)
    {v : ℝ} (hv : v ∈ Icc V_min V_F) :
    h1Eval hV φ v = TauCeti.W1p.intervalRepresentativeL hV φ ⟨v, hv⟩ := by
  rw [h1Eval_def, projIcc_of_mem hV.le hv]

@[simp]
lemma h1Eval_zero {V_min V_F : ℝ} (hV : V_min < V_F) (v : ℝ) :
    h1Eval hV (0 : H1Space V_min V_F) v = 0 := by
  simp [h1Eval_def]

@[simp]
lemma h1Eval_add {V_min V_F : ℝ} (hV : V_min < V_F) (φ ψ : H1Space V_min V_F) (v : ℝ) :
    h1Eval hV (φ + ψ) v = h1Eval hV φ v + h1Eval hV ψ v := by
  simp [h1Eval_def]

@[simp]
lemma h1Eval_sub {V_min V_F : ℝ} (hV : V_min < V_F) (φ ψ : H1Space V_min V_F) (v : ℝ) :
    h1Eval hV (φ - ψ) v = h1Eval hV φ v - h1Eval hV ψ v := by
  simp [h1Eval_def]

@[simp]
lemma h1Eval_smul {V_min V_F : ℝ} (hV : V_min < V_F) (c : ℝ) (φ : H1Space V_min V_F) (v : ℝ) :
    h1Eval hV (c • φ) v = c * h1Eval hV φ v := by
  simp [h1Eval_def]

lemma continuous_h1Eval {V_min V_F : ℝ} (hV : V_min < V_F) (φ : H1Space V_min V_F) :
    Continuous (h1Eval hV φ) := by
  unfold h1Eval
  exact (TauCeti.W1p.intervalRepresentativeL hV φ).continuous.comp continuous_projIcc

/-- Characterization of the variational space `H¹₀(V_min, V_F)` in Eq. (2.7)
(`eq:variational_space`): `φ ∈ H¹₀(V_min, V_F)` if and only if its continuous trace vanishes at
both endpoints `V_min` and `V_F`. -/
theorem mem_h1ZeroSubmodule_iff_endpoints_eq_zero {V_min V_F : ℝ} (hV : V_min < V_F)
    (φ : H1Space V_min V_F) :
    φ ∈ H1ZeroSubmodule V_min V_F ↔ h1Eval hV φ V_min = 0 ∧ h1Eval hV φ V_F = 0 := by
  have hp : (2 : ENNReal) ≠ ⊤ := by simp
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero hp hV φ,
    TauCeti.W1p.intervalTraceL_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    h1Eval_of_mem_Icc hV φ (left_mem_Icc.2 hV.le),
    h1Eval_of_mem_Icc hV φ (right_mem_Icc.2 hV.le)]

@[simp]
lemma h1Eval_coe_left_eq_zero {V_min V_F : ℝ} (hV : V_min < V_F) (u : H1ZeroSpace V_min V_F) :
    h1Eval hV (u : H1Space V_min V_F) V_min = 0 :=
  ((mem_h1ZeroSubmodule_iff_endpoints_eq_zero hV (u : H1Space V_min V_F)).1 u.property).1

@[simp]
lemma h1Eval_coe_right_eq_zero {V_min V_F : ℝ} (hV : V_min < V_F) (u : H1ZeroSpace V_min V_F) :
    h1Eval hV (u : H1Space V_min V_F) V_F = 0 :=
  ((mem_h1ZeroSubmodule_iff_endpoints_eq_zero hV (u : H1Space V_min V_F)).1 u.property).2

/-! ### Classical and Weak Solutions of the Truncated NNLIF Problem -/

/-- Piecewise classical `C^1((0, T]; C^2([V_min, V_R) ∪ (V_R, V_F]))` space-time regularity with
well-defined one-sided voltage derivatives at `V_R^-` and `V_R^+` for `t ∈ (0, T]`:
- On `[V_min, V_R] × (0, T]` and `[V_R, V_F] × (0, T]`, `p` and its one-sided voltage derivative
  vary `C^1`-smoothly in `(v, t)` (capturing `C^1_t` regularity and finite one-sided derivatives
  at `V_R^-` and `V_R^+`).
- For each `t ∈ (0, T]`, `v ↦ p v t` is `C^2` on `[V_min, V_R)` and on `(V_R, V_F]`. -/
structure PiecewiseSpaceTimeReg (V_min V_R V_F T : ℝ) (p : ℝ → ℝ → ℝ) : Prop where
  /-- Joint `C^1` regularity on the left closed sub-strip `[V_min, V_R] × (0, T]`. -/
  contDiffOn_left : ContDiffOn ℝ 1 (Function.uncurry p) (Icc V_min V_R ×ˢ Ioc 0 T)
  /-- Joint `C^1` regularity on the right closed sub-strip `[V_R, V_F] × (0, T]`. -/
  contDiffOn_right : ContDiffOn ℝ 1 (Function.uncurry p) (Icc V_R V_F ×ˢ Ioc 0 T)
  /-- Joint `C^1` regularity of the left-branch voltage derivative on `[V_min, V_R] × (0, T]`. -/
  contDiffOn_deriv_left :
    ContDiffOn ℝ 1 (fun vt : ℝ × ℝ ↦ derivWithin (fun v ↦ p v vt.2) (Icc V_min V_R) vt.1)
      (Icc V_min V_R ×ˢ Ioc 0 T)
  /-- Joint `C^1` regularity of the right-branch voltage derivative on `[V_R, V_F] × (0, T]`. -/
  contDiffOn_deriv_right :
    ContDiffOn ℝ 1 (fun vt : ℝ × ℝ ↦ derivWithin (fun v ↦ p v vt.2) (Icc V_R V_F) vt.1)
      (Icc V_R V_F ×ˢ Ioc 0 T)
  /-- Spatial `C^2` regularity on `[V_min, V_R)` for every `t ∈ (0, T]`. -/
  contDiffOn_space_left : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun v ↦ p v t) (Ico V_min V_R)
  /-- Spatial `C^2` regularity on `(V_R, V_F]` for every `t ∈ (0, T]`. -/
  contDiffOn_space_right : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun v ↦ p v t) (Ioc V_R V_F)

/-- Classical solution of the truncated NNLIF Fokker-Planck boundary value problem (Eq. (2.1),
Definition 1 `class_solution`) on `[V_min, V_F] × (0, T]` with initial profile `p₀`:
1. `N(t) = -a(N(t)) ∂_v p(V_F^-, t)` is well-defined (`1 + a₁ ∂_v p(V_F^-, t) > 0`) and
   continuous on `[0, T]`;
2. `p(v, t)` is continuous on `[V_min, V_F] × [0, T]` (hence on `(V_min, V_F) × [0, T]`);
3–4. `p` has `PiecewiseSpaceTimeReg V_min V_R V_F T p` (so `p_{vv}`, `p_t` on
   `([V_min, V_R) ∪ (V_R, V_F]) × (0, T]` and `p_v(V_R^-, t)`, `p_v(V_R^+, t)` are well-defined);
5. For all `t ∈ (0, T]`, the Fokker-Planck PDE holds on `[V_min, V_R) ∪ (V_R, V_F]`, with
   `p(V_min, t) = p(V_F, t) = 0`, continuity at `V_R`, and the flux-jump condition
   `∂_v p(V_R^-, t) = ∂_v p(V_R^+, t) + N(t) / a(N(t))`;
6. `p(v, 0) = p₀(v)` on `[V_min, V_R) ∪ (V_R, V_F]`. -/
structure IsClassicalSolution (V_min V_R V_F T a₀ a₁ b : ℝ)
    (p₀ : ℝ → ℝ) (p : ℝ → ℝ → ℝ) : Prop where
  /-- Left-sided differentiability at the firing threshold `V_F` across `[0, T]`. -/
  differentiableWithinAt_V_F :
    ∀ t ∈ Icc 0 T, DifferentiableWithinAt ℝ (fun v ↦ p v t) (Iic V_F) V_F
  /-- Non-divergence of the self-consistent firing-rate denominator on `[0, T]`. -/
  pos_firing_denom : ∀ t ∈ Icc 0 T, 0 < 1 + a₁ * boundarySlopeVF V_F p t
  /-- Item 1: `N(t)` is continuous on `[0, T]`. -/
  continuousOn_firingRate : ContinuousOn (firingRate V_F a₀ a₁ p) (Icc 0 T)
  /-- Item 2: `p(v, t)` is continuous on `[V_min, V_F] × [0, T]`. -/
  continuousOn_domain : ContinuousOn (Function.uncurry p) (Icc V_min V_F ×ˢ Icc 0 T)
  /-- Items 3–4: piecewise `C^{1,2}` regularity away from `V_R` with one-sided slopes at `V_R`. -/
  reg : PiecewiseSpaceTimeReg V_min V_R V_F T p
  /-- Item 5a: Fokker-Planck PDE on the left subinterval `[V_min, V_R)` for `t ∈ (0, T]`. -/
  pde_left : ∀ t ∈ Ioc 0 T, ∀ v ∈ Ico V_min V_R,
    derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
      derivWithin (fun w ↦ driftCoeff b (firingRate V_F a₀ a₁ p t) w * p w t) (Ico V_min V_R) v -
      diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
        derivWithin (derivWithin (fun w ↦ p w t) (Ico V_min V_R)) (Ico V_min V_R) v = 0
  /-- Item 5b: Fokker-Planck PDE on the right subinterval `(V_R, V_F]` for `t ∈ (0, T]`. -/
  pde_right : ∀ t ∈ Ioc 0 T, ∀ v ∈ Ioc V_R V_F,
    derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
      derivWithin (fun w ↦ driftCoeff b (firingRate V_F a₀ a₁ p t) w * p w t) (Ioc V_R V_F) v -
      diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
        derivWithin (derivWithin (fun w ↦ p w t) (Ioc V_R V_F)) (Ioc V_R V_F) v = 0
  /-- Item 5c: Homogeneous Dirichlet boundary condition at `V_min` for `t ∈ (0, T]`. -/
  bc_V_min : ∀ t ∈ Ioc 0 T, p V_min t = 0
  /-- Item 5d: Absorbing Dirichlet boundary condition at `V_F` for `t ∈ (0, T]`. -/
  bc_V_F : ∀ t ∈ Ioc 0 T, p V_F t = 0
  /-- Item 5e: Derivative jump `∂_v p(V_R^-, t) = ∂_v p(V_R^+, t) + N(t) / a(N(t))` at `V_R`. -/
  deriv_jump_V_R : ∀ t ∈ Ioc 0 T,
    derivWithin (fun v ↦ p v t) (Iio V_R) V_R =
      derivWithin (fun v ↦ p v t) (Ioi V_R) V_R +
        firingRate V_F a₀ a₁ p t / diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t)
  /-- Item 6: Initial condition `p(v, 0) = p₀(v)` for `v ∈ [V_min, V_R) ∪ (V_R, V_F]`. -/
  init : ∀ v ∈ Ico V_min V_R ∪ Ioc V_R V_F, p v 0 = p₀ v

/-- Additional homogeneous left-boundary Neumann condition `∂_v p(V_min, t) = 0` for `t ∈ (0, T]`
(Eq. (2.3)), implied by mass conservation on `[V_min, V_F]`. -/
def SatisfiesLeftNeumann (V_min V_R T : ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, derivWithin (fun v ↦ p v t) (Ico V_min V_R) V_min = 0

lemma satisfiesLeftNeumann_def (V_min V_R T : ℝ) (p : ℝ → ℝ → ℝ) :
    SatisfiesLeftNeumann V_min V_R T p ↔
      ∀ t ∈ Ioc 0 T, derivWithin (fun v ↦ p v t) (Ico V_min V_R) V_min = 0 := by
  rfl

/-- Spatial variational residual of Eq. (2.6) evaluated at time `t` on
a trajectory `u : ℝ → H¹₀(V_min, V_F)` (with time derivative taken over `timeDom`) and a test
function `φ ∈ H¹(V_min, V_F)`. -/
def variationalForm {V_min V_F : ℝ} (hV : V_min < V_F) (V_R a₀ a₁ b : ℝ)
    (timeDom : Set ℝ) (u : ℝ → H1ZeroSpace V_min V_F) (t : ℝ) (φ : H1Space V_min V_F) : ℝ :=
  let p_rep : ℝ → ℝ := h1Eval hV (u t : H1Space V_min V_F)
  let slopeVF : ℝ := derivWithin p_rep (Iic V_F) V_F
  let N_t : ℝ := firingRateFromSlope a₀ a₁ slopeVF
  let a_t : ℝ := diffusionCoeff a₀ a₁ N_t
  let ut : H1ZeroSpace V_min V_F := derivWithin u timeDom t
  (∫ v in V_min..V_F,
    (TauCeti.W1p.value (ut : H1Space V_min V_F) v * h1Eval hV φ v -
      driftCoeff b N_t v * p_rep v * TauCeti.W1p.gradient φ v +
      a_t * TauCeti.W1p.gradient (u t : H1Space V_min V_F) v * TauCeti.W1p.gradient φ v)) +
    a_t * slopeVF * (h1Eval hV φ V_R - h1Eval hV φ V_F)

lemma variationalForm_def {V_min V_F : ℝ} (hV : V_min < V_F) (V_R a₀ a₁ b : ℝ)
    (timeDom : Set ℝ) (u : ℝ → H1ZeroSpace V_min V_F) (t : ℝ) (φ : H1Space V_min V_F) :
    variationalForm hV V_R a₀ a₁ b timeDom u t φ =
      let p_rep : ℝ → ℝ := h1Eval hV (u t : H1Space V_min V_F)
      let slopeVF : ℝ := derivWithin p_rep (Iic V_F) V_F
      let N_t : ℝ := firingRateFromSlope a₀ a₁ slopeVF
      let a_t : ℝ := diffusionCoeff a₀ a₁ N_t
      let ut : H1ZeroSpace V_min V_F := derivWithin u timeDom t
      (∫ v in V_min..V_F,
        (TauCeti.W1p.value (ut : H1Space V_min V_F) v * h1Eval hV φ v -
          driftCoeff b N_t v * p_rep v * TauCeti.W1p.gradient φ v +
          a_t * TauCeti.W1p.gradient (u t : H1Space V_min V_F) v * TauCeti.W1p.gradient φ v)) +
        a_t * slopeVF * (h1Eval hV φ V_R - h1Eval hV φ V_F) := by
  rfl

/-- Weak solution of the truncated NNLIF problem in `C^1([0, T]; H¹₀(V_min, V_F))`
(Definition 2 `\label{weak_solution}`, `weak_formulation.tex:67–74`):
`u ∈ C^1([0, T]; H¹₀(V_min, V_F))` has a well-defined left-sided boundary slope at `V_F` on
`(0, T]`, satisfies the variational equation (2.6) for every test function `φ ∈ H¹(V_min, V_F)`
and every `t ∈ (0, T]`, satisfies `u(0) = u₀`, and has non-singular firing denominator
`1 + a₁ ∂_v p(V_F^-, t) > 0` on `[0, T]`. -/
structure IsWeakSolution {V_min V_F : ℝ} (hV : V_min < V_F) (V_R T a₀ a₁ b : ℝ)
    (u₀ : H1ZeroSpace V_min V_F) (u : ℝ → H1ZeroSpace V_min V_F) : Prop where
  /-- Regularity `u ∈ C^1([0, T]; H¹₀(V_min, V_F))`. -/
  contDiffOn_time : ContDiffOn ℝ 1 u (Icc 0 T)
  /-- Left-sided differentiability of the spatial representative at `V_F` for `t ∈ (0, T]`. -/
  differentiableWithinAt_V_F : ∀ t ∈ Ioc 0 T,
    DifferentiableWithinAt ℝ (h1Eval hV (u t : H1Space V_min V_F)) (Iic V_F) V_F
  /-- Non-divergence of the self-consistent firing-rate denominator on `[0, T]`. -/
  pos_firing_denom : ∀ t ∈ Icc 0 T,
    0 < 1 + a₁ * derivWithin (h1Eval hV (u t : H1Space V_min V_F)) (Iic V_F) V_F
  /-- Variational identity Eq. (2.6) (`variational_2`) for all `t ∈ (0, T]` and `φ ∈ H¹`. -/
  variational_eq : ∀ t ∈ Ioc 0 T, ∀ φ : H1Space V_min V_F,
    variationalForm hV V_R a₀ a₁ b (Icc 0 T) u t φ = 0
  /-- Initial condition `u(0) = u₀`. -/
  init : u 0 = u₀

/-- Weak solution on the half-open time interval `(0, T]` ("weak solution of (2.1) in the time
interval `(0, T]`" in Theorem 1, `weak_formulation.tex:76–78`): `u` is continuous in evaluation
on `[V_min, V_F] × [0, T]`, `C^1` into `H¹₀(V_min, V_F)` on `(0, T]`, has a well-defined
left-sided boundary slope at `V_F` on `(0, T]`, satisfies Eq. (2.6) for all `t ∈ (0, T]` and
`φ ∈ H¹(V_min, V_F)`, and matches the initial profile `p₀` at `t = 0`. -/
structure IsWeakSolutionOnIoc {V_min V_F : ℝ} (hV : V_min < V_F) (V_R T a₀ a₁ b : ℝ)
    (p₀ : ℝ → ℝ) (u : ℝ → H1ZeroSpace V_min V_F) : Prop where
  /-- Regularity `u ∈ C^1((0, T]; H¹₀(V_min, V_F))`. -/
  contDiffOn_time : ContDiffOn ℝ 1 u (Ioc 0 T)
  /-- Continuity of the space-time representative `(v, t) ↦ (u t)(v)` on `[V_min, V_F] × [0, T]`. -/
  continuousOn_eval : ContinuousOn (fun vt : ℝ × ℝ ↦ h1Eval hV (u vt.2 : H1Space V_min V_F) vt.1)
    (Icc V_min V_F ×ˢ Icc 0 T)
  /-- Left-sided differentiability of the spatial representative at `V_F` for `t ∈ (0, T]`. -/
  differentiableWithinAt_V_F : ∀ t ∈ Ioc 0 T,
    DifferentiableWithinAt ℝ (h1Eval hV (u t : H1Space V_min V_F)) (Iic V_F) V_F
  /-- Non-divergence of the self-consistent firing-rate denominator on `(0, T]`. -/
  pos_firing_denom : ∀ t ∈ Ioc 0 T,
    0 < 1 + a₁ * derivWithin (h1Eval hV (u t : H1Space V_min V_F)) (Iic V_F) V_F
  /-- Variational identity Eq. (2.6) (`variational_2`) for all `t ∈ (0, T]` and `φ ∈ H¹`. -/
  variational_eq : ∀ t ∈ Ioc 0 T, ∀ φ : H1Space V_min V_F,
    variationalForm hV V_R a₀ a₁ b (Ioc 0 T) u t φ = 0
  /-- Initial condition `(u 0)(v) = p₀(v)` on `[V_min, V_R) ∪ (V_R, V_F]`. -/
  init : ∀ v ∈ Ico V_min V_R ∪ Ioc V_R V_F, h1Eval hV (u 0 : H1Space V_min V_F) v = p₀ v

end Papers.arxiv_2305_00275

end
