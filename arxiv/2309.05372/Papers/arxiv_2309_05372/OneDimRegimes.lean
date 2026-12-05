module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Ibraguimov, E. Zakirov, I. Indrupskiy,
   D. Anikeev, A. Zhaglova, "Peaceman Well Block Problem For Time-Dependent Flows of
   Compressible Fluid", arXiv:2309.05372v1, https://arxiv.org/abs/2309.05372v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Steady-State, Pseudo-Steady-State, and Boundary-Dominated Regimes

Formalizes Sections 2.2, 2.3, and 2.4 of Ibraguimov, Zakirov, Indrupskiy, Anikeev, and Zhaglova,
*Peaceman Well Block Problem For Time-Dependent Flows of Compressible Fluid* (`arXiv:2309.05372`):
the 1-D linear steady-state (SS), pseudo-steady-state (PSS), and boundary-dominated (BD)
material balance constraints, their analytical boundary-value and initial-boundary-value problems,
well-posedness of the Peaceman well block radius `R_0` in each regime, monotonicity of the PSS
radius in the external boundary `r_e`, and asymptotic convergence `R_0 → Δ / 2` as `r_e → ∞`.

## Main declarations

- **Steady-State (SS) regime**: `IsSteadyState1DConstraint`, `IsSteadyState1DMB`,
  `steadyState1DSol`, `IsWellPosedPeacemanSS1D`, `peaceman_ss_1d_iff` (`R_0 = Δ / 2`).
- **Pseudo-Steady-State (PSS) regime**: `IsPSS1DConstraint`, `IsPSS1DMB`, `pss1DAuxSol`,
  `pss1DPressure`, `pss1DQuadraticEq`, `pss1DGenQuadraticEq`, `peacemanRadiusPSS1D`,
  `peacemanRadiusPSS1D_unique_pos`, `tendsto_peacemanRadiusPSS1D_atTop`,
  `strictAntiOn_peacemanRadiusPSS1D`.
- **Boundary-Dominated (BD) regime**: `IsBD1DConstraint`, `bd1DFirstEigenvalue`,
  `bd1DAnalyticalSol`, `bd1DAnalyticalSol_satisfies_constraints`, `bd1DTranscendentalEq`,
  `bd1DTranscendentalEqScaled`, `bd1D_transcendental_from_mb`,
  `existsUnique_bd1DTranscendentalEq`, `existsUnique_bd1DTranscendentalEqScaled`,
  `tendsto_bd1D_radius_atTop`, `tendsto_bd1D_radius_scaled_atTop`.

## Source correspondence

- `Archive-RUDN-NNP.tex`:
  - Section 2.2 (lines 435–517): `\eqref{SS-contstrain}` (line 442), Definition `\ref{ss-MB-1-D}`
    (line 457), `\eqref{ss-MB-1D}` (line 462), BVP `\eqref{ss-eq}`–`\eqref{ss-well-cond}`
    (lines 476–480), Definition `\ref{peac-ss-defin}` (line 482), `\eqref{MB-an-1D}` (line 489),
    and the SS Peaceman radius characterization `\eqref{R_0-SS}`–`\eqref{ss-R-0-calc}`
    (lines 492–512).
  - Section 2.3 (lines 520–643): Definition `\ref{PSS-const4MB}` (`\eqref{q-s-ind}`,
    `\eqref{p1-p0-s-ind}`, `\eqref{p0(s+tau)-p0(s)-tau}`, lines 525–538), PSS material balance
    (line 541), IBVP/BVP `\eqref{pss-eq-t}`–`\eqref{pss-well-cond}` (lines 551–567), analytical
    solution `\eqref{pss-1-d-sol}`–`\eqref{A-PSS-form}` (lines 571–590), Definition
    `\ref{peac-pss-defin}` (line 594), PSS well-posedness and limit `\eqref{limit-R-pss}`
    (lines 597–634), quadratic equations `\eqref{R0-pss-1-D}`–`\eqref{quad-eq-R-pss}`
    (lines 612–623), and monotonicity in `r_e` (`\label{mon-pss-1-D}`, lines 638–640).
  - Section 2.4 (lines 647–823): Definition `\ref{MB-BDD-constr}` (lines 650–669), IBVP
    `\eqref{BDD-anal-prob}` (lines 677–683), analytical eigenmode `\eqref{bd-sol-0}`–
    `\eqref{lambda-0}` (lines 687–704), Definition `\ref{peac-BDD-well-pos-def}` (line 711),
    transcendental equations `\eqref{r-0-bd-geneic}` (line 718) and `\eqref{1-D MB-t-bd-an-1}`
    (line 752), trigonometric form `\eqref{1-D MB-t-bd-simp}` (line 762), and asymptotic
    convergence `R_0^{bd} → Δ / 2` as `r_e → ∞` (lines 794–819).

## Formalization notes

- In Equation (2.48) (`\eqref{exp-R-pss-chain-1d}`, line 629), the discriminant under the square
  root is printed with `8 * Δ ^ 2` and an extra `+ 2 * Δ ^ 2 / r_e`, whereas the quadratic
  equation (2.47) (`\eqref{quad-eq-R-pss}`, line 623) has positive root
  `-r_e + √(r_e ^ 2 + Δ * r_e + Δ ^ 2)`.
- In Definition 6 (`\ref{MB-BDD-constr}`) item 3 (Equation (2.51), line 665), the left-hand side
  is printed as `p_0(s + τ) / p_0(s)` rather than the difference quotient
  `(p_0(s + τ) - p_0(s)) / (τ * p_0(s))` used in Equation (2.69) (`\eqref{1-D MB-t-bd-an}`,
  line 748).
- In Proposition 1, Equation (2.57) (`\eqref{bd-sol-0}`, line 691), the exponent is written
  `-K * λ_0 * t` instead of `-K * λ_0 ^ 2 * t` as in Equations (2.65)–(2.68)
  (`\eqref{p_0-bd-an}`–`\eqref{q(s)-BD-an}`, lines 740–744).
- In Lemma 1, Equation (2.62) (`\eqref{r-0-bd-geneic}`, line 718), the factor `Δ` on the
  right-hand side of Equation (2.70) (`\eqref{1-D MB-t-bd-an-1}`, line 752) is omitted; both
  equations are formalized below.
- See `README.md#formalization-notes` and `Papers/arxiv_2309_05372/ErrataExamples.lean` for
  compiling witnesses of these discrepancies.
-/

public section

namespace Papers.arxiv_2309_05372

/-! ### Section 2.2: 1-D Linear Steady-State Material Balance -/

/-- Steady-state material balance constraint (`\eqref{SS-contstrain}`, Definition
`\ref{ss-MB-1-D}`): `ϕ * C_p * (V_0 / V) * ((p_0(s + τ) - p_0(s)) / τ) = 0` for all `s` and
`τ ≠ 0`. -/
def IsSteadyState1DConstraint (ϕ C_p V_0 V : ℝ) (p_0 : ℝ → ℝ) : Prop :=
  ∀ s τ : ℝ, τ ≠ 0 → ϕ * C_p * (V_0 / V) * ((p_0 (s + τ) - p_0 s) / τ) = 0

/-- When porosity `ϕ`, compressibility `C_p`, block volume `V_0`, and domain volume `V` are
all nonzero, `IsSteadyState1DConstraint` holds if and only if `p_0` is independent of `s`. -/
theorem steadyState1DConstraint_iff {ϕ C_p V_0 V : ℝ}
    (hϕ : ϕ ≠ 0) (hCp : C_p ≠ 0) (hV0 : V_0 ≠ 0) (hV : V ≠ 0) (p_0 : ℝ → ℝ) :
    IsSteadyState1DConstraint ϕ C_p V_0 V p_0 ↔ ∀ s : ℝ, p_0 s = p_0 0 := by
  have hfac : ϕ * C_p * (V_0 / V) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hϕ hCp) (div_ne_zero hV0 hV)
  constructor
  · intro hss s
    by_cases hs : s = 0
    · simp [hs]
    · have h0 := hss 0 s hs
      rw [zero_add] at h0
      have hdiv : (p_0 s - p_0 0) / s = 0 := (mul_eq_zero.mp h0).resolve_left hfac
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hs)
  · intro hconst s τ _
    rw [hconst (s + τ), hconst s, sub_self, zero_div, mul_zero]

/-- Symmetrical, isotropic 1-D steady-state algebraic material balance equation
(`\eqref{ss-MB-1D}`): `2 * K * (p_0 - p_1) = q * Δ`. -/
def IsSteadyState1DMB (K p_0 p_1 q Δ : ℝ) : Prop :=
  2 * K * (p_0 - p_1) = q * Δ

/-- Reduction of the time-dependent 1-D material balance (`\eqref{1-D MB-t}`) to the
steady-state 1-D material balance (`\eqref{ss-MB-1D}`) when `p_0(s) = p_0_const`,
`p_1(s) = p_1_const`, and `q(s) = -q_const` (sign convention with influx `q_const` at `x = 0`). -/
theorem timeDependent1D_reduce_steadyState1D
    {K C0 Δ τ p_0_const p_1_const q_const : ℝ} {p_0 p_1 q : ℝ → ℝ}
    (hmb : ∀ s : ℝ, 2 * K * (p_0 s - p_1 s) =
      -q s * Δ + C0 * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2)
    (hp0 : ∀ s : ℝ, p_0 s = p_0_const)
    (hp1 : ∀ s : ℝ, p_1 s = p_1_const)
    (hq : ∀ s : ℝ, q s = -q_const) :
    IsSteadyState1DMB K p_0_const p_1_const q_const Δ := by
  have h0 := hmb 0
  rw [hp0 (0 + τ), hp0 0, hp1 0, hq 0] at h0
  simpa [IsSteadyState1DMB] using h0

/-- Analytical 1-D steady-state pressure solution (`\eqref{ss-eq}`–`\eqref{ss-well-cond}`):
`p_an(x) = -(q / K) * x + (p_e + (q / K) * r_e)`. -/
noncomputable def steadyState1DSol (K q p_e r_e x : ℝ) : ℝ :=
  -(q / K) * x + (p_e + (q / K) * r_e)

@[simp]
theorem steadyState1DSol_apply (K q p_e r_e x : ℝ) :
    steadyState1DSol K q p_e r_e x = -(q / K) * x + (p_e + (q / K) * r_e) := by
  unfold steadyState1DSol
  rfl

/-- Unapplied function identity for `steadyState1DSol`. -/
theorem steadyState1DSol_def (K q p_e r_e : ℝ) :
    steadyState1DSol K q p_e r_e = fun x ↦ -(q / K) * x + (p_e + (q / K) * r_e) := by
  funext x
  exact steadyState1DSol_apply K q p_e r_e x

/-- `HasDerivAt` for `steadyState1DSol K q p_e r_e` at any `x : ℝ`. -/
theorem hasDerivAt_steadyState1DSol (K q p_e r_e x : ℝ) :
    HasDerivAt (steadyState1DSol K q p_e r_e) (-(q / K)) x := by
  simpa [steadyState1DSol_def] using
    ((hasDerivAt_id x).const_mul (-(q / K))).add_const (p_e + (q / K) * r_e)

/-- First spatial derivative of `steadyState1DSol K q p_e r_e`. -/
theorem deriv_steadyState1DSol (K q p_e r_e x : ℝ) :
    deriv (steadyState1DSol K q p_e r_e) x = -(q / K) :=
  (hasDerivAt_steadyState1DSol K q p_e r_e x).deriv

/-- `steadyState1DSol` satisfies the 1-D steady-state differential equation `\eqref{ss-eq}`:
`(d/dx)(K * dp_an/dx) = 0`. -/
theorem steadyState1DSol_ode (K q p_e r_e x : ℝ) :
    deriv (fun y ↦ K * deriv (steadyState1DSol K q p_e r_e) y) x = 0 := by
  have hfn : (fun y ↦ K * deriv (steadyState1DSol K q p_e r_e) y) = fun _ ↦ K * -(q / K) := by
    funext y
    rw [deriv_steadyState1DSol]
  rw [hfn, deriv_const]

/-- `steadyState1DSol` satisfies the external Dirichlet boundary condition `\eqref{ss-bc-ext}`:
`p_an(r_e) = p_e`. -/
theorem steadyState1DSol_bc_ext (K q p_e r_e : ℝ) :
    steadyState1DSol K q p_e r_e r_e = p_e := by
  simp only [steadyState1DSol_apply]
  ring

/-- `steadyState1DSol` satisfies the inner gallery flux boundary condition `\eqref{ss-well-cond}`:
`-K * (dp_an/dx)(0) = q` for `K ≠ 0`. -/
theorem steadyState1DSol_bc_well {K : ℝ} (hK : K ≠ 0) (q p_e r_e : ℝ) :
    -K * deriv (steadyState1DSol K q p_e r_e) 0 = q := by
  rw [deriv_steadyState1DSol]
  field_simp [hK]

/-- Well-posedness predicate for the 1-D steady-state Peaceman well block problem
(Definition `\ref{peac-ss-defin}`, `\eqref{MB-an-1D}`):
`-2 * K * (p_an(Δ) - p_an(R_0)) = q * Δ`. -/
def IsWellPosedPeacemanSS1D (K q p_e r_e Δ R_0 : ℝ) : Prop :=
  -2 * K * (steadyState1DSol K q p_e r_e Δ - steadyState1DSol K q p_e r_e R_0) = q * Δ

/-- Equivalence between `IsWellPosedPeacemanSS1D` and `IsSteadyState1DMB` evaluated at
`p_0 = p_an(R_0)` and `p_1 = p_an(Δ)`. -/
theorem wellPosedPeacemanSS1D_iff_mb (K q p_e r_e Δ R_0 : ℝ) :
    IsWellPosedPeacemanSS1D K q p_e r_e Δ R_0 ↔
      IsSteadyState1DMB K (steadyState1DSol K q p_e r_e R_0)
        (steadyState1DSol K q p_e r_e Δ) q Δ := by
  unfold IsWellPosedPeacemanSS1D IsSteadyState1DMB
  constructor <;> intro h <;> linarith

/-- Characterization of the 1-D steady-state Peaceman well block radius (`\eqref{R_0-SS}`,
`\eqref{ss-R-0-calc}`): for `K ≠ 0` and `q ≠ 0`, `IsWellPosedPeacemanSS1D K q p_e r_e Δ R_0`
holds if and only if `R_0 = Δ / 2`. -/
theorem peaceman_ss_1d_iff {K q : ℝ} (hK : K ≠ 0) (hq : q ≠ 0) (p_e r_e Δ R_0 : ℝ) :
    IsWellPosedPeacemanSS1D K q p_e r_e Δ R_0 ↔ R_0 = Δ / 2 := by
  unfold IsWellPosedPeacemanSS1D
  simp only [steadyState1DSol_apply]
  have hsimp : -2 * K * (-(q / K) * Δ + (p_e + q / K * r_e) -
      (-(q / K) * R_0 + (p_e + q / K * r_e))) = q * (2 * (Δ - R_0)) := by
    field_simp [hK]
    ring
  rw [hsimp]
  constructor
  · intro h
    have h1 : q * (2 * (Δ - R_0) - Δ) = 0 := by linarith
    have h2 : 2 * (Δ - R_0) - Δ = 0 := (mul_eq_zero.mp h1).resolve_left hq
    linarith
  · intro hR
    rw [hR]
    ring

/-- Existence and uniqueness of the 1-D steady-state Peaceman well block radius `R_0 = Δ / 2`. -/
theorem existsUnique_peaceman_ss_1d {K q : ℝ} (hK : K ≠ 0) (hq : q ≠ 0) (p_e r_e Δ : ℝ) :
    ∃! R_0 : ℝ, IsWellPosedPeacemanSS1D K q p_e r_e Δ R_0 := by
  refine ⟨Δ / 2, (peaceman_ss_1d_iff hK hq p_e r_e Δ (Δ / 2)).mpr rfl, ?_⟩
  intro R_0 hR
  exact (peaceman_ss_1d_iff hK hq p_e r_e Δ R_0).mp hR

/-! ### Section 2.3: 1-D Linear Pseudo-Steady-State (PSS) Material Balance -/

/-- Pseudo-steady-state (PSS) constraints for the 1-D algebraic material balance
(Definition `\ref{PSS-const4MB}`, `\eqref{q-s-ind}`–`\eqref{p0(s+tau)-p0(s)-tau}`):
`q(s) = q_const` is independent of `s`, `p_0(s + τ) - p_0(s) = q_const * C_0 * τ` with `C_0`
independent of `s`, and `p_1(s) - p_0(s)` is independent of `s`. -/
def IsPSS1DConstraint (p_0 p_1 q : ℝ → ℝ) (q_const C_0 : ℝ) : Prop :=
  (∀ s : ℝ, q s = q_const) ∧
  (∀ s τ : ℝ, p_0 (s + τ) - p_0 s = q_const * C_0 * τ) ∧
  (∀ s : ℝ, p_1 s - p_0 s = p_1 0 - p_0 0)

/-- Derivation of `s`-independence of `p_1(s) - p_0(s)` (`\eqref{p0(s+tau)-p0(s)-tau}`) from
the 1-D time-dependent material balance (`\eqref{1-D MB-t}`) when `q(s) = q_const` and
`p_0(s + τ) - p_0(s) = q_const * C_0 * τ` with `K ≠ 0` and `τ ≠ 0`. -/
theorem pss1DConstraint_diff_s_indep
    {K C_mb Δ τ q_const C_0 : ℝ} {p_0 p_1 q : ℝ → ℝ}
    (hK : K ≠ 0) (hτ : τ ≠ 0)
    (hmb : ∀ s : ℝ, 2 * K * (p_0 s - p_1 s) =
      -q s * Δ + C_mb * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2)
    (hq : ∀ s : ℝ, q s = q_const)
    (hp0 : ∀ s : ℝ, p_0 (s + τ) - p_0 s = q_const * C_0 * τ) :
    ∀ s : ℝ, p_1 s - p_0 s = p_1 0 - p_0 0 := by
  have heval : ∀ s : ℝ,
      2 * K * (p_0 s - p_1 s) = -q_const * Δ + C_mb * (q_const * C_0) * Δ ^ 2 := by
    intro s
    have hs := hmb s
    rw [hq s, hp0 s, mul_div_cancel_right₀ _ hτ] at hs
    exact hs
  intro s
  have h1 := heval s
  have h2 := heval 0
  have h3 : (2 * K) * ((p_1 s - p_0 s) - (p_1 0 - p_0 0)) = 0 := by linarith
  have h2K : 2 * K ≠ 0 := mul_ne_zero two_ne_zero hK
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h2K)

/-- Linear 1-D pseudo-steady-state material balance equation (line 541):
`2 * K * (p_1 - p_0) = q * Δ * (1 - C_1 * Δ)`. -/
def IsPSS1DMB (K p_0 p_1 q Δ C_1 : ℝ) : Prop :=
  2 * K * (p_1 - p_0) = q * Δ * (1 - C_1 * Δ)

/-- Reduction of the time-dependent 1-D material balance (`\eqref{1-D MB-t}`) under
`IsPSS1DConstraint` with `τ ≠ 0` and `C_1 = C_mb * C_0` to `IsPSS1DMB` (evaluated at `s = 0`). -/
theorem timeDependent1D_reduce_pss1D
    {K C_mb Δ τ q_const C_0 : ℝ} {p_0 p_1 q : ℝ → ℝ}
    (hτ : τ ≠ 0)
    (hmb : ∀ s : ℝ, 2 * K * (p_0 s - p_1 s) =
      -q s * Δ + C_mb * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2)
    (hpss : IsPSS1DConstraint p_0 p_1 q q_const C_0) :
    IsPSS1DMB K (p_0 0) (p_1 0) q_const Δ (C_mb * C_0) := by
  rcases hpss with ⟨hq, hp0, _⟩
  have h0 := hmb 0
  rw [hq 0, hp0 0 τ, mul_div_cancel_right₀ _ hτ] at h0
  unfold IsPSS1DMB
  calc
    2 * K * (p_1 0 - p_0 0) = -(2 * K * (p_0 0 - p_1 0)) := by ring
    _ = -(-q_const * Δ + C_mb * (q_const * C_0) * Δ ^ 2) := by rw [h0]
    _ = q_const * Δ * (1 - C_mb * C_0 * Δ) := by ring

/-- Auxiliary spatial profile `w(x) = -(q / (2 * K * r_e)) * x ^ 2 + (q / K) * x` for the 1-D
pseudo-steady-state boundary-value problem (`\eqref{p_an}`–`\eqref{A-PSS-form}`). -/
noncomputable def pss1DAuxSol (K q r_e x : ℝ) : ℝ :=
  -(q / (2 * K * r_e)) * x ^ 2 + (q / K) * x

@[simp]
theorem pss1DAuxSol_apply (K q r_e x : ℝ) :
    pss1DAuxSol K q r_e x = -(q / (2 * K * r_e)) * x ^ 2 + (q / K) * x := by
  unfold pss1DAuxSol
  rfl

/-- Unapplied function identity for `pss1DAuxSol`. -/
theorem pss1DAuxSol_def (K q r_e : ℝ) :
    pss1DAuxSol K q r_e = fun x ↦ -(q / (2 * K * r_e)) * x ^ 2 + (q / K) * x := by
  funext x
  exact pss1DAuxSol_apply K q r_e x

/-- `HasDerivAt` for `pss1DAuxSol K q r_e` at `x : ℝ`. -/
theorem hasDerivAt_pss1DAuxSol (K q r_e x : ℝ) :
    HasDerivAt (pss1DAuxSol K q r_e) (-(q / (2 * K * r_e)) * (2 * x) + q / K) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    have hmul := (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
    convert hmul using 1
    · funext y; dsimp; ring
    · dsimp; ring
  have h1 : HasDerivAt (fun y : ℝ ↦ -(q / (2 * K * r_e)) * y ^ 2)
      (-(q / (2 * K * r_e)) * (2 * x)) x :=
    hsq.const_mul (-(q / (2 * K * r_e)))
  have h2 : HasDerivAt (fun y : ℝ ↦ (q / K) * y) (q / K) x := by
    simpa using (hasDerivAt_id x).const_mul (q / K)
  rw [pss1DAuxSol_def]
  exact h1.fun_add h2

/-- First spatial derivative of `pss1DAuxSol K q r_e`. -/
theorem deriv_pss1DAuxSol (K q r_e x : ℝ) :
    deriv (pss1DAuxSol K q r_e) x = -(q / (2 * K * r_e)) * (2 * x) + q / K :=
  (hasDerivAt_pss1DAuxSol K q r_e x).deriv

/-- `pss1DAuxSol` satisfies the 1-D PSS spatial ODE `(d/dx)(K * dw/dx) = -q / r_e`
(`\eqref{pss-eq}`) for `K ≠ 0` and `r_e ≠ 0`. -/
theorem pss1DAuxSol_ode {K r_e : ℝ} (hK : K ≠ 0) (hr : r_e ≠ 0) (q x : ℝ) :
    deriv (fun y ↦ K * deriv (pss1DAuxSol K q r_e) y) x = -q / r_e := by
  have hfn : (fun y ↦ K * deriv (pss1DAuxSol K q r_e) y) =
      fun y ↦ (-q / r_e) * y + q := by
    funext y
    rw [deriv_pss1DAuxSol]
    field_simp [hK, hr]
  rw [hfn]
  simp

/-- `pss1DAuxSol` vanishes at the well `x = 0` (Remark at line 592). -/
theorem pss1DAuxSol_bc_zero (K q r_e : ℝ) :
    pss1DAuxSol K q r_e 0 = 0 := by
  simp

/-- `pss1DAuxSol` satisfies the no-flow Neumann boundary condition `K * (dw/dx)(r_e) = 0` at
`x = r_e` (`\eqref{pss-bc-ext}`) for `K ≠ 0` and `r_e ≠ 0`. -/
theorem pss1DAuxSol_bc_ext {K r_e : ℝ} (hK : K ≠ 0) (hr : r_e ≠ 0) (q : ℝ) :
    K * deriv (pss1DAuxSol K q r_e) r_e = 0 := by
  rw [deriv_pss1DAuxSol]
  field_simp [hK, hr]
  ring

/-- `pss1DAuxSol` satisfies the inner flux condition `K * (dw/dx)(0) = q` at `x = 0`
(`\eqref{pss-well-cond}`) for `K ≠ 0`. -/
theorem pss1DAuxSol_bc_well {K : ℝ} (hK : K ≠ 0) (q r_e : ℝ) :
    K * deriv (pss1DAuxSol K q r_e) 0 = q := by
  rw [deriv_pss1DAuxSol]
  field_simp [hK]
  ring

/-- Analytical 1-D pseudo-steady-state pressure `p_pss(x, t) = w(x) - (q / r_e) * t`
(`\eqref{pss-1-d-sol}`). -/
noncomputable def pss1DPressure (K q r_e x t : ℝ) : ℝ :=
  pss1DAuxSol K q r_e x - (q / r_e) * t

@[simp]
theorem pss1DPressure_apply (K q r_e x t : ℝ) :
    pss1DPressure K q r_e x t = pss1DAuxSol K q r_e x - (q / r_e) * t := by
  unfold pss1DPressure
  rfl

/-- `pss1DPressure` solves the 1-D diffusion equation `K * ∂²p/∂x² = ∂p/∂t`
(`\eqref{pss-eq-t}`) for `K ≠ 0` and `r_e ≠ 0`. -/
theorem pss1DPressure_pde {K r_e : ℝ} (hK : K ≠ 0) (hr : r_e ≠ 0) (q x t : ℝ) :
    K * deriv (deriv (fun y ↦ pss1DPressure K q r_e y t)) x =
      deriv (pss1DPressure K q r_e x) t := by
  have hx : deriv (fun y ↦ pss1DPressure K q r_e y t) = deriv (pss1DAuxSol K q r_e) := by
    funext y
    simp only [pss1DPressure_apply]
    rw [((hasDerivAt_pss1DAuxSol K q r_e y).sub_const ((q / r_e) * t)).deriv,
      ← deriv_pss1DAuxSol]
  have hxx : K * deriv (deriv (fun y ↦ pss1DPressure K q r_e y t)) x =
      deriv (fun y ↦ K * deriv (pss1DAuxSol K q r_e) y) x := by
    rw [hx]
    have hdiff : DifferentiableAt ℝ (deriv (pss1DAuxSol K q r_e)) x := by
      have hfn : deriv (pss1DAuxSol K q r_e) =
          fun y ↦ -(q / (2 * K * r_e)) * (2 * y) + q / K := by
        funext y
        exact deriv_pss1DAuxSol K q r_e y
      rw [hfn]
      fun_prop
    exact (deriv_const_mul K hdiff).symm
  have ht : deriv (pss1DPressure K q r_e x) t = -q / r_e := by
    have hd : HasDerivAt (fun s ↦ pss1DAuxSol K q r_e x - (q / r_e) * s)
        (0 - (q / r_e) * 1) t :=
      (hasDerivAt_const t (pss1DAuxSol K q r_e x)).sub ((hasDerivAt_id t).const_mul (q / r_e))
    have hfn : pss1DPressure K q r_e x =
        fun s ↦ pss1DAuxSol K q r_e x - (q / r_e) * s := by
      funext s
      exact pss1DPressure_apply K q r_e x s
    rw [hfn, hd.deriv]
    simp [neg_div]
  rw [hxx, pss1DAuxSol_ode hK hr q x, ht]

/-- `pss1DPressure` satisfies the external no-flow condition `K * ∂p/∂x|_{x=r_e} = 0`
(`\eqref{pss-bc-ext-t}`) for `K ≠ 0` and `r_e ≠ 0`. -/
theorem pss1DPressure_bc_ext {K r_e : ℝ} (hK : K ≠ 0) (hr : r_e ≠ 0) (q t : ℝ) :
    K * deriv (fun y ↦ pss1DPressure K q r_e y t) r_e = 0 := by
  have hx : deriv (fun y ↦ pss1DPressure K q r_e y t) r_e = deriv (pss1DAuxSol K q r_e) r_e := by
    simp only [pss1DPressure_apply]
    rw [((hasDerivAt_pss1DAuxSol K q r_e r_e).sub_const ((q / r_e) * t)).deriv,
      ← deriv_pss1DAuxSol]
  rw [hx, pss1DAuxSol_bc_ext hK hr q]

/-- `pss1DPressure` satisfies the initial condition `p_pss(x, 0) = w(x)` (`\eqref{pss-IC}`). -/
theorem pss1DPressure_ic (K q r_e x : ℝ) :
    pss1DPressure K q r_e x 0 = pss1DAuxSol K q r_e x := by
  simp

/-- `pss1DPressure` evaluated at `R_0` and `Δ` satisfies `IsPSS1DConstraint` with constant
rate `q` and decline coefficient `C_0 = -1 / r_e` (`r_e ≠ 0`). -/
theorem pss1DPressure_satisfies_constraints {r_e : ℝ} (hr : r_e ≠ 0) (K q Δ R_0 : ℝ) :
    IsPSS1DConstraint (fun s ↦ pss1DPressure K q r_e R_0 s)
      (fun s ↦ pss1DPressure K q r_e Δ s) (fun _ ↦ q) q (-1 / r_e) := by
  refine ⟨fun _ ↦ rfl, ?_, ?_⟩
  · intro s τ
    simp only [pss1DPressure_apply]
    field_simp [hr]
    ring
  · intro s
    simp only [pss1DPressure_apply]
    ring

/-- Quadratic equation determining the 1-D pseudo-steady-state Peaceman well block radius
`R` when `C_3 = 0` (`\eqref{quad-eq-R-pss}`):
`R ^ 2 + 2 * r_e * R - (r_e * Δ + Δ ^ 2) = 0`. -/
def pss1DQuadraticEq (Δ r_e R : ℝ) : Prop :=
  R ^ 2 + 2 * r_e * R - (r_e * Δ + Δ ^ 2) = 0

@[simp]
theorem pss1DQuadraticEq_iff (Δ r_e R : ℝ) :
    pss1DQuadraticEq Δ r_e R ↔ R ^ 2 + 2 * r_e * R - (r_e * Δ + Δ ^ 2) = 0 := by
  unfold pss1DQuadraticEq
  rfl

theorem pss1DQuadraticEq_def :
    pss1DQuadraticEq = fun Δ r_e R ↦ R ^ 2 + 2 * r_e * R - (r_e * Δ + Δ ^ 2) = 0 := by
  funext Δ r_e R
  unfold pss1DQuadraticEq
  rfl

/-- Generalized 1-D pseudo-steady-state Peaceman quadratic equation with compressibility
parameter `C_3` (`\eqref{R0-pss-1-D-expl}`):
`R ^ 2 + 2 * r_e * R - ((1 + C_3) * Δ ^ 2 + r_e * Δ) = 0`. -/
def pss1DGenQuadraticEq (C_3 Δ r_e R : ℝ) : Prop :=
  R ^ 2 + 2 * r_e * R - ((1 + C_3) * Δ ^ 2 + r_e * Δ) = 0

/-- Equivalence between the expanded 1-D PSS balance relation `\eqref{R0-pss-1-D}` and the
generalized quadratic equation `\eqref{R0-pss-1-D-expl}` for `r_e ≠ 0`. -/
theorem pss1D_balance_iff_genQuadraticEq {r_e : ℝ} (hr : r_e ≠ 0) (C_3 Δ R : ℝ) :
    Δ ^ 2 / (2 * r_e) + Δ - R ^ 2 / (2 * r_e) - R = Δ / 2 - C_3 * Δ ^ 2 / (2 * r_e) ↔
      pss1DGenQuadraticEq C_3 Δ r_e R := by
  unfold pss1DGenQuadraticEq
  constructor
  · intro h
    have hmul : (2 * r_e) * (Δ ^ 2 / (2 * r_e) + Δ - R ^ 2 / (2 * r_e) - R) =
        (2 * r_e) * (Δ / 2 - C_3 * Δ ^ 2 / (2 * r_e)) := congrArg ((2 * r_e) * ·) h
    have hlhs : (2 * r_e) * (Δ ^ 2 / (2 * r_e) + Δ - R ^ 2 / (2 * r_e) - R) =
        Δ ^ 2 + 2 * r_e * Δ - R ^ 2 - 2 * r_e * R := by
      field_simp [hr]
    have hrhs : (2 * r_e) * (Δ / 2 - C_3 * Δ ^ 2 / (2 * r_e)) =
        r_e * Δ - C_3 * Δ ^ 2 := by
      field_simp [hr]
    linarith
  · intro h
    have h2r : 2 * r_e ≠ 0 := mul_ne_zero two_ne_zero hr
    have hmul : (2 * r_e) * (Δ ^ 2 / (2 * r_e) + Δ - R ^ 2 / (2 * r_e) - R) =
        (2 * r_e) * (Δ / 2 - C_3 * Δ ^ 2 / (2 * r_e)) := by
      have hlhs : (2 * r_e) * (Δ ^ 2 / (2 * r_e) + Δ - R ^ 2 / (2 * r_e) - R) =
          Δ ^ 2 + 2 * r_e * Δ - R ^ 2 - 2 * r_e * R := by
        field_simp [hr]
      have hrhs : (2 * r_e) * (Δ / 2 - C_3 * Δ ^ 2 / (2 * r_e)) =
          r_e * Δ - C_3 * Δ ^ 2 := by
        field_simp [hr]
      linarith
    exact mul_left_cancel₀ h2r hmul

/-- Positive branch of the 1-D pseudo-steady-state Peaceman well block radius
`R_0^{pss}(Δ, r_e) = -r_e + √(r_e ^ 2 + Δ * r_e + Δ ^ 2)` (`\eqref{exp-R-pss-chain-1d}`). -/
noncomputable def peacemanRadiusPSS1D (Δ r_e : ℝ) : ℝ :=
  -r_e + Real.sqrt (r_e ^ 2 + Δ * r_e + Δ ^ 2)

@[simp]
theorem peacemanRadiusPSS1D_apply (Δ r_e : ℝ) :
    peacemanRadiusPSS1D Δ r_e = -r_e + Real.sqrt (r_e ^ 2 + Δ * r_e + Δ ^ 2) := by
  unfold peacemanRadiusPSS1D
  rfl

/-- Unapplied function identity for `peacemanRadiusPSS1D Δ`. -/
theorem peacemanRadiusPSS1D_def (Δ : ℝ) :
    peacemanRadiusPSS1D Δ = fun r_e ↦ -r_e + Real.sqrt (r_e ^ 2 + Δ * r_e + Δ ^ 2) := by
  funext r_e
  exact peacemanRadiusPSS1D_apply Δ r_e

/-- Positivity of `peacemanRadiusPSS1D Δ r_e` for `0 < Δ` and `0 < r_e`. -/
theorem peacemanRadiusPSS1D_pos {Δ r_e : ℝ} (hΔ : 0 < Δ) (hr : 0 < r_e) :
    0 < peacemanRadiusPSS1D Δ r_e := by
  simp only [peacemanRadiusPSS1D_apply]
  have hlt : r_e ^ 2 < r_e ^ 2 + Δ * r_e + Δ ^ 2 := by nlinarith
  have hsqrt : r_e < Real.sqrt (r_e ^ 2 + Δ * r_e + Δ ^ 2) := by
    calc
      r_e = Real.sqrt (r_e ^ 2) := (Real.sqrt_sq hr.le).symm
      _ < Real.sqrt (r_e ^ 2 + Δ * r_e + Δ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg r_e) hlt
  linarith

/-- Upper bound `peacemanRadiusPSS1D Δ r_e < Δ` for `0 < Δ` and `0 < r_e`. -/
theorem peacemanRadiusPSS1D_lt {Δ r_e : ℝ} (hΔ : 0 < Δ) (hr : 0 < r_e) :
    peacemanRadiusPSS1D Δ r_e < Δ := by
  simp only [peacemanRadiusPSS1D_apply]
  have hlt : r_e ^ 2 + Δ * r_e + Δ ^ 2 < (r_e + Δ) ^ 2 := by nlinarith
  have hsum : 0 ≤ r_e + Δ := by linarith
  have hsqrt : Real.sqrt (r_e ^ 2 + Δ * r_e + Δ ^ 2) < r_e + Δ := by
    calc
      Real.sqrt (r_e ^ 2 + Δ * r_e + Δ ^ 2) < Real.sqrt ((r_e + Δ) ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith) hlt
      _ = r_e + Δ := Real.sqrt_sq hsum
  linarith

/-- `peacemanRadiusPSS1D Δ r_e` solves `pss1DQuadraticEq Δ r_e` for `0 ≤ Δ` and `0 ≤ r_e`. -/
theorem peacemanRadiusPSS1D_solves_quadratic {Δ r_e : ℝ} (hΔ : 0 ≤ Δ) (hr : 0 ≤ r_e) :
    pss1DQuadraticEq Δ r_e (peacemanRadiusPSS1D Δ r_e) := by
  unfold pss1DQuadraticEq
  simp only [peacemanRadiusPSS1D_apply]
  have hnonneg : 0 ≤ r_e ^ 2 + Δ * r_e + Δ ^ 2 := by nlinarith
  have hsq : Real.sqrt (r_e ^ 2 + Δ * r_e + Δ ^ 2) ^ 2 = r_e ^ 2 + Δ * r_e + Δ ^ 2 :=
    Real.sq_sqrt hnonneg
  nlinarith

/-- Uniqueness of the positive root of `pss1DQuadraticEq Δ r_e` for `0 < Δ` and `0 < r_e`. -/
theorem peacemanRadiusPSS1D_unique_pos {Δ r_e R : ℝ} (hΔ : 0 < Δ) (hr : 0 < r_e) (hR : 0 < R) :
    pss1DQuadraticEq Δ r_e R ↔ R = peacemanRadiusPSS1D Δ r_e := by
  constructor
  · intro hquad
    have hsol := peacemanRadiusPSS1D_solves_quadratic hΔ.le hr.le
    unfold pss1DQuadraticEq at hquad hsol
    have hpos_r : 0 < peacemanRadiusPSS1D Δ r_e := peacemanRadiusPSS1D_pos hΔ hr
    have hdiff :
        (R - peacemanRadiusPSS1D Δ r_e) * (R + peacemanRadiusPSS1D Δ r_e + 2 * r_e) = 0 := by
      linarith
    have hsum_pos : 0 < R + peacemanRadiusPSS1D Δ r_e + 2 * r_e := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum_pos.ne')
  · intro heq
    rw [heq]
    exact peacemanRadiusPSS1D_solves_quadratic hΔ.le hr.le

/-- Rationalized form of `peacemanRadiusPSS1D Δ r_e` for `0 < r_e` and `0 ≤ Δ`, separating
the leading steady-state term from `O(Δ / r_e)` corrections (`\eqref{exp-R-pss-chain-1d}`). -/
theorem peacemanRadiusPSS1D_rationalized {Δ r_e : ℝ} (hr : 0 < r_e) (hΔ : 0 ≤ Δ) :
    peacemanRadiusPSS1D Δ r_e =
      (Δ + Δ ^ 2 / r_e) / (1 + Real.sqrt (1 + Δ / r_e + Δ ^ 2 / r_e ^ 2)) := by
  simp only [peacemanRadiusPSS1D_apply]
  have h1 : 0 ≤ 1 + Δ / r_e + Δ ^ 2 / r_e ^ 2 := by positivity
  have h2 : r_e ^ 2 + Δ * r_e + Δ ^ 2 = r_e ^ 2 * (1 + Δ / r_e + Δ ^ 2 / r_e ^ 2) := by
    field_simp [hr.ne']
  have hsqrt : Real.sqrt (r_e ^ 2 + Δ * r_e + Δ ^ 2) =
      r_e * Real.sqrt (1 + Δ / r_e + Δ ^ 2 / r_e ^ 2) := by
    rw [h2, Real.sqrt_mul (sq_nonneg r_e), Real.sqrt_sq hr.le]
  rw [hsqrt]
  set u := Real.sqrt (1 + Δ / r_e + Δ ^ 2 / r_e ^ 2)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 1 + Δ / r_e + Δ ^ 2 / r_e ^ 2 := Real.sq_sqrt h1
  have hden : 1 + u ≠ 0 := by linarith
  rw [eq_div_iff hden]
  calc
    (-r_e + r_e * u) * (1 + u) = r_e * (u ^ 2 - 1) := by ring
    _ = r_e * (Δ / r_e + Δ ^ 2 / r_e ^ 2) := by rw [hu_sq]; ring
    _ = Δ + Δ ^ 2 / r_e := by field_simp [hr.ne']

/-- Asymptotic convergence of the 1-D pseudo-steady-state Peaceman radius to the steady-state
radius `Δ / 2` as `r_e → +∞` (`\eqref{limit-R-pss}`). -/
theorem tendsto_peacemanRadiusPSS1D_atTop {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Filter.Tendsto (peacemanRadiusPSS1D Δ) Filter.atTop (nhds (Δ / 2)) := by
  have h1 : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) Filter.atTop (nhds (1 : ℝ)) := tendsto_const_nhds
  have hΔt : Filter.Tendsto (fun _ : ℝ ↦ Δ) Filter.atTop (nhds Δ) := tendsto_const_nhds
  have hnum : Filter.Tendsto (fun r_e : ℝ ↦ Δ + Δ ^ 2 / r_e) Filter.atTop (nhds Δ) := by
    simpa using hΔt.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  have hrad : Filter.Tendsto (fun r_e : ℝ ↦ (1 : ℝ) + Δ / r_e + Δ ^ 2 / r_e ^ 2)
      Filter.atTop (nhds (1 : ℝ)) := by
    have hinv1 : Filter.Tendsto (fun r_e : ℝ ↦ Δ / r_e) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hsq : Filter.Tendsto (fun r_e : ℝ ↦ r_e ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
    have hinv2 : Filter.Tendsto (fun r_e : ℝ ↦ Δ ^ 2 / r_e ^ 2) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop hsq
    have hsum1 : Filter.Tendsto (fun r_e : ℝ ↦ (1 : ℝ) + Δ / r_e)
        Filter.atTop (nhds ((1 : ℝ) + 0)) := h1.add hinv1
    have hsum2 : Filter.Tendsto (fun r_e : ℝ ↦ (1 : ℝ) + Δ / r_e + Δ ^ 2 / r_e ^ 2)
        Filter.atTop (nhds ((1 : ℝ) + 0 + 0)) := hsum1.add hinv2
    norm_num at hsum2
    exact hsum2
  have hden : Filter.Tendsto
      (fun r_e : ℝ ↦ (1 : ℝ) + Real.sqrt ((1 : ℝ) + Δ / r_e + Δ ^ 2 / r_e ^ 2))
      Filter.atTop (nhds (2 : ℝ)) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hrad
    rw [Real.sqrt_one] at hsqrt
    have hsum := h1.add hsqrt
    norm_num at hsum
    exact hsum
  have hquot : Filter.Tendsto
      (fun r_e : ℝ ↦ (Δ + Δ ^ 2 / r_e) / (1 + Real.sqrt (1 + Δ / r_e + Δ ^ 2 / r_e ^ 2)))
      Filter.atTop (nhds (Δ / 2)) :=
    hnum.div hden two_ne_zero
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r_e hr
  exact (peacemanRadiusPSS1D_rationalized hr hΔ).symm

/-- Strict monotonicity (decreasing) of `peacemanRadiusPSS1D Δ` with respect to the external
domain size `r_e ∈ (0, ∞)` for any fixed `Δ > 0` (`\label{mon-pss-1-D}`). -/
theorem strictAntiOn_peacemanRadiusPSS1D {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictAntiOn (peacemanRadiusPSS1D Δ) (Set.Ioi 0) := by
  intro r_1 hr1 r_2 hr2 hlt
  have h1 : 0 < r_1 := hr1
  have h2 : 0 < r_2 := hr2
  simp only [peacemanRadiusPSS1D_apply]
  set s1 := Real.sqrt (r_1 ^ 2 + Δ * r_1 + Δ ^ 2)
  set s2 := Real.sqrt (r_2 ^ 2 + Δ * r_2 + Δ ^ 2)
  have hnonneg1 : 0 ≤ r_1 ^ 2 + Δ * r_1 + Δ ^ 2 := by nlinarith
  have hnonneg2 : 0 ≤ r_2 ^ 2 + Δ * r_2 + Δ ^ 2 := by nlinarith
  have hs1_sq : s1 ^ 2 = r_1 ^ 2 + Δ * r_1 + Δ ^ 2 := Real.sq_sqrt hnonneg1
  have hs2_sq : s2 ^ 2 = r_2 ^ 2 + Δ * r_2 + Δ ^ 2 := Real.sq_sqrt hnonneg2
  have ha1 : 0 ≤ r_1 + Δ / 2 := by linarith
  have ha2 : 0 ≤ r_2 + Δ / 2 := by linarith
  have hs1_gt : r_1 + Δ / 2 < s1 := by
    have hsq_lt : (r_1 + Δ / 2) ^ 2 < s1 ^ 2 := by nlinarith
    calc
      r_1 + Δ / 2 = Real.sqrt ((r_1 + Δ / 2) ^ 2) := (Real.sqrt_sq ha1).symm
      _ < s1 := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hs2_gt : r_2 + Δ / 2 < s2 := by
    have hsq_lt : (r_2 + Δ / 2) ^ 2 < s2 ^ 2 := by nlinarith
    calc
      r_2 + Δ / 2 = Real.sqrt ((r_2 + Δ / 2) ^ 2) := (Real.sqrt_sq ha2).symm
      _ < s2 := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hs_pos : 0 < s1 + s2 := by linarith
  have hprod : (s2 - s1) * (s1 + s2) < (r_2 - r_1) * (s1 + s2) := by
    have hdiff : (s2 - s1) * (s1 + s2) = (r_2 - r_1) * (r_1 + r_2 + Δ) := by
      calc
        (s2 - s1) * (s1 + s2) = s2 ^ 2 - s1 ^ 2 := by ring
        _ = (r_2 ^ 2 + Δ * r_2 + Δ ^ 2) - (r_1 ^ 2 + Δ * r_1 + Δ ^ 2) := by rw [hs2_sq, hs1_sq]
        _ = (r_2 - r_1) * (r_1 + r_2 + Δ) := by ring
    rw [hdiff]
    have hr_diff_pos : 0 < r_2 - r_1 := sub_pos.mpr hlt
    exact mul_lt_mul_of_pos_left (by linarith) hr_diff_pos
  have hs_diff : s2 - s1 < r_2 - r_1 := lt_of_mul_lt_mul_right hprod hs_pos.le
  linarith

/-! ### Section 2.4: 1-D Linear Boundary-Dominated (BD) Material Balance -/

/-- Algebraic material balance constraints for the 1-D boundary-dominated (BD) regime
(Definition `\ref{MB-BDD-constr}`, items 1–3):
`q(s) / p_0(s) = Q_0`, `p_1(s) / p_0(s) = P_1`, and
`(p_0(s + τ) - p_0(s)) / (τ * p_0(s)) = P_0 * ((exp(-C * τ) - 1) / τ)`. -/
def IsBD1DConstraint (p_0 p_1 q : ℝ → ℝ) (Q_0 P_1 P_0 C : ℝ) : Prop :=
  (∀ s : ℝ, q s / p_0 s = Q_0) ∧
  (∀ s : ℝ, p_1 s / p_0 s = P_1) ∧
  (∀ s τ : ℝ, τ ≠ 0 → (p_0 (s + τ) - p_0 s) / (τ * p_0 s) = P_0 * ((Real.exp (-C * τ) - 1) / τ))

/-- First Dirichlet-Neumann eigenvalue `λ_0 = π / (2 * r_e)` on `(0, r_e)`
(`\eqref{lambda-0}`). -/
noncomputable def bd1DFirstEigenvalue (r_e : ℝ) : ℝ :=
  Real.pi / (2 * r_e)

@[simp]
theorem bd1DFirstEigenvalue_apply (r_e : ℝ) :
    bd1DFirstEigenvalue r_e = Real.pi / (2 * r_e) := by
  unfold bd1DFirstEigenvalue
  rfl

/-- Unapplied function identity for `bd1DFirstEigenvalue`. -/
theorem bd1DFirstEigenvalue_def :
    bd1DFirstEigenvalue = fun r_e ↦ Real.pi / (2 * r_e) := by
  funext r_e
  exact bd1DFirstEigenvalue_apply r_e

/-- Positivity of `bd1DFirstEigenvalue r_e` for `0 < r_e`. -/
theorem bd1DFirstEigenvalue_pos {r_e : ℝ} (hr : 0 < r_e) :
    0 < bd1DFirstEigenvalue r_e := by
  simp only [bd1DFirstEigenvalue_apply]
  exact div_pos Real.pi_pos (by linarith)

/-- Identity `bd1DFirstEigenvalue r_e * r_e = π / 2` for `r_e ≠ 0`. -/
theorem bd1DFirstEigenvalue_mul_self {r_e : ℝ} (hr : r_e ≠ 0) :
    bd1DFirstEigenvalue r_e * r_e = Real.pi / 2 := by
  simp only [bd1DFirstEigenvalue_apply]
  field_simp [hr]

/-- Fundamental eigenmode analytical solution `u_0(x, t) = exp(-K * λ_0 ^ 2 * t) * sin(λ_0 * x)`
for the 1-D boundary-dominated IBVP (`\eqref{BDD-anal-prob}`, `\eqref{bd-sol-0}`,
`\eqref{p_0-bd-an}`). -/
noncomputable def bd1DAnalyticalSol (K r_e x t : ℝ) : ℝ :=
  Real.exp (-K * (bd1DFirstEigenvalue r_e) ^ 2 * t) * Real.sin (bd1DFirstEigenvalue r_e * x)

@[simp]
theorem bd1DAnalyticalSol_apply (K r_e x t : ℝ) :
    bd1DAnalyticalSol K r_e x t =
      Real.exp (-K * (bd1DFirstEigenvalue r_e) ^ 2 * t) *
        Real.sin (bd1DFirstEigenvalue r_e * x) := by
  unfold bd1DAnalyticalSol
  rfl

/-- `bd1DAnalyticalSol` solves the 1-D diffusion PDE `K * ∂²u_0/∂x² = ∂u_0/∂t`
(`\eqref{BDD-anal-prob}` with `c_0 = 1`). -/
theorem bd1DAnalyticalSol_pde (K r_e x t : ℝ) :
    K * deriv (deriv (fun y ↦ bd1DAnalyticalSol K r_e y t)) x =
      deriv (bd1DAnalyticalSol K r_e x) t := by
  set lam := bd1DFirstEigenvalue r_e
  set E := Real.exp (-K * lam ^ 2 * t)
  have hx1 : ∀ y : ℝ, deriv (fun z ↦ bd1DAnalyticalSol K r_e z t) y =
      E * (lam * Real.cos (lam * y)) := by
    intro y
    have hd : HasDerivAt (fun z ↦ bd1DAnalyticalSol K r_e z t)
        (E * (Real.cos (lam * y) * (lam * 1))) y := by
      simpa [bd1DAnalyticalSol_apply, lam, E] using
        (((hasDerivAt_id y).const_mul lam).sin.const_mul E)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hd.deriv
  have hx2 : deriv (deriv (fun y ↦ bd1DAnalyticalSol K r_e y t)) x =
      E * (-lam ^ 2 * Real.sin (lam * x)) := by
    have hfun : deriv (fun y ↦ bd1DAnalyticalSol K r_e y t) =
        fun y ↦ E * (lam * Real.cos (lam * y)) := funext hx1
    rw [hfun]
    have hd : HasDerivAt (fun y ↦ E * (lam * Real.cos (lam * y)))
        (E * (lam * (-Real.sin (lam * x) * (lam * 1)))) x :=
      (((hasDerivAt_id x).const_mul lam).cos.const_mul lam).const_mul E
    calc
      deriv (fun y ↦ E * (lam * Real.cos (lam * y))) x =
          E * (lam * (-Real.sin (lam * x) * (lam * 1))) := hd.deriv
      _ = E * (-lam ^ 2 * Real.sin (lam * x)) := by ring
  have ht : deriv (bd1DAnalyticalSol K r_e x) t =
      (-K * lam ^ 2 * E) * Real.sin (lam * x) := by
    have hd : HasDerivAt (fun y ↦ Real.exp (-K * lam ^ 2 * y) * Real.sin (lam * x))
        ((Real.exp (-K * lam ^ 2 * t) * (-K * lam ^ 2 * 1)) * Real.sin (lam * x)) t :=
      (((hasDerivAt_id t).const_mul (-K * lam ^ 2)).exp.mul_const (Real.sin (lam * x)))
    have hfn : bd1DAnalyticalSol K r_e x =
        fun y ↦ Real.exp (-K * lam ^ 2 * y) * Real.sin (lam * x) := by
      funext y
      exact bd1DAnalyticalSol_apply K r_e x y
    rw [hfn, hd.deriv]
    dsimp [E]
    ring
  rw [hx2, ht]
  ring

/-- `bd1DAnalyticalSol` satisfies the homogeneous Dirichlet condition `u_0(0, t) = 0` at
`x = 0` (`\eqref{BDD-anal-prob}`). -/
theorem bd1DAnalyticalSol_bc_zero (K r_e t : ℝ) :
    bd1DAnalyticalSol K r_e 0 t = 0 := by
  simp

/-- `bd1DAnalyticalSol` satisfies the homogeneous Neumann condition `K * ∂u_0/∂x|_{x=r_e} = 0`
at `x = r_e` (`\eqref{BDD-anal-prob}`) for `r_e ≠ 0`. -/
theorem bd1DAnalyticalSol_bc_re {r_e : ℝ} (hr : r_e ≠ 0) (K t : ℝ) :
    K * deriv (fun y ↦ bd1DAnalyticalSol K r_e y t) r_e = 0 := by
  set lam := bd1DFirstEigenvalue r_e
  set E := Real.exp (-K * lam ^ 2 * t)
  have hd : HasDerivAt (fun y ↦ bd1DAnalyticalSol K r_e y t)
      (E * (Real.cos (lam * r_e) * (lam * 1))) r_e := by
    simpa [bd1DAnalyticalSol_apply, lam, E] using
      (((hasDerivAt_id r_e).const_mul lam).sin.const_mul E)
  rw [hd.deriv]
  have hmul : lam * r_e = Real.pi / 2 := bd1DFirstEigenvalue_mul_self hr
  rw [hmul, Real.cos_pi_div_two]
  ring

/-- `bd1DAnalyticalSol` satisfies the initial condition `u_0(x, 0) = sin(λ_0 * x)`
(`\eqref{BDD-anal-prob}`). -/
theorem bd1DAnalyticalSol_ic (K r_e x : ℝ) :
    bd1DAnalyticalSol K r_e x 0 = Real.sin (bd1DFirstEigenvalue r_e * x) := by
  simp

/-- Flux at the inner gallery `x = 0` for `bd1DAnalyticalSol` (`\eqref{bd-sol-q}`,
`\eqref{q(s)-BD-an}`): `K * ∂u_0/∂x|_{x=0} = K * λ_0 * exp(-K * λ_0 ^ 2 * s)`. -/
theorem bd1DAnalyticalSol_deriv_zero (K r_e s : ℝ) :
    K * deriv (fun y ↦ bd1DAnalyticalSol K r_e y s) 0 =
      K * bd1DFirstEigenvalue r_e * Real.exp (-K * (bd1DFirstEigenvalue r_e) ^ 2 * s) := by
  set lam := bd1DFirstEigenvalue r_e
  set E := Real.exp (-K * lam ^ 2 * s)
  have hd : HasDerivAt (fun y ↦ bd1DAnalyticalSol K r_e y s)
      (E * (Real.cos (lam * 0) * (lam * 1))) 0 := by
    simpa [bd1DAnalyticalSol_apply, lam, E] using
      (((hasDerivAt_id (0 : ℝ)).const_mul lam).sin.const_mul E)
  rw [hd.deriv]
  simp [E]
  ring

/-- `bd1DAnalyticalSol` satisfies all three algebraic boundary-dominated constraints
(`IsBD1DConstraint`, Proposition `\ref{MB-4-ansol}`) with `s`-independent constants
`Q_0 = K * λ_0 / sin(λ_0 * R_0)`, `P_1 = sin(λ_0 * Δ) / sin(λ_0 * R_0)`, `P_0 = 1`, and
`C = K * λ_0 ^ 2`, whenever `sin(λ_0 * R_0) ≠ 0`. -/
theorem bd1DAnalyticalSol_satisfies_constraints {K r_e Δ R_0 : ℝ}
    (hsin : Real.sin (bd1DFirstEigenvalue r_e * R_0) ≠ 0) :
    IsBD1DConstraint
      (fun s ↦ bd1DAnalyticalSol K r_e R_0 s)
      (fun s ↦ bd1DAnalyticalSol K r_e Δ s)
      (fun s ↦ K * deriv (fun y ↦ bd1DAnalyticalSol K r_e y s) 0)
      (K * bd1DFirstEigenvalue r_e / Real.sin (bd1DFirstEigenvalue r_e * R_0))
      (Real.sin (bd1DFirstEigenvalue r_e * Δ) / Real.sin (bd1DFirstEigenvalue r_e * R_0))
      1
      (K * (bd1DFirstEigenvalue r_e) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    dsimp only
    rw [bd1DAnalyticalSol_deriv_zero]
    simp only [bd1DAnalyticalSol_apply]
    have hexp : Real.exp (-K * (bd1DFirstEigenvalue r_e) ^ 2 * s) ≠ 0 := Real.exp_ne_zero _
    field_simp [hexp, hsin]
  · intro s
    simp only [bd1DAnalyticalSol_apply]
    have hexp : Real.exp (-K * (bd1DFirstEigenvalue r_e) ^ 2 * s) ≠ 0 := Real.exp_ne_zero _
    field_simp [hexp, hsin]
  · intro s τ hτ
    simp only [bd1DAnalyticalSol_apply]
    have hexp : Real.exp (-K * (bd1DFirstEigenvalue r_e) ^ 2 * s) ≠ 0 := Real.exp_ne_zero _
    have hexp_split : Real.exp (-K * (bd1DFirstEigenvalue r_e) ^ 2 * (s + τ)) =
        Real.exp (-K * (bd1DFirstEigenvalue r_e) ^ 2 * s) *
          Real.exp (-(K * (bd1DFirstEigenvalue r_e) ^ 2) * τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    field_simp [hexp, hsin, hτ]

/-- Transcendental equation determining the 1-D boundary-dominated Peaceman well block radius
`R_0` (`\eqref{r-0-bd-geneic}`):
`sin(λ_0 * R_0) - sin(λ_0 * Δ) + λ_0 * Δ / 2 =
  sin(λ_0 * R_0) * (1 / (2 * K)) * ((exp(-λ_0 ^ 2 * τ) - 1) / τ)`. -/
def bd1DTranscendentalEq (K r_e Δ τ R_0 : ℝ) : Prop :=
  Real.sin (bd1DFirstEigenvalue r_e * R_0) - Real.sin (bd1DFirstEigenvalue r_e * Δ) +
      bd1DFirstEigenvalue r_e * Δ / 2 =
    Real.sin (bd1DFirstEigenvalue r_e * R_0) * (1 / (2 * K)) *
      ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ)

/-- Scaled transcendental equation from `\eqref{1-D MB-t-bd-an-1}` (retaining the block-size
factor `Δ` on the right-hand side):
`sin(λ_0 * R_0) - sin(λ_0 * Δ) + λ_0 * Δ / 2 =
  sin(λ_0 * R_0) * (Δ / (2 * K)) * ((exp(-λ_0 ^ 2 * τ) - 1) / τ)`. -/
def bd1DTranscendentalEqScaled (K r_e Δ τ R_0 : ℝ) : Prop :=
  Real.sin (bd1DFirstEigenvalue r_e * R_0) - Real.sin (bd1DFirstEigenvalue r_e * Δ) +
      bd1DFirstEigenvalue r_e * Δ / 2 =
    Real.sin (bd1DFirstEigenvalue r_e * R_0) * (Δ / (2 * K)) *
      ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ)

@[simp]
theorem bd1DTranscendentalEq_iff (K r_e Δ τ R_0 : ℝ) :
    bd1DTranscendentalEq K r_e Δ τ R_0 ↔
      Real.sin (bd1DFirstEigenvalue r_e * R_0) - Real.sin (bd1DFirstEigenvalue r_e * Δ) +
          bd1DFirstEigenvalue r_e * Δ / 2 =
        Real.sin (bd1DFirstEigenvalue r_e * R_0) * (1 / (2 * K)) *
          ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ) := by
  unfold bd1DTranscendentalEq
  rfl

@[simp]
theorem bd1DTranscendentalEqScaled_iff (K r_e Δ τ R_0 : ℝ) :
    bd1DTranscendentalEqScaled K r_e Δ τ R_0 ↔
      Real.sin (bd1DFirstEigenvalue r_e * R_0) - Real.sin (bd1DFirstEigenvalue r_e * Δ) +
          bd1DFirstEigenvalue r_e * Δ / 2 =
        Real.sin (bd1DFirstEigenvalue r_e * R_0) * (Δ / (2 * K)) *
          ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ) := by
  unfold bd1DTranscendentalEqScaled
  rfl

/-- Derivation of `bd1DTranscendentalEqScaled` (`\eqref{1-D MB-t-bd-an-1}`) from the 1-D
time-dependent material balance (`\eqref{1-D MB-t-BD}`, line 736) evaluated on the fundamental
eigenmode `u_0(x, s) = exp(-λ_0 ^ 2 * s) * sin(λ_0 * x)` (with `K = 1` in the exponential,
`C^0 = 1`, `K ≠ 0`, `τ ≠ 0`). -/
theorem bd1D_transcendental_from_mb {K r_e Δ τ R_0 : ℝ} (hK : K ≠ 0) (hτ : τ ≠ 0)
    (hmb : ∀ s : ℝ,
      let p_0 := fun t ↦ bd1DAnalyticalSol 1 r_e R_0 t
      let p_1 := fun t ↦ bd1DAnalyticalSol 1 r_e Δ t
      let q := fun t ↦ K * deriv (fun y ↦ bd1DAnalyticalSol 1 r_e y t) 0
      2 * K * (p_0 s - p_1 s) = -q s * Δ + 1 * ((p_0 (s + τ) - p_0 s) / τ) * Δ) :
    bd1DTranscendentalEqScaled K r_e Δ τ R_0 := by
  have h0 := hmb 0
  dsimp only at h0
  have hq0 : K * deriv (fun y ↦ bd1DAnalyticalSol 1 r_e y 0) 0 =
      K * (1 * deriv (fun y ↦ bd1DAnalyticalSol 1 r_e y 0) 0) := by ring
  rw [hq0, bd1DAnalyticalSol_deriv_zero] at h0
  simp only [bd1DAnalyticalSol_apply, mul_zero, zero_add, Real.exp_zero, one_mul] at h0
  unfold bd1DTranscendentalEqScaled
  have h2K : 2 * K ≠ 0 := mul_ne_zero two_ne_zero hK
  have hexp_eq : -1 * bd1DFirstEigenvalue r_e ^ 2 * τ =
      -(bd1DFirstEigenvalue r_e) ^ 2 * τ := by ring
  rw [hexp_eq] at h0
  have hmul : (2 * K) * (Real.sin (bd1DFirstEigenvalue r_e * R_0) -
      Real.sin (bd1DFirstEigenvalue r_e * Δ) + bd1DFirstEigenvalue r_e * Δ / 2) =
      (2 * K) * (Real.sin (bd1DFirstEigenvalue r_e * R_0) * (Δ / (2 * K)) *
        ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ)) := by
    have hrhs : (2 * K) * (Real.sin (bd1DFirstEigenvalue r_e * R_0) * (Δ / (2 * K)) *
        ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ)) =
        Real.sin (bd1DFirstEigenvalue r_e * R_0) *
          ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ) * Δ := by
      field_simp [h2K]
    have h0_eq : (Real.exp (-bd1DFirstEigenvalue r_e ^ 2 * τ) *
        Real.sin (bd1DFirstEigenvalue r_e * R_0) -
        Real.sin (bd1DFirstEigenvalue r_e * R_0)) / τ * Δ =
        Real.sin (bd1DFirstEigenvalue r_e * R_0) *
          ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ) * Δ := by ring
    rw [hrhs]
    rw [h0_eq] at h0
    linarith
  exact mul_left_cancel₀ h2K hmul

/-- Sum-to-product trigonometric reformulation (`\eqref{1-D MB-t-bd-simp}`) of the left-hand side
of the 1-D boundary-dominated balance:
`2 * K * (sin(λ * R_0) - sin(λ * Δ)) =
  4 * K * (sin(λ * (R_0 - Δ) / 2) * cos(λ * (R_0 + Δ) / 2))`. -/
theorem bd1D_transcendental_trig_identity (K lam Δ R_0 : ℝ) :
    2 * K * (Real.sin (lam * R_0) - Real.sin (lam * Δ)) =
      4 * K * (Real.sin (lam * (R_0 - Δ) / 2) * Real.cos (lam * (R_0 + Δ) / 2)) := by
  have hsub := Real.sin_sub_sin (lam * R_0) (lam * Δ)
  have ha : (lam * R_0 - lam * Δ) / 2 = lam * (R_0 - Δ) / 2 := by ring
  have hb : (lam * R_0 + lam * Δ) / 2 = lam * (R_0 + Δ) / 2 := by ring
  rw [hsub, ha, hb]
  ring

private lemma existsUnique_bd1D_aux {r_e Δ c : ℝ}
    (hΔ : 0 < Δ) (hre : Δ ≤ r_e) (hc : c < 0) :
    ∃! R_0 : ℝ, R_0 ∈ Set.Ioo 0 Δ ∧
      Real.sin (bd1DFirstEigenvalue r_e * R_0) - Real.sin (bd1DFirstEigenvalue r_e * Δ) +
        bd1DFirstEigenvalue r_e * Δ / 2 =
      Real.sin (bd1DFirstEigenvalue r_e * R_0) * c := by
  have hr_pos : 0 < r_e := lt_of_lt_of_le hΔ hre
  set lam := bd1DFirstEigenvalue r_e
  have hlam_pos : 0 < lam := bd1DFirstEigenvalue_pos hr_pos
  have hθ_pos : 0 < lam * Δ := mul_pos hlam_pos hΔ
  have hθ_le : lam * Δ ≤ Real.pi / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hre hlam_pos.le
    rwa [bd1DFirstEigenvalue_mul_self hr_pos.ne'] at hmul
  set g : ℝ → ℝ := fun R ↦ (1 - c) * Real.sin (lam * R) - Real.sin (lam * Δ) + lam * Δ / 2
  have hg_cont : Continuous g := by fun_prop
  have hg_zero : g 0 < 0 := by
    dsimp [g]
    rw [mul_zero, Real.sin_zero, mul_zero, zero_sub]
    have hsin_bound : (2 / Real.pi) * (lam * Δ) ≤ Real.sin (lam * Δ) :=
      Real.mul_le_sin hθ_pos.le hθ_le
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hhalf : 1 / 2 < 2 / Real.pi := by
      rw [div_lt_div_iff₀ two_pos Real.pi_pos]
      linarith
    have hlt : lam * Δ / 2 < (2 / Real.pi) * (lam * Δ) := by
      have := mul_lt_mul_of_pos_right hhalf hθ_pos
      linarith
    linarith
  have hg_delta : 0 < g Δ := by
    dsimp [g]
    have hθ_lt_pi : lam * Δ < Real.pi := by linarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (lam * Δ) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    have : -c * Real.sin (lam * Δ) > 0 := mul_pos (neg_pos.mpr hc) hsin_pos
    linarith
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 0) (g Δ) := ⟨hg_zero, hg_delta⟩
  rcases intermediate_value_Ioo hΔ.le hg_cont.continuousOn hmem with ⟨R_0, hR0_mem, hR0_eq⟩
  have h1c_pos : 0 < 1 - c := by linarith
  have hg_strictMono : StrictMonoOn g (Set.Icc 0 Δ) := by
    intro R_1 hR1 R_2 hR2 hlt
    dsimp [g]
    have h1 : -(Real.pi / 2) ≤ lam * R_1 := by
      have : 0 ≤ lam * R_1 := mul_nonneg hlam_pos.le hR1.1
      linarith [Real.pi_pos]
    have h2 : lam * R_2 ≤ Real.pi / 2 :=
      le_trans (mul_le_mul_of_nonneg_left hR2.2 hlam_pos.le) hθ_le
    have hsin_lt : Real.sin (lam * R_1) < Real.sin (lam * R_2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two h1 h2 (mul_lt_mul_of_pos_left hlt hlam_pos)
    have := mul_lt_mul_of_pos_left hsin_lt h1c_pos
    linarith
  refine ⟨R_0, ⟨hR0_mem, ?_⟩, ?_⟩
  · dsimp [g] at hR0_eq
    linarith
  · intro R' ⟨hR'_mem, hR'_eq⟩
    have hg_R' : g R' = 0 := by
      dsimp [g]
      linarith
    exact hg_strictMono.injOn (Set.Ioo_subset_Icc_self hR'_mem)
      (Set.Ioo_subset_Icc_self hR0_mem) (hg_R'.trans hR0_eq.symm)

/-- Existence and uniqueness of a solution `R_0 ∈ (0, Δ)` to the 1-D boundary-dominated
transcendental equation `bd1DTranscendentalEq` (`\eqref{r-0-bd-geneic}`, Lemma
`\ref{BD-R_0-generic}`) whenever `0 < Δ`, `Δ ≤ r_e`, `0 < K`, and `0 < τ`. -/
theorem existsUnique_bd1DTranscendentalEq {K r_e Δ τ : ℝ}
    (hΔ : 0 < Δ) (hre : Δ ≤ r_e) (hK : 0 < K) (hτ : 0 < τ) :
    ∃! R_0 : ℝ, R_0 ∈ Set.Ioo 0 Δ ∧ bd1DTranscendentalEq K r_e Δ τ R_0 := by
  have hr_pos : 0 < r_e := lt_of_lt_of_le hΔ hre
  have hlam_pos : 0 < bd1DFirstEigenvalue r_e := bd1DFirstEigenvalue_pos hr_pos
  have hc : (1 / (2 * K)) * ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ) < 0 := by
    have hexp_lt : Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [sq_pos_of_pos hlam_pos]
    exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith) hτ)
  simpa [bd1DTranscendentalEq, mul_assoc] using existsUnique_bd1D_aux hΔ hre hc

/-- Existence and uniqueness of a solution `R_0 ∈ (0, Δ)` to the scaled 1-D boundary-dominated
transcendental equation `bd1DTranscendentalEqScaled` (`\eqref{1-D MB-t-bd-an-1}`) whenever
`0 < Δ`, `Δ ≤ r_e`, `0 < K`, and `0 < τ`. -/
theorem existsUnique_bd1DTranscendentalEqScaled {K r_e Δ τ : ℝ}
    (hΔ : 0 < Δ) (hre : Δ ≤ r_e) (hK : 0 < K) (hτ : 0 < τ) :
    ∃! R_0 : ℝ, R_0 ∈ Set.Ioo 0 Δ ∧ bd1DTranscendentalEqScaled K r_e Δ τ R_0 := by
  have hr_pos : 0 < r_e := lt_of_lt_of_le hΔ hre
  have hlam_pos : 0 < bd1DFirstEigenvalue r_e := bd1DFirstEigenvalue_pos hr_pos
  have hc : (Δ / (2 * K)) * ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ) < 0 := by
    have hexp_lt : Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [sq_pos_of_pos hlam_pos]
    exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith) hτ)
  simpa [bd1DTranscendentalEqScaled, mul_assoc] using existsUnique_bd1D_aux hΔ hre hc

private lemma tendsto_bd1D_radius_aux {Δ : ℝ} (hΔ : 0 < Δ)
    (c : ℝ → ℝ) (R_bd : ℝ → ℝ)
    (hc_tendsto : Filter.Tendsto (fun r_e ↦ c r_e / bd1DFirstEigenvalue r_e)
      Filter.atTop (nhds 0))
    (hR : ∀ᶠ r_e in Filter.atTop,
      R_bd r_e ∈ Set.Ioo 0 Δ ∧
      Real.sin (bd1DFirstEigenvalue r_e * R_bd r_e) -
        Real.sin (bd1DFirstEigenvalue r_e * Δ) +
        bd1DFirstEigenvalue r_e * Δ / 2 =
      Real.sin (bd1DFirstEigenvalue r_e * R_bd r_e) * c r_e) :
    Filter.Tendsto R_bd Filter.atTop (nhds (Δ / 2)) := by
  classical
  have hlam_tendsto : Filter.Tendsto bd1DFirstEigenvalue Filter.atTop (nhds 0) := by
    have h2r : Filter.Tendsto (fun r_e : ℝ ↦ 2 * r_e) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop two_pos
    simpa [bd1DFirstEigenvalue_def] using tendsto_const_nhds.div_atTop h2r
  have hlamΔ_tendsto : Filter.Tendsto (fun r_e ↦ bd1DFirstEigenvalue r_e * Δ)
      Filter.atTop (nhds 0) := by
    simpa using hlam_tendsto.mul_const Δ
  have hstep : ∀ᶠ r_e in Filter.atTop,
      ∃ ξ : ℝ,
        ξ ∈ Set.Ioo (bd1DFirstEigenvalue r_e * R_bd r_e) (bd1DFirstEigenvalue r_e * Δ) ∧
        Real.cos ξ * (R_bd r_e - Δ) + Δ / 2 =
          (c r_e / bd1DFirstEigenvalue r_e) * Real.sin (bd1DFirstEigenvalue r_e * R_bd r_e) := by
    filter_upwards [hR, Filter.eventually_ge_atTop Δ] with r_e ⟨hmem, heq⟩ hre
    have hr_pos : 0 < r_e := lt_of_lt_of_le hΔ hre
    set lam := bd1DFirstEigenvalue r_e
    have hlam_pos : 0 < lam := bd1DFirstEigenvalue_pos hr_pos
    have ha_lt_b : lam * R_bd r_e < lam * Δ := mul_lt_mul_of_pos_left hmem.2 hlam_pos
    rcases exists_hasDerivAt_eq_slope Real.sin Real.cos ha_lt_b
      Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x) with ⟨ξ, hξ_mem, hslope⟩
    refine ⟨ξ, hξ_mem, ?_⟩
    have hdiff_ne : lam * Δ - lam * R_bd r_e ≠ 0 := sub_ne_zero.mpr ha_lt_b.ne'
    have hsin_diff : Real.sin (lam * R_bd r_e) - Real.sin (lam * Δ) =
        Real.cos ξ * lam * (R_bd r_e - Δ) := by
      have h1 := (eq_div_iff hdiff_ne).mp hslope
      linarith
    have hlam_eq : lam * (Real.cos ξ * (R_bd r_e - Δ) + Δ / 2) =
        lam * ((c r_e / lam) * Real.sin (lam * R_bd r_e)) := by
      calc
        lam * (Real.cos ξ * (R_bd r_e - Δ) + Δ / 2) =
            Real.cos ξ * lam * (R_bd r_e - Δ) + lam * Δ / 2 := by ring
        _ = Real.sin (lam * R_bd r_e) - Real.sin (lam * Δ) + lam * Δ / 2 := by rw [← hsin_diff]
        _ = Real.sin (lam * R_bd r_e) * c r_e := heq
        _ = lam * ((c r_e / lam) * Real.sin (lam * R_bd r_e)) := by
          field_simp [hlam_pos.ne']
    exact mul_left_cancel₀ hlam_pos.ne' hlam_eq
  let P : ℝ → ℝ → Prop := fun r_e x ↦
    x ∈ Set.Ioo (bd1DFirstEigenvalue r_e * R_bd r_e) (bd1DFirstEigenvalue r_e * Δ) ∧
      Real.cos x * (R_bd r_e - Δ) + Δ / 2 =
        (c r_e / bd1DFirstEigenvalue r_e) * Real.sin (bd1DFirstEigenvalue r_e * R_bd r_e)
  choose ξ hξ_mem hξ_eq using fun r_e (h : ∃ x, P r_e x) ↦ h
  let ξ_fn : ℝ → ℝ := fun r_e ↦ if h : ∃ x, P r_e x then ξ r_e h else 0
  have hξ_spec : ∀ᶠ r_e in Filter.atTop, P r_e (ξ_fn r_e) := by
    filter_upwards [hstep] with r_e h
    have hex : ∃ x, P r_e x := h
    dsimp only [ξ_fn]
    split_ifs
    exact ⟨hξ_mem r_e hex, hξ_eq r_e hex⟩
  have hξ_tendsto : Filter.Tendsto ξ_fn Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlamΔ_tendsto ?_ ?_
    · filter_upwards [hR, hξ_spec, Filter.eventually_gt_atTop (0 : ℝ)] with
        r_e ⟨hmem, _⟩ ⟨hξ, _⟩ hr
      exact le_trans (mul_nonneg (bd1DFirstEigenvalue_pos hr).le hmem.1.le) hξ.1.le
    · filter_upwards [hξ_spec] with r_e ⟨hξ, _⟩
      exact hξ.2.le
  have hcos_tendsto : Filter.Tendsto (fun r_e ↦ Real.cos (ξ_fn r_e)) Filter.atTop (nhds 1) := by
    have hcomp : Filter.Tendsto (Real.cos ∘ ξ_fn) Filter.atTop (nhds (Real.cos 0)) :=
      (Real.continuous_cos.tendsto 0).comp hξ_tendsto
    rw [Real.cos_zero] at hcomp
    exact hcomp
  have habs_tendsto : Filter.Tendsto
      (fun r_e ↦ |c r_e / bd1DFirstEigenvalue r_e|) Filter.atTop (nhds 0) := by
    have ha := hc_tendsto.abs
    rw [abs_zero] at ha
    exact ha
  have hrhs_tendsto : Filter.Tendsto
      (fun r_e ↦ (c r_e / bd1DFirstEigenvalue r_e) *
        Real.sin (bd1DFirstEigenvalue r_e * R_bd r_e))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm ?_ habs_tendsto
    intro r_e
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hcos_ne : ∀ᶠ r_e in Filter.atTop, Real.cos (ξ_fn r_e) ≠ 0 :=
    hcos_tendsto.eventually_ne one_ne_zero
  have hlim : Filter.Tendsto
      (fun r_e ↦ Δ + ((c r_e / bd1DFirstEigenvalue r_e) *
        Real.sin (bd1DFirstEigenvalue r_e * R_bd r_e) - Δ / 2) / Real.cos (ξ_fn r_e))
      Filter.atTop (nhds (Δ / 2)) := by
    have hnum : Filter.Tendsto
        (fun r_e ↦ (c r_e / bd1DFirstEigenvalue r_e) *
          Real.sin (bd1DFirstEigenvalue r_e * R_bd r_e) - Δ / 2)
        Filter.atTop (nhds (0 - Δ / 2)) :=
      hrhs_tendsto.sub tendsto_const_nhds
    have hΔt : Filter.Tendsto (fun _ : ℝ ↦ Δ) Filter.atTop (nhds Δ) := tendsto_const_nhds
    have hdiv := hnum.div hcos_tendsto one_ne_zero
    have hsum := hΔt.add hdiv
    convert hsum using 2
    ring
  refine hlim.congr' ?_
  filter_upwards [hξ_spec, hcos_ne] with r_e ⟨_, heq⟩ hcos0
  rw [← heq]
  have hsub : Real.cos (ξ_fn r_e) * (R_bd r_e - Δ) + Δ / 2 - Δ / 2 =
      Real.cos (ξ_fn r_e) * (R_bd r_e - Δ) := by ring
  rw [hsub, mul_div_cancel_left₀ _ hcos0]
  ring

private lemma tendsto_bd1D_coeff_div_eigenvalue {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    Filter.Tendsto
      (fun r_e ↦ (1 / (2 * K)) * ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ) /
        bd1DFirstEigenvalue r_e)
      Filter.atTop (nhds 0) := by
  have hlam_tendsto : Filter.Tendsto bd1DFirstEigenvalue Filter.atTop (nhds 0) := by
    have h2r : Filter.Tendsto (fun r_e : ℝ ↦ 2 * r_e) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop two_pos
    simpa [bd1DFirstEigenvalue_def] using tendsto_const_nhds.div_atTop h2r
  have hbound_tendsto : Filter.Tendsto
      (fun r_e ↦ bd1DFirstEigenvalue r_e / (2 * K)) Filter.atTop (nhds 0) := by
    simpa using hlam_tendsto.div_const (2 * K)
  refine squeeze_zero_norm' ?_ hbound_tendsto
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r_e hr
  set lam := bd1DFirstEigenvalue r_e
  have hlam_pos : 0 < lam := bd1DFirstEigenvalue_pos hr
  have hx_nonneg : 0 ≤ lam ^ 2 * τ := by positivity
  have hexp_ge : 1 - lam ^ 2 * τ ≤ Real.exp (-(lam ^ 2 * τ)) :=
    Real.one_sub_le_exp_neg (lam ^ 2 * τ)
  have hexp_le : Real.exp (-(lam ^ 2 * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hexp_eq : -(lam ^ 2) * τ = -(lam ^ 2 * τ) := by ring
  have habs_exp : |Real.exp (-lam ^ 2 * τ) - 1| ≤ lam ^ 2 * τ := by
    rw [hexp_eq, abs_of_nonpos (by linarith)]
    linarith
  have habs_div : |(Real.exp (-lam ^ 2 * τ) - 1) / τ| ≤ lam ^ 2 := by
    rw [abs_div, abs_of_pos hτ]
    exact (div_le_iff₀ hτ).mpr habs_exp
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * K)),
    abs_of_pos hlam_pos]
  calc
    1 / (2 * K) * |(Real.exp (-lam ^ 2 * τ) - 1) / τ| / lam
        ≤ 1 / (2 * K) * lam ^ 2 / lam := by gcongr
    _ = lam / (2 * K) := by field_simp [hlam_pos.ne']

/-- Asymptotic convergence of the 1-D boundary-dominated Peaceman well block radius
`R_0^{bd}(r_e)` solving `bd1DTranscendentalEq` (`\eqref{r-0-bd-geneic}`) to the steady-state
radius `Δ / 2` as `r_e → +∞` for any fixed `0 < Δ`, `0 < K`, and `0 < τ`. -/
theorem tendsto_bd1D_radius_atTop {K Δ τ : ℝ} (hΔ : 0 < Δ) (hK : 0 < K) (hτ : 0 < τ)
    (R_bd : ℝ → ℝ)
    (hR : ∀ᶠ r_e in Filter.atTop,
      R_bd r_e ∈ Set.Ioo 0 Δ ∧ bd1DTranscendentalEq K r_e Δ τ (R_bd r_e)) :
    Filter.Tendsto R_bd Filter.atTop (nhds (Δ / 2)) := by
  refine tendsto_bd1D_radius_aux hΔ
    (fun r_e ↦ (1 / (2 * K)) * ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ))
    R_bd (tendsto_bd1D_coeff_div_eigenvalue hK hτ) ?_
  filter_upwards [hR] with r_e ⟨hmem, heq⟩
  refine ⟨hmem, ?_⟩
  unfold bd1DTranscendentalEq at heq
  linarith [mul_assoc (Real.sin (bd1DFirstEigenvalue r_e * R_bd r_e))
    (1 / (2 * K)) ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ)]

/-- Asymptotic convergence of the 1-D boundary-dominated Peaceman well block radius
`R_0^{bd}(r_e)` solving `bd1DTranscendentalEqScaled` (`\eqref{1-D MB-t-bd-an-1}`) to the
steady-state radius `Δ / 2` as `r_e → +∞` for any fixed `0 < Δ`, `0 < K`, and `0 < τ`. -/
theorem tendsto_bd1D_radius_scaled_atTop {K Δ τ : ℝ} (hΔ : 0 < Δ) (hK : 0 < K) (hτ : 0 < τ)
    (R_bd : ℝ → ℝ)
    (hR : ∀ᶠ r_e in Filter.atTop,
      R_bd r_e ∈ Set.Ioo 0 Δ ∧ bd1DTranscendentalEqScaled K r_e Δ τ (R_bd r_e)) :
    Filter.Tendsto R_bd Filter.atTop (nhds (Δ / 2)) := by
  have hc_tendsto : Filter.Tendsto
      (fun r_e ↦ (Δ / (2 * K)) * ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ) /
        bd1DFirstEigenvalue r_e)
      Filter.atTop (nhds 0) := by
    have hmul : (fun r_e ↦ (Δ / (2 * K)) *
        ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ) / bd1DFirstEigenvalue r_e) =
        fun r_e ↦ Δ * ((1 / (2 * K)) *
          ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ) / bd1DFirstEigenvalue r_e) := by
      funext r_e
      ring
    rw [hmul]
    simpa using tendsto_const_nhds.mul (tendsto_bd1D_coeff_div_eigenvalue hK hτ)
  refine tendsto_bd1D_radius_aux hΔ
    (fun r_e ↦ (Δ / (2 * K)) * ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ))
    R_bd hc_tendsto ?_
  filter_upwards [hR] with r_e ⟨hmem, heq⟩
  refine ⟨hmem, ?_⟩
  unfold bd1DTranscendentalEqScaled at heq
  linarith [mul_assoc (Real.sin (bd1DFirstEigenvalue r_e * R_bd r_e))
    (Δ / (2 * K)) ((Real.exp (-(bd1DFirstEigenvalue r_e) ^ 2 * τ) - 1) / τ)]

end Papers.arxiv_2309_05372

end
