module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Khemraj Shukla, Vivek Oommen, Ahmad Peyvan, Michael Penwarden, Luis Bravo, Anindya Ghoshal,
Robert M. Kirby, and George Em Karniadakis, "Deep neural operators can serve as accurate surrogates
for shape optimization: A case study for airfoils", arXiv:2302.00807 (v1),
https://arxiv.org/abs/2302.00807v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2302_00807.AerodynamicsAndOpt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Statement Counterexamples and Repairs for `arXiv:2302.00807v1`

Formal verification of five mathematical statement discrepancies in the compiled LaTeX source of
Shukla, Oommen, Peyvan, Penwarden, Bravo, Ghoshal, Kirby, and Karniadakis, *Deep neural operators
can serve as accurate surrogates for shape optimization: A case study for airfoils*
(`arXiv:2302.00807v1`), with explicit counterexamples on genuine aerodynamic and geometric carriers
satisfying all standing assumptions of the paper together with their sharp repaired theorems:

1. **NACA 4-digit thickness quartic symbol and omitted camber junction** (`methodology.tex`,
   Section 2.1.1, Eq. `\eqref{eq:y_t}` line 20 & lines 22–25):
   - Eq. `\eqref{eq:y_t}` prints $a_x x^4$ with an undefined symbol $a_x$ instead of $a_4 x^4$
     ($a_4 = -0.1015$ on line 30); for any $t \ne 0$ and $a_x \ne a_4$, the trailing-edge
     thickness at $x = 1$ disagrees with $\frac{21}{2000} t$
     (`erratum1a_thickness_coeff_counterexample`).
   - The piecewise camber line $y_c(x)$ specifies only $x < p$ and $x > p$, omitting $x = p$; any
     junction value $y_0 \ne m$ yields a jump discontinuity at $x = p$ for $m > 0, 0 < p < 1$
     (`erratum1b_camber_junction_counterexample`), whereas $y_c(p) = m$ yields global $C^1$
     regularity (`erratum1b_camber_repaired_c1`).
2. **Swapped Lift/Drag coordinate axes and inverted pressure sign** (`methodology.tex`,
   Section 2.2.3, Eqs. `\eqref{eq:lift}`–`\eqref{eq:drag}`, lines 133–134, `fig:integral`):
   - Eqs. `\eqref{eq:lift}`–`\eqref{eq:drag}` assign $L = \int dF_x$ and $D = \int dF_y$ with
     $+p\,\overrightarrow{n}$ under the outward normal convention (`fig:integral`), which gives
     $D_{\mathrm{paper}} = 0$ and $L_{\mathrm{paper}} > 0$ on symmetric zero-angle-of-attack viscous
     flow and negative vertical pressure force under positive lower-over-upper pressure difference
     (`erratum2_lift_drag_counterexample`), repaired by `discreteDrag` ($F_x$) and `discreteLift`
     ($F_y$) with inward traction $-p\,\overrightarrow{n}$ (`erratum2_lift_drag_repaired`).
3. **Inequivalence of speed normal derivative, tangential velocity normal derivative, and
   Newtonian wall shear stress** (`methodology.tex`, Section 2.2.3, Eqs. `\eqref{eq:wss}`,
   `\eqref{eq:fd}`, `\eqref{eq:ad}`, lines 132 & 137–148, `fig:integral`):
   - For smooth planar flows without wall no-slip (such as DeepONet surface predictions discussed
     in `results.tex` line 36), the speed derivative $\partial \|\mathbf{u}\|_2 / \partial n$,
     the tangential-velocity normal derivative $\partial U_t / \partial n$ in Eq. `\eqref{eq:ad}`,
     and the Cauchy Newtonian tangential traction $\overrightarrow{t}^T \boldsymbol{\tau}
     \overrightarrow{n} / \mu = \partial U_t / \partial n + \partial U_n / \partial t$ are
     pairwise distinct, and clockwise segment orientation reverses $(v_y - u_x)$ to $(u_x - v_y)$
     (`erratum3_wall_shear_counterexamples`, repaired in `erratum3_wall_shear_repaired`).
4. **Swapped optimal design coordinates and empty printed $p$-interval** (`results.tex`,
   Section 3.2, lines 62 & 98):
   - Line 98 prints $(m_*, p_*) = (0.2, 0.067)$, placing $(p, m) = (0.067, 0.2)$ outside
     $[0.2, 0.5] \times [0, 0.09]$, and line 62 prints the $p$-interval as $[p_{\min}, m_{\max}] =
     [0.2, 0.09] = \emptyset$ (`erratum4_swapped_optimum_counterexample`,
     `erratum4_empty_p_interval`, repaired in `erratum4_repaired_optimum`).
5. **Double-counted Reynolds number $1/\mathrm{Re}$ factor in viscous fluxes** (`methodology.tex`,
   Section 2.1.3, Eqs. `\eqref{eq-system}` and `\eqref{eq:mu}`, lines 78–92):
   - Eq. `\eqref{eq-system}` places an outer $1/\mathrm{Re}$ factor on the viscous and
     heat-conduction fluxes while Eq. `\eqref{eq:mu}` includes a second $1/\mathrm{Re}$ inside
     $\mu = \frac{T^{3/2}}{\mathrm{Re}}\frac{1 + C/T_\infty}{T + C/T_\infty}$, scaling viscous
     fluxes by $1/\mathrm{Re}^2$ ($1/250{,}000 \ne 1/500$ at $T = 1$, $\mathrm{Re} = 500$;
     `paperRawDoubleReViscousFactor`, `erratum5_reynolds_double_count_counterexample`), repaired
     using canonical dimensionless `sutherlandViscosity` ($\mu(1) = 1$) in Eq. `\eqref{eq-system}`
     and `effectiveSutherlandViscosity` ($\mu_{\mathrm{eff}} = \mu / \mathrm{Re}$) for wall shear
     (`erratum5_reynolds_repaired`).

## Main declarations

* `rawThicknessWithQuartic`, `rawThicknessWithQuartic_def`,
  `erratum1a_thickness_coeff_counterexample`, `rawCamberWithJunctionVal`,
  `rawCamberWithJunctionVal_def`, `erratum1b_camber_junction_counterexample`,
  `erratum1b_camber_repaired_c1`
* `paperRawLift`, `paperRawLift_def`, `paperRawDrag`, `paperRawDrag_def`,
  `erratum2_lift_drag_counterexample`, `erratum2_lift_drag_repaired`
* `erratum3_wall_shear_counterexamples`, `erratum3_wall_shear_repaired`
* `erratum4_swapped_optimum_counterexample`, `erratum4_empty_p_interval`,
  `erratum4_repaired_optimum`
* `paperRawDoubleReViscousFactor`, `paperRawDoubleReViscousFactor_def`,
  `erratum5_reynolds_double_count_counterexample`, `erratum5_reynolds_repaired`

## Source correspondence

From `arXiv:2302.00807v1`:
* `methodology.tex` (lines 20, 22–25, ): Erratum 1.
* `methodology.tex` (lines 133–134, , , ):
  Erratum 2.
* `methodology.tex` (lines 132, 137–148, , , ,
  ): Erratum 3.
* `results.tex` (lines 62, 98, ): Erratum 4.
* `methodology.tex` (lines 78–92, , ): Erratum 5.

## Formalization Notes

See `Papers/arxiv_2302_00807/README.md` (`## Formalization Notes`) for the full prose
documentation corresponding to each counterexample and repair in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00807

open Filter Topology CompressibleNavierStokes Quadrature
open scoped InnerProductSpace Matrix

/-! ### Erratum 1: NACA 4-Digit Quartic Coefficient Symbol and Omitted Camber Junction -/

section Erratum1

/-- Unrepaired NACA 4-digit half-thickness formula with free quartic coefficient `ax`
representing the printed `a_x x^4` term in `methodology.tex` line 20. -/
def rawThicknessWithQuartic (t ax x : ℝ) : ℝ :=
  (t / 0.2) * (nacaA0 * Real.sqrt x + nacaA1 * x + nacaA2 * x ^ 2 + nacaA3 * x ^ 3 + ax * x ^ 4)

/-- Definitional formula for `rawThicknessWithQuartic`. -/
theorem rawThicknessWithQuartic_def (t ax x : ℝ) :
    rawThicknessWithQuartic t ax x =
      (t / 0.2) *
        (nacaA0 * Real.sqrt x + nacaA1 * x + nacaA2 * x ^ 2 + nacaA3 * x ^ 3 + ax * x ^ 4) := rfl

/-- Counterexample for Erratum 1A (`methodology.tex`, line 20): for any nonzero thickness `t ≠ 0`
and any quartic coefficient `ax ≠ nacaA4` (in particular `ax = 0` on `t = 0.15`), the trailing-edge
half-thickness at `x = 1` disagrees with `nacaThickness t 1 = (21 / 2000) * t`. -/
theorem erratum1a_thickness_coeff_counterexample :
    (∀ {t ax : ℝ}, t ≠ 0 → ax ≠ nacaA4 → rawThicknessWithQuartic t ax 1 ≠ nacaThickness t 1) ∧
    (rawThicknessWithQuartic 0.15 0 1 = 0.0777 ∧
      nacaThickness 0.15 1 = 0.001575 ∧
      rawThicknessWithQuartic 0.15 0 1 ≠ nacaThickness 0.15 1) := by
  have ha0 : nacaA0 = 0.2969 := rfl
  have ha1 : nacaA1 = -0.1260 := rfl
  have ha2 : nacaA2 = -0.3516 := rfl
  have ha3 : nacaA3 = 0.2843 := rfl
  have ha4 : nacaA4 = -0.1015 := rfl
  refine ⟨fun {t ax} ht hax hEq ↦ ?_, ?_⟩
  · rw [rawThicknessWithQuartic_def, nacaThickness_one] at hEq
    have hdiff :
        (t / 0.2) * (nacaA0 * Real.sqrt 1 + nacaA1 * 1 + nacaA2 * 1 ^ 2 + nacaA3 * 1 ^ 3 +
            ax * 1 ^ 4) - (21 / 2000 : ℝ) * t =
          5 * t * (ax - nacaA4) := by
      norm_num [ha0, ha1, ha2, ha3, ha4, Real.sqrt_one]
      ring
    have hmul : 5 * t * (ax - nacaA4) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h5t | hax'
    · exact ht (by linarith)
    · exact hax (sub_eq_zero.mp hax')
  · refine ⟨?_, ?_, ?_⟩
    · rw [rawThicknessWithQuartic_def]
      norm_num [ha0, ha1, ha2, ha3, Real.sqrt_one]
    · rw [nacaThickness_one]
      norm_num
    · rw [rawThicknessWithQuartic_def, nacaThickness_one]
      norm_num [ha0, ha1, ha2, ha3, ha4, Real.sqrt_one]

/-- Unrepaired piecewise camber line leaving the junction value at `x = p` equal to `y₀`
(`methodology.tex`, lines 22–25). -/
def rawCamberWithJunctionVal (m p y₀ x : ℝ) : ℝ :=
  if x < p then (m / p ^ 2) * (2 * p * x - x ^ 2)
  else if p < x then (m / (1 - p) ^ 2) * (1 - 2 * p + 2 * p * x - x ^ 2)
  else y₀

/-- Definitional formula for `rawCamberWithJunctionVal`. -/
theorem rawCamberWithJunctionVal_def (m p y₀ x : ℝ) :
    rawCamberWithJunctionVal m p y₀ x =
      if x < p then (m / p ^ 2) * (2 * p * x - x ^ 2)
      else if p < x then (m / (1 - p) ^ 2) * (1 - 2 * p + 2 * p * x - x ^ 2)
      else y₀ := rfl

private lemma rawCamberWithJunctionVal_discontinuous {m p y₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy₀ : y₀ ≠ m) :
    (∀ x ≠ p, rawCamberWithJunctionVal m p y₀ x = nacaCamber m p x) ∧
    Filter.Tendsto (rawCamberWithJunctionVal m p y₀) (𝓝[≠] p) (𝓝 m) ∧
    ¬ ContinuousAt (rawCamberWithJunctionVal m p y₀) p := by
  have hagree : ∀ x ≠ p, rawCamberWithJunctionVal m p y₀ x = nacaCamber m p x := by
    intro x hxp
    rw [rawCamberWithJunctionVal_def]
    split_ifs with hlt hgt
    · exact (nacaCamber_of_le hlt.le).symm
    · exact (nacaCamber_of_ge hp0 hp1 hgt.le).symm
    · exact False.elim (hxp (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)))
  have htend : Filter.Tendsto (rawCamberWithJunctionVal m p y₀) (𝓝[≠] p) (𝓝 m) := by
    have hcont : Filter.Tendsto (nacaCamber m p) (𝓝[≠] p) (𝓝 m) := by
      have h0 := ((continuous_nacaCamber (m := m) hp0 hp1).continuousAt (x := p)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({p}ᶜ : Set ℝ)))
      rwa [nacaCamber_at_p hp0 hp1] at h0
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hagree x hx).symm
  refine ⟨hagree, htend, fun hcontAt ↦ ?_⟩
  have htend_val :
      Filter.Tendsto (rawCamberWithJunctionVal m p y₀) (𝓝[≠] p)
        (𝓝 (rawCamberWithJunctionVal m p y₀ p)) :=
    hcontAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : rawCamberWithJunctionVal m p y₀ p = m :=
    tendsto_nhds_unique htend_val htend
  have hval : rawCamberWithJunctionVal m p y₀ p = y₀ := by
    simp [rawCamberWithJunctionVal_def]
  exact hy₀ (hval.symm.trans heq)

/-- Counterexample for Erratum 1B (`methodology.tex`, lines 22–25): for any cambered airfoil with
`0 < p < 1` and any junction value `y₀ ≠ m` (in particular on `optimalAirfoilSpec` with
`m = 0.067, p = 0.2, y₀ = 0`), `rawCamberWithJunctionVal m p y₀` agrees with `nacaCamber m p` away
from `p` and approaches `m` along `𝓝[≠] p`, yet fails to be continuous at `x = p`. -/
theorem erratum1b_camber_junction_counterexample {m p y₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy₀ : y₀ ≠ m) :
    ((∀ x ≠ p, rawCamberWithJunctionVal m p y₀ x = nacaCamber m p x) ∧
      Filter.Tendsto (rawCamberWithJunctionVal m p y₀) (𝓝[≠] p) (𝓝 m) ∧
      ¬ ContinuousAt (rawCamberWithJunctionVal m p y₀) p) ∧
    (¬ ContinuousAt
      (rawCamberWithJunctionVal optimalAirfoilSpec.maxCamber optimalAirfoilSpec.camberPos 0)
      optimalAirfoilSpec.camberPos ∧
      rawCamberWithJunctionVal optimalAirfoilSpec.maxCamber optimalAirfoilSpec.camberPos 0
        optimalAirfoilSpec.camberPos = 0 ∧
      nacaCamber optimalAirfoilSpec.maxCamber optimalAirfoilSpec.camberPos
        optimalAirfoilSpec.camberPos = 0.067) := by
  have hopt : optimalAirfoilSpec = ⟨0.15, 0.2, 0.067⟩ := rfl
  refine ⟨rawCamberWithJunctionVal_discontinuous hp0 hp1 hy₀, ?_, ?_, ?_⟩
  · rw [hopt]
    exact (rawCamberWithJunctionVal_discontinuous (m := 0.067) (p := 0.2) (y₀ := 0)
      (by norm_num) (by norm_num) (by norm_num)).2.2
  · rw [hopt, rawCamberWithJunctionVal_def]
    norm_num
  · rw [hopt, nacaCamber_at_p (by norm_num) (by norm_num)]

/-- Sharp repair for Erratum 1A–1B: substituting `ax = nacaA4` recovers `nacaThickness`, and
setting `y₀ = m` recovers `nacaCamber`, which is globally `HasDerivAt` (hence continuous) on all
of `ℝ`, including across the junction `x = p`. -/
theorem erratum1b_camber_repaired_c1 {m p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    rawThicknessWithQuartic optimalAirfoilSpec.thickness nacaA4 1 =
      (21 / 2000 : ℝ) * optimalAirfoilSpec.thickness ∧
    rawCamberWithJunctionVal m p m = nacaCamber m p ∧
    (∀ x : ℝ, HasDerivAt (nacaCamber m p) (nacaCamberSlope m p x) x) := by
  refine ⟨?_, ?_, hasDerivAt_nacaCamber hp0 hp1⟩
  · rw [rawThicknessWithQuartic_def, ← nacaThickness_def, nacaThickness_one]
  · ext x
    rw [rawCamberWithJunctionVal_def]
    split_ifs with hlt hgt
    · exact (nacaCamber_of_le hlt.le).symm
    · exact (nacaCamber_of_ge hp0 hp1 hgt.le).symm
    · obtain rfl : x = p := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      exact (nacaCamber_at_p hp0 hp1).symm

end Erratum1

/-! ### Erratum 2: Swapped Lift/Drag Axes and Inverted Pressure Normal Sign -/

section Erratum2

/-- Unrepaired lift formula from `methodology.tex` line 133, assigning the streamwise $x$-force
with outward-normal $+p\,\overrightarrow{n}_x$ sign to Lift. -/
def paperRawLift {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, (pField k * (panels k).normal 0 + tauWField k * (panels k).tangent 0) * (panels k).ds

/-- Definitional formula for `paperRawLift`. -/
theorem paperRawLift_def {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) :
    paperRawLift panels pField tauWField =
      ∑ k : Fin N,
        (pField k * (panels k).normal 0 + tauWField k * (panels k).tangent 0) * (panels k).ds :=
  rfl

/-- Unrepaired drag formula from `methodology.tex` line 134, assigning the cross-stream $y$-force
with outward-normal $+p\,\overrightarrow{n}_y$ sign to Drag. -/
def paperRawDrag {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, (pField k * (panels k).normal 1 + tauWField k * (panels k).tangent 1) * (panels k).ds

/-- Definitional formula for `paperRawDrag`. -/
theorem paperRawDrag_def {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) :
    paperRawDrag panels pField tauWField =
      ∑ k : Fin N,
        (pField k * (panels k).normal 1 + tauWField k * (panels k).tangent 1) * (panels k).ds :=
  rfl

/-- Counterexample for Erratum 2 (`methodology.tex`, lines 133–134, `fig:integral`):
across upper/lower `Quadrature.SurfacePanel` elements with outward normals `(0, 1)` and `(0, -1)`
and downstream tangents `(1, 0)`:
1. Under symmetric zero-AoA viscous flow (`p = 2`, `τ_w = 0.05 > 0`), `paperRawDrag = 0` (making
   `L / D` divide by zero) and `paperRawLift = 0.1 > 0`, whereas physical `discreteDrag = 0.1 > 0`
   and `discreteLift = 0`.
2. Under higher lower-surface pressure (`pUpper = 1 < 3 = pLower`, `τ_w = 0`), the outward-normal
   $+p\,\overrightarrow{n}_y$ formula produces negative vertical force `-2 < 0`, opposite in sign to
   physical lift `discreteLift = 2 > 0`. -/
theorem erratum2_lift_drag_counterexample :
    let uPanel : SurfacePanel :=
      { midpoint := !₂[0.5, 0.1], normal := !₂[0, 1], tangent := !₂[1, 0], ds := 1,
        ds_nonneg := zero_le_one,
        norm_normal := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
        norm_tangent := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
        ortho := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp }
    let lPanel : SurfacePanel :=
      { midpoint := !₂[0.5, -0.1], normal := !₂[0, -1], tangent := !₂[1, 0], ds := 1,
        ds_nonneg := zero_le_one,
        norm_normal := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
        norm_tangent := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
        ortho := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp }
    let panels := ![uPanel, lPanel]
    (paperRawDrag panels ![2, 2] ![0.05, 0.05] = 0 ∧
      paperRawLift panels ![2, 2] ![0.05, 0.05] = 0.1 ∧
      discreteLift panels ![2, 2] ![0.05, 0.05] = 0 ∧
      discreteDrag panels ![2, 2] ![0.05, 0.05] = 0.1) ∧
    (paperRawDrag panels ![1, 3] ![0, 0] = -2 ∧
      discreteLift panels ![1, 3] ![0, 0] = 2) := by
  intro uPanel lPanel panels
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [paperRawDrag_def, Fin.sum_univ_two]
    simp [panels, uPanel, lPanel]
  · rw [paperRawLift_def, Fin.sum_univ_two]
    simp [panels, uPanel, lPanel]
    norm_num
  · simp [discreteLift_def, boundaryLift_def, boundaryForce_def, panels, uPanel, lPanel]
  · simp [discreteDrag_def, boundaryDrag_def, boundaryForce_def, panels, uPanel, lPanel]
    norm_num
  · rw [paperRawDrag_def, Fin.sum_univ_two]
    simp [panels, uPanel, lPanel]
    norm_num
  · simp [discreteLift_def, boundaryLift_def, boundaryForce_def, panels, uPanel, lPanel]
    norm_num

/-- Sharp repair for Erratum 2: for spatial pressure and shear fields `(p, τw)` and horizontal
opposing panels `uPanel, lPanel : SurfacePanel` of positive arc length `ds`, higher lower-surface
midpoint pressure (`p uPanel.midpoint < p lPanel.midpoint`) yields strictly positive `discreteLift`,
witnessed concretely at `p !₂[0.5, 0.1] = 1 < 3 = p !₂[0.5, -0.1]` where `discreteLift = 2 > 0`. -/
theorem erratum2_lift_drag_repaired
    (p τw : EuclideanSpace ℝ (Fin 2) → ℝ) (uPanel lPanel : SurfacePanel) {ds : ℝ}
    (hds : 0 < ds) (hu_ds : uPanel.ds = ds) (hl_ds : lPanel.ds = ds)
    (hu_norm : uPanel.normal = !₂[0, 1]) (hu_tang : uPanel.tangent = !₂[1, 0])
    (hl_norm : lPanel.normal = !₂[0, -1]) (hl_tang : lPanel.tangent = !₂[1, 0])
    (hp : p uPanel.midpoint < p lPanel.midpoint) :
    0 < discreteLift ![uPanel, lPanel]
      (fun k ↦ p (![uPanel, lPanel] k).midpoint)
      (fun k ↦ τw (![uPanel, lPanel] k).midpoint) ∧
    (let uW : SurfacePanel :=
      { midpoint := !₂[0.5, 0.1], normal := !₂[0, 1], tangent := !₂[1, 0], ds := 1,
        ds_nonneg := zero_le_one,
        norm_normal := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
        norm_tangent := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
        ortho := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp }
     let lW : SurfacePanel :=
      { midpoint := !₂[0.5, -0.1], normal := !₂[0, -1], tangent := !₂[1, 0], ds := 1,
        ds_nonneg := zero_le_one,
        norm_normal := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
        norm_tangent := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
        ortho := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp }
     let pW : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 - 10 * x 1
     let τW : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
     pW !₂[0.5, 0.1] = 1 ∧ pW !₂[0.5, -0.1] = 3 ∧
       discreteLift ![uW, lW]
         (fun k ↦ pW (![uW, lW] k).midpoint)
         (fun k ↦ τW (![uW, lW] k).midpoint) = 2 ∧
       0 < discreteLift ![uW, lW]
         (fun k ↦ pW (![uW, lW] k).midpoint)
         (fun k ↦ τW (![uW, lW] k).midpoint)) := by
  have hu_pos : 0 < uPanel.ds := hu_ds.symm ▸ hds
  have hds_eq : lPanel.ds = uPanel.ds := hl_ds.trans hu_ds.symm
  refine ⟨discreteLift_pos_of_pressureDiff p τw uPanel lPanel
    hu_pos hds_eq hu_norm hu_tang hl_norm hl_tang hp, ?_⟩
  intro uW lW pW τW
  have hp1 : pW !₂[0.5, 0.1] = 1 := by norm_num [pW]
  have hp2 : pW !₂[0.5, -0.1] = 3 := by norm_num [pW]
  have hlift :
      discreteLift ![uW, lW]
        (fun k ↦ pW (![uW, lW] k).midpoint)
        (fun k ↦ τW (![uW, lW] k).midpoint) = 2 := by
    simp [discreteLift_def, boundaryLift_def, boundaryForce_def, uW, lW, pW, τW]
    norm_num
  exact ⟨hp1, hp2, hlift, by linarith⟩

end Erratum2

/-! ### Erratum 3: Speed Derivative, Tangential-Velocity Gradient, and Wall Shear Stress -/

section Erratum3

/-- Counterexamples for Erratum 3 (`methodology.tex`, lines 132 & 137–148, `fig:integral`):
1. **Flow-speed normal derivative $\ne$ `adTangentialNormalDeriv`**: for `(u, v)(x, y) = (y, 1)` at
   `(0, 0)` and `θ = 0`, the normal derivative of flow speed `√(u^2 + v^2)` is `0`, whereas
   `adTangentialNormalDeriv` equals `1`.
2. **Newtonian wall shear traction $\ne \mu \cdot \mathrm{adTangentialNormalDeriv}$ when no-slip
   fails**: for `(u, v)(x, y) = (0, x)` (`ux = 0, uy = 0, vx = 1, vy = 0`) at `θ = 0` and `μ > 0`,
   `adTangentialNormalDeriv 0 0 1 0 0 = 0`, whereas the Newtonian tangential stress
   `dotProduct ![1, 0] (viscousStressMat μ 0 0 1 0 *ᵥ ![0, 1]) = μ ≠ 0`.
3. **Clockwise segment orientation sign reversal**: under clockwise segment inclination angle
   `θ` (`t_cw = unitTangent2D (-θ) = (cos θ, -sin θ)`, outward normal
   `n_cw = leftUnitNormal2D (-θ) = (sin θ, cos θ)`, as on a downward-sloping aft upper surface in
   Fig. `\ref{fig:integral}`), the normal derivative of tangential velocity equals
   `(ux - vy) * sin θ * cos θ - vx * sin^2 θ + uy * cos^2 θ`, which for `(u, v)(x, y) = (x, 0)`
   at `(0, 0)` and `θ = π / 4` gives directional derivative `1 / 2 ≠ -1 / 2 =
   adTangentialNormalDeriv 1 0 0 0 (π / 4)`. -/
theorem erratum3_wall_shear_counterexamples :
    (let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
     let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
     let x₀ : EuclideanSpace ℝ (Fin 2) := 0
     let n := upperUnitNormal 0
     deriv (fun s : ℝ ↦ Real.sqrt (u (x₀ + s • n) ^ 2 + v (x₀ + s • n) ^ 2)) 0 = 0 ∧
     adTangentialNormalDeriv (dxSpatial u x₀) (dySpatial u x₀)
       (dxSpatial v x₀) (dySpatial v x₀) 0 = 1) ∧
    (∀ {μ : ℝ}, 0 < μ →
      adTangentialNormalDeriv 0 0 1 0 0 = 0 ∧
      dotProduct ![Real.cos 0, Real.sin 0]
        (viscousStressMat μ 0 0 1 0 *ᵥ ![-Real.sin 0, Real.cos 0]) = μ) ∧
    (let θ := Real.pi / 4
     let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
     let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
     let x₀ : EuclideanSpace ℝ (Fin 2) := 0
     let t_cw : EuclideanSpace ℝ (Fin 2) := unitTangent2D (-θ)
     let n_cw : EuclideanSpace ℝ (Fin 2) := leftUnitNormal2D (-θ)
     fderiv ℝ (fun y ↦ u y * t_cw 0 + v y * t_cw 1) x₀ n_cw = 1 / 2 ∧
     (1 - 0 : ℝ) * Real.sin θ * Real.cos θ - 0 * Real.sin θ ^ 2 + 0 * Real.cos θ ^ 2 = 1 / 2 ∧
     adTangentialNormalDeriv (dxSpatial u x₀) (dySpatial u x₀)
       (dxSpatial v x₀) (dySpatial v x₀) θ = -(1 / 2) ∧
     adTangentialNormalDeriv 1 0 0 0 θ = -(1 / 2)) := by
  refine ⟨?_, fun {μ} hμ ↦ ?_, ?_⟩
  · intro u v x₀ n
    have hspeed : (fun s : ℝ ↦ Real.sqrt (u (x₀ + s • n) ^ 2 + v (x₀ + s • n) ^ 2)) =
        fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1) := by
      ext s
      simp [u, v, x₀, n]
    have hderiv0 : deriv (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) 0 = 0 := by
      have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).add_const 1
      have hsqrt := hpoly.sqrt (by norm_num)
      simp [hsqrt.deriv]
    have hux : dxSpatial u x₀ = 0 := by
      rw [dxSpatial_def]
      simp [u]
    have huy : dySpatial u x₀ = 1 := by
      rw [dySpatial_def]
      simp [u]
    have hvx : dxSpatial v x₀ = 0 := dxSpatial_const 1 x₀
    have hvy : dySpatial v x₀ = 0 := dySpatial_const 1 x₀
    refine ⟨by rw [hspeed, hderiv0], ?_⟩
    rw [hux, huy, hvx, hvy, adTangentialNormalDeriv_def]
    simp
  · refine ⟨by simp [adTangentialNormalDeriv_def], ?_⟩
    rw [newtonianWallShear_eq_viscousStressMat]
    simp [adTangentialNormalDeriv_def, adNormalTangentialDeriv_def]
  · intro θ u v x₀ t_cw n_cw
    have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hu_eq : u = coord0 := by
      ext y
      simp [u, coord0, EuclideanSpace.inner_single_left]
    have hu_fderiv : fderiv ℝ u x₀ = coord0 := by
      rw [hu_eq]
      exact coord0.fderiv
    have hu_diff : DifferentiableAt ℝ u x₀ := by
      rw [hu_eq]
      exact coord0.differentiableAt
    have hv_diff : DifferentiableAt ℝ v x₀ := differentiableAt_const 0
    have hfdir : fderiv ℝ (fun y ↦ u y * t_cw 0 + v y * t_cw 1) x₀ n_cw =
        adTangentialNormalDeriv (fderiv ℝ u x₀ !₂[1, 0]) (fderiv ℝ u x₀ !₂[0, 1])
          (fderiv ℝ v x₀ !₂[1, 0]) (fderiv ℝ v x₀ !₂[0, 1]) (-θ) := by
      have hfn : (fun y ↦ u y * t_cw 0 + v y * t_cw 1) =
          fun y ↦ u y * Real.cos (-θ) + v y * Real.sin (-θ) := by
        ext y
        simp [t_cw]
      have hn : n_cw = upperUnitNormal (-θ) := rfl
      rw [hfn, hn]
      exact adTangentialNormalDeriv_eq_directional hu_diff hv_diff (-θ)
    have hfux1 : fderiv ℝ u x₀ !₂[1, 0] = 1 := by
      rw [hu_fderiv]
      simp [coord0, EuclideanSpace.inner_single_left]
    have hfux0 : fderiv ℝ u x₀ !₂[0, 1] = 0 := by
      rw [hu_fderiv]
      simp [coord0, EuclideanSpace.inner_single_left]
    have hfv0 : fderiv ℝ v x₀ = 0 := fderiv_const_apply (0 : ℝ)
    have hux : dxSpatial u x₀ = 1 := by
      rw [dxSpatial_def]
      simp [u]
    have huy : dySpatial u x₀ = 0 := by
      rw [dySpatial_def]
      simp [u]
    have hvx : dxSpatial v x₀ = 0 := dxSpatial_const 0 x₀
    have hvy : dySpatial v x₀ = 0 := dySpatial_const 0 x₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfdir, hfux1, hfux0, hfv0, zero_apply, zero_apply, adTangentialNormalDeriv_def,
        Real.sin_neg, Real.cos_neg]
      dsimp only [θ]
      rw [hsin, hcos]
      nlinarith
    · dsimp only [θ]
      rw [hsin, hcos]
      nlinarith
    · rw [hux, huy, hvx, hvy, adTangentialNormalDeriv_def]
      dsimp only [θ]
      rw [hsin, hcos]
      nlinarith
    · rw [adTangentialNormalDeriv_def]
      dsimp only [θ]
      rw [hsin, hcos]
      nlinarith

/-- Sharp repair for Erratum 3: Cauchy's Newtonian tangential stress equals
`μ * (adTangentialNormalDeriv + adNormalTangentialDeriv)`, and collapses to
`μ * adTangentialNormalDeriv` whenever the tangential derivative of normal velocity vanishes
(`adNormalTangentialDeriv ux uy vx vy θ = 0`). -/
theorem erratum3_wall_shear_repaired (μ ux uy vx vy θ : ℝ) :
    dotProduct ![Real.cos θ, Real.sin θ]
        (viscousStressMat μ ux uy vx vy *ᵥ ![-Real.sin θ, Real.cos θ]) =
      μ * (adTangentialNormalDeriv ux uy vx vy θ + adNormalTangentialDeriv ux uy vx vy θ) ∧
    (adNormalTangentialDeriv ux uy vx vy θ = 0 →
      dotProduct ![Real.cos θ, Real.sin θ]
          (viscousStressMat μ ux uy vx vy *ᵥ ![-Real.sin θ, Real.cos θ]) =
        μ * adTangentialNormalDeriv ux uy vx vy θ) :=
  ⟨newtonianWallShear_eq_viscousStressMat μ ux uy vx vy θ,
   newtonianWallShear_eq_of_zero_normalGrad μ ux uy vx vy θ⟩

end Erratum3

/-! ### Erratum 4: Swapped Optimal Design Coordinates and Empty Printed $p$-Interval -/

section Erratum4

/-- Counterexample for Erratum 4A (`results.tex`, line 98): interpreting `(m_*, p_*) = (0.2, 0.067)`
yields `(p, m) = (0.067, 0.2)`, which violates both feasibility constraints (`0.067 < 0.2` and
`0.2 > 0.09`) and lies outside `designParamBox` and `InDesignBox`. -/
theorem erratum4_swapped_optimum_counterexample :
    ((0.067 : ℝ), (0.2 : ℝ)) ∉ designParamBox ∧
    ¬ InDesignBox ⟨0.15, 0.067, 0.2⟩ := by
  rw [mem_designParamBox_iff, inDesignBox_iff]
  constructor <;> norm_num

/-- Counterexample for Erratum 4B (`results.tex`, line 62): the misprinted $p$-interval
`[p_min, m_max] = [0.2, 0.09]` is empty (`Set.Icc (0.2 : ℝ) 0.09 = ∅`). -/
theorem erratum4_empty_p_interval :
    Set.Icc (0.2 : ℝ) 0.09 = ∅ := by
  ext p
  simp only [Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  linarith

/-- Sharp repair for Erratum 4A–4B: the unswapped optimum `(p_*, m_*) = (0.2, 0.067)` lies in the
nonempty feasible region `designParamBox = [0.2, 0.5] × [0, 0.09]`, satisfies `InDesignBox`, and
matches `dakotaAResult` and `optimalAirfoilSpec`. -/
theorem erratum4_repaired_optimum :
    ((0.2 : ℝ), (0.067 : ℝ)) ∈ designParamBox ∧
    InDesignBox optimalAirfoilSpec ∧
    (dakotaAResult.pOpt, dakotaAResult.mOpt) ∈ designParamBox ∧
    (Set.Icc (0.2 : ℝ) 0.5 ×ˢ Set.Icc (0 : ℝ) 0.09).Nonempty :=
  ⟨optimalAirfoil_params_mem_designParamBox,
   inDesignBox_optimalAirfoil,
   table_geo_optim_summary.1.2.2.2.2.1,
   ⟨(0.2, 0.067), by norm_num⟩⟩

end Erratum4

/-! ### Erratum 5: Double-Counted Reynolds Number $1/\mathrm{Re}$ Factor -/

section Erratum5

/-- Unrepaired viscous-flux scaling obtained by literally substituting Eq. `\eqref{eq:mu}`
($\mu_{\mathrm{eff}}(T) = \frac{T^{3/2}}{\mathrm{Re}}\frac{1 + C / T_\infty}{T + C / T_\infty}$)
into the outer $\frac{1}{\mathrm{Re}}$ factor of Eq. `\eqref{eq-system}`
(`methodology.tex`, lines 78–92). -/
def paperRawDoubleReViscousFactor (G : IdealGasParams) (T : ℝ) : ℝ :=
  (1 / G.re) * effectiveSutherlandViscosity G T

/-- Definitional formula for `paperRawDoubleReViscousFactor`. -/
theorem paperRawDoubleReViscousFactor_def (G : IdealGasParams) (T : ℝ) :
    paperRawDoubleReViscousFactor G T = (1 / G.re) * effectiveSutherlandViscosity G T := rfl

/-- Counterexample for Erratum 5 (`methodology.tex`, lines 78–92, Eqs. `\eqref{eq-system}` and
`\eqref{eq:mu}`):
1. Under `paperGasParams` ($\mathrm{Re} = 500$) at $T = 1$, literally substituting Eq.
   `\eqref{eq:mu}` into the outer $1/\mathrm{Re}$ factor of Eq. `\eqref{eq-system}` yields
   `1 / 250000 ≠ 1 / 500 = 1 / paperGasParams.re` (a $500\times$ discrepancy).
2. Generally, for every admissible `G : IdealGasParams` with `G.re ≠ 1` and every $T > 0$,
   `paperRawDoubleReViscousFactor G T ≠ (1 / G.re) * sutherlandViscosity G T`. -/
theorem erratum5_reynolds_double_count_counterexample :
    (paperRawDoubleReViscousFactor paperGasParams 1 = 1 / 250000 ∧
      paperRawDoubleReViscousFactor paperGasParams 1 ≠ 1 / paperGasParams.re) ∧
    (∀ {G : IdealGasParams}, GasParamsAdmissible G → G.re ≠ 1 → ∀ {T : ℝ}, 0 < T →
      paperRawDoubleReViscousFactor G T ≠ (1 / G.re) * sutherlandViscosity G T) := by
  have hpaper : paperGasParams = ⟨7 / 5, 0.5, 500, 0.72, 110.4 / 273.15⟩ := rfl
  refine ⟨⟨?_, ?_⟩, fun {G} hG hre1 {T} hT hEq ↦ ?_⟩
  · rw [paperRawDoubleReViscousFactor_def,
      effectiveSutherlandViscosity_one (by norm_num [hpaper]), hpaper]
    norm_num
  · rw [paperRawDoubleReViscousFactor_def,
      effectiveSutherlandViscosity_one (by norm_num [hpaper]), hpaper]
    norm_num
  · rw [paperRawDoubleReViscousFactor_def, effectiveSutherlandViscosity_def] at hEq
    have hre_pos : 0 < G.re := ((gasParamsAdmissible_iff G).mp hG).2.2.1
    have hre_ne : G.re ≠ 0 := hre_pos.ne'
    have hmu_ne : sutherlandViscosity G T ≠ 0 := (sutherlandViscosity_pos hG hT).ne'
    have h1 : (1 / G.re) * (sutherlandViscosity G T / G.re - sutherlandViscosity G T) = 0 := by
      linarith
    rcases mul_eq_zero.mp h1 with hinv | hsub
    · exact one_div_ne_zero hre_ne hinv
    · have hdiv : sutherlandViscosity G T / G.re = sutherlandViscosity G T := sub_eq_zero.mp hsub
      have hmul : sutherlandViscosity G T = sutherlandViscosity G T * G.re :=
        (div_eq_iff hre_ne).mp hdiv
      have hre_eq : G.re = 1 := mul_left_cancel₀ hmu_ne (by linarith)
      exact hre1 hre_eq

/-- Sharp repair for Erratum 5: factoring the single Reynolds scaling as
`(1 / G.re) * sutherlandViscosity G T = effectiveSutherlandViscosity G T` eliminates the
$1/\mathrm{Re}^2$ double-counting; under `paperGasParams` at $T = 1$,
`sutherlandViscosity paperGasParams 1 = 1`,
`(1 / paperGasParams.re) * sutherlandViscosity paperGasParams 1 = 1 / 500`,
`effectiveSutherlandViscosity paperGasParams 1 = 1 / 500`, and
`(1 / paperGasParams.re) * thermalConductivity paperGasParams` applied to
`sutherlandViscosity paperGasParams 1` equals `1 / 36`. -/
theorem erratum5_reynolds_repaired :
    (∀ (G : IdealGasParams) (T : ℝ),
      (1 / G.re) * sutherlandViscosity G T = effectiveSutherlandViscosity G T) ∧
    sutherlandViscosity paperGasParams 1 = 1 ∧
    (1 / paperGasParams.re) * sutherlandViscosity paperGasParams 1 = 1 / 500 ∧
    effectiveSutherlandViscosity paperGasParams 1 = 1 / 500 ∧
    (1 / paperGasParams.re) *
      thermalConductivity paperGasParams (sutherlandViscosity paperGasParams 1) = 1 / 36 := by
  have hpaper : paperGasParams = ⟨7 / 5, 0.5, 500, 0.72, 110.4 / 273.15⟩ := rfl
  have hmu1 : sutherlandViscosity paperGasParams 1 = 1 :=
    sutherlandViscosity_one (by norm_num [hpaper])
  refine ⟨fun G T ↦ ?_, hmu1, ?_, ?_, ?_⟩
  · rw [effectiveSutherlandViscosity_def]; ring
  · rw [hmu1, hpaper]; norm_num
  · rw [effectiveSutherlandViscosity_one (by norm_num [hpaper]), hpaper]
  · rw [hmu1, thermalConductivity_def, gasConstant_def, hpaper]; norm_num

end Erratum5

end Papers.arxiv_2302_00807

end
