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

public import PaperLib.Analysis.PDE.CompressibleNavierStokes.PlanarSystem
public import PaperLib.NumericalAnalysis.DeepOperator.Defs

/-!
# Shared Definitions, Parameter Specifications, and Domains for `arXiv:2302.00807v1`

Canonical paper-specific parameter specifications, NACA 4-digit constants, feasible design box,
train–test split record, nested computational domains $\Omega_W \subset \Omega_T \subset \Omega_S$,
wake history probes, four-field `DeepOperator.DeepONet` bundle, and benchmark tables for
Shukla et al., *Deep neural operators can serve as accurate surrogates for shape optimization:
A case study for airfoils* (`arXiv:2302.00807v1`), built over `PaperLib` carriers inside
`namespace Papers.arxiv_2302_00807`.

## Source correspondence

From `arXiv:2302.00807v1`:
* `methodology.tex` (Sections 2.1.1–2.1.3, 2.2.1–2.2.3, Table `table:hyperp`).
* `results.tex` (Sections 3.1–3.2, Tables `table: DeepONet results` and `tb:cost_compar`).
* `appendix.tex` (Appendix A.1–A.2, Tables `tb:liftdrag` and `tb:geo_optim`,
  Fig. `fig:historypoints`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00807

/-! ### 1. NACA 4-Digit Airfoil Constants, Specifications, and Design Box -/

/-- Leading-edge square-root thickness coefficient $a_0 = 0.2969$ for NACA 4-digit airfoils. -/
def nacaA0 : ℝ := 0.2969

/-- Linear thickness coefficient $a_1 = -0.1260$ for NACA 4-digit airfoils. -/
def nacaA1 : ℝ := -0.1260

/-- Quadratic thickness coefficient $a_2 = -0.3516$ for NACA 4-digit airfoils. -/
def nacaA2 : ℝ := -0.3516

/-- Cubic thickness coefficient $a_3 = 0.2843$ for NACA 4-digit airfoils. -/
def nacaA3 : ℝ := 0.2843

/-- Quartic trailing-edge thickness coefficient $a_4 = -0.1015$ for NACA 4-digit airfoils. -/
def nacaA4 : ℝ := -0.1015

/-- Geometric parameter specification $\xi_g = (t, p, m)$ of a NACA 4-digit airfoil with unit
chord, where `thickness` is $t$, `camberPos` is $p$, and `maxCamber` is $m$. -/
@[ext]
structure NacaAirfoilSpec where
  /-- Maximum thickness-to-chord ratio $t$. -/
  thickness : ℝ
  /-- Chordwise position $p$ of maximum camber. -/
  camberPos : ℝ
  /-- Maximum camber-to-chord ratio $m$. -/
  maxCamber : ℝ

/-- Admissibility condition for a NACA 4-digit airfoil specification: positive thickness $t > 0$,
nonnegative maximum camber $m \ge 0$, and either zero camber $m = 0$ (symmetric airfoil) or
interior maximum-camber location $0 < p < 1$. -/
def NacaAdmissible (A : NacaAirfoilSpec) : Prop :=
  0 < A.thickness ∧ 0 ≤ A.maxCamber ∧ (A.maxCamber = 0 ∨ (0 < A.camberPos ∧ A.camberPos < 1))

/-- Design parameter box predicate from the airfoil shape optimization study: fixed thickness
$t = 0.15$, maximum-camber location $p \in [0.2, 0.5]$, and maximum camber $m \in [0, 0.09]$. -/
def InDesignBox (A : NacaAirfoilSpec) : Prop :=
  A.thickness = 0.15 ∧ 0.2 ≤ A.camberPos ∧ A.camberPos ≤ 0.5 ∧
    0 ≤ A.maxCamber ∧ A.maxCamber ≤ 0.09

/-- Symmetric NACA 0020 benchmark airfoil ($t = 0.20, p = 0, m = 0$) used for solver
cross-verification (`appendix.tex` line 43). -/
def naca0020Spec : NacaAirfoilSpec := ⟨0.20, 0, 0⟩

/-- Cambered NACA 4402 benchmark airfoil ($t = 0.02, p = 0.4, m = 0.04$) used for aerodynamic
force validation (`appendix.tex` line 43). -/
def naca4402Spec : NacaAirfoilSpec := ⟨0.02, 0.4, 0.04⟩

/-- Test-set NACA 7315 benchmark airfoil ($t = 0.15, p = 0.3, m = 0.07$, `results.tex` line 32). -/
def naca7315Spec : NacaAirfoilSpec := ⟨0.15, 0.3, 0.07⟩

/-- Optimal airfoil specification ($t = 0.15, p = 0.2, m = 0.067$) maximizing lift-to-drag ratio
over the design parameter box (`results.tex` line 98, Table `tb:geo_optim`). -/
def optimalAirfoilSpec : NacaAirfoilSpec := ⟨0.15, 0.2, 0.067⟩

/-- Feasible design parameter box $[0.2, 0.5] \times [0.0, 0.09]$ for $(p, m)$. -/
def designParamBox : Set (ℝ × ℝ) :=
  Set.Icc (0.2 : ℝ) 0.5 ×ˢ Set.Icc (0 : ℝ) 0.09

/-- Canonical index equivalence `Fin 40 ⊕ Fin 10 ≃ Fin 50` partitioning the $50$-sample airfoil
dataset into $40$ training samples and $10$ testing samples. -/
def trainTestSumEquiv : Fin 40 ⊕ Fin 10 ≃ Fin 50 := finSumFinEquiv

/-- Partitioned dataset of $50$ parameter pairs $(p, m) \in [0.2, 0.5] \times [0, 0.09]$ split
into $40$ training samples and $10$ testing samples with non-overlapping sample families. -/
@[ext]
structure TrainTestSplit where
  /-- Training parameter samples indexed by `Fin 40`. -/
  train : Fin 40 → ℝ × ℝ
  /-- Testing parameter samples indexed by `Fin 10`. -/
  test : Fin 10 → ℝ × ℝ
  /-- All training parameter pairs lie in `designParamBox`. -/
  train_mem : ∀ i, train i ∈ designParamBox
  /-- All testing parameter pairs lie in `designParamBox`. -/
  test_mem : ∀ j, test j ∈ designParamBox
  /-- Training and testing sample index families do not overlap. -/
  disjoint : ∀ i j, train i ≠ test j

/-! ### 2. Nested Computational Domains and Wake History Probes -/

/-- Full CFD simulation domain $\Omega_S = [-3, 11] \times [-3, 3]$ for the 2D compressible
Navier–Stokes solver (`methodology.tex` line 101, Fig. `fig:mesh`). -/
def fullFlowDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-3 : ℝ) 11 ∧ x 1 ∈ Set.Icc (-3 : ℝ) 3}

/-- DeepONet training subdomain $\Omega_T = [-1, 6] \times [-1, 1]$ extracted from $\Omega_S$
(`methodology.tex` line 48, Fig. `fig:mesh`). -/
def trainingSubdomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 6 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Mesh-refinement and near-wake subdomain $\Omega_W = [-0.2, 1.4] \times [-0.4, 0.4]$ enclosing
the airfoil and trailing-edge wake (`methodology.tex` line 54, Fig. `fig:mesh`). -/
def wakeRefinementDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-0.2 : ℝ) 1.4 ∧ x 1 ∈ Set.Icc (-0.4 : ℝ) 0.4}

/-- Admissibility predicate for a six-probe wake history array downstream of the unit-chord
airfoil trailing edge inside $\Omega_S$ (`appendix.tex` line 4, Fig. `fig:historypoints`). -/
def ValidWakeProbes (probes : Fin 6 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Function.Injective probes ∧ ∀ k : Fin 6, probes k ∈ fullFlowDomain ∧ 1 < probes k 0

/-- Illustrative six-probe wake history array satisfying `ValidWakeProbes` (note: `appendix.tex`
line 4 and Fig. `fig:historypoints` depict six wake probe locations schematically without
printing numerical coordinates). -/
def sampleWakeHistoryProbes : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![1.5, 0.1]
  | ⟨1, _⟩ => WithLp.toLp 2 ![2.5, 0.0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![4.0, 0.15]
  | ⟨3, _⟩ => WithLp.toLp 2 ![6.0, 0.0]
  | ⟨4, _⟩ => WithLp.toLp 2 ![8.0, 0.2]
  | ⟨5, _⟩ => WithLp.toLp 2 ![10.0, 0.0]

/-! ### 3. Flow Parameters and Aerodynamic Force Coefficients -/

/-- Subsonic viscous air parameters for `methodology.tex` line 101 ($\mathrm{Ma} = 0.5$,
$\mathrm{Re} = 500$, $\mathrm{Pr} = 0.72$), completed with standard diatomic ideal-air
constants $\gamma = 7 / 5$ and $C / T_\infty = 110.4 / 273.15$. -/
def paperGasParams : CompressibleNavierStokes.IdealGasParams :=
  ⟨7 / 5, 0.5, 500, 0.72, 110.4 / 273.15⟩

/-- Canonical zero-angle-of-attack freestream state $(\rho_\infty, u_\infty, v_\infty, T_\infty) =
(1, 1, 0, 1)$ (`methodology.tex` line 101). -/
def paperFreestream : CompressibleNavierStokes.FreestreamState := ⟨1, 1, 0, 1⟩

/-- Aerodynamic drag and lift force coefficients $(C_d, C_l)$ for two-dimensional airfoil flow. -/
@[ext]
structure AerodynamicCoeffs where
  /-- Drag coefficient $C_d$. -/
  cd : ℝ
  /-- Lift coefficient $C_l$. -/
  cl : ℝ

/-- Aerodynamic lift-to-drag ratio $C_l / C_d$. -/
def liftToDrag (c : AerodynamicCoeffs) : ℝ := c.cl / c.cd

/-- Nektar++ DGSEM compressible flow solver result for NACA4402 at $\mathrm{Ma} = 0.5$,
$\mathrm{Re} = 500$, $\mathrm{AoA} = 0^\circ$ (`appendix.tex` Table `tb:liftdrag`):
$C_d = 0.1050$, $C_l = 0.1700$. -/
def naca4402NektarCoeffs : AerodynamicCoeffs := ⟨0.1050, 0.1700⟩

/-- Kunz incompressible reference result for NACA4402 ($\mathrm{Re} = 1000$, `appendix.tex`
Table `tb:liftdrag`): $C_d = 0.1032$, $C_l = 0.1852$. -/
def naca4402KunzRefCoeffs : AerodynamicCoeffs := ⟨0.1032, 0.1852⟩

/-- Symmetric NACA0020 zero-angle-of-attack baseline coefficients ($C_l = 0$ by symmetry). -/
def naca0020BaselineCoeffs (cd : ℝ) : AerodynamicCoeffs := ⟨cd, 0⟩

/-! ### 4. Four-Field DeepONet Bundle, Error Metrics, and Optimization Tables -/

/-- Bundle of four independent `DeepOperator.DeepONet` surrogates $(\mathcal{G}^p, \mathcal{G}^u,
\mathcal{G}^v, \mathcal{G}^\rho)$ predicting non-dimensional pressure $p$, $x$-velocity $u$,
$y$-velocity $v$, and density $\rho$ on planar coordinates $\mathbb{R}^2$ from a shared
`branchInDim`-dimensional geometry input and `latentDim` trunk basis functions (`Eq. (6)`). -/
@[ext]
structure FourFieldDeepONet (branchInDim latentDim : ℕ) where
  /-- DeepONet surrogate for the non-dimensional pressure field $p$. -/
  pressure : DeepOperator.DeepONet branchInDim 2 1 latentDim
  /-- DeepONet surrogate for the non-dimensional $x$-velocity field $u$. -/
  xVel : DeepOperator.DeepONet branchInDim 2 1 latentDim
  /-- DeepONet surrogate for the non-dimensional $y$-velocity field $v$. -/
  yVel : DeepOperator.DeepONet branchInDim 2 1 latentDim
  /-- DeepONet surrogate for the non-dimensional density field $\rho$. -/
  density : DeepOperator.DeepONet branchInDim 2 1 latentDim

/-- Adam optimizer learning rate `1.00E-04` reported in Table `table:hyperp`. -/
def adamLearningRate : ℝ := 1e-4

/-- Relative $L^2$ error summary across the four compressible Navier–Stokes flowfield state
variables `(p, u, v, ρ)` (`results.tex` Table `table: DeepONet results`). -/
@[ext]
structure FieldRelativeL2Summary where
  /-- Relative $L^2$ error of the non-dimensional pressure field $p$. -/
  pressure : ℝ
  /-- Relative $L^2$ error of the non-dimensional $x$-velocity field $u$. -/
  xVel : ℝ
  /-- Relative $L^2$ error of the non-dimensional $y$-velocity field $v$. -/
  yVel : ℝ
  /-- Relative $L^2$ error of the non-dimensional density field $\rho$. -/
  density : ℝ

/-- Reported training relative $L^2$ errors of `NURBS-DeepONet` across the 40 training
airfoils (`4.68e-3, 4.97e-3, 3.73e-3, 4.57e-3`). -/
def nurbsTrainRelL2Errors : FieldRelativeL2Summary := ⟨4.68e-3, 4.97e-3, 3.73e-3, 4.57e-3⟩

/-- Reported testing relative $L^2$ errors of `NURBS-DeepONet` across the 10 test airfoils
(`6.05e-3, 6.21e-3, 4.60e-3, 5.89e-3`). -/
def nurbsTestRelL2Errors : FieldRelativeL2Summary := ⟨6.05e-3, 6.21e-3, 4.60e-3, 5.89e-3⟩

/-- Reported training relative $L^2$ errors of `Parameter-DeepONet` across the 40 training
airfoils (`5.23e-3, 4.12e-3, 3.31e-3, 4.00e-3`). -/
def paramTrainRelL2Errors : FieldRelativeL2Summary := ⟨5.23e-3, 4.12e-3, 3.31e-3, 4.00e-3⟩

/-- Reported testing relative $L^2$ errors of `Parameter-DeepONet` across the 10 test airfoils
(`6.85e-3, 5.38e-3, 4.25e-3, 5.18e-3`). -/
def paramTestRelL2Errors : FieldRelativeL2Summary := ⟨6.85e-3, 5.38e-3, 4.25e-3, 5.18e-3⟩

/-- Finite-difference normal spacing $h = 0.001$ used in Approach (A) (`methodology.tex` line 149).
-/
def wallFDStep : ℝ := 0.001

/-- Single-evaluation relative computational cost record comparing baseline Nektar++ CFD against
DeepONet Approach (A) and Approach (B) (`results.tex` Table `tb:cost_compar`). -/
@[ext]
structure EvalCostComparison where
  /-- Relative cost of a single baseline Nektar++ CFD evaluation (`32253`). -/
  cfdCost : ℝ
  /-- Relative cost of a single DeepONet + finite-difference (A) evaluation (`1.34`). -/
  deeponetFDCost : ℝ
  /-- Relative cost of a single DeepONet + automatic-differentiation (B) evaluation (`1`). -/
  deeponetADCost : ℝ

/-- Reported relative computational costs of a single objective function evaluation (`32253` for
baseline Nektar++ CFD, `1.34` for DeepONet (A), `1` for DeepONet (B)). -/
def paperEvalCostComparison : EvalCostComparison :=
  { cfdCost := 32253, deeponetFDCost := 1.34, deeponetADCost := 1 }

/-- Shape-optimization benchmark record for a single optimizer / wall-shear method pair: optimal
$(p_*, m_*)$, optimal $L/D$, and wall-clock time in seconds (`appendix.tex` Table `tb:geo_optim`).
-/
@[ext]
structure OptBenchmarkEntry where
  /-- Optimal chordwise position of maximum camber $p_*$. -/
  pOpt : ℝ
  /-- Optimal maximum camber $m_*$. -/
  mOpt : ℝ
  /-- Achieved optimal lift-to-drag ratio $L / D$. -/
  optLiftToDrag : ℝ
  /-- Total wall-clock computation time in seconds. -/
  wallClockSec : ℝ

/-- Brute-force $10 \times 10$ grid result with finite-difference (A) wall shear stress. -/
def bruteForceAResult : OptBenchmarkEntry := ⟨0.2, 0.070, 0.272, 332.63⟩

/-- Brute-force $10 \times 10$ grid result with automatic-differentiation (B) wall shear stress. -/
def bruteForceBResult : OptBenchmarkEntry := ⟨0.2, 0.070, 0.281, 264.12⟩

/-- SciPy dual-annealing result with finite-difference (A) wall shear stress. -/
def scipyDualAnnealingAResult : OptBenchmarkEntry := ⟨0.2, 0.064, 0.269, 196.09⟩

/-- SciPy dual-annealing result with automatic-differentiation (B) wall shear stress. -/
def scipyDualAnnealingBResult : OptBenchmarkEntry := ⟨0.2, 0.064, 0.281, 165.57⟩

/-- Dakota EGO result with finite-difference (A) wall shear stress (`(p_*, m_*) = (0.2, 0.067)`).
-/
def dakotaAResult : OptBenchmarkEntry := ⟨0.2, 0.067, 0.269, 157.71⟩

/-- Dakota EGO result with automatic-differentiation (B) wall shear stress (`(p_*, m_*) =
(0.2, 0.063)`). -/
def dakotaBResult : OptBenchmarkEntry := ⟨0.2, 0.063, 0.282, 105.00⟩

end Papers.arxiv_2302_00807

end
