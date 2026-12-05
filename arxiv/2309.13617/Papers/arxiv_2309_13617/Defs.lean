module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.LandweberRegularization
public import PaperLib.Analysis.Sobolev.FractionalC2Extension
public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerKernel
public import PaperLib.Analysis.Spectral.HilbertScale
public import PaperLib.Optimization.VariationalAnalysis.RangeInvarianceNewton

/-!
# Shared Definitions and Canonical Function-Space Carriers (`arXiv:2309.13617v1`)

Defines the spectral, fractional-differential, geometric, and Sobolev/Hilbert-space objects shared
across Problem 1 (Section 1 & Appendix A), Problem 2 (Section 2 & Appendix B), and Problem 3
(Section 3) of Kaltenbacher and Rundell (`arXiv:2309.13617v1`).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, paired with explicit `_def` and `@[simp]` API lemmas.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. Spectral & Fractional Propagation Definitions for Problem 1 (Section 1) -/

/-- Square-root spectral weights `j ↦ √(lam j)` matching `HilbertBasis.hilbertScaleNorm` to
`‖v‖_{H^σ}^2 = ∑' j, (lam j)^σ * |v_j|^2` (`fracCauchy.tex`, eq. (11)). -/
def eigSqrt {ι : Type*} (lam : ι → ℝ) (j : ι) : ℝ := √(lam j)

theorem eigSqrt_def {ι : Type*} (lam : ι → ℝ) : eigSqrt lam = fun j ↦ √(lam j) := by rfl

@[simp]
theorem eigSqrt_apply {ι : Type*} (lam : ι → ℝ) (j : ι) : eigSqrt lam j = √(lam j) := by rfl

theorem eigSqrt_pos {ι : Type*} {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) (j : ι) :
    0 < eigSqrt lam j := Real.sqrt_pos.mpr (hlam j)

theorem eigSqrt_rpow_two_mul {ι : Type*} {lam : ι → ℝ} {j : ι} (hj : 0 ≤ lam j) (σ : ℝ) :
    (eigSqrt lam j) ^ (2 * σ) = (lam j) ^ σ := by
  rw [eigSqrt_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul hj]
  congr 1; ring

/-- Exact Fourier-mode solution `a_j(y) = f_j cosh(√λ_j y) + g_j sinh(√λ_j y) / √λ_j` of the
elliptic Cauchy ODE `u_j'' - λ_j u_j = 0`, `u_j(0) = f_j`, `u_j'(0) = g_j` (`eqn:aj`). -/
def exactModeCoeff (lam_j f_j g_j y : ℝ) : ℝ :=
  f_j * Real.cosh (√lam_j * y) +
    if lam_j = 0 then g_j * y else g_j * (Real.sinh (√lam_j * y) / √lam_j)

theorem exactModeCoeff_def (lam_j f_j g_j y : ℝ) :
    exactModeCoeff lam_j f_j g_j y = f_j * Real.cosh (√lam_j * y) +
      if lam_j = 0 then g_j * y else g_j * (Real.sinh (√lam_j * y) / √lam_j) := by rfl

@[simp]
theorem exactModeCoeff_of_pos {lam_j : ℝ} (hlam : 0 < lam_j) (f_j g_j y : ℝ) :
    exactModeCoeff lam_j f_j g_j y =
      f_j * Real.cosh (√lam_j * y) + g_j * (Real.sinh (√lam_j * y) / √lam_j) := by
  rw [exactModeCoeff_def, ite_eq_right_iff.mpr fun h0 ↦ (hlam.ne' h0).elim]

/-- Unstable initial modal component `u_{+0,j} = (f_j + g_j / √λ_j) / 2` (`eqn:uplus`). -/
def uPlusZeroCoeff (lam_j f_j g_j : ℝ) : ℝ := (f_j + g_j / √lam_j) / 2

theorem uPlusZeroCoeff_def (lam_j f_j g_j : ℝ) :
    uPlusZeroCoeff lam_j f_j g_j = (f_j + g_j / √lam_j) / 2 := by rfl

/-- Stable initial modal component `u_{-0,j} = (f_j - g_j / √λ_j) / 2` (`eqn:uminus`). -/
def uMinusZeroCoeff (lam_j f_j g_j : ℝ) : ℝ := (f_j - g_j / √lam_j) / 2

theorem uMinusZeroCoeff_def (lam_j f_j g_j : ℝ) :
    uMinusZeroCoeff lam_j f_j g_j = (f_j - g_j / √lam_j) / 2 := by rfl

/-- Left-sided Djrbashian-Caputo regularised modal coefficient
`f_j E_{2α,1}(λ_j y^{2α}) + g_j y E_{2α,2}(λ_j y^{2α})` (`eqn:leftDC`). -/
def leftCaputoModeCoeff (α lam_j f_j g_j y : ℝ) : ℝ :=
  f_j * Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α)) +
    g_j * y * Real.mittagLeffler (2 * α) 2 (lam_j * y ^ (2 * α))

theorem leftCaputoModeCoeff_def (α lam_j f_j g_j y : ℝ) :
    leftCaputoModeCoeff α lam_j f_j g_j y =
      f_j * Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α)) +
        g_j * y * Real.mittagLeffler (2 * α) 2 (lam_j * y ^ (2 * α)) := by rfl

/-- Denominator determinant `(E_{2α,1}(z))^2 - z E_{2α,2α}(z) E_{2α,2}(z)` (`z = λ_j y^{2α}`)
appearing in the right-sided Djrbashian-Caputo formula (`eqn:rightDC`). -/
def rightCaputoDet (α lam_j y : ℝ) : ℝ :=
  (Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α))) ^ 2 -
    lam_j * y ^ (2 * α) * Real.mittagLeffler (2 * α) (2 * α) (lam_j * y ^ (2 * α)) *
      Real.mittagLeffler (2 * α) 2 (lam_j * y ^ (2 * α))

theorem rightCaputoDet_def (α lam_j y : ℝ) :
    rightCaputoDet α lam_j y =
      (Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α))) ^ 2 -
        lam_j * y ^ (2 * α) * Real.mittagLeffler (2 * α) (2 * α) (lam_j * y ^ (2 * α)) *
          Real.mittagLeffler (2 * α) 2 (lam_j * y ^ (2 * α)) := by rfl

/-- Right-sided Djrbashian-Caputo regularised modal coefficient (`eqn:rightDC`). -/
def rightCaputoModeCoeff (α lam_j f_j g_j y : ℝ) : ℝ :=
  leftCaputoModeCoeff α lam_j f_j g_j y / rightCaputoDet α lam_j y

theorem rightCaputoModeCoeff_def (α lam_j f_j g_j y : ℝ) :
    rightCaputoModeCoeff α lam_j f_j g_j y =
      leftCaputoModeCoeff α lam_j f_j g_j y / rightCaputoDet α lam_j y := by rfl

/-- Factorised-Laplacian regularised modal coefficient
`u_{+0,j} / E_{α,1}(-√λ_j y^α) + u_{-0,j} exp(-√λ_j y)` (`eqn:facLap`). -/
def facLapModeCoeff (α lam_j uPlus0_j uMinus0_j y : ℝ) : ℝ :=
  uPlus0_j / Real.mittagLefflerOne α (-√lam_j * y ^ α) + uMinus0_j * Real.exp (-√lam_j * y)

theorem facLapModeCoeff_def (α lam_j uPlus0_j uMinus0_j y : ℝ) :
    facLapModeCoeff α lam_j uPlus0_j uMinus0_j y =
      uPlus0_j / Real.mittagLefflerOne α (-√lam_j * y ^ α) +
        uMinus0_j * Real.exp (-√lam_j * y) := by rfl

/-- Mittag-Leffler exponential discrepancy `d_α(y) = E_{α,1}(-llam * y^α) - exp(-llam * y)`
studied in Lemmas 1.2, 1.3, and Appendix A (`eqn:rateE`, `eqn:rateEbounds`). -/
def mlExpDiff (α llam y : ℝ) : ℝ :=
  Real.mittagLefflerOne α (-llam * y ^ α) - Real.exp (-llam * y)

theorem mlExpDiff_def (α llam y : ℝ) :
    mlExpDiff α llam y = Real.mittagLefflerOne α (-llam * y ^ α) - Real.exp (-llam * y) := by rfl

@[simp]
theorem mlExpDiff_zero_right (α llam : ℝ) (hα : α ≠ 0) : mlExpDiff α llam 0 = 0 := by
  rw [mlExpDiff_def, Real.zero_rpow hα, mul_zero, Real.mittagLefflerOne_zero,
    Real.exp_zero, sub_self]

/-- Squared `L^2(0, lbar; H^σ(Ω))` norm of a Hilbert-space trajectory `u : ℝ → H` with respect to
eigenbasis `b` and eigenvalues `lam` (`eqn:approxerr`, `eqn:propnoise`). -/
def cylinderScaleNormSq {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (σ lbar : ℝ) (u : ℝ → H) : ℝ :=
  ∫ y in Ioo 0 lbar, (b.hilbertScaleNorm (eigSqrt lam) σ (u y)) ^ 2

theorem cylinderScaleNormSq_def {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (σ lbar : ℝ) (u : ℝ → H) :
    cylinderScaleNormSq b lam σ lbar u =
      ∫ y in Ioo 0 lbar, (b.hilbertScaleNorm (eigSqrt lam) σ (u y)) ^ 2 := by rfl

/-- `L^2(0, lbar; H^σ(Ω))` norm of a Hilbert-space trajectory `u : ℝ → H` (`eqn:approxerr`). -/
def cylinderScaleNorm {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (σ lbar : ℝ) (u : ℝ → H) : ℝ :=
  √(cylinderScaleNormSq b lam σ lbar u)

theorem cylinderScaleNorm_def {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (σ lbar : ℝ) (u : ℝ → H) :
    cylinderScaleNorm b lam σ lbar u = √(cylinderScaleNormSq b lam σ lbar u) := by rfl

/-- Squared `L^2(0, lbar; H^σ(Ω))` norm of a modal coefficient family `w : ι → ℝ → ℝ`
(`eqn:approxerr`, `eqn:propnoise`). -/
def cylinderModalNormSq {ι : Type*} (lam : ι → ℝ) (σ lbar : ℝ) (w : ι → ℝ → ℝ) : ℝ :=
  ∫ y in Ioo 0 lbar, ∑' j, (lam j) ^ σ * (w j y) ^ 2

theorem cylinderModalNormSq_def {ι : Type*} (lam : ι → ℝ) (σ lbar : ℝ) (w : ι → ℝ → ℝ) :
    cylinderModalNormSq lam σ lbar w = ∫ y in Ioo 0 lbar, ∑' j, (lam j) ^ σ * (w j y) ^ 2 := by rfl

/-- `L^2(0, lbar; H^σ(Ω))` norm of a modal coefficient family `w : ι → ℝ → ℝ` (`eqn:approxerr`). -/
def cylinderModalNorm {ι : Type*} (lam : ι → ℝ) (σ lbar : ℝ) (w : ι → ℝ → ℝ) : ℝ :=
  √(cylinderModalNormSq lam σ lbar w)

theorem cylinderModalNorm_def {ι : Type*} (lam : ι → ℝ) (σ lbar : ℝ) (w : ι → ℝ → ℝ) :
    cylinderModalNorm lam σ lbar w = √(cylinderModalNormSq lam σ lbar w) := by rfl

/-! ### 2. Planar Subgraph Geometry and Boundary Differential Operators (Sections 2 & 3) -/

/-- Variable planar subgraph domain `D(ℓ) = {(x, y) | x ∈ (0, L), 0 < y < ℓ(x)}` (`Dofell`). -/
def subgraphDom (L : ℝ) (ℓ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ p.1}

theorem subgraphDom_def (L : ℝ) (ℓ : ℝ → ℝ) :
    subgraphDom L ℓ = {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ p.1} := by rfl

@[simp]
theorem mem_subgraphDom_iff {L : ℝ} {ℓ : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ subgraphDom L ℓ ↔ p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ p.1 := by rfl

/-- Rectangular hold-all domain `D(lbar) = (0, L) × (0, lbar)` (`Dofell`, `eqn:zbar`). -/
def holdAllDom (L lbar : ℝ) : Set (ℝ × ℝ) := Ioo 0 L ×ˢ Ioo 0 lbar

theorem holdAllDom_def (L lbar : ℝ) : holdAllDom L lbar = Ioo 0 L ×ˢ Ioo 0 lbar := by rfl

@[simp]
theorem subgraphDom_const (L lbar : ℝ) : subgraphDom L (fun _ ↦ lbar) = holdAllDom L lbar := by
  ext ⟨x, y⟩; simp [subgraphDom_def, holdAllDom_def]

/-- Upper interface graph `Γ_0(ℓ) = {(x, ℓ(x)) | x ∈ (0, L)}` (`Dofell`). -/
def topGraph (L : ℝ) (ℓ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ p.2 = ℓ p.1}

theorem topGraph_def (L : ℝ) (ℓ : ℝ → ℝ) :
    topGraph L ℓ = {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ p.2 = ℓ p.1} := by rfl

/-- Accessible bottom Cauchy boundary `Γ_1 = (0, L) × {0}` (`Dofell`). -/
def bottomBdry (L : ℝ) : Set (ℝ × ℝ) := Ioo 0 L ×ˢ {(0 : ℝ)}

theorem bottomBdry_def (L : ℝ) : bottomBdry L = Ioo 0 L ×ˢ {(0 : ℝ)} := by rfl

/-- Lateral boundary `Γ_2(ℓ) = ({0} × (0, ℓ(0))) ∪ ({L} × (0, ℓ(L)))` (`Dofell`). -/
def lateralBdry (L : ℝ) (ℓ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  ({(0 : ℝ)} ×ˢ Ioo 0 (ℓ 0)) ∪ ({L} ×ˢ Ioo 0 (ℓ L))

theorem lateralBdry_def (L : ℝ) (ℓ : ℝ → ℝ) :
    lateralBdry L ℓ = ({(0 : ℝ)} ×ˢ Ioo 0 (ℓ 0)) ∪ ({L} ×ˢ Ioo 0 (ℓ L)) := by rfl

/-- Benchmark profile `ℓ^†(x) = lbar * (4/5 + (1/10) cos(2π x))` (`reconstructionsCauchy2.tex`,
eq. `ell_act`). -/
def ellActual (lbar x : ℝ) : ℝ := lbar * (4 / 5 + (1 / 10) * Real.cos (2 * Real.pi * x))

theorem ellActual_def (lbar x : ℝ) :
    ellActual lbar x = lbar * (4 / 5 + (1 / 10) * Real.cos (2 * Real.pi * x)) := by rfl

/-- First horizontal partial derivative `u_x(x, y)`. -/
def partialX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ u (x, p.2)) p.1

/-- First vertical partial derivative `u_y(x, y)`. -/
def partialY (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ u (p.1, y)) p.2

/-- Second horizontal partial derivative `u_{xx}(x, y)`. -/
def partialXX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ partialX u (x, p.2)) p.1

/-- Mixed partial derivative `u_{xy}(x, y) = ∂_x(∂_y u)(x, y)`. -/
def partialXY (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ partialY u (x, p.2)) p.1

/-- Second vertical partial derivative `u_{yy}(x, y)`. -/
def partialYY (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ partialY u (p.1, y)) p.2

/-- Classical planar Laplacian `Δu(x, y) = u_{xx}(x, y) + u_{yy}(x, y)`. -/
def planarLaplacian (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialXX u p + partialYY u p

theorem partialX_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX u p = deriv (fun x ↦ u (x, p.2)) p.1 := by rfl
theorem partialY_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY u p = deriv (fun y ↦ u (p.1, y)) p.2 := by rfl
theorem partialXX_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX u p = deriv (fun x ↦ partialX u (x, p.2)) p.1 := by rfl
theorem partialXY_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXY u p = deriv (fun x ↦ partialY u (x, p.2)) p.1 := by rfl
theorem partialYY_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYY u p = deriv (fun y ↦ partialY u (p.1, y)) p.2 := by rfl
theorem planarLaplacian_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarLaplacian u p = partialXX u p + partialYY u p := by rfl

/-- Graph arclength density `√(1 + ℓ'(x)^2)` (`fracCauchy.tex`, eq. `BCell`). -/
def arclengthFactor (ℓ : ℝ → ℝ) (x : ℝ) : ℝ := √(1 + (deriv ℓ x) ^ 2)

theorem arclengthFactor_def (ℓ : ℝ → ℝ) (x : ℝ) :
    arclengthFactor ℓ x = √(1 + (deriv ℓ x) ^ 2) := by rfl

theorem arclengthFactor_pos (ℓ : ℝ → ℝ) (x : ℝ) : 0 < arclengthFactor ℓ x := by
  rw [arclengthFactor_def]; positivity

/-- Unnormalised outer normal derivative `∂_{ν̃} u(x, ℓ(x)) = u_y(x, ℓ(x)) - ℓ'(x) u_x(x, ℓ(x))`
along `Γ_0(ℓ)` (`BCell`). -/
def graphNormalDeriv (u : ℝ × ℝ → ℝ) (ℓ : ℝ → ℝ) (x : ℝ) : ℝ :=
  partialY u (x, ℓ x) - deriv ℓ x * partialX u (x, ℓ x)

theorem graphNormalDeriv_def (u : ℝ × ℝ → ℝ) (ℓ : ℝ → ℝ) (x : ℝ) :
    graphNormalDeriv u ℓ x = partialY u (x, ℓ x) - deriv ℓ x * partialX u (x, ℓ x) := by rfl

/-- Unnormalised tangential derivative `∂_{τ̃} u(x, ℓ(x)) = u_x(x, ℓ(x)) + ℓ'(x) u_y(x, ℓ(x))`
along `Γ_0(ℓ)` (`appendixCauchy2.tex`, eq. `eqn:alpha`). -/
def graphTangentialDeriv (u : ℝ × ℝ → ℝ) (ℓ : ℝ → ℝ) (x : ℝ) : ℝ :=
  partialX u (x, ℓ x) + deriv ℓ x * partialY u (x, ℓ x)

theorem graphTangentialDeriv_def (u : ℝ × ℝ → ℝ) (ℓ : ℝ → ℝ) (x : ℝ) :
    graphTangentialDeriv u ℓ x = partialX u (x, ℓ x) + deriv ℓ x * partialY u (x, ℓ x) := by rfl

/-- Section 2 impedance trace `∂_{ν̃} u(x, ℓ(x)) + √(1 + ℓ'(x)^2) γ(x) u(x, ℓ(x))` (`BCell`). -/
def impedanceTraceSec2 (u : ℝ × ℝ → ℝ) (ℓ γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  graphNormalDeriv u ℓ x + arclengthFactor ℓ x * γ x * u (x, ℓ x)

theorem impedanceTraceSec2_def (u : ℝ × ℝ → ℝ) (ℓ γ : ℝ → ℝ) (x : ℝ) :
    impedanceTraceSec2 u ℓ γ x =
      graphNormalDeriv u ℓ x + arclengthFactor ℓ x * γ x * u (x, ℓ x) := by rfl

/-- Section 3 combined-coefficient impedance trace `B_{ℓ, γ̃} u(x) = ∂_{ν̃} u(x, ℓ(x)) +
γ̃(x) u(x, ℓ(x))` (`eqn:Bellgamtil`). -/
def impedanceTrace (u : ℝ × ℝ → ℝ) (ℓ gamtil : ℝ → ℝ) (x : ℝ) : ℝ :=
  graphNormalDeriv u ℓ x + gamtil x * u (x, ℓ x)

theorem impedanceTrace_def (u : ℝ × ℝ → ℝ) (ℓ gamtil : ℝ → ℝ) (x : ℝ) :
    impedanceTrace u ℓ gamtil x = graphNormalDeriv u ℓ x + gamtil x * u (x, ℓ x) := by rfl

theorem impedanceTraceSec2_eq_impedanceTrace (u : ℝ × ℝ → ℝ) (ℓ γ : ℝ → ℝ) (x : ℝ) :
    impedanceTraceSec2 u ℓ γ x =
      impedanceTrace u ℓ (fun s ↦ arclengthFactor ℓ s * γ s) x := by rfl

/-- Section 2 impedance shape-derivative right-hand side `G(u, ℓ) dl` (`fracCauchy.tex`, L561–564;
`appendixCauchy2.tex`, L7–10). -/
def shapeImpedanceSec2G (u : ℝ × ℝ → ℝ) (ℓ γ dl : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv dl x * (partialX u (x, ℓ x) - deriv ℓ x / arclengthFactor ℓ x * γ x * u (x, ℓ x)) -
    dl x * (partialYY u (x, ℓ x) - deriv ℓ x * partialXY u (x, ℓ x) +
      arclengthFactor ℓ x * γ x * partialY u (x, ℓ x))

theorem shapeImpedanceSec2G_def (u : ℝ × ℝ → ℝ) (ℓ γ dl : ℝ → ℝ) (x : ℝ) :
    shapeImpedanceSec2G u ℓ γ dl x =
      deriv dl x * (partialX u (x, ℓ x) - deriv ℓ x / arclengthFactor ℓ x * γ x * u (x, ℓ x)) -
        dl x * (partialYY u (x, ℓ x) - deriv ℓ x * partialXY u (x, ℓ x) +
          arclengthFactor ℓ x * γ x * partialY u (x, ℓ x)) := by rfl

/-- Coefficient `𝔞[ℓ, u](x)` in Appendix B (`appendixCauchy2.tex`, eq. `eqn:alpha`). -/
def coeffFrakA (u : ℝ × ℝ → ℝ) (ℓ γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  partialX u (x, ℓ x) - deriv ℓ x / arclengthFactor ℓ x * γ x * u (x, ℓ x)

theorem coeffFrakA_def (u : ℝ × ℝ → ℝ) (ℓ γ : ℝ → ℝ) (x : ℝ) :
    coeffFrakA u ℓ γ x =
      partialX u (x, ℓ x) - deriv ℓ x / arclengthFactor ℓ x * γ x * u (x, ℓ x) := by rfl

/-- Coefficient `𝔟[ℓ, u](x)` in Appendix B (`appendixCauchy2.tex`, eq. `eqn:beta`). -/
def coeffFrakB (u : ℝ × ℝ → ℝ) (ℓ γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -arclengthFactor ℓ x * γ x * partialY u (x, ℓ x) +
    deriv (fun s ↦ deriv ℓ s / arclengthFactor ℓ s * γ s * u (s, ℓ s)) x

theorem coeffFrakB_def (u : ℝ × ℝ → ℝ) (ℓ γ : ℝ → ℝ) (x : ℝ) :
    coeffFrakB u ℓ γ x = -arclengthFactor ℓ x * γ x * partialY u (x, ℓ x) +
      deriv (fun s ↦ deriv ℓ s / arclengthFactor ℓ s * γ s * u (s, ℓ s)) x := by rfl

/-- Section 3 simultaneous shape-and-impedance linearised boundary operator
`G(u, ℓ, γ̃)(dl, dγ̃)` (`eqn:G`). -/
def shapeImpedanceG (u : ℝ × ℝ → ℝ) (ℓ gamtil dl dgam : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(partialYY u (x, ℓ x) - deriv ℓ x * partialXY u (x, ℓ x) + gamtil x * partialY u (x, ℓ x)) *
      dl x + deriv dl x * partialX u (x, ℓ x) - dgam x * u (x, ℓ x)

theorem shapeImpedanceG_def (u : ℝ × ℝ → ℝ) (ℓ gamtil dl dgam : ℝ → ℝ) (x : ℝ) :
    shapeImpedanceG u ℓ gamtil dl dgam x =
      -(partialYY u (x, ℓ x) - deriv ℓ x * partialXY u (x, ℓ x) +
          gamtil x * partialY u (x, ℓ x)) * dl x +
        deriv dl x * partialX u (x, ℓ x) - dgam x * u (x, ℓ x) := by rfl

/-- Elimination Wronskian `α̃[ℓ, u](x) = u_{1,x}(x, ℓ(x)) u_2(x, ℓ(x)) -
u_{2,x}(x, ℓ(x)) u_1(x, ℓ(x))` (`fracCauchy.tex`, L896, `eqn:W`). -/
def wronskianCoeffA (u₁ u₂ : ℝ × ℝ → ℝ) (ℓ : ℝ → ℝ) (x : ℝ) : ℝ :=
  partialX u₁ (x, ℓ x) * u₂ (x, ℓ x) - partialX u₂ (x, ℓ x) * u₁ (x, ℓ x)

theorem wronskianCoeffA_def (u₁ u₂ : ℝ × ℝ → ℝ) (ℓ : ℝ → ℝ) (x : ℝ) :
    wronskianCoeffA u₁ u₂ ℓ x =
      partialX u₁ (x, ℓ x) * u₂ (x, ℓ x) - partialX u₂ (x, ℓ x) * u₁ (x, ℓ x) := by rfl

/-- Elimination drift coefficient `β̃[ℓ, γ̃, u](x)` (`fracCauchy.tex`, L897–900). -/
def wronskianCoeffB (u₁ u₂ : ℝ × ℝ → ℝ) (ℓ gamtil : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv ℓ x * (partialX u₁ (x, ℓ x) * partialY u₂ (x, ℓ x) -
      partialX u₂ (x, ℓ x) * partialY u₁ (x, ℓ x)) +
    gamtil x * (partialY u₁ (x, ℓ x) * u₂ (x, ℓ x) - partialY u₂ (x, ℓ x) * u₁ (x, ℓ x))

theorem wronskianCoeffB_def (u₁ u₂ : ℝ × ℝ → ℝ) (ℓ gamtil : ℝ → ℝ) (x : ℝ) :
    wronskianCoeffB u₁ u₂ ℓ gamtil x =
      deriv ℓ x * (partialX u₁ (x, ℓ x) * partialY u₂ (x, ℓ x) -
          partialX u₂ (x, ℓ x) * partialY u₁ (x, ℓ x)) +
        gamtil x * (partialY u₁ (x, ℓ x) * u₂ (x, ℓ x) -
          partialY u₂ (x, ℓ x) * u₁ (x, ℓ x)) := by rfl

/-! ### 3. Canonical Sobolev and Hilbert Spaces for All-at-Once Problem 3 (Section 3) -/

/-- Two-dimensional Euclidean ambient space `ℝ²` for fractional Sobolev domains. -/
abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-- Point `(x, y)` in `Plane2 = EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (x y : ℝ) : Plane2 := WithLp.toLp 2 ![x, y]

theorem pt2_def (x y : ℝ) : pt2 x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp] theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := by rfl
@[simp] theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := by rfl

/-- Standard horizontal unit basis vector `e₁ = (1, 0)` in `Plane2`. -/
def e1Plane : Plane2 := pt2 1 0

/-- Standard vertical unit basis vector `e₂ = (0, 1)` in `Plane2`. -/
def e2Plane : Plane2 := pt2 0 1

theorem e1Plane_def : e1Plane = pt2 1 0 := by rfl
theorem e2Plane_def : e2Plane = pt2 0 1 := by rfl

@[simp] theorem e1Plane_zero : e1Plane 0 = 1 := by rfl
@[simp] theorem e1Plane_one : e1Plane 1 = 0 := by rfl
@[simp] theorem e2Plane_zero : e2Plane 0 = 0 := by rfl
@[simp] theorem e2Plane_one : e2Plane 1 = 1 := by rfl

@[simp]
theorem norm_e1Plane : ‖e1Plane‖ = 1 := by
  have hsq : ‖e1Plane‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, e1Plane]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e1Plane])

@[simp]
theorem norm_e2Plane : ‖e2Plane‖ = 1 := by
  have hsq : ‖e2Plane‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, e2Plane]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e2Plane])

/-- Convert a function `f : Plane2 → ℝ` to a planar function `ℝ × ℝ → ℝ` via `pt2`. -/
def toProdFun (f : Plane2 → ℝ) (p : ℝ × ℝ) : ℝ := f (pt2 p.1 p.2)

theorem toProdFun_def (f : Plane2 → ℝ) (p : ℝ × ℝ) : toProdFun f p = f (pt2 p.1 p.2) := by rfl

@[simp]
theorem toProdFun_apply (f : Plane2 → ℝ) (x y : ℝ) : toProdFun f (x, y) = f (pt2 x y) := by rfl

/-- Open planar rectangular strip `(0, L) × (l_lo, l_hi)` inside `Plane2`. -/
def stripRect (L l_lo l_hi : ℝ) : Set Plane2 :=
  {p : Plane2 | p 0 ∈ Ioo 0 L ∧ p 1 ∈ Ioo l_lo l_hi}

theorem stripRect_def (L l_lo l_hi : ℝ) :
    stripRect L l_lo l_hi = {p : Plane2 | p 0 ∈ Ioo 0 L ∧ p 1 ∈ Ioo l_lo l_hi} := by rfl

@[simp]
theorem mem_stripRect_iff {L l_lo l_hi : ℝ} {p : Plane2} :
    p ∈ stripRect L l_lo l_hi ↔ p 0 ∈ Ioo 0 L ∧ p 1 ∈ Ioo l_lo l_hi := by rfl

/-- Open rectangular hold-all box `D(lbar) = (0, L) × (0, lbar)` inside `Plane2`. -/
def holdAllRect (L lbar : ℝ) : Set Plane2 := stripRect L 0 lbar

theorem holdAllRect_def (L lbar : ℝ) : holdAllRect L lbar = stripRect L 0 lbar := by rfl

theorem isOpen_stripRect (L l_lo l_hi : ℝ) : IsOpen (stripRect L l_lo l_hi) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

theorem isOpen_holdAllRect (L lbar : ℝ) : IsOpen (holdAllRect L lbar) :=
  isOpen_stripRect L 0 lbar

theorem measurableSet_stripRect (L l_lo l_hi : ℝ) : MeasurableSet (stripRect L l_lo l_hi) :=
  (isOpen_stripRect L l_lo l_hi).measurableSet

theorem measurableSet_holdAllRect (L lbar : ℝ) : MeasurableSet (holdAllRect L lbar) :=
  (isOpen_holdAllRect L lbar).measurableSet

theorem isBounded_stripRect (L l_lo l_hi : ℝ) : Bornology.IsBounded (stripRect L l_lo l_hi) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  let R : ℝ := |L| + |l_lo| + |l_hi|
  refine ⟨R, fun p hp ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  have hp0 : |p 0| ≤ |L| := abs_le.mpr
    ⟨by linarith [hp.1.1, abs_nonneg L], hp.1.2.le.trans (le_abs_self L)⟩
  have hp1 : |p 1| ≤ |l_lo| + |l_hi| := abs_le.mpr
    ⟨by linarith [hp.2.1, neg_abs_le l_lo, abs_nonneg l_hi],
     by linarith [hp.2.2, le_abs_self l_hi, abs_nonneg l_lo]⟩
  refine (sq_le_sq₀ (norm_nonneg p) (by positivity : 0 ≤ R)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]

theorem isBounded_holdAllRect (L lbar : ℝ) : Bornology.IsBounded (holdAllRect L lbar) :=
  isBounded_stripRect L 0 lbar

theorem volume_stripRect_lt_top (L l_lo l_hi : ℝ) : volume (stripRect L l_lo l_hi) < ⊤ :=
  (isBounded_stripRect L l_lo l_hi).measure_lt_top

theorem volume_holdAllRect_lt_top (L lbar : ℝ) : volume (holdAllRect L lbar) < ⊤ :=
  volume_stripRect_lt_top L 0 lbar

/-- `Fact` witness that `dim(ℝ²) / 2 < s` whenever `1 < s`. -/
theorem fact_plane2_finrank_div_two_lt {s : ℝ} (hs : 1 < s) :
    Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s) :=
  ⟨by rw [finrank_euclideanSpace_fin]; push_cast; linarith⟩

/-- Supercritical threshold `dim(ℝ²) / 2 < s - 2` whenever `3 < s` (e.g. `s = 3 + ε`, `ε > 0`). -/
theorem plane2_finrank_div_two_lt_sub_two {s : ℝ} (hs : 3 < s) :
    (Module.finrank ℝ Plane2 : ℝ) / 2 < s - 2 := by
  rw [finrank_euclideanSpace_fin]; push_cast; linarith

/-- Fractional Sobolev Hilbert space `H^s((0, L) × (l_lo, l_hi))` on a planar strip. -/
abbrev StripSobolev (L l_lo l_hi s : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :=
  TauCeti.RealFracSobolevOn Plane2 s (stripRect L l_lo l_hi)

/-- Hold-all fractional Sobolev Hilbert space `V = H^s(D(lbar))` (`eqn:XY`, `s = 3 + ε`). -/
abbrev HoldAllSobolev (L lbar s : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :=
  StripSobolev L 0 lbar s

/-- Boundary profile Sobolev Hilbert space `X^ℓ = H^1(0, L)` (`eqn:spacesHilbert`, `eqn:XY`). -/
abbrev IntervalH1 (L : ℝ) := TauCeti.W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2

/-- Boundary impedance Hilbert space `X^{γ̃} = L^2(0, L)` (`eqn:spacesHilbert`, `eqn:XY`). -/
abbrev IntervalL2 (L : ℝ) := Lp ℝ 2 (volume.restrict (Ioo 0 L))

/-- Interior PDE residual Hilbert space `L^2((0, L) × (l_lo, l_hi))`. -/
abbrev StripL2 (L l_lo l_hi : ℝ) := Lp ℝ 2 (volume.restrict (stripRect L l_lo l_hi))

/-- Hold-all interior PDE residual Hilbert space `L^2(D(lbar))` (`eqn:XY`). -/
abbrev HoldAllL2 (L lbar : ℝ) := StripL2 L 0 lbar

/-- Lateral wall residual Hilbert space `L^2(Γ_2) = L^2(l_lo, l_hi) ×_2 L^2(l_lo, l_hi)`. -/
abbrev LateralL2 (l_lo l_hi : ℝ) :=
  WithLp 2 (Lp ℝ 2 (volume.restrict (Ioo l_lo l_hi)) × Lp ℝ 2 (volume.restrict (Ioo l_lo l_hi)))

/-- All-at-once state Hilbert space `𝕏 = H^s((0, L) × (l_lo, l_hi))^2 × H^1(0, L) × L^2(0, L)^2`
(`eqn:XY`, `s = 3 + ε`). -/
abbrev StripState3 (L l_lo l_hi s : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :=
  WithLp 2 (WithLp 2 (StripSobolev L l_lo l_hi s × StripSobolev L l_lo l_hi s) ×
    WithLp 2 (IntervalH1 L × WithLp 2 (IntervalL2 L × IntervalL2 L)))

/-- All-at-once state Hilbert space `𝕏 = H^s(D(lbar))^2 × H^1(0, L) × L^2(0, L)^2` (`eqn:XY`). -/
abbrev State3 (L lbar s : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :=
  StripState3 L 0 lbar s

/-- Single-excitation observation Hilbert space
`L^2((0, L) × (l_lo, l_hi)) × L^2(0, L)^2 × L^2(Γ_2) × L^2(0, L)` (`eqn:XY`). -/
abbrev ObsSingle3 (L l_lo l_hi : ℝ) :=
  WithLp 2 (StripL2 L l_lo l_hi ×
    WithLp 2 (WithLp 2 (IntervalL2 L × IntervalL2 L) ×
      WithLp 2 (LateralL2 l_lo l_hi × IntervalL2 L)))

/-- Two-excitation observation Hilbert space `𝕐 = (ObsSingle3 L 0 lbar)^2` (`eqn:XY`). -/
abbrev Obs3 (L lbar : ℝ) := WithLp 2 (ObsSingle3 L 0 lbar × ObsSingle3 L 0 lbar)

/-- Penalty Hilbert space `ℤ = L^2(0, L) ×_2 ℝ` for `P(ξ) = (γ̃₁ - γ̃₂, ℓ(0) - ℓ⁰)`
(`eqn:Ftilj`). -/
abbrev PenaltySpace3 (L : ℝ) := WithLp 2 (IntervalL2 L × ℝ)

/-- Fractionally factorised 4-state Hilbert space
`𝕏_α = H^s((0, L) × (l_lo, l_hi))^4 × H^1(0, L) × L^2(0, L)^2` (`cor:convfrozenNewton_alpha`). -/
abbrev StripState3Alpha (L l_lo l_hi s : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :=
  WithLp 2
    (WithLp 2 (WithLp 2 (StripSobolev L l_lo l_hi s × StripSobolev L l_lo l_hi s) ×
        WithLp 2 (StripSobolev L l_lo l_hi s × StripSobolev L l_lo l_hi s)) ×
      WithLp 2 (IntervalH1 L × WithLp 2 (IntervalL2 L × IntervalL2 L)))

/-- Hold-all 4-state Hilbert space `𝕏_α = H^s(D(lbar))^4 × H^1(0, L) × L^2(0, L)^2`
(`cor:convfrozenNewton_alpha`). -/
abbrev State3Alpha (L lbar s : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :=
  StripState3Alpha L 0 lbar s

/-- Single-excitation observation Hilbert space for `F̃^α_j` (`eqn:Ftilj_alpha`, 6 components). -/
abbrev ObsSingle3Alpha (L l_lo l_hi : ℝ) :=
  WithLp 2 (WithLp 2 (StripL2 L l_lo l_hi × StripL2 L l_lo l_hi) ×
    WithLp 2 (WithLp 2 (IntervalL2 L × IntervalL2 L) ×
      WithLp 2 (WithLp 2 (LateralL2 l_lo l_hi × LateralL2 l_lo l_hi) × IntervalL2 L)))

/-- Two-excitation observation Hilbert space for `F̃^α` (`eqn:Ftilj_alpha`). -/
abbrev StripObs3Alpha (L l_lo l_hi : ℝ) :=
  WithLp 2 (ObsSingle3Alpha L l_lo l_hi × ObsSingle3Alpha L l_lo l_hi)

/-- Hold-all observation Hilbert space for `F̃^α` (`eqn:Ftilj_alpha`). -/
abbrev Obs3Alpha (L lbar : ℝ) := StripObs3Alpha L 0 lbar

/-- Construct an element `(u₁, u₂, ℓ, γ̃₁, γ̃₂)` of `StripState3 L l_lo l_hi s`. -/
def mkStripState3 {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    StripState3 L l_lo l_hi s :=
  WithLp.toLp 2 (WithLp.toLp 2 (u₁, u₂), WithLp.toLp 2 (ℓ, WithLp.toLp 2 (gam₁, gam₂)))

/-- Continuous linear projection `ξ ↦ u₁` on `StripState3`. -/
def stripState3U1 {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripState3 L l_lo l_hi s →L[ℝ] StripSobolev L l_lo l_hi s :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))

/-- Continuous linear projection `ξ ↦ u₂` on `StripState3`. -/
def stripState3U2 {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripState3 L l_lo l_hi s →L[ℝ] StripSobolev L l_lo l_hi s :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))

/-- Continuous linear projection `ξ ↦ ℓ` on `StripState3`. -/
def stripState3Ell {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripState3 L l_lo l_hi s →L[ℝ] IntervalH1 L :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))

/-- Continuous linear projection `ξ ↦ γ̃₁` on `StripState3`. -/
def stripState3Gam1 {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripState3 L l_lo l_hi s →L[ℝ] IntervalL2 L :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
          ((ContinuousLinearMap.snd ℝ _ _).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))))

/-- Continuous linear projection `ξ ↦ γ̃₂` on `StripState3`. -/
def stripState3Gam2 {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripState3 L l_lo l_hi s →L[ℝ] IntervalL2 L :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
          ((ContinuousLinearMap.snd ℝ _ _).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))))

@[simp]
theorem stripState3U1_mk {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    stripState3U1 (mkStripState3 u₁ u₂ ℓ gam₁ gam₂) = u₁ := by rfl

@[simp]
theorem stripState3U2_mk {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    stripState3U2 (mkStripState3 u₁ u₂ ℓ gam₁ gam₂) = u₂ := by rfl

@[simp↓]
theorem stripState3Ell_mk {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    stripState3Ell (mkStripState3 u₁ u₂ ℓ gam₁ gam₂) = ℓ := by rfl

@[simp]
theorem stripState3Gam1_mk {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    stripState3Gam1 (mkStripState3 u₁ u₂ ℓ gam₁ gam₂) = gam₁ := by rfl

@[simp]
theorem stripState3Gam2_mk {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    stripState3Gam2 (mkStripState3 u₁ u₂ ℓ gam₁ gam₂) = gam₂ := by rfl

@[simp↓]
theorem mkStripState3_eta {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ : StripState3 L l_lo l_hi s) :
    mkStripState3 (stripState3U1 ξ) (stripState3U2 ξ) (stripState3Ell ξ)
      (stripState3Gam1 ξ) (stripState3Gam2 ξ) = ξ := by rfl

@[simp]
theorem mkStripState3_zero {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    mkStripState3 (0 : StripSobolev L l_lo l_hi s) 0 0 0 0 = 0 := by rfl

theorem mkStripState3_add {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₁' u₂ u₂' : StripSobolev L l_lo l_hi s) (ℓ ℓ' : IntervalH1 L)
    (gam₁ gam₁' gam₂ gam₂' : IntervalL2 L) :
    mkStripState3 (u₁ + u₁') (u₂ + u₂') (ℓ + ℓ') (gam₁ + gam₁') (gam₂ + gam₂') =
      mkStripState3 u₁ u₂ ℓ gam₁ gam₂ + mkStripState3 u₁' u₂' ℓ' gam₁' gam₂' := by rfl

theorem mkStripState3_sub {L l_lo l_hi s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₁' u₂ u₂' : StripSobolev L l_lo l_hi s) (ℓ ℓ' : IntervalH1 L)
    (gam₁ gam₁' gam₂ gam₂' : IntervalL2 L) :
    mkStripState3 (u₁ - u₁') (u₂ - u₂') (ℓ - ℓ') (gam₁ - gam₁') (gam₂ - gam₂') =
      mkStripState3 u₁ u₂ ℓ gam₁ gam₂ - mkStripState3 u₁' u₂' ℓ' gam₁' gam₂' := by rfl

theorem norm_mkStripState3_sq {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    ‖mkStripState3 u₁ u₂ ℓ gam₁ gam₂‖ ^ 2 =
      ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖ℓ‖ ^ 2 + ‖gam₁‖ ^ 2 + ‖gam₂‖ ^ 2 := by
  simp only [mkStripState3, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  ring

theorem norm_stripState3_sq {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : StripState3 L l_lo l_hi s) :
    ‖ξ‖ ^ 2 = ‖stripState3U1 ξ‖ ^ 2 + ‖stripState3U2 ξ‖ ^ 2 + ‖stripState3Ell ξ‖ ^ 2 +
      ‖stripState3Gam1 ξ‖ ^ 2 + ‖stripState3Gam2 ξ‖ ^ 2 := by
  conv_lhs => rw [← mkStripState3_eta ξ]
  exact norm_mkStripState3_sq _ _ _ _ _

/-- Bounded linear penalty operator `P₀(ξ) = (γ̃₁ - γ̃₂, ℓ(0))` on `StripState3` (`eqn:Ftilj`). -/
def penaltyOp3 {L : ℝ} (hL : 0 < L) (l_lo l_hi s : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripState3 L l_lo l_hi s →L[ℝ] PenaltySpace3 L :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (IntervalL2 L) ℝ).symm.toContinuousLinearMap.comp
    ((stripState3Gam1 - stripState3Gam2).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((TauCeti.W1p.intervalTraceL hL).comp stripState3Ell)))

theorem penaltyOp3_def {L : ℝ} (hL : 0 < L) (l_lo l_hi s : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    penaltyOp3 hL l_lo l_hi s =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (IntervalL2 L) ℝ).symm.toContinuousLinearMap.comp
        ((stripState3Gam1 - stripState3Gam2).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((TauCeti.W1p.intervalTraceL hL).comp stripState3Ell))) := by rfl

@[simp]
theorem fst_penaltyOp3_apply {L : ℝ} (hL : 0 < L) (l_lo l_hi s : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : StripState3 L l_lo l_hi s) :
    (penaltyOp3 hL l_lo l_hi s ξ).fst = stripState3Gam1 ξ - stripState3Gam2 ξ := by rfl

@[simp]
theorem snd_penaltyOp3_apply {L : ℝ} (hL : 0 < L) (l_lo l_hi s : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : StripState3 L l_lo l_hi s) :
    (penaltyOp3 hL l_lo l_hi s ξ).snd =
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ)
        ⟨0, left_mem_Icc.mpr hL.le⟩ := by
  rw [penaltyOp3_def]
  change (TauCeti.W1p.intervalTraceL hL (stripState3Ell ξ)).1 = _
  rw [TauCeti.W1p.intervalTraceL_apply]

end Papers.arxiv_2309_13617

