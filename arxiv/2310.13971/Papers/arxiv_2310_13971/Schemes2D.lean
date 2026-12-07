module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aekta Aggarwal, Veerappa Gowda G. D., Sudarshan Kumar K, "A well-balanced second-order finite
volume approximation for a coupled system of granular flow", arXiv:2310.13971 (v2),
https://arxiv.org/abs/2310.13971. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2310_13971.Schemes1D

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Finite Volume Schemes and Source Decomposition for Granular Flow

Formalizes Section 6 of Aggarwal, Gowda, and Kumar (`arXiv:2310.13971v2`), extending the
one-dimensional second-order MUSCL SSP-RK2 and adaptive $\mathrm{SO}\text{-}\Theta$ finite volume
schemes to the two-dimensional Hadeler–Kuttler system on $\Omega = (0, 1) \times (0, 1)$:

1. **2D Cartesian grid differences and directional MUSCL reconstructions** (Section 6.1):
   - `discreteSlopeX2D`, `discreteSlopeY2D`, `cellAvgAlpha2D`, `cellAvgBeta2D`: vertex-difference
     slopes $\alpha_{i, k+1/2}$, $\beta_{i+1/2, k}$ and cell-centered averages $\alpha_{i,k}$,
     $\beta_{i,k}$.
   - `musclSlopeX2D`, `musclSlopeY2D`, `musclLeftX2D`, `musclRightX2D`, `musclLeftY2D`,
     `musclRightY2D`, and vertex-averaged reconstructions `vertexAvgLeftX2D`, `vertexAvgRightX2D`,
     `vertexAvgLeftY2D`, `vertexAvgRightY2D` (Section 6.1, lines 1585–1597).
2. **2D numerical fluxes and SSP-RK2 update** (Section 6.1, lines 1624–1679):
   - `tildeFluxSq2D`, `fluxG2D` (Section 6.1, lines 1624–1633): two-dimensional Eikonal flux
     $G_{i+1/2, k+1/2}$ with proof that $G_{i+1/2, k+1/2} \le 0$ whenever all reconstructed
     gradient magnitudes are $\le 1$ and rolling values are nonnegative (`fluxG2D_nonpos`).
   - `fluxHx2D`, `fluxHy2D` (Section 6.1, lines 1638–1644): directional discontinuous fluxes built
     on the 1D solver `fluxH`.
   - `exchangeSource2D`: 2D exchange term $(\sqrt{\alpha^2 + \beta^2} - 1) v$ (preserving the
     intended grouping outside the square root; see `README.md#formalization-notes`).
   - `rkStep1U2D`, `rkStep1V2D`, `secondOrderStepU2D`, `secondOrderStepV2D` (Section 6.1).
3. **2D adaptive steady-state indicator and adaptive scheme** (Section 6.2):
   - `vertexResidual2D`, `cellIndicatorX2D`, `cellIndicatorY2D`, `cellIndicator2D`: the 2D
     steady-state residual $\mathcal{E}_{i+1/2, k+1/2}^n$ and directional indicators
     $\Theta_{i,k}^{n,x}$, $\Theta_{i,k}^{n,y}$, $\Theta_{i,k}^n = \Theta_{i,k}^{n,x} +
     \Theta_{i,k}^{n,y}$ (noting the stray `n` typo in Section 6.2; see
     `README.md#formalization-notes`), with
     nonnegativity and vanishing when first-order fluxes vanish (`cellIndicator2D_eq_zero`),
     applied directly in `adaptiveStepU2D` and `adaptiveStepV2D`.
4. **Transport-ray source decomposition, quadrature, and 2D boundary-wired solvers**
   (Sections 6.3–6.4, lines 1718–1909):
   - `transportRaySplitF1`, `transportRaySplitF2` (`f₁ = f cos² φ`, `f₂ = f sin² φ`), proving
     exact partition of unity `transportRaySplit_add` ($f_1 + f_2 = f$) and nonnegativity for
     $f \ge 0$.
   - `openTableSplitF1`, `openTableSplitF2` (Section 6.3, lines 1780–1792): piecewise-constant
     quadrant splitting on the unit square $[0, 1]^2$, proving $f_1(x, y) + f_2(x, y) = f(x, y)$
     away from the two diagonals $x = y$ and $x + y = 1$ (`openTableSplit_add_off_diagonals`)
     and nonnegativity.
   - `partiallyOpenRayAngle`, `partiallyOpenSplitF1`, `partiallyOpenSplitF2`: transport-ray
     angle ($\pi / 2$ on the vertical-ray strip $x \le \tfrac{1}{2}$ and
     $\arctan(y / (x - \tfrac{1}{2}))$ on $x > \tfrac{1}{2}$) and source decomposition for the
     partially open table problem, together with `discreteSourceBx2D` and `discreteSourceBy2D`
     approximating $B_{i,k}^x$ and $B_{i,k}^y$ on `[0, cellCenter1D h i]` and
     `[0, cellCenter1D h k]` via `intervalIntegral.compositeTrapezoidal`
     (`PaperLib.NumericalAnalysis.Approximation.Trapezoidal`).
   - `TableBC2D`, `domainFluxHx2D`, `domainFluxHy2D`, `domainBoundaryU2D`,
     `secondOrderDomainStepU2D`, `secondOrderDomainStepV2D`, `adaptiveDomainStepU2D`,
     `adaptiveDomainStepV2D`: finite-domain $\{0, \dots, M\}^2$ solvers wiring open and
     partially-open boundary conditions and corner averages (Section 6.4).
   - `partiallyOpenExactU2D`, `partiallyOpenExactV2D`, `partiallyOpenExactL2D`: exact steady-state
     profiles from Example 9 (Section 7.2) together with the 1D steady-state profiles
     `exactSteadyU1D`, `exactSteadyV1D` from Section 7.1 (lines 1951–1957).

## Main declarations

- `Papers.arxiv_2310_13971`: `discreteSlopeX2D`, `discreteSlopeY2D`, `cellAvgAlpha2D`,
  `cellAvgBeta2D`, `musclSlopeX2D`, `musclSlopeY2D`, `musclLeftX2D`, `musclRightX2D`,
  `musclLeftY2D`, `musclRightY2D`, `vertexAvgLeftX2D`, `vertexAvgRightX2D`,
  `vertexAvgLeftY2D`, `vertexAvgRightY2D`, `tildeFluxSq2D`, `fluxG2D`, `fluxG2D_def`,
  `fluxG2D_nonpos`, `fluxG2D_zero_of_unit_gradient`, `exchangeSource2D`, `fluxHx2D`, `fluxHy2D`,
  `rkStep1U2D`, `rkStep1V2D`, `secondOrderStepU2D`, `secondOrderStepV2D`, `rkStep1U2D_ge`,
  `vertexResidual2D`, `cellIndicatorX2D`, `cellIndicatorY2D`, `cellIndicator2D`,
  `cellIndicator2D_nonneg`, `cellIndicator2D_le_two`, `cellIndicator2D_eq_zero`,
  `adaptiveLeftX2D`, `adaptiveRightX2D`, `adaptiveLeftY2D`, `adaptiveRightY2D`,
  `adaptiveStageU2D`, `adaptiveStageV2D`, `adaptiveStepU2D`, `adaptiveStepV2D`,
  `adaptiveStageU2D_of_indicator_zero`, `adaptiveStageU2D_cellIndicator2D_of_zero`,
  `transportRaySplitF1`, `transportRaySplitF2`,
  `transportRaySplit_add`, `transportRaySplit_nonneg`, `openTableSplitF1`, `openTableSplitF2`,
  `openTableSplit_add_off_diagonals`, `openTableSplit_nonneg`, `partiallyOpenRayAngle`,
  `partiallyOpenSplitF1`, `partiallyOpenSplitF2`, `partiallyOpenSplit_add`,
  `partiallyOpenSplit_nonneg`, `partiallyOpenSplit_of_le`, `partiallyOpenSplit_of_gt`,
  `discreteSourceBx2D`, `discreteSourceBy2D`, `discreteSourceBx2D_const`,
  `discreteSourceBy2D_const`, `discreteSourceBx2D_nonneg`, `discreteSourceBy2D_nonneg`,
  `discreteSource2D_openTableSplit_nonneg`, `discreteSource2D_partiallyOpenSplit_nonneg`,
  `openTableBoundaryFlux2D`, `partiallyOpenWallUpdateU2D`,
  `partiallyOpenWallFluxXLeft2D`, `partiallyOpenWallFluxXRight2D`, `partiallyOpenBottomU2D`,
  `partiallyOpenBottomFluxY2D`, `partiallyOpenWallFluxYTop2D`, `TableBC2D`,
  `domainFluxHx2D`, `domainFluxHy2D`, `domainBoundaryU2D`, `cellIndicatorDomain2D`,
  `maskCell2D`, `maskXEdge2D`, `maskYEdge2D`,
  `adaptiveDomainStageU2D`, `adaptiveDomainStageV2D`, `secondOrderDomainStepU2D`,
  `secondOrderDomainStepV2D`, `adaptiveDomainStepU2D`, `adaptiveDomainStepV2D`,
  `domainStepU2D_open_bdry`, `domainBoundaryU2D_corner_zero`, `adaptiveDomainStageU2D_of_zero`,
  `exactSteadyU1D`, `exactSteadyV1D`, `exactSteadyV1D_eq_mul_abs`,
  `partiallyOpenExactU2D`, `partiallyOpenDist2D`, `partiallyOpenExactL2D`,
  `partiallyOpenExactV2D`, `partiallyOpenExactU2D_interface`.

## Source correspondence

- `arxive.tex` (`arXiv:2310.13971v2`):
  - Section 6.1 (lines 1530–1679): 2D second-order MUSCL SSP-RK2 scheme.
  - Section 6.2 (lines 1680–1709): 2D adaptive steady-state indicator $\Theta_{i,k}^n$ and
    adaptive scheme.
  - Section 6.3 (lines 1711–1799): transport-ray splitting, partially-open-table angle
    $\arctan(y / (x - 1/2))$, and composite trapezoidal approximations for $B_{i,k}^x, B_{i,k}^y$.
  - Section 6.4 (lines 1841–1909): 2D open and partially open table boundary conditions.
  - Section 7.1 (lines 1951–1957) and Section 7.2 (Example 9, lines 2367–2389): exact
    steady-state formulas.

## Formalization Notes

- Section 6 contains several formula slips recorded in `README.md#formalization-notes` and witnessed
  in `ErrataWitnesses.lean`: missing `-1` in `D\beta` centered difference (line 1562); swapped
  `(\alpha_R, v_L)` arguments in `H^{n,x}`, `H^{n,y}` (lines 1641–1642, 1695–1696); `-1` inside
  the square root in the 2D RK step-1 $v$-update (line 1669); stray time index `n` in
  `\Theta_{i,k}^n` (line 1701); and overlapping `x_{i+1/2} > 0.5` conditions in Case 2 bottom
  flux `H_{i,1/2}^{n,y}` (lines 1894–1896).
-/

public section

namespace Papers.arxiv_2310_13971

/-! ### 1. 2D Cartesian Grid Differences and Directional MUSCL Reconstruction -/

section Grid2D

/-- Horizontal discrete slope $\alpha_{i, k+1/2} = (u_{i+1/2, k+1/2} - u_{i-1/2, k+1/2}) / h$
on a uniform 2D Cartesian grid of spacing $h$. -/
noncomputable def discreteSlopeX2D (h : ℝ) (u : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  (u i k - u (i - 1) k) / h

/-- Definitional unfolding of `discreteSlopeX2D`. -/
theorem discreteSlopeX2D_def (h : ℝ) (u : ℤ → ℤ → ℝ) (i k : ℤ) :
    discreteSlopeX2D h u i k = (u i k - u (i - 1) k) / h := by rfl

/-- Vertical discrete slope $\beta_{i+1/2, k} = (u_{i+1/2, k+1/2} - u_{i+1/2, k-1/2}) / h$
on a uniform 2D Cartesian grid of spacing $h$. -/
noncomputable def discreteSlopeY2D (h : ℝ) (u : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  (u i k - u i (k - 1)) / h

/-- Definitional unfolding of `discreteSlopeY2D`. -/
theorem discreteSlopeY2D_def (h : ℝ) (u : ℤ → ℤ → ℝ) (i k : ℤ) :
    discreteSlopeY2D h u i k = (u i k - u i (k - 1)) / h := by rfl

/-- Cell-centered horizontal slope average $\alpha_{i,k} = \tfrac{1}{2}(\alpha_{i, k+1/2} +
\alpha_{i, k-1/2})$. -/
noncomputable def cellAvgAlpha2D (h : ℝ) (u : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (discreteSlopeX2D h u i k + discreteSlopeX2D h u i (k - 1))

/-- Definitional unfolding of `cellAvgAlpha2D`. -/
theorem cellAvgAlpha2D_def (h : ℝ) (u : ℤ → ℤ → ℝ) (i k : ℤ) :
    cellAvgAlpha2D h u i k =
      (1 / 2 : ℝ) * (discreteSlopeX2D h u i k + discreteSlopeX2D h u i (k - 1)) := by rfl

/-- Cell-centered vertical slope average $\beta_{i,k} = \tfrac{1}{2}(\beta_{i+1/2, k} +
\beta_{i-1/2, k})$. -/
noncomputable def cellAvgBeta2D (h : ℝ) (u : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (discreteSlopeY2D h u i k + discreteSlopeY2D h u (i - 1) k)

/-- Definitional unfolding of `cellAvgBeta2D`. -/
theorem cellAvgBeta2D_def (h : ℝ) (u : ℤ → ℤ → ℝ) (i k : ℤ) :
    cellAvgBeta2D h u i k =
      (1 / 2 : ℝ) * (discreteSlopeY2D h u i k + discreteSlopeY2D h u (i - 1) k) := by rfl

/-- Horizontal MUSCL slope $D^x z_{i, k}$ along the first index. -/
noncomputable def musclSlopeX2D (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  musclSlope θ (fun j ↦ z j k) i

/-- Definitional unfolding of `musclSlopeX2D`. -/
theorem musclSlopeX2D_def (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) :
    musclSlopeX2D θ z i k = musclSlope θ (fun j ↦ z j k) i := by rfl

/-- Vertical MUSCL slope $D^y z_{i, k}$ along the second index. -/
noncomputable def musclSlopeY2D (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  musclSlope θ (fun l ↦ z i l) k

/-- Definitional unfolding of `musclSlopeY2D`. -/
theorem musclSlopeY2D_def (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) :
    musclSlopeY2D θ z i k = musclSlope θ (fun l ↦ z i l) k := by rfl

/-- Horizontal left-side MUSCL interface value $z_{i+1/2, L, k}$. -/
noncomputable def musclLeftX2D (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  musclLeft θ (fun j ↦ z j k) i

/-- Definitional unfolding of `musclLeftX2D`. -/
theorem musclLeftX2D_def (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) :
    musclLeftX2D θ z i k = musclLeft θ (fun j ↦ z j k) i := by rfl

/-- Horizontal right-side MUSCL interface value $z_{i-1/2, R, k}$. -/
noncomputable def musclRightX2D (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  musclRight θ (fun j ↦ z j k) i

/-- Definitional unfolding of `musclRightX2D`. -/
theorem musclRightX2D_def (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) :
    musclRightX2D θ z i k = musclRight θ (fun j ↦ z j k) i := by rfl

/-- Vertical bottom-side (left) MUSCL interface value $z_{i, k+1/2, L}$. -/
noncomputable def musclLeftY2D (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  musclLeft θ (fun l ↦ z i l) k

/-- Definitional unfolding of `musclLeftY2D`. -/
theorem musclLeftY2D_def (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) :
    musclLeftY2D θ z i k = musclLeft θ (fun l ↦ z i l) k := by rfl

/-- Vertical top-side (right) MUSCL interface value $z_{i, k-1/2, R}$. -/
noncomputable def musclRightY2D (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  musclRight θ (fun l ↦ z i l) k

/-- Definitional unfolding of `musclRightY2D`. -/
theorem musclRightY2D_def (θ : ℝ) (z : ℤ → ℤ → ℝ) (i k : ℤ) :
    musclRightY2D θ z i k = musclRight θ (fun l ↦ z i l) k := by rfl

/-- Left-side vertex-averaged rolling value $v_{i+1/2, L, k+1/2} =
\tfrac{1}{2}(v_{i+1/2, L, k} + v_{i+1/2, L, k+1})$. -/
noncomputable def vertexAvgLeftX2D (θ : ℝ) (v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  (musclLeftX2D θ v i k + musclLeftX2D θ v i (k + 1)) / 2

/-- Definitional unfolding of `vertexAvgLeftX2D`. -/
theorem vertexAvgLeftX2D_def (θ : ℝ) (v : ℤ → ℤ → ℝ) (i k : ℤ) :
    vertexAvgLeftX2D θ v i k = (musclLeftX2D θ v i k + musclLeftX2D θ v i (k + 1)) / 2 := by rfl

/-- Right-side vertex-averaged rolling value $v_{i+1/2, R, k+1/2}$. -/
noncomputable def vertexAvgRightX2D (θ : ℝ) (v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  (musclRightX2D θ v (i + 1) k + musclRightX2D θ v (i + 1) (k + 1)) / 2

/-- Definitional unfolding of `vertexAvgRightX2D`. -/
theorem vertexAvgRightX2D_def (θ : ℝ) (v : ℤ → ℤ → ℝ) (i k : ℤ) :
    vertexAvgRightX2D θ v i k =
      (musclRightX2D θ v (i + 1) k + musclRightX2D θ v (i + 1) (k + 1)) / 2 := by rfl

/-- Bottom-side vertex-averaged rolling value $v_{i+1/2, k+1/2, L}$. -/
noncomputable def vertexAvgLeftY2D (θ : ℝ) (v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  (musclLeftY2D θ v i k + musclLeftY2D θ v (i + 1) k) / 2

/-- Definitional unfolding of `vertexAvgLeftY2D`. -/
theorem vertexAvgLeftY2D_def (θ : ℝ) (v : ℤ → ℤ → ℝ) (i k : ℤ) :
    vertexAvgLeftY2D θ v i k = (musclLeftY2D θ v i k + musclLeftY2D θ v (i + 1) k) / 2 := by rfl

/-- Top-side vertex-averaged rolling value $v_{i+1/2, k+1/2, R}$. -/
noncomputable def vertexAvgRightY2D (θ : ℝ) (v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  (musclRightY2D θ v i (k + 1) + musclRightY2D θ v (i + 1) (k + 1)) / 2

/-- Definitional unfolding of `vertexAvgRightY2D`. -/
theorem vertexAvgRightY2D_def (θ : ℝ) (v : ℤ → ℤ → ℝ) (i k : ℤ) :
    vertexAvgRightY2D θ v i k =
      (musclRightY2D θ v i (k + 1) + musclRightY2D θ v (i + 1) (k + 1)) / 2 := by rfl

/-- Nonnegativity of `vertexAvgLeftX2D` when `v ≥ 0` and $\theta \in [0, 1]$. -/
theorem vertexAvgLeftX2D_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {v : ℤ → ℤ → ℝ}
    (hv : ∀ j l, 0 ≤ v j l) (i k : ℤ) : 0 ≤ vertexAvgLeftX2D θ v i k := by
  rw [vertexAvgLeftX2D_def]
  have h1 : 0 ≤ musclLeftX2D θ v i k := musclLeft_nonneg_of_nonneg hθ0 hθ1 (fun j ↦ hv j k) i
  have h2 : 0 ≤ musclLeftX2D θ v i (k + 1) :=
    musclLeft_nonneg_of_nonneg hθ0 hθ1 (fun j ↦ hv j (k + 1)) i
  linarith

end Grid2D

/-! ### 2. 2D Numerical Fluxes $G$, $H^x$, $H^y$ and SSP-RK2 Scheme -/

section Fluxes2D

/-- Directional Godunov squared-slope approximation
$\tilde{G} = (\max(|\max(a_L, 0)|, |\min(a_R, 0)|))^2$. -/
noncomputable def tildeFluxSq2D (aL aR : ℝ) : ℝ :=
  (max |max aL 0| |min aR 0|) ^ 2

/-- Definitional unfolding of `tildeFluxSq2D`. -/
theorem tildeFluxSq2D_def (aL aR : ℝ) :
    tildeFluxSq2D aL aR = (max |max aL 0| |min aR 0|) ^ 2 := by rfl

/-- Nonnegativity of `tildeFluxSq2D`. -/
theorem tildeFluxSq2D_nonneg (aL aR : ℝ) : 0 ≤ tildeFluxSq2D aL aR :=
  sq_nonneg _

/-- Two-dimensional standing-layer numerical flux $G_{i+1/2, k+1/2}$,
approximating $(\sqrt{u_x^2 + u_y^2} - 1) v$ at vertex $(x_{i+1/2}, y_{k+1/2})$. -/
noncomputable def fluxG2D (aL aR bL bR vLx vRx vLy vRy : ℝ) : ℝ :=
  let gX := tildeFluxSq2D aL aR
  let gY := tildeFluxSq2D bL bR
  let wLx := (Real.sqrt (|max aL 0| ^ 2 + gY) - 1) * vLx
  let wRx := (Real.sqrt (|min aR 0| ^ 2 + gY) - 1) * vRx
  let wLy := (Real.sqrt (|max bL 0| ^ 2 + gX) - 1) * vLy
  let wRy := (Real.sqrt (|min bR 0| ^ 2 + gX) - 1) * vRy
  max (max wLx wRx) (max wLy wRy)

/-- Definitional unfolding of `fluxG2D`. -/
theorem fluxG2D_def (aL aR bL bR vLx vRx vLy vRy : ℝ) :
    fluxG2D aL aR bL bR vLx vRx vLy vRy =
      max (max ((Real.sqrt (|max aL 0| ^ 2 + tildeFluxSq2D bL bR) - 1) * vLx)
              ((Real.sqrt (|min aR 0| ^ 2 + tildeFluxSq2D bL bR) - 1) * vRx))
          (max ((Real.sqrt (|max bL 0| ^ 2 + tildeFluxSq2D aL aR) - 1) * vLy)
              ((Real.sqrt (|min bR 0| ^ 2 + tildeFluxSq2D aL aR) - 1) * vRy)) := by rfl

/-- Nonpositivity of `fluxG2D` whenever the 2D gradient-magnitude bound
`tildeFluxSq2D aL aR + tildeFluxSq2D bL bR ≤ 1` holds and all four rolling values are nonnegative.
-/
theorem fluxG2D_nonpos {aL aR bL bR vLx vRx vLy vRy : ℝ}
    (hgrad : tildeFluxSq2D aL aR + tildeFluxSq2D bL bR ≤ 1)
    (hvLx : 0 ≤ vLx) (hvRx : 0 ≤ vRx) (hvLy : 0 ≤ vLy) (hvRy : 0 ≤ vRy) :
    fluxG2D aL aR bL bR vLx vRx vLy vRy ≤ 0 := by
  rw [fluxG2D_def]
  have hsq1 : |max aL 0| ^ 2 ≤ tildeFluxSq2D aL aR := by
    rw [tildeFluxSq2D_def]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hsq2 : |min aR 0| ^ 2 ≤ tildeFluxSq2D aL aR := by
    rw [tildeFluxSq2D_def]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have hsq3 : |max bL 0| ^ 2 ≤ tildeFluxSq2D bL bR := by
    rw [tildeFluxSq2D_def]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hsq4 : |min bR 0| ^ 2 ≤ tildeFluxSq2D bL bR := by
    rw [tildeFluxSq2D_def]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have hsqrt : ∀ s : ℝ, s ≤ 1 → Real.sqrt s - 1 ≤ 0 := fun s hs ↦ by
    have := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_one] at this
    linarith
  exact max_le
    (max_le (mul_nonpos_of_nonpos_of_nonneg (hsqrt _ (by linarith)) hvLx)
            (mul_nonpos_of_nonpos_of_nonneg (hsqrt _ (by linarith)) hvRx))
    (max_le (mul_nonpos_of_nonpos_of_nonneg (hsqrt _ (by linarith)) hvLy)
            (mul_nonpos_of_nonpos_of_nonneg (hsqrt _ (by linarith)) hvRy))

/-- Consistency of `fluxG2D` at a smooth unit-slope profile: when $a_L = a_R = a$, $b_L = b_R = b$,
$a^2 + b^2 = 1$, and $v \ge 0$, `fluxG2D a a b b v v v v = 0`. -/
theorem fluxG2D_zero_of_unit_gradient {a b v : ℝ} (hunit : a ^ 2 + b ^ 2 = 1) (hv : 0 ≤ v) :
    fluxG2D a a b b v v v v = 0 := by
  have hgx : tildeFluxSq2D a a = a ^ 2 := by
    rw [tildeFluxSq2D_def]
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, min_eq_left ha, abs_zero, abs_of_nonpos ha,
        max_eq_right (by linarith : (0 : ℝ) ≤ -a)]
      ring
    · rw [max_eq_left ha, min_eq_right ha, abs_zero, abs_of_nonneg ha,
        max_eq_left ha]
  have hgy : tildeFluxSq2D b b = b ^ 2 := by
    rw [tildeFluxSq2D_def]
    rcases le_total b 0 with hb | hb
    · rw [max_eq_right hb, min_eq_left hb, abs_zero, abs_of_nonpos hb,
        max_eq_right (by linarith : (0 : ℝ) ≤ -b)]
      ring
    · rw [max_eq_left hb, min_eq_right hb, abs_zero, abs_of_nonneg hb,
        max_eq_left hb]
  apply le_antisymm
  · exact fluxG2D_nonpos (by rw [hgx, hgy, hunit]) hv hv hv hv
  · rw [fluxG2D_def, hgx, hgy]
    rcases le_total a 0 with ha | ha
    · have hmin : |min a 0| ^ 2 = a ^ 2 := by
        rw [min_eq_left ha, abs_of_nonpos ha]; ring
      have hterm : (Real.sqrt (|min a 0| ^ 2 + b ^ 2) - 1) * v = 0 := by
        rw [hmin, hunit, Real.sqrt_one]; ring
      exact le_trans (le_of_eq hterm.symm) ((le_max_right _ _).trans (le_max_left _ _))
    · have hmax : |max a 0| ^ 2 = a ^ 2 := by
        rw [max_eq_left ha, abs_of_nonneg ha]
      have hterm : (Real.sqrt (|max a 0| ^ 2 + b ^ 2) - 1) * v = 0 := by
        rw [hmax, hunit, Real.sqrt_one]; ring
      exact le_trans (le_of_eq hterm.symm) ((le_max_left _ _).trans (le_max_left _ _))

/-- Two-dimensional exchange source term $(\sqrt{\alpha^2 + \beta^2} - 1) v$. -/
noncomputable def exchangeSource2D (α β v : ℝ) : ℝ :=
  (Real.sqrt (α ^ 2 + β ^ 2) - 1) * v

/-- Definitional unfolding of `exchangeSource2D`. -/
theorem exchangeSource2D_def (α β v : ℝ) :
    exchangeSource2D α β v = (Real.sqrt (α ^ 2 + β ^ 2) - 1) * v := by rfl

/-- Directional horizontal 2D numerical flux $H_{i+1/2, k}^{n, x}$,
ordered as `fluxH (αL, vL, αR, vR, BL, BR)`. -/
noncomputable def fluxHx2D (θ h : ℝ) (Bx u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let α := cellAvgAlpha2D h u
  fluxH (musclLeftX2D θ α i k) (musclLeftX2D θ v i k)
    (musclRightX2D θ α (i + 1) k) (musclRightX2D θ v (i + 1) k)
    (musclLeftX2D θ Bx i k) (musclRightX2D θ Bx (i + 1) k)

/-- Definitional unfolding of `fluxHx2D`. -/
theorem fluxHx2D_def (θ h : ℝ) (Bx u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    fluxHx2D θ h Bx u v i k =
      fluxH (musclLeftX2D θ (cellAvgAlpha2D h u) i k) (musclLeftX2D θ v i k)
        (musclRightX2D θ (cellAvgAlpha2D h u) (i + 1) k) (musclRightX2D θ v (i + 1) k)
        (musclLeftX2D θ Bx i k) (musclRightX2D θ Bx (i + 1) k) := by rfl

/-- Directional vertical 2D numerical flux $H_{i, k+1/2}^{n, y}$,
ordered as `fluxH (βL, vL, βR, vR, BL, BR)`. -/
noncomputable def fluxHy2D (θ h : ℝ) (By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let β := cellAvgBeta2D h u
  fluxH (musclLeftY2D θ β i k) (musclLeftY2D θ v i k)
    (musclRightY2D θ β i (k + 1)) (musclRightY2D θ v i (k + 1))
    (musclLeftY2D θ By i k) (musclRightY2D θ By i (k + 1))

/-- Definitional unfolding of `fluxHy2D`. -/
theorem fluxHy2D_def (θ h : ℝ) (By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    fluxHy2D θ h By u v i k =
      fluxH (musclLeftY2D θ (cellAvgBeta2D h u) i k) (musclLeftY2D θ v i k)
        (musclRightY2D θ (cellAvgBeta2D h u) i (k + 1)) (musclRightY2D θ v i (k + 1))
        (musclLeftY2D θ By i k) (musclRightY2D θ By i (k + 1)) := by rfl

/-- 2D RK step-1 update for $u_{i+1/2, k+1/2}^{n,*}$. -/
noncomputable def rkStep1U2D (h dt θ : ℝ) (u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let α := discreteSlopeX2D h u
  let β := discreteSlopeY2D h u
  u i k - dt * fluxG2D
    (musclLeftX2D θ α i k) (musclRightX2D θ α (i + 1) k)
    (musclLeftY2D θ β i k) (musclRightY2D θ β i (k + 1))
    (vertexAvgLeftX2D θ v i k) (vertexAvgRightX2D θ v i k)
    (vertexAvgLeftY2D θ v i k) (vertexAvgRightY2D θ v i k)

/-- Definitional unfolding of `rkStep1U2D`. -/
theorem rkStep1U2D_def (h dt θ : ℝ) (u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    rkStep1U2D h dt θ u v i k =
      u i k - dt * fluxG2D
        (musclLeftX2D θ (discreteSlopeX2D h u) i k)
        (musclRightX2D θ (discreteSlopeX2D h u) (i + 1) k)
        (musclLeftY2D θ (discreteSlopeY2D h u) i k)
        (musclRightY2D θ (discreteSlopeY2D h u) i (k + 1))
        (vertexAvgLeftX2D θ v i k) (vertexAvgRightX2D θ v i k)
        (vertexAvgLeftY2D θ v i k) (vertexAvgRightY2D θ v i k) := by rfl

/-- 2D RK step-1 update for $v_{i, k}^{n,*}$. -/
noncomputable def rkStep1V2D (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let lam := dt / h
  let α := cellAvgAlpha2D h u
  let β := cellAvgBeta2D h u
  v i k - lam * (fluxHx2D θ h Bx u v i k - fluxHx2D θ h Bx u v (i - 1) k) -
    lam * (fluxHy2D θ h By u v i k - fluxHy2D θ h By u v i (k - 1)) +
    dt * exchangeSource2D (musclLeftX2D θ α i k) (musclLeftY2D θ β i k) (v i k)

/-- Definitional unfolding of `rkStep1V2D`. -/
theorem rkStep1V2D_def (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    rkStep1V2D h dt θ Bx By u v i k =
      v i k - (dt / h) * (fluxHx2D θ h Bx u v i k - fluxHx2D θ h Bx u v (i - 1) k) -
        (dt / h) * (fluxHy2D θ h By u v i k - fluxHy2D θ h By u v i (k - 1)) +
        dt * exchangeSource2D (musclLeftX2D θ (cellAvgAlpha2D h u) i k)
          (musclLeftY2D θ (cellAvgBeta2D h u) i k) (v i k) := by rfl

/-- Full 2D SSP-RK2 update for $u_{i+1/2, k+1/2}^{n+1}$. -/
noncomputable def secondOrderStepU2D (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let uStar := rkStep1U2D h dt θ u v
  let vStar := rkStep1V2D h dt θ Bx By u v
  (1 / 2 : ℝ) * (u i k + rkStep1U2D h dt θ uStar vStar i k)

/-- Definitional unfolding of `secondOrderStepU2D`. -/
theorem secondOrderStepU2D_def (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    secondOrderStepU2D h dt θ Bx By u v i k =
      (1 / 2 : ℝ) * (u i k + rkStep1U2D h dt θ (rkStep1U2D h dt θ u v)
        (rkStep1V2D h dt θ Bx By u v) i k) := by rfl

/-- Full 2D SSP-RK2 update for $v_{i, k}^{n+1}$. -/
noncomputable def secondOrderStepV2D (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let uStar := rkStep1U2D h dt θ u v
  let vStar := rkStep1V2D h dt θ Bx By u v
  (1 / 2 : ℝ) * (v i k + rkStep1V2D h dt θ Bx By uStar vStar i k)

/-- Definitional unfolding of `secondOrderStepV2D`. -/
theorem secondOrderStepV2D_def (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    secondOrderStepV2D h dt θ Bx By u v i k =
      (1 / 2 : ℝ) * (v i k + rkStep1V2D h dt θ Bx By (rkStep1U2D h dt θ u v)
        (rkStep1V2D h dt θ Bx By u v) i k) := by rfl

/-- Monotonicity of the 2D standing-layer stage update `rkStep1U2D`: whenever the reconstructed
gradient bound holds, $\theta \in [0, 1]$, $\Delta t \ge 0$, and $v \ge 0$,
`u i k ≤ rkStep1U2D h dt θ u v i k`. -/
theorem rkStep1U2D_ge {h dt θ : ℝ} {u v : ℤ → ℤ → ℝ}
    (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hv : ∀ j l, 0 ≤ v j l) {i k : ℤ}
    (hgrad :
      tildeFluxSq2D (musclLeftX2D θ (discreteSlopeX2D h u) i k)
        (musclRightX2D θ (discreteSlopeX2D h u) (i + 1) k) +
      tildeFluxSq2D (musclLeftY2D θ (discreteSlopeY2D h u) i k)
        (musclRightY2D θ (discreteSlopeY2D h u) i (k + 1)) ≤ 1) :
    u i k ≤ rkStep1U2D h dt θ u v i k := by
  rw [rkStep1U2D_def]
  have hvLx : 0 ≤ vertexAvgLeftX2D θ v i k := vertexAvgLeftX2D_nonneg hθ0 hθ1 hv i k
  have hvRx : 0 ≤ vertexAvgRightX2D θ v i k := by
    rw [vertexAvgRightX2D_def]
    have h1 : 0 ≤ musclRightX2D θ v (i + 1) k :=
      musclRight_nonneg_of_nonneg hθ0 hθ1 (fun j ↦ hv j k) (i + 1)
    have h2 : 0 ≤ musclRightX2D θ v (i + 1) (k + 1) :=
      musclRight_nonneg_of_nonneg hθ0 hθ1 (fun j ↦ hv j (k + 1)) (i + 1)
    linarith
  have hvLy : 0 ≤ vertexAvgLeftY2D θ v i k := by
    rw [vertexAvgLeftY2D_def]
    have h1 : 0 ≤ musclLeftY2D θ v i k :=
      musclLeft_nonneg_of_nonneg hθ0 hθ1 (fun l ↦ hv i l) k
    have h2 : 0 ≤ musclLeftY2D θ v (i + 1) k :=
      musclLeft_nonneg_of_nonneg hθ0 hθ1 (fun l ↦ hv (i + 1) l) k
    linarith
  have hvRy : 0 ≤ vertexAvgRightY2D θ v i k := by
    rw [vertexAvgRightY2D_def]
    have h1 : 0 ≤ musclRightY2D θ v i (k + 1) :=
      musclRight_nonneg_of_nonneg hθ0 hθ1 (fun l ↦ hv i l) (k + 1)
    have h2 : 0 ≤ musclRightY2D θ v (i + 1) (k + 1) :=
      musclRight_nonneg_of_nonneg hθ0 hθ1 (fun l ↦ hv (i + 1) l) (k + 1)
    linarith
  have hG : fluxG2D _ _ _ _ _ _ _ _ ≤ 0 := fluxG2D_nonpos hgrad hvLx hvRx hvLy hvRy
  linarith [mul_nonpos_of_nonneg_of_nonpos hdt hG]

end Fluxes2D

/-! ### 3. 2D Adaptive Steady-State Indicator and Adaptive Scheme (Section 6.2) -/

section Adaptive2D

/-- First-order 2D vertex residual
$\mathcal{E}_{i+1/2, k+1/2}^n = \sqrt{([H_{i+1/2, k}^{n, x}] + [H_{i, k+1/2}^{n, y}])^2 +
(G_{i+1/2, k+1/2}^n)^2}$. -/
noncomputable def vertexResidual2D (h : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let α := discreteSlopeX2D h u
  let β := discreteSlopeY2D h u
  let G := fluxG2D (α i k) (α (i + 1) k) (β i k) (β i (k + 1))
    ((v i k + v i (k + 1)) / 2) ((v (i + 1) k + v (i + 1) (k + 1)) / 2)
    ((v i k + v (i + 1) k) / 2) ((v i (k + 1) + v (i + 1) (k + 1)) / 2)
  let HxJump := fluxHx2D 0 h Bx u v i k - fluxHx2D 0 h Bx u v (i - 1) k
  let HyJump := fluxHy2D 0 h By u v i k - fluxHy2D 0 h By u v i (k - 1)
  Real.sqrt ((HxJump + HyJump) ^ 2 + G ^ 2)

/-- Definitional unfolding of `vertexResidual2D`. -/
theorem vertexResidual2D_def (h : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    vertexResidual2D h Bx By u v i k =
      Real.sqrt
        (((fluxHx2D 0 h Bx u v i k - fluxHx2D 0 h Bx u v (i - 1) k) +
            (fluxHy2D 0 h By u v i k - fluxHy2D 0 h By u v i (k - 1))) ^ 2 +
          (fluxG2D (discreteSlopeX2D h u i k) (discreteSlopeX2D h u (i + 1) k)
            (discreteSlopeY2D h u i k) (discreteSlopeY2D h u i (k + 1))
            ((v i k + v i (k + 1)) / 2) ((v (i + 1) k + v (i + 1) (k + 1)) / 2)
            ((v i k + v (i + 1) k) / 2) ((v i (k + 1) + v (i + 1) (k + 1)) / 2)) ^ 2) := by rfl

/-- Horizontal directional 2D indicator $\Theta_{i, k}^{n, x} = \Theta(\mathcal{E}_{i-1/2, k+1/2}^n
+ \mathcal{E}_{i+1/2, k+1/2}^n)$. -/
noncomputable def cellIndicatorX2D (h : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  smoothIndicator h (vertexResidual2D h Bx By u v (i - 1) k + vertexResidual2D h Bx By u v i k)

/-- Definitional unfolding of `cellIndicatorX2D`. -/
theorem cellIndicatorX2D_def (h : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    cellIndicatorX2D h Bx By u v i k =
      smoothIndicator h
        (vertexResidual2D h Bx By u v (i - 1) k + vertexResidual2D h Bx By u v i k) := by rfl

/-- Vertical directional 2D indicator $\Theta_{i, k}^{n, y} = \Theta(\mathcal{E}_{i+1/2, k-1/2}^n
+ \mathcal{E}_{i+1/2, k+1/2}^n)$. -/
noncomputable def cellIndicatorY2D (h : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  smoothIndicator h (vertexResidual2D h Bx By u v i (k - 1) + vertexResidual2D h Bx By u v i k)

/-- Definitional unfolding of `cellIndicatorY2D`. -/
theorem cellIndicatorY2D_def (h : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    cellIndicatorY2D h Bx By u v i k =
      smoothIndicator h
        (vertexResidual2D h Bx By u v i (k - 1) + vertexResidual2D h Bx By u v i k) := by rfl

/-- Combined 2D cell indicator $\Theta_{i, k}^n = \Theta_{i, k}^{n, x} + \Theta_{i, k}^{n, y}$.
-/
noncomputable def cellIndicator2D (h : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  cellIndicatorX2D h Bx By u v i k + cellIndicatorY2D h Bx By u v i k

/-- Definitional unfolding of `cellIndicator2D`. -/
theorem cellIndicator2D_def (h : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    cellIndicator2D h Bx By u v i k =
      cellIndicatorX2D h Bx By u v i k + cellIndicatorY2D h Bx By u v i k := by rfl

/-- Nonnegativity of `cellIndicator2D`. -/
theorem cellIndicator2D_nonneg (h : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    0 ≤ cellIndicator2D h Bx By u v i k :=
  add_nonneg (smoothIndicator_nonneg _ _) (smoothIndicator_nonneg _ _)

/-- Upper bound `cellIndicator2D ≤ 2` (sum of two `[0, 1]` indicators). -/
theorem cellIndicator2D_le_two (h : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    cellIndicator2D h Bx By u v i k ≤ 2 := by
  rw [cellIndicator2D_def, cellIndicatorX2D_def, cellIndicatorY2D_def]
  linarith [smoothIndicator_le_one h
    (vertexResidual2D h Bx By u v (i - 1) k + vertexResidual2D h Bx By u v i k),
    smoothIndicator_le_one h
      (vertexResidual2D h Bx By u v i (k - 1) + vertexResidual2D h Bx By u v i k)]

/-- Vanishing of `cellIndicator2D` whenever the first-order 2D vertex residuals vanish on the
adjacent vertices `(i-1, k)`, `(i, k-1)`, and `(i, k)`. -/
theorem cellIndicator2D_eq_zero {h : ℝ} {Bx By u v : ℤ → ℤ → ℝ} {i k : ℤ}
    (h1 : vertexResidual2D h Bx By u v (i - 1) k = 0)
    (h2 : vertexResidual2D h Bx By u v i (k - 1) = 0)
    (h3 : vertexResidual2D h Bx By u v i k = 0) :
    cellIndicator2D h Bx By u v i k = 0 := by
  simp [cellIndicator2D_def, cellIndicatorX2D_def, cellIndicatorY2D_def, h1, h2, h3]

/-- Directional adaptive 2D horizontal left interface reconstruction along the first index using
indicator field `Θ`. -/
noncomputable def adaptiveLeftX2D (θ : ℝ) (Θ z : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  adaptiveLeft θ (fun j ↦ Θ j k) (fun j ↦ z j k) i

/-- Definitional unfolding of `adaptiveLeftX2D`. -/
theorem adaptiveLeftX2D_def (θ : ℝ) (Θ z : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveLeftX2D θ Θ z i k = adaptiveLeft θ (fun j ↦ Θ j k) (fun j ↦ z j k) i := by rfl

/-- Directional adaptive 2D horizontal right interface reconstruction. -/
noncomputable def adaptiveRightX2D (θ : ℝ) (Θ z : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  adaptiveRight θ (fun j ↦ Θ j k) (fun j ↦ z j k) i

/-- Definitional unfolding of `adaptiveRightX2D`. -/
theorem adaptiveRightX2D_def (θ : ℝ) (Θ z : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveRightX2D θ Θ z i k = adaptiveRight θ (fun j ↦ Θ j k) (fun j ↦ z j k) i := by rfl

/-- Directional adaptive 2D vertical bottom (left) interface reconstruction. -/
noncomputable def adaptiveLeftY2D (θ : ℝ) (Θ z : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  adaptiveLeft θ (fun l ↦ Θ i l) (fun l ↦ z i l) k

/-- Definitional unfolding of `adaptiveLeftY2D`. -/
theorem adaptiveLeftY2D_def (θ : ℝ) (Θ z : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveLeftY2D θ Θ z i k = adaptiveLeft θ (fun l ↦ Θ i l) (fun l ↦ z i l) k := by rfl

/-- Directional adaptive 2D vertical top (right) interface reconstruction. -/
noncomputable def adaptiveRightY2D (θ : ℝ) (Θ z : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  adaptiveRight θ (fun l ↦ Θ i l) (fun l ↦ z i l) k

/-- Definitional unfolding of `adaptiveRightY2D`. -/
theorem adaptiveRightY2D_def (θ : ℝ) (Θ z : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveRightY2D θ Θ z i k = adaptiveRight θ (fun l ↦ Θ i l) (fun l ↦ z i l) k := by rfl

/-- 2D adaptive stage update for $u_{i+1/2, k+1/2}$. -/
noncomputable def adaptiveStageU2D (h dt θ : ℝ) (Θx Θy u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let α := discreteSlopeX2D h u
  let β := discreteSlopeY2D h u
  let vLx := (adaptiveLeftX2D θ Θx v i k + adaptiveLeftX2D θ Θx v i (k + 1)) / 2
  let vRx := (adaptiveRightX2D θ Θx v (i + 1) k + adaptiveRightX2D θ Θx v (i + 1) (k + 1)) / 2
  let vLy := (adaptiveLeftY2D θ Θy v i k + adaptiveLeftY2D θ Θy v (i + 1) k) / 2
  let vRy := (adaptiveRightY2D θ Θy v i (k + 1) + adaptiveRightY2D θ Θy v (i + 1) (k + 1)) / 2
  u i k - dt * fluxG2D
    (adaptiveLeftX2D θ Θx α i k) (adaptiveRightX2D θ Θx α (i + 1) k)
    (adaptiveLeftY2D θ Θy β i k) (adaptiveRightY2D θ Θy β i (k + 1))
    vLx vRx vLy vRy

/-- Definitional unfolding of `adaptiveStageU2D`. -/
theorem adaptiveStageU2D_def (h dt θ : ℝ) (Θx Θy u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveStageU2D h dt θ Θx Θy u v i k =
      u i k - dt * fluxG2D
        (adaptiveLeftX2D θ Θx (discreteSlopeX2D h u) i k)
        (adaptiveRightX2D θ Θx (discreteSlopeX2D h u) (i + 1) k)
        (adaptiveLeftY2D θ Θy (discreteSlopeY2D h u) i k)
        (adaptiveRightY2D θ Θy (discreteSlopeY2D h u) i (k + 1))
        ((adaptiveLeftX2D θ Θx v i k + adaptiveLeftX2D θ Θx v i (k + 1)) / 2)
        ((adaptiveRightX2D θ Θx v (i + 1) k + adaptiveRightX2D θ Θx v (i + 1) (k + 1)) / 2)
        ((adaptiveLeftY2D θ Θy v i k + adaptiveLeftY2D θ Θy v (i + 1) k) / 2)
        ((adaptiveRightY2D θ Θy v i (k + 1) + adaptiveRightY2D θ Θy v (i + 1) (k + 1)) / 2) := by
  rfl

/-- 2D adaptive stage update for $v_{i, k}$. -/
noncomputable def adaptiveStageV2D (h dt θ : ℝ) (Θx Θy Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let lam := dt / h
  let α := cellAvgAlpha2D h u
  let β := cellAvgBeta2D h u
  let hx : ℤ → ℝ := fun j ↦
    fluxH (adaptiveLeftX2D θ Θx α j k) (adaptiveLeftX2D θ Θx v j k)
      (adaptiveRightX2D θ Θx α (j + 1) k) (adaptiveRightX2D θ Θx v (j + 1) k)
      (adaptiveLeftX2D θ Θx Bx j k) (adaptiveRightX2D θ Θx Bx (j + 1) k)
  let hy : ℤ → ℝ := fun l ↦
    fluxH (adaptiveLeftY2D θ Θy β i l) (adaptiveLeftY2D θ Θy v i l)
      (adaptiveRightY2D θ Θy β i (l + 1)) (adaptiveRightY2D θ Θy v i (l + 1))
      (adaptiveLeftY2D θ Θy By i l) (adaptiveRightY2D θ Θy By i (l + 1))
  v i k - lam * (hx i - hx (i - 1)) - lam * (hy k - hy (k - 1)) +
    dt * exchangeSource2D (adaptiveLeftX2D θ Θx α i k) (adaptiveLeftY2D θ Θy β i k) (v i k)

/-- Definitional unfolding of `adaptiveStageV2D`. -/
theorem adaptiveStageV2D_def (h dt θ : ℝ) (Θx Θy Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveStageV2D h dt θ Θx Θy Bx By u v i k =
      v i k - (dt / h) *
        (fluxH (adaptiveLeftX2D θ Θx (cellAvgAlpha2D h u) i k) (adaptiveLeftX2D θ Θx v i k)
            (adaptiveRightX2D θ Θx (cellAvgAlpha2D h u) (i + 1) k)
            (adaptiveRightX2D θ Θx v (i + 1) k)
            (adaptiveLeftX2D θ Θx Bx i k) (adaptiveRightX2D θ Θx Bx (i + 1) k) -
          fluxH (adaptiveLeftX2D θ Θx (cellAvgAlpha2D h u) (i - 1) k)
            (adaptiveLeftX2D θ Θx v (i - 1) k)
            (adaptiveRightX2D θ Θx (cellAvgAlpha2D h u) (i - 1 + 1) k)
            (adaptiveRightX2D θ Θx v (i - 1 + 1) k)
            (adaptiveLeftX2D θ Θx Bx (i - 1) k) (adaptiveRightX2D θ Θx Bx (i - 1 + 1) k)) -
        (dt / h) *
          (fluxH (adaptiveLeftY2D θ Θy (cellAvgBeta2D h u) i k) (adaptiveLeftY2D θ Θy v i k)
              (adaptiveRightY2D θ Θy (cellAvgBeta2D h u) i (k + 1))
              (adaptiveRightY2D θ Θy v i (k + 1))
              (adaptiveLeftY2D θ Θy By i k) (adaptiveRightY2D θ Θy By i (k + 1)) -
            fluxH (adaptiveLeftY2D θ Θy (cellAvgBeta2D h u) i (k - 1))
              (adaptiveLeftY2D θ Θy v i (k - 1))
              (adaptiveRightY2D θ Θy (cellAvgBeta2D h u) i (k - 1 + 1))
              (adaptiveRightY2D θ Θy v i (k - 1 + 1))
              (adaptiveLeftY2D θ Θy By i (k - 1))
              (adaptiveRightY2D θ Θy By i (k - 1 + 1))) +
        dt * exchangeSource2D (adaptiveLeftX2D θ Θx (cellAvgAlpha2D h u) i k)
          (adaptiveLeftY2D θ Θy (cellAvgBeta2D h u) i k) (v i k) := by rfl

/-- Full 2D adaptive $\mathrm{SO}\text{-}\Theta$ SSP-RK2 update for $u_{i+1/2, k+1/2}^{n+1}$
using the summed cell indicator $\Theta_{i,k}^n = \Theta_{i,k}^{n,x} + \Theta_{i,k}^{n,y}$
(`cellIndicator2D`). -/
noncomputable def adaptiveStepU2D (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let Θ := cellIndicator2D h Bx By u v
  let uStar := adaptiveStageU2D h dt θ Θ Θ u v
  let vStar := adaptiveStageV2D h dt θ Θ Θ Bx By u v
  (1 / 2 : ℝ) * (u i k + adaptiveStageU2D h dt θ Θ Θ uStar vStar i k)

/-- Definitional unfolding of `adaptiveStepU2D`. -/
theorem adaptiveStepU2D_def (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveStepU2D h dt θ Bx By u v i k =
      (1 / 2 : ℝ) * (u i k +
        adaptiveStageU2D h dt θ (cellIndicator2D h Bx By u v) (cellIndicator2D h Bx By u v)
          (adaptiveStageU2D h dt θ (cellIndicator2D h Bx By u v) (cellIndicator2D h Bx By u v)
            u v)
          (adaptiveStageV2D h dt θ (cellIndicator2D h Bx By u v) (cellIndicator2D h Bx By u v)
            Bx By u v) i k) := by rfl

/-- Full 2D adaptive $\mathrm{SO}\text{-}\Theta$ SSP-RK2 update for $v_{i,k}^{n+1}$ using
the summed cell indicator $\Theta_{i,k}^n = \Theta_{i,k}^{n,x} + \Theta_{i,k}^{n,y}$
(`cellIndicator2D`). -/
noncomputable def adaptiveStepV2D (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let Θ := cellIndicator2D h Bx By u v
  let uStar := adaptiveStageU2D h dt θ Θ Θ u v
  let vStar := adaptiveStageV2D h dt θ Θ Θ Bx By u v
  (1 / 2 : ℝ) * (v i k + adaptiveStageV2D h dt θ Θ Θ Bx By uStar vStar i k)

/-- Definitional unfolding of `adaptiveStepV2D`. -/
theorem adaptiveStepV2D_def (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveStepV2D h dt θ Bx By u v i k =
      (1 / 2 : ℝ) * (v i k +
        adaptiveStageV2D h dt θ (cellIndicator2D h Bx By u v) (cellIndicator2D h Bx By u v)
          Bx By
          (adaptiveStageU2D h dt θ (cellIndicator2D h Bx By u v) (cellIndicator2D h Bx By u v)
            u v)
          (adaptiveStageV2D h dt θ (cellIndicator2D h Bx By u v) (cellIndicator2D h Bx By u v)
            Bx By u v) i k) := by rfl

/-- Reduction of `adaptiveStageU2D` to the first-order update `rkStep1U2D h dt 0` whenever the
directional indicators `Θx` and `Θy` vanish on the four cells adjacent to vertex `(i, k)`. -/
theorem adaptiveStageU2D_of_indicator_zero {h dt θ : ℝ} {Θx Θy u v : ℤ → ℤ → ℝ} {i k : ℤ}
    (hxL : Θx i k = 0) (hxR : Θx (i + 1) k = 0)
    (hyB : Θy i k = 0) (hyT : Θy i (k + 1) = 0)
    (hvxB : Θx i (k + 1) = 0) (hvxT : Θx (i + 1) (k + 1) = 0)
    (hvyR : Θy (i + 1) k = 0) (hvyT : Θy (i + 1) (k + 1) = 0) :
    adaptiveStageU2D h dt θ Θx Θy u v i k = rkStep1U2D h dt 0 u v i k := by
  simp [adaptiveStageU2D, rkStep1U2D_def, adaptiveLeftX2D, adaptiveRightX2D, adaptiveLeftY2D,
    adaptiveRightY2D, musclLeftX2D_def, musclRightX2D_def, musclLeftY2D_def, musclRightY2D_def,
    vertexAvgLeftX2D_def, vertexAvgRightX2D_def, vertexAvgLeftY2D_def, vertexAvgRightY2D_def,
    adaptiveLeft_of_indicator_zero, adaptiveRight_of_indicator_zero,
    hxL, hxR, hyB, hyT, hvxB, hvxT, hvyR, hvyT]

/-- Reduction of `adaptiveStageU2D` with `cellIndicator2D` to `rkStep1U2D h dt 0` when
`cellIndicator2D` vanishes on the four cells adjacent to vertex `(i, k)`. -/
theorem adaptiveStageU2D_cellIndicator2D_of_zero {h dt θ : ℝ} {Bx By u v : ℤ → ℤ → ℝ} {i k : ℤ}
    (h00 : cellIndicator2D h Bx By u v i k = 0)
    (h10 : cellIndicator2D h Bx By u v (i + 1) k = 0)
    (h01 : cellIndicator2D h Bx By u v i (k + 1) = 0)
    (h11 : cellIndicator2D h Bx By u v (i + 1) (k + 1) = 0) :
    adaptiveStageU2D h dt θ (cellIndicator2D h Bx By u v) (cellIndicator2D h Bx By u v) u v i k =
      rkStep1U2D h dt 0 u v i k :=
  adaptiveStageU2D_of_indicator_zero h00 h10 h00 h01 h01 h11 h10 h11

end Adaptive2D

/-! ### 4. Transport-Ray Source Decomposition, Quadrature, and 2D Boundary Conditions -/

section TransportRaySplit

/-- Horizontal transport-ray source component $f_1 = f \cos^2 \varphi$. -/
noncomputable def transportRaySplitF1 (f φ : ℝ) : ℝ :=
  f * (Real.cos φ) ^ 2

/-- Definitional unfolding of `transportRaySplitF1`. -/
theorem transportRaySplitF1_def (f φ : ℝ) :
    transportRaySplitF1 f φ = f * (Real.cos φ) ^ 2 := by rfl

/-- Vertical transport-ray source component $f_2 = f \sin^2 \varphi$. -/
noncomputable def transportRaySplitF2 (f φ : ℝ) : ℝ :=
  f * (Real.sin φ) ^ 2

/-- Definitional unfolding of `transportRaySplitF2`. -/
theorem transportRaySplitF2_def (f φ : ℝ) :
    transportRaySplitF2 f φ = f * (Real.sin φ) ^ 2 := by rfl

/-- Exact source conservation $f_1 + f_2 = f$ for the transport-ray splitting. -/
theorem transportRaySplit_add (f φ : ℝ) :
    transportRaySplitF1 f φ + transportRaySplitF2 f φ = f := by
  rw [transportRaySplitF1_def, transportRaySplitF2_def, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- Nonnegativity of both transport-ray source components when $f \ge 0$. -/
theorem transportRaySplit_nonneg {f : ℝ} (hf : 0 ≤ f) (φ : ℝ) :
    0 ≤ transportRaySplitF1 f φ ∧ 0 ≤ transportRaySplitF2 f φ :=
  ⟨mul_nonneg hf (sq_nonneg _), mul_nonneg hf (sq_nonneg _)⟩

/-- Open-table horizontal source component $f_1(x, y)$ on the unit square
$[0, 1]^2$: active in the east and west quadrants $\{x \ge y, x + y \ge 1\} \cup
\{x \le y, x + y \le 1\}$. -/
noncomputable def openTableSplitF1 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if (y ≤ x ∧ 1 ≤ x + y) ∨ (x ≤ y ∧ x + y ≤ 1) then f x y else 0

/-- Definitional unfolding of `openTableSplitF1`. -/
theorem openTableSplitF1_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    openTableSplitF1 f x y =
      if (y ≤ x ∧ 1 ≤ x + y) ∨ (x ≤ y ∧ x + y ≤ 1) then f x y else 0 := by rfl

/-- Open-table vertical source component $f_2(x, y)$ on the unit square
$[0, 1]^2$: active in the north and south quadrants $\{x \ge y, x + y \le 1\} \cup
\{x \le y, x + y \ge 1\}$. -/
noncomputable def openTableSplitF2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if (y ≤ x ∧ x + y ≤ 1) ∨ (x ≤ y ∧ 1 ≤ x + y) then f x y else 0

/-- Definitional unfolding of `openTableSplitF2`. -/
theorem openTableSplitF2_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    openTableSplitF2 f x y =
      if (y ≤ x ∧ x + y ≤ 1) ∨ (x ≤ y ∧ 1 ≤ x + y) then f x y else 0 := by rfl

/-- Exact conservation $f_1(x, y) + f_2(x, y) = f(x, y)$ at every point off the two diagonals
$x = y$ and $x + y = 1$. -/
theorem openTableSplit_add_off_diagonals (f : ℝ → ℝ → ℝ) {x y : ℝ}
    (h1 : x ≠ y) (h2 : x + y ≠ 1) :
    openTableSplitF1 f x y + openTableSplitF2 f x y = f x y := by
  rw [openTableSplitF1_def, openTableSplitF2_def]
  rcases lt_or_gt_of_ne h1 with hxy | hyx <;> rcases lt_or_gt_of_ne h2 with hsum | hsum
  · have ha : (y ≤ x ∧ 1 ≤ x + y) ∨ (x ≤ y ∧ x + y ≤ 1) := Or.inr ⟨hxy.le, hsum.le⟩
    have hb : ¬((y ≤ x ∧ x + y ≤ 1) ∨ (x ≤ y ∧ 1 ≤ x + y)) := by
      rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith
    simp [ha, hb]
  · have ha : ¬((y ≤ x ∧ 1 ≤ x + y) ∨ (x ≤ y ∧ x + y ≤ 1)) := by
      rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith
    have hb : (y ≤ x ∧ x + y ≤ 1) ∨ (x ≤ y ∧ 1 ≤ x + y) := Or.inr ⟨hxy.le, hsum.le⟩
    simp [ha, hb]
  · have ha : ¬((y ≤ x ∧ 1 ≤ x + y) ∨ (x ≤ y ∧ x + y ≤ 1)) := by
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
    have hb : (y ≤ x ∧ x + y ≤ 1) ∨ (x ≤ y ∧ 1 ≤ x + y) := Or.inl ⟨hyx.le, hsum.le⟩
    simp [ha, hb]
  · have ha : (y ≤ x ∧ 1 ≤ x + y) ∨ (x ≤ y ∧ x + y ≤ 1) := Or.inl ⟨hyx.le, hsum.le⟩
    have hb : ¬((y ≤ x ∧ x + y ≤ 1) ∨ (x ≤ y ∧ 1 ≤ x + y)) := by
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
    simp [ha, hb]

/-- Nonnegativity of `openTableSplitF1` and `openTableSplitF2` when $f \ge 0$. -/
theorem openTableSplit_nonneg {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y) (x y : ℝ) :
    0 ≤ openTableSplitF1 f x y ∧ 0 ≤ openTableSplitF2 f x y := by
  rw [openTableSplitF1_def, openTableSplitF2_def]
  constructor <;> split_ifs <;> first | exact hf x y | exact le_rfl

/-- Transport-ray angle $\varphi(x, y)$ for the 2D partially-open-table problem with open bottom
segment $[0, \tfrac{1}{2}] \times \{0\}$: vertical ($\varphi = \tfrac{\pi}{2}$) on the strip
$x \le \tfrac{1}{2}$, and radial $\varphi = \arctan\!\left(\frac{y}{x - 1/2}\right)$ on
$x > \tfrac{1}{2}$ (avoiding division by zero at $x = \tfrac{1}{2}$). -/
noncomputable def partiallyOpenRayAngle (x y : ℝ) : ℝ :=
  if x ≤ 1 / 2 then Real.pi / 2 else Real.arctan (y / (x - 1 / 2))

/-- Definitional unfolding of `partiallyOpenRayAngle`. -/
theorem partiallyOpenRayAngle_def (x y : ℝ) :
    partiallyOpenRayAngle x y =
      if x ≤ 1 / 2 then Real.pi / 2 else Real.arctan (y / (x - 1 / 2)) := by rfl

/-- On $x \le \tfrac{1}{2}$, `partiallyOpenRayAngle` equals $\tfrac{\pi}{2}$. -/
theorem partiallyOpenRayAngle_of_le {x : ℝ} (hx : x ≤ 1 / 2) (y : ℝ) :
    partiallyOpenRayAngle x y = Real.pi / 2 := by
  rw [partiallyOpenRayAngle_def, ite_eq_left hx]

/-- On $x > \tfrac{1}{2}$, `partiallyOpenRayAngle` equals $\arctan(y / (x - 1 / 2))$. -/
theorem partiallyOpenRayAngle_of_gt {x : ℝ} (hx : 1 / 2 < x) (y : ℝ) :
    partiallyOpenRayAngle x y = Real.arctan (y / (x - 1 / 2)) := by
  rw [partiallyOpenRayAngle_def, ite_eq_right (not_le.mpr hx)]

/-- Horizontal source component $f_1(x, y) = f(x, y) \cos^2 \varphi(x, y)$ for the 2D
partially-open-table problem. -/
noncomputable def partiallyOpenSplitF1 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  transportRaySplitF1 (f x y) (partiallyOpenRayAngle x y)

/-- Definitional unfolding of `partiallyOpenSplitF1`. -/
theorem partiallyOpenSplitF1_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partiallyOpenSplitF1 f x y = transportRaySplitF1 (f x y) (partiallyOpenRayAngle x y) := by rfl

/-- Vertical source component $f_2(x, y) = f(x, y) \sin^2 \varphi(x, y)$ for the 2D
partially-open-table problem. -/
noncomputable def partiallyOpenSplitF2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  transportRaySplitF2 (f x y) (partiallyOpenRayAngle x y)

/-- Definitional unfolding of `partiallyOpenSplitF2`. -/
theorem partiallyOpenSplitF2_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partiallyOpenSplitF2 f x y = transportRaySplitF2 (f x y) (partiallyOpenRayAngle x y) := by rfl

/-- Exact source conservation $f_1(x, y) + f_2(x, y) = f(x, y)$ everywhere for the 2D
partially-open-table splitting. -/
theorem partiallyOpenSplit_add (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partiallyOpenSplitF1 f x y + partiallyOpenSplitF2 f x y = f x y :=
  transportRaySplit_add (f x y) (partiallyOpenRayAngle x y)

/-- Nonnegativity of `partiallyOpenSplitF1` and `partiallyOpenSplitF2` when $f \ge 0$. -/
theorem partiallyOpenSplit_nonneg {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y) (x y : ℝ) :
    0 ≤ partiallyOpenSplitF1 f x y ∧ 0 ≤ partiallyOpenSplitF2 f x y :=
  transportRaySplit_nonneg (hf x y) (partiallyOpenRayAngle x y)

/-- On the left half $x \le \tfrac{1}{2}$ above the open boundary, transport rays are vertical so
$f_1(x, y) = 0$ and $f_2(x, y) = f(x, y)$. -/
theorem partiallyOpenSplit_of_le (f : ℝ → ℝ → ℝ) {x : ℝ} (hx : x ≤ 1 / 2) (y : ℝ) :
    partiallyOpenSplitF1 f x y = 0 ∧ partiallyOpenSplitF2 f x y = f x y := by
  rw [partiallyOpenSplitF1_def, partiallyOpenSplitF2_def, partiallyOpenRayAngle_of_le hx,
    transportRaySplitF1_def, transportRaySplitF2_def]
  simp

/-- On the right half $x > \tfrac{1}{2}$, `partiallyOpenSplitF1` and `partiallyOpenSplitF2`
evaluate `transportRaySplitF1`/`transportRaySplitF2` at $\varphi = \arctan(y / (x - 1 / 2))$. -/
theorem partiallyOpenSplit_of_gt (f : ℝ → ℝ → ℝ) {x : ℝ} (hx : 1 / 2 < x) (y : ℝ) :
    partiallyOpenSplitF1 f x y =
      transportRaySplitF1 (f x y) (Real.arctan (y / (x - 1 / 2))) ∧
    partiallyOpenSplitF2 f x y =
      transportRaySplitF2 (f x y) (Real.arctan (y / (x - 1 / 2))) := by
  rw [partiallyOpenSplitF1_def, partiallyOpenSplitF2_def, partiallyOpenRayAngle_of_gt hx]
  exact ⟨rfl, rfl⟩

/-- Composite trapezoidal approximation of the horizontal 2D integrated source
$B_{i, k}^x = \int_0^{x_i} f_1(\xi, y_k)\,d\xi$ on $[0, x_i]$ with $n$ uniform subintervals
using `intervalIntegral.compositeTrapezoidal`, where $x_i = (i - \tfrac{1}{2})h$ and
$y_k = (k - \tfrac{1}{2})h$. -/
noncomputable def discreteSourceBx2D (f₁ : ℝ → ℝ → ℝ) (h : ℝ) (n : ℕ) (i k : ℤ) : ℝ :=
  intervalIntegral.compositeTrapezoidal (fun ξ ↦ f₁ ξ (cellCenter1D h k)) 0 (cellCenter1D h i) n

/-- Definitional unfolding of `discreteSourceBx2D`. -/
theorem discreteSourceBx2D_def (f₁ : ℝ → ℝ → ℝ) (h : ℝ) (n : ℕ) (i k : ℤ) :
    discreteSourceBx2D f₁ h n i k =
      intervalIntegral.compositeTrapezoidal
        (fun ξ ↦ f₁ ξ (cellCenter1D h k)) 0 (cellCenter1D h i) n := by rfl

/-- Composite trapezoidal approximation of the vertical 2D integrated source
$B_{i, k}^y = \int_0^{y_k} f_2(x_i, \xi)\,d\xi$ on $[0, y_k]$ with $n$ uniform subintervals
using `intervalIntegral.compositeTrapezoidal`, where $x_i = (i - \tfrac{1}{2})h$ and
$y_k = (k - \tfrac{1}{2})h$. -/
noncomputable def discreteSourceBy2D (f₂ : ℝ → ℝ → ℝ) (h : ℝ) (n : ℕ) (i k : ℤ) : ℝ :=
  intervalIntegral.compositeTrapezoidal (fun ξ ↦ f₂ (cellCenter1D h i) ξ) 0 (cellCenter1D h k) n

/-- Definitional unfolding of `discreteSourceBy2D`. -/
theorem discreteSourceBy2D_def (f₂ : ℝ → ℝ → ℝ) (h : ℝ) (n : ℕ) (i k : ℤ) :
    discreteSourceBy2D f₂ h n i k =
      intervalIntegral.compositeTrapezoidal
        (fun ξ ↦ f₂ (cellCenter1D h i) ξ) 0 (cellCenter1D h k) n := by rfl

/-- Exactness of `discreteSourceBx2D` on constant horizontal source components $f_1 \equiv c$ for
$n \ge 1$: evaluates to $x_i c$. -/
theorem discreteSourceBx2D_const (c h : ℝ) {n : ℕ} (hn : n ≠ 0) (i k : ℤ) :
    discreteSourceBx2D (fun _ _ ↦ c) h n i k = cellCenter1D h i * c := by
  rw [discreteSourceBx2D_def, intervalIntegral.compositeTrapezoidal_const c 0 _ hn, sub_zero]

/-- Exactness of `discreteSourceBy2D` on constant vertical source components $f_2 \equiv c$ for
$n \ge 1$: evaluates to $y_k c$. -/
theorem discreteSourceBy2D_const (c h : ℝ) {n : ℕ} (hn : n ≠ 0) (i k : ℤ) :
    discreteSourceBy2D (fun _ _ ↦ c) h n i k = cellCenter1D h k * c := by
  rw [discreteSourceBy2D_def, intervalIntegral.compositeTrapezoidal_const c 0 _ hn, sub_zero]

/-- Nonnegativity of `discreteSourceBx2D` at cells $i \ge 1$ ($x_i \ge 0$) when $h \ge 0$,
$n \ge 1$, and $f_1 \ge 0$. -/
theorem discreteSourceBx2D_nonneg {f₁ : ℝ → ℝ → ℝ} {h : ℝ} {n : ℕ} {i : ℤ}
    (hh : 0 ≤ h) (hi : 1 ≤ i) (hn : n ≠ 0) (hf₁ : ∀ x y, 0 ≤ f₁ x y) (k : ℤ) :
    0 ≤ discreteSourceBx2D f₁ h n i k := by
  have hxi : 0 ≤ cellCenter1D h i := by
    rw [cellCenter1D_def]
    have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    exact mul_nonneg (by linarith) hh
  exact intervalIntegral.compositeTrapezoidal_nonneg hxi hn (fun ξ _ ↦ hf₁ ξ _)

/-- Nonnegativity of `discreteSourceBy2D` at cells $k \ge 1$ ($y_k \ge 0$) when $h \ge 0$,
$n \ge 1$, and $f_2 \ge 0$. -/
theorem discreteSourceBy2D_nonneg {f₂ : ℝ → ℝ → ℝ} {h : ℝ} {n : ℕ} {k : ℤ}
    (hh : 0 ≤ h) (hk : 1 ≤ k) (hn : n ≠ 0) (hf₂ : ∀ x y, 0 ≤ f₂ x y) (i : ℤ) :
    0 ≤ discreteSourceBy2D f₂ h n i k := by
  have hyk : 0 ≤ cellCenter1D h k := by
    rw [cellCenter1D_def]
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact mul_nonneg (by linarith) hh
  exact intervalIntegral.compositeTrapezoidal_nonneg hyk hn (fun ξ _ ↦ hf₂ _ ξ)

/-- Nonnegativity of the composite-trapezoidal approximations $B_{i,k}^x, B_{i,k}^y$ formed from
the 2D open-table source decomposition `(openTableSplitF1 f, openTableSplitF2 f)` when $f \ge 0$. -/
theorem discreteSource2D_openTableSplit_nonneg {f : ℝ → ℝ → ℝ} {h : ℝ} {n : ℕ} {i k : ℤ}
    (hh : 0 ≤ h) (hi : 1 ≤ i) (hk : 1 ≤ k) (hn : n ≠ 0) (hf : ∀ x y, 0 ≤ f x y) :
    0 ≤ discreteSourceBx2D (openTableSplitF1 f) h n i k ∧
    0 ≤ discreteSourceBy2D (openTableSplitF2 f) h n i k :=
  ⟨discreteSourceBx2D_nonneg hh hi hn (fun x y ↦ (openTableSplit_nonneg hf x y).1) k,
   discreteSourceBy2D_nonneg hh hk hn (fun x y ↦ (openTableSplit_nonneg hf x y).2) i⟩

/-- Nonnegativity of the composite-trapezoidal approximations $B_{i,k}^x, B_{i,k}^y$ formed from
the 2D partially-open-table source decomposition `(partiallyOpenSplitF1 f, partiallyOpenSplitF2 f)`
when $f \ge 0$. -/
theorem discreteSource2D_partiallyOpenSplit_nonneg {f : ℝ → ℝ → ℝ} {h : ℝ} {n : ℕ} {i k : ℤ}
    (hh : 0 ≤ h) (hi : 1 ≤ i) (hk : 1 ≤ k) (hn : n ≠ 0) (hf : ∀ x y, 0 ≤ f x y) :
    0 ≤ discreteSourceBx2D (partiallyOpenSplitF1 f) h n i k ∧
    0 ≤ discreteSourceBy2D (partiallyOpenSplitF2 f) h n i k :=
  ⟨discreteSourceBx2D_nonneg hh hi hn (fun x y ↦ (partiallyOpenSplit_nonneg hf x y).1) k,
   discreteSourceBy2D_nonneg hh hk hn (fun x y ↦ (partiallyOpenSplit_nonneg hf x y).2) i⟩

/-- 2D open-table boundary fluxes $H^x_{1/2, k}, H^x_{M+1/2, k}, H^y_{i, 1/2}, H^y_{i, M+1/2}$. -/
def openTableBoundaryFlux2D (slope v B : ℝ) : ℝ :=
  -slope * v - B

/-- Definitional unfolding of `openTableBoundaryFlux2D`. -/
theorem openTableBoundaryFlux2D_def (slope v B : ℝ) :
    openTableBoundaryFlux2D slope v B = -slope * v - B := by rfl

/-- 2D partially-open-table inflow-wall boundary update for $u$:
$u^{\mathrm{new}} = u_{\mathrm{adj}} + h \max(\sigma, 0)$. -/
noncomputable def partiallyOpenWallUpdateU2D (h uAdj slope : ℝ) : ℝ :=
  uAdj + h * max slope 0

/-- Definitional unfolding of `partiallyOpenWallUpdateU2D`. -/
theorem partiallyOpenWallUpdateU2D_def (h uAdj slope : ℝ) :
    partiallyOpenWallUpdateU2D h uAdj slope = uAdj + h * max slope 0 := by rfl

/-- 2D partially-open-table left-wall numerical flux $H^{n,x}_{1/2, k}$. -/
noncomputable def partiallyOpenWallFluxXLeft2D (α₁ v₁ Bx₁ Bx₀ : ℝ) : ℝ :=
  if 0 ≤ α₁ then -α₁ * v₁ - Bx₁ else -Bx₀

/-- Definitional unfolding of `partiallyOpenWallFluxXLeft2D`. -/
theorem partiallyOpenWallFluxXLeft2D_def (α₁ v₁ Bx₁ Bx₀ : ℝ) :
    partiallyOpenWallFluxXLeft2D α₁ v₁ Bx₁ Bx₀ =
      if 0 ≤ α₁ then -α₁ * v₁ - Bx₁ else -Bx₀ := by rfl

/-- 2D partially-open-table right-wall numerical flux $H^{n,x}_{M+1/2, k}$. -/
noncomputable def partiallyOpenWallFluxXRight2D (αM vM BxM BxMp1 : ℝ) : ℝ :=
  if αM ≤ 0 then -αM * vM - BxM else -BxMp1

/-- Definitional unfolding of `partiallyOpenWallFluxXRight2D`. -/
theorem partiallyOpenWallFluxXRight2D_def (αM vM BxM BxMp1 : ℝ) :
    partiallyOpenWallFluxXRight2D αM vM BxM BxMp1 =
      if αM ≤ 0 then -αM * vM - BxM else -BxMp1 := by rfl

/-- 2D partially-open-table bottom boundary update for $u_{i+1/2, 1/2}$:
$0$ on the open part $x \le 1/2$, and $u_{i+1/2, 3/2}^n + h \max(\beta_{i+1/2, 2}^n, 0)$ on the
wall part $x > 1/2$. -/
noncomputable def partiallyOpenBottomU2D (x h uAdj β : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 0 else uAdj + h * max β 0

/-- Definitional unfolding of `partiallyOpenBottomU2D`. -/
theorem partiallyOpenBottomU2D_def (x h uAdj β : ℝ) :
    partiallyOpenBottomU2D x h uAdj β =
      if x ≤ 1 / 2 then 0 else uAdj + h * max β 0 := by rfl

/-- 2D partially-open-table bottom numerical flux $H^{n,y}_{i, 1/2}$, using strict
$x < 1/2$ for the open bottom boundary and wall flux branches on $x \ge 1/2$. -/
noncomputable def partiallyOpenBottomFluxY2D (x β₁ v₁ By₁ Bym1 : ℝ) : ℝ :=
  if x < 1 / 2 then -β₁ * v₁ - By₁
  else if 0 ≤ β₁ then -β₁ * v₁ - By₁
  else -Bym1

/-- Definitional unfolding of `partiallyOpenBottomFluxY2D`. -/
theorem partiallyOpenBottomFluxY2D_def (x β₁ v₁ By₁ Bym1 : ℝ) :
    partiallyOpenBottomFluxY2D x β₁ v₁ By₁ Bym1 =
      if x < 1 / 2 then -β₁ * v₁ - By₁
      else if 0 ≤ β₁ then -β₁ * v₁ - By₁
      else -Bym1 := by rfl

/-- 2D partially-open-table top-wall numerical flux $H^{n,y}_{i, M+1/2}$. -/
noncomputable def partiallyOpenWallFluxYTop2D (βM vM ByM ByMp1 : ℝ) : ℝ :=
  if βM ≤ 0 then -βM * vM - ByM else -ByMp1

/-- Definitional unfolding of `partiallyOpenWallFluxYTop2D`. -/
theorem partiallyOpenWallFluxYTop2D_def (βM vM ByM ByMp1 : ℝ) :
    partiallyOpenWallFluxYTop2D βM vM ByM ByMp1 =
      if βM ≤ 0 then -βM * vM - ByM else -ByMp1 := by rfl

/-- Boundary condition type for 2D granular flow on $\Omega = (0, 1)^2$: open table
($\Gamma_o = \partial\Omega$) or partially open table (open bottom segment $[0, 1/2] \times \{0\}$
with walls on the remaining boundary). -/
inductive TableBC2D : Type
  | openTable
  | partiallyOpen
  deriving DecidableEq

/-- Boundary-cell indicator mask on $\{1, \dots, M\}^2$, zeroing slopes in all boundary cells
($i \in \{1, M\}$ or $k \in \{1, M\}$) per Section 6.4 (`arxive.tex:1852`). -/
noncomputable def maskCell2D (M : ℕ) (Θ : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  if i ≤ 1 ∨ (M : ℤ) ≤ i ∨ k ≤ 1 ∨ (M : ℤ) ≤ k then 0 else Θ i k

/-- Definitional unfolding of `maskCell2D`. -/
theorem maskCell2D_def (M : ℕ) (Θ : ℤ → ℤ → ℝ) (i k : ℤ) :
    maskCell2D M Θ i k =
      if i ≤ 1 ∨ (M : ℤ) ≤ i ∨ k ≤ 1 ∨ (M : ℤ) ≤ k then 0 else Θ i k := by rfl

/-- Horizontal edge-slope mask for $\alpha_{i, k+1/2}$, zeroing slopes in the boundary $x$-columns
($i = 1, M$) and on the interior-vertex $y$-rows ($k = 1, M - 1$) of boundary cells per
Section 6.4 (`arxive.tex:1852`). -/
noncomputable def maskXEdge2D (M : ℕ) (Θ : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  if i ≤ 1 ∨ (M : ℤ) ≤ i ∨ k ≤ 1 ∨ (M : ℤ) - 1 ≤ k then 0 else Θ i k

/-- Definitional unfolding of `maskXEdge2D`. -/
theorem maskXEdge2D_def (M : ℕ) (Θ : ℤ → ℤ → ℝ) (i k : ℤ) :
    maskXEdge2D M Θ i k =
      if i ≤ 1 ∨ (M : ℤ) ≤ i ∨ k ≤ 1 ∨ (M : ℤ) - 1 ≤ k then 0 else Θ i k := by rfl

/-- Vertical edge-slope mask for $\beta_{i+1/2, k}$, zeroing slopes on the interior-vertex
$x$-columns ($i = 1, M - 1$) of boundary cells and in the boundary $y$-rows ($k = 1, M$) per
Section 6.4 (`arxive.tex:1852`). -/
noncomputable def maskYEdge2D (M : ℕ) (Θ : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  if i ≤ 1 ∨ (M : ℤ) - 1 ≤ i ∨ k ≤ 1 ∨ (M : ℤ) ≤ k then 0 else Θ i k

/-- Definitional unfolding of `maskYEdge2D`. -/
theorem maskYEdge2D_def (M : ℕ) (Θ : ℤ → ℤ → ℝ) (i k : ℤ) :
    maskYEdge2D M Θ i k =
      if i ≤ 1 ∨ (M : ℤ) - 1 ≤ i ∨ k ≤ 1 ∨ (M : ℤ) ≤ k then 0 else Θ i k := by rfl

/-- Boundary-wired horizontal 2D numerical flux $H^{n,x}_{i+1/2, k}$ on $\{0, \dots, M\} \times
\{1, \dots, M\}$. -/
noncomputable def domainFluxHx2D (M : ℕ) (bc : TableBC2D) (h θ : ℝ)
    (Θ Bx u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let α := cellAvgAlpha2D h u
  let Θc := maskCell2D M Θ
  if i = 0 then
    match bc with
    | .openTable => openTableBoundaryFlux2D (α 1 k) (v 1 k) (Bx 1 k)
    | .partiallyOpen => partiallyOpenWallFluxXLeft2D (α 1 k) (v 1 k) (Bx 1 k) (Bx 0 k)
  else if i = (M : ℤ) then
    match bc with
    | .openTable => openTableBoundaryFlux2D (α M k) (v M k) (Bx M k)
    | .partiallyOpen => partiallyOpenWallFluxXRight2D (α M k) (v M k) (Bx M k) (Bx (M + 1) k)
  else
    fluxH (adaptiveLeftX2D θ Θc α i k) (adaptiveLeftX2D θ Θc v i k)
      (adaptiveRightX2D θ Θc α (i + 1) k) (adaptiveRightX2D θ Θc v (i + 1) k)
      (adaptiveLeftX2D θ Θc Bx i k) (adaptiveRightX2D θ Θc Bx (i + 1) k)

/-- Definitional unfolding of `domainFluxHx2D`. -/
theorem domainFluxHx2D_def (M : ℕ) (bc : TableBC2D) (h θ : ℝ)
    (Θ Bx u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    domainFluxHx2D M bc h θ Θ Bx u v i k =
      let α := cellAvgAlpha2D h u; let Θc := maskCell2D M Θ
      if i = 0 then match bc with
        | .openTable => openTableBoundaryFlux2D (α 1 k) (v 1 k) (Bx 1 k)
        | .partiallyOpen => partiallyOpenWallFluxXLeft2D (α 1 k) (v 1 k) (Bx 1 k) (Bx 0 k)
      else if i = (M : ℤ) then match bc with
        | .openTable => openTableBoundaryFlux2D (α M k) (v M k) (Bx M k)
        | .partiallyOpen => partiallyOpenWallFluxXRight2D (α M k) (v M k) (Bx M k) (Bx (M + 1) k)
      else fluxH (adaptiveLeftX2D θ Θc α i k) (adaptiveLeftX2D θ Θc v i k)
        (adaptiveRightX2D θ Θc α (i + 1) k) (adaptiveRightX2D θ Θc v (i + 1) k)
        (adaptiveLeftX2D θ Θc Bx i k) (adaptiveRightX2D θ Θc Bx (i + 1) k) := by rfl

/-- Boundary-wired vertical 2D numerical flux $H^{n,y}_{i, k+1/2}$ on $\{1, \dots, M\} \times
\{0, \dots, M\}$. -/
noncomputable def domainFluxHy2D (M : ℕ) (bc : TableBC2D) (h θ : ℝ)
    (Θ By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let β := cellAvgBeta2D h u
  let Θc := maskCell2D M Θ
  if k = 0 then
    match bc with
    | .openTable => openTableBoundaryFlux2D (β i 1) (v i 1) (By i 1)
    | .partiallyOpen =>
        partiallyOpenBottomFluxY2D ((i : ℝ) * h) (β i 1) (v i 1) (By i 1) (By i (-1))
  else if k = (M : ℤ) then
    match bc with
    | .openTable => openTableBoundaryFlux2D (β i M) (v i M) (By i M)
    | .partiallyOpen => partiallyOpenWallFluxYTop2D (β i M) (v i M) (By i M) (By i (M + 1))
  else
    fluxH (adaptiveLeftY2D θ Θc β i k) (adaptiveLeftY2D θ Θc v i k)
      (adaptiveRightY2D θ Θc β i (k + 1)) (adaptiveRightY2D θ Θc v i (k + 1))
      (adaptiveLeftY2D θ Θc By i k) (adaptiveRightY2D θ Θc By i (k + 1))

/-- Definitional unfolding of `domainFluxHy2D`. -/
theorem domainFluxHy2D_def (M : ℕ) (bc : TableBC2D) (h θ : ℝ)
    (Θ By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    domainFluxHy2D M bc h θ Θ By u v i k =
      let β := cellAvgBeta2D h u; let Θc := maskCell2D M Θ
      if k = 0 then match bc with
        | .openTable => openTableBoundaryFlux2D (β i 1) (v i 1) (By i 1)
        | .partiallyOpen =>
            partiallyOpenBottomFluxY2D ((i : ℝ) * h) (β i 1) (v i 1) (By i 1) (By i (-1))
      else if k = (M : ℤ) then match bc with
        | .openTable => openTableBoundaryFlux2D (β i M) (v i M) (By i M)
        | .partiallyOpen => partiallyOpenWallFluxYTop2D (β i M) (v i M) (By i M) (By i (M + 1))
      else fluxH (adaptiveLeftY2D θ Θc β i k) (adaptiveLeftY2D θ Θc v i k)
        (adaptiveRightY2D θ Θc β i (k + 1)) (adaptiveRightY2D θ Θc v i (k + 1))
        (adaptiveLeftY2D θ Θc By i k) (adaptiveRightY2D θ Θc By i (k + 1)) := by rfl

/-- Boundary-wired 2D standing-layer boundary values $u_{i+1/2, k+1/2}^{n+1}$ on edges and
corners of $\{0, \dots, M\}^2$ (averaging horizontal and vertical rules at the four corners per
Section 6.4, `arxive.tex:1909`). -/
noncomputable def domainBoundaryU2D (M : ℕ) (bc : TableBC2D) (h : ℝ)
    (u : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  match bc with
  | .openTable => 0
  | .partiallyOpen =>
      let uH :=
        if i ≤ 0 then partiallyOpenWallUpdateU2D h (u 1 k) (discreteSlopeX2D h u 2 k)
        else partiallyOpenWallUpdateU2D h (u (M - 1) k) (discreteSlopeX2D h u (M - 1) k)
      let uV :=
        if k ≤ 0 then partiallyOpenBottomU2D ((i : ℝ) * h) h (u i 1) (discreteSlopeY2D h u i 2)
        else partiallyOpenWallUpdateU2D h (u i (M - 1)) (discreteSlopeY2D h u i (M - 1))
      if (i ≤ 0 ∨ (M : ℤ) ≤ i) ∧ (k ≤ 0 ∨ (M : ℤ) ≤ k) then (uH + uV) / 2
      else if i ≤ 0 ∨ (M : ℤ) ≤ i then uH
      else uV

/-- Definitional unfolding of `domainBoundaryU2D`. -/
theorem domainBoundaryU2D_def (M : ℕ) (bc : TableBC2D) (h : ℝ) (u : ℤ → ℤ → ℝ) (i k : ℤ) :
    domainBoundaryU2D M bc h u i k = match bc with
      | .openTable => 0
      | .partiallyOpen =>
          let uH := if i ≤ 0 then partiallyOpenWallUpdateU2D h (u 1 k) (discreteSlopeX2D h u 2 k)
            else partiallyOpenWallUpdateU2D h (u (M - 1) k) (discreteSlopeX2D h u (M - 1) k)
          let uV := if k ≤ 0 then
              partiallyOpenBottomU2D ((i : ℝ) * h) h (u i 1) (discreteSlopeY2D h u i 2)
            else partiallyOpenWallUpdateU2D h (u i (M - 1)) (discreteSlopeY2D h u i (M - 1))
          if (i ≤ 0 ∨ (M : ℤ) ≤ i) ∧ (k ≤ 0 ∨ (M : ℤ) ≤ k) then (uH + uV) / 2
          else if i ≤ 0 ∨ (M : ℤ) ≤ i then uH else uV := by rfl

/-- Boundary-wired 2D steady-state cell indicator $\Theta_{i,k}^n = \Theta_{i,k}^{n,x} +
\Theta_{i,k}^{n,y}$ using `domainFluxHx2D` and `domainFluxHy2D` at the domain boundaries. -/
noncomputable def cellIndicatorDomain2D (M : ℕ) (bc : TableBC2D) (h : ℝ)
    (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let α := discreteSlopeX2D h u
  let β := discreteSlopeY2D h u
  let res : ℤ → ℤ → ℝ := fun j l ↦
    let G := fluxG2D (α j l) (α (j + 1) l) (β j l) (β j (l + 1))
      ((v j l + v j (l + 1)) / 2) ((v (j + 1) l + v (j + 1) (l + 1)) / 2)
      ((v j l + v (j + 1) l) / 2) ((v j (l + 1) + v (j + 1) (l + 1)) / 2)
    let hx := domainFluxHx2D M bc h 0 (fun _ _ ↦ 0) Bx u v j l -
      domainFluxHx2D M bc h 0 (fun _ _ ↦ 0) Bx u v (j - 1) l
    let hy := domainFluxHy2D M bc h 0 (fun _ _ ↦ 0) By u v j l -
      domainFluxHy2D M bc h 0 (fun _ _ ↦ 0) By u v j (l - 1)
    Real.sqrt ((hx + hy) ^ 2 + G ^ 2)
  smoothIndicator h (res (i - 1) k + res i k) +
    smoothIndicator h (res i (k - 1) + res i k)

/-- Definitional unfolding of `cellIndicatorDomain2D`. -/
theorem cellIndicatorDomain2D_def (M : ℕ) (bc : TableBC2D) (h : ℝ)
    (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    cellIndicatorDomain2D M bc h Bx By u v i k =
      let α := discreteSlopeX2D h u; let β := discreteSlopeY2D h u
      let res : ℤ → ℤ → ℝ := fun j l ↦
        let G := fluxG2D (α j l) (α (j + 1) l) (β j l) (β j (l + 1))
          ((v j l + v j (l + 1)) / 2) ((v (j + 1) l + v (j + 1) (l + 1)) / 2)
          ((v j l + v (j + 1) l) / 2) ((v j (l + 1) + v (j + 1) (l + 1)) / 2)
        let hx := domainFluxHx2D M bc h 0 (fun _ _ ↦ 0) Bx u v j l -
          domainFluxHx2D M bc h 0 (fun _ _ ↦ 0) Bx u v (j - 1) l
        let hy := domainFluxHy2D M bc h 0 (fun _ _ ↦ 0) By u v j l -
          domainFluxHy2D M bc h 0 (fun _ _ ↦ 0) By u v j (l - 1)
        Real.sqrt ((hx + hy) ^ 2 + G ^ 2)
      smoothIndicator h (res (i - 1) k + res i k) +
        smoothIndicator h (res i (k - 1) + res i k) := by rfl

/-- Boundary-wired 2D SSP-RK stage update for $u$ on $\{0, \dots, M\}^2$, zeroing boundary-cell
and boundary-interior-vertex slopes symmetrically via `maskCell2D`, `maskXEdge2D`, and
`maskYEdge2D`. -/
noncomputable def adaptiveDomainStageU2D (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Θ u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  if 1 ≤ i ∧ i < (M : ℤ) ∧ 1 ≤ k ∧ k < (M : ℤ) then
    let Θc := maskCell2D M Θ
    let Θα := maskXEdge2D M Θ
    let Θβ := maskYEdge2D M Θ
    let α := discreteSlopeX2D h u
    let β := discreteSlopeY2D h u
    let vLx := (adaptiveLeftX2D θ Θc v i k + adaptiveLeftX2D θ Θc v i (k + 1)) / 2
    let vRx := (adaptiveRightX2D θ Θc v (i + 1) k + adaptiveRightX2D θ Θc v (i + 1) (k + 1)) / 2
    let vLy := (adaptiveLeftY2D θ Θc v i k + adaptiveLeftY2D θ Θc v (i + 1) k) / 2
    let vRy := (adaptiveRightY2D θ Θc v i (k + 1) + adaptiveRightY2D θ Θc v (i + 1) (k + 1)) / 2
    u i k - dt * fluxG2D
      (adaptiveLeftX2D θ Θα α i k) (adaptiveRightX2D θ Θα α (i + 1) k)
      (adaptiveLeftY2D θ Θβ β i k) (adaptiveRightY2D θ Θβ β i (k + 1))
      vLx vRx vLy vRy
  else domainBoundaryU2D M bc h u i k

/-- Definitional unfolding of `adaptiveDomainStageU2D`. -/
theorem adaptiveDomainStageU2D_def (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Θ u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveDomainStageU2D M bc h dt θ Θ u v i k =
      if 1 ≤ i ∧ i < (M : ℤ) ∧ 1 ≤ k ∧ k < (M : ℤ) then
        let Θc := maskCell2D M Θ
        let Θα := maskXEdge2D M Θ
        let Θβ := maskYEdge2D M Θ
        let α := discreteSlopeX2D h u; let β := discreteSlopeY2D h u
        u i k - dt * fluxG2D (adaptiveLeftX2D θ Θα α i k) (adaptiveRightX2D θ Θα α (i + 1) k)
          (adaptiveLeftY2D θ Θβ β i k) (adaptiveRightY2D θ Θβ β i (k + 1))
          ((adaptiveLeftX2D θ Θc v i k + adaptiveLeftX2D θ Θc v i (k + 1)) / 2)
          ((adaptiveRightX2D θ Θc v (i + 1) k + adaptiveRightX2D θ Θc v (i + 1) (k + 1)) / 2)
          ((adaptiveLeftY2D θ Θc v i k + adaptiveLeftY2D θ Θc v (i + 1) k) / 2)
          ((adaptiveRightY2D θ Θc v i (k + 1) + adaptiveRightY2D θ Θc v (i + 1) (k + 1)) / 2)
      else domainBoundaryU2D M bc h u i k := by rfl

/-- Boundary-wired 2D SSP-RK stage update for $v$ on cells $\{1, \dots, M\}^2$. -/
noncomputable def adaptiveDomainStageV2D (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Θ Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  if 1 ≤ i ∧ i ≤ (M : ℤ) ∧ 1 ≤ k ∧ k ≤ (M : ℤ) then
    let Θc := maskCell2D M Θ
    v i k - (dt / h) * (domainFluxHx2D M bc h θ Θ Bx u v i k -
        domainFluxHx2D M bc h θ Θ Bx u v (i - 1) k) -
      (dt / h) * (domainFluxHy2D M bc h θ Θ By u v i k -
        domainFluxHy2D M bc h θ Θ By u v i (k - 1)) +
      dt * exchangeSource2D
        (adaptiveLeftX2D θ Θc (cellAvgAlpha2D h u) i k)
        (adaptiveLeftY2D θ Θc (cellAvgBeta2D h u) i k) (v i k)
  else v i k

/-- Definitional unfolding of `adaptiveDomainStageV2D`. -/
theorem adaptiveDomainStageV2D_def (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Θ Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveDomainStageV2D M bc h dt θ Θ Bx By u v i k =
      if 1 ≤ i ∧ i ≤ (M : ℤ) ∧ 1 ≤ k ∧ k ≤ (M : ℤ) then let Θc := maskCell2D M Θ
        v i k - (dt / h) * (domainFluxHx2D M bc h θ Θ Bx u v i k -
            domainFluxHx2D M bc h θ Θ Bx u v (i - 1) k) -
          (dt / h) * (domainFluxHy2D M bc h θ Θ By u v i k -
            domainFluxHy2D M bc h θ Θ By u v i (k - 1)) +
          dt * exchangeSource2D (adaptiveLeftX2D θ Θc (cellAvgAlpha2D h u) i k)
            (adaptiveLeftY2D θ Θc (cellAvgBeta2D h u) i k) (v i k) else v i k := by rfl

/-- Full boundary-wired 2D second-order SSP-RK2 update for $u$ on $\{0, \dots, M\}^2$. -/
noncomputable def secondOrderDomainStepU2D (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let Θ : ℤ → ℤ → ℝ := fun _ _ ↦ 1
  let uStar := adaptiveDomainStageU2D M bc h dt θ Θ u v
  let vStar := adaptiveDomainStageV2D M bc h dt θ Θ Bx By u v
  if 1 ≤ i ∧ i < (M : ℤ) ∧ 1 ≤ k ∧ k < (M : ℤ) then
    (1 / 2 : ℝ) * (u i k + adaptiveDomainStageU2D M bc h dt θ Θ uStar vStar i k)
  else domainBoundaryU2D M bc h u i k

/-- Definitional unfolding of `secondOrderDomainStepU2D`. -/
theorem secondOrderDomainStepU2D_def (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    secondOrderDomainStepU2D M bc h dt θ Bx By u v i k = let Θ := fun _ _ : ℤ ↦ (1 : ℝ)
      if 1 ≤ i ∧ i < (M : ℤ) ∧ 1 ≤ k ∧ k < (M : ℤ) then (1 / 2 : ℝ) * (u i k +
        adaptiveDomainStageU2D M bc h dt θ Θ (adaptiveDomainStageU2D M bc h dt θ Θ u v)
          (adaptiveDomainStageV2D M bc h dt θ Θ Bx By u v) i k)
      else domainBoundaryU2D M bc h u i k := by rfl

/-- Full boundary-wired 2D second-order SSP-RK2 update for $v$ on $\{1, \dots, M\}^2$. -/
noncomputable def secondOrderDomainStepV2D (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let Θ : ℤ → ℤ → ℝ := fun _ _ ↦ 1
  let uStar := adaptiveDomainStageU2D M bc h dt θ Θ u v
  let vStar := adaptiveDomainStageV2D M bc h dt θ Θ Bx By u v
  if 1 ≤ i ∧ i ≤ (M : ℤ) ∧ 1 ≤ k ∧ k ≤ (M : ℤ) then
    (1 / 2 : ℝ) * (v i k + adaptiveDomainStageV2D M bc h dt θ Θ Bx By uStar vStar i k)
  else v i k

/-- Definitional unfolding of `secondOrderDomainStepV2D`. -/
theorem secondOrderDomainStepV2D_def (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    secondOrderDomainStepV2D M bc h dt θ Bx By u v i k = let Θ := fun _ _ : ℤ ↦ (1 : ℝ)
      if 1 ≤ i ∧ i ≤ (M : ℤ) ∧ 1 ≤ k ∧ k ≤ (M : ℤ) then (1 / 2 : ℝ) * (v i k +
        adaptiveDomainStageV2D M bc h dt θ Θ Bx By (adaptiveDomainStageU2D M bc h dt θ Θ u v)
          (adaptiveDomainStageV2D M bc h dt θ Θ Bx By u v) i k) else v i k := by rfl

/-- Full boundary-wired 2D adaptive $\mathrm{SO}\text{-}\Theta$ SSP-RK2 update for $u$ on
$\{0, \dots, M\}^2$. -/
noncomputable def adaptiveDomainStepU2D (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let Θ := cellIndicatorDomain2D M bc h Bx By u v
  let uStar := adaptiveDomainStageU2D M bc h dt θ Θ u v
  let vStar := adaptiveDomainStageV2D M bc h dt θ Θ Bx By u v
  if 1 ≤ i ∧ i < (M : ℤ) ∧ 1 ≤ k ∧ k < (M : ℤ) then
    (1 / 2 : ℝ) * (u i k + adaptiveDomainStageU2D M bc h dt θ Θ uStar vStar i k)
  else domainBoundaryU2D M bc h u i k

/-- Definitional unfolding of `adaptiveDomainStepU2D`. -/
theorem adaptiveDomainStepU2D_def (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveDomainStepU2D M bc h dt θ Bx By u v i k =
      let Θ := cellIndicatorDomain2D M bc h Bx By u v
      if 1 ≤ i ∧ i < (M : ℤ) ∧ 1 ≤ k ∧ k < (M : ℤ) then (1 / 2 : ℝ) * (u i k +
        adaptiveDomainStageU2D M bc h dt θ Θ (adaptiveDomainStageU2D M bc h dt θ Θ u v)
          (adaptiveDomainStageV2D M bc h dt θ Θ Bx By u v) i k)
      else domainBoundaryU2D M bc h u i k := by rfl

/-- Full boundary-wired 2D adaptive $\mathrm{SO}\text{-}\Theta$ SSP-RK2 update for $v$ on
$\{1, \dots, M\}^2$. -/
noncomputable def adaptiveDomainStepV2D (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  let Θ := cellIndicatorDomain2D M bc h Bx By u v
  let uStar := adaptiveDomainStageU2D M bc h dt θ Θ u v
  let vStar := adaptiveDomainStageV2D M bc h dt θ Θ Bx By u v
  if 1 ≤ i ∧ i ≤ (M : ℤ) ∧ 1 ≤ k ∧ k ≤ (M : ℤ) then
    (1 / 2 : ℝ) * (v i k + adaptiveDomainStageV2D M bc h dt θ Θ Bx By uStar vStar i k)
  else v i k

/-- Definitional unfolding of `adaptiveDomainStepV2D`. -/
theorem adaptiveDomainStepV2D_def (M : ℕ) (bc : TableBC2D) (h dt θ : ℝ)
    (Bx By u v : ℤ → ℤ → ℝ) (i k : ℤ) :
    adaptiveDomainStepV2D M bc h dt θ Bx By u v i k =
      let Θ := cellIndicatorDomain2D M bc h Bx By u v
      if 1 ≤ i ∧ i ≤ (M : ℤ) ∧ 1 ≤ k ∧ k ≤ (M : ℤ) then (1 / 2 : ℝ) * (v i k +
        adaptiveDomainStageV2D M bc h dt θ Θ Bx By (adaptiveDomainStageU2D M bc h dt θ Θ u v)
          (adaptiveDomainStageV2D M bc h dt θ Θ Bx By u v) i k) else v i k := by rfl

/-- Open-table boundary values of `secondOrderDomainStepU2D` and `adaptiveDomainStepU2D` vanish
on any boundary vertex ($i \le 0 \lor M \le i \lor k \le 0 \lor M \le k$). -/
theorem domainStepU2D_open_bdry {M : ℕ} {i k : ℤ}
    (hb : ¬(1 ≤ i ∧ i < (M : ℤ) ∧ 1 ≤ k ∧ k < (M : ℤ)))
    (h dt θ : ℝ) (Bx By u v : ℤ → ℤ → ℝ) :
    secondOrderDomainStepU2D M .openTable h dt θ Bx By u v i k = 0 ∧
    adaptiveDomainStepU2D M .openTable h dt θ Bx By u v i k = 0 := by
  simp [secondOrderDomainStepU2D, adaptiveDomainStepU2D, domainBoundaryU2D, hb]

/-- At corner `(0, 0)` of the partially open table, `domainBoundaryU2D` averages the horizontal
and vertical boundary updates per Section 6.4 (`arxive.tex:1909`). -/
theorem domainBoundaryU2D_corner_zero (M : ℕ) (h : ℝ) (u : ℤ → ℤ → ℝ) :
    domainBoundaryU2D M .partiallyOpen h u 0 0 =
      (partiallyOpenWallUpdateU2D h (u 1 0) (discreteSlopeX2D h u 2 0) +
        partiallyOpenBottomU2D 0 h (u 0 1) (discreteSlopeY2D h u 0 2)) / 2 := by
  simp [domainBoundaryU2D]

/-- On interior vertices $1 \le i < M$, $1 \le k < M$, `adaptiveDomainStageU2D` with vanishing
indicator `Θ = 0` coincides with the zero-slope 2D stage update `rkStep1U2D h dt 0`. -/
theorem adaptiveDomainStageU2D_of_zero {M : ℕ} {i k : ℤ}
    (hi : 1 ≤ i ∧ i < (M : ℤ) ∧ 1 ≤ k ∧ k < (M : ℤ))
    (bc : TableBC2D) (h dt θ : ℝ) (u v : ℤ → ℤ → ℝ) :
    adaptiveDomainStageU2D M bc h dt θ (fun _ _ ↦ 0) u v i k =
      rkStep1U2D h dt 0 u v i k := by
  have hmc : ∀ a b, maskCell2D M (fun _ _ ↦ 0) a b = 0 := fun a b ↦ by simp [maskCell2D]
  have hma : ∀ a b, maskXEdge2D M (fun _ _ ↦ 0) a b = 0 := fun a b ↦ by simp [maskXEdge2D]
  have hmb : ∀ a b, maskYEdge2D M (fun _ _ ↦ 0) a b = 0 := fun a b ↦ by simp [maskYEdge2D]
  simp [adaptiveDomainStageU2D, rkStep1U2D_def, hi, hmc, hma, hmb,
    adaptiveLeftX2D, adaptiveRightX2D, adaptiveLeftY2D, adaptiveRightY2D,
    musclLeftX2D_def, musclRightX2D_def, musclLeftY2D_def, musclRightY2D_def,
    vertexAvgLeftX2D_def, vertexAvgRightX2D_def, vertexAvgLeftY2D_def, vertexAvgRightY2D_def,
    adaptiveLeft_def, adaptiveRight_def]

/-- Exact 1D open-table steady state $u_s(x) = \min(x, 1 - x)$. -/
noncomputable def exactSteadyU1D (x : ℝ) : ℝ :=
  min x (1 - x)

/-- Definitional unfolding of `exactSteadyU1D`. -/
theorem exactSteadyU1D_def (x : ℝ) : exactSteadyU1D x = min x (1 - x) := by rfl

/-- Exact 1D open-table steady-state rolling layer $v_s(x)$ for constant source $f \equiv c$:
$v_s(x) = c |x - \tfrac{1}{2}|$. -/
noncomputable def exactSteadyV1D (c x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then c * (1 / 2 - x) else c * (x - 1 / 2)

/-- Definitional unfolding of `exactSteadyV1D`. -/
theorem exactSteadyV1D_def (c x : ℝ) :
    exactSteadyV1D c x = if x ≤ 1 / 2 then c * (1 / 2 - x) else c * (x - 1 / 2) := by rfl

/-- Equivalence `exactSteadyV1D c x = c * |x - 1 / 2|`. -/
theorem exactSteadyV1D_eq_mul_abs (c x : ℝ) :
    exactSteadyV1D c x = c * |x - 1 / 2| := by
  rw [exactSteadyV1D_def]
  split_ifs with hx
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]

/-- Exact 2D partially-open-table steady-state standing layer $u_s(x, y)$ on $[0, 1]^2$:
$u_s(x, y) = y$ for $x \le \tfrac{1}{2}$ and $\sqrt{(x - \tfrac{1}{2})^2 + y^2}$ for
$x > \tfrac{1}{2}$. -/
noncomputable def partiallyOpenExactU2D (x y : ℝ) : ℝ :=
  if x ≤ 1 / 2 then y else Real.sqrt ((x - 1 / 2) ^ 2 + y ^ 2)

/-- Definitional unfolding of `partiallyOpenExactU2D`. -/
theorem partiallyOpenExactU2D_def (x y : ℝ) :
    partiallyOpenExactU2D x y =
      if x ≤ 1 / 2 then y else Real.sqrt ((x - 1 / 2) ^ 2 + y ^ 2) := by rfl

/-- Exact distance to the open boundary $d_\Gamma(x, y) = \sqrt{(x - \tfrac{1}{2})^2 + y^2}$. -/
noncomputable def partiallyOpenDist2D (x y : ℝ) : ℝ :=
  Real.sqrt ((x - 1 / 2) ^ 2 + y ^ 2)

/-- Definitional unfolding of `partiallyOpenDist2D`. -/
theorem partiallyOpenDist2D_def (x y : ℝ) :
    partiallyOpenDist2D x y = Real.sqrt ((x - 1 / 2) ^ 2 + y ^ 2) := by rfl

/-- Exact ray length $l(x, y)$ for the 2D partially-open-table steady state on the intended
sector $x > \tfrac{1}{2}$, $y > 0$ (switching on $y \le 2(x - \tfrac{1}{2})$ to avoid division
by zero at $x = \tfrac{1}{2}$). -/
noncomputable def partiallyOpenExactL2D (x y : ℝ) : ℝ :=
  if y ≤ 2 * (x - 1 / 2) then
    Real.sqrt ((1 / 2 : ℝ) ^ 2 + (y / (2 * (x - 1 / 2))) ^ 2)
  else
    Real.sqrt (1 + ((x - 1 / 2) / y) ^ 2)

/-- Definitional unfolding of `partiallyOpenExactL2D`. -/
theorem partiallyOpenExactL2D_def (x y : ℝ) :
    partiallyOpenExactL2D x y =
      if y ≤ 2 * (x - 1 / 2) then
        Real.sqrt ((1 / 2 : ℝ) ^ 2 + (y / (2 * (x - 1 / 2))) ^ 2)
      else
        Real.sqrt (1 + ((x - 1 / 2) / y) ^ 2) := by rfl

/-- Exact 2D partially-open-table steady-state rolling layer $v_s(x, y)$ on $(0, 1)^2$
(for $x > \tfrac{1}{2}$ and $y > 0$ when evaluating the right-half formula):
$1 - y$ for $x \le \tfrac{1}{2}$ and
$\frac{1}{d_\Gamma}\int_{d_\Gamma}^l \rho\,d\rho = \frac{l^2 - d_\Gamma^2}{2 d_\Gamma}$
for $x > \tfrac{1}{2}$. -/
noncomputable def partiallyOpenExactV2D (x y : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 1 - y
  else ((partiallyOpenExactL2D x y) ^ 2 - (partiallyOpenDist2D x y) ^ 2) /
    (2 * partiallyOpenDist2D x y)

/-- Definitional unfolding of `partiallyOpenExactV2D`. -/
theorem partiallyOpenExactV2D_def (x y : ℝ) :
    partiallyOpenExactV2D x y =
      if x ≤ 1 / 2 then 1 - y
      else ((partiallyOpenExactL2D x y) ^ 2 - (partiallyOpenDist2D x y) ^ 2) /
        (2 * partiallyOpenDist2D x y) := by rfl

/-- Continuity of `partiallyOpenExactU2D` along the interface $x = \tfrac{1}{2}$ for $y \ge 0$. -/
theorem partiallyOpenExactU2D_interface {y : ℝ} (hy : 0 ≤ y) :
    partiallyOpenExactU2D (1 / 2) y = Real.sqrt ((1 / 2 - 1 / 2) ^ 2 + y ^ 2) := by
  simp [partiallyOpenExactU2D_def, Real.sqrt_sq hy]

end TransportRaySplit

end Papers.arxiv_2310_13971
