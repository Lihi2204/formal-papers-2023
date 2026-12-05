module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra May, Fabian Laakmann, "Accuracy
   analysis for explicit-implicit finite volume schemes on cut cell meshes", arXiv:2310.16101v1,
   https://arxiv.org/abs/2310.16101. Original paper copyright (c) 2023 Sandra May, Fabian
   Laakmann, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16101.Schemes2D
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Unsplit `MUSCL`, Cartesian `Trapezoidal`, and 45-Degree `MUSCL-Trap` Transition Error

Formalizes the 2D Cartesian slopes, unsplit corner-coupled `MUSCL` scheme, Cartesian implicit
`Trapezoidal` scheme, and 45-degree `MUSCL-Trap` transition cell error analysis from Section 3
(`paper.tex:1335-1466`) of `arXiv:2310.16101v1` (*Accuracy analysis for explicit-implicit finite
volume schemes on cut cell meshes* by Sandra May and Fabian Laakmann) under standard Lean axioms:

1. **2D Cartesian slopes and second-order difference quotients**: `centralSlopeX2D`,
   `centralSlopeY2D`, `centralSecondDiffXX2D`, `centralSecondDiffYY2D`, and
   `centralMixedDiffXY2D`, expressed via `NumericalAnalysis.gridAvgDiffX`/`gridAvgDiffY` and
   `gridEvenDiffX`/`gridEvenDiffY`.
2. **Unsplit corner-coupled 2D `MUSCL` and Cartesian `Trapezoidal` schemes**
   (`paper.tex:1335-1404`, Almgren–Bell–Szymczak 1996 / Colella 1990 for $u, v > 0$):
   `musclFluxX2D`, `musclFluxY2D`, `musclOneStepError2D`, `cartTrapFluxX2D`, `cartTrapFluxY2D`,
   `cartTrapOneStepError2D`, and uniform $O(h^3)$ one-step truncation error on $C^3$ advection
   solutions.
3. **45-degree `MUSCL-Trap` transition cell error** (`paper.tex:1453-1466`):
   `musclTrapTransition45OneStepError2D`, exact leading-order formula
   $\frac{1}{4}(\Delta t^2 - \frac{\Delta t^3}{h})(s_{xx} - s_{yy}) + O(h^3)$ for $u = v = 1$,
   $\Delta x = \Delta y = h$, and the third-order corollary when $s_{xx} = s_{yy}$.
4. **Shared quadratic Taylor decomposition and conservative stencil stability helpers** reused by
   `Papers.arxiv_2310_16101.Transition2D`.

## Main declarations

- `Papers.arxiv_2310_16101.centralSlopeX2D`, `centralSlopeY2D`,
  `centralSecondDiffXX2D`, `centralSecondDiffYY2D`, `centralMixedDiffXY2D`
- `Papers.arxiv_2310_16101.musclFluxX2D`, `musclFluxY2D`, `musclStep2D`,
  `musclOneStepError2D`, `cartTrapFluxX2D`, `cartTrapFluxY2D`, `cartTrapOneStepError2D`
- `Papers.arxiv_2310_16101.musclTrapTransition45Phi2D`, `musclTrapTransition45OneStepError2D`,
  `abs_musclOneStepError2D_le`, `abs_cartTrapOneStepError2D_le`,
  `abs_musclTrapTransition45OneStepError2D_sub_leading_le`,
  `abs_musclTrapTransition45OneStepError2D_le_of_sxx_eq_syy`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - L1335-1404: 2D unsplit corner-coupled `MUSCL` and Cartesian `Trapezoidal` schemes.
  - L1435-1466: 45-degree `MUSCL-Trap` transition error
    formula and $s_{xx} = s_{yy}$ corollary.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

open NumericalAnalysis

/-! ### 1. 2D Cartesian Slopes and Second-Order Difference Quotients -/

/-- Second-order central $x$-slope $(S_{i+1,j} - S_{i-1,j}) / (2\Delta x)$. -/
noncomputable def centralSlopeX2D (dx : ℝ) (S : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  gridAvgDiffX S ij / dx

/-- Second-order central $y$-slope $(S_{i,j+1} - S_{i,j-1}) / (2\Delta y)$. -/
noncomputable def centralSlopeY2D (dy : ℝ) (S : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  gridAvgDiffY S ij / dy

/-- Second-order central $xx$-difference quotient
$(S_{i+1,j} - 2 S_{i,j} + S_{i-1,j}) / \Delta x^2$. -/
noncomputable def centralSecondDiffXX2D (dx : ℝ) (S : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  gridEvenDiffX 1 S ij / dx ^ 2

/-- Second-order central $yy$-difference quotient
$(S_{i,j+1} - 2 S_{i,j} + S_{i,j-1}) / \Delta y^2$. -/
noncomputable def centralSecondDiffYY2D (dy : ℝ) (S : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  gridEvenDiffY 1 S ij / dy ^ 2

/-- Second-order central mixed $xy$-difference quotient
$(S_{i+1,j+1} - S_{i+1,j-1} - S_{i-1,j+1} + S_{i-1,j-1}) / (4\Delta x \Delta y)$. -/
noncomputable def centralMixedDiffXY2D (dx dy : ℝ) (S : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  gridAvgDiffX (gridAvgDiffY S) ij / (dx * dy)

theorem centralSlopeX2D_def (dx : ℝ) (S : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    centralSlopeX2D dx S ij = gridAvgDiffX S ij / dx := by rfl

theorem centralSlopeY2D_def (dy : ℝ) (S : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    centralSlopeY2D dy S ij = gridAvgDiffY S ij / dy := by rfl

theorem centralSecondDiffXX2D_def (dx : ℝ) (S : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    centralSecondDiffXX2D dx S ij = gridEvenDiffX 1 S ij / dx ^ 2 := by rfl

theorem centralSecondDiffYY2D_def (dy : ℝ) (S : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    centralSecondDiffYY2D dy S ij = gridEvenDiffY 1 S ij / dy ^ 2 := by rfl

theorem centralMixedDiffXY2D_def (dx dy : ℝ) (S : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    centralMixedDiffXY2D dx dy S ij = gridAvgDiffX (gridAvgDiffY S) ij / (dx * dy) := by rfl

theorem centralSlopeX2D_apply (dx : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    centralSlopeX2D dx S (i, j) = (S (i + 1, j) - S (i - 1, j)) / (2 * dx) := by
  rw [centralSlopeX2D_def, gridAvgDiffX_apply]; ring

theorem centralSlopeY2D_apply (dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    centralSlopeY2D dy S (i, j) = (S (i, j + 1) - S (i, j - 1)) / (2 * dy) := by
  rw [centralSlopeY2D_def, gridAvgDiffY_apply]; ring

theorem centralSecondDiffXX2D_apply (dx : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    centralSecondDiffXX2D dx S (i, j) = (S (i + 1, j) - 2 * S (i, j) + S (i - 1, j)) / dx ^ 2 := by
  rw [centralSecondDiffXX2D_def, gridEvenDiffX_one]

theorem centralSecondDiffYY2D_apply (dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    centralSecondDiffYY2D dy S (i, j) = (S (i, j + 1) - 2 * S (i, j) + S (i, j - 1)) / dy ^ 2 := by
  rw [centralSecondDiffYY2D_def, gridEvenDiffY_one]

theorem centralMixedDiffXY2D_apply (dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    centralMixedDiffXY2D dx dy S (i, j) =
      (S (i + 1, j + 1) - S (i + 1, j - 1) - S (i - 1, j + 1) + S (i - 1, j - 1)) /
        (4 * dx * dy) := by
  rw [centralMixedDiffXY2D_def, gridAvgDiffX_apply, gridAvgDiffY_apply, gridAvgDiffY_apply]; ring

/-! ### 2. 2D Unsplit Corner-Coupled `MUSCL`, Cartesian `Trapezoidal`, and Transition Cell -/

/-- Normal-only predicted edge state $\hat{S}_{i+1/2,j}$ for $u > 0$. -/
noncomputable def musclNormalStateX2D (u dt dx : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  S (i, j) + (dx / 2 - u * dt / 2) * centralSlopeX2D dx S (i, j)

/-- Normal-only predicted edge state $\hat{S}_{i,j+1/2}$ for $v > 0$. -/
noncomputable def musclNormalStateY2D (v dt dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  S (i, j) + (dy / 2 - v * dt / 2) * centralSlopeY2D dy S (i, j)

/-- Corner-coupled unsplit 2D MUSCL half-step edge state $S_{i+1/2,j}^{M, n+1/2}$
(Almgren–Bell–Szymczak 1996 / Colella 1990) for $u, v > 0$. -/
noncomputable def musclEdgeStateX2D (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  musclNormalStateX2D u dt dx S i j -
    (v * dt / (2 * dy)) *
      (musclNormalStateY2D v dt dy S i j - musclNormalStateY2D v dt dy S i (j - 1))

/-- Corner-coupled unsplit 2D MUSCL half-step edge state $S_{i,j+1/2}^{M, n+1/2}$
(Almgren–Bell–Szymczak 1996 / Colella 1990) for $u, v > 0$. -/
noncomputable def musclEdgeStateY2D (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  musclNormalStateY2D v dt dy S i j -
    (u * dt / (2 * dx)) *
      (musclNormalStateX2D u dt dx S i j - musclNormalStateX2D u dt dx S (i - 1) j)

/-- Unsplit 2D MUSCL $x$-flux $F_{i+1/2,j}^{n+1/2, M} = u \Delta y S_{i+1/2,j}^{M, n+1/2}$. -/
noncomputable def musclFluxX2D (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  u * dy * musclEdgeStateX2D u v dt dx dy S i j

/-- Unsplit 2D MUSCL $y$-flux $G_{i,j+1/2}^{n+1/2, M} = v \Delta x S_{i,j+1/2}^{M, n+1/2}$. -/
noncomputable def musclFluxY2D (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  v * dx * musclEdgeStateY2D u v dt dx dy S i j

/-- Conservative one-step update of the unsplit 2D MUSCL scheme. -/
noncomputable def musclStep2D (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  Sn ij - (dt / (dx * dy)) *
    (musclFluxX2D u v dt dx dy Sn ij.1 ij.2 - musclFluxX2D u v dt dx dy Sn (ij.1 - 1) ij.2 +
      musclFluxY2D u v dt dx dy Sn ij.1 ij.2 - musclFluxY2D u v dt dx dy Sn ij.1 (ij.2 - 1))

/-- One-step truncation error of the unsplit 2D MUSCL scheme. -/
noncomputable def musclOneStepError2D (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  musclStep2D u v dt dx dy Sn ij - Snp1 ij

/-- Cartesian 2D implicit Trapezoidal $x$-flux specialized from `trapFluxX2D`. -/
noncomputable def cartTrapFluxX2D (u dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  trapFluxX2D (CutCellMesh2D.cartesian dx dy) u (centralSlopeX2D dx) (centralSlopeY2D dy)
    Sn Snp1 i j

/-- Cartesian 2D implicit Trapezoidal $y$-flux specialized from `trapFluxY2D`. -/
noncomputable def cartTrapFluxY2D (v dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  trapFluxY2D (CutCellMesh2D.cartesian dx dy) v (centralSlopeX2D dx) (centralSlopeY2D dy)
    Sn Snp1 i j

/-- One-step truncation error of the Cartesian 2D implicit Trapezoidal scheme. -/
noncomputable def cartTrapOneStepError2D (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ)
    (ij : ℤ × ℤ) : ℝ :=
  trapOneStepError2D (CutCellMesh2D.cartesian dx dy) u v dt (centralSlopeX2D dx)
    (centralSlopeY2D dy) Sn Snp1 ij

/-- Update operator on a 45-degree `MUSCL-Trap` transition cell (`paper.tex:1456-1458`):
implicit Trapezoidal fluxes on $(i+1/2, j)$ and $(i, j-1/2)$, explicit MUSCL fluxes on
$(i-1/2, j)$ and $(i, j+1/2)$. -/
noncomputable def musclTrapTransition45Phi2D (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ)
    (ij : ℤ × ℤ) : ℝ :=
  Sn ij - (dt / (dx * dy)) *
    (cartTrapFluxX2D u dx dy Sn Snp1 ij.1 ij.2 - musclFluxX2D u v dt dx dy Sn (ij.1 - 1) ij.2 +
      musclFluxY2D u v dt dx dy Sn ij.1 ij.2 - cartTrapFluxY2D v dx dy Sn Snp1 ij.1 (ij.2 - 1))

/-- One-step truncation error $L(\bar{s}^n, \bar{s}^{n+1})_{ij}$ on a 45-degree `MUSCL-Trap`
transition cell (`paper.tex:1459-1464`). -/
noncomputable def musclTrapTransition45OneStepError2D (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ)
    (ij : ℤ × ℤ) : ℝ :=
  musclTrapTransition45Phi2D u v dt dx dy Sn Snp1 ij - Snp1 ij

theorem musclNormalStateX2D_def (u dt dx : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclNormalStateX2D u dt dx S i j =
      S (i, j) + (dx / 2 - u * dt / 2) * centralSlopeX2D dx S (i, j) := by rfl

theorem musclNormalStateY2D_def (v dt dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclNormalStateY2D v dt dy S i j =
      S (i, j) + (dy / 2 - v * dt / 2) * centralSlopeY2D dy S (i, j) := by rfl

theorem musclEdgeStateX2D_def (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclEdgeStateX2D u v dt dx dy S i j =
      musclNormalStateX2D u dt dx S i j -
        (v * dt / (2 * dy)) *
          (musclNormalStateY2D v dt dy S i j - musclNormalStateY2D v dt dy S i (j - 1)) := by rfl

theorem musclEdgeStateY2D_def (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclEdgeStateY2D u v dt dx dy S i j =
      musclNormalStateY2D v dt dy S i j -
        (u * dt / (2 * dx)) *
          (musclNormalStateX2D u dt dx S i j - musclNormalStateX2D u dt dx S (i - 1) j) := by rfl

theorem musclFluxX2D_def (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclFluxX2D u v dt dx dy S i j = u * dy * musclEdgeStateX2D u v dt dx dy S i j := by rfl

theorem musclFluxY2D_def (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclFluxY2D u v dt dx dy S i j = v * dx * musclEdgeStateY2D u v dt dx dy S i j := by rfl

theorem musclStep2D_def (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    musclStep2D u v dt dx dy Sn ij =
      Sn ij - (dt / (dx * dy)) *
        (musclFluxX2D u v dt dx dy Sn ij.1 ij.2 -
          musclFluxX2D u v dt dx dy Sn (ij.1 - 1) ij.2 +
          musclFluxY2D u v dt dx dy Sn ij.1 ij.2 -
          musclFluxY2D u v dt dx dy Sn ij.1 (ij.2 - 1)) := by rfl

theorem musclOneStepError2D_def (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    musclOneStepError2D u v dt dx dy Sn Snp1 ij =
      musclStep2D u v dt dx dy Sn ij - Snp1 ij := by rfl

theorem cartTrapFluxX2D_def (u dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) :
    cartTrapFluxX2D u dx dy Sn Snp1 i j =
      trapFluxX2D (CutCellMesh2D.cartesian dx dy) u (centralSlopeX2D dx) (centralSlopeY2D dy)
        Sn Snp1 i j := by rfl

theorem cartTrapFluxY2D_def (v dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) :
    cartTrapFluxY2D v dx dy Sn Snp1 i j =
      trapFluxY2D (CutCellMesh2D.cartesian dx dy) v (centralSlopeX2D dx) (centralSlopeY2D dy)
        Sn Snp1 i j := by rfl

theorem cartTrapFluxX2D_of_nonneg {u : ℝ} (hu : 0 ≤ u) (dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ)
    (i j : ℤ) :
    cartTrapFluxX2D u dx dy Sn Snp1 i j =
      (1 / 2 : ℝ) * u * dy *
        ((Sn (i, j) + dx / 2 * centralSlopeX2D dx Sn (i, j)) +
          (Snp1 (i, j) + dx / 2 * centralSlopeX2D dx Snp1 (i, j))) := by
  rw [cartTrapFluxX2D_def, trapFluxX2D_def, trapEdgeStateX2D_def, trapEdgeStateX2D_def]
  simp only [CutCellMesh2D.cartesian_βX, CutCellMesh2D.cartesian_dy, CutCellMesh2D.cartesian_midX,
    CutCellMesh2D.cartesian_centroid, hu, ↓reduceIte]
  ring

theorem cartTrapFluxY2D_of_nonneg {v : ℝ} (hv : 0 ≤ v) (dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ)
    (i j : ℤ) :
    cartTrapFluxY2D v dx dy Sn Snp1 i j =
      (1 / 2 : ℝ) * v * dx *
        ((Sn (i, j) + dy / 2 * centralSlopeY2D dy Sn (i, j)) +
          (Snp1 (i, j) + dy / 2 * centralSlopeY2D dy Snp1 (i, j))) := by
  rw [cartTrapFluxY2D_def, trapFluxY2D_def, trapEdgeStateY2D_def, trapEdgeStateY2D_def]
  simp only [CutCellMesh2D.cartesian_βY, CutCellMesh2D.cartesian_dx, CutCellMesh2D.cartesian_midY,
    CutCellMesh2D.cartesian_centroid, hv, ↓reduceIte]
  ring

theorem cartTrapOneStepError2D_eq (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    cartTrapOneStepError2D u v dt dx dy Sn Snp1 ij =
      Sn ij - (dt / (dx * dy)) *
        (cartTrapFluxX2D u dx dy Sn Snp1 ij.1 ij.2 -
          cartTrapFluxX2D u dx dy Sn Snp1 (ij.1 - 1) ij.2 +
          cartTrapFluxY2D v dx dy Sn Snp1 ij.1 ij.2 -
          cartTrapFluxY2D v dx dy Sn Snp1 ij.1 (ij.2 - 1)) - Snp1 ij := by
  simp only [cartTrapOneStepError2D, trapOneStepError2D_def, trapPhi2D_def,
    CutCellMesh2D.cellVolume_def, CutCellMesh2D.cartesian_α, CutCellMesh2D.cartesian_dx,
    CutCellMesh2D.cartesian_dy, one_mul, cartTrapFluxX2D_def, cartTrapFluxY2D_def]

theorem musclTrapTransition45Phi2D_def (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    musclTrapTransition45Phi2D u v dt dx dy Sn Snp1 ij =
      Sn ij - (dt / (dx * dy)) *
        (cartTrapFluxX2D u dx dy Sn Snp1 ij.1 ij.2 -
          musclFluxX2D u v dt dx dy Sn (ij.1 - 1) ij.2 +
          musclFluxY2D u v dt dx dy Sn ij.1 ij.2 -
          cartTrapFluxY2D v dx dy Sn Snp1 ij.1 (ij.2 - 1)) := by rfl

theorem musclTrapTransition45OneStepError2D_def (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ)
    (ij : ℤ × ℤ) :
    musclTrapTransition45OneStepError2D u v dt dx dy Sn Snp1 ij =
      musclTrapTransition45Phi2D u v dt dx dy Sn Snp1 ij - Snp1 ij := by rfl

/-! ### 3. Exact Quadratic Traveling-Wave Identities and Taylor Decomposition -/

/-- Closed-form cell average of a bivariate quadratic traveling wave evaluated at time shift
$\tau$. -/
noncomputable def quadAvg2D (dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ : ℝ) (ij : ℤ × ℤ) : ℝ :=
  let mx := (ij.1 : ℝ) * dx - u * τ - x₀
  let my := (ij.2 : ℝ) * dy - v * τ - y₀
  c₀ + cx * mx + cy * my +
    (cxx * (mx ^ 2 + dx ^ 2 / 12) + 2 * cxy * mx * my + cyy * (my ^ 2 + dy ^ 2 / 12)) / 2

theorem quadAvg2D_def (dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ : ℝ) (ij : ℤ × ℤ) :
    quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ ij =
      let mx := (ij.1 : ℝ) * dx - u * τ - x₀
      let my := (ij.2 : ℝ) * dy - v * τ - y₀
      c₀ + cx * mx + cy * my +
        (cxx * (mx ^ 2 + dx ^ 2 / 12) + 2 * cxy * mx * my + cyy * (my ^ 2 + dy ^ 2 / 12)) / 2 := by
  rfl

/-- Cell average of the degree-2 Taylor polynomial of `s₀` at `(x₀, y₀)` advected by `(u, v)`
for time `τ`. -/
noncomputable def quadTaylorAvg2D (s₀ : ℝ → ℝ → ℝ) (dx dy u v x₀ y₀ τ : ℝ) : ℤ × ℤ → ℝ :=
  let f := Function.uncurry s₀
  let p₀ : ℝ × ℝ := (x₀, y₀)
  quadAvg2D dx dy (s₀ x₀ y₀) (fderiv ℝ f p₀ (1, 0)) (fderiv ℝ f p₀ (0, 1))
    (iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (1, 0)])
    (iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (0, 1)])
    (iteratedFDeriv ℝ 2 f p₀ ![(0, 1), (0, 1)]) x₀ y₀ u v τ

theorem quadTaylorAvg2D_def (s₀ : ℝ → ℝ → ℝ) (dx dy u v x₀ y₀ τ : ℝ) :
    quadTaylorAvg2D s₀ dx dy u v x₀ y₀ τ =
      let f := Function.uncurry s₀
      let p₀ : ℝ × ℝ := (x₀, y₀)
      quadAvg2D dx dy (s₀ x₀ y₀) (fderiv ℝ f p₀ (1, 0)) (fderiv ℝ f p₀ (0, 1))
        (iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (1, 0)])
        (iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (0, 1)])
        (iteratedFDeriv ℝ 2 f p₀ ![(0, 1), (0, 1)]) x₀ y₀ u v τ := by rfl

/-- Exact cell average of an advected bivariate quadratic polynomial. -/
theorem cellAvg2D_quadWave_eq_quadAvg2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (c₀ cx cy cxx cxy cyy x₀ y₀ u v τ : ℝ) (ij : ℤ × ℤ) :
    cellAvg2D dx dy
        (fun x y ↦ c₀ + cx * (x - u * τ - x₀) + cy * (y - v * τ - y₀) +
          (cxx * (x - u * τ - x₀) ^ 2 + 2 * cxy * (x - u * τ - x₀) * (y - v * τ - y₀) +
            cyy * (y - v * τ - y₀) ^ 2) / 2) ij =
      quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ ij := by
  have hrew :
      (fun x y ↦ c₀ + cx * (x - u * τ - x₀) + cy * (y - v * τ - y₀) +
        (cxx * (x - u * τ - x₀) ^ 2 + 2 * cxy * (x - u * τ - x₀) * (y - v * τ - y₀) +
          cyy * (y - v * τ - y₀) ^ 2) / 2) =
      (fun x y ↦ c₀ + cx * (x - (x₀ + u * τ)) + cy * (y - (y₀ + v * τ)) +
        (cxx * (x - (x₀ + u * τ)) ^ 2 +
          2 * cxy * (x - (x₀ + u * τ)) * (y - (y₀ + v * τ)) +
          cyy * (y - (y₀ + v * τ)) ^ 2) / 2) := by
    ext x y; ring
  rw [hrew, cellAvg2D_quadPoly hdx hdy, quadAvg2D_def]
  have hx : (ij.1 : ℝ) * dx - (x₀ + u * τ) = (ij.1 : ℝ) * dx - u * τ - x₀ := by ring
  have hy : (ij.2 : ℝ) * dy - (y₀ + v * τ) = (ij.2 : ℝ) * dy - v * τ - y₀ := by ring
  rw [hx, hy]

theorem cellAvg2D_quadTaylorPoly2D_shift {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (s₀ : ℝ → ℝ → ℝ) (x₀ y₀ u v τ : ℝ) (ij : ℤ × ℤ) :
    cellAvg2D dx dy (fun x y ↦ quadTaylorPoly2D s₀ x₀ y₀ (x - u * τ) (y - v * τ)) ij =
      quadTaylorAvg2D s₀ dx dy u v x₀ y₀ τ ij := by
  have hfun :
      (fun x y ↦ quadTaylorPoly2D s₀ x₀ y₀ (x - u * τ) (y - v * τ)) =
        (fun x y ↦ s₀ x₀ y₀ + fderiv ℝ (Function.uncurry s₀) (x₀, y₀) (1, 0) * (x - u * τ - x₀) +
          fderiv ℝ (Function.uncurry s₀) (x₀, y₀) (0, 1) * (y - v * τ - y₀) +
          (iteratedFDeriv ℝ 2 (Function.uncurry s₀) (x₀, y₀) ![(1, 0), (1, 0)] *
              (x - u * τ - x₀) ^ 2 +
            2 * iteratedFDeriv ℝ 2 (Function.uncurry s₀) (x₀, y₀) ![(1, 0), (0, 1)] *
              (x - u * τ - x₀) * (y - v * τ - y₀) +
            iteratedFDeriv ℝ 2 (Function.uncurry s₀) (x₀, y₀) ![(0, 1), (0, 1)] *
              (y - v * τ - y₀) ^ 2) / 2) := by
    ext x y; rw [quadTaylorPoly2D_def]
  rw [hfun, quadTaylorAvg2D_def]
  exact cellAvg2D_quadWave_eq_quadAvg2D hdx hdy _ _ _ _ _ _ x₀ y₀ u v τ ij

theorem quadAvg2D_musclStep {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (c₀ cx cy cxx cxy cyy x₀ y₀ u v dt : ℝ) (i j : ℤ) :
    musclStep2D u v dt dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0) (i, j) =
      quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v dt (i, j) := by
  simp only [musclStep2D_def, musclFluxX2D_def, musclFluxY2D_def, musclEdgeStateX2D_def,
    musclEdgeStateY2D_def, musclNormalStateX2D_def, musclNormalStateY2D_def,
    centralSlopeX2D_apply, centralSlopeY2D_apply, quadAvg2D_def]
  push_cast
  field_simp
  ring

theorem quadAvg2D_cartTrapError {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (c₀ cx cy cxx cxy cyy x₀ y₀ dt : ℝ) (i j : ℤ) :
    cartTrapOneStepError2D u v dt dx dy
      (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0)
      (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v dt) (i, j) = 0 := by
  rw [cartTrapOneStepError2D_eq, cartTrapFluxX2D_of_nonneg hu, cartTrapFluxX2D_of_nonneg hu,
    cartTrapFluxY2D_of_nonneg hv, cartTrapFluxY2D_of_nonneg hv]
  simp only [centralSlopeX2D_apply, centralSlopeY2D_apply, quadAvg2D_def]
  push_cast
  field_simp
  ring

private theorem quadAvg2D_musclTrap45Error {h : ℝ} (hh : h ≠ 0)
    (c₀ cx cy cxx cxy cyy x₀ y₀ dt : ℝ) (i j : ℤ) :
    musclTrapTransition45OneStepError2D 1 1 dt h h
      (quadAvg2D h h c₀ cx cy cxx cxy cyy x₀ y₀ 1 1 0)
      (quadAvg2D h h c₀ cx cy cxx cxy cyy x₀ y₀ 1 1 dt) (i, j) =
      (1 / 4 : ℝ) * (dt ^ 2 - dt ^ 3 / h) * (cxx - cyy) := by
  rw [musclTrapTransition45OneStepError2D_def, musclTrapTransition45Phi2D_def,
    cartTrapFluxX2D_of_nonneg zero_le_one, cartTrapFluxY2D_of_nonneg zero_le_one]
  simp only [musclFluxX2D_def, musclFluxY2D_def, musclEdgeStateX2D_def, musclEdgeStateY2D_def,
    musclNormalStateX2D_def, musclNormalStateY2D_def, centralSlopeX2D_apply,
    centralSlopeY2D_apply, quadAvg2D_def]
  push_cast
  field_simp
  ring

/-! ### 4. Linearity, Stencil Stability, and Uniform $O(h^3)$ Error Bounds -/

theorem centralSlopeX2D_add (dx : ℝ) (A B : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    centralSlopeX2D dx (fun q ↦ A q + B q) p =
      centralSlopeX2D dx A p + centralSlopeX2D dx B p := by
  rcases p with ⟨i, j⟩; simp only [centralSlopeX2D_apply]; ring

theorem centralSlopeY2D_add (dy : ℝ) (A B : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    centralSlopeY2D dy (fun q ↦ A q + B q) p =
      centralSlopeY2D dy A p + centralSlopeY2D dy B p := by
  rcases p with ⟨i, j⟩; simp only [centralSlopeY2D_apply]; ring

theorem musclFluxX2D_add (u v dt dx dy : ℝ) (A B : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclFluxX2D u v dt dx dy (fun q ↦ A q + B q) i j =
      musclFluxX2D u v dt dx dy A i j + musclFluxX2D u v dt dx dy B i j := by
  simp only [musclFluxX2D_def, musclEdgeStateX2D_def, musclNormalStateX2D_def,
    musclNormalStateY2D_def, centralSlopeX2D_add, centralSlopeY2D_add]; ring

theorem musclFluxY2D_add (u v dt dx dy : ℝ) (A B : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclFluxY2D u v dt dx dy (fun q ↦ A q + B q) i j =
      musclFluxY2D u v dt dx dy A i j + musclFluxY2D u v dt dx dy B i j := by
  simp only [musclFluxY2D_def, musclEdgeStateY2D_def, musclNormalStateX2D_def,
    musclNormalStateY2D_def, centralSlopeX2D_add, centralSlopeY2D_add]; ring

theorem musclStep2D_add (u v dt dx dy : ℝ) (A B : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    musclStep2D u v dt dx dy (fun q ↦ A q + B q) p =
      musclStep2D u v dt dx dy A p + musclStep2D u v dt dx dy B p := by
  simp only [musclStep2D_def, musclFluxX2D_add, musclFluxY2D_add]; ring

theorem cartTrapFluxX2D_add {u : ℝ} (hu : 0 ≤ u) (dx dy : ℝ)
    (An Bn Anp1 Bnp1 : ℤ × ℤ → ℝ) (i j : ℤ) :
    cartTrapFluxX2D u dx dy (fun q ↦ An q + Bn q) (fun q ↦ Anp1 q + Bnp1 q) i j =
      cartTrapFluxX2D u dx dy An Anp1 i j + cartTrapFluxX2D u dx dy Bn Bnp1 i j := by
  simp only [cartTrapFluxX2D_of_nonneg hu, centralSlopeX2D_add]; ring

theorem cartTrapFluxY2D_add {v : ℝ} (hv : 0 ≤ v) (dx dy : ℝ)
    (An Bn Anp1 Bnp1 : ℤ × ℤ → ℝ) (i j : ℤ) :
    cartTrapFluxY2D v dx dy (fun q ↦ An q + Bn q) (fun q ↦ Anp1 q + Bnp1 q) i j =
      cartTrapFluxY2D v dx dy An Anp1 i j + cartTrapFluxY2D v dx dy Bn Bnp1 i j := by
  simp only [cartTrapFluxY2D_of_nonneg hv, centralSlopeY2D_add]; ring

theorem abs_dx_mul_slopeX_le {dx B : ℝ} (hdx : dx ≠ 0) {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (hp : |E (i + 1, j)| ≤ B) (hm : |E (i - 1, j)| ≤ B) :
    |dx * centralSlopeX2D dx E (i, j)| ≤ B := by
  rw [show dx * centralSlopeX2D dx E (i, j) = (E (i + 1, j) - E (i - 1, j)) / 2 by
    rw [centralSlopeX2D_apply]; field_simp]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_sub (E (i + 1, j)) (E (i - 1, j))]

theorem abs_dy_mul_slopeY_le {dy B : ℝ} (hdy : dy ≠ 0) {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (hp : |E (i, j + 1)| ≤ B) (hm : |E (i, j - 1)| ≤ B) :
    |dy * centralSlopeY2D dy E (i, j)| ≤ B := by
  rw [show dy * centralSlopeY2D dy E (i, j) = (E (i, j + 1) - E (i, j - 1)) / 2 by
    rw [centralSlopeY2D_apply]; field_simp]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_sub (E (i, j + 1)) (E (i, j - 1))]

theorem abs_add_half_dx_slopeX_le {dx B : ℝ} (hdx : dx ≠ 0) {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (h0 : |E (i, j)| ≤ B) (hp : |E (i + 1, j)| ≤ B) (hm : |E (i - 1, j)| ≤ B) :
    |E (i, j) + dx / 2 * centralSlopeX2D dx E (i, j)| ≤ 3 / 2 * B := by
  have hs := abs_dx_mul_slopeX_le hdx hp hm
  rw [show dx / 2 * centralSlopeX2D dx E (i, j) =
    (1 / 2) * (dx * centralSlopeX2D dx E (i, j)) by ring]
  have h2 : |(1 / 2 : ℝ) * (dx * centralSlopeX2D dx E (i, j))| ≤ B / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  linarith [abs_add_le (E (i, j)) ((1 / 2) * (dx * centralSlopeX2D dx E (i, j)))]

theorem abs_add_half_dy_slopeY_le {dy B : ℝ} (hdy : dy ≠ 0) {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (h0 : |E (i, j)| ≤ B) (hp : |E (i, j + 1)| ≤ B) (hm : |E (i, j - 1)| ≤ B) :
    |E (i, j) + dy / 2 * centralSlopeY2D dy E (i, j)| ≤ 3 / 2 * B := by
  have hs := abs_dy_mul_slopeY_le hdy hp hm
  rw [show dy / 2 * centralSlopeY2D dy E (i, j) =
    (1 / 2) * (dy * centralSlopeY2D dy E (i, j)) by ring]
  have h2 : |(1 / 2 : ℝ) * (dy * centralSlopeY2D dy E (i, j))| ≤ B / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  linarith [abs_add_le (E (i, j)) ((1 / 2) * (dy * centralSlopeY2D dy E (i, j)))]

private theorem abs_musclNormalStateX2D_le {u dt dx lam B : ℝ} (hdx : 0 < dx)
    (hlamX0 : 0 ≤ u * dt / dx) (hlamX : u * dt / dx ≤ lam)
    {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (h0 : |E (i, j)| ≤ B) (hp : |E (i + 1, j)| ≤ B) (hm : |E (i - 1, j)| ≤ B) :
    |musclNormalStateX2D u dt dx E i j| ≤ (3 / 2 + lam / 2) * B := by
  have hdx0 : dx ≠ 0 := ne_of_gt hdx
  have hrew : musclNormalStateX2D u dt dx E i j =
      E (i, j) + ((1 - u * dt / dx) / 2) * (dx * centralSlopeX2D dx E (i, j)) := by
    rw [musclNormalStateX2D_def]; field_simp
  rw [hrew]
  have h1 : |1 - u * dt / dx| ≤ 1 + lam := abs_le.2 ⟨by linarith, by linarith⟩
  have hs := abs_dx_mul_slopeX_le hdx0 hp hm
  have hmul : |((1 - u * dt / dx) / 2) * (dx * centralSlopeX2D dx E (i, j))| ≤
      ((1 + lam) / 2) * B := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (by linarith) hs (abs_nonneg _) (by linarith)
  linarith [abs_add_le (E (i, j)) (((1 - u * dt / dx) / 2) * (dx * centralSlopeX2D dx E (i, j)))]

private theorem abs_musclNormalStateY2D_le {v dt dy lam B : ℝ} (hdy : 0 < dy)
    (hlamY0 : 0 ≤ v * dt / dy) (hlamY : v * dt / dy ≤ lam)
    {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (h0 : |E (i, j)| ≤ B) (hp : |E (i, j + 1)| ≤ B) (hm : |E (i, j - 1)| ≤ B) :
    |musclNormalStateY2D v dt dy E i j| ≤ (3 / 2 + lam / 2) * B := by
  have hdy0 : dy ≠ 0 := ne_of_gt hdy
  have hrew : musclNormalStateY2D v dt dy E i j =
      E (i, j) + ((1 - v * dt / dy) / 2) * (dy * centralSlopeY2D dy E (i, j)) := by
    rw [musclNormalStateY2D_def]; field_simp
  rw [hrew]
  have h1 : |1 - v * dt / dy| ≤ 1 + lam := abs_le.2 ⟨by linarith, by linarith⟩
  have hs := abs_dy_mul_slopeY_le hdy0 hp hm
  have hmul : |((1 - v * dt / dy) / 2) * (dy * centralSlopeY2D dy E (i, j))| ≤
      ((1 + lam) / 2) * B := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (by linarith) hs (abs_nonneg _) (by linarith)
  linarith [abs_add_le (E (i, j)) (((1 - v * dt / dy) / 2) * (dy * centralSlopeY2D dy E (i, j)))]

theorem abs_musclEdgeStateX2D_le {u v dt dx dy lam B : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hlamX0 : 0 ≤ u * dt / dx) (hlamY0 : 0 ≤ v * dt / dy)
    (hlamX : u * dt / dx ≤ lam) (hlamY : v * dt / dy ≤ lam)
    {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (hE : ∀ a b : ℤ, |a - i| ≤ 1 → |b - j| ≤ 2 → |E (a, b)| ≤ B) :
    |musclEdgeStateX2D u v dt dx dy E i j| ≤ (1 + lam) * (3 / 2 + lam / 2) * B := by
  rw [musclEdgeStateX2D_def]
  have hx := abs_musclNormalStateX2D_le hdx hlamX0 hlamX
    (hE i j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE (i + 1) j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE (i - 1) j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
  have hy0 := abs_musclNormalStateY2D_le hdy hlamY0 hlamY
    (hE i j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE i (j + 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE i (j - 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
  have hy1 := abs_musclNormalStateY2D_le hdy hlamY0 hlamY
    (hE i (j - 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE i (j - 1 + 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE i (j - 1 - 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
  have hfac : v * dt / (2 * dy) = (v * dt / dy) / 2 := by ring
  have htr : |(v * dt / (2 * dy)) *
      (musclNormalStateY2D v dt dy E i j - musclNormalStateY2D v dt dy E i (j - 1))| ≤
      lam * (3 / 2 + lam / 2) * B := by
    rw [hfac, abs_mul, abs_of_nonneg (by linarith)]
    have hdiff : |musclNormalStateY2D v dt dy E i j - musclNormalStateY2D v dt dy E i (j - 1)| ≤
        2 * ((3 / 2 + lam / 2) * B) := by
      linarith [abs_sub (musclNormalStateY2D v dt dy E i j)
        (musclNormalStateY2D v dt dy E i (j - 1))]
    have hstep := mul_le_mul (by linarith : (v * dt / dy) / 2 ≤ lam / 2) hdiff (abs_nonneg _)
      (by linarith)
    linarith
  have htri := abs_sub (musclNormalStateX2D u dt dx E i j)
    ((v * dt / (2 * dy)) *
      (musclNormalStateY2D v dt dy E i j - musclNormalStateY2D v dt dy E i (j - 1)))
  linarith

theorem abs_musclEdgeStateY2D_le {u v dt dx dy lam B : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hlamX0 : 0 ≤ u * dt / dx) (hlamY0 : 0 ≤ v * dt / dy)
    (hlamX : u * dt / dx ≤ lam) (hlamY : v * dt / dy ≤ lam)
    {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (hE : ∀ a b : ℤ, |a - i| ≤ 2 → |b - j| ≤ 1 → |E (a, b)| ≤ B) :
    |musclEdgeStateY2D u v dt dx dy E i j| ≤ (1 + lam) * (3 / 2 + lam / 2) * B := by
  rw [musclEdgeStateY2D_def]
  have hy := abs_musclNormalStateY2D_le hdy hlamY0 hlamY
    (hE i j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE i (j + 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE i (j - 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
  have hx0 := abs_musclNormalStateX2D_le hdx hlamX0 hlamX
    (hE i j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE (i + 1) j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE (i - 1) j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
  have hx1 := abs_musclNormalStateX2D_le hdx hlamX0 hlamX
    (hE (i - 1) j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE (i - 1 + 1) j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hE (i - 1 - 1) j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
  have hfac : u * dt / (2 * dx) = (u * dt / dx) / 2 := by ring
  have htr : |(u * dt / (2 * dx)) *
      (musclNormalStateX2D u dt dx E i j - musclNormalStateX2D u dt dx E (i - 1) j)| ≤
      lam * (3 / 2 + lam / 2) * B := by
    rw [hfac, abs_mul, abs_of_nonneg (by linarith)]
    have hdiff : |musclNormalStateX2D u dt dx E i j - musclNormalStateX2D u dt dx E (i - 1) j| ≤
        2 * ((3 / 2 + lam / 2) * B) := by
      linarith [abs_sub (musclNormalStateX2D u dt dx E i j)
        (musclNormalStateX2D u dt dx E (i - 1) j)]
    have hstep := mul_le_mul (by linarith : (u * dt / dx) / 2 ≤ lam / 2) hdiff (abs_nonneg _)
      (by linarith)
    linarith
  have htri := abs_sub (musclNormalStateY2D v dt dy E i j)
    ((u * dt / (2 * dx)) *
      (musclNormalStateX2D u dt dx E i j - musclNormalStateX2D u dt dx E (i - 1) j))
  linarith

theorem abs_cartTrapFluxX2D_le {u dx dy B : ℝ} (hu : 0 ≤ u) (hdx : 0 < dx) (hdy : 0 < dy)
    {En Enp1 : ℤ × ℤ → ℝ} {i j : ℤ}
    (hEn : ∀ a : ℤ, |a - i| ≤ 1 → |En (a, j)| ≤ B)
    (hEnp1 : ∀ a : ℤ, |a - i| ≤ 1 → |Enp1 (a, j)| ≤ B) :
    |cartTrapFluxX2D u dx dy En Enp1 i j| ≤ u * dy * (3 / 2 * B) := by
  rw [cartTrapFluxX2D_of_nonneg hu, abs_mul]
  have hpref : |(1 / 2 : ℝ) * u * dy| = (1 / 2) * (u * dy) := by
    rw [abs_of_nonneg (by positivity)]; ring
  rw [hpref]
  have hn := abs_add_half_dx_slopeX_le (ne_of_gt hdx)
    (hEn i (by rw [abs_le]; omega)) (hEn (i + 1) (by rw [abs_le]; omega))
    (hEn (i - 1) (by rw [abs_le]; omega))
  have hnp1 := abs_add_half_dx_slopeX_le (ne_of_gt hdx)
    (hEnp1 i (by rw [abs_le]; omega)) (hEnp1 (i + 1) (by rw [abs_le]; omega))
    (hEnp1 (i - 1) (by rw [abs_le]; omega))
  have hsum : |(En (i, j) + dx / 2 * centralSlopeX2D dx En (i, j)) +
      (Enp1 (i, j) + dx / 2 * centralSlopeX2D dx Enp1 (i, j))| ≤ 3 * B := by
    linarith [abs_add_le (En (i, j) + dx / 2 * centralSlopeX2D dx En (i, j))
      (Enp1 (i, j) + dx / 2 * centralSlopeX2D dx Enp1 (i, j))]
  nlinarith [mul_nonneg hu (le_of_lt hdy)]

theorem abs_cartTrapFluxY2D_le {v dx dy B : ℝ} (hv : 0 ≤ v) (hdx : 0 < dx) (hdy : 0 < dy)
    {En Enp1 : ℤ × ℤ → ℝ} {i j : ℤ}
    (hEn : ∀ b : ℤ, |b - j| ≤ 1 → |En (i, b)| ≤ B)
    (hEnp1 : ∀ b : ℤ, |b - j| ≤ 1 → |Enp1 (i, b)| ≤ B) :
    |cartTrapFluxY2D v dx dy En Enp1 i j| ≤ v * dx * (3 / 2 * B) := by
  rw [cartTrapFluxY2D_of_nonneg hv, abs_mul]
  have hpref : |(1 / 2 : ℝ) * v * dx| = (1 / 2) * (v * dx) := by
    rw [abs_of_nonneg (by positivity)]; ring
  rw [hpref]
  have hn := abs_add_half_dy_slopeY_le (ne_of_gt hdy)
    (hEn j (by rw [abs_le]; omega)) (hEn (j + 1) (by rw [abs_le]; omega))
    (hEn (j - 1) (by rw [abs_le]; omega))
  have hnp1 := abs_add_half_dy_slopeY_le (ne_of_gt hdy)
    (hEnp1 j (by rw [abs_le]; omega)) (hEnp1 (j + 1) (by rw [abs_le]; omega))
    (hEnp1 (j - 1) (by rw [abs_le]; omega))
  have hsum : |(En (i, j) + dy / 2 * centralSlopeY2D dy En (i, j)) +
      (Enp1 (i, j) + dy / 2 * centralSlopeY2D dy Enp1 (i, j))| ≤ 3 * B := by
    linarith [abs_add_le (En (i, j) + dy / 2 * centralSlopeY2D dy En (i, j))
      (Enp1 (i, j) + dy / 2 * centralSlopeY2D dy Enp1 (i, j))]
  nlinarith [mul_nonneg hv (le_of_lt hdx)]

theorem abs_conservativeFluxDiv_le {u v dt dx dy lam K B : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hlamX : u * dt / dx ≤ lam) (hlamY : v * dt / dy ≤ lam) (hK : 0 ≤ K) (hB : 0 ≤ B)
    {fR fL gT gB : ℝ}
    (hfR : |fR| ≤ u * dy * (K * B)) (hfL : |fL| ≤ u * dy * (K * B))
    (hgT : |gT| ≤ v * dx * (K * B)) (hgB : |gB| ≤ v * dx * (K * B)) :
    |(dt / (dx * dy)) * (fR - fL + gT - gB)| ≤ 4 * lam * K * B := by
  have hdx0 : dx ≠ 0 := ne_of_gt hdx
  have hdy0 : dy ≠ 0 := ne_of_gt hdy
  have hdt_fac : 0 ≤ dt / (dx * dy) := by positivity
  rw [abs_mul, abs_of_nonneg hdt_fac]
  have htri : |fR - fL + gT - gB| ≤ 2 * (u * dy * (K * B)) + 2 * (v * dx * (K * B)) := by
    have h1 := abs_sub (fR - fL + gT) gB
    have h2 := abs_add_le (fR - fL) gT
    have h3 := abs_sub fR fL
    linarith
  have hmul := mul_le_mul_of_nonneg_left htri hdt_fac
  have hsimp : dt / (dx * dy) * (2 * (u * dy * (K * B)) + 2 * (v * dx * (K * B))) =
      2 * (u * dt / dx) * (K * B) + 2 * (v * dt / dy) * (K * B) := by
    field_simp
  rw [hsimp] at hmul
  nlinarith [mul_nonneg hK hB]

theorem abs_conservativeError2D_le {u v dt dx dy lam K B : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hlamX : u * dt / dx ≤ lam) (hlamY : v * dt / dy ≤ lam) (hK : 0 ≤ K) (hB : 0 ≤ B)
    {e0 e1 fR fL gT gB : ℝ}
    (he0 : |e0| ≤ B) (he1 : |e1| ≤ B)
    (hfR : |fR| ≤ u * dy * (K * B)) (hfL : |fL| ≤ u * dy * (K * B))
    (hgT : |gT| ≤ v * dx * (K * B)) (hgB : |gB| ≤ v * dx * (K * B)) :
    |e0 - (dt / (dx * dy)) * (fR - fL + gT - gB) - e1| ≤ (2 + 4 * lam * K) * B := by
  have hfl := abs_conservativeFluxDiv_le hdx hdy hdt hlamX hlamY hK hB hfR hfL hgT hgB
  have h1 := abs_sub (e0 - (dt / (dx * dy)) * (fR - fL + gT - gB)) e1
  have h2 := abs_sub e0 ((dt / (dx * dy)) * (fR - fL + gT - gB))
  linarith

theorem abs_musclStep2D_le {u v dt dx dy lam B : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hlamX : u * dt / dx ≤ lam) (hlamY : v * dt / dy ≤ lam) (hB : 0 ≤ B)
    {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (hE : ∀ a b : ℤ, |a - i| ≤ 2 → |b - j| ≤ 2 → |E (a, b)| ≤ B) :
    |musclStep2D u v dt dx dy E (i, j)| ≤
      (1 + 4 * lam * ((1 + lam) * (3 / 2 + lam / 2))) * B := by
  have hlamX0 : 0 ≤ u * dt / dx := by positivity
  have hlamY0 : 0 ≤ v * dt / dy := by positivity
  have hlam0 : 0 ≤ lam := le_trans hlamX0 hlamX
  let K := (1 + lam) * (3 / 2 + lam / 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfx : ∀ a : ℤ, a = i ∨ a = i - 1 →
      |musclFluxX2D u v dt dx dy E a j| ≤ u * dy * (K * B) := fun a ha ↦ by
    rw [musclFluxX2D_def, abs_mul, abs_of_pos (mul_pos hu hdy)]
    have h := abs_musclEdgeStateX2D_le hdx hdy hlamX0 hlamY0 hlamX hlamY (E := E) (i := a)
      (j := j) fun p q hp hq ↦ hE p q (by simp only [abs_le] at hp ⊢; omega)
        (by simp only [abs_le] at hq ⊢; omega)
    exact mul_le_mul_of_nonneg_left (by simpa [K, mul_assoc] using h) (le_of_lt (mul_pos hu hdy))
  have hfy : ∀ b : ℤ, b = j ∨ b = j - 1 →
      |musclFluxY2D u v dt dx dy E i b| ≤ v * dx * (K * B) := fun b hb ↦ by
    rw [musclFluxY2D_def, abs_mul, abs_of_pos (mul_pos hv hdx)]
    have h := abs_musclEdgeStateY2D_le hdx hdy hlamX0 hlamY0 hlamX hlamY (E := E) (i := i)
      (j := b) fun p q hp hq ↦ hE p q (by simp only [abs_le] at hp ⊢; omega)
        (by simp only [abs_le] at hq ⊢; omega)
    exact mul_le_mul_of_nonneg_left (by simpa [K, mul_assoc] using h) (le_of_lt (mul_pos hv hdx))
  rw [musclStep2D_def]
  dsimp only
  have hfl := abs_conservativeFluxDiv_le hdx hdy hdt hlamX hlamY hK hB
    (hfx i (Or.inl rfl)) (hfx (i - 1) (Or.inr rfl))
    (hfy j (Or.inl rfl)) (hfy (j - 1) (Or.inr rfl))
  have hsub := abs_sub (E (i, j)) ((dt / (dx * dy)) * (musclFluxX2D u v dt dx dy E i j -
      musclFluxX2D u v dt dx dy E (i - 1) j + musclFluxY2D u v dt dx dy E i j -
      musclFluxY2D u v dt dx dy E i (j - 1)))
  have h0 := hE i j (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  dsimp only [K] at hfl
  linarith

/-- Uniform $C^3$ Taylor remainder bound on an $r$-cell stencil around `(i, j)` for both
time levels $t_0$ and $t_0 + \Delta t$. -/
theorem abs_advectionSol2D_sub_quadTaylorAvg2D_le {dx dy u v dt M₃ R : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hu : 0 < u) (hv : 0 < v) (hdt : 0 ≤ dt)
    {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃)
    (t₀ : ℝ) (i j : ℤ) {r : ℕ} (hR : (r : ℝ) + 1 / 2 = R) :
    let lam := max (u * dt / dx) (v * dt / dy)
    let h := max dx dy
    let Sn := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀)
    let Snp1 := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt))
    let Pn := quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) 0
    let Pnp1 := quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) dt
    ∀ a b : ℤ, |a - i| ≤ r → |b - j| ≤ r →
      |Sn (a, b) - Pn (a, b)| ≤ M₃ / 6 * ((R + lam) * h) ^ 3 ∧
      |Snp1 (a, b) - Pnp1 (a, b)| ≤ M₃ / 6 * ((R + lam) * h) ^ 3 := by
  intro lam h Sn Snp1 Pn Pnp1 a b ha hb
  let x₀ := (i : ℝ) * dx
  let y₀ := (j : ℝ) * dy
  have hlamX : u * dt / dx ≤ lam := le_max_left _ _
  have hlamY : v * dt / dy ≤ lam := le_max_right _ _
  have hdx_h : dx ≤ h := le_max_left _ _
  have hdy_h : dy ≤ h := le_max_right _ _
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hlamX
  have haR : |(a : ℝ) - (i : ℝ)| ≤ (r : ℝ) := by
    have h1 : |((a - i : ℤ) : ℝ)| ≤ ((r : ℤ) : ℝ) := by exact_mod_cast ha
    simpa [Int.cast_sub] using h1
  have hbR : |(b : ℝ) - (j : ℝ)| ≤ (r : ℝ) := by
    have h1 : |((b - j : ℤ) : ℝ)| ≤ ((r : ℤ) : ℝ) := by exact_mod_cast hb
    simpa [Int.cast_sub] using h1
  have hRx0 : |(a : ℝ) * dx - u * 0 - x₀| + dx / 2 ≤ (R + lam) * h := by
    have h1 : (a : ℝ) * dx - u * 0 - x₀ = ((a : ℝ) - (i : ℝ)) * dx := by dsimp [x₀]; ring
    rw [h1, abs_mul, abs_of_pos hdx, ← hR]
    nlinarith
  have hRy0 : |(b : ℝ) * dy - v * 0 - y₀| + dy / 2 ≤ (R + lam) * h := by
    have h1 : (b : ℝ) * dy - v * 0 - y₀ = ((b : ℝ) - (j : ℝ)) * dy := by dsimp [y₀]; ring
    rw [h1, abs_mul, abs_of_pos hdy, ← hR]
    nlinarith
  have hRxdt : |(a : ℝ) * dx - u * dt - x₀| + dx / 2 ≤ (R + lam) * h := by
    have h1 : (a : ℝ) * dx - u * dt - x₀ = ((a : ℝ) - (i : ℝ)) * dx - u * dt := by dsimp [x₀]; ring
    rw [h1]
    have htri : |((a : ℝ) - (i : ℝ)) * dx - u * dt| ≤ |(a : ℝ) - (i : ℝ)| * dx + u * dt := by
      have hsub := abs_sub (((a : ℝ) - (i : ℝ)) * dx) (u * dt)
      have hudt0 : |u * dt| = u * dt := abs_of_nonneg (by positivity)
      rw [abs_mul, abs_of_pos hdx, hudt0] at hsub
      exact hsub
    have hudt : u * dt ≤ lam * dx := by
      have hmul := mul_le_mul_of_nonneg_right hlamX (le_of_lt hdx)
      rwa [div_mul_cancel₀ _ (ne_of_gt hdx)] at hmul
    rw [← hR]; nlinarith
  have hRydt : |(b : ℝ) * dy - v * dt - y₀| + dy / 2 ≤ (R + lam) * h := by
    have h1 : (b : ℝ) * dy - v * dt - y₀ = ((b : ℝ) - (j : ℝ)) * dy - v * dt := by dsimp [y₀]; ring
    rw [h1]
    have htri : |((b : ℝ) - (j : ℝ)) * dy - v * dt| ≤ |(b : ℝ) - (j : ℝ)| * dy + v * dt := by
      have hsub := abs_sub (((b : ℝ) - (j : ℝ)) * dy) (v * dt)
      have hvdt0 : |v * dt| = v * dt := abs_of_nonneg (by positivity)
      rw [abs_mul, abs_of_pos hdy, hvdt0] at hsub
      exact hsub
    have hvdt : v * dt ≤ lam * dy := by
      have hmul := mul_le_mul_of_nonneg_right hlamY (le_of_lt hdy)
      rwa [div_mul_cancel₀ _ (ne_of_gt hdy)] at hmul
    rw [← hR]; nlinarith
  constructor
  · have hSn : Sn (a, b) = cellAvg2D dx dy (fun x y ↦ s₀ (x - u * 0) (y - v * 0)) (a, b) := by
      simp [Sn, advectionSol2D_def]
    have hPn : Pn (a, b) = cellAvg2D dx dy
        (fun x y ↦ quadTaylorPoly2D s₀ x₀ y₀ (x - u * 0) (y - v * 0)) (a, b) :=
      (cellAvg2D_quadTaylorPoly2D_shift (ne_of_gt hdx) (ne_of_gt hdy) s₀ x₀ y₀ u v 0 (a, b)).symm
    rw [hSn, hPn]
    exact abs_cellAvg2D_sub_quadTaylorPoly2D_le hdx hdy hs₀ hM₃ u v 0 x₀ y₀ (a, b) hRx0 hRy0
  · have hSnp1 : Snp1 (a, b) = cellAvg2D dx dy (fun x y ↦ s₀ (x - u * dt) (y - v * dt)) (a, b) := by
      have hrew : advectionSol2D u v t₀ s₀ (t₀ + dt) = fun x y ↦ s₀ (x - u * dt) (y - v * dt) := by
        ext x y; simp [advectionSol2D_apply]
      simp [Snp1, hrew]
    have hPnp1 : Pnp1 (a, b) = cellAvg2D dx dy
        (fun x y ↦ quadTaylorPoly2D s₀ x₀ y₀ (x - u * dt) (y - v * dt)) (a, b) :=
      (cellAvg2D_quadTaylorPoly2D_shift (ne_of_gt hdx) (ne_of_gt hdy) s₀ x₀ y₀ u v dt (a, b)).symm
    rw [hSnp1, hPnp1]
    exact abs_cellAvg2D_sub_quadTaylorPoly2D_le hdx hdy hs₀ hM₃ u v dt x₀ y₀ (a, b) hRxdt hRydt

/-- Shared conservative-form $O(h^3)$ truncation-error wrapper: reduces any conservative scheme
whose quadratic Taylor part cancels (or leaves a known leading term) to bounds on its four
perturbation fluxes over an $r$-cell stencil. -/
theorem abs_conservativeTaylorError2D_le
    {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    {u v dt dx dy M₃ K R err fR fL gT gB : ℝ} {r : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃)
    (t₀ : ℝ) (i j : ℤ) (hK : 0 ≤ K) (hR : (r : ℝ) + 1 / 2 = R)
    (herr : err =
      (cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀) (i, j) -
        quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) 0 (i, j)) -
      (dt / (dx * dy)) * (fR - fL + gT - gB) -
      (cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt)) (i, j) -
        quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) dt (i, j)))
    (hflux :
      0 ≤ M₃ / 6 * ((R + max (u * dt / dx) (v * dt / dy)) * max dx dy) ^ 3 →
      (∀ a b : ℤ, |a - i| ≤ r → |b - j| ≤ r →
        |cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀) (a, b) -
          quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) 0 (a, b)| ≤
          M₃ / 6 * ((R + max (u * dt / dx) (v * dt / dy)) * max dx dy) ^ 3) →
      (∀ a b : ℤ, |a - i| ≤ r → |b - j| ≤ r →
        |cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt)) (a, b) -
          quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) dt (a, b)| ≤
          M₃ / 6 * ((R + max (u * dt / dx) (v * dt / dy)) * max dx dy) ^ 3) →
      |fR| ≤ u * dy * (K * (M₃ / 6 * ((R + max (u * dt / dx) (v * dt / dy)) * max dx dy) ^ 3)) ∧
      |fL| ≤ u * dy * (K * (M₃ / 6 * ((R + max (u * dt / dx) (v * dt / dy)) * max dx dy) ^ 3)) ∧
      |gT| ≤ v * dx * (K * (M₃ / 6 * ((R + max (u * dt / dx) (v * dt / dy)) * max dx dy) ^ 3)) ∧
      |gB| ≤ v * dx * (K * (M₃ / 6 * ((R + max (u * dt / dx) (v * dt / dy)) * max dx dy) ^ 3))) :
    let lam := max (u * dt / dx) (v * dt / dy)
    let h := max dx dy
    |err| ≤ (2 + 4 * lam * K) * (R + lam) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro lam h
  let B := M₃ / 6 * ((R + lam) * h) ^ 3
  have hM₃0 : 0 ≤ M₃ := le_trans (norm_nonneg _) (hM₃ ((i : ℝ) * dx, (j : ℝ) * dy))
  have hlamX : u * dt / dx ≤ lam := le_max_left _ _
  have hlamY : v * dt / dy ≤ lam := le_max_right _ _
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hlamX
  have hh0 : 0 ≤ h := le_trans (le_of_lt hdx) (le_max_left _ _)
  have hR0 : 0 ≤ R := by rw [← hR]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hst := abs_advectionSol2D_sub_quadTaylorAvg2D_le hdx hdy hu hv hdt hs₀ hM₃ t₀ i j hR
  have hEn : ∀ a b : ℤ, |a - i| ≤ r → |b - j| ≤ r →
      |cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀) (a, b) -
        quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) 0 (a, b)| ≤ B :=
    fun a b ha hb ↦ (hst a b ha hb).1
  have hEnp1 : ∀ a b : ℤ, |a - i| ≤ r → |b - j| ≤ r →
      |cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt)) (a, b) -
        quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) dt (a, b)| ≤ B :=
    fun a b ha hb ↦ (hst a b ha hb).2
  rcases hflux hB hEn hEnp1 with ⟨hfR, hfL, hgT, hgB⟩
  rw [herr]
  have hbound := abs_conservativeError2D_le hdx hdy hdt hlamX hlamY hK hB
    (hEn i j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    (hEnp1 i j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    hfR hfL hgT hgB
  exact le_trans hbound (le_of_eq (by dsimp only [B]; ring))

/-- Uniform $O(h^3)$ one-step truncation error for the unsplit 2D corner-coupled `MUSCL` scheme
on $C^3(\mathbb{R}^2)$ linear advection solutions. -/
theorem abs_musclOneStepError2D_le {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    {u v dt dx dy M₃ : ℝ} (hu : 0 < u) (hv : 0 < v) (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃) (t₀ : ℝ) (i j : ℤ) :
    let Sn := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀)
    let Snp1 := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt))
    let lam := max (u * dt / dx) (v * dt / dy)
    let h := max dx dy
    let K := (1 + lam) * (3 / 2 + lam / 2)
    |musclOneStepError2D u v dt dx dy Sn Snp1 (i, j)| ≤
      (2 + 4 * lam * K) * (5 / 2 + lam) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro Sn Snp1 lam h K
  let Pn := quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) 0
  let Pnp1 := quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) dt
  let En : ℤ × ℤ → ℝ := fun q ↦ Sn q - Pn q
  have hlamX0 : 0 ≤ u * dt / dx := by positivity
  have hlamY0 : 0 ≤ v * dt / dy := by positivity
  have hlamX : u * dt / dx ≤ lam := le_max_left _ _
  have hlamY : v * dt / dy ≤ lam := le_max_right _ _
  have hlam0 : 0 ≤ lam := le_trans hlamX0 hlamX
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine abs_conservativeTaylorError2D_le hs₀ hu hv hdx hdy hdt hM₃ t₀ i j hK
    (r := 2) (by norm_num : ((2 : ℕ) : ℝ) + 1 / 2 = 5 / 2)
    (fR := musclFluxX2D u v dt dx dy En i j)
    (fL := musclFluxX2D u v dt dx dy En (i - 1) j)
    (gT := musclFluxY2D u v dt dx dy En i j)
    (gB := musclFluxY2D u v dt dx dy En i (j - 1)) ?_ ?_
  · have hSn : Sn = fun q ↦ Pn q + En q := by ext q; simp [En]
    have hq : musclStep2D u v dt dx dy Pn (i, j) = Pnp1 (i, j) := by
      dsimp only [Pn, Pnp1]; rw [quadTaylorAvg2D_def, quadTaylorAvg2D_def]
      exact quadAvg2D_musclStep (ne_of_gt hdx) (ne_of_gt hdy) _ _ _ _ _ _ _ _ u v dt i j
    rw [musclOneStepError2D_def, hSn, musclStep2D_add, hq, musclStep2D_def]
    dsimp only [En, Pn, Pnp1, Sn, Snp1]; ring
  · intro _ hEn _
    have hfx : ∀ a : ℤ, a = i ∨ a = i - 1 →
        |musclFluxX2D u v dt dx dy En a j| ≤ u * dy * (K * _) := fun a ha ↦ by
      rw [musclFluxX2D_def, abs_mul, abs_of_pos (mul_pos hu hdy)]
      have hb := abs_musclEdgeStateX2D_le hdx hdy hlamX0 hlamY0 hlamX hlamY (E := En)
        (i := a) (j := j) fun p q hp hq ↦
          hEn p q (by simp only [abs_le] at hp ⊢; omega) (by simp only [abs_le] at hq ⊢; omega)
      exact mul_le_mul_of_nonneg_left (by simpa [K, mul_assoc] using hb)
        (le_of_lt (mul_pos hu hdy))
    have hfy : ∀ b : ℤ, b = j ∨ b = j - 1 →
        |musclFluxY2D u v dt dx dy En i b| ≤ v * dx * (K * _) := fun b hb ↦ by
      rw [musclFluxY2D_def, abs_mul, abs_of_pos (mul_pos hv hdx)]
      have hb := abs_musclEdgeStateY2D_le hdx hdy hlamX0 hlamY0 hlamX hlamY (E := En)
        (i := i) (j := b) fun p q hp hq ↦
          hEn p q (by simp only [abs_le] at hp ⊢; omega) (by simp only [abs_le] at hq ⊢; omega)
      exact mul_le_mul_of_nonneg_left (by simpa [K, mul_assoc] using hb)
        (le_of_lt (mul_pos hv hdx))
    exact ⟨hfx i (Or.inl rfl), hfx (i - 1) (Or.inr rfl),
      hfy j (Or.inl rfl), hfy (j - 1) (Or.inr rfl)⟩

/-- Uniform $O(h^3)$ one-step truncation error for the Cartesian 2D implicit Trapezoidal scheme
on $C^3(\mathbb{R}^2)$ linear advection solutions. -/
theorem abs_cartTrapOneStepError2D_le {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    {u v dt dx dy M₃ : ℝ} (hu : 0 < u) (hv : 0 < v) (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃) (t₀ : ℝ) (i j : ℤ) :
    let Sn := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀)
    let Snp1 := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt))
    let lam := max (u * dt / dx) (v * dt / dy)
    let h := max dx dy
    |cartTrapOneStepError2D u v dt dx dy Sn Snp1 (i, j)| ≤
      (2 + 6 * lam) * (5 / 2 + lam) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro Sn Snp1 lam h
  let Pn := quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) 0
  let Pnp1 := quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) dt
  let En : ℤ × ℤ → ℝ := fun q ↦ Sn q - Pn q
  let Enp1 : ℤ × ℤ → ℝ := fun q ↦ Snp1 q - Pnp1 q
  have hmain := abs_conservativeTaylorError2D_le hs₀ hu hv hdx hdy hdt hM₃ t₀ i j
    (K := 3 / 2) (by norm_num) (r := 2) (by norm_num : ((2 : ℕ) : ℝ) + 1 / 2 = 5 / 2)
    (err := cartTrapOneStepError2D u v dt dx dy Sn Snp1 (i, j))
    (fR := cartTrapFluxX2D u dx dy En Enp1 i j)
    (fL := cartTrapFluxX2D u dx dy En Enp1 (i - 1) j)
    (gT := cartTrapFluxY2D v dx dy En Enp1 i j)
    (gB := cartTrapFluxY2D v dx dy En Enp1 i (j - 1)) ?_ ?_
  · exact le_trans hmain (le_of_eq (by ring))
  · have hSn : Sn = fun q ↦ Pn q + En q := by ext q; simp [En]
    have hSnp1 : Snp1 = fun q ↦ Pnp1 q + Enp1 q := by ext q; simp [Enp1]
    have hq : cartTrapOneStepError2D u v dt dx dy Pn Pnp1 (i, j) = 0 := by
      dsimp only [Pn, Pnp1]; rw [quadTaylorAvg2D_def, quadTaylorAvg2D_def]
      exact quadAvg2D_cartTrapError (ne_of_gt hdx) (ne_of_gt hdy) (le_of_lt hu) (le_of_lt hv)
        _ _ _ _ _ _ _ _ dt i j
    rw [cartTrapOneStepError2D_eq] at hq
    rw [cartTrapOneStepError2D_eq, hSn, hSnp1, cartTrapFluxX2D_add (le_of_lt hu),
      cartTrapFluxX2D_add (le_of_lt hu), cartTrapFluxY2D_add (le_of_lt hv),
      cartTrapFluxY2D_add (le_of_lt hv)]
    dsimp only [En, Enp1, Pn, Pnp1, Sn, Snp1] at hq ⊢; linarith
  · intro _ hEn hEnp1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact abs_cartTrapFluxX2D_le (le_of_lt hu) hdx hdy
        (fun a ha ↦ hEn a j (by simp only [abs_le] at ha ⊢; omega) (by rw [abs_le]; omega))
        (fun a ha ↦ hEnp1 a j (by simp only [abs_le] at ha ⊢; omega) (by rw [abs_le]; omega))
    · exact abs_cartTrapFluxX2D_le (le_of_lt hu) hdx hdy
        (fun a ha ↦ hEn a j (by simp only [abs_le] at ha ⊢; omega) (by rw [abs_le]; omega))
        (fun a ha ↦ hEnp1 a j (by simp only [abs_le] at ha ⊢; omega) (by rw [abs_le]; omega))
    · exact abs_cartTrapFluxY2D_le (le_of_lt hv) hdx hdy
        (fun b hb ↦ hEn i b (by rw [abs_le]; omega) (by simp only [abs_le] at hb ⊢; omega))
        (fun b hb ↦ hEnp1 i b (by rw [abs_le]; omega) (by simp only [abs_le] at hb ⊢; omega))
    · exact abs_cartTrapFluxY2D_le (le_of_lt hv) hdx hdy
        (fun b hb ↦ hEn i b (by rw [abs_le]; omega) (by simp only [abs_le] at hb ⊢; omega))
        (fun b hb ↦ hEnp1 i b (by rw [abs_le]; omega) (by simp only [abs_le] at hb ⊢; omega))

/-- Exact leading-order one-step transition error on a 45-degree Cartesian `MUSCL-Trap` transition
cell (`paper.tex:1453-1464`): for $u = v = 1$ and $\Delta x = \Delta y = h$,
$$L(\bar{s}^n, \bar{s}^{n+1})_{ij} = \tfrac{1}{4}\bigl(\Delta t^2 - \tfrac{\Delta t^3}{h}\bigr)
  (s_{xx}(t^n, x_i, y_j) - s_{yy}(t^n, x_i, y_j)) + O(h^3).$$ -/
theorem abs_musclTrapTransition45OneStepError2D_sub_leading_le
    {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    {dt h M₃ : ℝ} (hh : 0 < h) (hdt : 0 ≤ dt)
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃) (t₀ : ℝ) (i j : ℤ) :
    let Sn := cellAvg2D h h (advectionSol2D 1 1 t₀ s₀ t₀)
    let Snp1 := cellAvg2D h h (advectionSol2D 1 1 t₀ s₀ (t₀ + dt))
    let p₀ : ℝ × ℝ := ((i : ℝ) * h, (j : ℝ) * h)
    let sxx := iteratedFDeriv ℝ 2 (Function.uncurry s₀) p₀ ![(1, 0), (1, 0)]
    let syy := iteratedFDeriv ℝ 2 (Function.uncurry s₀) p₀ ![(0, 1), (0, 1)]
    let lam := dt / h
    let K := (1 + lam) * (3 / 2 + lam / 2)
    |musclTrapTransition45OneStepError2D 1 1 dt h h Sn Snp1 (i, j) -
        (1 / 4 : ℝ) * (dt ^ 2 - dt ^ 3 / h) * (sxx - syy)| ≤
      (2 + 4 * lam * K) * (5 / 2 + lam) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro Sn Snp1 p₀ sxx syy lam K
  let Pn := quadTaylorAvg2D s₀ h h 1 1 ((i : ℝ) * h) ((j : ℝ) * h) 0
  let Pnp1 := quadTaylorAvg2D s₀ h h 1 1 ((i : ℝ) * h) ((j : ℝ) * h) dt
  let En : ℤ × ℤ → ℝ := fun q ↦ Sn q - Pn q
  let Enp1 : ℤ × ℤ → ℝ := fun q ↦ Snp1 q - Pnp1 q
  have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h32K : (3 / 2 : ℝ) ≤ K := by dsimp [K]; nlinarith
  have hmain := abs_conservativeTaylorError2D_le hs₀ zero_lt_one zero_lt_one hh hh hdt hM₃ t₀ i j
    hK (r := 2) (by norm_num : ((2 : ℕ) : ℝ) + 1 / 2 = 5 / 2)
    (err := musclTrapTransition45OneStepError2D 1 1 dt h h Sn Snp1 (i, j) -
      (1 / 4 : ℝ) * (dt ^ 2 - dt ^ 3 / h) * (sxx - syy))
    (fR := cartTrapFluxX2D 1 h h En Enp1 i j)
    (fL := musclFluxX2D 1 1 dt h h En (i - 1) j)
    (gT := musclFluxY2D 1 1 dt h h En i j)
    (gB := cartTrapFluxY2D 1 h h En Enp1 i (j - 1)) ?_ ?_
  · simpa [lam, max_self] using hmain
  · have hSn : Sn = fun q ↦ Pn q + En q := by ext q; simp [En]
    have hSnp1 : Snp1 = fun q ↦ Pnp1 q + Enp1 q := by ext q; simp [Enp1]
    have hq : musclTrapTransition45OneStepError2D 1 1 dt h h Pn Pnp1 (i, j) =
        (1 / 4 : ℝ) * (dt ^ 2 - dt ^ 3 / h) * (sxx - syy) := by
      dsimp only [Pn, Pnp1]; rw [quadTaylorAvg2D_def, quadTaylorAvg2D_def]
      exact quadAvg2D_musclTrap45Error (ne_of_gt hh) _ _ _ sxx _ syy _ _ dt i j
    rw [musclTrapTransition45OneStepError2D_def, musclTrapTransition45Phi2D_def] at hq
    rw [musclTrapTransition45OneStepError2D_def, musclTrapTransition45Phi2D_def, hSn, hSnp1,
      cartTrapFluxX2D_add zero_le_one, cartTrapFluxY2D_add zero_le_one,
      musclFluxX2D_add, musclFluxY2D_add]
    dsimp only [En, Enp1, Pn, Pnp1, Sn, Snp1] at hq ⊢; linarith
  · intro hB hEn hEnp1
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := abs_cartTrapFluxX2D_le zero_le_one hh hh (En := En) (Enp1 := Enp1) (i := i)
        (j := j)
        (fun a ha ↦ hEn a j (by simp only [abs_le] at ha ⊢; omega) (by rw [abs_le]; omega))
        (fun a ha ↦ hEnp1 a j (by simp only [abs_le] at ha ⊢; omega) (by rw [abs_le]; omega))
      exact le_trans h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h32K hB)
        (le_of_lt (mul_pos zero_lt_one hh)))
    · rw [musclFluxX2D_def, abs_mul, abs_of_pos (mul_pos zero_lt_one hh)]
      have hb := abs_musclEdgeStateX2D_le hh hh (u := 1) (v := 1) (dt := dt) (lam := lam)
        (by positivity) (by positivity) (by simp [lam]) (by simp [lam]) (E := En)
        (i := i - 1) (j := j) fun p q hp hq ↦
          hEn p q (by simp only [abs_le] at hp ⊢; omega) (by simp only [abs_le] at hq ⊢; omega)
      exact mul_le_mul_of_nonneg_left (by simpa [K, mul_assoc] using hb)
        (le_of_lt (mul_pos zero_lt_one hh))
    · rw [musclFluxY2D_def, abs_mul, abs_of_pos (mul_pos zero_lt_one hh)]
      have hb := abs_musclEdgeStateY2D_le hh hh (u := 1) (v := 1) (dt := dt) (lam := lam)
        (by positivity) (by positivity) (by simp [lam]) (by simp [lam]) (E := En)
        (i := i) (j := j) fun p q hp hq ↦
          hEn p q (by simp only [abs_le] at hp ⊢; omega) (by simp only [abs_le] at hq ⊢; omega)
      exact mul_le_mul_of_nonneg_left (by simpa [K, mul_assoc] using hb)
        (le_of_lt (mul_pos zero_lt_one hh))
    · have h1 := abs_cartTrapFluxY2D_le zero_le_one hh hh (En := En) (Enp1 := Enp1) (i := i)
        (j := j - 1)
        (fun b hb ↦ hEn i b (by rw [abs_le]; omega) (by simp only [abs_le] at hb ⊢; omega))
        (fun b hb ↦ hEnp1 i b (by rw [abs_le]; omega) (by simp only [abs_le] at hb ⊢; omega))
      exact le_trans h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h32K hB)
        (le_of_lt (mul_pos zero_lt_one hh)))

/-- Corollary (`paper.tex:1465`): when $s_{xx}(t^n, x_i, y_j) = s_{yy}(t^n, x_i, y_j)$, the
45-degree `MUSCL-Trap` transition cell achieves third-order $O(h^3)$ one-step accuracy. -/
theorem abs_musclTrapTransition45OneStepError2D_le_of_sxx_eq_syy
    {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    {dt h M₃ : ℝ} (hh : 0 < h) (hdt : 0 ≤ dt)
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃) (t₀ : ℝ) (i j : ℤ)
    (hsym : iteratedFDeriv ℝ 2 (Function.uncurry s₀) ((i : ℝ) * h, (j : ℝ) * h) ![(1, 0), (1, 0)] =
      iteratedFDeriv ℝ 2 (Function.uncurry s₀) ((i : ℝ) * h, (j : ℝ) * h) ![(0, 1), (0, 1)]) :
    let Sn := cellAvg2D h h (advectionSol2D 1 1 t₀ s₀ t₀)
    let Snp1 := cellAvg2D h h (advectionSol2D 1 1 t₀ s₀ (t₀ + dt))
    let lam := dt / h
    let K := (1 + lam) * (3 / 2 + lam / 2)
    |musclTrapTransition45OneStepError2D 1 1 dt h h Sn Snp1 (i, j)| ≤
      (2 + 4 * lam * K) * (5 / 2 + lam) ^ 3 / 6 * M₃ * h ^ 3 := by
  have hmain := abs_musclTrapTransition45OneStepError2D_sub_leading_le hs₀ hh hdt hM₃ t₀ i j
  simpa [hsym] using hmain

end Papers.arxiv_2310_16101
