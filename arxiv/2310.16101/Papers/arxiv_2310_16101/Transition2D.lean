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

public import Papers.arxiv_2310_16101.Muscl2D
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D `MUSCLmod-Trap` and `MPRKC-Trap` Transition Error Analysis

Completes Section 3 (`paper.tex:1477-1529`) of `arXiv:2310.16101v1` (*Accuracy analysis for
explicit-implicit finite volume schemes on cut cell meshes* by Sandra May and Fabian Laakmann)
under standard Lean axioms:

1. **2D `MUSCLmod` and `MUSCLmod-Trap`** (`paper.tex:1477-1488`):
   exact quadratic edge-state matching against implicit Trapezoidal fluxes on both $x$- and
   $y$-faces, and uniform $O(h^3)$ one-step truncation error for both fully explicit `MUSCLmod`
   and arbitrarily flux-bounded mixed `MUSCLmod-Trap`.
2. **2D `MPRKC` and `MPRKC-Trap`** (`paper.tex:1492-1529`):
   unsplit MUSCL predictor $S^{(1)}$ with split explicit trapezoidal corrector fluxes
   $F^{ET}, G^{ET}$, exact quadratic flux matching against implicit Trapezoidal fluxes, uniform
   $O(h^3)$ one-step truncation error for fully explicit `MPRKC` and arbitrarily flux-bounded
   mixed `MPRKC-Trap`, and specialization to the 2-cell shifted 45-degree ramp transition zone.

## Main declarations

- `Papers.arxiv_2310_16101.musclModEdgeStateX2D`, `musclModEdgeStateY2D`,
  `musclModFluxX2D`, `musclModFluxY2D`, `musclModStep2D`, `musclModOneStepError2D`,
  `musclModTrapFluxX2D`, `musclModTrapFluxY2D`, `musclModTrapPhi2D`,
  `musclModTrapOneStepError2D`
- `Papers.arxiv_2310_16101.mprkcPredictor2D`, `mprkcFluxETX2D`, `mprkcFluxETY2D`,
  `mprkcStep2D`, `mprkcOneStepError2D`, `mprkcTrapFluxX2D`, `mprkcTrapFluxY2D`,
  `mprkcTrapPhi2D`, `mprkcTrapOneStepError2D`, `mprkcRampMaskX2D`, `mprkcRampMaskY2D`,
  `mprkcTrapPhi2D_ramp_transition`
- `Papers.arxiv_2310_16101.musclModFluxX2D_quad_eq_cartTrapFluxX2D`,
  `musclModFluxY2D_quad_eq_cartTrapFluxY2D`,
  `mprkcFluxETX2D_quad_eq_cartTrapFluxX2D`, `mprkcFluxETY2D_quad_eq_cartTrapFluxY2D`
- `Papers.arxiv_2310_16101.abs_musclModTrapOneStepError2D_le`,
  `abs_musclModOneStepError2D_le`, `abs_mprkcTrapOneStepError2D_le`,
  `abs_mprkcOneStepError2D_le`, `abs_mprkcTrapOneStepError2D_ramp_le`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - L1477-1488: 2D `MUSCLmod` edge-state modification and `MUSCLmod-Trap` $O(h^3)$ accuracy.
  - L1492-1529: 2D `MPRKC`, 2-cell shifted transition
    zone, and `MPRKC-Trap` $O(h^3)$ accuracy.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

/-! ### 1. 2D `MUSCLmod`, `MUSCLmod-Trap`, `MPRKC`, and `MPRKC-Trap` Operators -/

/-- Modified 2D MUSCL $x$-edge state $S_{i+1/2,j}^{M\mathrm{mod}, n+1/2}$ for $u, v > 0$
(`paper.tex:1481-1484`). -/
noncomputable def musclModEdgeStateX2D (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  musclEdgeStateX2D u v dt dx dy S i j +
    (dt ^ 2 / 4) * (u ^ 2 * centralSecondDiffXX2D dx S (i, j) +
      2 * u * v * centralMixedDiffXY2D dx dy S (i, j)) -
    (dt * dx / 4) * (u * centralSecondDiffXX2D dx S (i, j) +
      v * centralMixedDiffXY2D dx dy S (i, j))

/-- Modified 2D MUSCL $y$-edge state $S_{i,j+1/2}^{M\mathrm{mod}, n+1/2}$ for $u, v > 0$,
symmetric counterpart of `musclModEdgeStateX2D`. -/
noncomputable def musclModEdgeStateY2D (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  musclEdgeStateY2D u v dt dx dy S i j +
    (dt ^ 2 / 4) * (v ^ 2 * centralSecondDiffYY2D dy S (i, j) +
      2 * u * v * centralMixedDiffXY2D dx dy S (i, j)) -
    (dt * dy / 4) * (v * centralSecondDiffYY2D dy S (i, j) +
      u * centralMixedDiffXY2D dx dy S (i, j))

/-- 2D `MUSCLmod` $x$-flux $F_{i+1/2,j}^{n+1/2, M\mathrm{mod}}$. -/
noncomputable def musclModFluxX2D (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  u * dy * musclModEdgeStateX2D u v dt dx dy S i j

/-- 2D `MUSCLmod` $y$-flux $G_{i,j+1/2}^{n+1/2, M\mathrm{mod}}$. -/
noncomputable def musclModFluxY2D (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  v * dx * musclModEdgeStateY2D u v dt dx dy S i j

/-- Fully explicit 2D `MUSCLmod` one-step update (`paper.tex:1487`). -/
noncomputable def musclModStep2D (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  Sn ij - (dt / (dx * dy)) *
    (musclModFluxX2D u v dt dx dy Sn ij.1 ij.2 -
      musclModFluxX2D u v dt dx dy Sn (ij.1 - 1) ij.2 +
      musclModFluxY2D u v dt dx dy Sn ij.1 ij.2 -
      musclModFluxY2D u v dt dx dy Sn ij.1 (ij.2 - 1))

/-- One-step truncation error of fully explicit 2D `MUSCLmod`. -/
noncomputable def musclModOneStepError2D (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ)
    (ij : ℤ × ℤ) : ℝ :=
  musclModStep2D u v dt dx dy Sn ij - Snp1 ij

/-- Flux-bounded 2D `MUSCLmod-Trap` $x$-flux with implicit-face mask `useTrapX`. -/
noncomputable def musclModTrapFluxX2D (useTrapX : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  if useTrapX (i, j) then cartTrapFluxX2D u dx dy Sn Snp1 i j
  else musclModFluxX2D u v dt dx dy Sn i j

/-- Flux-bounded 2D `MUSCLmod-Trap` $y$-flux with implicit-face mask `useTrapY`. -/
noncomputable def musclModTrapFluxY2D (useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  if useTrapY (i, j) then cartTrapFluxY2D v dx dy Sn Snp1 i j
  else musclModFluxY2D u v dt dx dy Sn i j

/-- Flux-bounded 2D `MUSCLmod-Trap` update operator on a Cartesian mesh. -/
noncomputable def musclModTrapPhi2D (useTrapX useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  Sn ij - (dt / (dx * dy)) *
    (musclModTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 ij.1 ij.2 -
      musclModTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 (ij.1 - 1) ij.2 +
      musclModTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 ij.1 ij.2 -
      musclModTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 ij.1 (ij.2 - 1))

/-- One-step truncation error of mixed 2D `MUSCLmod-Trap`. -/
noncomputable def musclModTrapOneStepError2D (useTrapX useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  musclModTrapPhi2D useTrapX useTrapY u v dt dx dy Sn Snp1 ij - Snp1 ij

/-- First stage of 2D `MPRKC` (`paper.tex:1493-1495`): unsplit MUSCL predictor $S^{(1)}$. -/
noncomputable def mprkcPredictor2D (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  musclStep2D u v dt dx dy Sn ij

/-- Second-stage explicit trapezoidal $x$-flux $F_{i+1/2,j}^{n+1/2, ET}$ of 2D `MPRKC`
(`paper.tex:1495-1496`). -/
noncomputable def mprkcFluxETX2D (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  let S1 := mprkcPredictor2D u v dt dx dy Sn
  (1 / 2 : ℝ) * u * dy *
    ((Sn (i, j) + dx / 2 * centralSlopeX2D dx Sn (i, j)) +
      (S1 (i, j) + dx / 2 * centralSlopeX2D dx S1 (i, j)))

/-- Second-stage explicit trapezoidal $y$-flux $G_{i,j+1/2}^{n+1/2, ET}$ of 2D `MPRKC`
(`paper.tex:1495-1496`). -/
noncomputable def mprkcFluxETY2D (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  let S1 := mprkcPredictor2D u v dt dx dy Sn
  (1 / 2 : ℝ) * v * dx *
    ((Sn (i, j) + dy / 2 * centralSlopeY2D dy Sn (i, j)) +
      (S1 (i, j) + dy / 2 * centralSlopeY2D dy S1 (i, j)))

/-- Fully explicit 2D `MPRKC` one-step update. -/
noncomputable def mprkcStep2D (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  Sn ij - (dt / (dx * dy)) *
    (mprkcFluxETX2D u v dt dx dy Sn ij.1 ij.2 -
      mprkcFluxETX2D u v dt dx dy Sn (ij.1 - 1) ij.2 +
      mprkcFluxETY2D u v dt dx dy Sn ij.1 ij.2 -
      mprkcFluxETY2D u v dt dx dy Sn ij.1 (ij.2 - 1))

/-- One-step truncation error of fully explicit 2D `MPRKC`. -/
noncomputable def mprkcOneStepError2D (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  mprkcStep2D u v dt dx dy Sn ij - Snp1 ij

/-- Flux-bounded 2D `MPRKC-Trap` $x$-flux with implicit-face mask `useTrapX`. -/
noncomputable def mprkcTrapFluxX2D (useTrapX : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  if useTrapX (i, j) then cartTrapFluxX2D u dx dy Sn Snp1 i j
  else mprkcFluxETX2D u v dt dx dy Sn i j

/-- Flux-bounded 2D `MPRKC-Trap` $y$-flux with implicit-face mask `useTrapY`. -/
noncomputable def mprkcTrapFluxY2D (useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  if useTrapY (i, j) then cartTrapFluxY2D v dx dy Sn Snp1 i j
  else mprkcFluxETY2D u v dt dx dy Sn i j

/-- Flux-bounded 2D `MPRKC-Trap` update operator on a Cartesian mesh (`paper.tex:1514-1528`). -/
noncomputable def mprkcTrapPhi2D (useTrapX useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  Sn ij - (dt / (dx * dy)) *
    (mprkcTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 ij.1 ij.2 -
      mprkcTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 (ij.1 - 1) ij.2 +
      mprkcTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 ij.1 ij.2 -
      mprkcTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 ij.1 (ij.2 - 1))

/-- One-step truncation error of mixed 2D `MPRKC-Trap`. -/
noncomputable def mprkcTrapOneStepError2D (useTrapX useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  mprkcTrapPhi2D useTrapX useTrapY u v dt dx dy Sn Snp1 ij - Snp1 ij

/-- Implicit $x$-face mask for the 2-cell shifted 45-degree ramp in `MPRKC-Trap`
(`paper.tex:1517-1526`, right panel of `Fig: switching scheme in 2d`): for a 45-degree ramp
along $i - j = k_0$, the transition cells lie on $i - j = k_0 - 3$. -/
def mprkcRampMaskX2D (k₀ : ℤ) (ij : ℤ × ℤ) : Bool :=
  decide (k₀ - 3 ≤ ij.1 - ij.2)

/-- Implicit $y$-face mask for the 2-cell shifted 45-degree ramp in `MPRKC-Trap`. -/
def mprkcRampMaskY2D (k₀ : ℤ) (ij : ℤ × ℤ) : Bool :=
  decide (k₀ - 2 ≤ ij.1 - ij.2)

theorem musclModEdgeStateX2D_def (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclModEdgeStateX2D u v dt dx dy S i j =
      musclEdgeStateX2D u v dt dx dy S i j +
        (dt ^ 2 / 4) * (u ^ 2 * centralSecondDiffXX2D dx S (i, j) +
          2 * u * v * centralMixedDiffXY2D dx dy S (i, j)) -
        (dt * dx / 4) * (u * centralSecondDiffXX2D dx S (i, j) +
          v * centralMixedDiffXY2D dx dy S (i, j)) := by rfl

theorem musclModEdgeStateY2D_def (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclModEdgeStateY2D u v dt dx dy S i j =
      musclEdgeStateY2D u v dt dx dy S i j +
        (dt ^ 2 / 4) * (v ^ 2 * centralSecondDiffYY2D dy S (i, j) +
          2 * u * v * centralMixedDiffXY2D dx dy S (i, j)) -
        (dt * dy / 4) * (v * centralSecondDiffYY2D dy S (i, j) +
          u * centralMixedDiffXY2D dx dy S (i, j)) := by rfl

theorem musclModFluxX2D_def (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclModFluxX2D u v dt dx dy S i j = u * dy * musclModEdgeStateX2D u v dt dx dy S i j := by
  rfl

theorem musclModFluxY2D_def (u v dt dx dy : ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclModFluxY2D u v dt dx dy S i j = v * dx * musclModEdgeStateY2D u v dt dx dy S i j := by
  rfl

theorem musclModStep2D_def (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    musclModStep2D u v dt dx dy Sn ij =
      Sn ij - (dt / (dx * dy)) *
        (musclModFluxX2D u v dt dx dy Sn ij.1 ij.2 -
          musclModFluxX2D u v dt dx dy Sn (ij.1 - 1) ij.2 +
          musclModFluxY2D u v dt dx dy Sn ij.1 ij.2 -
          musclModFluxY2D u v dt dx dy Sn ij.1 (ij.2 - 1)) := by rfl

theorem musclModOneStepError2D_def (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    musclModOneStepError2D u v dt dx dy Sn Snp1 ij =
      musclModStep2D u v dt dx dy Sn ij - Snp1 ij := by rfl

theorem musclModTrapFluxX2D_def (useTrapX : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclModTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 i j =
      if useTrapX (i, j) then cartTrapFluxX2D u dx dy Sn Snp1 i j
      else musclModFluxX2D u v dt dx dy Sn i j := by rfl

theorem musclModTrapFluxY2D_def (useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclModTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 i j =
      if useTrapY (i, j) then cartTrapFluxY2D v dx dy Sn Snp1 i j
      else musclModFluxY2D u v dt dx dy Sn i j := by rfl

theorem musclModTrapPhi2D_def (useTrapX useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    musclModTrapPhi2D useTrapX useTrapY u v dt dx dy Sn Snp1 ij =
      Sn ij - (dt / (dx * dy)) *
        (musclModTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 ij.1 ij.2 -
          musclModTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 (ij.1 - 1) ij.2 +
          musclModTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 ij.1 ij.2 -
          musclModTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 ij.1 (ij.2 - 1)) := by rfl

theorem musclModTrapOneStepError2D_def (useTrapX useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    musclModTrapOneStepError2D useTrapX useTrapY u v dt dx dy Sn Snp1 ij =
      musclModTrapPhi2D useTrapX useTrapY u v dt dx dy Sn Snp1 ij - Snp1 ij := by rfl

theorem mprkcPredictor2D_def (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    mprkcPredictor2D u v dt dx dy Sn ij = musclStep2D u v dt dx dy Sn ij := by rfl

theorem mprkcFluxETX2D_def (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (i j : ℤ) :
    mprkcFluxETX2D u v dt dx dy Sn i j =
      let S1 := mprkcPredictor2D u v dt dx dy Sn
      (1 / 2 : ℝ) * u * dy *
        ((Sn (i, j) + dx / 2 * centralSlopeX2D dx Sn (i, j)) +
          (S1 (i, j) + dx / 2 * centralSlopeX2D dx S1 (i, j))) := by rfl

theorem mprkcFluxETY2D_def (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (i j : ℤ) :
    mprkcFluxETY2D u v dt dx dy Sn i j =
      let S1 := mprkcPredictor2D u v dt dx dy Sn
      (1 / 2 : ℝ) * v * dx *
        ((Sn (i, j) + dy / 2 * centralSlopeY2D dy Sn (i, j)) +
          (S1 (i, j) + dy / 2 * centralSlopeY2D dy S1 (i, j))) := by rfl

theorem mprkcStep2D_def (u v dt dx dy : ℝ) (Sn : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    mprkcStep2D u v dt dx dy Sn ij =
      Sn ij - (dt / (dx * dy)) *
        (mprkcFluxETX2D u v dt dx dy Sn ij.1 ij.2 -
          mprkcFluxETX2D u v dt dx dy Sn (ij.1 - 1) ij.2 +
          mprkcFluxETY2D u v dt dx dy Sn ij.1 ij.2 -
          mprkcFluxETY2D u v dt dx dy Sn ij.1 (ij.2 - 1)) := by rfl

theorem mprkcOneStepError2D_def (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    mprkcOneStepError2D u v dt dx dy Sn Snp1 ij =
      mprkcStep2D u v dt dx dy Sn ij - Snp1 ij := by rfl

theorem mprkcTrapFluxX2D_def (useTrapX : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) :
    mprkcTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 i j =
      if useTrapX (i, j) then cartTrapFluxX2D u dx dy Sn Snp1 i j
      else mprkcFluxETX2D u v dt dx dy Sn i j := by rfl

theorem mprkcTrapFluxY2D_def (useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) :
    mprkcTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 i j =
      if useTrapY (i, j) then cartTrapFluxY2D v dx dy Sn Snp1 i j
      else mprkcFluxETY2D u v dt dx dy Sn i j := by rfl

theorem mprkcTrapPhi2D_def (useTrapX useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    mprkcTrapPhi2D useTrapX useTrapY u v dt dx dy Sn Snp1 ij =
      Sn ij - (dt / (dx * dy)) *
        (mprkcTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 ij.1 ij.2 -
          mprkcTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 (ij.1 - 1) ij.2 +
          mprkcTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 ij.1 ij.2 -
          mprkcTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 ij.1 (ij.2 - 1)) := by rfl

theorem mprkcTrapOneStepError2D_def (useTrapX useTrapY : ℤ × ℤ → Bool) (u v dt dx dy : ℝ)
    (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    mprkcTrapOneStepError2D useTrapX useTrapY u v dt dx dy Sn Snp1 ij =
      mprkcTrapPhi2D useTrapX useTrapY u v dt dx dy Sn Snp1 ij - Snp1 ij := by rfl

/-- On the 2-cell shifted transition layer $i - j = k_0 - 3$, `mprkcTrapPhi2D` with
`mprkcRampMaskX2D k₀` and `mprkcRampMaskY2D k₀` combines implicit Trapezoidal fluxes on
$(i+1/2, j), (i, j-1/2)$ with explicit `ET` fluxes on $(i-1/2, j), (i, j+1/2)$. -/
theorem mprkcTrapPhi2D_ramp_transition (k₀ : ℤ) (u v dt dx dy : ℝ) (Sn Snp1 : ℤ × ℤ → ℝ)
    {i j : ℤ} (hij : i - j = k₀ - 3) :
    mprkcTrapPhi2D (mprkcRampMaskX2D k₀) (mprkcRampMaskY2D k₀) u v dt dx dy Sn Snp1 (i, j) =
      Sn (i, j) - (dt / (dx * dy)) *
        (cartTrapFluxX2D u dx dy Sn Snp1 i j -
          mprkcFluxETX2D u v dt dx dy Sn (i - 1) j +
          mprkcFluxETY2D u v dt dx dy Sn i j -
          cartTrapFluxY2D v dx dy Sn Snp1 i (j - 1)) := by
  have hx1 : mprkcRampMaskX2D k₀ (i, j) = true := by simp [mprkcRampMaskX2D]; omega
  have hx0 : mprkcRampMaskX2D k₀ (i - 1, j) = false := by simp [mprkcRampMaskX2D]; omega
  have hy1 : mprkcRampMaskY2D k₀ (i, j) = false := by simp [mprkcRampMaskY2D]; omega
  have hy0 : mprkcRampMaskY2D k₀ (i, j - 1) = true := by simp [mprkcRampMaskY2D]; omega
  simp [mprkcTrapPhi2D_def, mprkcTrapFluxX2D_def, mprkcTrapFluxY2D_def, hx1, hx0, hy1, hy0]

/-! ### 2. Exact Quadratic Flux Matching for 2D `MUSCLmod` and `MPRKC` -/

private theorem quadAvg2D_musclModFluxX {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (v dt c₀ cx cy cxx cxy cyy x₀ y₀ : ℝ) (i j : ℤ) :
    musclModFluxX2D u v dt dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0) i j =
      cartTrapFluxX2D u dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0)
        (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v dt) i j := by
  rw [cartTrapFluxX2D_of_nonneg hu, musclModFluxX2D_def, musclModEdgeStateX2D_def,
    musclEdgeStateX2D_def, musclNormalStateX2D_def, musclNormalStateY2D_def,
    musclNormalStateY2D_def]
  simp only [centralSlopeX2D_apply, centralSlopeY2D_apply, centralSecondDiffXX2D_apply,
    centralMixedDiffXY2D_apply, quadAvg2D_def]
  push_cast; field_simp; ring

private theorem quadAvg2D_musclModFluxY {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (u : ℝ) {v : ℝ} (hv : 0 ≤ v) (dt c₀ cx cy cxx cxy cyy x₀ y₀ : ℝ) (i j : ℤ) :
    musclModFluxY2D u v dt dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0) i j =
      cartTrapFluxY2D v dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0)
        (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v dt) i j := by
  rw [cartTrapFluxY2D_of_nonneg hv, musclModFluxY2D_def, musclModEdgeStateY2D_def,
    musclEdgeStateY2D_def, musclNormalStateY2D_def, musclNormalStateX2D_def,
    musclNormalStateX2D_def]
  simp only [centralSlopeX2D_apply, centralSlopeY2D_apply, centralSecondDiffYY2D_apply,
    centralMixedDiffXY2D_apply, quadAvg2D_def]
  push_cast; field_simp; ring

private theorem quadAvg2D_mprkcFluxETX {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (v dt c₀ cx cy cxx cxy cyy x₀ y₀ : ℝ) (i j : ℤ) :
    mprkcFluxETX2D u v dt dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0) i j =
      cartTrapFluxX2D u dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0)
        (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v dt) i j := by
  rw [mprkcFluxETX2D_def, cartTrapFluxX2D_of_nonneg hu]
  have hS1 : mprkcPredictor2D u v dt dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0) =
      quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v dt := by
    ext ⟨a, b⟩
    exact quadAvg2D_musclStep hdx hdy c₀ cx cy cxx cxy cyy x₀ y₀ u v dt a b
  rw [hS1]

private theorem quadAvg2D_mprkcFluxETY {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (u : ℝ) {v : ℝ} (hv : 0 ≤ v) (dt c₀ cx cy cxx cxy cyy x₀ y₀ : ℝ) (i j : ℤ) :
    mprkcFluxETY2D u v dt dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0) i j =
      cartTrapFluxY2D v dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0)
        (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v dt) i j := by
  rw [mprkcFluxETY2D_def, cartTrapFluxY2D_of_nonneg hv]
  have hS1 : mprkcPredictor2D u v dt dx dy (quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v 0) =
      quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v dt := by
    ext ⟨a, b⟩
    exact quadAvg2D_musclStep hdx hdy c₀ cx cy cxx cxy cyy x₀ y₀ u v dt a b
  rw [hS1]

/-- Exact quadratic flux matching for 2D `MUSCLmod` on $x$-edges (`paper.tex:1481-1484`):
on any bivariate quadratic traveling wave with $u \ge 0$, the `MUSCLmod` $x$-flux equals the
implicit Trapezoidal $x$-flux identically. -/
theorem musclModFluxX2D_quad_eq_cartTrapFluxX2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (v dt c₀ cx cy cxx cxy cyy x₀ y₀ : ℝ) (i j : ℤ) :
    let P := fun τ ij ↦ cellAvg2D dx dy
      (fun x y ↦ c₀ + cx * (x - u * τ - x₀) + cy * (y - v * τ - y₀) +
        (cxx * (x - u * τ - x₀) ^ 2 + 2 * cxy * (x - u * τ - x₀) * (y - v * τ - y₀) +
          cyy * (y - v * τ - y₀) ^ 2) / 2) ij
    musclModFluxX2D u v dt dx dy (P 0) i j = cartTrapFluxX2D u dx dy (P 0) (P dt) i j := by
  intro P
  have hP : ∀ τ, P τ = quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ := fun τ ↦
    funext fun p ↦ cellAvg2D_quadWave_eq_quadAvg2D hdx hdy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ p
  rw [hP 0, hP dt]
  exact quadAvg2D_musclModFluxX hdx hdy hu v dt c₀ cx cy cxx cxy cyy x₀ y₀ i j

/-- Exact quadratic flux matching for 2D `MUSCLmod` on $y$-edges: on any bivariate quadratic
traveling wave with $v \ge 0$, the `MUSCLmod` $y$-flux equals the implicit Trapezoidal $y$-flux
identically. -/
theorem musclModFluxY2D_quad_eq_cartTrapFluxY2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (u : ℝ) {v : ℝ} (hv : 0 ≤ v) (dt c₀ cx cy cxx cxy cyy x₀ y₀ : ℝ) (i j : ℤ) :
    let P := fun τ ij ↦ cellAvg2D dx dy
      (fun x y ↦ c₀ + cx * (x - u * τ - x₀) + cy * (y - v * τ - y₀) +
        (cxx * (x - u * τ - x₀) ^ 2 + 2 * cxy * (x - u * τ - x₀) * (y - v * τ - y₀) +
          cyy * (y - v * τ - y₀) ^ 2) / 2) ij
    musclModFluxY2D u v dt dx dy (P 0) i j = cartTrapFluxY2D v dx dy (P 0) (P dt) i j := by
  intro P
  have hP : ∀ τ, P τ = quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ := fun τ ↦
    funext fun p ↦ cellAvg2D_quadWave_eq_quadAvg2D hdx hdy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ p
  rw [hP 0, hP dt]
  exact quadAvg2D_musclModFluxY hdx hdy u hv dt c₀ cx cy cxx cxy cyy x₀ y₀ i j

/-- Exact quadratic flux matching for 2D `MPRKC` on $x$-edges (`paper.tex:1495-1510`):
on any bivariate quadratic traveling wave with $u \ge 0$, the explicit trapezoidal flux $F^{ET}$
equals the implicit Trapezoidal $x$-flux identically. -/
theorem mprkcFluxETX2D_quad_eq_cartTrapFluxX2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (v dt c₀ cx cy cxx cxy cyy x₀ y₀ : ℝ) (i j : ℤ) :
    let P := fun τ ij ↦ cellAvg2D dx dy
      (fun x y ↦ c₀ + cx * (x - u * τ - x₀) + cy * (y - v * τ - y₀) +
        (cxx * (x - u * τ - x₀) ^ 2 + 2 * cxy * (x - u * τ - x₀) * (y - v * τ - y₀) +
          cyy * (y - v * τ - y₀) ^ 2) / 2) ij
    mprkcFluxETX2D u v dt dx dy (P 0) i j = cartTrapFluxX2D u dx dy (P 0) (P dt) i j := by
  intro P
  have hP : ∀ τ, P τ = quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ := fun τ ↦
    funext fun p ↦ cellAvg2D_quadWave_eq_quadAvg2D hdx hdy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ p
  rw [hP 0, hP dt]
  exact quadAvg2D_mprkcFluxETX hdx hdy hu v dt c₀ cx cy cxx cxy cyy x₀ y₀ i j

/-- Exact quadratic flux matching for 2D `MPRKC` on $y$-edges (`paper.tex:1495-1510`):
on any bivariate quadratic traveling wave with $v \ge 0$, the explicit trapezoidal flux $G^{ET}$
equals the implicit Trapezoidal $y$-flux identically. -/
theorem mprkcFluxETY2D_quad_eq_cartTrapFluxY2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (u : ℝ) {v : ℝ} (hv : 0 ≤ v) (dt c₀ cx cy cxx cxy cyy x₀ y₀ : ℝ) (i j : ℤ) :
    let P := fun τ ij ↦ cellAvg2D dx dy
      (fun x y ↦ c₀ + cx * (x - u * τ - x₀) + cy * (y - v * τ - y₀) +
        (cxx * (x - u * τ - x₀) ^ 2 + 2 * cxy * (x - u * τ - x₀) * (y - v * τ - y₀) +
          cyy * (y - v * τ - y₀) ^ 2) / 2) ij
    mprkcFluxETY2D u v dt dx dy (P 0) i j = cartTrapFluxY2D v dx dy (P 0) (P dt) i j := by
  intro P
  have hP : ∀ τ, P τ = quadAvg2D dx dy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ := fun τ ↦
    funext fun p ↦ cellAvg2D_quadWave_eq_quadAvg2D hdx hdy c₀ cx cy cxx cxy cyy x₀ y₀ u v τ p
  rw [hP 0, hP dt]
  exact quadAvg2D_mprkcFluxETY hdx hdy u hv dt c₀ cx cy cxx cxy cyy x₀ y₀ i j

/-! ### 3. Linearity, Stencil Stability, and Uniform $O(h^3)$ Error Bounds -/

private theorem musclModFluxX2D_add (u v dt dx dy : ℝ) (A B : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclModFluxX2D u v dt dx dy (fun q ↦ A q + B q) i j =
      musclModFluxX2D u v dt dx dy A i j + musclModFluxX2D u v dt dx dy B i j := by
  simp only [musclModFluxX2D_def, musclModEdgeStateX2D_def, musclEdgeStateX2D_def,
    musclNormalStateX2D_def, musclNormalStateY2D_def, centralSlopeX2D_apply,
    centralSlopeY2D_apply, centralSecondDiffXX2D_apply, centralMixedDiffXY2D_apply]; ring

private theorem musclModFluxY2D_add (u v dt dx dy : ℝ) (A B : ℤ × ℤ → ℝ) (i j : ℤ) :
    musclModFluxY2D u v dt dx dy (fun q ↦ A q + B q) i j =
      musclModFluxY2D u v dt dx dy A i j + musclModFluxY2D u v dt dx dy B i j := by
  simp only [musclModFluxY2D_def, musclModEdgeStateY2D_def, musclEdgeStateY2D_def,
    musclNormalStateX2D_def, musclNormalStateY2D_def, centralSlopeX2D_apply,
    centralSlopeY2D_apply, centralSecondDiffYY2D_apply, centralMixedDiffXY2D_apply]; ring

private theorem mprkcFluxETX2D_add (u v dt dx dy : ℝ) (A B : ℤ × ℤ → ℝ) (i j : ℤ) :
    mprkcFluxETX2D u v dt dx dy (fun q ↦ A q + B q) i j =
      mprkcFluxETX2D u v dt dx dy A i j + mprkcFluxETX2D u v dt dx dy B i j := by
  have hS1 : mprkcPredictor2D u v dt dx dy (fun q ↦ A q + B q) =
      fun q ↦ mprkcPredictor2D u v dt dx dy A q + mprkcPredictor2D u v dt dx dy B q := by
    ext q; exact musclStep2D_add u v dt dx dy A B q
  simp only [mprkcFluxETX2D_def, hS1, centralSlopeX2D_add]; ring

private theorem mprkcFluxETY2D_add (u v dt dx dy : ℝ) (A B : ℤ × ℤ → ℝ) (i j : ℤ) :
    mprkcFluxETY2D u v dt dx dy (fun q ↦ A q + B q) i j =
      mprkcFluxETY2D u v dt dx dy A i j + mprkcFluxETY2D u v dt dx dy B i j := by
  have hS1 : mprkcPredictor2D u v dt dx dy (fun q ↦ A q + B q) =
      fun q ↦ mprkcPredictor2D u v dt dx dy A q + mprkcPredictor2D u v dt dx dy B q := by
    ext q; exact musclStep2D_add u v dt dx dy A B q
  simp only [mprkcFluxETY2D_def, hS1, centralSlopeY2D_add]; ring

private theorem abs_secondDiff_num_le {a b c B : ℝ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) : |a - 2 * b + c| ≤ 4 * B := by
  have h1 := abs_add_le (a - 2 * b) c
  have h2 := abs_sub a (2 * b)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  linarith

private theorem abs_mixedDiff_num_le {a b c d B : ℝ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) :
    |a - b - c + d| ≤ 4 * B := by
  have h1 := abs_add_le (a - b - c) d
  have h2 := abs_sub (a - b) c
  have h3 := abs_sub a b
  linarith

private theorem abs_musclMod_comb_le {l1 l2 lam B m d2 dxy : ℝ}
    (hl10 : 0 ≤ l1) (hl20 : 0 ≤ l2) (hl1 : l1 ≤ lam) (hl2 : l2 ≤ lam) (hB : 0 ≤ B)
    (hm : |m| ≤ (1 + lam) * (3 / 2 + lam / 2) * B)
    (hd2 : |d2| ≤ 4 * B) (hdxy : |dxy| ≤ 4 * B) :
    |m + ((l1 ^ 2 - l1) / 4) * d2 + ((2 * l1 * l2 - l2) / 16) * dxy| ≤
      (3 / 2 + 4 * lam + 5 / 2 * lam ^ 2) * B := by
  have hlam0 : 0 ≤ lam := le_trans hl10 hl1
  have hl12 : |l1 ^ 2 - l1| ≤ lam ^ 2 + lam := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hl12' : |2 * l1 * l2 - l2| ≤ 2 * lam ^ 2 + lam := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have ht1 : |((l1 ^ 2 - l1) / 4) * d2| ≤ (lam ^ 2 + lam) * B := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hstep := mul_le_mul (by linarith : |l1 ^ 2 - l1| / 4 ≤ (lam ^ 2 + lam) / 4) hd2
      (abs_nonneg _) (by positivity)
    linarith
  have ht2 : |((2 * l1 * l2 - l2) / 16) * dxy| ≤ (lam ^ 2 + lam) * B := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hstep := mul_le_mul (by nlinarith : |2 * l1 * l2 - l2| / 16 ≤ (2 * lam ^ 2 + lam) / 16)
      hdxy (abs_nonneg _) (by positivity)
    nlinarith
  have htri1 := abs_add_le (m + ((l1 ^ 2 - l1) / 4) * d2) (((2 * l1 * l2 - l2) / 16) * dxy)
  have htri2 := abs_add_le m (((l1 ^ 2 - l1) / 4) * d2)
  nlinarith

private theorem abs_musclModEdgeStateX2D_le {u v dt dx dy lam B : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hlamX0 : 0 ≤ u * dt / dx) (hlamY0 : 0 ≤ v * dt / dy)
    (hlamX : u * dt / dx ≤ lam) (hlamY : v * dt / dy ≤ lam) (hB : 0 ≤ B)
    {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (hE : ∀ a b : ℤ, |a - i| ≤ 1 → |b - j| ≤ 2 → |E (a, b)| ≤ B) :
    |musclModEdgeStateX2D u v dt dx dy E i j| ≤
      (3 / 2 + 4 * lam + 5 / 2 * lam ^ 2) * B := by
  have hdx0 : dx ≠ 0 := ne_of_gt hdx
  have hdy0 : dy ≠ 0 := ne_of_gt hdy
  let lx := u * dt / dx
  let ly := v * dt / dy
  have hrew : musclModEdgeStateX2D u v dt dx dy E i j =
      musclEdgeStateX2D u v dt dx dy E i j +
        ((lx ^ 2 - lx) / 4) * (E (i + 1, j) - 2 * E (i, j) + E (i - 1, j)) +
        ((2 * lx * ly - ly) / 16) *
          (E (i + 1, j + 1) - E (i + 1, j - 1) - E (i - 1, j + 1) + E (i - 1, j - 1)) := by
    rw [musclModEdgeStateX2D_def, centralSecondDiffXX2D_apply, centralMixedDiffXY2D_apply]
    dsimp only [lx, ly]; field_simp; ring
  rw [hrew]
  exact abs_musclMod_comb_le hlamX0 hlamY0 hlamX hlamY hB
    (abs_musclEdgeStateX2D_le hdx hdy hlamX0 hlamY0 hlamX hlamY hE)
    (abs_secondDiff_num_le
      (hE (i + 1) j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
      (hE i j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
      (hE (i - 1) j (by rw [abs_le]; omega) (by rw [abs_le]; omega)))
    (abs_mixedDiff_num_le
      (hE (i + 1) (j + 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
      (hE (i + 1) (j - 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
      (hE (i - 1) (j + 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
      (hE (i - 1) (j - 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega)))

private theorem abs_musclModEdgeStateY2D_le {u v dt dx dy lam B : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hlamX0 : 0 ≤ u * dt / dx) (hlamY0 : 0 ≤ v * dt / dy)
    (hlamX : u * dt / dx ≤ lam) (hlamY : v * dt / dy ≤ lam) (hB : 0 ≤ B)
    {E : ℤ × ℤ → ℝ} {i j : ℤ}
    (hE : ∀ a b : ℤ, |a - i| ≤ 2 → |b - j| ≤ 1 → |E (a, b)| ≤ B) :
    |musclModEdgeStateY2D u v dt dx dy E i j| ≤
      (3 / 2 + 4 * lam + 5 / 2 * lam ^ 2) * B := by
  have hdx0 : dx ≠ 0 := ne_of_gt hdx
  have hdy0 : dy ≠ 0 := ne_of_gt hdy
  let lx := u * dt / dx
  let ly := v * dt / dy
  have hrew : musclModEdgeStateY2D u v dt dx dy E i j =
      musclEdgeStateY2D u v dt dx dy E i j +
        ((ly ^ 2 - ly) / 4) * (E (i, j + 1) - 2 * E (i, j) + E (i, j - 1)) +
        ((2 * ly * lx - lx) / 16) *
          (E (i + 1, j + 1) - E (i + 1, j - 1) - E (i - 1, j + 1) + E (i - 1, j - 1)) := by
    rw [musclModEdgeStateY2D_def, centralSecondDiffYY2D_apply, centralMixedDiffXY2D_apply]
    dsimp only [lx, ly]; field_simp; ring
  rw [hrew]
  exact abs_musclMod_comb_le hlamY0 hlamX0 hlamY hlamX hB
    (abs_musclEdgeStateY2D_le hdx hdy hlamX0 hlamY0 hlamX hlamY hE)
    (abs_secondDiff_num_le
      (hE i (j + 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
      (hE i j (by rw [abs_le]; omega) (by rw [abs_le]; omega))
      (hE i (j - 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega)))
    (abs_mixedDiff_num_le
      (hE (i + 1) (j + 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
      (hE (i + 1) (j - 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
      (hE (i - 1) (j + 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
      (hE (i - 1) (j - 1) (by rw [abs_le]; omega) (by rw [abs_le]; omega)))

private theorem abs_mprkcFluxETX2D_le {u v dt dx dy KS1 B : ℝ}
    (hu : 0 < u) (hdx : 0 < dx) (hdy : 0 < dy)
    {E : ℤ × ℤ → ℝ} {a j : ℤ}
    (hE : ∀ p : ℤ, |p - a| ≤ 1 → |E (p, j)| ≤ B)
    (hS1 : ∀ p : ℤ, |p - a| ≤ 1 → |mprkcPredictor2D u v dt dx dy E (p, j)| ≤ KS1 * B) :
    |mprkcFluxETX2D u v dt dx dy E a j| ≤ u * dy * (3 / 4 * (1 + KS1) * B) := by
  rw [mprkcFluxETX2D_def, abs_mul]
  have hpref : |(1 / 2 : ℝ) * u * dy| = (1 / 2) * (u * dy) := by
    rw [abs_of_nonneg (by positivity)]; ring
  rw [hpref]
  let S1 := mprkcPredictor2D u v dt dx dy E
  have hn := abs_add_half_dx_slopeX_le (ne_of_gt hdx)
    (hE a (by rw [abs_le]; omega)) (hE (a + 1) (by rw [abs_le]; omega))
    (hE (a - 1) (by rw [abs_le]; omega))
  have h1 := abs_add_half_dx_slopeX_le (ne_of_gt hdx)
    (hS1 a (by rw [abs_le]; omega)) (hS1 (a + 1) (by rw [abs_le]; omega))
    (hS1 (a - 1) (by rw [abs_le]; omega))
  have hsum := abs_add_le (E (a, j) + dx / 2 * centralSlopeX2D dx E (a, j))
    (S1 (a, j) + dx / 2 * centralSlopeX2D dx S1 (a, j))
  have htot : |(E (a, j) + dx / 2 * centralSlopeX2D dx E (a, j)) +
      (S1 (a, j) + dx / 2 * centralSlopeX2D dx S1 (a, j))| ≤ 2 * (3 / 4 * (1 + KS1) * B) := by
    linarith
  nlinarith [mul_pos hu hdy]

private theorem abs_mprkcFluxETY2D_le {u v dt dx dy KS1 B : ℝ}
    (hv : 0 < v) (hdx : 0 < dx) (hdy : 0 < dy)
    {E : ℤ × ℤ → ℝ} {i b : ℤ}
    (hE : ∀ q : ℤ, |q - b| ≤ 1 → |E (i, q)| ≤ B)
    (hS1 : ∀ q : ℤ, |q - b| ≤ 1 → |mprkcPredictor2D u v dt dx dy E (i, q)| ≤ KS1 * B) :
    |mprkcFluxETY2D u v dt dx dy E i b| ≤ v * dx * (3 / 4 * (1 + KS1) * B) := by
  rw [mprkcFluxETY2D_def, abs_mul]
  have hpref : |(1 / 2 : ℝ) * v * dx| = (1 / 2) * (v * dx) := by
    rw [abs_of_nonneg (by positivity)]; ring
  rw [hpref]
  let S1 := mprkcPredictor2D u v dt dx dy E
  have hn := abs_add_half_dy_slopeY_le (ne_of_gt hdy)
    (hE b (by rw [abs_le]; omega)) (hE (b + 1) (by rw [abs_le]; omega))
    (hE (b - 1) (by rw [abs_le]; omega))
  have h1 := abs_add_half_dy_slopeY_le (ne_of_gt hdy)
    (hS1 b (by rw [abs_le]; omega)) (hS1 (b + 1) (by rw [abs_le]; omega))
    (hS1 (b - 1) (by rw [abs_le]; omega))
  have hsum := abs_add_le (E (i, b) + dy / 2 * centralSlopeY2D dy E (i, b))
    (S1 (i, b) + dy / 2 * centralSlopeY2D dy S1 (i, b))
  have htot : |(E (i, b) + dy / 2 * centralSlopeY2D dy E (i, b)) +
      (S1 (i, b) + dy / 2 * centralSlopeY2D dy S1 (i, b))| ≤ 2 * (3 / 4 * (1 + KS1) * B) := by
    linarith
  nlinarith [mul_pos hv hdx]

/-- Uniform $O(h^3)$ one-step truncation error for mixed 2D `MUSCLmod-Trap` under ANY Cartesian
implicit-face switching mask (`paper.tex:1477-1488`). -/
theorem abs_musclModTrapOneStepError2D_le (useTrapX useTrapY : ℤ × ℤ → Bool)
    {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    {u v dt dx dy M₃ : ℝ} (hu : 0 < u) (hv : 0 < v) (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃) (t₀ : ℝ) (i j : ℤ) :
    let Sn := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀)
    let Snp1 := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt))
    let lam := max (u * dt / dx) (v * dt / dy)
    let h := max dx dy
    let K := 3 / 2 + 4 * lam + 5 / 2 * lam ^ 2
    |musclModTrapOneStepError2D useTrapX useTrapY u v dt dx dy Sn Snp1 (i, j)| ≤
      (2 + 4 * lam * K) * (5 / 2 + lam) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro Sn Snp1 lam h K
  let Pn := quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) 0
  let Pnp1 := quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) dt
  let En : ℤ × ℤ → ℝ := fun q ↦ Sn q - Pn q
  let Enp1 : ℤ × ℤ → ℝ := fun q ↦ Snp1 q - Pnp1 q
  have hlamX0 : 0 ≤ u * dt / dx := by positivity
  have hlamY0 : 0 ≤ v * dt / dy := by positivity
  have hlamX : u * dt / dx ≤ lam := le_max_left _ _
  have hlamY : v * dt / dy ≤ lam := le_max_right _ _
  have hlam0 : 0 ≤ lam := le_trans hlamX0 hlamX
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h32K : (3 / 2 : ℝ) ≤ K := by dsimp [K]; nlinarith
  refine abs_conservativeTaylorError2D_le hs₀ hu hv hdx hdy hdt hM₃ t₀ i j hK
    (r := 2) (by norm_num : ((2 : ℕ) : ℝ) + 1 / 2 = 5 / 2)
    (fR := musclModTrapFluxX2D useTrapX u v dt dx dy En Enp1 i j)
    (fL := musclModTrapFluxX2D useTrapX u v dt dx dy En Enp1 (i - 1) j)
    (gT := musclModTrapFluxY2D useTrapY u v dt dx dy En Enp1 i j)
    (gB := musclModTrapFluxY2D useTrapY u v dt dx dy En Enp1 i (j - 1)) ?_ ?_
  · have hSn : Sn = fun q ↦ Pn q + En q := by ext q; simp [En]
    have hSnp1 : Snp1 = fun q ↦ Pnp1 q + Enp1 q := by ext q; simp [Enp1]
    have hFX_add : ∀ a b, musclModTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 a b =
        cartTrapFluxX2D u dx dy Pn Pnp1 a b +
          musclModTrapFluxX2D useTrapX u v dt dx dy En Enp1 a b := fun a b ↦ by
      rw [musclModTrapFluxX2D_def, musclModTrapFluxX2D_def]
      cases useTrapX (a, b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hSn, musclModFluxX2D_add]
        dsimp only [Pn, Pnp1]; rw [quadTaylorAvg2D_def, quadTaylorAvg2D_def,
          quadAvg2D_musclModFluxX (ne_of_gt hdx) (ne_of_gt hdy) (le_of_lt hu)]
      · simp only [↓reduceIte]; rw [hSn, hSnp1, cartTrapFluxX2D_add (le_of_lt hu)]
    have hFY_add : ∀ a b, musclModTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 a b =
        cartTrapFluxY2D v dx dy Pn Pnp1 a b +
          musclModTrapFluxY2D useTrapY u v dt dx dy En Enp1 a b := fun a b ↦ by
      rw [musclModTrapFluxY2D_def, musclModTrapFluxY2D_def]
      cases useTrapY (a, b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hSn, musclModFluxY2D_add]
        dsimp only [Pn, Pnp1]; rw [quadTaylorAvg2D_def, quadTaylorAvg2D_def,
          quadAvg2D_musclModFluxY (ne_of_gt hdx) (ne_of_gt hdy) u (le_of_lt hv)]
      · simp only [↓reduceIte]; rw [hSn, hSnp1, cartTrapFluxY2D_add (le_of_lt hv)]
    have hq : cartTrapOneStepError2D u v dt dx dy Pn Pnp1 (i, j) = 0 := by
      dsimp only [Pn, Pnp1]; rw [quadTaylorAvg2D_def, quadTaylorAvg2D_def]
      exact quadAvg2D_cartTrapError (ne_of_gt hdx) (ne_of_gt hdy) (le_of_lt hu) (le_of_lt hv)
        _ _ _ _ _ _ _ _ dt i j
    rw [cartTrapOneStepError2D_eq] at hq
    rw [musclModTrapOneStepError2D_def, musclModTrapPhi2D_def, hFX_add, hFX_add, hFY_add, hFY_add]
    dsimp only [En, Enp1, Pn, Pnp1, Sn, Snp1] at hq ⊢; linarith
  · intro hB hEn hEnp1
    have hfx : ∀ a : ℤ, a = i ∨ a = i - 1 →
        |musclModTrapFluxX2D useTrapX u v dt dx dy En Enp1 a j| ≤ u * dy * (K * _) := fun a ha ↦ by
      rw [musclModTrapFluxX2D_def]
      cases useTrapX (a, j)
      · simp only [Bool.false_eq_true, ↓reduceIte, musclModFluxX2D_def, abs_mul,
          abs_of_pos (mul_pos hu hdy)]
        have hb := abs_musclModEdgeStateX2D_le hdx hdy hlamX0 hlamY0 hlamX hlamY hB (E := En)
          (i := a) (j := j) fun p q hp hq ↦
            hEn p q (by simp only [abs_le] at hp ⊢; omega) (by simp only [abs_le] at hq ⊢; omega)
        exact mul_le_mul_of_nonneg_left (by simpa [K] using hb) (le_of_lt (mul_pos hu hdy))
      · simp only [↓reduceIte]
        have hb := abs_cartTrapFluxX2D_le (le_of_lt hu) hdx hdy (En := En) (Enp1 := Enp1)
          (i := a) (j := j)
          (fun p hp ↦ hEn p j (by simp only [abs_le] at hp ⊢; omega) (by rw [abs_le]; omega))
          (fun p hp ↦ hEnp1 p j (by simp only [abs_le] at hp ⊢; omega) (by rw [abs_le]; omega))
        exact le_trans hb (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h32K hB)
          (le_of_lt (mul_pos hu hdy)))
    have hfy : ∀ b : ℤ, b = j ∨ b = j - 1 →
        |musclModTrapFluxY2D useTrapY u v dt dx dy En Enp1 i b| ≤ v * dx * (K * _) := fun b hb ↦ by
      rw [musclModTrapFluxY2D_def]
      cases useTrapY (i, b)
      · simp only [Bool.false_eq_true, ↓reduceIte, musclModFluxY2D_def, abs_mul,
          abs_of_pos (mul_pos hv hdx)]
        have hb := abs_musclModEdgeStateY2D_le hdx hdy hlamX0 hlamY0 hlamX hlamY hB (E := En)
          (i := i) (j := b) fun p q hp hq ↦
            hEn p q (by simp only [abs_le] at hp ⊢; omega) (by simp only [abs_le] at hq ⊢; omega)
        exact mul_le_mul_of_nonneg_left (by simpa [K] using hb) (le_of_lt (mul_pos hv hdx))
      · simp only [↓reduceIte]
        have hb := abs_cartTrapFluxY2D_le (le_of_lt hv) hdx hdy (En := En) (Enp1 := Enp1)
          (i := i) (j := b)
          (fun q hq ↦ hEn i q (by rw [abs_le]; omega) (by simp only [abs_le] at hq ⊢; omega))
          (fun q hq ↦ hEnp1 i q (by rw [abs_le]; omega) (by simp only [abs_le] at hq ⊢; omega))
        exact le_trans hb (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h32K hB)
          (le_of_lt (mul_pos hv hdx)))
    exact ⟨hfx i (Or.inl rfl), hfx (i - 1) (Or.inr rfl),
      hfy j (Or.inl rfl), hfy (j - 1) (Or.inr rfl)⟩

/-- Uniform $O(h^3)$ one-step truncation error for fully explicit 2D `MUSCLmod`
(`paper.tex:1487`). -/
theorem abs_musclModOneStepError2D_le {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    {u v dt dx dy M₃ : ℝ} (hu : 0 < u) (hv : 0 < v) (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃) (t₀ : ℝ) (i j : ℤ) :
    let Sn := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀)
    let Snp1 := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt))
    let lam := max (u * dt / dx) (v * dt / dy)
    let h := max dx dy
    let K := 3 / 2 + 4 * lam + 5 / 2 * lam ^ 2
    |musclModOneStepError2D u v dt dx dy Sn Snp1 (i, j)| ≤
      (2 + 4 * lam * K) * (5 / 2 + lam) ^ 3 / 6 * M₃ * h ^ 3 := by
  simpa [musclModOneStepError2D_def, musclModStep2D_def, musclModTrapOneStepError2D_def,
    musclModTrapPhi2D_def, musclModTrapFluxX2D_def, musclModTrapFluxY2D_def] using
    abs_musclModTrapOneStepError2D_le (fun _ ↦ false) (fun _ ↦ false) hs₀ hu hv hdx hdy hdt
      hM₃ t₀ i j

/-- Uniform $O(h^3)$ one-step truncation error for mixed 2D `MPRKC-Trap` under ANY Cartesian
implicit-face switching mask (`paper.tex:1514-1528`). -/
theorem abs_mprkcTrapOneStepError2D_le (useTrapX useTrapY : ℤ × ℤ → Bool)
    {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    {u v dt dx dy M₃ : ℝ} (hu : 0 < u) (hv : 0 < v) (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃) (t₀ : ℝ) (i j : ℤ) :
    let Sn := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀)
    let Snp1 := cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt))
    let lam := max (u * dt / dx) (v * dt / dy)
    let h := max dx dy
    let KS1 := 1 + 4 * lam * ((1 + lam) * (3 / 2 + lam / 2))
    let K := 3 / 4 * (1 + KS1)
    |mprkcTrapOneStepError2D useTrapX useTrapY u v dt dx dy Sn Snp1 (i, j)| ≤
      (2 + 4 * lam * K) * (9 / 2 + lam) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro Sn Snp1 lam h KS1 K
  let Pn := quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) 0
  let Pnp1 := quadTaylorAvg2D s₀ dx dy u v ((i : ℝ) * dx) ((j : ℝ) * dy) dt
  let En : ℤ × ℤ → ℝ := fun q ↦ Sn q - Pn q
  let Enp1 : ℤ × ℤ → ℝ := fun q ↦ Snp1 q - Pnp1 q
  have hlamX : u * dt / dx ≤ lam := le_max_left _ _
  have hlamY : v * dt / dy ≤ lam := le_max_right _ _
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hlamX
  have hKS1_ge : 1 ≤ KS1 := by
    dsimp [KS1]
    nlinarith [mul_nonneg hlam0 (by positivity : 0 ≤ (1 + lam) * (3 / 2 + lam / 2))]
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have h32K : (3 / 2 : ℝ) ≤ K := by dsimp [K]; linarith
  refine abs_conservativeTaylorError2D_le hs₀ hu hv hdx hdy hdt hM₃ t₀ i j hK
    (r := 4) (by norm_num : ((4 : ℕ) : ℝ) + 1 / 2 = 9 / 2)
    (fR := mprkcTrapFluxX2D useTrapX u v dt dx dy En Enp1 i j)
    (fL := mprkcTrapFluxX2D useTrapX u v dt dx dy En Enp1 (i - 1) j)
    (gT := mprkcTrapFluxY2D useTrapY u v dt dx dy En Enp1 i j)
    (gB := mprkcTrapFluxY2D useTrapY u v dt dx dy En Enp1 i (j - 1)) ?_ ?_
  · have hSn : Sn = fun q ↦ Pn q + En q := by ext q; simp [En]
    have hSnp1 : Snp1 = fun q ↦ Pnp1 q + Enp1 q := by ext q; simp [Enp1]
    have hFX_add : ∀ a b, mprkcTrapFluxX2D useTrapX u v dt dx dy Sn Snp1 a b =
        cartTrapFluxX2D u dx dy Pn Pnp1 a b +
          mprkcTrapFluxX2D useTrapX u v dt dx dy En Enp1 a b := fun a b ↦ by
      rw [mprkcTrapFluxX2D_def, mprkcTrapFluxX2D_def]
      cases useTrapX (a, b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hSn, mprkcFluxETX2D_add]
        dsimp only [Pn, Pnp1]; rw [quadTaylorAvg2D_def, quadTaylorAvg2D_def,
          quadAvg2D_mprkcFluxETX (ne_of_gt hdx) (ne_of_gt hdy) (le_of_lt hu)]
      · simp only [↓reduceIte]; rw [hSn, hSnp1, cartTrapFluxX2D_add (le_of_lt hu)]
    have hFY_add : ∀ a b, mprkcTrapFluxY2D useTrapY u v dt dx dy Sn Snp1 a b =
        cartTrapFluxY2D v dx dy Pn Pnp1 a b +
          mprkcTrapFluxY2D useTrapY u v dt dx dy En Enp1 a b := fun a b ↦ by
      rw [mprkcTrapFluxY2D_def, mprkcTrapFluxY2D_def]
      cases useTrapY (a, b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hSn, mprkcFluxETY2D_add]
        dsimp only [Pn, Pnp1]; rw [quadTaylorAvg2D_def, quadTaylorAvg2D_def,
          quadAvg2D_mprkcFluxETY (ne_of_gt hdx) (ne_of_gt hdy) u (le_of_lt hv)]
      · simp only [↓reduceIte]; rw [hSn, hSnp1, cartTrapFluxY2D_add (le_of_lt hv)]
    have hq : cartTrapOneStepError2D u v dt dx dy Pn Pnp1 (i, j) = 0 := by
      dsimp only [Pn, Pnp1]; rw [quadTaylorAvg2D_def, quadTaylorAvg2D_def]
      exact quadAvg2D_cartTrapError (ne_of_gt hdx) (ne_of_gt hdy) (le_of_lt hu) (le_of_lt hv)
        _ _ _ _ _ _ _ _ dt i j
    rw [cartTrapOneStepError2D_eq] at hq
    rw [mprkcTrapOneStepError2D_def, mprkcTrapPhi2D_def, hFX_add, hFX_add, hFY_add, hFY_add]
    dsimp only [En, Enp1, Pn, Pnp1, Sn, Snp1] at hq ⊢; linarith
  · intro hB hEn hEnp1
    have hS1 : ∀ a b : ℤ, |a - i| ≤ 2 → |b - j| ≤ 2 →
        |mprkcPredictor2D u v dt dx dy En (a, b)| ≤ KS1 * _ := fun a b ha hb ↦ by
      rw [mprkcPredictor2D_def]
      exact abs_musclStep2D_le hu hv hdx hdy hdt hlamX hlamY hB
        fun p q hp hq ↦
          hEn p q (by simp only [abs_le] at ha hp ⊢; omega)
            (by simp only [abs_le] at hb hq ⊢; omega)
    have hfx : ∀ a : ℤ, a = i ∨ a = i - 1 →
        |mprkcTrapFluxX2D useTrapX u v dt dx dy En Enp1 a j| ≤ u * dy * (K * _) := fun a ha ↦ by
      rw [mprkcTrapFluxX2D_def]
      cases useTrapX (a, j)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact abs_mprkcFluxETX2D_le hu hdx hdy
          (fun p hp ↦ hEn p j (by simp only [abs_le] at hp ⊢; omega) (by rw [abs_le]; omega))
          (fun p hp ↦ hS1 p j (by simp only [abs_le] at hp ⊢; omega) (by rw [abs_le]; omega))
      · simp only [↓reduceIte]
        have hb := abs_cartTrapFluxX2D_le (le_of_lt hu) hdx hdy (En := En) (Enp1 := Enp1)
          (i := a) (j := j)
          (fun p hp ↦ hEn p j (by simp only [abs_le] at hp ⊢; omega) (by rw [abs_le]; omega))
          (fun p hp ↦ hEnp1 p j (by simp only [abs_le] at hp ⊢; omega) (by rw [abs_le]; omega))
        exact le_trans hb (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h32K hB)
          (le_of_lt (mul_pos hu hdy)))
    have hfy : ∀ b : ℤ, b = j ∨ b = j - 1 →
        |mprkcTrapFluxY2D useTrapY u v dt dx dy En Enp1 i b| ≤ v * dx * (K * _) := fun b hb ↦ by
      rw [mprkcTrapFluxY2D_def]
      cases useTrapY (i, b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact abs_mprkcFluxETY2D_le hv hdx hdy
          (fun q hq ↦ hEn i q (by rw [abs_le]; omega) (by simp only [abs_le] at hq ⊢; omega))
          (fun q hq ↦ hS1 i q (by rw [abs_le]; omega) (by simp only [abs_le] at hq ⊢; omega))
      · simp only [↓reduceIte]
        have hb := abs_cartTrapFluxY2D_le (le_of_lt hv) hdx hdy (En := En) (Enp1 := Enp1)
          (i := i) (j := b)
          (fun q hq ↦ hEn i q (by rw [abs_le]; omega) (by simp only [abs_le] at hq ⊢; omega))
          (fun q hq ↦ hEnp1 i q (by rw [abs_le]; omega) (by simp only [abs_le] at hq ⊢; omega))
        exact le_trans hb (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h32K hB)
          (le_of_lt (mul_pos hv hdx)))
    exact ⟨hfx i (Or.inl rfl), hfx (i - 1) (Or.inr rfl),
      hfy j (Or.inl rfl), hfy (j - 1) (Or.inr rfl)⟩

/-- Uniform $O(h^3)$ one-step truncation error for fully explicit 2D `MPRKC`
(`paper.tex:1492-1497`). -/
theorem abs_mprkcOneStepError2D_le {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    {u v dt dx dy M₃ : ℝ} (hu : 0 < u) (hv : 0 < v) (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃) (t₀ : ℝ) (i j : ℤ) :
    let lam := max (u * dt / dx) (v * dt / dy)
    let K := 3 / 4 * (1 + (1 + 4 * lam * ((1 + lam) * (3 / 2 + lam / 2))))
    |mprkcOneStepError2D u v dt dx dy
        (cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀))
        (cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt))) (i, j)| ≤
      (2 + 4 * lam * K) * (9 / 2 + lam) ^ 3 / 6 * M₃ * (max dx dy) ^ 3 := by
  simpa [mprkcOneStepError2D_def, mprkcStep2D_def, mprkcTrapOneStepError2D_def,
    mprkcTrapPhi2D_def, mprkcTrapFluxX2D_def, mprkcTrapFluxY2D_def] using
    abs_mprkcTrapOneStepError2D_le (fun _ ↦ false) (fun _ ↦ false) hs₀ hu hv hdx hdy hdt hM₃
      t₀ i j

/-- Uniform $O(h^3)$ one-step truncation error for 2D `MPRKC-Trap` on the 2-cell shifted
45-degree ramp mesh (`paper.tex:1517-1528`). -/
theorem abs_mprkcTrapOneStepError2D_ramp_le (k₀ : ℤ)
    {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀))
    {u v dt dx dy M₃ : ℝ} (hu : 0 < u) (hv : 0 < v) (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃) (t₀ : ℝ) (i j : ℤ) :
    let lam := max (u * dt / dx) (v * dt / dy)
    let K := 3 / 4 * (1 + (1 + 4 * lam * ((1 + lam) * (3 / 2 + lam / 2))))
    |mprkcTrapOneStepError2D (mprkcRampMaskX2D k₀) (mprkcRampMaskY2D k₀) u v dt dx dy
        (cellAvg2D dx dy (advectionSol2D u v t₀ s₀ t₀))
        (cellAvg2D dx dy (advectionSol2D u v t₀ s₀ (t₀ + dt))) (i, j)| ≤
      (2 + 4 * lam * K) * (9 / 2 + lam) ^ 3 / 6 * M₃ * (max dx dy) ^ 3 :=
  abs_mprkcTrapOneStepError2D_le (mprkcRampMaskX2D k₀) (mprkcRampMaskY2D k₀) hs₀ hu hv hdx hdy
    hdt hM₃ t₀ i j

end Papers.arxiv_2310_16101
