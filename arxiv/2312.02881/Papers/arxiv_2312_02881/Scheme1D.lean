module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Vladimir Zeitlin, "Divergence-Free Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Rotating Shallow Water Magnetohydrodynamics",
   arXiv:2312.02881 (v1), https://arxiv.org/abs/2312.02881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2312_02881.Defs
public import Papers.arxiv_2312_02881.FluxGlobalization
public import Papers.arxiv_2312_02881.Reconstruction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1-D Semi-Discrete Divergence-Free Flux-Globalization Well-Balanced PCCU Scheme

This module formalizes the one-dimensional semi-discrete divergence-free flux-globalization
well-balanced path-conservative central-upwind (WB PCCU) scheme, its steady-state preservation
proof, outflow boundary extrapolation, and 1-D steady-state test configurations in Alina Chertock,
Alexander Kurganov, Michael Redle, and Vladimir Zeitlin (`arXiv:2312.02881v1`), under standard
Lean axioms:

1. **1-D uniform grid and discrete Coriolis quadratures**: cell centers `cellCenter1D`, interfaces
   `cellInterface1D`, trapezoidal quadrature `coriolisTrapP1D`, midpoint quadrature
   `coriolisMidP1D`, discrete cell energy `equilEnergyCell1D`, and equilibrium vector
   `discreteEquilVec1D`.
2. **Well-balanced spatial reconstruction and outflow extrapolation**: equilibrium interface
   reconstructions, divergence-free magnetic flux reconstruction `hbMinus1D`/`hbPlus1D`, adaptive
   minmod/WENO-Z5 velocity and magnetic field reconstruction `velOrMagMinus1D`/`velOrMagPlus1D`,
   cubic water-depth reconstructions `hMinus1D`/`hPlus1D` and modified diffusion depths
   `hHatMinus1D`/`hHatPlus1D`, plus steady-state-preserving outflow ghost cells
   `outflowGhostLeft1D` and `outflowGhostRight1D`.
3. **Path-conservative global fluxes, well-balancedness, and 1-D test cases**: cell and jump
   quadratures `cellQuadQ1D` and `interfaceJumpQ1D`, recursive nonconservative integrals
   `discreteR1DMinus`/`discreteR1DPlus`, global fluxes `discreteK1DMinus`/`discreteK1DPlus`,
   numerical flux `pccuFlux1D`, semi-discrete operator `semiDiscreteRHS1D`, steady-state
   preservation theorems (general consistent-branch, unconditional sub-Alfvénic, and positive
   lake-at-rest), the super-Alfvénic two-root branch counterexample, and Examples 1 and 2.

## Source correspondence

- `main-v.tex` (`arXiv:2312.02881v1`): `\label{sec22}` through
  `\label{sec223}` (lines 462–687) and `\label{sec41}` (lines 1241–1385).

## Formalization notes

- In super-Alfvénic regimes where the modified cubic depth equation `(2.20)` (`\label{2.44}`)
  admits two distinct positive roots, equal reconstructed equilibrium quantities at an interface do
  not alone force equal selected modified depths $\widehat{h}^-_{k+1/2} = \widehat{h}^+_{k+1/2}$ or
  vanishing `semiDiscreteRHS1D`, even for a single-branch ($\bar{h}_m > h_{\mathrm{crit}}$)
  steady state over positive non-affine topography (Theorem 2.2, lines 613–686); see
  `exists_superAlfvenic_eq244_branch_discrepancy` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_02881

open NumericalAnalysis.FiniteVolume

/-! ### 1. 1-D Uniform Grid and Bidirectional Integer Prefix Sums -/

/-- Center $y_k = y_{1/2} + (k - 1 / 2) \Delta y$ of cell $C_k = [y_{k-1/2}, y_{k+1/2}]$. -/
noncomputable def cellCenter1D (yHalf dy : ℝ) (k : ℤ) : ℝ :=
  yHalf + ((k : ℝ) - 1 / 2) * dy

/-- Interface coordinate $y_{k+1/2} = y_{1/2} + k \Delta y$, with $k = 0$ at $y_{1/2}$. -/
noncomputable def cellInterface1D (yHalf dy : ℝ) (k : ℤ) : ℝ :=
  yHalf + (k : ℝ) * dy

theorem cellCenter1D_def (yHalf dy : ℝ) (k : ℤ) :
    cellCenter1D yHalf dy k = yHalf + ((k : ℝ) - 1 / 2) * dy := by rfl

theorem cellInterface1D_def (yHalf dy : ℝ) (k : ℤ) :
    cellInterface1D yHalf dy k = yHalf + (k : ℝ) * dy := by rfl

@[simp, grind =] theorem cellInterface1D_zero (yHalf dy : ℝ) :
    cellInterface1D yHalf dy 0 = yHalf := by simp [cellInterface1D_def]

/-- Bridge identities relating `cellCenter1D` and `cellInterface1D` to `cellLeftEdge`,
`cellRightEdge`, and `cellCenter`. -/
theorem cellGrid1D_bridge (yHalf dy : ℝ) (k : ℤ) :
    cellCenter1D yHalf dy k = yHalf + cellLeftEdge dy k ∧
      cellCenter1D yHalf dy k = (yHalf - dy) + cellRightEdge dy k ∧
      cellInterface1D yHalf dy k = yHalf + cellCenter dy k := by
  rw [cellCenter1D_def, cellInterface1D_def, cellLeftEdge_def, cellRightEdge_def, cellCenter_def]
  exact ⟨rfl, by ring, rfl⟩

/-- Shifted-origin representation $y_k = (y_{1/2} - \Delta y) + (k + 1 / 2) \Delta y$. -/
theorem cellCenter1D_eq_shifted (yHalf dy : ℝ) (k : ℤ) :
    cellCenter1D yHalf dy k = (yHalf - dy) + ((k : ℝ) + 1 / 2) * dy := by
  rw [cellCenter1D_def]; ring

/-- Shifted-origin, cell-width, and midpoint identities for `cellInterface1D`. -/
theorem cellInterface1D_relations (yHalf dy : ℝ) (k : ℤ) :
    cellInterface1D yHalf dy k = (yHalf - dy) + ((k : ℝ) + 1) * dy ∧
      cellInterface1D yHalf dy k - cellInterface1D yHalf dy (k - 1) = dy ∧
      (cellInterface1D yHalf dy (k - 1) + cellInterface1D yHalf dy k) / 2 =
        cellCenter1D yHalf dy k := by
  rw [cellInterface1D_def, cellInterface1D_def, cellCenter1D_def]; push_cast
  exact ⟨by ring, by ring, by ring⟩

private def natPrefixSum (g : ℤ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => natPrefixSum g n + g (n + 1 : ℤ)

private def negPrefixSum (g : ℤ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => negPrefixSum g n - g (-(n : ℤ))

private def intPrefixSum (g : ℤ → ℝ) : ℤ → ℝ
  | Int.ofNat n => natPrefixSum g n
  | Int.negSucc n => negPrefixSum g (n + 1)

@[simp] private lemma intPrefixSum_zero (g : ℤ → ℝ) : intPrefixSum g 0 = 0 := rfl

private lemma intPrefixSum_step (g : ℤ → ℝ) (k : ℤ) :
    intPrefixSum g k = intPrefixSum g (k - 1) + g k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => change (0 : ℝ) = negPrefixSum g 1 + g 0; simp [negPrefixSum]
    | succ m =>
      rw [show Int.ofNat (m + 1) - 1 = Int.ofNat m by simp]
      change natPrefixSum g (m + 1) = natPrefixSum g m + g (m + 1 : ℤ); rfl
  | negSucc n =>
    rw [show Int.negSucc n - 1 = Int.negSucc (n + 1) by rfl]
    change negPrefixSum g (n + 1) =
      (negPrefixSum g (n + 1) - g (-((n + 1 : ℕ) : ℤ))) + g (Int.negSucc n)
    rw [show (-((n + 1 : ℕ) : ℤ)) = Int.negSucc n by rfl]; ring

@[simp] private lemma intPrefixSum_zero_fn (k : ℤ) : intPrefixSum (fun _ ↦ 0) k = 0 := by
  cases k with
  | ofNat n =>
    induction n with
    | zero => rfl
    | succ m ih => exact (add_zero _).trans ih
  | negSucc n =>
    induction n with
    | zero => exact sub_zero 0
    | succ m ih => exact (sub_zero _).trans ih

private lemma natPrefixSum_congr {g₁ g₂ : ℤ → ℝ} {n : ℕ}
    (h : ∀ m : ℤ, 1 ≤ m → m ≤ n → g₁ m = g₂ m) : natPrefixSum g₁ n = natPrefixSum g₂ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natPrefixSum, ih fun j hj1 hjm ↦ h j hj1 (by omega),
      h (m + 1 : ℤ) (by omega) (by omega)]

/-! ### 2. Discrete Equilibrium Variables and Coriolis Quadratures -/

/-- Recursive trapezoidal-rule quadrature $P_k \approx \int_{y_{1/2}}^{y_k} f u\, \mathrm{d}y$
anchored at $P_1 = \frac{\Delta y}{4}(f_{1/2} u_{1/2} + f_1 u_1)$. -/
noncomputable def coriolisTrapP1D (dy fHalf uHalf : ℝ) (f u : ℤ → ℝ) (k : ℤ) : ℝ :=
  dy / 4 * (fHalf * uHalf + f 1 * u 1) +
    intPrefixSum (fun m ↦ dy / 2 * (f m * u m + f (m + 1) * u (m + 1))) (k - 1)

@[simp, grind =] theorem coriolisTrapP1D_one (dy fHalf uHalf : ℝ) (f u : ℤ → ℝ) :
    coriolisTrapP1D dy fHalf uHalf f u 1 = dy / 4 * (fHalf * uHalf + f 1 * u 1) := by
  simp [coriolisTrapP1D]

/-- Exact backward step $P_k = P_{k-1} + \frac{\Delta y}{2}(f_{k-1} u_{k-1} + f_k u_k)$. -/
theorem coriolisTrapP1D_step (dy fHalf uHalf : ℝ) (f u : ℤ → ℝ) (k : ℤ) :
    coriolisTrapP1D dy fHalf uHalf f u k =
      coriolisTrapP1D dy fHalf uHalf f u (k - 1) +
        dy / 2 * (f (k - 1) * u (k - 1) + f k * u k) := by
  dsimp only [coriolisTrapP1D]
  rw [intPrefixSum_step _ (k - 1), show k - 1 + 1 = k by omega]; ring

/-- Forward step $P_{k+1} = P_k + \frac{\Delta y}{2}(f_k u_k + f_{k+1} u_{k+1})$ (including right
ghost cell $k = N$). -/
theorem coriolisTrapP1D_succ (dy fHalf uHalf : ℝ) (f u : ℤ → ℝ) (k : ℤ) :
    coriolisTrapP1D dy fHalf uHalf f u (k + 1) =
      coriolisTrapP1D dy fHalf uHalf f u k + dy / 2 * (f k * u k + f (k + 1) * u (k + 1)) := by
  simpa [show k + 1 - 1 = k by omega] using coriolisTrapP1D_step dy fHalf uHalf f u (k + 1)

/-- Left ghost-cell identity $P_0 = P_1 - \frac{\Delta y}{2}(f_0 u_0 + f_1 u_1)$. -/
theorem coriolisTrapP1D_zero (dy fHalf uHalf : ℝ) (f u : ℤ → ℝ) :
    coriolisTrapP1D dy fHalf uHalf f u 0 =
      coriolisTrapP1D dy fHalf uHalf f u 1 - dy / 2 * (f 0 * u 0 + f 1 * u 1) := by
  linarith [coriolisTrapP1D_step dy fHalf uHalf f u 1]

@[simp] theorem coriolisTrapP1D_zero_vel (dy fHalf : ℝ) (f : ℤ → ℝ) (k : ℤ) :
    coriolisTrapP1D dy fHalf 0 f (fun _ ↦ 0) k = 0 := by
  simp [coriolisTrapP1D]

/-- Recursive midpoint-rule quadrature $P_{k+1/2} \approx \int_{y_{1/2}}^{y_{k+1/2}} f u\,
\mathrm{d}y$ with $P_{1/2} = 0$ (`k = 0`) and $P_{k+1/2} = P_{k-1/2} + \Delta y f_k u_k$. -/
noncomputable def coriolisMidP1D (dy : ℝ) (f u : ℤ → ℝ) (k : ℤ) : ℝ :=
  intPrefixSum (fun m ↦ dy * f m * u m) k

@[simp, grind =] theorem coriolisMidP1D_zero (dy : ℝ) (f u : ℤ → ℝ) :
    coriolisMidP1D dy f u 0 = 0 := by rfl

/-- Exact midpoint-rule step $P_{k+1/2} = P_{k-1/2} + \Delta y f_k u_k$ for all $k \in
\mathbb{Z}$. -/
theorem coriolisMidP1D_step (dy : ℝ) (f u : ℤ → ℝ) (k : ℤ) :
    coriolisMidP1D dy f u k = coriolisMidP1D dy f u (k - 1) + dy * f k * u k :=
  intPrefixSum_step _ k

@[simp] theorem coriolisMidP1D_zero_vel (dy : ℝ) (f : ℤ → ℝ) (k : ℤ) :
    coriolisMidP1D dy f (fun _ ↦ 0) k = 0 := by
  simp [coriolisMidP1D]

/-- Discrete cell equilibrium energy
$E_k = \frac{((\bar{h v})_k)^2}{2 \bar{h}_k^2} + g(\bar{h}_k + Z_k) -
\frac{((\bar{h b})_k)^2}{2 \bar{h}_k^2} + P_k$. -/
noncomputable def equilEnergyCell1D (g : ℝ) (U : Fin 5 → ℝ) (Zk Pk : ℝ) : ℝ :=
  U 2 ^ 2 / (2 * U 0 ^ 2) + g * (U 0 + Zk) - U 4 ^ 2 / (2 * U 0 ^ 2) + Pk

theorem equilEnergyCell1D_def (g : ℝ) (U : Fin 5 → ℝ) (Zk Pk : ℝ) :
    equilEnergyCell1D g U Zk Pk =
      U 2 ^ 2 / (2 * U 0 ^ 2) + g * (U 0 + Zk) - U 4 ^ 2 / (2 * U 0 ^ 2) + Pk := by rfl

@[simp, grind =] theorem equilEnergyCell1D_apply (g : ℝ) (U : Fin 5 → ℝ) (Zk Pk : ℝ) :
    equilEnergyCell1D g U Zk Pk =
      U 2 ^ 2 / (2 * U 0 ^ 2) + g * (U 0 + Zk) - U 4 ^ 2 / (2 * U 0 ^ 2) + Pk := by rfl

/-- Exact algebraic identity `equilEnergyCell1D g U Zk Pk = depthCubicLHS ... (U 0)`. -/
theorem equilEnergyCell1D_eq_depthCubicLHS (g : ℝ) (U : Fin 5 → ℝ) (Zk Pk : ℝ) :
    equilEnergyCell1D g U Zk Pk = depthCubicLHS (U 2 ^ 2 - U 4 ^ 2) g Zk Pk (U 0) := by
  rw [equilEnergyCell1D_def, depthCubicLHS_def]; ring

/-- Discrete cell equilibrium vector
$\bm E_k = ((\bar{h v})_k, u_k, E_k, a_k, (\bar{h b})_k)^\top$. -/
noncomputable def discreteEquilVec1D (g : ℝ) (U : Fin 5 → ℝ) (Zk Pk : ℝ) : Fin 5 → ℝ :=
  equilVec1D (U 2) (velU U) (equilEnergyCell1D g U Zk Pk) (magA U) (U 4)

theorem discreteEquilVec1D_def (g : ℝ) (U : Fin 5 → ℝ) (Zk Pk : ℝ) :
    discreteEquilVec1D g U Zk Pk =
      equilVec1D (U 2) (velU U) (equilEnergyCell1D g U Zk Pk) (magA U) (U 4) := by rfl

/-! ### 3. 1-D Well-Balanced Reconstruction and Outflow Boundary Extrapolation -/

/-- Cell-centered trapezoidal Coriolis integral $P_k$ on the beta-plane grid. -/
noncomputable def cellCoriolisP1D (dy yHalf uHalf fc β : ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  coriolisTrapP1D dy (coriolisBetaPlane fc β yHalf) uHalf
    (fun m ↦ coriolisBetaPlane fc β (cellCenter1D yHalf dy m)) (fun m ↦ velU (U m)) k

/-- Cell-centered discrete equilibrium energy field $k \mapsto E_k$. -/
noncomputable def cellEquilEnergy1D (g dy yHalf uHalf fc β : ℝ) (Z : ℤ → ℝ)
    (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  equilEnergyCell1D g (U k) (Z k) (cellCoriolisP1D dy yHalf uHalf fc β U k)

/-- Interface midpoint Coriolis integral $P_{k+1/2}$ on the beta-plane grid. -/
noncomputable def interfaceCoriolisP1D (dy yHalf fc β : ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  coriolisMidP1D dy (fun m ↦ coriolisBetaPlane fc β (cellCenter1D yHalf dy m))
    (fun m ↦ velU (U m)) k

/-- Left-sided minmod reconstruction $(h v)^-_{k+1/2}$. -/
noncomputable def hvMinus1D (Θ dy : ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  reconMinus1D Θ dy (fun m ↦ U m 2) k

/-- Right-sided minmod reconstruction $(h v)^+_{k+1/2}$. -/
noncomputable def hvPlus1D (Θ dy : ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  reconPlus1D Θ dy (fun m ↦ U m 2) k

/-- Left-sided minmod reconstruction $E^-_{k+1/2}$ of discrete equilibrium energy. -/
noncomputable def eMinus1D (g dy yHalf Θ uHalf fc β : ℝ) (Z : ℤ → ℝ)
    (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  reconMinus1D Θ dy (cellEquilEnergy1D g dy yHalf uHalf fc β Z U) k

/-- Right-sided minmod reconstruction $E^+_{k+1/2}$ of discrete equilibrium energy. -/
noncomputable def ePlus1D (g dy yHalf Θ uHalf fc β : ℝ) (Z : ℤ → ℝ)
    (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  reconPlus1D Θ dy (cellEquilEnergy1D g dy yHalf uHalf fc β Z U) k

/-- Left-sided minmod reconstruction $B^-_{k+1/2}$ of auxiliary field $B$. -/
noncomputable def bDerivMinus1D (Θ dy : ℝ) (B : ℤ → ℝ) (k : ℤ) : ℝ := reconMinus1D Θ dy B k

/-- Right-sided minmod reconstruction $B^+_{k+1/2}$ of auxiliary field $B$. -/
noncomputable def bDerivPlus1D (Θ dy : ℝ) (B : ℤ → ℝ) (k : ℤ) : ℝ := reconPlus1D Θ dy B k

/-- Left-sided minmod reconstruction $Z^-_{k+1/2}$ of bottom topography $Z$. -/
noncomputable def zMinus1D (Θ dy : ℝ) (Z : ℤ → ℝ) (k : ℤ) : ℝ := reconMinus1D Θ dy Z k

/-- Right-sided minmod reconstruction $Z^+_{k+1/2}$ of bottom topography $Z$. -/
noncomputable def zPlus1D (Θ dy : ℝ) (Z : ℤ → ℝ) (k : ℤ) : ℝ := reconPlus1D Θ dy Z k

/-- Interface-averaged bottom elevation $Z_{k+1/2} = (Z^-_{k+1/2} + Z^+_{k+1/2}) / 2$. -/
noncomputable def zMid1D (Θ dy : ℝ) (Z : ℤ → ℝ) (k : ℤ) : ℝ :=
  (zMinus1D Θ dy Z k + zPlus1D Θ dy Z k) / 2

/-- Left-sided divergence-free reconstruction $(h b)^-_{k+1/2} = (\bar{h b})_k +
\frac{\Delta y}{2} \bar{B}_k$. -/
noncomputable def hbMinus1D (dy : ℝ) (hb B : ℤ → ℝ) (k : ℤ) : ℝ := hb k + dy / 2 * B k

/-- Right-sided divergence-free reconstruction $(h b)^+_{k+1/2} = (\bar{h b})_{k+1} -
\frac{\Delta y}{2} \bar{B}_{k+1}$. -/
noncomputable def hbPlus1D (dy : ℝ) (hb B : ℤ → ℝ) (k : ℤ) : ℝ := hb (k + 1) - dy / 2 * B (k + 1)

/-- Discrete local divergence-free preservation when $(\bar{h b})_k \equiv (h b)_{\mathrm{eq}}$
and $\bar{B}_k \equiv 0$. -/
theorem hbRecon1D_eq_of_divFree (dy hbEq : ℝ) {hb B : ℤ → ℝ}
    (hhb : ∀ m, hb m = hbEq) (hB : ∀ m, B m = 0) (k : ℤ) :
    hbMinus1D dy hb B k = hbEq ∧ hbPlus1D dy hb B k = hbEq := by
  simp [hbMinus1D, hbPlus1D, hhb, hB]

/-- Adaptive left-sided reconstruction of $u$ or $a$ (minmod for $\beta = 0$, WENO-Z5 for
$\beta \neq 0$). -/
noncomputable def velOrMagMinus1D (Θ dy : ℝ) (r : ℕ) (ε β : ℝ) (ψ : ℤ → ℝ) (k : ℤ) : ℝ :=
  if β = 0 then reconMinus1D Θ dy ψ k else wenoZ5InterpMinus r ε ψ k

/-- Adaptive right-sided reconstruction of $u$ or $a$ (minmod for $\beta = 0$, WENO-Z5 for
$\beta \neq 0$). -/
noncomputable def velOrMagPlus1D (Θ dy : ℝ) (r : ℕ) (ε β : ℝ) (ψ : ℤ → ℝ) (k : ℤ) : ℝ :=
  if β = 0 then reconPlus1D Θ dy ψ k else wenoZ5InterpPlus r ε ψ k

/-- Exact interface recovery for `velOrMagMinus1D` and `velOrMagPlus1D` on any profile
$\psi(y) = c_0 + c_1 (f_c y + \frac{\beta}{2} y^2)$ for both $\beta = 0$ and $\beta \neq 0$. -/
theorem velOrMag1D_exact_coriolisProfile {Θ dy yHalf : ℝ} (r : ℕ) {ε fc β c₀ c₁ : ℝ}
    {ψ : ℤ → ℝ} (hψ : ∀ m : ℤ, ψ m = c₀ + c₁ *
      (fc * cellCenter1D yHalf dy m + β / 2 * cellCenter1D yHalf dy m ^ 2))
    (hparam : (β = 0 ∧ 1 ≤ Θ ∧ 0 < dy) ∨ (β ≠ 0 ∧ 0 < ε)) (k : ℤ) :
    velOrMagMinus1D Θ dy r ε β ψ k =
      c₀ + c₁ * (fc * cellInterface1D yHalf dy k + β / 2 * cellInterface1D yHalf dy k ^ 2) ∧
    velOrMagPlus1D Θ dy r ε β ψ k =
      c₀ + c₁ * (fc * cellInterface1D yHalf dy k + β / 2 * cellInterface1D yHalf dy k ^ 2) := by
  set y0 := yHalf - dy
  have hyI := (cellInterface1D_relations yHalf dy k).1
  rcases hparam with ⟨rfl, hΘ, hdy⟩ | ⟨hβ, hε⟩
  · have haff (m : ℤ) : ψ m = c₀ + (c₁ * fc) * (y0 + ((m : ℝ) + 1 / 2) * dy) := by
      rw [hψ m, cellCenter1D_eq_shifted]; dsimp [y0]; ring
    simp only [velOrMagMinus1D, velOrMagPlus1D, ↓reduceIte, zero_div, zero_mul, add_zero, hyI]
    rw [reconMinus1D_affine hΘ hdy haff k, reconPlus1D_affine hΘ hdy haff k]
    exact ⟨by ring, by ring⟩
  · have hquad (m : ℤ) : ψ m = c₀ + (c₁ * fc) * (y0 + ((m : ℝ) + 1 / 2) * dy) +
        (c₁ * (β / 2)) * (y0 + ((m : ℝ) + 1 / 2) * dy) ^ 2 := by
      rw [hψ m, cellCenter1D_eq_shifted]; dsimp [y0]; ring
    simp only [velOrMagMinus1D, velOrMagPlus1D, hβ, ↓reduceIte, hyI]
    rw [wenoZ5InterpMinus_quadratic r hε y0 dy _ _ _ hquad k,
      wenoZ5InterpPlus_quadratic r hε y0 dy _ _ _ hquad k]
    exact ⟨by ring, by ring⟩

/-- Left-sided reconstructed zonal velocity $u^-_{k+1/2}$. -/
noncomputable def uMinus1D (Θ dy : ℝ) (r : ℕ) (ε β : ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  velOrMagMinus1D Θ dy r ε β (fun m ↦ velU (U m)) k

/-- Right-sided reconstructed zonal velocity $u^+_{k+1/2}$. -/
noncomputable def uPlus1D (Θ dy : ℝ) (r : ℕ) (ε β : ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  velOrMagPlus1D Θ dy r ε β (fun m ↦ velU (U m)) k

/-- Left-sided reconstructed zonal magnetic field $a^-_{k+1/2}$. -/
noncomputable def aMinus1D (Θ dy : ℝ) (r : ℕ) (ε β : ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  velOrMagMinus1D Θ dy r ε β (fun m ↦ magA (U m)) k

/-- Right-sided reconstructed zonal magnetic field $a^+_{k+1/2}$. -/
noncomputable def aPlus1D (Θ dy : ℝ) (r : ℕ) (ε β : ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  velOrMagPlus1D Θ dy r ε β (fun m ↦ magA (U m)) k

/-- Left-sided hydrostatic reference depth $\breve{h}^-_{k+1/2} = w^-_{k+1/2} - Z^-_{k+1/2}$. -/
noncomputable def hBreveMinus1D (Θ dy : ℝ) (Z : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  reconMinus1D Θ dy (fun m ↦ U m 0 + Z m) k - zMinus1D Θ dy Z k

/-- Right-sided hydrostatic reference depth $\breve{h}^+_{k+1/2} = w^+_{k+1/2} - Z^+_{k+1/2}$. -/
noncomputable def hBrevePlus1D (Θ dy : ℝ) (Z : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  reconPlus1D Θ dy (fun m ↦ U m 0 + Z m) k - zPlus1D Θ dy Z k

/-- Left-sided reconstructed water depth $h^-_{k+1/2}$ from the cubic depth equation. -/
noncomputable def hMinus1D (g dy yHalf Θ uHalf fc β : ℝ) (Z B : ℤ → ℝ)
    (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  solveDepthCubic (hvMinus1D Θ dy U k ^ 2 - hbMinus1D dy (fun m ↦ U m 4) B k ^ 2) g
    (zMinus1D Θ dy Z k) (interfaceCoriolisP1D dy yHalf fc β U k)
    (eMinus1D g dy yHalf Θ uHalf fc β Z U k) (hBreveMinus1D Θ dy Z U k)

/-- Right-sided reconstructed water depth $h^+_{k+1/2}$ from the cubic depth equation. -/
noncomputable def hPlus1D (g dy yHalf Θ uHalf fc β : ℝ) (Z B : ℤ → ℝ)
    (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  solveDepthCubic (hvPlus1D Θ dy U k ^ 2 - hbPlus1D dy (fun m ↦ U m 4) B k ^ 2) g
    (zPlus1D Θ dy Z k) (interfaceCoriolisP1D dy yHalf fc β U k)
    (ePlus1D g dy yHalf Θ uHalf fc β Z U k) (hBrevePlus1D Θ dy Z U k)

/-- Left-sided modified water depth $\widehat{h}^-_{k+1/2}$ using common topography $Z_{k+1/2}$. -/
noncomputable def hHatMinus1D (g dy yHalf Θ uHalf fc β : ℝ) (Z B : ℤ → ℝ)
    (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  solveDepthCubic (hvMinus1D Θ dy U k ^ 2 - hbMinus1D dy (fun m ↦ U m 4) B k ^ 2) g
    (zMid1D Θ dy Z k) (interfaceCoriolisP1D dy yHalf fc β U k)
    (eMinus1D g dy yHalf Θ uHalf fc β Z U k) (hBreveMinus1D Θ dy Z U k)

/-- Right-sided modified water depth $\widehat{h}^+_{k+1/2}$ using common topography $Z_{k+1/2}$. -/
noncomputable def hHatPlus1D (g dy yHalf Θ uHalf fc β : ℝ) (Z B : ℤ → ℝ)
    (U : ℤ → Fin 5 → ℝ) (k : ℤ) : ℝ :=
  solveDepthCubic (hvPlus1D Θ dy U k ^ 2 - hbPlus1D dy (fun m ↦ U m 4) B k ^ 2) g
    (zMid1D Θ dy Z k) (interfaceCoriolisP1D dy yHalf fc β U k)
    (ePlus1D g dy yHalf Θ uHalf fc β Z U k) (hBrevePlus1D Θ dy Z U k)

/-- Left-sided reconstructed equilibrium vector $\bm E^-_{k+1/2}$. -/
noncomputable def equilVecMinus1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  equilVec1D (hvMinus1D Θ dy U k) (uMinus1D Θ dy r ε β U k)
    (eMinus1D g dy yHalf Θ uHalf fc β Z U k) (aMinus1D Θ dy r ε β U k)
    (hbMinus1D dy (fun m ↦ U m 4) B k)

/-- Right-sided reconstructed equilibrium vector $\bm E^+_{k+1/2}$. -/
noncomputable def equilVecPlus1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  equilVec1D (hvPlus1D Θ dy U k) (uPlus1D Θ dy r ε β U k)
    (ePlus1D g dy yHalf Θ uHalf fc β Z U k) (aPlus1D Θ dy r ε β U k)
    (hbPlus1D dy (fun m ↦ U m 4) B k)

/-- Left-sided reconstructed conservative state $\bm U^-_{k+1/2}$. -/
noncomputable def stateUMinus1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  let h := hMinus1D g dy yHalf Θ uHalf fc β Z B U k
  vec5 h (h * uMinus1D Θ dy r ε β U k) (hvMinus1D Θ dy U k)
    (h * aMinus1D Θ dy r ε β U k) (hbMinus1D dy (fun m ↦ U m 4) B k)

/-- Right-sided reconstructed conservative state $\bm U^+_{k+1/2}$. -/
noncomputable def stateUPlus1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  let h := hPlus1D g dy yHalf Θ uHalf fc β Z B U k
  vec5 h (h * uPlus1D Θ dy r ε β U k) (hvPlus1D Θ dy U k)
    (h * aPlus1D Θ dy r ε β U k) (hbPlus1D dy (fun m ↦ U m 4) B k)

/-- Left-sided reconstructed augmented state $\bm W^-_{k+1/2}$. -/
noncomputable def stateWMinus1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 6 → ℝ :=
  augState1D (stateUMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k) (bDerivMinus1D Θ dy B k)

/-- Right-sided reconstructed augmented state $\bm W^+_{k+1/2}$. -/
noncomputable def stateWPlus1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 6 → ℝ :=
  augState1D (stateUPlus1D g dy yHalf Θ r ε uHalf fc β Z B U k) (bDerivPlus1D Θ dy B k)

/-- Left-sided modified augmented state $\widehat{\bm W}^-_{k+1/2}$ for numerical diffusion. -/
noncomputable def hatStateWMinus1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 6 → ℝ :=
  let h := hHatMinus1D g dy yHalf Θ uHalf fc β Z B U k
  augState1D (vec5 h (h * uMinus1D Θ dy r ε β U k) (hvMinus1D Θ dy U k)
    (h * aMinus1D Θ dy r ε β U k) (hbMinus1D dy (fun m ↦ U m 4) B k)) (bDerivMinus1D Θ dy B k)

/-- Right-sided modified augmented state $\widehat{\bm W}^+_{k+1/2}$ for numerical diffusion. -/
noncomputable def hatStateWPlus1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 6 → ℝ :=
  let h := hHatPlus1D g dy yHalf Θ uHalf fc β Z B U k
  augState1D (vec5 h (h * uPlus1D Θ dy r ε β U k) (hvPlus1D Θ dy U k)
    (h * aPlus1D Θ dy r ε β U k) (hbPlus1D dy (fun m ↦ U m 4) B k)) (bDerivPlus1D Θ dy B k)

/-- Left outflow ghost state $\bar{\bm U}_0$ extrapolated from interior cell $k = 1$ in
equilibrium variables. -/
noncomputable def outflowGhostLeft1D (g dy yHalf uHalf fc β uc ac : ℝ)
    (Z : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) : Fin 5 → ℝ :=
  let hv0 := U 1 2
  let hb0 := U 1 4
  let e0 := cellEquilEnergy1D g dy yHalf uHalf fc β Z U 1
  let y0 := cellCenter1D yHalf dy 0
  let u0 := equilProfileU1D hv0 hb0 fc β uc y0
  let a0 := equilProfileA1D hv0 hb0 fc β ac y0
  let f0 := coriolisBetaPlane fc β y0
  let f1 := coriolisBetaPlane fc β (cellCenter1D yHalf dy 1)
  let p0 := cellCoriolisP1D dy yHalf uHalf fc β U 1 - dy / 2 * (f0 * u0 + f1 * velU (U 1))
  let h0 := solveDepthCubic (hv0 ^ 2 - hb0 ^ 2) g (Z 0) p0 e0 (U 1 0)
  vec5 h0 (h0 * u0) hv0 (h0 * a0) hb0

/-- Right outflow ghost state $\bar{\bm U}_{N+1}$ extrapolated from interior cell $k = N$ in
equilibrium variables. -/
noncomputable def outflowGhostRight1D (N : ℤ) (g dy yHalf uHalf fc β uc ac : ℝ)
    (Z : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) : Fin 5 → ℝ :=
  let hvN := U N 2
  let hbN := U N 4
  let eN := cellEquilEnergy1D g dy yHalf uHalf fc β Z U N
  let yN1 := cellCenter1D yHalf dy (N + 1)
  let uN1 := equilProfileU1D hvN hbN fc β uc yN1
  let aN1 := equilProfileA1D hvN hbN fc β ac yN1
  let fN := coriolisBetaPlane fc β (cellCenter1D yHalf dy N)
  let fN1 := coriolisBetaPlane fc β yN1
  let pN1 := cellCoriolisP1D dy yHalf uHalf fc β U N + dy / 2 * (fN * velU (U N) + fN1 * uN1)
  let hN1 := solveDepthCubic (hvN ^ 2 - hbN ^ 2) g (Z (N + 1)) pN1 eN (U N 0)
  vec5 hN1 (hN1 * uN1) hvN (hN1 * aN1) hbN

/-- Grid state field obtained by populating ghost cells $k = 0$ and $k = N + 1$ via equilibrium
outflow extrapolation while preserving interior cells $1 \le k \le N$. -/
noncomputable def withOutflowGhosts1D (N : ℤ) (g dy yHalf uHalf fc β uc ac : ℝ)
    (Z : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  if k = 0 then outflowGhostLeft1D g dy yHalf uHalf fc β uc ac Z U
  else if k = N + 1 then outflowGhostRight1D N g dy yHalf uHalf fc β uc ac Z U
  else U k

private lemma cellCoriolisP1D_congr_Icc {N : ℤ} (dy yHalf uHalf fc β : ℝ)
    {U₁ U₂ : ℤ → Fin 5 → ℝ} (hU : ∀ m, 1 ≤ m → m ≤ N → U₁ m = U₂ m)
    {k : ℤ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    cellCoriolisP1D dy yHalf uHalf fc β U₁ k = cellCoriolisP1D dy yHalf uHalf fc β U₂ k := by
  have h1 : U₁ 1 = U₂ 1 := hU 1 le_rfl (hk1.trans hkN)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
  dsimp only [cellCoriolisP1D, coriolisTrapP1D]
  rw [h1, hn]; congr 1
  exact natPrefixSum_congr fun m hm1 hmn ↦ by
    rw [hU m hm1 (by omega), hU (m + 1) (by omega) (by omega)]

/-- Steady-state preservation of `withOutflowGhosts1D`: if interior cells $1 \le m \le N$
($N \ge 1$) lie at a sub-Alfvénic discrete steady state, all cells $0 \le m \le N + 1$ of
`withOutflowGhosts1D` satisfy the exact discrete steady-state relations. -/
theorem withOutflowGhosts1D_preserves_steady {N : ℤ} (hN : 1 ≤ N)
    {g dy yHalf uHalf fc β hvEq hbEq eEq uc ac : ℝ} (hg : 0 < g) (hsub : hvEq ^ 2 < hbEq ^ 2)
    (Z : ℤ → ℝ) {U : ℤ → Fin 5 → ℝ}
    (hh : ∀ m, 1 ≤ m → m ≤ N → 0 < U m 0)
    (hhv : ∀ m, 1 ≤ m → m ≤ N → U m 2 = hvEq)
    (hhb : ∀ m, 1 ≤ m → m ≤ N → U m 4 = hbEq)
    (hu : ∀ m, 1 ≤ m → m ≤ N → velU (U m) = equilProfileU1D hvEq hbEq fc β uc
      (cellCenter1D yHalf dy m))
    (ha : ∀ m, 1 ≤ m → m ≤ N → magA (U m) = equilProfileA1D hvEq hbEq fc β ac
      (cellCenter1D yHalf dy m))
    (he : ∀ m, 1 ≤ m → m ≤ N → cellEquilEnergy1D g dy yHalf uHalf fc β Z U m = eEq) :
    let Ug := withOutflowGhosts1D N g dy yHalf uHalf fc β uc ac Z U
    ∀ m, 0 ≤ m → m ≤ N + 1 →
      0 < Ug m 0 ∧ Ug m 2 = hvEq ∧ Ug m 4 = hbEq ∧
        velU (Ug m) = equilProfileU1D hvEq hbEq fc β uc (cellCenter1D yHalf dy m) ∧
        magA (Ug m) = equilProfileA1D hvEq hbEq fc β ac (cellCenter1D yHalf dy m) ∧
        cellEquilEnergy1D g dy yHalf uHalf fc β Z Ug m = eEq := by
  intro Ug m hm0 hmN1
  have hC : hvEq ^ 2 - hbEq ^ 2 < 0 := sub_neg.mpr hsub
  have hU_int : ∀ j, 1 ≤ j → j ≤ N → Ug j = U j := fun j hj1 hjN ↦ by
    simp only [Ug, withOutflowGhosts1D, show j ≠ 0 by omega, show j ≠ N + 1 by omega, ↓reduceIte]
  have hP_int : ∀ j, 1 ≤ j → j ≤ N →
      cellCoriolisP1D dy yHalf uHalf fc β Ug j = cellCoriolisP1D dy yHalf uHalf fc β U j :=
    fun j hj1 hjN ↦ cellCoriolisP1D_congr_Icc dy yHalf uHalf fc β hU_int hj1 hjN
  by_cases hm_zero : m = 0
  · subst hm_zero
    have hUg0 : Ug 0 = outflowGhostLeft1D g dy yHalf uHalf fc β uc ac Z U := by
      simp [Ug, withOutflowGhosts1D]
    have h1hv := hhv 1 le_rfl hN; have h1hb := hhb 1 le_rfl hN; have h1e := he 1 le_rfl hN
    set y0 := cellCenter1D yHalf dy 0
    set u0 := equilProfileU1D hvEq hbEq fc β uc y0
    set a0 := equilProfileA1D hvEq hbEq fc β ac y0
    set p0 := cellCoriolisP1D dy yHalf uHalf fc β U 1 -
      dy / 2 * (coriolisBetaPlane fc β y0 * u0 +
        coriolisBetaPlane fc β (cellCenter1D yHalf dy 1) * velU (U 1))
    obtain ⟨hh0_pos, hh0_eq⟩ := (isPositiveDepthRoot_iff _ _ _ _ _ _).mp
      (solveDepthCubic_pos_of_neg hC hg (Z 0) p0 eEq (U 1 0))
    have hUg0_val : Ug 0 = vec5 (solveDepthCubic (hvEq ^ 2 - hbEq ^ 2) g (Z 0) p0 eEq (U 1 0))
        (solveDepthCubic (hvEq ^ 2 - hbEq ^ 2) g (Z 0) p0 eEq (U 1 0) * u0) hvEq
        (solveDepthCubic (hvEq ^ 2 - hbEq ^ 2) g (Z 0) p0 eEq (U 1 0) * a0) hbEq := by
      rw [hUg0]; dsimp only [outflowGhostLeft1D]; simp only [h1hv, h1hb, h1e]; rfl
    have hu0 : velU (Ug 0) = u0 := by rw [hUg0_val]; simp [mul_div_cancel_left₀ _ hh0_pos.ne']
    have ha0 : magA (Ug 0) = a0 := by rw [hUg0_val]; simp [mul_div_cancel_left₀ _ hh0_pos.ne']
    have hP0 : cellCoriolisP1D dy yHalf uHalf fc β Ug 0 = p0 := by
      dsimp only [cellCoriolisP1D]
      rw [coriolisTrapP1D_zero, ← cellCoriolisP1D, hP_int 1 le_rfl hN, hu0, hU_int 1 le_rfl hN]
    refine ⟨by rw [hUg0_val, vec5_zero]; exact hh0_pos, by rw [hUg0_val, vec5_two],
      by rw [hUg0_val, vec5_four], hu0, ha0, ?_⟩
    rw [cellEquilEnergy1D, equilEnergyCell1D_eq_depthCubicLHS, hP0, hUg0_val]
    simpa using hh0_eq
  · by_cases hm_right : m = N + 1
    · subst hm_right
      have hUgN1 : Ug (N + 1) = outflowGhostRight1D N g dy yHalf uHalf fc β uc ac Z U := by
        simp only [Ug, withOutflowGhosts1D, show N + 1 ≠ 0 by omega, ↓reduceIte]
      have hNhv := hhv N hN le_rfl; have hNhb := hhb N hN le_rfl; have hNe := he N hN le_rfl
      set yN1 := cellCenter1D yHalf dy (N + 1)
      set uN1 := equilProfileU1D hvEq hbEq fc β uc yN1
      set aN1 := equilProfileA1D hvEq hbEq fc β ac yN1
      set pN1 := cellCoriolisP1D dy yHalf uHalf fc β U N +
        dy / 2 * (coriolisBetaPlane fc β (cellCenter1D yHalf dy N) * velU (U N) +
          coriolisBetaPlane fc β yN1 * uN1)
      obtain ⟨hhN1_pos, hhN1_eq⟩ := (isPositiveDepthRoot_iff _ _ _ _ _ _).mp
        (solveDepthCubic_pos_of_neg hC hg (Z (N + 1)) pN1 eEq (U N 0))
      have hUgN1_val : Ug (N + 1) =
          vec5 (solveDepthCubic (hvEq ^ 2 - hbEq ^ 2) g (Z (N + 1)) pN1 eEq (U N 0))
            (solveDepthCubic (hvEq ^ 2 - hbEq ^ 2) g (Z (N + 1)) pN1 eEq (U N 0) * uN1) hvEq
            (solveDepthCubic (hvEq ^ 2 - hbEq ^ 2) g (Z (N + 1)) pN1 eEq (U N 0) * aN1) hbEq := by
        rw [hUgN1]; dsimp only [outflowGhostRight1D]; simp only [hNhv, hNhb, hNe]; rfl
      have huN1 : velU (Ug (N + 1)) = uN1 := by
        rw [hUgN1_val]; simp [mul_div_cancel_left₀ _ hhN1_pos.ne']
      have haN1 : magA (Ug (N + 1)) = aN1 := by
        rw [hUgN1_val]; simp [mul_div_cancel_left₀ _ hhN1_pos.ne']
      have hPN1 : cellCoriolisP1D dy yHalf uHalf fc β Ug (N + 1) = pN1 := by
        dsimp only [cellCoriolisP1D]
        rw [coriolisTrapP1D_succ, ← cellCoriolisP1D, hP_int N hN le_rfl, huN1, hU_int N hN le_rfl]
      refine ⟨by rw [hUgN1_val, vec5_zero]; exact hhN1_pos, by rw [hUgN1_val, vec5_two],
        by rw [hUgN1_val, vec5_four], huN1, haN1, ?_⟩
      rw [cellEquilEnergy1D, equilEnergyCell1D_eq_depthCubicLHS, hPN1, hUgN1_val]
      simpa using hhN1_eq
    · have hm1 : 1 ≤ m := by omega
      have hmN : m ≤ N := by omega
      have he_eq : cellEquilEnergy1D g dy yHalf uHalf fc β Z Ug m =
          cellEquilEnergy1D g dy yHalf uHalf fc β Z U m := by
        dsimp only [cellEquilEnergy1D]; rw [hU_int m hm1 hmN, hP_int m hm1 hmN]
      rw [he_eq, hU_int m hm1 hmN]
      exact ⟨hh m hm1 hmN, hhv m hm1 hmN, hhb m hm1 hmN, hu m hm1 hmN, ha m hm1 hmN, he m hm1 hmN⟩

/-! ### 4. Path-Conservative Global Flux Quadratures and Semi-Discrete RHS -/

/-- Cell quadrature $\bm Q_k \approx \int_{C_k} [Q(\bm U) \bm U_y + \bm S(\bm U)]\, \mathrm{d}y$
evaluated via the equilibrium transformation matrix $M(\bm U)$. -/
noncomputable def cellQuadQ1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  let Um := stateUMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k
  let Up := stateUPlus1D g dy yHalf Θ r ε uHalf fc β Z B U (k - 1)
  let Em := equilVecMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k
  let Ep := equilVecPlus1D g dy yHalf Θ r ε uHalf fc β Z B U (k - 1)
  let fk := coriolisBetaPlane fc β (cellCenter1D yHalf dy k)
  flux1D g Um - flux1D g Up -
    (1 / 2 : ℝ) • ((equilMatrix1D Um + equilMatrix1D Up).mulVec (Em - Ep)) +
    (dy * fk * U k 2) • e2Vec1D

/-- Path-conservative interface jump quadrature $\bm Q_{\bm\Psi, k+1/2}$ along the linear segment
in equilibrium variables $\bm E_{k+1/2}(s) = \bm E^-_{k+1/2} + s(\bm E^+_{k+1/2} -
\bm E^-_{k+1/2})$. -/
noncomputable def interfaceJumpQ1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  let Um := stateUMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k
  let Up := stateUPlus1D g dy yHalf Θ r ε uHalf fc β Z B U k
  let Em := equilVecMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k
  let Ep := equilVecPlus1D g dy yHalf Θ r ε uHalf fc β Z B U k
  flux1D g Up - flux1D g Um -
    (1 / 2 : ℝ) • ((equilMatrix1D Up + equilMatrix1D Um).mulVec (Ep - Em))

/-- Left-sided recursive path-conservative global integral $\bm R^-_{k+1/2}$ anchored at
$\bm R^-_{1/2} = \bm 0$ (`k = 0`). -/
noncomputable def discreteR1DMinus (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  fun i ↦ intPrefixSum (fun m ↦
    interfaceJumpQ1D g dy yHalf Θ r ε uHalf fc β Z B U (m - 1) i +
      cellQuadQ1D g dy yHalf Θ r ε uHalf fc β Z B U m i) k

/-- Right-sided recursive path-conservative global integral $\bm R^+_{k+1/2} = \bm R^-_{k+1/2} +
\bm Q_{\bm\Psi, k+1/2}$. -/
noncomputable def discreteR1DPlus (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  discreteR1DMinus g dy yHalf Θ r ε uHalf fc β Z B U k +
    interfaceJumpQ1D g dy yHalf Θ r ε uHalf fc β Z B U k

/-- Exact recursive relations for `discreteR1DMinus` and `discreteR1DPlus`:
$\bm R^-_{1/2} = \bm 0$, $\bm R^+_{1/2} = \bm Q_{\bm\Psi, 1/2}$,
$\bm R^-_{k+1/2} = \bm R^+_{k-1/2} + \bm Q_k$, and
$\bm R^+_{k+1/2} = \bm R^-_{k+1/2} + \bm Q_{\bm\Psi, k+1/2}$. -/
theorem discreteR1D_recurrence (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) :
    discreteR1DMinus g dy yHalf Θ r ε uHalf fc β Z B U 0 = 0 ∧
      discreteR1DPlus g dy yHalf Θ r ε uHalf fc β Z B U 0 =
        interfaceJumpQ1D g dy yHalf Θ r ε uHalf fc β Z B U 0 ∧
      discreteR1DMinus g dy yHalf Θ r ε uHalf fc β Z B U k =
        discreteR1DPlus g dy yHalf Θ r ε uHalf fc β Z B U (k - 1) +
          cellQuadQ1D g dy yHalf Θ r ε uHalf fc β Z B U k ∧
      discreteR1DPlus g dy yHalf Θ r ε uHalf fc β Z B U k =
        discreteR1DMinus g dy yHalf Θ r ε uHalf fc β Z B U k +
          interfaceJumpQ1D g dy yHalf Θ r ε uHalf fc β Z B U k := by
  have h0 : discreteR1DMinus g dy yHalf Θ r ε uHalf fc β Z B U 0 = 0 := by
    ext i; exact intPrefixSum_zero _
  refine ⟨h0, by simp [discreteR1DPlus, h0], ?_, rfl⟩
  ext i; dsimp only [discreteR1DMinus, discreteR1DPlus, Pi.add_apply]
  rw [intPrefixSum_step]; ring

/-- Left-sided discrete global flux $\bm K(\bm U^-_{k+1/2}) = \bm F(\bm U^-_{k+1/2}) -
\bm R^-_{k+1/2}$. -/
noncomputable def discreteK1DMinus (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  flux1D g (stateUMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k) -
    discreteR1DMinus g dy yHalf Θ r ε uHalf fc β Z B U k

/-- Right-sided discrete global flux $\bm K(\bm U^+_{k+1/2}) = \bm F(\bm U^+_{k+1/2}) -
\bm R^+_{k+1/2}$. -/
noncomputable def discreteK1DPlus (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  flux1D g (stateUPlus1D g dy yHalf Θ r ε uHalf fc β Z B U k) -
    discreteR1DPlus g dy yHalf Θ r ε uHalf fc β Z B U k

/-- 1-D WB PCCU numerical flux $\bm{\mathcal{H}}_{k+1/2}$ on `Fin 6 → ℝ`. -/
noncomputable def pccuFlux1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 6 → ℝ :=
  let Um := stateUMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k
  let Up := stateUPlus1D g dy yHalf Θ r ε uHalf fc β Z B U k
  let sP := localSpeedPlus g (Um 0) (velV Um) (magB Um) (Up 0) (velV Up) (magB Up)
  let sM := localSpeedMinus g (Um 0) (velV Um) (magB Um) (Up 0) (velV Up) (magB Up)
  let Hm := augFlux1D (discreteK1DMinus g dy yHalf Θ r ε uHalf fc β Z B U k)
    (velV Um) (bDerivMinus1D Θ dy B k)
  let Hp := augFlux1D (discreteK1DPlus g dy yHalf Θ r ε uHalf fc β Z B U k)
    (velV Up) (bDerivPlus1D Θ dy B k)
  wbPccuFlux sP sM Hm Hp
    (hatStateWMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k)
    (hatStateWPlus1D g dy yHalf Θ r ε uHalf fc β Z B U k)

/-- Semi-discrete 1-D finite-volume evolution operator
$-(\bm{\mathcal{H}}_{k+1/2} - \bm{\mathcal{H}}_{k-1/2}) / \Delta y$ for
$\frac{\mathrm{d}}{\mathrm{d}t} \bar{\bm W}_k$. -/
noncomputable def semiDiscreteRHS1D (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) : Fin 6 → ℝ :=
  fun i ↦ -(pccuFlux1D g dy yHalf Θ r ε uHalf fc β Z B U k i -
    pccuFlux1D g dy yHalf Θ r ε uHalf fc β Z B U (k - 1) i) / dy

/-! ### 5. Well-Balanced Theorem, Two-Root Branch Analysis, and 1-D Examples -/

/-- Discrete 1-D steady-state predicate for moving-water equilibria on a uniform beta-plane grid. -/
def IsDiscreteSteady1D (g dy yHalf uHalf fc β hvEq hbEq eEq uc ac : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) : Prop :=
  (∀ m, 0 < U m 0) ∧ (∀ m, U m 2 = hvEq) ∧ (∀ m, U m 4 = hbEq) ∧ (∀ m, B m = 0) ∧
    (∀ m, cellEquilEnergy1D g dy yHalf uHalf fc β Z U m = eEq) ∧
    (∀ m, velU (U m) = equilProfileU1D hvEq hbEq fc β uc (cellCenter1D yHalf dy m)) ∧
    (∀ m, magA (U m) = equilProfileA1D hvEq hbEq fc β ac (cellCenter1D yHalf dy m))

/-- Discrete 1-D positive lake-at-rest predicate: $\bar{h}_k > 0$, $\bar{h}_k + Z_k \equiv w_0$,
vanishing momenta and magnetic fields, $\bar{B}_k \equiv 0$, and $u_{1/2} = 0$. -/
def IsDiscreteLakeAtRest1D (w₀ uHalf : ℝ) (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) : Prop :=
  uHalf = 0 ∧ (∀ m, 0 < U m 0) ∧ (∀ m, U m 0 + Z m = w₀) ∧ (∀ m, U m 1 = 0) ∧
    (∀ m, U m 2 = 0) ∧ (∀ m, U m 3 = 0) ∧ (∀ m, U m 4 = 0) ∧ (∀ m, B m = 0)

/-- Exact reconstruction of all five equilibrium components and $B^\pm_{k+1/2} = 0$ at any
discrete steady state `IsDiscreteSteady1D` in both $f$-plane and beta-plane regimes. -/
theorem steady_recon_exact {g dy yHalf Θ : ℝ} (r : ℕ) {ε uHalf fc β hvEq hbEq eEq uc ac : ℝ}
    {Z B : ℤ → ℝ} {U : ℤ → Fin 5 → ℝ}
    (hst : IsDiscreteSteady1D g dy yHalf uHalf fc β hvEq hbEq eEq uc ac Z B U)
    (hparam : (β = 0 ∧ 1 ≤ Θ ∧ 0 < dy) ∨ (β ≠ 0 ∧ 0 < ε)) (k : ℤ) :
    hvMinus1D Θ dy U k = hvEq ∧ hvPlus1D Θ dy U k = hvEq ∧
      eMinus1D g dy yHalf Θ uHalf fc β Z U k = eEq ∧
      ePlus1D g dy yHalf Θ uHalf fc β Z U k = eEq ∧
      hbMinus1D dy (fun m ↦ U m 4) B k = hbEq ∧
      hbPlus1D dy (fun m ↦ U m 4) B k = hbEq ∧
      bDerivMinus1D Θ dy B k = 0 ∧ bDerivPlus1D Θ dy B k = 0 ∧
      uMinus1D Θ dy r ε β U k =
        equilProfileU1D hvEq hbEq fc β uc (cellInterface1D yHalf dy k) ∧
      uPlus1D Θ dy r ε β U k =
        equilProfileU1D hvEq hbEq fc β uc (cellInterface1D yHalf dy k) ∧
      aMinus1D Θ dy r ε β U k =
        equilProfileA1D hvEq hbEq fc β ac (cellInterface1D yHalf dy k) ∧
      aPlus1D Θ dy r ε β U k =
        equilProfileA1D hvEq hbEq fc β ac (cellInterface1D yHalf dy k) ∧
      equilVecPlus1D g dy yHalf Θ r ε uHalf fc β Z B U k =
        equilVecMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k := by
  obtain ⟨_, hhv, hhb, hB, he, hu, ha⟩ := hst
  have hhb_rec := hbRecon1D_eq_of_divFree dy hbEq hhb hB k
  have hu_rec := velOrMag1D_exact_coriolisProfile (yHalf := yHalf) r (fc := fc) (β := β)
    (ψ := fun m ↦ velU (U m)) (c₀ := uc) (c₁ := hvEq ^ 2 / (hvEq ^ 2 - hbEq ^ 2))
    (fun m ↦ by rw [hu m, equilProfileU1D_apply]; ring) hparam k
  have ha_rec := velOrMag1D_exact_coriolisProfile (yHalf := yHalf) r (fc := fc) (β := β)
    (ψ := fun m ↦ magA (U m)) (c₀ := ac) (c₁ := hvEq * hbEq / (hvEq ^ 2 - hbEq ^ 2))
    (fun m ↦ by rw [ha m, equilProfileA1D_apply]; ring) hparam k
  have hhvM : hvMinus1D Θ dy U k = hvEq := by
    simp [hvMinus1D, show (fun m ↦ U m 2) = fun _ ↦ hvEq from funext hhv]
  have hhvP : hvPlus1D Θ dy U k = hvEq := by
    simp [hvPlus1D, show (fun m ↦ U m 2) = fun _ ↦ hvEq from funext hhv]
  have heM : eMinus1D g dy yHalf Θ uHalf fc β Z U k = eEq := by
    simp [eMinus1D, show cellEquilEnergy1D g dy yHalf uHalf fc β Z U = fun _ ↦ eEq from funext he]
  have heP : ePlus1D g dy yHalf Θ uHalf fc β Z U k = eEq := by
    simp [ePlus1D, show cellEquilEnergy1D g dy yHalf uHalf fc β Z U = fun _ ↦ eEq from funext he]
  have hBM : bDerivMinus1D Θ dy B k = 0 := by
    simp [bDerivMinus1D, show B = fun _ ↦ 0 from funext hB]
  have hBP : bDerivPlus1D Θ dy B k = 0 := by
    simp [bDerivPlus1D, show B = fun _ ↦ 0 from funext hB]
  have huM : uMinus1D Θ dy r ε β U k =
      equilProfileU1D hvEq hbEq fc β uc (cellInterface1D yHalf dy k) := by
    rw [uMinus1D, hu_rec.1, equilProfileU1D_apply]; ring
  have huP : uPlus1D Θ dy r ε β U k =
      equilProfileU1D hvEq hbEq fc β uc (cellInterface1D yHalf dy k) := by
    rw [uPlus1D, hu_rec.2, equilProfileU1D_apply]; ring
  have haM : aMinus1D Θ dy r ε β U k =
      equilProfileA1D hvEq hbEq fc β ac (cellInterface1D yHalf dy k) := by
    rw [aMinus1D, ha_rec.1, equilProfileA1D_apply]; ring
  have haP : aPlus1D Θ dy r ε β U k =
      equilProfileA1D hvEq hbEq fc β ac (cellInterface1D yHalf dy k) := by
    rw [aPlus1D, ha_rec.2, equilProfileA1D_apply]; ring
  refine ⟨hhvM, hhvP, heM, heP, hhb_rec.1, hhb_rec.2, hBM, hBP, huM, huP, haM, haP, ?_⟩
  simp [equilVecPlus1D, equilVecMinus1D, hhvM, hhvP, heM, heP, hhb_rec.1, hhb_rec.2,
    huM, huP, haM, haP]

private lemma discreteK1D_jump_eq (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) :
    discreteK1DPlus g dy yHalf Θ r ε uHalf fc β Z B U k -
      discreteK1DMinus g dy yHalf Θ r ε uHalf fc β Z B U k =
    (1 / 2 : ℝ) • ((equilMatrix1D (stateUPlus1D g dy yHalf Θ r ε uHalf fc β Z B U k) +
      equilMatrix1D (stateUMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k)).mulVec
      (equilVecPlus1D g dy yHalf Θ r ε uHalf fc β Z B U k -
        equilVecMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k)) := by
  ext i
  simp only [discreteK1DPlus, discreteK1DMinus, discreteR1DPlus, interfaceJumpQ1D,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma discreteK1D_cell_eq (g dy yHalf Θ : ℝ) (r : ℕ) (ε uHalf fc β : ℝ)
    (Z B : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ) (k : ℤ) :
    discreteK1DMinus g dy yHalf Θ r ε uHalf fc β Z B U k -
      discreteK1DPlus g dy yHalf Θ r ε uHalf fc β Z B U (k - 1) =
    (1 / 2 : ℝ) • ((equilMatrix1D (stateUMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k) +
      equilMatrix1D (stateUPlus1D g dy yHalf Θ r ε uHalf fc β Z B U (k - 1))).mulVec
      (equilVecMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k -
        equilVecPlus1D g dy yHalf Θ r ε uHalf fc β Z B U (k - 1))) -
    (dy * coriolisBetaPlane fc β (cellCenter1D yHalf dy k) * U k 2) • e2Vec1D := by
  have hrec := (discreteR1D_recurrence g dy yHalf Θ r ε uHalf fc β Z B U k).2.2.1
  ext i
  simp only [discreteK1DMinus, discreteK1DPlus, hrec, cellQuadQ1D,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Globalized flux constancy $\bm K(\bm U^+_{k+1/2}) = \bm K(\bm U^-_{k+1/2}) =
\bm K(\bm U^+_{k-1/2})$ at every discrete steady state with $(h v)_{\mathrm{eq}}^2 \neq
(h b)_{\mathrm{eq}}^2$. -/
theorem discreteK1D_const_of_steady {g dy yHalf Θ : ℝ} (r : ℕ)
    {ε uHalf fc β hvEq hbEq eEq uc ac : ℝ} {Z B : ℤ → ℝ} {U : ℤ → Fin 5 → ℝ}
    (hst : IsDiscreteSteady1D g dy yHalf uHalf fc β hvEq hbEq eEq uc ac Z B U)
    (hdet : hvEq ^ 2 - hbEq ^ 2 ≠ 0)
    (hparam : (β = 0 ∧ 1 ≤ Θ ∧ 0 < dy) ∨ (β ≠ 0 ∧ 0 < ε)) (k : ℤ) :
    discreteK1DPlus g dy yHalf Θ r ε uHalf fc β Z B U k =
      discreteK1DMinus g dy yHalf Θ r ε uHalf fc β Z B U k ∧
    discreteK1DMinus g dy yHalf Θ r ε uHalf fc β Z B U k =
      discreteK1DPlus g dy yHalf Θ r ε uHalf fc β Z B U (k - 1) := by
  have hrec_k := steady_recon_exact r hst hparam k
  have hrec_km1 := steady_recon_exact r hst hparam (k - 1)
  constructor
  · rw [← sub_eq_zero, discreteK1D_jump_eq, hrec_k.2.2.2.2.2.2.2.2.2.2.2.2, sub_self,
      Matrix.mulVec_zero, smul_zero]
  · rw [← sub_eq_zero, discreteK1D_cell_eq]
    set yk := cellInterface1D yHalf dy k
    set ykm1 := cellInterface1D yHalf dy (k - 1)
    have hPhi : (fc * yk + β / 2 * yk ^ 2) - (fc * ykm1 + β / 2 * ykm1 ^ 2) =
        dy * coriolisBetaPlane fc β (cellCenter1D yHalf dy k) := by
      dsimp only [yk, ykm1]
      rw [coriolisBetaPlane_apply, cellInterface1D_def, cellInterface1D_def, cellCenter1D_def]
      push_cast; ring
    have hdE : equilVecMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k -
        equilVecPlus1D g dy yHalf Θ r ε uHalf fc β Z B U (k - 1) =
        vec5 0 (hvEq ^ 2 / (hvEq ^ 2 - hbEq ^ 2) *
            (dy * coriolisBetaPlane fc β (cellCenter1D yHalf dy k))) 0
          (hvEq * hbEq / (hvEq ^ 2 - hbEq ^ 2) *
            (dy * coriolisBetaPlane fc β (cellCenter1D yHalf dy k))) 0 := by
      ext i
      simp only [equilVecMinus1D, equilVecPlus1D, Pi.sub_apply, hrec_k.1, hrec_km1.2.1,
        hrec_k.2.2.1, hrec_km1.2.2.2.1, hrec_k.2.2.2.2.1, hrec_km1.2.2.2.2.2.1,
        hrec_k.2.2.2.2.2.2.2.2.1, hrec_km1.2.2.2.2.2.2.2.2.2.1,
        hrec_k.2.2.2.2.2.2.2.2.2.2.1, hrec_km1.2.2.2.2.2.2.2.2.2.2.2.1,
        equilProfileU1D_apply, equilProfileA1D_apply]
      fin_cases i
      · change equilVec1D _ _ _ _ _ 0 - equilVec1D _ _ _ _ _ 0 = vec5 _ _ _ _ _ 0
        rw [equilVec1D_zero, equilVec1D_zero, vec5_zero, sub_self]
      · change equilVec1D _ _ _ _ _ 1 - equilVec1D _ _ _ _ _ 1 = vec5 _ _ _ _ _ 1
        rw [equilVec1D_one, equilVec1D_one, vec5_one, ← hPhi]; ring
      · change equilVec1D _ _ _ _ _ 2 - equilVec1D _ _ _ _ _ 2 = vec5 _ _ _ _ _ 2
        rw [equilVec1D_two, equilVec1D_two, vec5_two, sub_self]
      · change equilVec1D _ _ _ _ _ 3 - equilVec1D _ _ _ _ _ 3 = vec5 _ _ _ _ _ 3
        rw [equilVec1D_three, equilVec1D_three, vec5_three, ← hPhi]; ring
      · change equilVec1D _ _ _ _ _ 4 - equilVec1D _ _ _ _ _ 4 = vec5 _ _ _ _ _ 4
        rw [equilVec1D_four, equilVec1D_four, vec5_four, sub_self]
    have hUm2 : stateUMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k 2 = hvEq := by
      simpa [stateUMinus1D] using hrec_k.1
    have hUm4 : stateUMinus1D g dy yHalf Θ r ε uHalf fc β Z B U k 4 = hbEq := by
      simpa [stateUMinus1D] using hrec_k.2.2.2.2.1
    have hUp2 : stateUPlus1D g dy yHalf Θ r ε uHalf fc β Z B U (k - 1) 2 = hvEq := by
      simpa [stateUPlus1D] using hrec_km1.2.1
    have hUp4 : stateUPlus1D g dy yHalf Θ r ε uHalf fc β Z B U (k - 1) 4 = hbEq := by
      simpa [stateUPlus1D] using hrec_km1.2.2.2.2.2.1
    rw [hdE, Matrix.add_mulVec, equilMatrix1D_mulVec, equilMatrix1D_mulVec, hst.2.1 k]
    ext i; fin_cases i <;> simp [hUm2, hUm4, hUp2, hUp4] <;> field_simp [hdet] <;> ring

/-- Well-balanced preservation of general moving-water discrete steady states whenever
$(h v)_{\mathrm{eq}}^2 \neq (h b)_{\mathrm{eq}}^2$, interface wave speeds are nondegenerate
($h^- > 0 \lor h^+ > 0$), and the modified diffusion cubics select matching branches
($\widehat{h}^- = \widehat{h}^+$) at $y_{k\pm 1/2}$. -/
theorem semiDiscreteRHS1D_eq_zero_of_steady {g dy yHalf Θ : ℝ} (r : ℕ)
    {ε uHalf fc β hvEq hbEq eEq uc ac : ℝ} {Z B : ℤ → ℝ} {U : ℤ → Fin 5 → ℝ}
    (hg : 0 < g) (hst : IsDiscreteSteady1D g dy yHalf uHalf fc β hvEq hbEq eEq uc ac Z B U)
    (hdet : hvEq ^ 2 - hbEq ^ 2 ≠ 0)
    (hparam : (β = 0 ∧ 1 ≤ Θ ∧ 0 < dy) ∨ (β ≠ 0 ∧ 0 < ε)) {k : ℤ}
    (hh_km1 : 0 < hMinus1D g dy yHalf Θ uHalf fc β Z B U (k - 1) ∨
      0 < hPlus1D g dy yHalf Θ uHalf fc β Z B U (k - 1))
    (hh_k : 0 < hMinus1D g dy yHalf Θ uHalf fc β Z B U k ∨
      0 < hPlus1D g dy yHalf Θ uHalf fc β Z B U k)
    (hHat_km1 : hHatMinus1D g dy yHalf Θ uHalf fc β Z B U (k - 1) =
      hHatPlus1D g dy yHalf Θ uHalf fc β Z B U (k - 1))
    (hHat_k : hHatMinus1D g dy yHalf Θ uHalf fc β Z B U k =
      hHatPlus1D g dy yHalf Θ uHalf fc β Z B U k) :
    semiDiscreteRHS1D g dy yHalf Θ r ε uHalf fc β Z B U k = 0 := by
  have hK_k := discreteK1D_const_of_steady r hst hdet hparam k
  have hK_km1 := discreteK1D_const_of_steady r hst hdet hparam (k - 1)
  set K₀ := discreteK1DMinus g dy yHalf Θ r ε uHalf fc β Z B U k
  have hpccu (j : ℤ)
      (hKjM : discreteK1DMinus g dy yHalf Θ r ε uHalf fc β Z B U j = K₀)
      (hKjP : discreteK1DPlus g dy yHalf Θ r ε uHalf fc β Z B U j = K₀)
      (hhj : 0 < hMinus1D g dy yHalf Θ uHalf fc β Z B U j ∨
        0 < hPlus1D g dy yHalf Θ uHalf fc β Z B U j)
      (hHatj : hHatMinus1D g dy yHalf Θ uHalf fc β Z B U j =
        hHatPlus1D g dy yHalf Θ uHalf fc β Z B U j) :
      pccuFlux1D g dy yHalf Θ r ε uHalf fc β Z B U j = augState1D K₀ 0 := by
    have hrj := steady_recon_exact r hst hparam j
    let Um := stateUMinus1D g dy yHalf Θ r ε uHalf fc β Z B U j
    let Up := stateUPlus1D g dy yHalf Θ r ε uHalf fc β Z B U j
    have hhj' : 0 < Um 0 ∨ 0 < Up 0 := by simpa [Um, Up, stateUMinus1D, stateUPlus1D] using hhj
    have hs := (localSpeedPlus_sub_localSpeedMinus_pos hg hhj'
      (velV Um) (magB Um) (velV Up) (magB Up)).ne'
    have hWhat : hatStateWMinus1D g dy yHalf Θ r ε uHalf fc β Z B U j =
        hatStateWPlus1D g dy yHalf Θ r ε uHalf fc β Z B U j := by
      simp [hatStateWMinus1D, hatStateWPlus1D, hHatj, hrj.1, hrj.2.1, hrj.2.2.2.2.1,
        hrj.2.2.2.2.2.1, hrj.2.2.2.2.2.2.1, hrj.2.2.2.2.2.2.2.1, hrj.2.2.2.2.2.2.2.2.1,
        hrj.2.2.2.2.2.2.2.2.2.1, hrj.2.2.2.2.2.2.2.2.2.2.1, hrj.2.2.2.2.2.2.2.2.2.2.2.1]
    exact wbPccuFlux_eq_of_steady hs
      (by simp [augFlux1D_def, hKjM, hrj.2.2.2.2.2.2.1])
      (by simp [augFlux1D_def, hKjP, hrj.2.2.2.2.2.2.2.1]) hWhat
  ext i; simp only [semiDiscreteRHS1D, hpccu k rfl hK_k.1 hh_k hHat_k,
    hpccu (k - 1) (hK_km1.1.symm.trans hK_k.2.symm) hK_k.2.symm hh_km1 hHat_km1,
    sub_self, neg_zero, zero_div, Pi.zero_apply]

/-- Unconditional 6-component well-balancedness of the 1-D WB PCCU scheme for all sub-Alfvénic
moving-water discrete steady states ($|(h v)_{\mathrm{eq}}| < |(h b)_{\mathrm{eq}}|$, $g > 0$). -/
theorem semiDiscreteRHS1D_eq_zero_of_subAlfvenic_steady {g dy yHalf Θ : ℝ} (r : ℕ)
    {ε uHalf fc β hvEq hbEq eEq uc ac : ℝ} {Z B : ℤ → ℝ} {U : ℤ → Fin 5 → ℝ}
    (hg : 0 < g) (hsub : hvEq ^ 2 < hbEq ^ 2)
    (hst : IsDiscreteSteady1D g dy yHalf uHalf fc β hvEq hbEq eEq uc ac Z B U)
    (hparam : (β = 0 ∧ 1 ≤ Θ ∧ 0 < dy) ∨ (β ≠ 0 ∧ 0 < ε)) (k : ℤ) :
    semiDiscreteRHS1D g dy yHalf Θ r ε uHalf fc β Z B U k = 0 := by
  have hC : hvEq ^ 2 - hbEq ^ 2 < 0 := sub_neg.mpr hsub
  have hcubes (j : ℤ) : 0 < hMinus1D g dy yHalf Θ uHalf fc β Z B U j ∧
      hHatMinus1D g dy yHalf Θ uHalf fc β Z B U j =
        hHatPlus1D g dy yHalf Θ uHalf fc β Z B U j := by
    have hrj := steady_recon_exact r hst hparam j
    refine ⟨?_, ?_⟩
    · dsimp only [hMinus1D]
      rw [hrj.1, hrj.2.2.2.2.1]
      exact ((isPositiveDepthRoot_iff _ _ _ _ _ _).mp (solveDepthCubic_pos_of_neg hC hg _ _ _ _)).1
    · dsimp only [hHatMinus1D, hHatPlus1D]
      rw [hrj.1, hrj.2.1, hrj.2.2.1, hrj.2.2.2.1, hrj.2.2.2.2.1, hrj.2.2.2.2.2.1]
      exact solveDepthCubic_indep_hRef_of_neg hC hg _ _ _ _ _
  exact semiDiscreteRHS1D_eq_zero_of_steady r hg hst hC.ne hparam
    (Or.inl (hcubes (k - 1)).1) (Or.inl (hcubes k).1) (hcubes (k - 1)).2 (hcubes k).2

/-- Exact 6-component well-balancedness of the 1-D WB PCCU scheme on positive lake-at-rest steady
states whenever reconstructed interface topographies remain submerged ($Z^\pm_{j+1/2} < w_0$). -/
theorem semiDiscreteRHS1D_eq_zero_of_lakeAtRest {g dy yHalf Θ : ℝ} (r : ℕ)
    {ε uHalf fc β w₀ : ℝ} {Z B : ℤ → ℝ} {U : ℤ → Fin 5 → ℝ}
    (hg : 0 < g) (hlr : IsDiscreteLakeAtRest1D w₀ uHalf Z B U)
    (hparam : β = 0 ∨ (β ≠ 0 ∧ 0 < ε)) {k : ℤ}
    (hZ_km1 : zMinus1D Θ dy Z (k - 1) < w₀ ∧ zPlus1D Θ dy Z (k - 1) < w₀)
    (hZ_k : zMinus1D Θ dy Z k < w₀ ∧ zPlus1D Θ dy Z k < w₀) :
    semiDiscreteRHS1D g dy yHalf Θ r ε uHalf fc β Z B U k = 0 := by
  obtain ⟨rfl, hh, hw, hu1, hu2, hu3, hu4, hB⟩ := hlr
  have hvel : (fun m ↦ velU (U m)) = fun _ ↦ 0 := funext fun m ↦ by simp [hu1 m]
  have hmag : (fun m ↦ magA (U m)) = fun _ ↦ 0 := funext fun m ↦ by simp [hu3 m]
  have hEcell : cellEquilEnergy1D g dy yHalf 0 fc β Z U = fun _ ↦ g * w₀ := funext fun m ↦ by
    simp [cellEquilEnergy1D, cellCoriolisP1D, hu1, hu2 m, hu4 m, hw m]
  have hrec0 (j : ℤ) : hvMinus1D Θ dy U j = 0 ∧ hvPlus1D Θ dy U j = 0 ∧
      hbMinus1D dy (fun m ↦ U m 4) B j = 0 ∧ hbPlus1D dy (fun m ↦ U m 4) B j = 0 ∧
      bDerivMinus1D Θ dy B j = 0 ∧ bDerivPlus1D Θ dy B j = 0 ∧
      eMinus1D g dy yHalf Θ 0 fc β Z U j = g * w₀ ∧ ePlus1D g dy yHalf Θ 0 fc β Z U j = g * w₀ ∧
      uMinus1D Θ dy r ε β U j = 0 ∧ uPlus1D Θ dy r ε β U j = 0 ∧
      aMinus1D Θ dy r ε β U j = 0 ∧ aPlus1D Θ dy r ε β U j = 0 ∧
      interfaceCoriolisP1D dy yHalf fc β U j = 0 := by
    have hzero : velOrMagMinus1D Θ dy r ε β (fun _ ↦ 0) j = 0 ∧
        velOrMagPlus1D Θ dy r ε β (fun _ ↦ 0) j = 0 := by
      rcases hparam with rfl | ⟨hβ, hε⟩
      · simp [velOrMagMinus1D, velOrMagPlus1D]
      · simp only [velOrMagMinus1D, velOrMagPlus1D, hβ, ↓reduceIte]
        have hq (m : ℤ) : (0 : ℝ) = 0 + 0 * (0 + ((m : ℝ) + 1 / 2) * dy) +
            0 * (0 + ((m : ℝ) + 1 / 2) * dy) ^ 2 := by ring
        rw [wenoZ5InterpMinus_quadratic r hε 0 dy 0 0 0 hq j,
          wenoZ5InterpPlus_quadratic r hε 0 dy 0 0 0 hq j]; simp
    refine ⟨by simp [hvMinus1D, show (fun m ↦ U m 2) = fun _ ↦ 0 from funext hu2],
      by simp [hvPlus1D, show (fun m ↦ U m 2) = fun _ ↦ 0 from funext hu2],
      by simp [hbMinus1D, hu4, hB], by simp [hbPlus1D, hu4, hB],
      by simp [bDerivMinus1D, show B = fun _ ↦ 0 from funext hB],
      by simp [bDerivPlus1D, show B = fun _ ↦ 0 from funext hB],
      by simp [eMinus1D, hEcell], by simp [ePlus1D, hEcell],
      by rw [uMinus1D, hvel]; exact hzero.1, by rw [uPlus1D, hvel]; exact hzero.2,
      by rw [aMinus1D, hmag]; exact hzero.1, by rw [aPlus1D, hmag]; exact hzero.2,
      by simp [interfaceCoriolisP1D, hu1]⟩
  have hEqVec (j : ℤ) : equilVecMinus1D g dy yHalf Θ r ε 0 fc β Z B U j =
      vec5 0 0 (g * w₀) 0 0 ∧ equilVecPlus1D g dy yHalf Θ r ε 0 fc β Z B U j =
        vec5 0 0 (g * w₀) 0 0 := by
    obtain ⟨h1, h2, h3, h4, _, _, h7, h8, h9, h10, h11, h12, _⟩ := hrec0 j
    exact ⟨by simp [equilVecMinus1D, equilVec1D_def, h1, h3, h7, h9, h11],
      by simp [equilVecPlus1D, equilVec1D_def, h2, h4, h8, h10, h12]⟩
  have hKjump (j : ℤ) : discreteK1DPlus g dy yHalf Θ r ε 0 fc β Z B U j =
      discreteK1DMinus g dy yHalf Θ r ε 0 fc β Z B U j := by
    rw [← sub_eq_zero, discreteK1D_jump_eq, (hEqVec j).1, (hEqVec j).2, sub_self,
      Matrix.mulVec_zero, smul_zero]
  have hKcell : discreteK1DMinus g dy yHalf Θ r ε 0 fc β Z B U k =
      discreteK1DPlus g dy yHalf Θ r ε 0 fc β Z B U (k - 1) := by
    rw [← sub_eq_zero, discreteK1D_cell_eq, (hEqVec k).1, (hEqVec (k - 1)).2, sub_self,
      Matrix.mulVec_zero, smul_zero, hu2 k, mul_zero, zero_smul, sub_zero]
  set K₀ := discreteK1DMinus g dy yHalf Θ r ε 0 fc β Z B U k
  have hpccu (j : ℤ) (hZ : zMinus1D Θ dy Z j < w₀ ∧ zPlus1D Θ dy Z j < w₀)
      (hKjM : discreteK1DMinus g dy yHalf Θ r ε 0 fc β Z B U j = K₀)
      (hKjP : discreteK1DPlus g dy yHalf Θ r ε 0 fc β Z B U j = K₀) :
      pccuFlux1D g dy yHalf Θ r ε 0 fc β Z B U j = augState1D K₀ 0 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hrec0 j
    have hhM : 0 < hMinus1D g dy yHalf Θ 0 fc β Z B U j := by
      dsimp only [hMinus1D]; rw [h1, h3, h7, h13, show (0 : ℝ) ^ 2 - 0 ^ 2 = 0 by ring]
      exact ((isPositiveDepthRoot_iff _ _ _ _ _ _).mp (solveDepthCubic_eq_of_existsUnique
        (existsUnique_isPositiveDepthRoot_zero hg
          (by linarith [mul_lt_mul_of_pos_left hZ.1 hg]))
        (hBreveMinus1D Θ dy Z U j) (hBreveMinus1D Θ dy Z U j)).2).1
    have hHat : hHatMinus1D g dy yHalf Θ 0 fc β Z B U j =
        hHatPlus1D g dy yHalf Θ 0 fc β Z B U j := by
      dsimp only [hHatMinus1D, hHatPlus1D]
      rw [h1, h2, h3, h4, h7, h8, h13, show (0 : ℝ) ^ 2 - 0 ^ 2 = 0 by ring]
      have hzMid : zMid1D Θ dy Z j < w₀ := by dsimp [zMid1D]; linarith [hZ.1, hZ.2]
      exact (solveDepthCubic_eq_of_existsUnique (existsUnique_isPositiveDepthRoot_zero hg
        (by linarith [mul_lt_mul_of_pos_left hzMid hg]))
        (hBreveMinus1D Θ dy Z U j) (hBrevePlus1D Θ dy Z U j)).1
    let Um := stateUMinus1D g dy yHalf Θ r ε 0 fc β Z B U j
    let Up := stateUPlus1D g dy yHalf Θ r ε 0 fc β Z B U j
    have hhM' : 0 < Um 0 ∨ 0 < Up 0 := Or.inl (by simpa [Um, stateUMinus1D] using hhM)
    have hs := (localSpeedPlus_sub_localSpeedMinus_pos hg hhM'
      (velV Um) (magB Um) (velV Up) (magB Up)).ne'
    exact wbPccuFlux_eq_of_steady hs (by simp [augFlux1D_def, hKjM, h5])
      (by simp [augFlux1D_def, hKjP, h6])
      (by simp [hatStateWMinus1D, hatStateWPlus1D, hHat, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12])
  ext i; simp only [semiDiscreteRHS1D, hpccu k hZ_k rfl (hKjump k),
    hpccu (k - 1) hZ_km1 ((hKjump (k - 1)).symm.trans hKcell.symm) hKcell.symm,
    sub_self, neg_zero, zero_div, Pi.zero_apply]

/-- Super-Alfvénic two-root branch discrepancy for the modified cubic equation `(2.20)`
(`\label{2.44}`): with $g = 1$, $f \equiv 0$, $u \equiv 0$, $a \equiv 0$,
$(h v)_{\mathrm{eq}} = 9 / 4$, $(h b)_{\mathrm{eq}} = 3 / 4$, $E_{\mathrm{eq}} = 200$,
$\Delta y = 1$, and $\Theta = 13 / 10$, the single-branch positive-depth steady state
$\bar{h}_m = 2$ ($m \le 2$), $\bar{h}_3 = 10$, $\bar{h}_m = 100$ ($m \ge 4$) over positive
non-affine topography $Z_m = 200 - \bar{h}_m - \frac{9}{4 \bar{h}_m^2} > 0$ satisfies
$\bar{h}_m > h_{\mathrm{crit}}$ for all $m \in \mathbb{Z}$ and equal reconstructed equilibrium
variables at $k = 2$, yet $\widehat{h}^-_{5/2} \neq \widehat{h}^+_{5/2}$ and
`semiDiscreteRHS1D ... 2 ≠ 0`. -/
theorem exists_superAlfvenic_eq244_branch_discrepancy :
    ∃ (Z : ℤ → ℝ) (U : ℤ → Fin 5 → ℝ),
      (∀ m, 0 < Z m) ∧
      (∀ m, depthCrit ((9 / 4 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2) 1 < U m 0) ∧
      IsDiscreteSteady1D 1 1 0 0 0 0 (9 / 4) (3 / 4) 200 0 0 Z (fun _ ↦ 0) U ∧
      hvMinus1D (13 / 10) 1 U 2 = 9 / 4 ∧ hvPlus1D (13 / 10) 1 U 2 = 9 / 4 ∧
      hbMinus1D 1 (fun m ↦ U m 4) (fun _ ↦ 0) 2 = 3 / 4 ∧
      hbPlus1D 1 (fun m ↦ U m 4) (fun _ ↦ 0) 2 = 3 / 4 ∧
      eMinus1D 1 1 0 (13 / 10) 0 0 0 Z U 2 = 200 ∧
      ePlus1D 1 1 0 (13 / 10) 0 0 0 Z U 2 = 200 ∧
      hHatMinus1D 1 1 0 (13 / 10) 0 0 0 Z (fun _ ↦ 0) U 2 ≠
        hHatPlus1D 1 1 0 (13 / 10) 0 0 0 Z (fun _ ↦ 0) U 2 ∧
      hatStateWMinus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2 0 ≠
        hatStateWPlus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2 0 ∧
      semiDiscreteRHS1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2 ≠ 0 := by
  let hCell : ℤ → ℝ := fun m ↦ if m ≤ 2 then 2 else if m = 3 then 10 else 100
  let Z : ℤ → ℝ := fun m ↦ 200 - hCell m - 9 / (4 * hCell m ^ 2)
  let U : ℤ → Fin 5 → ℝ := fun m ↦ vec5 (hCell m) 0 (9 / 4) 0 (3 / 4)
  let C₀ : ℝ := (9 / 4 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2
  have hZpos (m : ℤ) : 0 < Z m := by dsimp only [Z, hCell]; split_ifs <;> norm_num
  have hc_lt2 : depthCrit C₀ 1 < 2 := by
    obtain ⟨_, hpow⟩ := depthCrit_pos_and_pow_three (C := C₀) (g := 1)
      (by dsimp [C₀]; norm_num) (by norm_num)
    by_contra hle; push Not at hle
    have h8 : (2 : ℝ) ^ 3 ≤ depthCrit C₀ 1 ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
    dsimp only [C₀] at hpow h8; linarith
  have hSubcrit (m : ℤ) : depthCrit C₀ 1 < U m 0 :=
    hc_lt2.trans_le (by dsimp only [U, hCell]; rw [vec5_zero]; split_ifs <;> norm_num)
  have hst : IsDiscreteSteady1D 1 1 0 0 0 0 (9 / 4) (3 / 4) 200 0 0 Z (fun _ ↦ 0) U := by
    refine ⟨fun m ↦ ?_, fun m ↦ by simp [U], fun m ↦ by simp [U], fun _ ↦ rfl, fun m ↦ ?_,
      fun m ↦ by simp [U], fun m ↦ by simp [U]⟩
    · simp only [U, hCell, vec5_zero]; split_ifs <;> norm_num
    · have hvel : (fun n ↦ velU (U n)) = fun _ ↦ 0 := funext fun _ ↦ by simp [U]
      dsimp only [cellEquilEnergy1D, cellCoriolisP1D]
      rw [hvel, coriolisTrapP1D_zero_vel, equilEnergyCell1D_def]
      simp only [U, Z, hCell, vec5_zero, vec5_two, vec5_four]
      split_ifs <;> norm_num
  have hparam : ((0 : ℝ) = 0 ∧ (1 : ℝ) ≤ 13 / 10 ∧ (0 : ℝ) < 1) ∨ ((0 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1) :=
    Or.inl ⟨rfl, by norm_num, by norm_num⟩
  obtain ⟨hhvM1, hhvP1, heM1, heP1, hhbM1, hhbP1, hBM1, hBP1, -⟩ :=
    steady_recon_exact (Θ := 13 / 10) 2 (ε := 1) hst hparam 1
  obtain ⟨hhvM2, hhvP2, heM2, heP2, hhbM2, hhbP2, hBM2, hBP2, huM2, huP2, haM2, haP2, -⟩ :=
    steady_recon_exact (Θ := 13 / 10) 2 (ε := 1) hst hparam 2
  have hP0 (j : ℤ) : interfaceCoriolisP1D 1 0 0 0 U j = 0 := by simp [interfaceCoriolisP1D, U]
  have hRoot2 : IsPositiveDepthRoot C₀ 1 (3159 / 16) 0 200 2 :=
    (isPositiveDepthRoot_iff _ _ _ _ _ _).mpr
      ⟨by norm_num, by rw [depthCubicLHS_def]; norm_num [C₀]⟩
  have hzM1 : zMinus1D (13 / 10) 1 Z 1 = 3159 / 16 := by
    dsimp only [zMinus1D]; rw [reconMinus1D_def, genMinmodSlope1D_def, minmod3_def]
    norm_num [Z, hCell]
  have hzP1 : zPlus1D (13 / 10) 1 Z 1 = 3159 / 16 := by
    dsimp only [zPlus1D]; rw [reconPlus1D_def, genMinmodSlope1D_def, minmod3_def]
    norm_num [Z, hCell]
  have hzMid1 : zMid1D (13 / 10) 1 Z 1 = 3159 / 16 := by dsimp [zMid1D]; linarith
  have hBreveM1 : hBreveMinus1D (13 / 10) 1 Z U 1 = 2 := by
    dsimp only [hBreveMinus1D]; rw [hzM1, reconMinus1D_def, genMinmodSlope1D_def, minmod3_def]
    norm_num [U, Z, hCell]
  have hBreveP1 : hBrevePlus1D (13 / 10) 1 Z U 1 = 2 := by
    dsimp only [hBrevePlus1D]; rw [hzP1, reconPlus1D_def, genMinmodSlope1D_def, minmod3_def]
    norm_num [U, Z, hCell]
  have hhM1 : hMinus1D 1 1 0 (13 / 10) 0 0 0 Z (fun _ ↦ 0) U 1 = 2 := by
    dsimp only [hMinus1D]; rw [hhvM1, hhbM1, hzM1, hP0 1, heM1, hBreveM1]
    exact solveDepthCubic_eq_self (by norm_num) hRoot2
  have hHatM1 : hHatMinus1D 1 1 0 (13 / 10) 0 0 0 Z (fun _ ↦ 0) U 1 = 2 := by
    dsimp only [hHatMinus1D]; rw [hhvM1, hhbM1, hzMid1, hP0 1, heM1, hBreveM1]
    exact solveDepthCubic_eq_self (by norm_num) hRoot2
  have hHatP1 : hHatPlus1D 1 1 0 (13 / 10) 0 0 0 Z (fun _ ↦ 0) U 1 = 2 := by
    dsimp only [hHatPlus1D]; rw [hhvP1, hhbP1, hzMid1, hP0 1, heP1, hBreveP1]
    exact solveDepthCubic_eq_self (by norm_num) hRoot2
  have hzM2 : zMinus1D (13 / 10) 1 Z 2 = 3159 / 16 := by
    dsimp only [zMinus1D]; rw [reconMinus1D_def, genMinmodSlope1D_def, minmod3_def]
    norm_num [Z, hCell]
  have hzP2 : zPlus1D (13 / 10) 1 Z 2 = 389653 / 2000 := by
    dsimp only [zPlus1D]; rw [reconPlus1D_def, genMinmodSlope1D_def, minmod3_def]
    norm_num [Z, hCell]
  have hzMid2 : zMid1D (13 / 10) 1 Z 2 = 49033 / 250 := by dsimp [zMid1D]; linarith
  have hBreveM2 : hBreveMinus1D (13 / 10) 1 Z U 2 = 2 := by
    dsimp only [hBreveMinus1D]; rw [hzM2, reconMinus1D_def, genMinmodSlope1D_def, minmod3_def]
    norm_num [U, Z, hCell]
  have hBreveP2 : 5 < hBrevePlus1D (13 / 10) 1 Z U 2 := by
    dsimp only [hBrevePlus1D]; rw [hzP2, reconPlus1D_def, genMinmodSlope1D_def, minmod3_def]
    norm_num [U, Z, hCell]
  have hhM2 : hMinus1D 1 1 0 (13 / 10) 0 0 0 Z (fun _ ↦ 0) U 2 = 2 := by
    dsimp only [hMinus1D]; rw [hhvM2, hhbM2, hzM2, hP0 2, heM2, hBreveM2]
    exact solveDepthCubic_eq_self (by norm_num) hRoot2
  obtain ⟨r₁, hr₁_mem, hr₁⟩ := exists_isPositiveDepthRoot_mem_Ioo
    (C := C₀) (g := 1) (Z := 49033 / 250) (P := 0) (E := 200) (a := 4 / 5) (b := 1)
    (by norm_num) (by norm_num)
    (Or.inr ⟨by rw [depthCubicLHS_def]; norm_num [C₀], by rw [depthCubicLHS_def]; norm_num [C₀]⟩)
  obtain ⟨r₂, hr₂_mem, hr₂⟩ := exists_isPositiveDepthRoot_mem_Ioo
    (C := C₀) (g := 1) (Z := 49033 / 250) (P := 0) (E := 200) (a := 7 / 2) (b := 4)
    (by norm_num) (by norm_num)
    (Or.inl ⟨by rw [depthCubicLHS_def]; norm_num [C₀], by rw [depthCubicLHS_def]; norm_num [C₀]⟩)
  have hlt12 : r₁ < r₂ := by linarith [hr₁_mem.2, hr₂_mem.1]
  have hHatM2 : hHatMinus1D 1 1 0 (13 / 10) 0 0 0 Z (fun _ ↦ 0) U 2 = r₁ := by
    dsimp only [hHatMinus1D]; rw [hhvM2, hhbM2, hzMid2, hP0 2, heM2, hBreveM2,
      solveDepthCubic_of_two_isPositiveDepthRoot (by norm_num) hlt12 hr₁ hr₂]
    have habs : |r₁ - 2| < |r₂ - 2| := by
      rw [abs_of_neg (by linarith [hr₁_mem.2]), abs_of_pos (by linarith [hr₂_mem.1])]
      linarith [hr₁_mem.1, hr₂_mem.1]
    simp [habs]
  have hHatP2 : hHatPlus1D 1 1 0 (13 / 10) 0 0 0 Z (fun _ ↦ 0) U 2 = r₂ := by
    dsimp only [hHatPlus1D]
    rw [hhvP2, hhbP2, hzMid2, hP0 2, heP2,
      solveDepthCubic_of_two_isPositiveDepthRoot (by norm_num) hlt12 hr₁ hr₂]
    have habs : ¬ |r₁ - hBrevePlus1D (13 / 10) 1 Z U 2| <
        |r₂ - hBrevePlus1D (13 / 10) 1 Z U 2| := by
      rw [abs_of_neg (by linarith [hr₁_mem.2]), abs_of_neg (by linarith [hr₂_mem.2])]
      linarith
    simp [habs]
  have hHat_ne : hHatMinus1D 1 1 0 (13 / 10) 0 0 0 Z (fun _ ↦ 0) U 2 ≠
      hHatPlus1D 1 1 0 (13 / 10) 0 0 0 Z (fun _ ↦ 0) U 2 := by
    rw [hHatM2, hHatP2]; exact hlt12.ne
  have hK1 := discreteK1D_const_of_steady (Θ := 13 / 10) 2 (ε := 1) hst (by norm_num) hparam 1
  have hK2 := discreteK1D_const_of_steady (Θ := 13 / 10) 2 (ε := 1) hst (by norm_num) hparam 2
  set K₀ := discreteK1DMinus 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2
  have hpccu1 : pccuFlux1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 1 = augState1D K₀ 0 := by
    let Um1 := stateUMinus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 1
    let Up1 := stateUPlus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 1
    have hUm10 : 0 < Um1 0 := by dsimp [Um1, stateUMinus1D]; rw [vec5_zero, hhM1]; norm_num
    have hs1 : localSpeedPlus 1 (Um1 0) (velV Um1) (magB Um1) (Up1 0) (velV Up1) (magB Up1) -
        localSpeedMinus 1 (Um1 0) (velV Um1) (magB Um1) (Up1 0) (velV Up1) (magB Up1) ≠ 0 :=
      (localSpeedPlus_sub_localSpeedMinus_pos (g := 1) (by norm_num)
        (Or.inl hUm10) (velV Um1) (magB Um1) (velV Up1) (magB Up1)).ne'
    have hWhat1 : hatStateWMinus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 1 =
        hatStateWPlus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 1 := by
      have hrec1 := steady_recon_exact (Θ := 13 / 10) 2 (ε := 1) hst hparam 1
      simp [hatStateWMinus1D, hatStateWPlus1D, hHatM1, hHatP1, hrec1.1, hrec1.2.1,
        hrec1.2.2.2.2.1, hrec1.2.2.2.2.2.1, hBM1, hBP1, hrec1.2.2.2.2.2.2.2.2.1,
        hrec1.2.2.2.2.2.2.2.2.2.1, hrec1.2.2.2.2.2.2.2.2.2.2.1, hrec1.2.2.2.2.2.2.2.2.2.2.2.1]
    exact wbPccuFlux_eq_of_steady hs1
      (by rw [augFlux1D_def, hK1.1.symm.trans hK2.2.symm, hBM1, mul_zero])
      (by rw [augFlux1D_def, show (1 : ℤ) = 2 - 1 from rfl, hK2.2.symm,
            show (2 : ℤ) - 1 = 1 from rfl, hBP1, mul_zero]) hWhat1
  have hRHS_ne : semiDiscreteRHS1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2 ≠ 0 := by
    let Um2 := stateUMinus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2
    let Up2 := stateUPlus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2
    let sP := localSpeedPlus 1 (Um2 0) (velV Um2) (magB Um2) (Up2 0) (velV Up2) (magB Up2)
    let sM := localSpeedMinus 1 (Um2 0) (velV Um2) (magB Um2) (Up2 0) (velV Up2) (magB Up2)
    have hUm2 : Um2 0 = 2 ∧ velV Um2 = 9 / 8 ∧ magB Um2 = 3 / 8 := by
      dsimp only [Um2, stateUMinus1D]
      rw [velV_apply, magB_apply, vec5_zero, vec5_two, vec5_four, hhM2, hhvM2, hhbM2]
      norm_num
    have hsP : 0 < sP := localSpeedPlus_pos (Or.inl
      (by linarith [hUm2.2.1, Real.sqrt_nonneg (magB Um2 ^ 2 + 1 * Um2 0)]))
    have hsM : sM < 0 := localSpeedMinus_neg (Or.inl (by
      rw [hUm2.1, hUm2.2.1, hUm2.2.2]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)))
    have hs_diff : 0 < sP - sM := by linarith
    have hpccu2 : pccuFlux1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2 0 =
        K₀ 0 + sP * sM / (sP - sM) * (r₂ - r₁) := by
      dsimp only [pccuFlux1D]
      change wbPccuFlux sP sM _ _ _ _ 0 = _
      rw [wbPccuFlux_def]
      have hHm0 : augFlux1D K₀ (velV Um2) (bDerivMinus1D (13 / 10) 1 (fun _ ↦ 0) 2) 0 = K₀ 0 := by
        rw [augFlux1D_def, augState1D_zero]
      have hHp0 : augFlux1D (discreteK1DPlus 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2)
          (velV Up2) (bDerivPlus1D (13 / 10) 1 (fun _ ↦ 0) 2) 0 = K₀ 0 := by
        rw [augFlux1D_def, hK2.1, augState1D_zero]
      have hWm0 : hatStateWMinus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2 0 = r₁ := by
        dsimp only [hatStateWMinus1D]; rw [augState1D_zero, vec5_zero, hHatM2]
      have hWp0 : hatStateWPlus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2 0 = r₂ := by
        dsimp only [hatStateWPlus1D]; rw [augState1D_zero, vec5_zero, hHatP2]
      rw [hHm0, hHp0, hWm0, hWp0]; field_simp [hs_diff.ne']
    have hpos0 : 0 < semiDiscreteRHS1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2 0 := by
      dsimp only [semiDiscreteRHS1D]
      rw [show (2 : ℤ) - 1 = 1 by rfl, hpccu2, hpccu1, augState1D_zero]
      have hprod : 0 < -(sP * sM) := neg_pos.mpr (mul_neg_of_pos_of_neg hsP hsM)
      have hval : -(K₀ 0 + sP * sM / (sP - sM) * (r₂ - r₁) - K₀ 0) / 1 =
          -(sP * sM) / (sP - sM) * (r₂ - r₁) := by ring
      rw [hval]
      exact mul_pos (div_pos hprod hs_diff) (sub_pos.mpr hlt12)
    exact fun h0 ↦ hpos0.ne' (congrFun h0 0)
  have hW_ne : hatStateWMinus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2 0 ≠
      hatStateWPlus1D 1 1 0 (13 / 10) 2 1 0 0 0 Z (fun _ ↦ 0) U 2 0 := by
    dsimp only [hatStateWMinus1D, hatStateWPlus1D]
    rw [augState1D_zero, augState1D_zero, vec5_zero, vec5_zero]
    exact hHat_ne
  exact ⟨Z, U, hZpos, hSubcrit, hst, hhvM2, hhvP2, hhbM2, hhbP2, heM2, heP2, hHat_ne, hW_ne,
    hRHS_ne⟩

/-- Canonical discrete sub-Alfvénic steady-state cell constructor solving the discrete energy cubic
uniquely at every cell $k \in \mathbb{Z}$. -/
noncomputable def subAlfvenicSteadyCells1D (g dy yHalf fc β hvEq hbEq eEq uc ac : ℝ)
    (Z : ℤ → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  let uProf := fun m ↦ equilProfileU1D hvEq hbEq fc β uc (cellCenter1D yHalf dy m)
  let aProf := fun m ↦ equilProfileA1D hvEq hbEq fc β ac (cellCenter1D yHalf dy m)
  let uHalf := equilProfileU1D hvEq hbEq fc β uc yHalf
  let Pk := coriolisTrapP1D dy (coriolisBetaPlane fc β yHalf) uHalf
    (fun m ↦ coriolisBetaPlane fc β (cellCenter1D yHalf dy m)) uProf k
  let hk := solveDepthCubic (hvEq ^ 2 - hbEq ^ 2) g (Z k) Pk eEq 1
  vec5 hk (hk * uProf k) hvEq (hk * aProf k) hbEq

/-- Every cell of `subAlfvenicSteadyCells1D` possesses a unique positive depth root and satisfies
`IsDiscreteSteady1D`. -/
theorem isDiscreteSteady1D_subAlfvenicSteadyCells1D {g dy yHalf fc β hvEq hbEq eEq uc ac : ℝ}
    (hg : 0 < g) (hsub : hvEq ^ 2 < hbEq ^ 2) (Z : ℤ → ℝ) :
    let uHalf := equilProfileU1D hvEq hbEq fc β uc yHalf
    let U := subAlfvenicSteadyCells1D g dy yHalf fc β hvEq hbEq eEq uc ac Z
    IsDiscreteSteady1D g dy yHalf uHalf fc β hvEq hbEq eEq uc ac Z (fun _ ↦ 0) U ∧
      ∀ k : ℤ, ∃! h : ℝ, IsPositiveDepthRoot (hvEq ^ 2 - hbEq ^ 2) g (Z k)
        (cellCoriolisP1D dy yHalf uHalf fc β U k) eEq h := by
  intro uHalf U
  have hC : hvEq ^ 2 - hbEq ^ 2 < 0 := sub_neg.mpr hsub
  let uProf := fun m ↦ equilProfileU1D hvEq hbEq fc β uc (cellCenter1D yHalf dy m)
  let P := coriolisTrapP1D dy (coriolisBetaPlane fc β yHalf) uHalf
    (fun m ↦ coriolisBetaPlane fc β (cellCenter1D yHalf dy m)) uProf
  have hh_root (m : ℤ) := (isPositiveDepthRoot_iff _ _ _ _ _ _).mp
    (solveDepthCubic_pos_of_neg hC hg (Z m) (P m) eEq 1)
  have hvel : (fun m ↦ velU (U m)) = uProf := funext fun m ↦ by
    dsimp only [U, subAlfvenicSteadyCells1D]
    rw [velU_apply, vec5_zero, vec5_one]
    exact mul_div_cancel_left₀ _ (hh_root m).1.ne'
  have hmag (m : ℤ) : magA (U m) = equilProfileA1D hvEq hbEq fc β ac (cellCenter1D yHalf dy m) := by
    dsimp only [U, subAlfvenicSteadyCells1D]
    rw [magA_apply, vec5_zero, vec5_three]
    exact mul_div_cancel_left₀ _ (hh_root m).1.ne'
  have hPeq (m : ℤ) : cellCoriolisP1D dy yHalf uHalf fc β U m = P m := by
    dsimp only [cellCoriolisP1D, P]; rw [hvel]
  refine ⟨⟨fun m ↦ by dsimp only [U, subAlfvenicSteadyCells1D]; rw [vec5_zero]; exact (hh_root m).1,
    fun m ↦ by simp [U, subAlfvenicSteadyCells1D],
    fun m ↦ by simp [U, subAlfvenicSteadyCells1D], fun _ ↦ rfl, fun m ↦ ?_,
    fun m ↦ congr_fun hvel m, hmag⟩, fun k ↦ existsUnique_isPositiveDepthRoot_of_neg hC hg _ _ _⟩
  rw [cellEquilEnergy1D, equilEnergyCell1D_eq_depthCubicLHS, hPeq m]
  dsimp only [U, subAlfvenicSteadyCells1D]
  rw [vec5_zero, vec5_two, vec5_four]
  exact (hh_root m).2

/-- Gaussian hump topography $Z(y) = \frac{1}{2} e^{-y^2}$ used in 1-D Examples 1 and 2. -/
noncomputable def gaussianTopography1D (y : ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp (-y ^ 2)

/-- Discrete steady-state cell averages for Example 1 ($g = 1$, $f(y) \equiv 1$,
$(h v)_{\mathrm{eq}} = 1 / 2$, $(h b)_{\mathrm{eq}} = 3$, $E_{\mathrm{eq}} = 1$, $u_c = 3 / 10$,
$a_c = 2$, $Z(y) = \frac{1}{2} e^{-y^2}$). -/
noncomputable def example1Cells1D (yHalf dy : ℝ) : ℤ → Fin 5 → ℝ :=
  subAlfvenicSteadyCells1D 1 dy yHalf 1 0 (1 / 2) 3 1 (3 / 10) 2
    (fun m ↦ gaussianTopography1D (cellCenter1D yHalf dy m))

/-- Discrete steady-state cell averages for Example 2 ($g = 1$, $f(y) = 0.1 y$,
$(h v)_{\mathrm{eq}} = 1 / 2$, $(h b)_{\mathrm{eq}} = 3$, $E_{\mathrm{eq}} = 1$, $u_c = 3 / 10$,
$a_c = 2$, $Z(y) = \frac{1}{2} e^{-y^2}$). -/
noncomputable def example2Cells1D (yHalf dy : ℝ) : ℤ → Fin 5 → ℝ :=
  subAlfvenicSteadyCells1D 1 dy yHalf 0 (1 / 10) (1 / 2) 3 1 (3 / 10) 2
    (fun m ↦ gaussianTopography1D (cellCenter1D yHalf dy m))

/-- Example 1 verification: exact profile match
$u_{\mathrm{eq}}(y) = -\frac{1}{35} y + \frac{3}{10}$ and
$a_{\mathrm{eq}}(y) = -\frac{6}{35} y + 2$, unique positive cubic root solving
$-\frac{35}{8 \bar{h}_k^2} + (\bar{h}_k + Z(y_k)) + P_k = 1$, and exact preservation
`semiDiscreteRHS1D = 0` for all $k \in \mathbb{Z}$ with $\Theta = 13 / 10$ and $\Delta y > 0$. -/
theorem example1_wellBalanced (yHalf : ℝ) {dy : ℝ} (hdy : 0 < dy) (k : ℤ) :
    let uHalf := equilProfileU1D (1 / 2) 3 1 0 (3 / 10) yHalf
    let Z := fun m ↦ gaussianTopography1D (cellCenter1D yHalf dy m)
    let U := example1Cells1D yHalf dy
    let yk := cellCenter1D yHalf dy k
    velU (U k) = -(1 / 35 : ℝ) * yk + 3 / 10 ∧
      magA (U k) = -(6 / 35 : ℝ) * yk + 2 ∧
      0 < U k 0 ∧
      -(35 : ℝ) / (8 * (U k 0) ^ 2) + (U k 0 + Z k) + cellCoriolisP1D dy yHalf uHalf 1 0 U k = 1 ∧
      semiDiscreteRHS1D 1 dy yHalf (13 / 10) 2 ((10 : ℝ) ^ (-12 : ℤ)) uHalf 1 0 Z (fun _ ↦ 0) U k =
        0 := by
  intro uHalf Z U yk
  have hsub : (1 / 2 : ℝ) ^ 2 < (3 : ℝ) ^ 2 := by norm_num
  obtain ⟨hst, _⟩ := isDiscreteSteady1D_subAlfvenicSteadyCells1D (g := 1) (dy := dy)
    (yHalf := yHalf) (fc := 1) (β := 0) (eEq := 1) (uc := 3 / 10) (ac := 2) (by norm_num) hsub Z
  change IsDiscreteSteady1D 1 dy yHalf uHalf 1 0 (1 / 2) 3 1 (3 / 10) 2 Z (fun _ ↦ 0) U at hst
  have hu : velU (U k) = -(1 / 35 : ℝ) * yk + 3 / 10 := by
    rw [hst.2.2.2.2.2.1 k, equilProfileU1D_apply]; dsimp [yk]; ring
  have ha : magA (U k) = -(6 / 35 : ℝ) * yk + 2 := by
    rw [hst.2.2.2.2.2.2 k, equilProfileA1D_apply]; dsimp [yk]; ring
  have hcub : -(35 : ℝ) / (8 * (U k 0) ^ 2) + (U k 0 + Z k) +
      cellCoriolisP1D dy yHalf uHalf 1 0 U k = 1 := by
    have he := hst.2.2.2.2.1 k
    rw [cellEquilEnergy1D, equilEnergyCell1D_def, hst.2.1 k, hst.2.2.1 k] at he
    linear_combination he
  exact ⟨hu, ha, hst.1 k, hcub, semiDiscreteRHS1D_eq_zero_of_subAlfvenic_steady 2
    (by norm_num) hsub hst (Or.inl ⟨rfl, by norm_num, hdy⟩) k⟩

/-- Example 2 verification: exact equatorial beta-plane profile match
$u_{\mathrm{eq}}(y) = -\frac{1}{700} y^2 + \frac{3}{10}$ and
$a_{\mathrm{eq}}(y) = -\frac{3}{350} y^2 + 2$, unique positive cubic root solving
$-\frac{35}{8 \bar{h}_k^2} + (\bar{h}_k + Z(y_k)) + P_k = 1$, and exact WENO-Z5 preservation
`semiDiscreteRHS1D = 0` for all $k \in \mathbb{Z}$ with $r = 2$ and $\varepsilon = 10^{-12}$. -/
theorem example2_wellBalanced (yHalf dy : ℝ) (k : ℤ) :
    let uHalf := equilProfileU1D (1 / 2) 3 0 (1 / 10) (3 / 10) yHalf
    let Z := fun m ↦ gaussianTopography1D (cellCenter1D yHalf dy m)
    let U := example2Cells1D yHalf dy
    let yk := cellCenter1D yHalf dy k
    velU (U k) = -(1 / 700 : ℝ) * yk ^ 2 + 3 / 10 ∧
      magA (U k) = -(3 / 350 : ℝ) * yk ^ 2 + 2 ∧
      0 < U k 0 ∧
      -(35 : ℝ) / (8 * (U k 0) ^ 2) + (U k 0 + Z k) +
        cellCoriolisP1D dy yHalf uHalf 0 (1 / 10) U k = 1 ∧
      semiDiscreteRHS1D 1 dy yHalf (13 / 10) 2 ((10 : ℝ) ^ (-12 : ℤ)) uHalf 0 (1 / 10)
        Z (fun _ ↦ 0) U k = 0 := by
  intro uHalf Z U yk
  have hsub : (1 / 2 : ℝ) ^ 2 < (3 : ℝ) ^ 2 := by norm_num
  obtain ⟨hst, _⟩ := isDiscreteSteady1D_subAlfvenicSteadyCells1D (g := 1) (dy := dy)
    (yHalf := yHalf) (fc := 0) (β := 1 / 10) (eEq := 1) (uc := 3 / 10) (ac := 2)
    (by norm_num) hsub Z
  change IsDiscreteSteady1D 1 dy yHalf uHalf 0 (1 / 10) (1 / 2) 3 1 (3 / 10) 2
    Z (fun _ ↦ 0) U at hst
  have hu : velU (U k) = -(1 / 700 : ℝ) * yk ^ 2 + 3 / 10 := by
    rw [hst.2.2.2.2.2.1 k, equilProfileU1D_apply]; dsimp [yk]; ring
  have ha : magA (U k) = -(3 / 350 : ℝ) * yk ^ 2 + 2 := by
    rw [hst.2.2.2.2.2.2 k, equilProfileA1D_apply]; dsimp [yk]; ring
  have hcub : -(35 : ℝ) / (8 * (U k 0) ^ 2) + (U k 0 + Z k) +
      cellCoriolisP1D dy yHalf uHalf 0 (1 / 10) U k = 1 := by
    have he := hst.2.2.2.2.1 k
    rw [cellEquilEnergy1D, equilEnergyCell1D_def, hst.2.1 k, hst.2.2.1 k] at he
    linear_combination he
  exact ⟨hu, ha, hst.1 k, hcub, semiDiscreteRHS1D_eq_zero_of_subAlfvenic_steady 2
    (by norm_num) hsub hst (Or.inr ⟨by norm_num, by positivity⟩) k⟩

end Papers.arxiv_2312_02881
