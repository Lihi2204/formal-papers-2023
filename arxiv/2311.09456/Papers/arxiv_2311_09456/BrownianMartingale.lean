module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2311_09456.DeepMartNet
public import Papers.arxiv_2311_09456.EllipticOperators

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Brownian Poisson--Boltzmann Martingale Losses and Discounted Dynkin Martingale

This module formalizes the linear and nonlinear Poisson--Boltzmann DeepMartNet Martingale losses on
`EuclideanSpace ℝ (Fin d)` together with the discounted Brownian Dynkin martingale property from
`arXiv:2311.09456v2` (`DeepMartDirichlet.tex`, Section 5.1):

1. **Linear and nonlinear Poisson--Boltzmann Brownian Martingale losses**:
   `pbeBrownianMartLoss`, `deepMartPBTotalLoss`, `nonlinearPBEMartLoss`, `nonlinearPBETotalLoss`,
   nonnegativity, exact zero-loss characterizations, and PDE generator bridges to
   `ellipticGenerator` on `EuclideanSpace ℝ (Fin d)`.
2. **Discounted Brownian Dynkin process and martingale property**:
   `discountedBrownianDynkinProcess`, pathwise continuity, strong adaptedness, and the exact
   `Martingale` property via second-order integral-remainder Taylor expansion and dyadic time
   refinement (`martingale_discountedBrownianDynkinProcess_of_bounded` and
   `martingale_discountedBrownianDynkinProcess`).

## Main declarations

* `Papers.arxiv_2311_09456.pbeBrownianMartLoss`,
  `Papers.arxiv_2311_09456.deepMartPBTotalLoss`,
  `Papers.arxiv_2311_09456.pbeBrownianMartLoss_eq_ellipticGenerator_of_pbe`.
* `Papers.arxiv_2311_09456.nonlinearPBEMartLoss`,
  `Papers.arxiv_2311_09456.nonlinearPBETotalLoss`,
  `Papers.arxiv_2311_09456.nonlinearPBEMartLoss_eq_ellipticGenerator_of_pde`.
* `Papers.arxiv_2311_09456.discountedBrownianDynkinProcess`,
  `Papers.arxiv_2311_09456.martingale_discountedBrownianDynkinProcess_of_bounded`,
  `Papers.arxiv_2311_09456.martingale_discountedBrownianDynkinProcess`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 5.1, eqs. (5.1)--(5.3) & (5.6): `pbeBrownianMartLoss`,
  `deepMartPBTotalLoss`, `pbeBrownianMartLoss_eq_ellipticGenerator_of_pbe`.
* Section 5.1 Test 4, eqs. (5.8)--(5.9): `nonlinearPBEMartLoss`,
  `nonlinearPBETotalLoss`, `nonlinearPBEMartLoss_eq_ellipticGenerator_of_pde`.
* Section 5.1, discounted Brownian martingale underlying eq. (5.4):
  `discountedBrownianDynkinProcess`, `martingale_discountedBrownianDynkinProcess`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric
  ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_09456

/-! ### 1. Linear and Nonlinear Poisson--Boltzmann Brownian Martingale Losses -/

section PBEBrownianMartLoss

/-- Empirical Martingale loss for the linear Poisson--Boltzmann Dirichlet problem
$\Delta u + c u = f$ driven by Brownian sample paths $B$:
$\frac{1}{N} \sum_{i=0}^{N-1} \frac{1}{|A_i|^2} \bigl(\sum_{j \in A_i}
[u(B^{(j)}_{i+1}) - u(B^{(j)}_i) -
\frac{1}{2}(f(B^{(j)}_i) - c u(B^{(j)}_i))\mathbf{1}_{t_i \le \tau_j}\Delta t]\bigr)^2$. -/
noncomputable def pbeBrownianMartLoss {d M : ℕ} (u f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (B : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
    (∑ j ∈ A i, (u (B j (i + 1)) - u (B j i) -
      (1 / 2 : ℝ) * (f (B j i) - c * u (B j i)) *
        (if (tGrid i : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * Δt)) ^ 2

/-- Definitional unfolding of `pbeBrownianMartLoss`. -/
theorem pbeBrownianMartLoss_def {d M : ℕ} (u f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (B : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ) :
    pbeBrownianMartLoss u f c B A tGrid τ Δt N =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
        (∑ j ∈ A i, (u (B j (i + 1)) - u (B j i) -
          (1 / 2 : ℝ) * (f (B j i) - c * u (B j i)) *
            (if (tGrid i : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * Δt)) ^ 2 := rfl

/-- Nonnegativity of `pbeBrownianMartLoss`. -/
theorem pbeBrownianMartLoss_nonneg {d M : ℕ} (u f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (B : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ) :
    0 ≤ pbeBrownianMartLoss u f c B A tGrid τ Δt N :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))

/-- Zero-loss characterization of `pbeBrownianMartLoss` for $N > 0$ and nonempty mini-batches. -/
theorem pbeBrownianMartLoss_eq_zero_iff {d M : ℕ} (u f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (B : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) {N : ℕ}
    (hN : 0 < N) (hA : ∀ i < N, (A i).Nonempty) :
    pbeBrownianMartLoss u f c B A tGrid τ Δt N = 0 ↔
      ∀ i < N, ∑ j ∈ A i, (u (B j (i + 1)) - u (B j i) -
        (1 / 2 : ℝ) * (f (B j i) - c * u (B j i)) *
          (if (tGrid i : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * Δt) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [pbeBrownianMartLoss_def, mul_eq_zero, inv_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi' := h i (Finset.mem_range.mpr hi)
    have hcard : (0 : ℝ) < ((A i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hA i hi))
    rw [mul_eq_zero, inv_eq_zero, pow_eq_zero_iff (by norm_num),
      pow_eq_zero_iff (by norm_num)] at hi'
    exact hi'.resolve_left hcard.ne'
  · have hsum := h i (Finset.mem_range.mp hi)
    rw [hsum, zero_pow (by norm_num), mul_zero]

/-- On any solution of $\Delta u + c u = f$ at $x$, the Brownian generator $\frac{1}{2}\Delta u$
equals $\frac{1}{2}(f(x) - c u(x))$. -/
theorem half_sub_mul_eq_ellipticGenerator_of_pbe {d : ℕ}
    {u f : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpde : Δ u x + c * u x = f x) :
    ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1) u x = (1 / 2 : ℝ) * (f x - c * u x) := by
  rw [ellipticGenerator_zero_one_eq_half_laplacian]; linarith

/-- When $\Delta u + c u = f$ holds on a domain $D$ containing every active sample point $B^{(j)}_i$
($t_i \le \tau_j$), `pbeBrownianMartLoss` replaces $\frac{1}{2}(f - c u)$ by the Brownian generator
`ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1) u`. -/
theorem pbeBrownianMartLoss_eq_ellipticGenerator_of_pbe {d M : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u f : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (B : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ)
    (hpde : ∀ x ∈ D, Δ u x + c * u x = f x)
    (hact : ∀ i < N, ∀ j ∈ A i, (tGrid i : WithTop ℝ≥0) ≤ τ j → B j i ∈ D) :
    pbeBrownianMartLoss u f c B A tGrid τ Δt N =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
        (∑ j ∈ A i, (u (B j (i + 1)) - u (B j i) -
          ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1) u (B j i) *
            (if (tGrid i : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * Δt)) ^ 2 := by
  rw [pbeBrownianMartLoss_def]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  refine congrArg ((((A i).card : ℝ) ^ 2)⁻¹ * · ^ 2) (Finset.sum_congr rfl fun j hj ↦ ?_)
  by_cases hle : (tGrid i : WithTop ℝ≥0) ≤ τ j
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn),
      half_sub_mul_eq_ellipticGenerator_of_pbe
        (hpde (B j i) (hact i (Finset.mem_range.mp hi) j hj hle))]
  · rw [ite_eq_right_iff.mpr (fun h_le ↦ absurd h_le hle)]
    simp

/-- Total DeepMartNet BVP loss for the linear Poisson--Boltzmann equation on $\mathbb{R}^d$,
combining `pbeBrownianMartLoss` (with per-trajectory exit times $\tau_j$), the Feynman--Kac
single-point loss `deepMartFKPointLoss` at $x_0$, and `deepMartBoundarySampleLoss`:
$\mathrm{Loss}_{\mathrm{bvp}} = \mathrm{Loss}_{\mathrm{mart}} +
\alpha_{\mathrm{FK}}\,\mathrm{Loss}_{\mathrm{FK}} +
\alpha_{\mathrm{bdry}}\,\mathrm{Loss}_{\mathrm{bdry}}$. -/
noncomputable def deepMartPBTotalLoss {d M N_bdry : ℕ}
    (u f g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (B : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u_fk α_fk : ℝ)
    (bdryPts : Fin N_bdry → EuclideanSpace ℝ (Fin d)) (α_bdry : ℝ) : ℝ :=
  pbeBrownianMartLoss u f c B A tGrid τ Δt N +
    α_fk * deepMartFKPointLoss u x₀ u_fk +
    α_bdry * deepMartBoundarySampleLoss bdryPts u g

/-- Definitional unfolding of `deepMartPBTotalLoss`. -/
theorem deepMartPBTotalLoss_def {d M N_bdry : ℕ}
    (u f g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (B : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u_fk α_fk : ℝ)
    (bdryPts : Fin N_bdry → EuclideanSpace ℝ (Fin d)) (α_bdry : ℝ) :
    deepMartPBTotalLoss u f g c B A tGrid τ Δt N x₀ u_fk α_fk bdryPts α_bdry =
      pbeBrownianMartLoss u f c B A tGrid τ Δt N +
        α_fk * deepMartFKPointLoss u x₀ u_fk +
        α_bdry * deepMartBoundarySampleLoss bdryPts u g := rfl

/-- Nonnegativity of `deepMartPBTotalLoss` for $\alpha_{\mathrm{FK}}, \alpha_{\mathrm{bdry}}
\ge 0$. -/
theorem deepMartPBTotalLoss_nonneg {d M N_bdry : ℕ}
    (u f g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (B : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u_fk : ℝ) {α_fk : ℝ} (hfk : 0 ≤ α_fk)
    (bdryPts : Fin N_bdry → EuclideanSpace ℝ (Fin d)) {α_bdry : ℝ} (hbdry : 0 ≤ α_bdry) :
    0 ≤ deepMartPBTotalLoss u f g c B A tGrid τ Δt N x₀ u_fk α_fk bdryPts α_bdry :=
  add_nonneg
    (add_nonneg (pbeBrownianMartLoss_nonneg u f c B A tGrid τ Δt N)
      (mul_nonneg hfk (deepMartFKPointLoss_nonneg u x₀ u_fk)))
    (mul_nonneg hbdry (deepMartBoundarySampleLoss_nonneg bdryPts u g))

/-- Zero-loss characterization of `deepMartPBTotalLoss` under $N > 0$, nonempty mini-batches,
$N_{\mathrm{bdry}} > 0$, and positive penalty weights $\alpha_{\mathrm{FK}},
\alpha_{\mathrm{bdry}} > 0$. -/
theorem deepMartPBTotalLoss_eq_zero_iff {d M N_bdry : ℕ}
    (u f g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (B : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (u_fk : ℝ) {α_fk : ℝ}
    (bdryPts : Fin N_bdry → EuclideanSpace ℝ (Fin d)) {α_bdry : ℝ}
    (hN : 0 < N) (hA : ∀ i < N, (A i).Nonempty) (hNbd : 0 < N_bdry)
    (hfk : 0 < α_fk) (hbdry : 0 < α_bdry) :
    deepMartPBTotalLoss u f g c B A tGrid τ Δt N x₀ u_fk α_fk bdryPts α_bdry = 0 ↔
      (∀ i < N, ∑ j ∈ A i, (u (B j (i + 1)) - u (B j i) -
        (1 / 2 : ℝ) * (f (B j i) - c * u (B j i)) *
          (if (tGrid i : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * Δt) = 0) ∧
        u x₀ = u_fk ∧ (∀ j : Fin N_bdry, u (bdryPts j) = g (bdryPts j)) := by
  have hm_nn := pbeBrownianMartLoss_nonneg u f c B A tGrid τ Δt N
  have hfk_nn := mul_nonneg hfk.le (deepMartFKPointLoss_nonneg u x₀ u_fk)
  have hbd_nn := mul_nonneg hbdry.le (deepMartBoundarySampleLoss_nonneg bdryPts u g)
  rw [deepMartPBTotalLoss_def, add_eq_zero_iff_of_nonneg (add_nonneg hm_nn hfk_nn) hbd_nn,
    add_eq_zero_iff_of_nonneg hm_nn hfk_nn, mul_eq_zero, or_iff_right hfk.ne',
    mul_eq_zero, or_iff_right hbdry.ne',
    pbeBrownianMartLoss_eq_zero_iff u f c B A tGrid τ Δt hN hA,
    deepMartFKPointLoss_eq_zero_iff u x₀ u_fk,
    deepMartBoundarySampleLoss_eq_zero_iff bdryPts u g hNbd, and_assoc]

/-- Empirical Martingale loss for the nonlinear Debye--Hückel Poisson--Boltzmann Dirichlet problem
$-\Delta u + \sinh u = f$ driven by Brownian sample paths $W$:
$\frac{1}{N} \sum_{i=0}^{N-1} \frac{1}{|A_i|^2} \bigl(\sum_{j \in A_i}
\mathbf{1}_{t_i \le \tau_j}[u(W^{(j)}_{i+1}) - u(W^{(j)}_i) -
\frac{\Delta t}{2}(\sinh u(W^{(j)}_i) - f(W^{(j)}_i))]\bigr)^2$. -/
noncomputable def nonlinearPBEMartLoss {d M : ℕ} (u f : EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
    (∑ j ∈ A i, (if (tGrid i : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) *
      (u (W j (i + 1)) - u (W j i) -
        (Δt / 2) * (Real.sinh (u (W j i)) - f (W j i)))) ^ 2

/-- Definitional unfolding of `nonlinearPBEMartLoss`. -/
theorem nonlinearPBEMartLoss_def {d M : ℕ} (u f : EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ) :
    nonlinearPBEMartLoss u f W A tGrid τ Δt N =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
        (∑ j ∈ A i, (if (tGrid i : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) *
          (u (W j (i + 1)) - u (W j i) -
            (Δt / 2) * (Real.sinh (u (W j i)) - f (W j i)))) ^ 2 := rfl

/-- Nonnegativity of `nonlinearPBEMartLoss`. -/
theorem nonlinearPBEMartLoss_nonneg {d M : ℕ} (u f : EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ) :
    0 ≤ nonlinearPBEMartLoss u f W A tGrid τ Δt N :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))

/-- Zero-loss characterization of `nonlinearPBEMartLoss` for $N > 0$ and nonempty mini-batches. -/
theorem nonlinearPBEMartLoss_eq_zero_iff {d M : ℕ} (u f : EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) {N : ℕ}
    (hN : 0 < N) (hA : ∀ i < N, (A i).Nonempty) :
    nonlinearPBEMartLoss u f W A tGrid τ Δt N = 0 ↔
      ∀ i < N, ∑ j ∈ A i, (if (tGrid i : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) *
        (u (W j (i + 1)) - u (W j i) -
          (Δt / 2) * (Real.sinh (u (W j i)) - f (W j i))) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [nonlinearPBEMartLoss_def, mul_eq_zero, inv_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi' := h i (Finset.mem_range.mpr hi)
    have hcard : (0 : ℝ) < ((A i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hA i hi))
    rw [mul_eq_zero, inv_eq_zero, pow_eq_zero_iff (by norm_num),
      pow_eq_zero_iff (by norm_num)] at hi'
    exact hi'.resolve_left hcard.ne'
  · rw [h i (Finset.mem_range.mp hi), zero_pow (by norm_num), mul_zero]

/-- On any solution of $-\Delta u + \sinh u = f$ at $x$, the Brownian generator
$\frac{1}{2}\Delta u$ equals $\frac{1}{2}(\sinh u(x) - f(x))$. -/
theorem half_sinh_sub_eq_ellipticGenerator_of_nonlinearPBE {d : ℕ}
    {u f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpde : -Δ u x + Real.sinh (u x) = f x) :
    ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1) u x = (1 / 2 : ℝ) * (Real.sinh (u x) - f x) := by
  rw [ellipticGenerator_zero_one_eq_half_laplacian]; linarith

/-- When $-\Delta u + \sinh u = f$ holds on $D$ and every active sample point $W^{(j)}_i$ lies in
$D$, `nonlinearPBEMartLoss` replaces $\frac{\Delta t}{2}(\sinh u - f)$ by
`ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1) u (W j i) * Δt`. -/
theorem nonlinearPBEMartLoss_eq_ellipticGenerator_of_pde {d M : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u f : EuclideanSpace ℝ (Fin d) → ℝ}
    (W : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ)
    (hpde : ∀ x ∈ D, -Δ u x + Real.sinh (u x) = f x)
    (hact : ∀ i < N, ∀ j ∈ A i, (tGrid i : WithTop ℝ≥0) ≤ τ j → W j i ∈ D) :
    nonlinearPBEMartLoss u f W A tGrid τ Δt N =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
        (∑ j ∈ A i, (if (tGrid i : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) *
          (u (W j (i + 1)) - u (W j i) -
            ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1) u (W j i) * Δt)) ^ 2 := by
  rw [nonlinearPBEMartLoss_def]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  refine congrArg ((((A i).card : ℝ) ^ 2)⁻¹ * · ^ 2) (Finset.sum_congr rfl fun j hj ↦ ?_)
  by_cases hle : (tGrid i : WithTop ℝ≥0) ≤ τ j
  · have hgen := half_sinh_sub_eq_ellipticGenerator_of_nonlinearPBE
      (hpde (W j i) (hact i (Finset.mem_range.mp hi) j hj hle))
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn), one_mul, one_mul, hgen]
    ring
  · rw [ite_eq_right_iff.mpr (fun h_le ↦ absurd h_le hle)]
    simp

/-- Total DeepMartNet loss for the nonlinear Debye--Hückel Poisson--Boltzmann Dirichlet problem
$-\Delta u + \sinh u = f$, combining `nonlinearPBEMartLoss` and `deepMartBoundarySampleLoss`
(with no single-point Feynman--Kac term). -/
noncomputable def nonlinearPBETotalLoss {d M N_bdry : ℕ}
    (u f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ)
    (bdryPts : Fin N_bdry → EuclideanSpace ℝ (Fin d)) (α_bdry : ℝ) : ℝ :=
  nonlinearPBEMartLoss u f W A tGrid τ Δt N +
    α_bdry * deepMartBoundarySampleLoss bdryPts u g

/-- Definitional unfolding of `nonlinearPBETotalLoss`. -/
theorem nonlinearPBETotalLoss_def {d M N_bdry : ℕ}
    (u f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ)
    (bdryPts : Fin N_bdry → EuclideanSpace ℝ (Fin d)) (α_bdry : ℝ) :
    nonlinearPBETotalLoss u f g W A tGrid τ Δt N bdryPts α_bdry =
      nonlinearPBEMartLoss u f W A tGrid τ Δt N +
        α_bdry * deepMartBoundarySampleLoss bdryPts u g := rfl

/-- Nonnegativity of `nonlinearPBETotalLoss` for $\alpha_{\mathrm{bdry}} \ge 0$. -/
theorem nonlinearPBETotalLoss_nonneg {d M N_bdry : ℕ}
    (u f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) (N : ℕ)
    (bdryPts : Fin N_bdry → EuclideanSpace ℝ (Fin d)) {α_bdry : ℝ} (hbdry : 0 ≤ α_bdry) :
    0 ≤ nonlinearPBETotalLoss u f g W A tGrid τ Δt N bdryPts α_bdry :=
  add_nonneg (nonlinearPBEMartLoss_nonneg u f W A tGrid τ Δt N)
    (mul_nonneg hbdry (deepMartBoundarySampleLoss_nonneg bdryPts u g))

/-- Zero-loss characterization of `nonlinearPBETotalLoss` under $N > 0$, nonempty mini-batches,
$N_{\mathrm{bdry}} > 0$, and $\alpha_{\mathrm{bdry}} > 0$. -/
theorem nonlinearPBETotalLoss_eq_zero_iff {d M N_bdry : ℕ}
    (u f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : Fin M → WithTop ℝ≥0) (Δt : ℝ) {N : ℕ}
    (bdryPts : Fin N_bdry → EuclideanSpace ℝ (Fin d)) {α_bdry : ℝ}
    (hN : 0 < N) (hA : ∀ i < N, (A i).Nonempty) (hNbd : 0 < N_bdry) (hbdry : 0 < α_bdry) :
    nonlinearPBETotalLoss u f g W A tGrid τ Δt N bdryPts α_bdry = 0 ↔
      (∀ i < N, ∑ j ∈ A i, (if (tGrid i : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) *
        (u (W j (i + 1)) - u (W j i) -
          (Δt / 2) * (Real.sinh (u (W j i)) - f (W j i))) = 0) ∧
        (∀ j : Fin N_bdry, u (bdryPts j) = g (bdryPts j)) := by
  have hm_nn := nonlinearPBEMartLoss_nonneg u f W A tGrid τ Δt N
  have hbd_nn := mul_nonneg hbdry.le (deepMartBoundarySampleLoss_nonneg bdryPts u g)
  rw [nonlinearPBETotalLoss_def, add_eq_zero_iff_of_nonneg hm_nn hbd_nn,
    mul_eq_zero, or_iff_right hbdry.ne',
    nonlinearPBEMartLoss_eq_zero_iff u f W A tGrid τ Δt hN hA,
    deepMartBoundarySampleLoss_eq_zero_iff bdryPts u g hNbd]

end PBEBrownianMartLoss

/-! ### 2. Discounted Brownian Dynkin Process and Martingale Property -/

section DiscountedDynkin

/-- Discounted Brownian Dynkin process associated with the operator
$\frac{1}{2}\Delta + \frac{c}{2}$:
$M_t = e^{c t / 2} u(X_t) - u(X_0) -
\int_0^t e^{c s / 2} (\frac{c}{2} u(X_s) + \frac{1}{2} \Delta u(X_s))\,ds$. -/
noncomputable def discountedBrownianDynkinProcess {d : ℕ} {Ω : Type*} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (c * (t : ℝ) / 2) * u (X t ω) - u (X 0 ω) -
    ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * s / 2) *
      ((c / 2) * u (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ u (X s.toNNReal ω))

/-- Function-level unfolding of `discountedBrownianDynkinProcess`. -/
theorem discountedBrownianDynkinProcess_def {d : ℕ} {Ω : Type*} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    discountedBrownianDynkinProcess c u X = fun (t : ℝ≥0) ω ↦
      Real.exp (c * (t : ℝ) / 2) * u (X t ω) - u (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * s / 2) *
          ((c / 2) * u (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ u (X s.toNNReal ω)) := rfl

/-- Pointwise unfolding of `discountedBrownianDynkinProcess`. -/
@[simp, grind =]
theorem discountedBrownianDynkinProcess_apply {d : ℕ} {Ω : Type*} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    discountedBrownianDynkinProcess c u X t ω =
      Real.exp (c * (t : ℝ) / 2) * u (X t ω) - u (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * s / 2) *
          ((c / 2) * u (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ u (X s.toNNReal ω)) := rfl

/-- Initial value `discountedBrownianDynkinProcess c u X 0 ω = 0`. -/
theorem discountedBrownianDynkinProcess_zero {d : ℕ} {Ω : Type*} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    discountedBrownianDynkinProcess c u X 0 ω = 0 := by
  simp [discountedBrownianDynkinProcess_apply]

private lemma continuous_discounted_integrand {d : ℕ} {Ω : Type*} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω} (hX : Continuous (X · ω)) :
    Continuous (fun s : ℝ ↦ Real.exp (c * s / 2) *
      ((c / 2) * u (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ u (X s.toNNReal ω))) := by
  have h1 : Continuous (fun s : ℝ ↦ Real.exp (c * s / 2)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)
  have h2 : Continuous (fun s : ℝ ↦ X s.toNNReal ω) := hX.comp continuous_real_toNNReal
  exact h1.mul ((continuous_const.mul (hu.continuous.comp h2)).add
    (continuous_const.mul (hu.continuous_laplacian.comp h2)))

/-- Increment formula for `discountedBrownianDynkinProcess` on `[s, t]` when `u ∈ C^2` and `X · ω`
is continuous. -/
theorem discountedBrownianDynkinProcess_sub {d : ℕ} {Ω : Type*} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω} (hX : Continuous (X · ω))
    (s t : ℝ≥0) :
    discountedBrownianDynkinProcess c u X t ω - discountedBrownianDynkinProcess c u X s ω =
      Real.exp (c * (t : ℝ) / 2) * u (X t ω) - Real.exp (c * (s : ℝ) / 2) * u (X s ω) -
        ∫ r in (s : ℝ)..(t : ℝ), Real.exp (c * r / 2) *
          ((c / 2) * u (X r.toNNReal ω) + (1 / 2 : ℝ) * Δ u (X r.toNNReal ω)) := by
  have hc := continuous_discounted_integrand c hu hX
  have hi1 := hc.intervalIntegrable (μ := volume) (0 : ℝ) (s : ℝ)
  have hi2 := hc.intervalIntegrable (μ := volume) (s : ℝ) (t : ℝ)
  rw [discountedBrownianDynkinProcess_apply, discountedBrownianDynkinProcess_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  ring

/-- Sample-path continuity of `discountedBrownianDynkinProcess c u X` when `u ∈ C^2` and `X · ω`
is continuous. -/
theorem continuous_discountedBrownianDynkinProcess {d : ℕ} {Ω : Type*} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω} (hX : Continuous (X · ω)) :
    Continuous (fun t : ℝ≥0 ↦ discountedBrownianDynkinProcess c u X t ω) := by
  have hc := continuous_discounted_integrand c hu hX
  have hint_c : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (c * s / 2) *
      ((c / 2) * u (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ u (X s.toNNReal ω))) :=
    intervalIntegral.continuous_primitive (μ := volume) (fun a b ↦ hc.intervalIntegrable a b) 0
  have h1 : Continuous (fun t : ℝ≥0 ↦ Real.exp (c * (t : ℝ) / 2) * u (X t ω)) :=
    (Real.continuous_exp.comp
      ((continuous_const.mul NNReal.continuous_coe).div_const 2)).mul (hu.continuous.comp hX)
  exact (h1.sub continuous_const).sub (hint_c.comp NNReal.continuous_coe)

private lemma riemannSum_tendsto_intervalIntegral {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (t / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
      g ((k : ℝ) * t / ((n : ℝ) + 1))) atTop (𝓝 (∫ s in (0 : ℝ)..t, g s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn)
    (ε / (2 * (t + 1))) (div_pos hε (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * t / (m : ℝ)
  have ha_step (k : ℕ) : a (k + 1) - a k = t / (m : ℝ) := by dsimp only [a]; push_cast; ring
  have ha0 : a 0 = 0 := by simp [a]
  have ham : a m = t := by dsimp only [a]; field_simp
  have hsplit : ∫ s in (0 : ℝ)..t, g s = ∑ k ∈ Finset.range m, ∫ s in a k..a (k + 1), g s := by
    rw [← ha0, ← ham]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hg.intervalIntegrable _ _)).symm
  have hriem : (t / (m : ℝ)) * ∑ k ∈ Finset.range m, g (a k) =
      ∑ k ∈ Finset.range m, ∫ _ in a k..a (k + 1), g (a k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, ha_step k, smul_eq_mul]
  have hsub : (t / (m : ℝ)) * ∑ k ∈ Finset.range m, g (a k) - ∫ s in (0 : ℝ)..t, g s =
      ∑ k ∈ Finset.range m, ∫ s in a k..a (k + 1), (g (a k) - g s) := by
    rw [hsplit, hriem, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦
      (intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _)).symm
  have hmesh : t / (m : ℝ) ≤ δ := by
    have hm_gt : t / δ < (m : ℝ) := hN.trans_le (by exact_mod_cast Nat.le_trans hn (Nat.le_succ n))
    rw [div_lt_iff₀ hδ_pos] at hm_gt; rw [div_le_iff₀ hm_pos]; linarith
  have ha_mono (k : ℕ) : a k ≤ a (k + 1) := by rw [← sub_nonneg, ha_step k]; positivity
  rw [Real.dist_eq, show ((n : ℝ) + 1) = (m : ℝ) by simp [m]]
  change |(t / (m : ℝ)) * ∑ k ∈ Finset.range m, g (a k) - ∫ s in (0 : ℝ)..t, g s| < ε
  rw [hsub]
  calc |∑ k ∈ Finset.range m, ∫ s in a k..a (k + 1), (g (a k) - g s)|
      ≤ ∑ k ∈ Finset.range m, |∫ s in a k..a (k + 1), (g (a k) - g s)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, (ε / (2 * (t + 1))) * |a (k + 1) - a k| := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkm : k < m := Finset.mem_range.mp hk
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
          (a := a k) (b := a (k + 1)) (C := ε / (2 * (t + 1)))
          (f := fun s ↦ g (a k) - g s) fun s hs ↦ by
            rw [Set.uIoc_of_le (ha_mono k)] at hs
            have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
            have hak0 : 0 ≤ a k := by dsimp [a]; positivity
            have hak1t : a (k + 1) ≤ t := by
              rw [show a (k + 1) = ((k + 1 : ℕ) : ℝ) * t / (m : ℝ) by dsimp [a], div_le_iff₀ hm_pos]
              nlinarith
            have hd : dist s (a k) ≤ δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
              exact (sub_le_sub_right hs.2 _).trans ((ha_step k).le.trans hmesh)
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact hδ s ⟨hak0.trans hs.1.le, hs.2.trans hak1t⟩
              (a k) ⟨hak0, (ha_mono k).trans hak1t⟩ hd
    _ = ε * (t / (2 * (t + 1))) := by
        simp_rw [ha_step, abs_of_nonneg (div_nonneg ht hm_pos.le),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
    _ < ε := by
        have ht1 : t / (2 * (t + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith

/-- Strong adaptedness of `discountedBrownianDynkinProcess c u X` when `u ∈ C^2`, `X` is adapted,
and sample paths of `X` are everywhere continuous. -/
theorem stronglyAdapted_discountedBrownianDynkinProcess {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_adp : Adapted ℱ X)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    StronglyAdapted ℱ (discountedBrownianDynkinProcess c u X) := by
  intro t
  have h0 : Measurable[ℱ t] (fun ω ↦ Real.exp (c * (t : ℝ) / 2) * u (X t ω) - u (X 0 ω)) :=
    (measurable_const.mul (hu.continuous.measurable.comp (hX_adp t))).sub
      (hu.continuous.measurable.comp ((hX_adp 0).mono (ℱ.mono (zero_le (a := t))) le_rfl))
  let g_eval : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (c / 2) * u x + (1 / 2 : ℝ) * Δ u x
  have hg_cont : Continuous g_eval :=
    (continuous_const.mul hu.continuous).add (continuous_const.mul hu.continuous_laplacian)
  let R : ℕ → Ω → ℝ := fun n ω ↦ ((t : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
    Real.exp (c * ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)) / 2) *
      g_eval (X (((k : ℝ≥0) * t) / ((n : ℝ≥0) + 1)) ω)
  have hR_meas (n : ℕ) : StronglyMeasurable[ℱ t] (R n) := by
    refine StronglyMeasurable.const_mul (Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_) _
    have hkn : (k : ℝ≥0) ≤ (n : ℝ≥0) + 1 := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ n)
    have hpt_le : ((k : ℝ≥0) * t) / ((n : ℝ≥0) + 1) ≤ t :=
      div_le_of_le_mul₀ (by positivity) (by positivity)
        ((mul_le_mul_of_nonneg_right hkn (zero_le (a := t))).trans_eq (mul_comm _ _))
    exact (Measurable.const_mul (hg_cont.measurable.comp
      ((hX_adp _).mono (ℱ.mono hpt_le) le_rfl)) _).stronglyMeasurable
  have hR_lim : Tendsto R atTop (𝓝 fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * s / 2) *
      g_eval (X s.toNNReal ω)) := by
    rw [tendsto_pi_nhds]; intro ω
    have heq (n : ℕ) : R n ω = ((t : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
        Real.exp (c * ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)) / 2) *
          g_eval (X ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal ω) := by
      dsimp only [R]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnn : (((k : ℝ≥0) * t) / ((n : ℝ≥0) + 1) : ℝ≥0) =
          ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal :=
        NNReal.eq (by simp [max_eq_left (by positivity : 0 ≤ (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))])
      rw [hnn]
    simpa only [heq] using riemannSum_tendsto_intervalIntegral
      (continuous_discounted_integrand c hu (hX_cont ω)) (NNReal.coe_nonneg t)
  exact h0.stronglyMeasurable.sub (stronglyMeasurable_of_tendsto atTop hR_meas hR_lim)

private lemma cmlm_apply_one_sum {d : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    L (fun _ ↦ v) = ∑ i : Fin d, v i * L (fun _ ↦ EuclideanSpace.basisFun (Fin d) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hv_sum : v = ∑ i : Fin d, v i • b i := by
    simpa only [b, EuclideanSpace.basisFun_repr] using (b.sum_repr v).symm
  have hv : (fun _ : Fin 1 ↦ v) = Function.update (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin d)))
      0 (∑ i : Fin d, v i • b i) := by
    funext k; rw [Subsingleton.elim k 0, Function.update_self]; exact hv_sum
  rw [hv, ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MultilinearMap.map_update_smul, ContinuousMultilinearMap.coe_coe, smul_eq_mul]
  congr 2; funext k; rw [Subsingleton.elim k 0, Function.update_self]

private lemma cmlm_apply_two_sum {d : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    L (fun _ ↦ v) = ∑ i : Fin d, ∑ j : Fin d, (v i * v j) *
        L ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ j] := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hv_sum : v = ∑ i : Fin d, v i • b i := by
    simpa only [b, EuclideanSpace.basisFun_repr] using (b.sum_repr v).symm
  have hv0 : (fun _ : Fin 2 ↦ v) = Function.update (fun _ : Fin 2 ↦ v) 0
      (∑ i : Fin d, v i • b i) := by
    funext k; fin_cases k
    · simp only [Fin.zero_eta, Function.update_self]; exact hv_sum
    · rfl
  rw [hv0, ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MultilinearMap.map_update_smul, smul_eq_mul]
  have hv1 : Function.update (fun _ : Fin 2 ↦ v) 0 (b i) =
      Function.update (Function.update (fun _ : Fin 2 ↦ v) 0 (b i)) 1 (∑ j : Fin d, v j • b j) := by
    funext k; fin_cases k
    · simp
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne one_ne_zero]; exact hv_sum
  rw [hv1, MultilinearMap.map_update_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MultilinearMap.map_update_smul, ContinuousMultilinearMap.coe_coe, smul_eq_mul, ← mul_assoc]
  congr 2; funext k; fin_cases k <;> simp [b]

private lemma taylor_second_remainder_bound {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) {C₂ : ℝ} (hC₂ : ∀ z, ‖iteratedFDeriv ℝ 2 u z‖ ≤ C₂)
    {ε δ : ℝ} (hδ : 0 < δ)
    (hosc : ∀ z w, dist z w < δ → ‖iteratedFDeriv ℝ 2 u z - iteratedFDeriv ℝ 2 u w‖ ≤ ε)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - iteratedFDeriv ℝ 1 u x (fun _ ↦ y) -
        (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u x (fun _ ↦ y)| ≤
      (1 / 2 : ℝ) * ε * ‖y‖ ^ 2 + (C₂ / δ ^ 2) * ‖y‖ ^ 4 := by
  have hformula := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := u) (x := x) (y := y)
    (fun _ _ ↦ hu.contDiffAt)
  have hsum : (∑ k ∈ Finset.range 2, ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k u x (fun _ ↦ y))) =
      u x + iteratedFDeriv ℝ 1 u x (fun _ ↦ y) := by
    simp [Finset.sum_range_succ, Nat.factorial, smul_eq_mul]
  have hint_half : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t :=
      fun t _ ↦ ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable (μ := volume) _ _)]; norm_num
  have hcont_t : Continuous (fun t : ℝ ↦ iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y)) :=
    ((hu.continuous_iteratedFDeriv le_rfl).comp (continuous_const.add
      (continuous_id.smul continuous_const))).eval_const _
  have hdiff : u (x + y) - u x - iteratedFDeriv ℝ 1 u x (fun _ ↦ y) -
      (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u x (fun _ ↦ y) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) -
          iteratedFDeriv ℝ 2 u x (fun _ ↦ y)) := by
    have hhalf_eq : (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u x (fun _ ↦ y) =
        ∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 u x (fun _ ↦ y) := by
      rw [intervalIntegral.integral_mul_const, hint_half]; ring
    have hi_t : IntervalIntegrable (fun t : ℝ ↦
        (1 - t) * iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul hcont_t).intervalIntegrable (μ := volume) _ _
    have hi_c : IntervalIntegrable (fun t : ℝ ↦
        (1 - t) * iteratedFDeriv ℝ 2 u x (fun _ ↦ y)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
        (μ := volume) _ _
    rw [hformula, hsum, hhalf_eq]
    simp only [Nat.factorial, pow_one, smul_eq_mul, mul_one, Nat.cast_one, inv_one, one_mul]
    rw [show u x + iteratedFDeriv ℝ 1 u x (fun _ ↦ y) +
        (∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y)) - u x -
        iteratedFDeriv ℝ 1 u x (fun _ ↦ y) -
        (∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 u x (fun _ ↦ y)) =
        (∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y)) -
        (∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 u x (fun _ ↦ y)) by ring,
      ← intervalIntegral.integral_sub hi_t hi_c]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hdiff]
  have hC₂_nn : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hε_nn : 0 ≤ ε := (norm_nonneg _).trans (hosc 0 0 (by simpa using hδ))
  have hi_diff : IntervalIntegrable (fun t : ℝ ↦ (1 - t) *
      (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) -
        iteratedFDeriv ℝ 2 u x (fun _ ↦ y))) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul (hcont_t.sub continuous_const)).intervalIntegrable
      (μ := volume) _ _
  have hnorm_le : |∫ t in (0 : ℝ)..1, (1 - t) *
      (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) - iteratedFDeriv ℝ 2 u x (fun _ ↦ y))| ≤
      ∫ t in (0 : ℝ)..1, ‖(1 - t) * (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) -
        iteratedFDeriv ℝ 2 u x (fun _ ↦ y))‖ := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ (1 - t) * (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) -
        iteratedFDeriv ℝ 2 u x (fun _ ↦ y))) zero_le_one
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(1 - t) * (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) -
        iteratedFDeriv ℝ 2 u x (fun _ ↦ y))‖ ≤
        (1 - t) * (ε * ‖y‖ ^ 2 + 2 * (C₂ / δ ^ 2) * ‖y‖ ^ 4) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hop := (iteratedFDeriv ℝ 2 u (x + t • y) - iteratedFDeriv ℝ 2 u x).le_opNorm
      (fun _ : Fin 2 ↦ y)
    simp only [sub_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    rw [norm_mul, Real.norm_eq_abs (1 - t), abs_of_nonneg h1t]
    refine mul_le_mul_of_nonneg_left (hop.trans ?_) h1t
    by_cases hy : ‖y‖ < δ
    · have hdist : dist (x + t • y) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt hy
      exact (mul_le_mul_of_nonneg_right (hosc _ _ hdist) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hnorm2 : ‖iteratedFDeriv ℝ 2 u (x + t • y) - iteratedFDeriv ℝ 2 u x‖ ≤ 2 * C₂ :=
        (norm_sub_le _ _).trans (by linarith [hC₂ (x + t • y), hC₂ x])
      have hsq_le : ‖y‖ ^ 2 ≤ ‖y‖ ^ 4 / δ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hδ)]
        have hsq : δ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hδ.le (not_lt.mp hy) 2
        nlinarith [sq_nonneg ‖y‖]
      have hmul : 2 * C₂ * ‖y‖ ^ 2 ≤ 2 * (C₂ / δ ^ 2) * ‖y‖ ^ 4 := by
        calc 2 * C₂ * ‖y‖ ^ 2 ≤ (2 * C₂) * (‖y‖ ^ 4 / δ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = 2 * (C₂ / δ ^ 2) * ‖y‖ ^ 4 := by ring
      exact (mul_le_mul_of_nonneg_right hnorm2 (sq_nonneg _)).trans
        (hmul.trans (le_add_of_nonneg_left (by positivity)))
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * (ε * ‖y‖ ^ 2 + 2 * (C₂ / δ ^ 2) * ‖y‖ ^ 4)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable (μ := volume) _ _
  have hint_le := intervalIntegral.integral_mono_on zero_le_one hi_diff.norm hi2 hbound
  have hcalc : ∫ t in (0 : ℝ)..1, (1 - t) * (ε * ‖y‖ ^ 2 + 2 * (C₂ / δ ^ 2) * ‖y‖ ^ 4) =
      (1 / 2 : ℝ) * ε * ‖y‖ ^ 2 + (C₂ / δ ^ 2) * ‖y‖ ^ 4 := by
    rw [intervalIntegral.integral_mul_const, hint_half]; ring
  exact hnorm_le.trans (hint_le.trans_eq hcalc)

/-- Uniform bound on `|Δ u x|` in terms of a uniform operator-norm bound on
`iteratedFDeriv ℝ 2 u`. -/
theorem laplacian_abs_le_of_iteratedFDeriv_le {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    {C₂ : ℝ} (hb2 : ∀ z, ‖iteratedFDeriv ℝ 2 u z‖ ≤ C₂) (x : EuclideanSpace ℝ (Fin d)) :
    |Δ u x| ≤ (d : ℝ) * C₂ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x]
  calc |∑ i : Fin d, iteratedFDeriv ℝ 2 u x ![b i, b i]|
      ≤ ∑ i : Fin d, |iteratedFDeriv ℝ 2 u x ![b i, b i]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, C₂ := Finset.sum_le_sum fun i _ ↦ by
        have hop := (iteratedFDeriv ℝ 2 u x).le_opNorm ![b i, b i]
        have hprod : ∏ r : Fin 2, ‖![b i, b i] r‖ = 1 := by
          simp [Fin.prod_univ_two, b.norm_eq_one]
        rw [hprod, mul_one] at hop
        exact (Real.norm_eq_abs _ ▸ hop).trans (hb2 x)
    _ = (d : ℝ) * C₂ := by simp

private lemma norm_pow4_le_card_sum {d : ℕ} (f : Fin d → ℝ) :
    ‖WithLp.toLp 2 f‖ ^ 4 ≤ (d : ℝ) * ∑ i : Fin d, f i ^ 4 := by
  let v1 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ f i ^ 2)
  let v2 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hcs : |⟪v1, v2⟫_ℝ| ^ 2 ≤ (‖v1‖ * ‖v2‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v1 v2) 2
  have hin : ⟪v1, v2⟫_ℝ = ∑ i : Fin d, f i ^ 2 := by simp [v1, v2, PiLp.inner_apply]
  have hv1 : ‖v1‖ ^ 2 = ∑ i : Fin d, f i ^ 4 := by
    simp [v1, EuclideanSpace.real_norm_sq_eq,
      show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring]
  have hv2 : ‖v2‖ ^ 2 = (d : ℝ) := by simp [v2, EuclideanSpace.real_norm_sq_eq]
  have h4 : ‖WithLp.toLp 2 f‖ ^ 4 = (∑ i : Fin d, f i ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, EuclideanSpace.real_norm_sq_eq]
  rw [h4, ← hin, ← sq_abs]
  calc |⟪v1, v2⟫_ℝ| ^ 2 ≤ (‖v1‖ * ‖v2‖) ^ 2 := hcs
    _ = ‖v2‖ ^ 2 * ‖v1‖ ^ 2 := by ring
    _ = (d : ℝ) * ∑ i : Fin d, f i ^ 4 := by rw [hv1, hv2]

/-- Core bounded-$C^2$ martingale theorem for `discountedBrownianDynkinProcess`: if `u ∈ C^2`,
`u`, `Df`, and `D^2 u` are globally bounded, and `D^2 u` is uniformly continuous, then
`discountedBrownianDynkinProcess c u (euclideanDisplacedProcess x₀ W)` is an `ℱ`-martingale. -/
theorem martingale_discountedBrownianDynkinProcess_of_bounded {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ i ω, Continuous (W i · ω)) (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (huc : UniformContinuous (iteratedFDeriv ℝ 2 u))
    {C₀ C₁ C₂ : ℝ} (hb0 : ∀ x, |u x| ≤ C₀) (hb1 : ∀ x, ‖fderiv ℝ u x‖ ≤ C₁)
    (hb2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₂) :
    Martingale (discountedBrownianDynkinProcess c u (euclideanDisplacedProcess x₀ W)) ℱ P := by
  have := hW.isProbabilityMeasure
  let X := euclideanDisplacedProcess x₀ W
  let M := discountedBrownianDynkinProcess c u X
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess x₀ fun i ↦ hW_cont i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess x₀ fun i ↦ hW.2.2.1 i
  have hM_sadp : StronglyAdapted ℱ M :=
    stronglyAdapted_discountedBrownianDynkinProcess c hu hX_adp hX_cont
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hb0 0)
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hb1 0)
  have hC₂_nn : 0 ≤ C₂ := (norm_nonneg _).trans (hb2 0)
  let CΔ : ℝ := (d : ℝ) * C₂
  have hΔ_bd : ∀ x, |Δ u x| ≤ CΔ := laplacian_abs_le_of_iteratedFDeriv_le u hb2
  have hM_int (t : ℝ≥0) : Integrable (M t) P := by
    let Emax : ℝ := max 1 (Real.exp (c * (t : ℝ) / 2))
    have hEmax_bd : ∀ s ∈ Icc (0 : ℝ) (t : ℝ), Real.exp (c * s / 2) ≤ Emax := fun s hs ↦ by
      rcases le_total c 0 with hc | hc
      · exact (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])).trans (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr (by nlinarith [hs.2])).trans (le_max_right _ _)
    refine Integrable.of_bound ((hM_sadp t).mono (ℱ.le t)).aestronglyMeasurable
      (Emax * C₀ + C₀ + (t : ℝ) * (Emax * ((|c| / 2) * C₀ + (1 / 2 : ℝ) * CΔ)))
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [M]
    rw [Real.norm_eq_abs, discountedBrownianDynkinProcess_apply]
    have hterm1 : |Real.exp (c * (t : ℝ) / 2) * u (X t ω)| ≤ Emax * C₀ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hEmax_bd t ⟨NNReal.coe_nonneg t, le_rfl⟩) (hb0 _) (abs_nonneg _)
        (by positivity)
    have hterm3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := Emax * ((|c| / 2) * C₀ + (1 / 2 : ℝ) * CΔ))
      (f := fun s ↦ Real.exp (c * s / 2) *
        ((c / 2) * u (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ u (X s.toNNReal ω))) fun s hs ↦ by
        rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hs
        rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
        have hg_bd : |(c / 2) * u (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ u (X s.toNNReal ω)| ≤
            (|c| / 2) * C₀ + (1 / 2 : ℝ) * CΔ :=
          (abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul, abs_div, abs_two]
                exact mul_le_mul_of_nonneg_left (hb0 _) (by positivity))
            (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                exact mul_le_mul_of_nonneg_left (hΔ_bd _) (by positivity)))
        exact mul_le_mul (hEmax_bd s ⟨hs.1.le, hs.2⟩) hg_bd (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at hterm3
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hterm1 (hb0 (X 0 ω))))
      (hterm3.trans_eq (mul_comm _ (t : ℝ))))
  refine (martingale_iff_forall_setIntegral_sub_eq_zero hM_sadp hM_int).mpr fun s t hst A hA ↦ ?_
  rcases eq_or_lt_of_le hst with rfl | hst_lt; · simp
  let μ4 : ℝ := ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1)
  let Emax : ℝ := max (Real.exp (c * (s : ℝ) / 2)) (Real.exp (c * (t : ℝ) / 2))
  have hEmax_pos : 0 < Emax := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hEmax_bd : ∀ r ∈ Icc (s : ℝ) (t : ℝ), Real.exp (c * r / 2) ≤ Emax := fun r hr ↦ by
    rcases le_total c 0 with hc | hc
    · exact (Real.exp_le_exp.mpr (by nlinarith [hr.1])).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith [hr.2])).trans (le_max_right _ _)
  have hst_pos : (0 : ℝ) < (t : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst_lt)
  have hmain_bound : ∀ ε > 0, |∫ ω in A, (M t ω - M s ω) ∂P| ≤
      (1 / 2 : ℝ) * Emax * ε * (d : ℝ) * ((t : ℝ) - (s : ℝ)) := by
    intro ε hε
    obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    have hosc_uc : ∀ z w, dist z w < δ_uc →
        ‖iteratedFDeriv ℝ 2 u z - iteratedFDeriv ℝ 2 u w‖ ≤ ε :=
      fun z w hzw ↦ (dist_eq_norm (iteratedFDeriv ℝ 2 u z) (iteratedFDeriv ℝ 2 u w) ▸ hδ_uc hzw).le
    let Δt_seq (n : ℕ) : ℝ≥0 := (t - s) / ((2 ^ n : ℕ) : ℝ≥0)
    let τ_seq (n k : ℕ) : ℝ≥0 := s + (k : ℝ≥0) * Δt_seq n
    let φ : ℝ → ℝ := fun r ↦ Real.exp (c * r / 2)
    let E_time (n k : ℕ) (ω : Ω) : ℝ := ∫ r in (τ_seq n k : ℝ)..(τ_seq n (k + 1) : ℝ),
      ((c / 2) * φ r * (u (X (τ_seq n (k + 1)) ω) - u (X r.toNNReal ω)) +
        (1 / 2 : ℝ) * (φ (τ_seq n k) * Δ u (X (τ_seq n k) ω) - φ r * Δ u (X r.toNNReal ω)))
    let Rem (n k : ℕ) (ω : Ω) : ℝ :=
      let Y := X (τ_seq n (k + 1)) ω - X (τ_seq n k) ω
      φ (τ_seq n k) * (u (X (τ_seq n (k + 1)) ω) - u (X (τ_seq n k) ω) -
        iteratedFDeriv ℝ 1 u (X (τ_seq n k) ω) (fun _ ↦ Y) -
        (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u (X (τ_seq n k) ω) (fun _ ↦ Y))
    let Dk (n k : ℕ) (ω : Ω) : ℝ :=
      let Y := X (τ_seq n (k + 1)) ω - X (τ_seq n k) ω
      φ (τ_seq n k) * (iteratedFDeriv ℝ 1 u (X (τ_seq n k) ω) (fun _ ↦ Y) +
        (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u (X (τ_seq n k) ω) (fun _ ↦ Y) -
        (1 / 2 : ℝ) * Δ u (X (τ_seq n k) ω) * (Δt_seq n : ℝ))
    have hτ_mono (n k : ℕ) : τ_seq n k ≤ τ_seq n (k + 1) :=
      add_le_add_right (mul_le_mul_of_nonneg_right (by norm_cast; omega)
        (zero_le (a := Δt_seq n))) s
    have hτ_ge_s (n k : ℕ) : s ≤ τ_seq n k := le_self_add
    have hτ_top (n : ℕ) : τ_seq n (2 ^ n) = t := NNReal.eq <| by
      simp only [τ_seq, Δt_seq, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_div, NNReal.coe_sub hst]
      have hNne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hNne]; ring
    have hτ_le_t (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ n) : τ_seq n k ≤ t := by
      rw [← hτ_top n]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
        (zero_le (a := Δt_seq n))) s
    have hτ_sub (n k : ℕ) : τ_seq n (k + 1) - τ_seq n k = Δt_seq n := by
      apply NNReal.eq; rw [NNReal.coe_sub (hτ_mono n k)]; dsimp only [τ_seq]; push_cast; ring
    have hΔt_coe (n : ℕ) : (Δt_seq n : ℝ) = ((t : ℝ) - (s : ℝ)) / ((2 ^ n : ℕ) : ℝ) := by
      simp [Δt_seq, NNReal.coe_sub hst]
    have hE_k_bound (n k : ℕ) (hk : k < 2 ^ n) (ω : Ω) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
        (hb₁ : ∀ r ∈ Icc (τ_seq n k : ℝ) (τ_seq n (k + 1) : ℝ),
          |u (X (τ_seq n (k + 1)) ω) - u (X r.toNNReal ω)| ≤ B₁)
        (hb₂ : ∀ r ∈ Icc (τ_seq n k : ℝ) (τ_seq n (k + 1) : ℝ),
          |φ (τ_seq n k) * Δ u (X (τ_seq n k) ω) - φ r * Δ u (X r.toNNReal ω)| ≤ B₂) :
        |E_time n k ω| ≤ ((|c| / 2) * Emax * B₁ + (1 / 2 : ℝ) * B₂) * (Δt_seq n : ℝ) := by
      have hk_le : (τ_seq n k : ℝ) ≤ (τ_seq n (k + 1) : ℝ) := NNReal.coe_le_coe.mpr (hτ_mono n k)
      have hk_sub : (τ_seq n (k + 1) : ℝ) - (τ_seq n k : ℝ) = (Δt_seq n : ℝ) := by
        rw [← NNReal.coe_sub (hτ_mono n k), hτ_sub n k]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (τ_seq n k : ℝ)) (b := (τ_seq n (k + 1) : ℝ))
        (C := (|c| / 2) * Emax * B₁ + (1 / 2 : ℝ) * B₂)
        (f := fun r ↦ (c / 2) * φ r * (u (X (τ_seq n (k + 1)) ω) - u (X r.toNNReal ω)) +
          (1 / 2 : ℝ) * (φ (τ_seq n k) * Δ u (X (τ_seq n k) ω) -
            φ r * Δ u (X r.toNNReal ω))) fun r hr ↦ by
          rw [Set.uIoc_of_le hk_le] at hr
          have hr_st : r ∈ Icc (s : ℝ) (t : ℝ) :=
            ⟨(NNReal.coe_le_coe.mpr (hτ_ge_s n k)).trans hr.1.le,
              hr.2.trans (NNReal.coe_le_coe.mpr (hτ_le_t n hk))⟩
          have ht1 : |(c / 2) * φ r * (u (X (τ_seq n (k + 1)) ω) - u (X r.toNNReal ω))| ≤
              (|c| / 2) * Emax * B₁ := by
            rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hEmax_bd r hr_st) (by positivity))
              (hb₁ r ⟨hr.1.le, hr.2⟩) (abs_nonneg _) (by positivity)
          have ht2 : |(1 / 2 : ℝ) * (φ (τ_seq n k) * Δ u (X (τ_seq n k) ω) -
              φ r * Δ u (X r.toNNReal ω))| ≤ (1 / 2 : ℝ) * B₂ := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            exact mul_le_mul_of_nonneg_left (hb₂ r ⟨hr.1.le, hr.2⟩) (by positivity)
          exact (Real.norm_eq_abs _).trans_le ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      simpa [E_time, Real.norm_eq_abs, hk_sub, abs_of_nonneg (NNReal.coe_nonneg _)] using hb
    have hE_sum_bound (n : ℕ) (ω : Ω) :
        |∑ k ∈ Finset.range (2 ^ n), E_time n k ω| ≤
          ((|c| / 2) * Emax * (2 * C₀) + Emax * CΔ) * ((t : ℝ) - (s : ℝ)) := by
      calc |∑ k ∈ Finset.range (2 ^ n), E_time n k ω|
          ≤ ∑ k ∈ Finset.range (2 ^ n), |E_time n k ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range (2 ^ n),
              (((|c| / 2) * Emax * (2 * C₀) + Emax * CΔ) * (Δt_seq n : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
            have hb_end := hE_k_bound n k hk_lt ω (2 * C₀) (2 * (Emax * CΔ))
              (by positivity) (by positivity)
              (fun r _ ↦ (abs_sub _ _).trans
                ((add_le_add (hb0 _) (hb0 _)).trans_eq (two_mul C₀).symm))
              (fun r hr ↦ by
                have hτk_st : (τ_seq n k : ℝ) ∈ Icc (s : ℝ) (t : ℝ) :=
                  ⟨NNReal.coe_le_coe.mpr (hτ_ge_s n k), NNReal.coe_le_coe.mpr (hτ_le_t n hk_lt.le)⟩
                have hr_st : r ∈ Icc (s : ℝ) (t : ℝ) :=
                  ⟨hτk_st.1.trans hr.1, hr.2.trans (NNReal.coe_le_coe.mpr (hτ_le_t n hk_lt))⟩
                have h1 : |φ (τ_seq n k) * Δ u (X (τ_seq n k) ω)| ≤ Emax * CΔ := by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  exact mul_le_mul (hEmax_bd _ hτk_st) (hΔ_bd _) (abs_nonneg _) hEmax_pos.le
                have h2 : |φ r * Δ u (X r.toNNReal ω)| ≤ Emax * CΔ := by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  exact mul_le_mul (hEmax_bd _ hr_st) (hΔ_bd _) (abs_nonneg _) hEmax_pos.le
                exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (two_mul (Emax * CΔ)).symm))
            simpa only [show (1 / 2 : ℝ) * (2 * (Emax * CΔ)) = Emax * CΔ by ring] using hb_end
        _ = ((|c| / 2) * Emax * (2 * C₀) + Emax * CΔ) * ((t : ℝ) - (s : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hΔt_coe]
            have hNne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hNne]
    have hE_ae_zero : ∀ ω, Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 ^ n), E_time n k ω) atTop
        (𝓝 0) := by
      intro ω; rw [Metric.tendsto_nhds]; intro η hη
      let η₁ : ℝ := η / (((|c| + 1) * Emax + 1) * ((t : ℝ) - (s : ℝ)))
      let η₂ : ℝ := η / (2 * ((t : ℝ) - (s : ℝ)))
      have hFu_c : Continuous (fun r : ℝ ↦ u (X r.toNNReal ω)) :=
        hu.continuous.comp ((hX_cont ω).comp continuous_real_toNNReal)
      have hFΔ_c : Continuous (fun r : ℝ ↦ φ r * Δ u (X r.toNNReal ω)) :=
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul
          (hu.continuous_laplacian.comp ((hX_cont ω).comp continuous_real_toNNReal))
      obtain ⟨δ₁, hδ₁, hosc₁⟩ := Metric.uniformContinuousOn_iff_le.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hFu_c.continuousOn) η₁ (by positivity)
      obtain ⟨δ₂, hδ₂, hosc₂⟩ := Metric.uniformContinuousOn_iff_le.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hFΔ_c.continuousOn) η₂ (by positivity)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((t : ℝ) - (s : ℝ)) / min δ₁ δ₂)
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hmesh : (Δt_seq n : ℝ) ≤ min δ₁ δ₂ := by
        have h2n : ((t : ℝ) - (s : ℝ)) / min δ₁ δ₂ < ((2 ^ n : ℕ) : ℝ) :=
          hN₀.trans_le (by exact_mod_cast hn.trans (Nat.lt_two_pow_self (n := n)).le)
        rw [div_lt_iff₀ (lt_min hδ₁ hδ₂)] at h2n
        rw [hΔt_coe n, div_le_iff₀ (by positivity)]; linarith
      rw [Real.dist_eq, sub_zero]
      have hterm_le : ∀ k ∈ Finset.range (2 ^ n),
          |E_time n k ω| ≤ ((|c| / 2) * Emax * η₁ + (1 / 2 : ℝ) * η₂) * (Δt_seq n : ℝ) := by
        intro k hk
        have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
        have hk_sub : (τ_seq n (k + 1) : ℝ) - (τ_seq n k : ℝ) = (Δt_seq n : ℝ) := by
          rw [← NNReal.coe_sub (hτ_mono n k), hτ_sub n k]
        have hτk_st : (τ_seq n k : ℝ) ∈ Icc (s : ℝ) (t : ℝ) :=
          ⟨NNReal.coe_le_coe.mpr (hτ_ge_s n k), NNReal.coe_le_coe.mpr (hτ_le_t n hk_lt.le)⟩
        have hτk1_st : (τ_seq n (k + 1) : ℝ) ∈ Icc (s : ℝ) (t : ℝ) :=
          ⟨NNReal.coe_le_coe.mpr (hτ_ge_s n (k + 1)), NNReal.coe_le_coe.mpr (hτ_le_t n hk_lt)⟩
        refine hE_k_bound n k hk_lt ω η₁ η₂ (by positivity) (by positivity)
          (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · have hr_st : r ∈ Icc (s : ℝ) (t : ℝ) := ⟨hτk_st.1.trans hr.1, hr.2.trans hτk1_st.2⟩
          have hd1 : dist (τ_seq n (k + 1) : ℝ) r ≤ δ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.2)]
            exact (sub_le_sub_left hr.1 _).trans (hk_sub.le.trans (hmesh.trans (min_le_left _ _)))
          have hfu := hosc₁ _ hτk1_st r hr_st hd1; rw [Real.dist_eq] at hfu
          simpa [Real.toNNReal_coe] using hfu
        · have hr_st : r ∈ Icc (s : ℝ) (t : ℝ) := ⟨hτk_st.1.trans hr.1, hr.2.trans hτk1_st.2⟩
          have hd2 : dist (τ_seq n k : ℝ) r ≤ δ₂ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.1)]
            exact (sub_le_sub_right hr.2 _).trans (hk_sub.le.trans (hmesh.trans (min_le_right _ _)))
          have hfΔ := hosc₂ _ hτk_st r hr_st hd2; rw [Real.dist_eq] at hfΔ
          simpa [Real.toNNReal_coe] using hfΔ
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hterm_le).trans_lt ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hΔt_coe n]
      have hNne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
      have hts_ne : (t : ℝ) - (s : ℝ) ≠ 0 := hst_pos.ne'
      have heq : ((2 ^ n : ℕ) : ℝ) * (((|c| / 2) * Emax * η₁ + (1 / 2 : ℝ) * η₂) *
          (((t : ℝ) - (s : ℝ)) / ((2 ^ n : ℕ) : ℝ))) =
          η * (((|c| / 2) * Emax) / ((|c| + 1) * Emax + 1) + 1 / 4) := by
        dsimp only [η₁, η₂]; field_simp [hNne, hts_ne]; ring
      rw [heq]
      have hf1 : ((|c| / 2) * Emax) / ((|c| + 1) * Emax + 1) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [hEmax_pos, abs_nonneg c]
      nlinarith
    have hstep_terms (n k : ℕ) (hk : k < 2 ^ n) :
        Integrable (fun ω ↦ A.indicator (Dk n k) ω) P ∧ ∫ ω in A, Dk n k ω ∂P = 0 ∧
          Integrable (fun ω ↦ A.indicator (Rem n k) ω) P ∧
            |∫ ω in A, Rem n k ω ∂P| ≤
              (1 / 2 : ℝ) * Emax * ε * (d : ℝ) * (Δt_seq n : ℝ) +
                Emax * (C₂ / δ_uc ^ 2) * (d : ℝ) ^ 2 * μ4 * (Δt_seq n : ℝ) ^ 2 := by
      let Δt : ℝ≥0 := Δt_seq n; let sm : ℝ := Real.sqrt (Δt : ℝ)
      have hsm_sq : sm ^ 2 = (Δt : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg Δt)
      let uk := τ_seq n k; let uk1 := τ_seq n (k + 1)
      have huk_le : uk ≤ uk1 := hτ_mono n k
      obtain ⟨hind_c, hind_f⟩ := hW.2.2.2 huk_le
      let δ : Fin d → Ω → ℝ := fun i ω ↦ W i uk1 ω - W i uk ω
      let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ WithLp.toLp 2 (fun i ↦ δ i ω)
      have hX_step (ω : Ω) : X uk1 ω - X uk ω = Y ω := by ext i; simp [X, Y, δ]
      have hX_add (ω : Ω) : X uk1 ω = X uk ω + Y ω := by ext i; simp [X, Y, δ, add_assoc]
      have hδ_meas (i : Fin d) : Measurable (δ i) :=
        ((hW.2.2.1 i uk1).sub ((hW.2.2.1 i uk).mono (ℱ.mono huk_le) le_rfl)).mono
          (ℱ.le uk1) le_rfl
      have hδ_law (i : Fin d) : HasLaw (δ i) (gaussianReal 0 Δt) P := by
        have hl := (hW.2.1 i).hasLaw_sub_of_le huk_le; rwa [hτ_sub n k] at hl
      have hδ_int1 (i : Fin d) : Integrable (δ i) P :=
        (hδ_law i).map_eq ▸ integrable_map_measure aestronglyMeasurable_id (hδ_meas i).aemeasurable
          |>.mp ((memLp_id_gaussianReal 1).integrable le_rfl)
      have hδ_int2 (i : Fin d) : Integrable (fun ω ↦ δ i ω ^ 2) P :=
        (hδ_law i).map_eq ▸ integrable_map_measure (by fun_prop) (hδ_meas i).aemeasurable
          |>.mp (memLp_id_gaussianReal 2).integrable_sq
      have hδ_int4 (i : Fin d) : Integrable (fun ω ↦ δ i ω ^ 4) P := by
        have hi : Integrable (fun x : ℝ ↦ ‖x‖ ^ 4) (gaussianReal 0 Δt) :=
          (memLp_id_gaussianReal 4).integrable_norm_pow (by norm_num)
        have heq4 : (fun x : ℝ ↦ ‖x‖ ^ 4) = fun x : ℝ ↦ x ^ 4 := by
          ext x; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        rwa [heq4, ← (hδ_law i).map_eq,
          integrable_map_measure (by fun_prop) (hδ_meas i).aemeasurable] at hi
      have hδ_int_mul (i j : Fin d) : Integrable (fun ω ↦ δ i ω * δ j ω) P :=
        ((hδ_int2 i).add (hδ_int2 j)).mono'
          ((hδ_meas i).aestronglyMeasurable.mul (hδ_meas j).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
            have h2 := two_mul_le_add_sq |δ i ω| |δ j ω|; simp only [sq_abs] at h2
            linarith [sq_nonneg (δ i ω), sq_nonneg (δ j ω)])
      have hδ_mean (i : Fin d) : ∫ ω, δ i ω ∂P = 0 := by
        have h1 : ∫ ω, δ i ω ∂P = ∫ x : ℝ, x ∂(P.map (δ i)) :=
          (integral_map (hδ_meas i).aemeasurable aestronglyMeasurable_id).symm
        rw [h1, (hδ_law i).map_eq, integral_id_gaussianReal]
      have hδ_sq (i : Fin d) : ∫ ω, δ i ω * δ i ω ∂P = (Δt : ℝ) := by
        have hv : Var[δ i; P] = (Δt : ℝ) := by
          rw [← variance_id_map (hδ_meas i).aemeasurable, (hδ_law i).map_eq,
            variance_id_gaussianReal]
        rw [variance_eq_integral (hδ_meas i).aemeasurable] at hv
        simpa only [hδ_mean i, sub_zero, sq] using hv
      have hδ_cross {i j : Fin d} (hij : i ≠ j) : ∫ ω, δ i ω * δ j ω ∂P = 0 := by
        rw [(hind_c.indepFun hij).integral_fun_mul_eq_mul_integral
          (hδ_meas i).aestronglyMeasurable (hδ_meas j).aestronglyMeasurable, hδ_mean i, zero_mul]
      have hδ_pow4 (i : Fin d) : ∫ ω, δ i ω ^ 4 ∂P = (Δt : ℝ) ^ 2 * μ4 := by
        have hmap_g : (gaussianReal 0 1).map (fun x : ℝ ↦ sm * x) = gaussianReal 0 Δt := by
          rw [gaussianReal_map_const_mul]; congr 1; · ring
          · apply Subtype.ext; simp [hsm_sq]
        have hc_pow : Continuous (fun x : ℝ ↦ x ^ 4) := continuous_id.pow 4
        rw [← integral_map (hδ_meas i).aemeasurable hc_pow.aestronglyMeasurable,
          (hδ_law i).map_eq, ← hmap_g,
          integral_map (measurable_const_mul sm).aemeasurable hc_pow.aestronglyMeasurable]
        have hpull : (fun x : ℝ ↦ (sm * x) ^ 4) = fun x : ℝ ↦ (Δt : ℝ) ^ 2 * x ^ 4 := by
          ext x; rw [mul_pow, show sm ^ 4 = (sm ^ 2) ^ 2 by ring, hsm_sq]
        simp_rw [hpull]; exact integral_const_mul ((Δt : ℝ) ^ 2) _
      have hA_uk : MeasurableSet[ℱ uk] A := ℱ.mono (hτ_ge_s n k) A hA
      have hfactor_filt {Φ : Ω → ℝ} (hΦ_m : Measurable[ℱ uk] Φ) {Bbd : ℝ}
          (hΦ_b : ∀ ω, ‖Φ ω‖ ≤ Bbd) {Ψ : (Fin d → ℝ) → ℝ} (hΨ_m : Measurable Ψ)
          (hΨ_int : Integrable (fun ω ↦ Ψ (fun i ↦ δ i ω)) P) :
          Integrable (fun ω ↦ Φ ω * Ψ (fun i ↦ δ i ω)) P ∧
            ∫ ω, Φ ω * Ψ (fun i ↦ δ i ω) ∂P =
              (∫ ω, Φ ω ∂P) * ∫ ω, Ψ (fun i ↦ δ i ω) ∂P := by
        have hΦ_meas : Measurable Φ := hΦ_m.mono (ℱ.le uk) le_rfl
        have hint : Integrable (fun ω ↦ Φ ω * Ψ (fun i ↦ δ i ω)) P :=
          (hΨ_int.norm.const_mul Bbd).mono'
            (hΦ_meas.aestronglyMeasurable.mul hΨ_int.aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hΦ_b ω) (norm_nonneg _))
        have hind_Ψ : IndepFun Φ (fun ω ↦ Ψ (fun i ↦ δ i ω)) P :=
          ((IndepFun_iff_Indep _ _ P).mpr
            (indep_of_indep_of_le_left hind_f.symm hΦ_m.comap_le)).comp measurable_id hΨ_m
        exact ⟨hint, hind_Ψ.integral_fun_mul_eq_mul_integral
          hΦ_meas.aestronglyMeasurable hΨ_int.aestronglyMeasurable⟩
      let b := EuclideanSpace.basisFun (Fin d) ℝ
      let Φ1 : Fin d → Ω → ℝ := fun i ↦ A.indicator
        fun ω' ↦ iteratedFDeriv ℝ 1 u (X uk ω') (fun _ ↦ b i)
      let Φ2 : Fin d → Fin d → Ω → ℝ := fun i j ↦ A.indicator
        fun ω' ↦ iteratedFDeriv ℝ 2 u (X uk ω') ![b i, b j]
      have hΦ1_m (i : Fin d) : Measurable[ℱ uk] (Φ1 i) := Measurable.indicator
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ℝ
          (fun _ ↦ b i)).continuous.comp
          (hu.continuous_iteratedFDeriv (by simp))).measurable.comp (hX_adp uk)) hA_uk
      have hΦ1_b (i : Fin d) (ω : Ω) : ‖Φ1 i ω‖ ≤ C₁ := by
        by_cases hω : ω ∈ A
        · simp only [Φ1, Set.indicator_of_mem hω]
          have hop := (iteratedFDeriv ℝ 1 u (X uk ω)).le_opNorm (fun _ : Fin 1 ↦ b i)
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
            b.norm_eq_one i, mul_one] at hop
          exact hop.trans (by simpa [norm_iteratedFDeriv_one] using hb1 (X uk ω))
        · simp [Φ1, Set.indicator_of_notMem hω, hC₁_nn]
      have hΦ2_m (i j : Fin d) : Measurable[ℱ uk] (Φ2 i j) := Measurable.indicator
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ
          ![b i, b j]).continuous.comp
          (hu.continuous_iteratedFDeriv le_rfl)).measurable.comp (hX_adp uk)) hA_uk
      have hΦ2_b (i j : Fin d) (ω : Ω) : ‖Φ2 i j ω‖ ≤ C₂ := by
        by_cases hω : ω ∈ A
        · simp only [Φ2, Set.indicator_of_mem hω]
          have hop := (iteratedFDeriv ℝ 2 u (X uk ω)).le_opNorm ![b i, b j]
          have hprod : ∏ r : Fin 2, ‖![b i, b j] r‖ = 1 := by
            simp [Fin.prod_univ_two, b.norm_eq_one]
          rw [hprod, mul_one] at hop; exact hop.trans (hb2 _)
        · simp [Φ2, Set.indicator_of_notMem hω, hC₂_nn]
      let L1 : Ω → ℝ := fun ω ↦ ∑ i : Fin d, Φ1 i ω * δ i ω
      let L2 : Ω → ℝ := fun ω ↦ (2 : ℝ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d, Φ2 i j ω * (δ i ω * δ j ω)
      let L3 : Ω → ℝ := A.indicator fun ω' ↦ (1 / 2 : ℝ) * Δ u (X uk ω') * (Δt : ℝ)
      have hL1_fac (i : Fin d) := hfactor_filt (hΦ1_m i) (hΦ1_b i) (measurable_pi_apply i)
        (hδ_int1 i)
      have hL2_fac (i j : Fin d) := hfactor_filt (hΦ2_m i j) (hΦ2_b i j)
        (Ψ := fun f ↦ f i * f j) ((measurable_pi_apply i).mul (measurable_pi_apply j))
        (hδ_int_mul i j)
      have hL1_int : Integrable L1 P := integrable_finsetSum _ fun i _ ↦ (hL1_fac i).1
      have hL2_int : Integrable L2 P :=
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hL2_fac i j).1
          ).const_mul (2 : ℝ)⁻¹
      have hL3_int : Integrable L3 P := by
        refine Integrable.of_bound ((Measurable.indicator ((measurable_const.mul
          (hu.continuous_laplacian.measurable.comp (measurable_euclideanDisplacedProcess x₀
            (fun i t ↦ (hW.2.2.1 i t).mono (ℱ.le t) le_rfl) uk))).mul measurable_const)
          (ℱ.le uk A hA_uk)).aestronglyMeasurable) ((1 / 2 : ℝ) * CΔ * (Δt : ℝ))
          (Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ A
        · simp only [L3, Set.indicator_of_mem hω, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (NNReal.coe_nonneg Δt)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hΔ_bd _) (by positivity)) (NNReal.coe_nonneg Δt)
        · dsimp only [L3]; rw [Set.indicator_of_notMem hω, norm_zero]; positivity
      have hL1_zero : ∫ ω, L1 ω ∂P = 0 := by
        rw [integral_finsetSum _ fun i _ ↦ (hL1_fac i).1]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [(hL1_fac i).2, hδ_mean i, mul_zero]
      have hL2_eq_L3 : ∫ ω, L2 ω ∂P = ∫ ω, L3 ω ∂P := by
        simp only [L2, integral_const_mul]
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ (hL2_fac i j).1]
        have hsum_ij : (∑ i : Fin d, ∫ ω, ∑ j : Fin d, Φ2 i j ω * (δ i ω * δ j ω) ∂P) =
            ∑ i : Fin d, (∫ ω, Φ2 i i ω ∂P) * (Δt : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun j _ ↦ (hL2_fac i j).1, Finset.sum_eq_single i]
          · rw [(hL2_fac i i).2, hδ_sq i]
          · intro j _ hij; rw [(hL2_fac i j).2, hδ_cross hij.symm, mul_zero]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        have hΦ2_int (i : Fin d) : Integrable (Φ2 i i) P :=
          Integrable.of_bound ((hΦ2_m i i).mono (ℱ.le uk) le_rfl).aestronglyMeasurable C₂
            (Eventually.of_forall (hΦ2_b i i))
        rw [hsum_ij, ← Finset.sum_mul, ← integral_finsetSum _ fun i _ ↦ hΦ2_int i]
        have hpt (ω : Ω) : (2 : ℝ)⁻¹ * ((∑ i : Fin d, Φ2 i i ω) * (Δt : ℝ)) = L3 ω := by
          by_cases hω : ω ∈ A
          · simp only [Φ2, L3, Set.indicator_of_mem hω]
            rw [← congrFun
              (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) (X uk ω)]; ring
          · simp [Φ2, L3, Set.indicator_of_notMem hω]
        rw [← integral_mul_const, ← integral_const_mul, funext hpt]
      have hDk_eq (ω : Ω) : A.indicator (Dk n k) ω = φ uk * (L1 ω + L2 ω - L3 ω) := by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]; dsimp only [Dk]
          rw [show X (τ_seq n (k + 1)) ω - X (τ_seq n k) ω = Y ω from hX_step ω,
            cmlm_apply_one_sum, cmlm_apply_two_sum]
          have h1s : (∑ i : Fin d, Y ω i *
              iteratedFDeriv ℝ 1 u (X (τ_seq n k) ω) (fun _ ↦ b i)) = L1 ω := by
            dsimp only [L1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Φ1, Set.indicator_of_mem hω, Y, b, uk, mul_comm]
          have h2s : (∑ i : Fin d, ∑ j : Fin d, (Y ω i * Y ω j) *
              iteratedFDeriv ℝ 2 u (X (τ_seq n k) ω) ![b i, b j]) =
              ∑ i : Fin d, ∑ j : Fin d, Φ2 i j ω * (δ i ω * δ j ω) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Φ2, Set.indicator_of_mem hω, Y, b, uk, mul_comm]
          rw [h1s, h2s]; simp only [L2, L3, Set.indicator_of_mem hω, uk, Δt]
        · simp [Set.indicator_of_notMem hω, L1, L2, L3, Φ1, Φ2]
      have hDk_int : Integrable (fun ω ↦ A.indicator (Dk n k) ω) P :=
        funext hDk_eq ▸ ((hL1_int.add hL2_int).sub hL3_int).const_mul (φ uk)
      have hDk_zero : ∫ ω in A, Dk n k ω ∂P = 0 := by
        rw [← integral_indicator (ℱ.le s A hA), funext hDk_eq, integral_const_mul,
          integral_sub (f := fun ω ↦ L1 ω + L2 ω) (hL1_int.add hL2_int) hL3_int,
          integral_add hL1_int hL2_int, hL1_zero, zero_add, hL2_eq_L3, sub_self, mul_zero]
      have hY_sq_eq (ω : Ω) : ‖Y ω‖ ^ 2 = ∑ i : Fin d, δ i ω ^ 2 := by
        simp [Y, EuclideanSpace.real_norm_sq_eq]
      have hY_pow4_le (ω : Ω) : ‖Y ω‖ ^ 4 ≤ (d : ℝ) * ∑ i : Fin d, δ i ω ^ 4 :=
        norm_pow4_le_card_sum (fun i ↦ δ i ω)
      have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := by
        simp_rw [hY_sq_eq]; exact integrable_finsetSum _ fun i _ ↦ hδ_int2 i
      have hY_pow4_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 4) P :=
        ((integrable_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦
          hδ_int4 i).const_mul (d : ℝ)).mono'
          (((WithLp.measurable_toLp 2 _).comp
            (measurable_pi_iff.mpr hδ_meas)).norm.pow_const 4).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]; exact hY_pow4_le ω)
      have hXu : Measurable (X uk) := (hX_adp uk).mono (ℱ.le uk) le_rfl
      have hXu1 : Measurable (X uk1) := (hX_adp uk1).mono (ℱ.le uk1) le_rfl
      have hRem_meas : Measurable (fun ω ↦ A.indicator (Rem n k) ω) := by
        refine Measurable.indicator ?_ (ℱ.le s A hA)
        have h1m : Measurable (fun ω ↦ iteratedFDeriv ℝ 1 u (X uk ω) (fun _ ↦ Y ω)) := by
          rw [show (fun ω ↦ iteratedFDeriv ℝ 1 u (X uk ω) (fun _ ↦ Y ω)) =
              fun ω ↦ ∑ i : Fin d, δ i ω * iteratedFDeriv ℝ 1 u (X uk ω) (fun _ ↦ b i) from
            funext fun ω ↦ (cmlm_apply_one_sum _ _).trans (by simp [Y, b])]
          exact Finset.measurable_sum _ fun i _ ↦ (hδ_meas i).mul
            (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ℝ
              (fun _ ↦ b i)).continuous.comp
              (hu.continuous_iteratedFDeriv (by simp))).measurable.comp hXu)
        have h2m : Measurable (fun ω ↦ iteratedFDeriv ℝ 2 u (X uk ω) (fun _ ↦ Y ω)) := by
          rw [show (fun ω ↦ iteratedFDeriv ℝ 2 u (X uk ω) (fun _ ↦ Y ω)) =
              fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, (δ i ω * δ j ω) *
                iteratedFDeriv ℝ 2 u (X uk ω) ![b i, b j] from
            funext fun ω ↦ (cmlm_apply_two_sum _ _).trans (by simp [Y, b])]
          exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
            ((hδ_meas i).mul (hδ_meas j)).mul
              (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ
                ![b i, b j]).continuous.comp
                (hu.continuous_iteratedFDeriv le_rfl)).measurable.comp hXu)
        rw [show Rem n k = fun ω ↦ φ uk * (u (X uk1 ω) - u (X uk ω) -
            iteratedFDeriv ℝ 1 u (X uk ω) (fun _ ↦ Y ω) -
            (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u (X uk ω) (fun _ ↦ Y ω)) from
          funext fun ω ↦ by dsimp only [Rem, uk, uk1]; rw [hX_step ω]]
        exact measurable_const.mul ((((hu.continuous.measurable.comp hXu1).sub
          (hu.continuous.measurable.comp hXu)).sub h1m).sub (measurable_const.mul h2m))
      have hφ_le : φ uk ≤ Emax :=
        hEmax_bd (uk : ℝ)
          ⟨NNReal.coe_le_coe.mpr (hτ_ge_s n k), NNReal.coe_le_coe.mpr (hτ_le_t n hk.le)⟩
      have hpt_bd (ω : Ω) : ‖A.indicator (Rem n k) ω‖ ≤
          (1 / 2 : ℝ) * Emax * ε * ‖Y ω‖ ^ 2 + Emax * (C₂ / δ_uc ^ 2) * ‖Y ω‖ ^ 4 := by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, Real.norm_eq_abs]
          have hrem_pt := taylor_second_remainder_bound hu hb2 hδ_uc_pos hosc_uc (X uk ω) (Y ω)
          rw [← hX_add ω] at hrem_pt
          have hRem_eq : Rem n k ω = φ uk * (u (X uk1 ω) - u (X uk ω) -
              iteratedFDeriv ℝ 1 u (X uk ω) (fun _ ↦ Y ω) -
              (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u (X uk ω) (fun _ ↦ Y ω)) := by
            dsimp only [Rem, uk, uk1]; rw [hX_step ω]
          rw [hRem_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc φ uk * |u (X uk1 ω) - u (X uk ω) -
                  iteratedFDeriv ℝ 1 u (X uk ω) (fun _ ↦ Y ω) -
                  (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u (X uk ω) (fun _ ↦ Y ω)|
              ≤ Emax * ((1 / 2 : ℝ) * ε * ‖Y ω‖ ^ 2 + (C₂ / δ_uc ^ 2) * ‖Y ω‖ ^ 4) :=
                mul_le_mul hφ_le hrem_pt (abs_nonneg _) hEmax_pos.le
            _ = _ := by ring
        · rw [Set.indicator_of_notMem hω, norm_zero]
          exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity)
      have hdom_int := (hY_sq_int.const_mul ((1 / 2 : ℝ) * Emax * ε)).add
        (hY_pow4_int.const_mul (Emax * (C₂ / δ_uc ^ 2)))
      have hRem_int := hdom_int.mono' hRem_meas.aestronglyMeasurable (Eventually.of_forall hpt_bd)
      refine ⟨hDk_int, hDk_zero, hRem_int, ?_⟩
      rw [← integral_indicator (ℱ.le s A hA)]
      have hY_sq_val : ∫ ω, ‖Y ω‖ ^ 2 ∂P = (d : ℝ) * (Δt : ℝ) := by
        simp_rw [hY_sq_eq]; rw [integral_finsetSum _ fun i _ ↦ hδ_int2 i]
        have hsq' (i : Fin d) : ∫ ω, δ i ω ^ 2 ∂P = (Δt : ℝ) := by simpa only [sq] using hδ_sq i
        simp [hsq']
      have hY_pow4_val : ∫ ω, ‖Y ω‖ ^ 4 ∂P ≤ (d : ℝ) ^ 2 * μ4 * (Δt : ℝ) ^ 2 := by
        have hi := integral_mono hY_pow4_int
          ((integrable_finsetSum _ fun i _ ↦ hδ_int4 i).const_mul (d : ℝ)) hY_pow4_le
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hδ_int4 i] at hi
        simp_rw [hδ_pow4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hi
        linarith [show (d : ℝ) * ((d : ℝ) * ((Δt : ℝ) ^ 2 * μ4)) =
          (d : ℝ) ^ 2 * μ4 * (Δt : ℝ) ^ 2 by ring]
      calc |∫ ω, A.indicator (Rem n k) ω ∂P|
          ≤ ∫ ω, ‖A.indicator (Rem n k) ω‖ ∂P := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ A.indicator (Rem n k) ω)
        _ ≤ ∫ ω, ((1 / 2 : ℝ) * Emax * ε * ‖Y ω‖ ^ 2 +
              Emax * (C₂ / δ_uc ^ 2) * ‖Y ω‖ ^ 4) ∂P :=
            integral_mono hRem_int.norm hdom_int hpt_bd
        _ = (1 / 2 : ℝ) * Emax * ε * ∫ ω, ‖Y ω‖ ^ 2 ∂P +
              Emax * (C₂ / δ_uc ^ 2) * ∫ ω, ‖Y ω‖ ^ 4 ∂P := by
            rw [integral_add (hY_sq_int.const_mul _) (hY_pow4_int.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (1 / 2 : ℝ) * Emax * ε * ((d : ℝ) * (Δt : ℝ)) +
              Emax * (C₂ / δ_uc ^ 2) * ((d : ℝ) ^ 2 * μ4 * (Δt : ℝ) ^ 2) := by
            rw [hY_sq_val]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hY_pow4_val (by positivity))
        _ = _ := by ring
    have htel (n : ℕ) (ω : Ω) : M t ω - M s ω =
        ∑ k ∈ Finset.range (2 ^ n), (E_time n k ω + Dk n k ω + Rem n k ω) := by
      have htel_M : ∑ k ∈ Finset.range (2 ^ n), (M (τ_seq n (k + 1)) ω - M (τ_seq n k) ω) =
          M t ω - M s ω := by
        rw [Finset.sum_range_sub (fun k ↦ M (τ_seq n k) ω), show τ_seq n 0 = s by simp [τ_seq],
          hτ_top n]
      rw [← htel_M]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub_M := discountedBrownianDynkinProcess_sub c hu (hX_cont ω)
        (τ_seq n k) (τ_seq n (k + 1))
      have hφ_int : φ (τ_seq n (k + 1)) - φ (τ_seq n k) =
          ∫ r in (τ_seq n k : ℝ)..(τ_seq n (k + 1) : ℝ), (c / 2) * φ r := by
        have hd : ∀ r ∈ uIcc (τ_seq n k : ℝ) (τ_seq n (k + 1) : ℝ),
            HasDerivAt φ ((c / 2) * φ r) r := fun r _ ↦ by
          have harg : HasDerivAt (fun t : ℝ ↦ c * t / 2) (c / 2) r :=
            (((hasDerivAt_id r).const_mul c).div_const 2).congr_deriv (by simp)
          change HasDerivAt (Real.exp ∘ fun t : ℝ ↦ c * t / 2) ((c / 2) * φ r) r
          exact ((Real.hasDerivAt_exp (c * r / 2)).comp r harg).congr_deriv (by dsimp [φ]; ring)
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (Real.continuous_exp.comp
            ((continuous_const.mul continuous_id).div_const 2))).intervalIntegrable _ _)).symm
      have hE_eq : E_time n k ω =
          (φ (τ_seq n (k + 1)) - φ (τ_seq n k)) * u (X (τ_seq n (k + 1)) ω) +
          φ (τ_seq n k) * ((1 / 2 : ℝ) * Δ u (X (τ_seq n k) ω) * (Δt_seq n : ℝ)) -
          ∫ r in (τ_seq n k : ℝ)..(τ_seq n (k + 1) : ℝ),
            φ r * ((c / 2) * u (X r.toNNReal ω) + (1 / 2 : ℝ) * Δ u (X r.toNNReal ω)) := by
        have h1 : (φ (τ_seq n (k + 1)) - φ (τ_seq n k)) * u (X (τ_seq n (k + 1)) ω) =
            ∫ r in (τ_seq n k : ℝ)..(τ_seq n (k + 1) : ℝ),
              (c / 2) * φ r * u (X (τ_seq n (k + 1)) ω) := by
          rw [hφ_int, intervalIntegral.integral_mul_const]
        have h2 : φ (τ_seq n k) * ((1 / 2 : ℝ) * Δ u (X (τ_seq n k) ω) * (Δt_seq n : ℝ)) =
            ∫ _ in (τ_seq n k : ℝ)..(τ_seq n (k + 1) : ℝ),
              (1 / 2 : ℝ) * (φ (τ_seq n k) * Δ u (X (τ_seq n k) ω)) := by
          rw [intervalIntegral.integral_const, ← NNReal.coe_sub (hτ_mono n k), hτ_sub n k,
            smul_eq_mul]; ring
        have hc1 : IntervalIntegrable (fun r ↦ (c / 2) * φ r * u (X (τ_seq n (k + 1)) ω))
            volume (τ_seq n k : ℝ) (τ_seq n (k + 1) : ℝ) :=
          ((continuous_const.mul (Real.continuous_exp.comp
            ((continuous_const.mul continuous_id).div_const 2))).mul
            continuous_const).intervalIntegrable _ _
        have hc3 := (continuous_discounted_integrand c hu (hX_cont ω)).intervalIntegrable
          (μ := volume) (τ_seq n k : ℝ) (τ_seq n (k + 1) : ℝ)
        rw [h1, h2, ← intervalIntegral.integral_add hc1 intervalIntegrable_const,
          ← intervalIntegral.integral_sub (hc1.add intervalIntegrable_const) hc3]
        exact intervalIntegral.integral_congr fun r _ ↦ by ring
      change M (τ_seq n (k + 1)) ω - M (τ_seq n k) ω = E_time n k ω + Dk n k ω + Rem n k ω
      rw [hsub_M, hE_eq]; dsimp only [Dk, Rem, φ]; ring
    have hsum_E_int (n : ℕ) : Integrable (fun ω ↦ A.indicator
        (fun ω' ↦ ∑ k ∈ Finset.range (2 ^ n), E_time n k ω') ω) P := by
      have hsum_eq : (fun ω ↦ A.indicator (fun ω' ↦ ∑ k ∈ Finset.range (2 ^ n), E_time n k ω') ω) =
          fun ω ↦ A.indicator (fun ω' ↦ M t ω' - M s ω') ω -
            ∑ k ∈ Finset.range (2 ^ n), (A.indicator (Dk n k) ω + A.indicator (Rem n k) ω) := by
        ext ω; by_cases hω : ω ∈ A
        · simp only [Set.indicator_of_mem hω, htel n ω]; rw [← Finset.sum_sub_distrib]
          congr 1; ext k; ring
        · simp [Set.indicator_of_notMem hω]
      rw [hsum_eq]
      exact (((hM_int t).sub (hM_int s)).indicator (ℱ.le s A hA)).sub
        (integrable_finsetSum _ fun k hk ↦
          (hstep_terms n k (Finset.mem_range.mp hk)).1.add
            (hstep_terms n k (Finset.mem_range.mp hk)).2.2.1)
    have hstep_n (n : ℕ) :
        |∫ ω in A, (M t ω - M s ω) ∂P| ≤
          |∫ ω in A, (∑ k ∈ Finset.range (2 ^ n), E_time n k ω) ∂P| +
            (1 / 2 : ℝ) * Emax * ε * (d : ℝ) * ((t : ℝ) - (s : ℝ)) +
            Emax * (C₂ / δ_uc ^ 2) * (d : ℝ) ^ 2 * μ4 * ((t : ℝ) - (s : ℝ)) ^ 2 / 2 ^ n := by
      have hDk_i (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :=
        (hstep_terms n k (Finset.mem_range.mp hk)).1
      have hRem_i (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :=
        (hstep_terms n k (Finset.mem_range.mp hk)).2.2.1
      have hsplit_main : ∫ ω in A, (M t ω - M s ω) ∂P =
          (∫ ω in A, (∑ k ∈ Finset.range (2 ^ n), E_time n k ω) ∂P) +
            ∑ k ∈ Finset.range (2 ^ n), ∫ ω in A, Rem n k ω ∂P := by
        rw [← integral_indicator (ℱ.le s A hA), ← integral_indicator (ℱ.le s A hA)]
        have heq_ind : (fun ω ↦ A.indicator (fun ω' ↦ M t ω' - M s ω') ω) =
            fun ω ↦ (A.indicator (fun ω' ↦ ∑ k ∈ Finset.range (2 ^ n), E_time n k ω') ω +
              ∑ k ∈ Finset.range (2 ^ n), A.indicator (Dk n k) ω) +
              ∑ k ∈ Finset.range (2 ^ n), A.indicator (Rem n k) ω := by
          ext ω; by_cases hω : ω ∈ A
          · simp only [Set.indicator_of_mem hω, htel n ω, Finset.sum_add_distrib]
          · simp [Set.indicator_of_notMem hω]
        have hDk_sum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
            A.indicator (Dk n k) ω) P := integrable_finsetSum _ hDk_i
        have hRem_sum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
            A.indicator (Rem n k) ω) P := integrable_finsetSum _ hRem_i
        have hsum_add_int : Integrable (fun ω ↦
            A.indicator (fun ω' ↦ ∑ k ∈ Finset.range (2 ^ n), E_time n k ω') ω +
              ∑ k ∈ Finset.range (2 ^ n), A.indicator (Dk n k) ω) P :=
          (hsum_E_int n).add hDk_sum_int
        rw [heq_ind, integral_add hsum_add_int hRem_sum_int,
          integral_add (hsum_E_int n) hDk_sum_int, integral_finsetSum _ hDk_i,
          integral_finsetSum _ hRem_i]
        simp_rw [integral_indicator (ℱ.le s A hA)]
        rw [Finset.sum_eq_zero fun k hk ↦ (hstep_terms n k (Finset.mem_range.mp hk)).2.1, add_zero]
      have hRem_sum_bd : |∑ k ∈ Finset.range (2 ^ n), ∫ ω in A, Rem n k ω ∂P| ≤
          (1 / 2 : ℝ) * Emax * ε * (d : ℝ) * ((t : ℝ) - (s : ℝ)) +
            Emax * (C₂ / δ_uc ^ 2) * (d : ℝ) ^ 2 * μ4 * ((t : ℝ) - (s : ℝ)) ^ 2 / 2 ^ n := by
        calc |∑ k ∈ Finset.range (2 ^ n), ∫ ω in A, Rem n k ω ∂P|
            ≤ ∑ k ∈ Finset.range (2 ^ n), |∫ ω in A, Rem n k ω ∂P| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range (2 ^ n), ((1 / 2 : ℝ) * Emax * ε * (d : ℝ) * (Δt_seq n : ℝ) +
                Emax * (C₂ / δ_uc ^ 2) * (d : ℝ) ^ 2 * μ4 * (Δt_seq n : ℝ) ^ 2) :=
              Finset.sum_le_sum fun k hk ↦ (hstep_terms n k (Finset.mem_range.mp hk)).2.2.2
          _ = _ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hΔt_coe n]; push_cast
              have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
              field_simp [h2ne]
      rw [hsplit_main]
      exact ((abs_add_le _ _).trans (add_le_add le_rfl hRem_sum_bd)).trans_eq (add_assoc _ _ _).symm
    have hE_tend : Tendsto (fun n ↦ |∫ ω in A, (∑ k ∈ Finset.range (2 ^ n), E_time n k ω) ∂P|)
        atTop (𝓝 0) := by
      have h_int_tend : Tendsto (fun n ↦ ∫ ω, A.indicator
          (fun ω' ↦ ∑ k ∈ Finset.range (2 ^ n), E_time n k ω') ω ∂P) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
        refine tendsto_integral_of_dominated_convergence
          (fun _ ↦ ((|c| / 2) * Emax * (2 * C₀) + Emax * CΔ) * ((t : ℝ) - (s : ℝ)))
          (fun n ↦ (hsum_E_int n).aestronglyMeasurable) (integrable_const _)
          (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
        · by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω, Real.norm_eq_abs]; exact hE_sum_bound n ω
          · rw [Set.indicator_of_notMem hω, norm_zero]; exact mul_nonneg (by positivity) hst_pos.le
        · by_cases hω : ω ∈ A
          · simp_rw [Set.indicator_of_mem hω]; exact hE_ae_zero ω
          · simp [Set.indicator_of_notMem hω]
      simpa [integral_indicator (ℱ.le s A hA)] using h_int_tend.abs
    have hpow2_tend : Tendsto (fun n : ℕ ↦ Emax * (C₂ / δ_uc ^ 2) * (d : ℝ) ^ 2 * μ4 *
        ((t : ℝ) - (s : ℝ)) ^ 2 / 2 ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact ge_of_tendsto (by simpa using (hE_tend.add tendsto_const_nhds).add hpow2_tend)
      (Eventually.of_forall hstep_n)
  by_contra hne
  have hpos : 0 < |∫ ω in A, (M t ω - M s ω) ∂P| := abs_pos.mpr hne
  let ε : ℝ := |∫ ω in A, (M t ω - M s ω) ∂P| / ((Emax * (d : ℝ) * ((t : ℝ) - (s : ℝ))) + 1)
  have hle1 : Emax * (d : ℝ) * ((t : ℝ) - (s : ℝ)) /
      ((Emax * (d : ℝ) * ((t : ℝ) - (s : ℝ))) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hb := hmain_bound ε (div_pos hpos (by positivity))
  have heq : (1 / 2 : ℝ) * Emax * ε * (d : ℝ) * ((t : ℝ) - (s : ℝ)) =
      (1 / 2 : ℝ) * |∫ ω in A, (M t ω - M s ω) ∂P| *
        (Emax * (d : ℝ) * ((t : ℝ) - (s : ℝ)) /
          ((Emax * (d : ℝ) * ((t : ℝ) - (s : ℝ))) + 1)) := by dsimp only [ε]; ring
  rw [heq] at hb; nlinarith

/-- **Brownian Dynkin martingale for compactly supported $C^2$ functions**: for
`IsFilteredIndepPreBrownian ℱ W P` with continuous coordinate sample paths, `x₀ : EuclideanSpace
ℝ (Fin d)`, and `u ∈ C^2` with compact support, `discountedBrownianDynkinProcess c u
(euclideanDisplacedProcess x₀ W)` is an `ℱ`-martingale under `P`. -/
theorem martingale_discountedBrownianDynkinProcess {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ i ω, Continuous (W i · ω)) (x₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hucs : HasCompactSupport u) :
    Martingale (discountedBrownianDynkinProcess c u (euclideanDisplacedProcess x₀ W)) ℱ P := by
  obtain ⟨Cg, _, hCg⟩ := hucs.exists_bound_iteratedFDeriv_of_contDiff hu
  have hb0 : ∀ x, |u x| ≤ Cg := fun x ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hCg 0 (Nat.zero_le 2) x
  have hb1 : ∀ x, ‖fderiv ℝ u x‖ ≤ Cg := fun x ↦ by
    simpa [norm_iteratedFDeriv_one] using hCg 1 (by decide) x
  have hb2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ Cg := fun x ↦ hCg 2 le_rfl x
  have huc : UniformContinuous (iteratedFDeriv ℝ 2 u) :=
    (hucs.iteratedFDeriv 2).uniformContinuous_of_continuous (hu.continuous_iteratedFDeriv le_rfl)
  exact martingale_discountedBrownianDynkinProcess_of_bounded hW hW_cont x₀ c hu huc hb0 hb1 hb2

end DiscountedDynkin

end Papers.arxiv_2311_09456

end
