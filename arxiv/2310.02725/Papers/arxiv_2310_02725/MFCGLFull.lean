module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2310_02725.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Full Mean-Field Complex Ginzburg–Landau Equation: Orbits and Exact Stability

Full-system vector fields, exact collective periodic orbits, co-rotating Fréchet linearizations,
and linear stability boundaries for the globally diffusively coupled mean-field complex
Ginzburg–Landau equation (MF-CGLE) in Nicks, Allen, and Coombes, *Insights into oscillator network
dynamics using a phase-isostable framework* (`arXiv:2310.02725v1`).

Each isolated node evolves according to the planar Stuart–Landau Hopf normal form `mfcglF c₂`
(equivalent under `toComplex` to $z - (1 + i c_2)\|z\|^2 z$), coupled all-to-all with weights
`globalCoupling N` via the linear diffusive operator `mfcglG c₁` (equivalent to
$(1 + i c_1)(z_j - z_i)$). The coupled $N$-oscillator vector field `mfcglNetworkRHS` agrees
identically with `coupledNetworkRHS` from `Defs`. Passing to the autonomous co-rotating frame
`mfcglCorotatingRHS` via `planarRot`, we establish the exact chain-rule trajectory equivalence
`hasDerivAt_mfcglCorotating_iff`, identify `mfcglSyncOrbit` and `mfcglSplayOrbit` as equilibria of
`mfcglCorotatingRHS`, compute its network Fréchet derivative `mfcglCorotatingLinearization`, and
derive the exact $2 \times 2$ linear stability matrices `mfcglFullSyncMatrix`,
`mfcglFullAntisyncMatrix` ($N = 2$), and `mfcglFullSplayMatrix` ($N \ge 3$) together with their
marginal stability boundaries $\varepsilon_s$, $\varepsilon_a$, and $\varepsilon_0$.

## Main declarations

- `Papers.«arxiv-2310.02725».MFCGL.toComplex`, `mfcglF`, `mfcglG`, `mfcglFComplex`,
  `mfcglGComplex`, `toComplex_mfcglF`, `toComplex_mfcglG`: real and complex MF-CGLE node and
  coupling vector fields and their coordinate equivalence.
- `Papers.«arxiv-2310.02725».MFCGL.mfcglNetworkRHS`, `mfcglNetworkRHS_eq_coupledNetworkRHS`,
  `mfcglNetworkRHS_eq_coupledNetworkRHS_fun`: globally coupled $N$-oscillator MF-CGLE right-hand
  side and exact identification with `Papers.«arxiv-2310.02725».coupledNetworkRHS`.
- `Papers.«arxiv-2310.02725».MFCGL.mfcglLimitCycle`, `mfcglSyncOrbit`, `mfcglSplayPhase`,
  `mfcglSplayOrbit`, `hasDerivAt_mfcglLimitCycle`, `hasDerivAt_mfcglSyncOrbit`,
  `hasDerivAt_mfcglSplayOrbit`: exact periodic limit cycle, synchronous trajectory, and splay
  trajectory (reusing `splayPhase`) solving the full MF-CGLE ODEs.
- `Papers.«arxiv-2310.02725».MFCGL.planarRot`, `mfcglCorotatingRHS`,
  `hasDerivAt_mfcglCorotating_iff`, `mfcglSyncOrbit_eq_planarRot`,
  `mfcglCorotatingRHS_sync_eq_zero`, `mfcglSplayOrbit_eq_planarRot`,
  `mfcglCorotatingRHS_splay_eq_zero`, `mfcglCorotatingLinearization`,
  `hasFDerivAt_mfcglCorotatingRHS`: co-rotating MF-CGLE vector field, chain-rule trajectory
  equivalence, synchrony/splay equilibria, and network Fréchet derivative.
- `Papers.«arxiv-2310.02725».MFCGL.mfcglFullSyncMatrix`, `hasFDerivAt_mfcglCorotatingRHS_sync`,
  `mfcglEpsSync`, `mfcglFullSyncMatrix_det_eq_zero_iff`, `mfcglFullSyncMatrix_hurwitz_iff`:
  co-rotating transverse linearization for full synchrony and exact boundary $\varepsilon_s$.
- `Papers.«arxiv-2310.02725».MFCGL.mfcglFullAntisyncMatrix`,
  `hasFDerivAt_mfcglCorotatingRHS_antisync`, `mfcglFullAntisyncMatrix_trace`,
  `mfcglFullAntisyncMatrix_det`, `mfcglFullAntisyncMatrix_det_eq_zero_iff`: co-rotating
  synchrony-ward linearization for $N = 2$ antisynchrony and quadratic boundary equation.
- `Papers.«arxiv-2310.02725».MFCGL.mfcglFullSplayMatrix`, `splayFourierMode`,
  `hasFDerivAt_mfcglCorotatingRHS_splay`, `mfcglFullSplayBoundaryPoly`,
  `mfcglFullSplayMatrix_hopf_iff`: co-rotating $q = \pm 1$ Fourier linearization for the $N \ge 3$
  splay state and exact Hopf marginal stability locus $\varepsilon_0$.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- `\label{sec:MFCGL}` (`\label{eq:MFCGL}` and `\label{eq:fullnetwork}` specialization):
  `toComplex`, `mfcglF`, `mfcglG`, `mfcglFComplex`, `mfcglGComplex`, `toComplex_mfcglF`,
  `toComplex_mfcglG`, `mfcglNetworkRHS`, `mfcglNetworkRHS_eq_coupledNetworkRHS`,
  `mfcglLimitCycle`, `mfcglLimitCycle_periodic`, `mfcglSyncOrbit`, `mfcglSplayPhase`,
  `mfcglSplayOrbit`, `hasDerivAt_mfcglLimitCycle`, `hasDerivAt_mfcglSyncOrbit`,
  `hasDerivAt_mfcglSplayOrbit`, `planarRot`, `mfcglCorotatingRHS`,
  `hasDerivAt_mfcglCorotating_iff`, `mfcglSyncOrbit_eq_planarRot`,
  `mfcglCorotatingRHS_sync_eq_zero`, `mfcglSplayOrbit_eq_planarRot`,
  `mfcglCorotatingRHS_splay_eq_zero`, `mfcglCorotatingLinearization`,
  `hasFDerivAt_mfcglCorotatingRHS`.
- `\label{eq:syncstab}`: `mfcglFullSyncMatrix`, `hasFDerivAt_mfcglCorotatingRHS_sync`,
  `mfcglEpsSync`, `mfcglFullSyncMatrix_trace`, `mfcglFullSyncMatrix_det`,
  `mfcglFullSyncMatrix_det_eq_zero_iff`, `mfcglFullSyncMatrix_hurwitz_iff`.
- `\label{eq:antisyncstab}`: `mfcglFullAntisyncMatrix`, `hasFDerivAt_mfcglCorotatingRHS_antisync`,
  `mfcglFullAntisyncMatrix_trace`, `mfcglFullAntisyncMatrix_det`,
  `mfcglFullAntisyncMatrix_det_eq_zero_iff`.
- `\label{eq:splaystab}`: `mfcglFullSplayMatrix`, `splayFourierMode`,
  `hasFDerivAt_mfcglCorotatingRHS_splay`, `mfcglFullSplayBoundaryPoly`,
  `mfcglFullSplayMatrix_trace`, `mfcglFullSplayMatrix_det`, `mfcglFullSplayMatrix_hopf_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725.MFCGL

open Dynamics MeasureTheory
open scoped BigOperators Matrix

/-! ### Trigonometric sums over `splayPhase` and planar derivative helpers -/

/-- Orthogonality of discrete complex exponential harmonics over `Fin N`: for $N \ge 1$ and
$k \in \mathbb{Z}$, $\sum_{m=0}^{N-1} \exp(i \cdot 2\pi m k / N)$ equals $N$ when $N \mid k$ and
$0$ otherwise. -/
theorem sum_exp_splay_harmonic {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    (∑ m : Fin N,
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℕ) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hNc0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  set w : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ))
  have hterm : ∀ m : Fin N,
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℕ) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        w ^ (m : ℕ) := fun m ↦ by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm]; rw [Fin.sum_univ_eq_sum_range (fun m ↦ w ^ m)]
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hw1 : w = 1 := by
      dsimp only [w]
      rw [show Complex.I * ((2 * Real.pi * ((N * q : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNc0]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hw1]
  · have hw_ne : w ≠ 1 := by
      intro hw1; rw [Complex.exp_eq_one_iff] at hw1; rcases hw1 with ⟨q, hq⟩
      apply hdiv; refine ⟨q, ?_⟩
      have hfac : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) / (N : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) / (N : ℂ))
            = Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
          _ = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by ring
      have hscaled : (k : ℂ) = (N : ℂ) * (q : ℂ) :=
        ((div_eq_iff hNc0).mp (mul_left_cancel₀ hfac h1)).trans (mul_comm _ _)
      exact_mod_cast hscaled
    have hwN : w ^ N = 1 := by
      rw [← Complex.exp_nat_mul,
        show (N : ℂ) * (Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNc0]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [geom_sum_eq hw_ne, hwN, sub_self, zero_div]

private lemma sum_exp_splayPhase_zero {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    (∑ j : Fin N, Complex.exp (Complex.I * ((α + splayPhase N j : ℝ) : ℂ))) = 0 := by
  have hndiv : ¬ (N : ℤ) ∣ (1 : ℤ) := fun h ↦ by have := Int.le_of_dvd one_pos h; omega
  have hfac : (∑ j : Fin N, Complex.exp (Complex.I * ((α + splayPhase N j : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (α : ℂ)) * ∑ j : Fin N, Complex.exp
        (Complex.I * ((2 * Real.pi * (j : ℕ) * ((1 : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [splayPhase_apply, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hfac, sum_exp_splay_harmonic (by omega) 1,
    ite_eq_right_iff.mpr (fun h ↦ (hndiv h).elim), mul_zero]

/-- Vanishing cosine sum over shifted splay phases: for $N \ge 2$ and $\alpha \in \mathbb{R}$,
$\sum_{j=0}^{N-1} \cos(\alpha + \Phi_j) = 0$. -/
theorem sum_cos_add_splayPhase {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    (∑ j : Fin N, Real.cos (α + splayPhase N j)) = 0 := by
  have hre := congrArg Complex.re (sum_exp_splayPhase_zero hN α)
  simp only [Complex.re_sum, Complex.zero_re] at hre
  rw [← hre]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

/-- Vanishing sine sum over shifted splay phases: for $N \ge 2$ and $\alpha \in \mathbb{R}$,
$\sum_{j=0}^{N-1} \sin(\alpha + \Phi_j) = 0$. -/
theorem sum_sin_add_splayPhase {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    (∑ j : Fin N, Real.sin (α + splayPhase N j)) = 0 := by
  have him := congrArg Complex.im (sum_exp_splayPhase_zero hN α)
  simp only [Complex.im_sum, Complex.zero_im] at him
  rw [← him]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

private lemma hasDerivAt_fin2 {f : ℝ → Fin 2 → ℝ} {f' : Fin 2 → ℝ} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ f s 0) (f' 0) t)
    (h1 : HasDerivAt (fun s ↦ f s 1) (f' 1) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact h0
  · exact h1

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s)) (-a * Real.sin (a * t)) t :=
  ((Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (a * s)) (a * Real.cos (a * t)) t :=
  ((Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)

/-! ### Real and complex MF-CGLE vector fields and network bridge -/

/-- Canonical real-coordinate identification mapping $(x_0, x_1) \in \mathbb{R}^2$ to
$x_0 + i x_1 \in \mathbb{C}$. -/
def toComplex (x : Fin 2 → ℝ) : ℂ := ⟨x 0, x 1⟩
@[simp, grind =] theorem toComplex_re (x : Fin 2 → ℝ) : (toComplex x).re = x 0 := rfl
@[simp, grind =] theorem toComplex_im (x : Fin 2 → ℝ) : (toComplex x).im = x 1 := rfl

/-- Isolated Stuart–Landau node vector field of the MF-CGLE in real planar coordinates:
$\vec{F}(x, y) = (x - (x - c_2 y)(x^2 + y^2),\, y - (y + c_2 x)(x^2 + y^2))^T$. -/
def mfcglF (c₂ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 - (x 0 - c₂ * x 1) * (x 0 ^ 2 + x 1 ^ 2),
    x 1 - (x 1 + c₂ * x 0) * (x 0 ^ 2 + x 1 ^ 2)]

theorem mfcglF_def (c₂ : ℝ) (x : Fin 2 → ℝ) :
    mfcglF c₂ x = ![x 0 - (x 0 - c₂ * x 1) * (x 0 ^ 2 + x 1 ^ 2),
      x 1 - (x 1 + c₂ * x 0) * (x 0 ^ 2 + x 1 ^ 2)] := rfl
@[simp, grind =] theorem mfcglF_apply_zero (c₂ : ℝ) (x : Fin 2 → ℝ) :
    mfcglF c₂ x 0 = x 0 - (x 0 - c₂ * x 1) * (x 0 ^ 2 + x 1 ^ 2) := rfl
@[simp, grind =] theorem mfcglF_apply_one (c₂ : ℝ) (x : Fin 2 → ℝ) :
    mfcglF c₂ x 1 = x 1 - (x 1 + c₂ * x 0) * (x 0 ^ 2 + x 1 ^ 2) := rfl

/-- Pairwise diffusive coupling vector field of the MF-CGLE in real planar coordinates:
$\vec{G}((x_i, y_i), (x_j, y_j)) =
  (x_j - x_i - c_1(y_j - y_i),\, y_j - y_i + c_1(x_j - x_i))^T$. -/
def mfcglG (c₁ : ℝ) (x y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![y 0 - x 0 - c₁ * (y 1 - x 1), y 1 - x 1 + c₁ * (y 0 - x 0)]

theorem mfcglG_def (c₁ : ℝ) (x y : Fin 2 → ℝ) :
    mfcglG c₁ x y = ![y 0 - x 0 - c₁ * (y 1 - x 1), y 1 - x 1 + c₁ * (y 0 - x 0)] := rfl
@[simp, grind =] theorem mfcglG_apply_zero (c₁ : ℝ) (x y : Fin 2 → ℝ) :
    mfcglG c₁ x y 0 = y 0 - x 0 - c₁ * (y 1 - x 1) := rfl
@[simp, grind =] theorem mfcglG_apply_one (c₁ : ℝ) (x y : Fin 2 → ℝ) :
    mfcglG c₁ x y 1 = y 1 - x 1 + c₁ * (y 0 - x 0) := rfl

/-- Self-coupling vanishes identically: $\vec{G}(\vec{x}, \vec{x}) = 0$. -/
@[simp] theorem mfcglG_self (c₁ : ℝ) (x : Fin 2 → ℝ) : mfcglG c₁ x x = 0 := by
  ext i; fin_cases i <;> simp [mfcglG]

/-- Complex Stuart–Landau form $z - (1 + i c_2)\|z\|^2 z$ of the isolated MF-CGLE node. -/
noncomputable def mfcglFComplex (c₂ : ℝ) (z : ℂ) : ℂ :=
  z - (1 + Complex.I * (c₂ : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ) * z
theorem mfcglFComplex_def (c₂ : ℝ) (z : ℂ) :
    mfcglFComplex c₂ z = z - (1 + Complex.I * (c₂ : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ) * z := rfl

/-- Complex diffusive coupling $(1 + i c_1)(w - z)$ of the MF-CGLE. -/
def mfcglGComplex (c₁ : ℝ) (z w : ℂ) : ℂ := (1 + Complex.I * (c₁ : ℂ)) * (w - z)
theorem mfcglGComplex_def (c₁ : ℝ) (z w : ℂ) :
    mfcglGComplex c₁ z w = (1 + Complex.I * (c₁ : ℂ)) * (w - z) := rfl

/-- The planar vector field `mfcglF` corresponds to `mfcglFComplex` under `toComplex`. -/
theorem toComplex_mfcglF (c₂ : ℝ) (x : Fin 2 → ℝ) :
    toComplex (mfcglF c₂ x) = mfcglFComplex c₂ (toComplex x) := by
  have hnorm : ‖toComplex x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]
  rw [mfcglFComplex, hnorm]
  set r : ℝ := x 0 ^ 2 + x 1 ^ 2
  apply Complex.ext
  · simp only [toComplex, mfcglF, Matrix.cons_val_zero, Complex.sub_re, Complex.mul_re,
      Complex.add_re, Complex.one_re, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im, mul_zero, zero_mul,
      sub_zero, add_zero, one_mul, zero_add]
    dsimp only [r]; ring
  · simp only [toComplex, mfcglF, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.sub_im,
      Complex.mul_im, Complex.add_re, Complex.one_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_re,
      mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_add]
    dsimp only [r]; ring

/-- The planar coupling `mfcglG` corresponds to `mfcglGComplex` under `toComplex`. -/
theorem toComplex_mfcglG (c₁ : ℝ) (x y : Fin 2 → ℝ) :
    toComplex (mfcglG c₁ x y) = mfcglGComplex c₁ (toComplex x) (toComplex y) := by
  apply Complex.ext <;> simp [mfcglG, mfcglGComplex, toComplex]

/-- Right-hand side $\vec{F}(\vec{x}_i) + (\varepsilon / N) \sum_{j=0}^{N-1} \vec{G}(\vec{x}_i,
\vec{x}_j)$ of the globally coupled $N$-oscillator MF-CGLE network. -/
noncomputable def mfcglNetworkRHS (N : ℕ) (c₁ c₂ ε : ℝ)
    (x : Fin N → Fin 2 → ℝ) (i : Fin N) : Fin 2 → ℝ :=
  mfcglF c₂ (x i) + (ε / (N : ℝ)) • ∑ j : Fin N, mfcglG c₁ (x i) (x j)

theorem mfcglNetworkRHS_def (N : ℕ) (c₁ c₂ ε : ℝ) (x : Fin N → Fin 2 → ℝ) (i : Fin N) :
    mfcglNetworkRHS N c₁ c₂ ε x i =
      mfcglF c₂ (x i) + (ε / (N : ℝ)) • ∑ j : Fin N, mfcglG c₁ (x i) (x j) := rfl

/-- Exact bridge identifying the $N$-oscillator MF-CGLE vector field `mfcglNetworkRHS` with the
general coupled network carrier `coupledNetworkRHS` under `globalCoupling N`. -/
theorem mfcglNetworkRHS_eq_coupledNetworkRHS (N : ℕ) (c₁ c₂ ε : ℝ)
    (x : Fin N → Fin 2 → ℝ) (i : Fin N) :
    mfcglNetworkRHS N c₁ c₂ ε x i =
      coupledNetworkRHS (mfcglF c₂) (mfcglG c₁) ε (globalCoupling N) x i := by
  rw [mfcglNetworkRHS_def, coupledNetworkRHS_def (w := fun a b ↦ globalCoupling N a b)]
  congr 1; simp only [globalCoupling_apply, ← Finset.smul_sum, smul_smul]; congr 1; ring

/-- Function-level equality between `mfcglNetworkRHS` and `coupledNetworkRHS` on
`globalCoupling N`. -/
theorem mfcglNetworkRHS_eq_coupledNetworkRHS_fun (N : ℕ) (c₁ c₂ ε : ℝ) :
    mfcglNetworkRHS N c₁ c₂ ε =
      coupledNetworkRHS (mfcglF c₂) (mfcglG c₁) ε (globalCoupling N) := by
  ext x i k; exact congrFun (mfcglNetworkRHS_eq_coupledNetworkRHS N c₁ c₂ ε x i) k

/-! ### Exact limit cycle, synchronous orbit, and splay orbit -/

/-- Uncoupled unit-circle limit cycle $\vec{x}^\gamma(t) = (\cos(c_2 t), -\sin(c_2 t))^T$ of the
isolated MF-CGLE node. -/
noncomputable def mfcglLimitCycle (c₂ t : ℝ) : Fin 2 → ℝ :=
  ![Real.cos (c₂ * t), -Real.sin (c₂ * t)]

theorem mfcglLimitCycle_def (c₂ t : ℝ) :
    mfcglLimitCycle c₂ t = ![Real.cos (c₂ * t), -Real.sin (c₂ * t)] := rfl

/-- Every point on `mfcglLimitCycle` has unit Euclidean norm squared:
$x^\gamma_0(t)^2 + x^\gamma_1(t)^2 = 1$. -/
theorem mfcglLimitCycle_norm_sq (c₂ t : ℝ) :
    (mfcglLimitCycle c₂ t 0) ^ 2 + (mfcglLimitCycle c₂ t 1) ^ 2 = 1 := by
  simp only [mfcglLimitCycle, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
  exact Real.cos_sq_add_sin_sq (c₂ * t)

/-- Complex representation of the limit cycle:
`toComplex (mfcglLimitCycle c₂ t) = exp(-i c₂ t)`. -/
theorem toComplex_mfcglLimitCycle (c₂ t : ℝ) :
    toComplex (mfcglLimitCycle c₂ t) = Complex.exp (-Complex.I * ((c₂ * t : ℝ) : ℂ)) := by
  rw [show Complex.exp (-Complex.I * ((c₂ * t : ℝ) : ℂ)) =
    Complex.exp (((-(c₂ * t) : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]; rfl
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]; rfl

/-- The curve `mfcglLimitCycle c₂` solves the isolated node ODE
$\dot{\vec{x}} = \vec{F}(\vec{x})$. -/
theorem hasDerivAt_mfcglLimitCycle (c₂ t : ℝ) :
    HasDerivAt (mfcglLimitCycle c₂) (mfcglF c₂ (mfcglLimitCycle c₂ t)) t := by
  have hsq : Real.cos (c₂ * t) ^ 2 + (-Real.sin (c₂ * t)) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.cos_sq_add_sin_sq (c₂ * t)
  refine hasDerivAt_fin2 ?_ ?_
  · exact (hasDerivAt_cos_mul c₂ t).congr_deriv (by
      simp only [mfcglF, mfcglLimitCycle, Matrix.cons_val_zero, Matrix.cons_val_one, hsq]; ring)
  · exact (hasDerivAt_sin_mul c₂ t).neg.congr_deriv (by
      simp only [mfcglF, mfcglLimitCycle, Matrix.cons_val_zero, Matrix.cons_val_one, hsq]; ring)

/-- For $c_2 \ne 0$, `mfcglLimitCycle c₂` is periodic with fundamental period $T = 2\pi / c_2$. -/
theorem mfcglLimitCycle_periodic {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    Function.Periodic (mfcglLimitCycle c₂) (2 * Real.pi / c₂) := by
  intro t; ext i
  have harg : c₂ * (t + 2 * Real.pi / c₂) = c₂ * t + 2 * Real.pi := by field_simp [hc₂]
  fin_cases i
  · simp [mfcglLimitCycle, harg, Real.cos_add_two_pi]
  · simp [mfcglLimitCycle, harg, Real.sin_add_two_pi]

/-- Fully synchronous trajectory $\vec{x}_j(t) = \vec{x}^\gamma(t)$ of the $N$-oscillator
MF-CGLE. -/
noncomputable def mfcglSyncOrbit (N : ℕ) (c₂ t : ℝ) : Fin N → Fin 2 → ℝ :=
  fun _ ↦ mfcglLimitCycle c₂ t

theorem mfcglSyncOrbit_def (N : ℕ) (c₂ t : ℝ) :
    mfcglSyncOrbit N c₂ t = fun _ ↦ mfcglLimitCycle c₂ t := rfl

/-- The synchronous trajectory `mfcglSyncOrbit` solves the coupled $N$-oscillator MF-CGLE for all
parameter values $(c_1, c_2, \varepsilon)$. -/
theorem hasDerivAt_mfcglSyncOrbit (N : ℕ) (c₁ c₂ ε t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ mfcglSyncOrbit N c₂ s i)
      (mfcglNetworkRHS N c₁ c₂ ε (mfcglSyncOrbit N c₂ t) i) t := by
  have hzero :
      (∑ j : Fin N, mfcglG c₁ (mfcglSyncOrbit N c₂ t i) (mfcglSyncOrbit N c₂ t j)) = 0 := by
    simp [mfcglSyncOrbit]
  simpa [mfcglNetworkRHS, mfcglSyncOrbit, hzero] using hasDerivAt_mfcglLimitCycle c₂ t

/-- The synchronous trajectory `mfcglSyncOrbit` solves `coupledNetworkRHS` with
`globalCoupling N`. -/
theorem hasDerivAt_mfcglSyncOrbit_coupledNetworkRHS (N : ℕ) (c₁ c₂ ε t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ mfcglSyncOrbit N c₂ s i)
      (coupledNetworkRHS (mfcglF c₂) (mfcglG c₁) ε (globalCoupling N)
        (mfcglSyncOrbit N c₂ t) i) t := by
  rw [← mfcglNetworkRHS_eq_coupledNetworkRHS]; exact hasDerivAt_mfcglSyncOrbit N c₁ c₂ ε t i

/-- Instantaneous polar angle $\varphi_j(t) = (-c_2 + \varepsilon(c_2 - c_1)) t + \Phi_j$ of node
$j$ in the full MF-CGLE splay state, defined via `splayPhase`. -/
noncomputable def mfcglSplayPhase (N : ℕ) (c₁ c₂ ε t : ℝ) (j : Fin N) : ℝ :=
  (-c₂ + ε * (c₂ - c₁)) * t + splayPhase N j

theorem mfcglSplayPhase_def (N : ℕ) (c₁ c₂ ε t : ℝ) (j : Fin N) :
    mfcglSplayPhase N c₁ c₂ ε t j = (-c₂ + ε * (c₂ - c₁)) * t + splayPhase N j := rfl

/-- Exact splay trajectory $\vec{x}_j(t) = \sqrt{1 - \varepsilon}\,(\cos\varphi_j(t),
\sin\varphi_j(t))^T$ of the $N$-oscillator MF-CGLE. -/
noncomputable def mfcglSplayOrbit (N : ℕ) (c₁ c₂ ε t : ℝ) (j : Fin N) : Fin 2 → ℝ :=
  ![Real.sqrt (1 - ε) * Real.cos (mfcglSplayPhase N c₁ c₂ ε t j),
    Real.sqrt (1 - ε) * Real.sin (mfcglSplayPhase N c₁ c₂ ε t j)]

theorem mfcglSplayOrbit_def (N : ℕ) (c₁ c₂ ε t : ℝ) (j : Fin N) :
    mfcglSplayOrbit N c₁ c₂ ε t j =
      ![Real.sqrt (1 - ε) * Real.cos (mfcglSplayPhase N c₁ c₂ ε t j),
        Real.sqrt (1 - ε) * Real.sin (mfcglSplayPhase N c₁ c₂ ε t j)] := rfl

/-- For $\varepsilon \le 1$, each node along `mfcglSplayOrbit` lies on the circle of squared
radius $1 - \varepsilon$. -/
theorem mfcglSplayOrbit_norm_sq {N : ℕ} (c₁ c₂ : ℝ) {ε : ℝ} (hε : ε ≤ 1) (t : ℝ) (j : Fin N) :
    (mfcglSplayOrbit N c₁ c₂ ε t j 0) ^ 2 + (mfcglSplayOrbit N c₁ c₂ ε t j 1) ^ 2 = 1 - ε := by
  have hr2 : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (sub_nonneg.mpr hε)
  set φ := mfcglSplayPhase N c₁ c₂ ε t j
  simp only [mfcglSplayOrbit, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (Real.cos φ ^ 2 + Real.sin φ ^ 2) * hr2 +
    (1 - ε) * Real.cos_sq_add_sin_sq φ

/-- For $N \ge 2$ and $\varepsilon < 1$, `mfcglSplayOrbit` is an exact solution of the coupled
$N$-oscillator MF-CGLE `mfcglNetworkRHS`. -/
theorem hasDerivAt_mfcglSplayOrbit {N : ℕ} (hN : 2 ≤ N) {c₁ c₂ ε : ℝ} (hε : ε < 1)
    (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ mfcglSplayOrbit N c₁ c₂ ε s i)
      (mfcglNetworkRHS N c₁ c₂ ε (mfcglSplayOrbit N c₁ c₂ ε t) i) t := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set r : ℝ := Real.sqrt (1 - ε)
  set ωs : ℝ := -c₂ + ε * (c₂ - c₁)
  set φi : ℝ := mfcglSplayPhase N c₁ c₂ ε t i
  have hsum0 : (∑ j : Fin N, mfcglSplayOrbit N c₁ c₂ ε t j 0) = 0 := by
    simp only [mfcglSplayOrbit, Matrix.cons_val_zero, ← Finset.mul_sum]
    change r * ∑ j : Fin N, Real.cos (ωs * t + splayPhase N j) = 0
    rw [sum_cos_add_splayPhase hN (ωs * t), mul_zero]
  have hsum1 : (∑ j : Fin N, mfcglSplayOrbit N c₁ c₂ ε t j 1) = 0 := by
    simp only [mfcglSplayOrbit, Matrix.cons_val_one, Matrix.cons_val_zero, ← Finset.mul_sum]
    change r * ∑ j : Fin N, Real.sin (ωs * t + splayPhase N j) = 0
    rw [sum_sin_add_splayPhase hN (ωs * t), mul_zero]
  have hphi_d : HasDerivAt (fun s ↦ mfcglSplayPhase N c₁ c₂ ε s i) ωs t :=
    (((hasDerivAt_id t).const_mul ωs).add_const (splayPhase N i)).congr_deriv (by ring)
  have hnorm_sq : (r * Real.cos φi) ^ 2 + (r * Real.sin φi) ^ 2 = 1 - ε :=
    mfcglSplayOrbit_norm_sq c₁ c₂ hε.le t i
  have hsum_g0 : (∑ j : Fin N, mfcglG c₁ (mfcglSplayOrbit N c₁ c₂ ε t i)
      (mfcglSplayOrbit N c₁ c₂ ε t j) 0) =
      (N : ℝ) * (-(r * Real.cos φi) + c₁ * (r * Real.sin φi)) := by
    have h : ∀ j : Fin N,
        mfcglG c₁ (mfcglSplayOrbit N c₁ c₂ ε t i) (mfcglSplayOrbit N c₁ c₂ ε t j) 0 =
          mfcglSplayOrbit N c₁ c₂ ε t j 0 - c₁ * mfcglSplayOrbit N c₁ c₂ ε t j 1 +
            (-(r * Real.cos φi) + c₁ * (r * Real.sin φi)) := fun j ↦ by
      simp only [mfcglG, Matrix.cons_val_zero]
      change mfcglSplayOrbit N c₁ c₂ ε t j 0 - r * Real.cos φi -
        c₁ * (mfcglSplayOrbit N c₁ c₂ ε t j 1 - r * Real.sin φi) = _; ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0, hsum1]
    simp; ring
  have hsum_g1 : (∑ j : Fin N, mfcglG c₁ (mfcglSplayOrbit N c₁ c₂ ε t i)
      (mfcglSplayOrbit N c₁ c₂ ε t j) 1) =
      (N : ℝ) * (-(r * Real.sin φi) - c₁ * (r * Real.cos φi)) := by
    have h : ∀ j : Fin N,
        mfcglG c₁ (mfcglSplayOrbit N c₁ c₂ ε t i) (mfcglSplayOrbit N c₁ c₂ ε t j) 1 =
          mfcglSplayOrbit N c₁ c₂ ε t j 1 + c₁ * mfcglSplayOrbit N c₁ c₂ ε t j 0 +
            (-(r * Real.sin φi) - c₁ * (r * Real.cos φi)) := fun j ↦ by
      simp only [mfcglG, Matrix.cons_val_one, Matrix.cons_val_zero]
      change mfcglSplayOrbit N c₁ c₂ ε t j 1 - r * Real.sin φi +
        c₁ * (mfcglSplayOrbit N c₁ c₂ ε t j 0 - r * Real.cos φi) = _; ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, hsum1]
    simp; ring
  refine hasDerivAt_fin2 ?_ ?_
  · refine (((Real.hasDerivAt_cos φi).comp t hphi_d).const_mul r).congr_deriv ?_
    simp only [mfcglNetworkRHS, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      hsum_g0]
    rw [show ε / (N : ℝ) * ((N : ℝ) * (-(r * Real.cos φi) + c₁ * (r * Real.sin φi))) =
        ε * (-(r * Real.cos φi) + c₁ * (r * Real.sin φi)) by field_simp [hN0]]
    change r * (-Real.sin φi * ωs) =
      r * Real.cos φi - (r * Real.cos φi - c₂ * (r * Real.sin φi)) *
        ((r * Real.cos φi) ^ 2 + (r * Real.sin φi) ^ 2) +
        ε * (-(r * Real.cos φi) + c₁ * (r * Real.sin φi))
    rw [hnorm_sq]; dsimp only [ωs]; ring
  · refine (((Real.hasDerivAt_sin φi).comp t hphi_d).const_mul r).congr_deriv ?_
    simp only [mfcglNetworkRHS, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      hsum_g1]
    rw [show ε / (N : ℝ) * ((N : ℝ) * (-(r * Real.sin φi) - c₁ * (r * Real.cos φi))) =
        ε * (-(r * Real.sin φi) - c₁ * (r * Real.cos φi)) by field_simp [hN0]]
    change r * (Real.cos φi * ωs) =
      r * Real.sin φi - (r * Real.sin φi + c₂ * (r * Real.cos φi)) *
        ((r * Real.cos φi) ^ 2 + (r * Real.sin φi) ^ 2) +
        ε * (-(r * Real.sin φi) - c₁ * (r * Real.cos φi))
    rw [hnorm_sq]; dsimp only [ωs]; ring

/-- For $N \ge 2$ and $\varepsilon < 1$, `mfcglSplayOrbit` solves `coupledNetworkRHS` under
`globalCoupling N`. -/
theorem hasDerivAt_mfcglSplayOrbit_coupledNetworkRHS {N : ℕ} (hN : 2 ≤ N) {c₁ c₂ ε : ℝ}
    (hε : ε < 1) (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ mfcglSplayOrbit N c₁ c₂ ε s i)
      (coupledNetworkRHS (mfcglF c₂) (mfcglG c₁) ε (globalCoupling N)
        (mfcglSplayOrbit N c₁ c₂ ε t) i) t := by
  rw [← mfcglNetworkRHS_eq_coupledNetworkRHS]; exact hasDerivAt_mfcglSplayOrbit hN hε t i

/-! ### Co-rotating reference frame and network Fréchet linearization -/

/-- Planar rotation of $(w_0, w_1)^T \in \mathbb{R}^2$ by angle $\theta$:
$(\cos\theta\, w_0 - \sin\theta\, w_1,\, \sin\theta\, w_0 + \cos\theta\, w_1)^T$. -/
noncomputable def planarRot (θ : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.cos θ * w 0 - Real.sin θ * w 1, Real.sin θ * w 0 + Real.cos θ * w 1]

theorem planarRot_def (θ : ℝ) (w : Fin 2 → ℝ) :
    planarRot θ w =
      ![Real.cos θ * w 0 - Real.sin θ * w 1, Real.sin θ * w 0 + Real.cos θ * w 1] := rfl
@[simp, grind =] theorem planarRot_apply_zero (θ : ℝ) (w : Fin 2 → ℝ) :
    planarRot θ w 0 = Real.cos θ * w 0 - Real.sin θ * w 1 := rfl
@[simp, grind =] theorem planarRot_apply_one (θ : ℝ) (w : Fin 2 → ℝ) :
    planarRot θ w 1 = Real.sin θ * w 0 + Real.cos θ * w 1 := rfl

/-- Under `toComplex`, `planarRot θ w` corresponds to multiplication by $e^{i\theta}$. -/
theorem toComplex_planarRot (θ : ℝ) (w : Fin 2 → ℝ) :
    toComplex (planarRot θ w) = Complex.exp (Complex.I * (θ : ℂ)) * toComplex w := by
  rw [mul_comm Complex.I]
  apply Complex.ext
  · simp [toComplex, planarRot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · simp [toComplex, planarRot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring

/-- Rotation by zero angle is the identity on $\mathbb{R}^2$. -/
@[simp] theorem planarRot_zero (w : Fin 2 → ℝ) : planarRot 0 w = w := by
  ext k; fin_cases k <;> simp [planarRot]

/-- Composition of planar rotations adds angles:
`planarRot θ₁ (planarRot θ₂ w) = planarRot (θ₁ + θ₂) w`. -/
theorem planarRot_planarRot (θ₁ θ₂ : ℝ) (w : Fin 2 → ℝ) :
    planarRot θ₁ (planarRot θ₂ w) = planarRot (θ₁ + θ₂) w := by
  ext k; fin_cases k <;> simp [planarRot, Real.cos_add, Real.sin_add] <;> ring

/-- Inverse-angle planar rotation cancels `planarRot θ`. -/
@[simp] theorem planarRot_neg_cancel (θ : ℝ) (w : Fin 2 → ℝ) :
    planarRot (-θ) (planarRot θ w) = w := by
  rw [planarRot_planarRot, neg_add_cancel, planarRot_zero]

private lemma planarRot_add (θ : ℝ) (u v : Fin 2 → ℝ) :
    planarRot θ (u + v) = planarRot θ u + planarRot θ v := by
  ext k; fin_cases k <;> simp [planarRot] <;> ring

private lemma planarRot_smul (θ c : ℝ) (w : Fin 2 → ℝ) :
    planarRot θ (c • w) = c • planarRot θ w := by
  ext k; fin_cases k <;> simp [planarRot] <;> ring

private lemma planarRot_sum {ι : Type*} (s : Finset ι) (θ : ℝ) (f : ι → Fin 2 → ℝ) :
    planarRot θ (∑ j ∈ s, f j) = ∑ j ∈ s, planarRot θ (f j) := by
  ext k; fin_cases k <;>
    simp [planarRot, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma planarRot_norm_sq (θ : ℝ) (w : Fin 2 → ℝ) :
    (planarRot θ w 0) ^ 2 + (planarRot θ w 1) ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  simp only [planarRot_apply_zero, planarRot_apply_one]
  linear_combination (w 0 ^ 2 + w 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Rotational equivariance of the isolated Stuart–Landau vector field `mfcglF`. -/
theorem mfcglF_planarRot (c₂ θ : ℝ) (w : Fin 2 → ℝ) :
    mfcglF c₂ (planarRot θ w) = planarRot θ (mfcglF c₂ w) := by
  have hsq := planarRot_norm_sq θ w
  ext k; fin_cases k
  · rw [Fin.zero_eta, mfcglF_apply_zero, hsq]; simp [planarRot, mfcglF]; ring
  · rw [Fin.mk_one, mfcglF_apply_one, hsq]; simp [planarRot, mfcglF]; ring

/-- Rotational equivariance of the pairwise diffusive coupling `mfcglG`. -/
theorem mfcglG_planarRot (c₁ θ : ℝ) (u v : Fin 2 → ℝ) :
    mfcglG c₁ (planarRot θ u) (planarRot θ v) = planarRot θ (mfcglG c₁ u v) := by
  ext k; fin_cases k <;> simp [mfcglG, planarRot] <;> ring

/-- Autonomous co-rotating $N$-oscillator MF-CGLE vector field governing trajectories
$\vec{x}_i(t) = R(\Omega_{\mathrm{rot}} t + \Phi_i)\vec{w}_i(t)$ in a rotating frame with angular
velocity $\Omega_{\mathrm{rot}}$ and phase offsets $\Phi$. -/
noncomputable def mfcglCorotatingRHS (N : ℕ) (c₁ c₂ ε Ωrot : ℝ) (Φ : Fin N → ℝ)
    (w : Fin N → Fin 2 → ℝ) (i : Fin N) : Fin 2 → ℝ :=
  ![Ωrot * w i 1, -Ωrot * w i 0] + mfcglF c₂ (w i) +
    (ε / (N : ℝ)) • ∑ j : Fin N, mfcglG c₁ (w i) (planarRot (Φ j - Φ i) (w j))

theorem mfcglCorotatingRHS_def (N : ℕ) (c₁ c₂ ε Ωrot : ℝ) (Φ : Fin N → ℝ)
    (w : Fin N → Fin 2 → ℝ) (i : Fin N) :
    mfcglCorotatingRHS N c₁ c₂ ε Ωrot Φ w i =
      ![Ωrot * w i 1, -Ωrot * w i 0] + mfcglF c₂ (w i) +
        (ε / (N : ℝ)) • ∑ j : Fin N, mfcglG c₁ (w i) (planarRot (Φ j - Φ i) (w j)) := rfl

private lemma mfcglNetworkRHS_planarRot (N : ℕ) (c₁ c₂ ε α : ℝ) (Φ : Fin N → ℝ)
    (w : Fin N → Fin 2 → ℝ) (i : Fin N) :
    mfcglNetworkRHS N c₁ c₂ ε (fun j ↦ planarRot (α + Φ j) (w j)) i =
      planarRot (α + Φ i) (mfcglF c₂ (w i) +
        (ε / (N : ℝ)) • ∑ j : Fin N, mfcglG c₁ (w i) (planarRot (Φ j - Φ i) (w j))) := by
  have hrot : ∀ j : Fin N, planarRot (α + Φ j) (w j) =
      planarRot (α + Φ i) (planarRot (Φ j - Φ i) (w j)) := fun j ↦ by
    rw [planarRot_planarRot]; congr 1; ring
  have hsum : (∑ j : Fin N, mfcglG c₁ (planarRot (α + Φ i) (w i)) (planarRot (α + Φ j) (w j))) =
      ∑ j : Fin N, planarRot (α + Φ i) (mfcglG c₁ (w i) (planarRot (Φ j - Φ i) (w j))) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hrot j, mfcglG_planarRot]
  rw [mfcglNetworkRHS_def, hsum, ← planarRot_sum, ← planarRot_smul, mfcglF_planarRot,
    ← planarRot_add]

private lemma hasDerivAt_planarRot_curve {u : ℝ → Fin 2 → ℝ} {u' : Fin 2 → ℝ}
    (Ωrot φ t : ℝ) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ planarRot (Ωrot * s + φ) (u s))
      (planarRot (Ωrot * t + φ) (![-Ωrot * u t 1, Ωrot * u t 0] + u')) t := by
  have hu0 : HasDerivAt (fun s ↦ u s 0) (u' 0) t := (hasDerivAt_pi.mp hu) 0
  have hu1 : HasDerivAt (fun s ↦ u s 1) (u' 1) t := (hasDerivAt_pi.mp hu) 1
  have hθ : HasDerivAt (fun s ↦ Ωrot * s + φ) Ωrot t :=
    (((hasDerivAt_id t).const_mul Ωrot).add_const φ).congr_deriv (by ring)
  have hcos : HasDerivAt (fun s ↦ Real.cos (Ωrot * s + φ))
      (-Real.sin (Ωrot * t + φ) * Ωrot) t := hθ.cos
  have hsin : HasDerivAt (fun s ↦ Real.sin (Ωrot * s + φ))
      (Real.cos (Ωrot * t + φ) * Ωrot) t := hθ.sin
  refine hasDerivAt_fin2 ?_ ?_
  · exact ((hcos.mul hu0).sub (hsin.mul hu1)).congr_deriv (by simp [planarRot]; ring)
  · exact ((hsin.mul hu0).add (hcos.mul hu1)).congr_deriv (by simp [planarRot]; ring)

/-- Exact chain-rule trajectory equivalence between the autonomous co-rotating system
`mfcglCorotatingRHS` for $\vec{w}(t)$ and the laboratory-frame MF-CGLE `mfcglNetworkRHS` for
$\vec{x}_i(t) = R(\Omega_{\mathrm{rot}} t + \Phi_i)\vec{w}_i(t)$. -/
theorem hasDerivAt_mfcglCorotating_iff (N : ℕ) (c₁ c₂ ε Ωrot : ℝ) (Φ : Fin N → ℝ)
    (w : ℝ → Fin N → Fin 2 → ℝ) (t : ℝ) :
    (∀ i, HasDerivAt (fun s ↦ w s i) (mfcglCorotatingRHS N c₁ c₂ ε Ωrot Φ (w t) i) t) ↔
      (∀ i, HasDerivAt (fun s ↦ planarRot (Ωrot * s + Φ i) (w s i))
        (mfcglNetworkRHS N c₁ c₂ ε (fun j ↦ planarRot (Ωrot * t + Φ j) (w t j)) i) t) := by
  constructor
  · intro hw i
    refine (hasDerivAt_planarRot_curve Ωrot (Φ i) t (hw i)).congr_deriv ?_
    rw [mfcglNetworkRHS_planarRot N c₁ c₂ ε (Ωrot * t) Φ (w t) i, mfcglCorotatingRHS_def]
    congr 1; ext k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> ring
  · intro hx i
    have hinv : (fun s ↦ w s i) =
        fun s ↦ planarRot ((-Ωrot) * s + (-Φ i)) (planarRot (Ωrot * s + Φ i) (w s i)) := by
      ext s k; rw [show (-Ωrot) * s + -Φ i = -(Ωrot * s + Φ i) by ring, planarRot_neg_cancel]
    rw [hinv]
    refine (hasDerivAt_planarRot_curve (-Ωrot) (-Φ i) t (hx i)).congr_deriv ?_
    rw [mfcglNetworkRHS_planarRot N c₁ c₂ ε (Ωrot * t) Φ (w t) i,
      show (-Ωrot) * t + -Φ i = -(Ωrot * t + Φ i) by ring, planarRot_add, planarRot_neg_cancel,
      mfcglCorotatingRHS_def]
    have hrot_om : planarRot (-(Ωrot * t + Φ i))
        ![-(-Ωrot) * planarRot (Ωrot * t + Φ i) (w t i) 1,
          (-Ωrot) * planarRot (Ωrot * t + Φ i) (w t i) 0] =
        ![Ωrot * w t i 1, -Ωrot * w t i 0] := by
      have hcs := Real.cos_sq_add_sin_sq (Ωrot * t + Φ i)
      ext k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, planarRot_apply_zero, planarRot_apply_one,
          Real.cos_neg, Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
      · linear_combination Ωrot * w t i 1 * hcs
      · linear_combination -Ωrot * w t i 0 * hcs
    rw [hrot_om, add_assoc]

/-- `mfcglSyncOrbit` is the uniform unit-amplitude co-rotating state $(1, 0)^T$ rotated at angular
velocity $\Omega_{\mathrm{rot}} = -c_2$ with $\Phi = 0$. -/
theorem mfcglSyncOrbit_eq_planarRot (N : ℕ) (c₂ t : ℝ) (i : Fin N) :
    mfcglSyncOrbit N c₂ t i = planarRot ((-c₂) * t + 0) ![1, 0] := by
  ext k; fin_cases k <;>
    simp [mfcglSyncOrbit, mfcglLimitCycle, planarRot, neg_mul, Real.cos_neg, Real.sin_neg]

/-- The synchronous reference point $w \equiv (1, 0)^T$ is an exact equilibrium of
`mfcglCorotatingRHS` at $\Omega_{\mathrm{rot}} = -c_2$ and $\Phi = 0$. -/
theorem mfcglCorotatingRHS_sync_eq_zero (N : ℕ) (c₁ c₂ ε : ℝ) :
    mfcglCorotatingRHS N c₁ c₂ ε (-c₂) 0 (fun _ ↦ ![1, 0]) = 0 := by
  ext i k; fin_cases k <;> simp [mfcglCorotatingRHS, mfcglF, planarRot]

/-- `mfcglSplayOrbit` is the constant state $(\sqrt{1 - \varepsilon}, 0)^T$ rotated at angular
velocity $\Omega_{\mathrm{rot}} = -c_2 + \varepsilon(c_2 - c_1)$ with phase offsets
`splayPhase N`. -/
theorem mfcglSplayOrbit_eq_planarRot (N : ℕ) (c₁ c₂ ε t : ℝ) (i : Fin N) :
    mfcglSplayOrbit N c₁ c₂ ε t i =
      planarRot ((-c₂ + ε * (c₂ - c₁)) * t + splayPhase N i) ![Real.sqrt (1 - ε), 0] := by
  ext k; fin_cases k <;> simp [mfcglSplayOrbit, mfcglSplayPhase, planarRot, mul_comm]

/-- For $N \ge 2$ and $\varepsilon \le 1$, the splay reference point
$w \equiv (\sqrt{1 - \varepsilon}, 0)^T$ is an exact equilibrium of `mfcglCorotatingRHS` at
$\Omega_{\mathrm{rot}} = -c_2 + \varepsilon(c_2 - c_1)$ and $\Phi = \mathrm{splayPhase}(N)$. -/
theorem mfcglCorotatingRHS_splay_eq_zero {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ : ℝ) {ε : ℝ}
    (hε : ε ≤ 1) :
    mfcglCorotatingRHS N c₁ c₂ ε (-c₂ + ε * (c₂ - c₁)) (splayPhase N)
      (fun _ ↦ ![Real.sqrt (1 - ε), 0]) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr2 : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (sub_nonneg.mpr hε)
  set r : ℝ := Real.sqrt (1 - ε)
  ext i k
  have hcos : (∑ j : Fin N, Real.cos (splayPhase N j - splayPhase N i)) = 0 := by
    simpa [sub_eq_neg_add] using sum_cos_add_splayPhase hN (-splayPhase N i)
  have hsin : (∑ j : Fin N, Real.sin (splayPhase N j - splayPhase N i)) = 0 := by
    simpa [sub_eq_neg_add] using sum_sin_add_splayPhase hN (-splayPhase N i)
  fin_cases k
  · have hsum0 : (∑ j : Fin N, mfcglG c₁ ![r, 0]
        (planarRot (splayPhase N j - splayPhase N i) ![r, 0]) 0) = -(N : ℝ) * r := by
      have hterm : ∀ j : Fin N,
          mfcglG c₁ ![r, 0] (planarRot (splayPhase N j - splayPhase N i) ![r, 0]) 0 =
            r * Real.cos (splayPhase N j - splayPhase N i) -
              c₁ * r * Real.sin (splayPhase N j - splayPhase N i) - r := fun j ↦ by
        simp [mfcglG, planarRot]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hcos, hsin]
      simp
    simp only [Fin.zero_eta, mfcglCorotatingRHS_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, hsum0, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mfcglF_apply_zero]
    rw [show ε / (N : ℝ) * (-(N : ℝ) * r) = -ε * r by field_simp [hN0]]
    linear_combination -r * hr2
  · have hsum1 : (∑ j : Fin N, mfcglG c₁ ![r, 0]
        (planarRot (splayPhase N j - splayPhase N i) ![r, 0]) 1) = -(N : ℝ) * c₁ * r := by
      have hterm : ∀ j : Fin N,
          mfcglG c₁ ![r, 0] (planarRot (splayPhase N j - splayPhase N i) ![r, 0]) 1 =
            r * Real.sin (splayPhase N j - splayPhase N i) +
              c₁ * r * Real.cos (splayPhase N j - splayPhase N i) - c₁ * r := fun j ↦ by
        simp [mfcglG, planarRot]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hcos, hsin]
      simp; ring
    simp only [Fin.mk_one, mfcglCorotatingRHS_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, hsum1, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mfcglF_apply_one]
    rw [show ε / (N : ℝ) * (-(N : ℝ) * c₁ * r) = -ε * c₁ * r by field_simp [hN0]]
    linear_combination -c₂ * r * hr2

private def mfcglNodeFDerivCLM (c₂ : ℝ) (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  ContinuousLinearMap.pi
    ![(1 - (x 0 ^ 2 + x 1 ^ 2) - 2 * x 0 * (x 0 - c₂ * x 1)) • p0 +
        (c₂ * (x 0 ^ 2 + x 1 ^ 2) - 2 * x 1 * (x 0 - c₂ * x 1)) • p1,
      (-c₂ * (x 0 ^ 2 + x 1 ^ 2) - 2 * x 0 * (x 1 + c₂ * x 0)) • p0 +
        (1 - (x 0 ^ 2 + x 1 ^ 2) - 2 * x 1 * (x 1 + c₂ * x 0)) • p1]

private lemma hasFDerivAt_mfcglF_clm (c₂ : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (mfcglF c₂) (mfcglNodeFDerivCLM c₂ x) x := by
  have hx0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := hasFDerivAt_apply (0 : Fin 2) x
  have hx1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := hasFDerivAt_apply (1 : Fin 2) x
  have hr2 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := by
    convert (hx0.pow 2).add (hx1.pow 2) using 1; ext v; simp [pow_one]
  refine hasFDerivAt_pi'' fun k ↦ ?_
  fin_cases k
  · change HasFDerivAt (fun y ↦ y 0 - (y 0 - c₂ * y 1) * (y 0 ^ 2 + y 1 ^ 2)) _ x
    exact (hx0.sub ((hx0.sub (hx1.const_mul c₂)).mul hr2)).congr_fderiv
      (by ext v; simp [mfcglNodeFDerivCLM]; ring)
  · change HasFDerivAt (fun y ↦ y 1 - (y 1 + c₂ * y 0) * (y 0 ^ 2 + y 1 ^ 2)) _ x
    exact (hx1.sub ((hx1.add (hx0.const_mul c₂)).mul hr2)).congr_fderiv
      (by ext v; simp [mfcglNodeFDerivCLM]; ring)

/-- Full network Fréchet derivative of `mfcglCorotatingRHS N c₁ c₂ ε Ωrot Φ` at a co-rotating
configuration `w₀`. -/
noncomputable def mfcglCorotatingLinearization (N : ℕ) (c₁ c₂ ε Ωrot : ℝ) (Φ : Fin N → ℝ)
    (w₀ : Fin N → Fin 2 → ℝ) : (Fin N → Fin 2 → ℝ) →L[ℝ] (Fin N → Fin 2 → ℝ) :=
  let q (j : Fin N) (k : Fin 2) : (Fin N → Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin 2 → ℝ) j)
  ContinuousLinearMap.pi fun i ↦
    let r2 := w₀ i 0 ^ 2 + w₀ i 1 ^ 2
    ContinuousLinearMap.pi ![Ωrot • q i 1, (-Ωrot) • q i 0] +
      ContinuousLinearMap.pi
        ![(1 - r2 - 2 * w₀ i 0 * (w₀ i 0 - c₂ * w₀ i 1)) • q i 0 +
            (c₂ * r2 - 2 * w₀ i 1 * (w₀ i 0 - c₂ * w₀ i 1)) • q i 1,
          (-c₂ * r2 - 2 * w₀ i 0 * (w₀ i 1 + c₂ * w₀ i 0)) • q i 0 +
            (1 - r2 - 2 * w₀ i 1 * (w₀ i 1 + c₂ * w₀ i 0)) • q i 1] +
      (ε / (N : ℝ)) • ∑ j : Fin N,
        let θ := Φ j - Φ i
        let rot0 := Real.cos θ • q j 0 - Real.sin θ • q j 1
        let rot1 := Real.sin θ • q j 0 + Real.cos θ • q j 1
        ContinuousLinearMap.pi
          ![(rot0 - q i 0) - c₁ • (rot1 - q i 1), (rot1 - q i 1) + c₁ • (rot0 - q i 0)]

/-- Explicit nodewise evaluation of `mfcglCorotatingLinearization` on a perturbation `δw`. -/
@[simp]
theorem mfcglCorotatingLinearization_apply (N : ℕ) (c₁ c₂ ε Ωrot : ℝ) (Φ : Fin N → ℝ)
    (w₀ δw : Fin N → Fin 2 → ℝ) (i : Fin N) :
    mfcglCorotatingLinearization N c₁ c₂ ε Ωrot Φ w₀ δw i =
      ![Ωrot * δw i 1, -Ωrot * δw i 0] +
        ![(1 - (w₀ i 0 ^ 2 + w₀ i 1 ^ 2) - 2 * w₀ i 0 * (w₀ i 0 - c₂ * w₀ i 1)) * δw i 0 +
            (c₂ * (w₀ i 0 ^ 2 + w₀ i 1 ^ 2) - 2 * w₀ i 1 * (w₀ i 0 - c₂ * w₀ i 1)) * δw i 1,
          (-c₂ * (w₀ i 0 ^ 2 + w₀ i 1 ^ 2) - 2 * w₀ i 0 * (w₀ i 1 + c₂ * w₀ i 0)) * δw i 0 +
            (1 - (w₀ i 0 ^ 2 + w₀ i 1 ^ 2) - 2 * w₀ i 1 * (w₀ i 1 + c₂ * w₀ i 0)) * δw i 1] +
        (ε / (N : ℝ)) • ∑ j : Fin N, mfcglG c₁ (δw i) (planarRot (Φ j - Φ i) (δw j)) := by
  ext k; fin_cases k <;> simp [mfcglCorotatingLinearization, mfcglG, planarRot]

/-- The Fréchet derivative of `mfcglCorotatingRHS N c₁ c₂ ε Ωrot Φ` at any configuration `w₀` is
`mfcglCorotatingLinearization N c₁ c₂ ε Ωrot Φ w₀`. -/
theorem hasFDerivAt_mfcglCorotatingRHS (N : ℕ) (c₁ c₂ ε Ωrot : ℝ) (Φ : Fin N → ℝ)
    (w₀ : Fin N → Fin 2 → ℝ) :
    HasFDerivAt (mfcglCorotatingRHS N c₁ c₂ ε Ωrot Φ)
      (mfcglCorotatingLinearization N c₁ c₂ ε Ωrot Φ w₀) w₀ := by
  let q (j : Fin N) (k : Fin 2) : (Fin N → Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin 2 → ℝ) j)
  refine hasFDerivAt_pi'' fun i ↦ ?_
  set rotCLM : (Fin N → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![Ωrot • q i 1, (-Ωrot) • q i 0]
  set coupCLM : (Fin N → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (ε / (N : ℝ)) • ∑ j : Fin N,
      let θ := Φ j - Φ i
      let rot0 := Real.cos θ • q j 0 - Real.sin θ • q j 1
      let rot1 := Real.sin θ • q j 0 + Real.cos θ • q j 1
      ContinuousLinearMap.pi
        ![(rot0 - q i 0) - c₁ • (rot1 - q i 1), (rot1 - q i 1) + c₁ • (rot0 - q i 0)]
  have hrot : HasFDerivAt (fun w : Fin N → Fin 2 → ℝ ↦ ![Ωrot * w i 1, -Ωrot * w i 0])
      rotCLM w₀ := by
    have heq : (fun w : Fin N → Fin 2 → ℝ ↦ ![Ωrot * w i 1, -Ωrot * w i 0]) = rotCLM := by
      ext w k; fin_cases k <;> simp [rotCLM, q]
    rw [heq]; exact rotCLM.hasFDerivAt
  have hcoup : HasFDerivAt
      (fun w : Fin N → Fin 2 → ℝ ↦
        (ε / (N : ℝ)) • ∑ j : Fin N, mfcglG c₁ (w i) (planarRot (Φ j - Φ i) (w j)))
      coupCLM w₀ := by
    have heq :
        (fun w : Fin N → Fin 2 → ℝ ↦
          (ε / (N : ℝ)) • ∑ j : Fin N, mfcglG c₁ (w i) (planarRot (Φ j - Φ i) (w j))) =
        coupCLM := by
      ext w k; fin_cases k <;> simp [coupCLM, q, mfcglG, planarRot]
    rw [heq]; exact coupCLM.hasFDerivAt
  let proj_i : (Fin N → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin 2 → ℝ) i
  have hf : HasFDerivAt (fun w : Fin N → Fin 2 → ℝ ↦ mfcglF c₂ (w i))
      ((mfcglNodeFDerivCLM c₂ (w₀ i)).comp proj_i) w₀ := by
    exact (hasFDerivAt_mfcglF_clm c₂ (w₀ i)).comp w₀ proj_i.hasFDerivAt
  refine ((hrot.add hf).add hcoup).congr_fderiv ?_
  ext w k; fin_cases k <;>
    simp [mfcglCorotatingLinearization, mfcglNodeFDerivCLM, rotCLM, coupCLM, proj_i, q]

private lemma mfcglCorotatingLinearization_radial (N : ℕ) (c₁ c₂ ε Ωrot r : ℝ)
    (Φ : Fin N → ℝ) (δw : Fin N → Fin 2 → ℝ) (i : Fin N) :
    mfcglCorotatingLinearization N c₁ c₂ ε Ωrot Φ (fun _ ↦ ![r, 0]) δw i =
      ![(1 - 3 * r ^ 2) * δw i 0 + (Ωrot + c₂ * r ^ 2) * δw i 1,
        (-Ωrot - 3 * c₂ * r ^ 2) * δw i 0 + (1 - r ^ 2) * δw i 1] +
        (ε / (N : ℝ)) • ∑ j : Fin N, mfcglG c₁ (δw i) (planarRot (Φ j - Φ i) (δw j)) := by
  rw [mfcglCorotatingLinearization_apply]
  ext k; fin_cases k <;> simp <;> ring

/-! ### Exact full-system linear stability matrices and marginal stability boundaries -/

/-- Transverse $2 \times 2$ real stability matrix governing full synchrony in the MF-CGLE. -/
def mfcglFullSyncMatrix (c₁ c₂ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -2 - ε | 0, 1 => ε * c₁ | 1, 0 => -2 * c₂ - ε * c₁ | 1, 1 => -ε
@[simp, grind =] theorem mfcglFullSyncMatrix_apply (c₁ c₂ ε : ℝ) (i j : Fin 2) :
    mfcglFullSyncMatrix c₁ c₂ ε i j = match i, j with
      | 0, 0 => -2 - ε | 0, 1 => ε * c₁ | 1, 0 => -2 * c₂ - ε * c₁ | 1, 1 => -ε := rfl

/-- Co-rotating linearization of `mfcglCorotatingRHS` at the synchronous equilibrium
$(\Omega_{\mathrm{rot}}, \Phi, w_0) = (-c_2, 0, (1, 0)^T)$: on every zero-sum transverse
perturbation $\sum_j \delta w_j = 0$, the Fréchet derivative acts at each node $i$ as
multiplication by `mfcglFullSyncMatrix c₁ c₂ ε`. -/
theorem hasFDerivAt_mfcglCorotatingRHS_sync (N : ℕ) (c₁ c₂ ε : ℝ) :
    HasFDerivAt (mfcglCorotatingRHS N c₁ c₂ ε (-c₂) 0)
      (mfcglCorotatingLinearization N c₁ c₂ ε (-c₂) 0 (fun _ ↦ ![1, 0]))
      (fun _ ↦ ![1, 0]) ∧
    ∀ (δw : Fin N → Fin 2 → ℝ), (∑ j : Fin N, δw j) = 0 → ∀ i : Fin N,
      mfcglCorotatingLinearization N c₁ c₂ ε (-c₂) 0 (fun _ ↦ ![1, 0]) δw i =
        (mfcglFullSyncMatrix c₁ c₂ ε).mulVec (δw i) := by
  refine ⟨hasFDerivAt_mfcglCorotatingRHS N c₁ c₂ ε (-c₂) 0 (fun _ ↦ ![1, 0]), ?_⟩
  intro δw hδw i
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp i.pos)
  have hsum0 : (∑ j : Fin N, δw j 0) = 0 := by
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hδw 0
  have hsum1 : (∑ j : Fin N, δw j 1) = 0 := by
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hδw 1
  rw [mfcglCorotatingLinearization_radial]
  ext k; fin_cases k
  · have hg0 : (∑ j : Fin N, mfcglG c₁ (δw i) (planarRot (0 - 0) (δw j)) 0) =
        (N : ℝ) * (-δw i 0 + c₁ * δw i 1) := by
      have hterm : ∀ j : Fin N, mfcglG c₁ (δw i) (planarRot (0 - 0) (δw j)) 0 =
          δw j 0 - c₁ * δw j 1 + (-δw i 0 + c₁ * δw i 1) := fun j ↦ by
        simp [mfcglG, planarRot]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0, hsum1]
      simp; ring
    simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Pi.zero_apply, hg0, Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mfcglFullSyncMatrix_apply]
    field_simp [hN0]; ring
  · have hg1 : (∑ j : Fin N, mfcglG c₁ (δw i) (planarRot (0 - 0) (δw j)) 1) =
        (N : ℝ) * (-c₁ * δw i 0 - δw i 1) := by
      have hterm : ∀ j : Fin N, mfcglG c₁ (δw i) (planarRot (0 - 0) (δw j)) 1 =
          δw j 1 + c₁ * δw j 0 + (-c₁ * δw i 0 - δw i 1) := fun j ↦ by
        simp [mfcglG, planarRot]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, hsum1]
      simp; ring
    simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Pi.zero_apply, hg1, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, mfcglFullSyncMatrix_apply]
    field_simp [hN0]; ring

/-- Exact marginal linear stability coupling $\varepsilon_s = -2(1 + c_1 c_2) / (1 + c_1^2)$ for
full synchrony in the MF-CGLE. -/
noncomputable def mfcglEpsSync (c₁ c₂ : ℝ) : ℝ := -2 * (1 + c₁ * c₂) / (1 + c₁ ^ 2)
theorem mfcglEpsSync_def (c₁ c₂ : ℝ) :
    mfcglEpsSync c₁ c₂ = -2 * (1 + c₁ * c₂) / (1 + c₁ ^ 2) := rfl

/-- The trace of `mfcglFullSyncMatrix c₁ c₂ ε` equals $-2(1 + \varepsilon)$. -/
theorem mfcglFullSyncMatrix_trace (c₁ c₂ ε : ℝ) :
    (mfcglFullSyncMatrix c₁ c₂ ε).trace = -2 * (1 + ε) := by
  simp [Matrix.trace_fin_two, mfcglFullSyncMatrix]; ring

/-- The determinant of `mfcglFullSyncMatrix c₁ c₂ ε` equals
$\varepsilon(2(1 + c_1 c_2) + \varepsilon(1 + c_1^2))$. -/
theorem mfcglFullSyncMatrix_det (c₁ c₂ ε : ℝ) :
    (mfcglFullSyncMatrix c₁ c₂ ε).det = ε * (2 * (1 + c₁ * c₂) + ε * (1 + c₁ ^ 2)) := by
  simp [Matrix.det_fin_two, mfcglFullSyncMatrix]; ring

/-- For $\varepsilon \ne 0$, `mfcglFullSyncMatrix c₁ c₂ ε` is singular if and only if
$\varepsilon = \varepsilon_s$. -/
theorem mfcglFullSyncMatrix_det_eq_zero_iff (c₁ c₂ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (mfcglFullSyncMatrix c₁ c₂ ε).det = 0 ↔ ε = mfcglEpsSync c₁ c₂ := by
  have hpos : (1 + c₁ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [mfcglFullSyncMatrix_det, mul_eq_zero, or_iff_right hε, mfcglEpsSync]
  exact ⟨fun h ↦ by rw [eq_div_iff hpos]; linarith,
    fun h ↦ by rw [h]; field_simp [hpos]; ring⟩

/-- Trace-determinant Hurwitz stability condition for `mfcglFullSyncMatrix`. -/
theorem mfcglFullSyncMatrix_hurwitz_iff (c₁ c₂ ε : ℝ) :
    ((mfcglFullSyncMatrix c₁ c₂ ε).trace < 0 ∧ 0 < (mfcglFullSyncMatrix c₁ c₂ ε).det) ↔
      -1 < ε ∧ 0 < 2 * ε * (1 + c₁ * c₂) + ε ^ 2 * (1 + c₁ ^ 2) := by
  rw [mfcglFullSyncMatrix_trace, mfcglFullSyncMatrix_det]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by linarith, by convert h2 using 1; ring⟩

/-- Transverse $2 \times 2$ real stability matrix governing the $N = 2$ antisynchronous state in
the full MF-CGLE. -/
def mfcglFullAntisyncMatrix (c₁ c₂ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 * ε - 2 | 0, 1 => -ε * c₁
    | 1, 0 => ε * c₁ - 2 * (1 - ε) * c₂ | 1, 1 => ε
@[simp, grind =] theorem mfcglFullAntisyncMatrix_apply (c₁ c₂ ε : ℝ) (i j : Fin 2) :
    mfcglFullAntisyncMatrix c₁ c₂ ε i j = match i, j with
      | 0, 0 => 3 * ε - 2 | 0, 1 => -ε * c₁
      | 1, 0 => ε * c₁ - 2 * (1 - ε) * c₂ | 1, 1 => ε := rfl

/-- Co-rotating linearization of `mfcglCorotatingRHS` at the $N = 2$ antisynchronous equilibrium
($\varepsilon \le 1$, $\Omega_{\mathrm{rot}} = -c_2 + \varepsilon(c_2 - c_1)$,
$\Phi = \mathrm{splayPhase}(2)$, $w_0 \equiv (\sqrt{1 - \varepsilon}, 0)^T$): on every
synchrony-ward perturbation $\delta w_0 + \delta w_1 = 0$, the Fréchet derivative acts at each
node $i$ as multiplication by `mfcglFullAntisyncMatrix c₁ c₂ ε`. -/
theorem hasFDerivAt_mfcglCorotatingRHS_antisync (c₁ c₂ : ℝ) {ε : ℝ} (hε : ε ≤ 1) :
    HasFDerivAt (mfcglCorotatingRHS 2 c₁ c₂ ε (-c₂ + ε * (c₂ - c₁)) (splayPhase 2))
      (mfcglCorotatingLinearization 2 c₁ c₂ ε (-c₂ + ε * (c₂ - c₁)) (splayPhase 2)
        (fun _ ↦ ![Real.sqrt (1 - ε), 0]))
      (fun _ ↦ ![Real.sqrt (1 - ε), 0]) ∧
    ∀ (δw : Fin 2 → Fin 2 → ℝ), δw 0 + δw 1 = 0 → ∀ i : Fin 2,
      mfcglCorotatingLinearization 2 c₁ c₂ ε (-c₂ + ε * (c₂ - c₁)) (splayPhase 2)
        (fun _ ↦ ![Real.sqrt (1 - ε), 0]) δw i =
        (mfcglFullAntisyncMatrix c₁ c₂ ε).mulVec (δw i) := by
  refine ⟨hasFDerivAt_mfcglCorotatingRHS 2 c₁ c₂ ε (-c₂ + ε * (c₂ - c₁)) (splayPhase 2)
    (fun _ ↦ ![Real.sqrt (1 - ε), 0]), ?_⟩
  intro δw hδw i
  have hr2 : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (sub_nonneg.mpr hε)
  have h10 : δw 1 0 = -δw 0 0 := by
    have h := congrFun hδw 0; simp only [Pi.add_apply, Pi.zero_apply] at h; linarith
  have h11 : δw 1 1 = -δw 0 1 := by
    have h := congrFun hδw 1; simp only [Pi.add_apply, Pi.zero_apply] at h; linarith
  have hsp0 : splayPhase 2 0 = 0 := by simp [splayPhase_apply]
  have hsp1 : splayPhase 2 1 = Real.pi := by
    simp [splayPhase_apply]
  have hcoup : (∑ j : Fin 2,
      mfcglG c₁ (δw i) (planarRot (splayPhase 2 j - splayPhase 2 i) (δw j))) = 0 := by
    rw [Fin.sum_univ_two, hsp0, hsp1]
    fin_cases i <;>
      · ext k; fin_cases k <;> simp [h10, h11, mfcglG, planarRot]
  rw [mfcglCorotatingLinearization_radial, hcoup, smul_zero, add_zero, hr2]
  ext k; fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, mfcglFullAntisyncMatrix_apply] <;> ring

/-- The trace of `mfcglFullAntisyncMatrix c₁ c₂ ε` equals $2(2\varepsilon - 1)$. -/
theorem mfcglFullAntisyncMatrix_trace (c₁ c₂ ε : ℝ) :
    (mfcglFullAntisyncMatrix c₁ c₂ ε).trace = 2 * (2 * ε - 1) := by
  simp [Matrix.trace_fin_two, mfcglFullAntisyncMatrix]; ring

/-- The determinant of `mfcglFullAntisyncMatrix c₁ c₂ ε` equals
$\varepsilon^2(c_1^2 + 2 c_1 c_2 + 3) - 2\varepsilon(1 + c_1 c_2)$. -/
theorem mfcglFullAntisyncMatrix_det (c₁ c₂ ε : ℝ) :
    (mfcglFullAntisyncMatrix c₁ c₂ ε).det =
      ε ^ 2 * (c₁ ^ 2 + 2 * c₁ * c₂ + 3) - 2 * ε * (1 + c₁ * c₂) := by
  simp [Matrix.det_fin_two, mfcglFullAntisyncMatrix]; ring

/-- Exact zero-determinant locus for the $N = 2$ antisynchronous state in the full MF-CGLE. -/
theorem mfcglFullAntisyncMatrix_det_eq_zero_iff (c₁ c₂ ε : ℝ) :
    (mfcglFullAntisyncMatrix c₁ c₂ ε).det = 0 ↔
      ε ^ 2 * (c₁ ^ 2 + 2 * c₁ * c₂ + 3) - 2 * ε * (1 + c₁ * c₂) = 0 := by
  rw [mfcglFullAntisyncMatrix_det]

/-- Coupled $2 \times 2$ complex stability matrix governing the $N \ge 3$ splay state in the full
MF-CGLE. -/
def mfcglFullSplayMatrix (c₁ c₂ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((2 * ε - 1 : ℝ) : ℂ) + Complex.I * ((ε * c₁ - (1 - ε) * c₂ : ℝ) : ℂ)
    | 0, 1 => -((1 + Complex.I * (c₂ : ℂ)) * ((1 - ε : ℝ) : ℂ))
    | 1, 0 => -((1 - Complex.I * (c₂ : ℂ)) * ((1 - ε : ℝ) : ℂ))
    | 1, 1 => -((1 - Complex.I * (c₂ : ℂ)) * ((1 - ε : ℝ) : ℂ))

@[simp, grind =]
theorem mfcglFullSplayMatrix_apply (c₁ c₂ ε : ℝ) (i j : Fin 2) :
    mfcglFullSplayMatrix c₁ c₂ ε i j = match i, j with
      | 0, 0 => ((2 * ε - 1 : ℝ) : ℂ) + Complex.I * ((ε * c₁ - (1 - ε) * c₂ : ℝ) : ℂ)
      | 0, 1 => -((1 + Complex.I * (c₂ : ℂ)) * ((1 - ε : ℝ) : ℂ))
      | 1, 0 => -((1 - Complex.I * (c₂ : ℂ)) * ((1 - ε : ℝ) : ℂ))
      | 1, 1 => -((1 - Complex.I * (c₂ : ℂ)) * ((1 - ε : ℝ) : ℂ)) := rfl

/-- Real planar network perturbation with complex $q = \pm 1$ discrete Fourier amplitudes
$(\alpha_+, \alpha_-)$ along `splayPhase N`, satisfying
`toComplex (splayFourierMode N αplus αminus k) = αplus * e^{i\Phi_k} + αminus * e^{-i\Phi_k}`. -/
noncomputable def splayFourierMode (N : ℕ) (αplus αminus : ℂ) (k : Fin N) : Fin 2 → ℝ :=
  ![(αplus * Complex.exp (Complex.I * ((splayPhase N k : ℝ) : ℂ)) +
      αminus * Complex.exp (-Complex.I * ((splayPhase N k : ℝ) : ℂ))).re,
    (αplus * Complex.exp (Complex.I * ((splayPhase N k : ℝ) : ℂ)) +
      αminus * Complex.exp (-Complex.I * ((splayPhase N k : ℝ) : ℂ))).im]

/-- Complex coordinate form of `splayFourierMode N αplus αminus` at node `k`. -/
@[simp]
theorem toComplex_splayFourierMode (N : ℕ) (αplus αminus : ℂ) (k : Fin N) :
    toComplex (splayFourierMode N αplus αminus k) =
      αplus * Complex.exp (Complex.I * ((splayPhase N k : ℝ) : ℂ)) +
        αminus * Complex.exp (-Complex.I * ((splayPhase N k : ℝ) : ℂ)) := by
  apply Complex.ext <;> rfl

private lemma toComplex_add (u v : Fin 2 → ℝ) :
    toComplex (u + v) = toComplex u + toComplex v := by
  apply Complex.ext <;> rfl

private lemma toComplex_smul (c : ℝ) (u : Fin 2 → ℝ) :
    toComplex (c • u) = (c : ℂ) * toComplex u := by
  apply Complex.ext <;> simp [toComplex]

private lemma toComplex_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 2 → ℝ) :
    toComplex (∑ j ∈ s, f j) = ∑ j ∈ s, toComplex (f j) := by
  apply Complex.ext <;> simp [toComplex]

private lemma sum_exp_two_splayPhase_zero {N : ℕ} (hN : 3 ≤ N) :
    (∑ j : Fin N, Complex.exp (Complex.I * ((2 * splayPhase N j : ℝ) : ℂ))) = 0 := by
  have hndiv : ¬ (N : ℤ) ∣ (2 : ℤ) := fun h ↦ by
    have := Int.le_of_dvd (by norm_num) h; omega
  have hrew : ∀ j : Fin N, Complex.exp (Complex.I * ((2 * splayPhase N j : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (j : ℕ) * ((2 : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ)) :=
    fun j ↦ by rw [splayPhase_apply]; congr 1; push_cast; ring
  simp_rw [hrew]
  rw [sum_exp_splay_harmonic (by omega) 2, ite_eq_right_iff.mpr (fun h ↦ (hndiv h).elim)]

private lemma conj_exp_I_ofReal (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma conj_exp_neg_I_ofReal (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (-(Complex.I * (θ : ℂ)))) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]

/-- Co-rotating linearization of `mfcglCorotatingRHS` at the $N \ge 3$ splay equilibrium
($\varepsilon \le 1$, $\Omega_{\mathrm{rot}} = -c_2 + \varepsilon(c_2 - c_1)$,
$\Phi = \mathrm{splayPhase}(N)$, $w_0 \equiv (\sqrt{1 - \varepsilon}, 0)^T$): on any $q = \pm 1$
Fourier perturbation with `toComplex (δw k) = αplus * e^{i\Phi_k} + αminus * e^{-i\Phi_k}` (e.g.
`splayFourierMode N αplus αminus`), the coupled mode pair $(\alpha_-, \overline{\alpha_+})$
evolves by `mfcglFullSplayMatrix c₁ c₂ ε`. -/
theorem hasFDerivAt_mfcglCorotatingRHS_splay {N : ℕ} (hN : 3 ≤ N) (c₁ c₂ : ℝ) {ε : ℝ}
    (hε : ε ≤ 1) :
    HasFDerivAt (mfcglCorotatingRHS N c₁ c₂ ε (-c₂ + ε * (c₂ - c₁)) (splayPhase N))
      (mfcglCorotatingLinearization N c₁ c₂ ε (-c₂ + ε * (c₂ - c₁)) (splayPhase N)
        (fun _ ↦ ![Real.sqrt (1 - ε), 0]))
      (fun _ ↦ ![Real.sqrt (1 - ε), 0]) ∧
    ∀ (δw : Fin N → Fin 2 → ℝ) (αplus αminus : ℂ),
      (∀ k : Fin N, toComplex (δw k) =
        αplus * Complex.exp (Complex.I * ((splayPhase N k : ℝ) : ℂ)) +
          αminus * Complex.exp (-Complex.I * ((splayPhase N k : ℝ) : ℂ))) →
      ∀ k : Fin N,
        toComplex (mfcglCorotatingLinearization N c₁ c₂ ε (-c₂ + ε * (c₂ - c₁))
          (splayPhase N) (fun _ ↦ ![Real.sqrt (1 - ε), 0]) δw k) =
          starRingEnd ℂ
              ((mfcglFullSplayMatrix c₁ c₂ ε).mulVec ![αminus, starRingEnd ℂ αplus] 1) *
            Complex.exp (Complex.I * ((splayPhase N k : ℝ) : ℂ)) +
          ((mfcglFullSplayMatrix c₁ c₂ ε).mulVec ![αminus, starRingEnd ℂ αplus] 0) *
            Complex.exp (-Complex.I * ((splayPhase N k : ℝ) : ℂ)) := by
  refine ⟨hasFDerivAt_mfcglCorotatingRHS N c₁ c₂ ε (-c₂ + ε * (c₂ - c₁)) (splayPhase N)
    (fun _ ↦ ![Real.sqrt (1 - ε), 0]), ?_⟩
  intro δw αplus αminus hδw k
  have hNc0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr2 : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (sub_nonneg.mpr hε)
  set r : ℝ := Real.sqrt (1 - ε)
  set Ωrot : ℝ := -c₂ + ε * (c₂ - c₁)
  have hnode : toComplex ![(1 - 3 * r ^ 2) * δw k 0 + (Ωrot + c₂ * r ^ 2) * δw k 1,
      (-Ωrot - 3 * c₂ * r ^ 2) * δw k 0 + (1 - r ^ 2) * δw k 1] =
      (((2 * ε - 1 : ℝ) : ℂ) + Complex.I * ((ε * c₁ - (1 - ε) * c₂ : ℝ) : ℂ)) *
        toComplex (δw k) -
      (1 + Complex.I * (c₂ : ℂ)) * ((1 - ε : ℝ) : ℂ) * starRingEnd ℂ (toComplex (δw k)) := by
    rw [hr2]; dsimp only [Ωrot]
    apply Complex.ext <;> simp [toComplex] <;> ring
  have hcoup_sum : (∑ j : Fin N,
      toComplex (mfcglG c₁ (δw k) (planarRot (splayPhase N j - splayPhase N k) (δw j)))) =
      (N : ℂ) * (1 + Complex.I * (c₁ : ℂ)) *
        (-αplus * Complex.exp (Complex.I * ((splayPhase N k : ℝ) : ℂ))) := by
    have hterm : ∀ j : Fin N,
        toComplex (mfcglG c₁ (δw k) (planarRot (splayPhase N j - splayPhase N k) (δw j))) =
          (1 + Complex.I * (c₁ : ℂ)) *
            (αplus * Complex.exp (-Complex.I * ((splayPhase N k : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * splayPhase N j : ℝ) : ℂ)) +
            (αminus * Complex.exp (-Complex.I * ((splayPhase N k : ℝ) : ℂ)) -
              toComplex (δw k))) := fun j ↦ by
      rw [toComplex_mfcglG, mfcglGComplex_def, toComplex_planarRot, hδw j]
      have hexp1 : Complex.exp (Complex.I * ((splayPhase N j - splayPhase N k : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((splayPhase N j : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((splayPhase N k : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * splayPhase N j : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp (Complex.I * ((splayPhase N j - splayPhase N k : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((splayPhase N j : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((splayPhase N k : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (1 + Complex.I * (c₁ : ℂ)) * (αplus * hexp1 + αminus * hexp2)
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_exp_two_splayPhase_zero hN, mul_zero, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hδw k]
    ring
  rw [mfcglCorotatingLinearization_radial, toComplex_add, hnode, toComplex_smul, toComplex_sum,
    hcoup_sum]
  have hdiv : ((ε / (N : ℝ) : ℝ) : ℂ) * ((N : ℂ) * (1 + Complex.I * (c₁ : ℂ)) *
      (-αplus * Complex.exp (Complex.I * ((splayPhase N k : ℝ) : ℂ)))) =
      (ε : ℂ) * (1 + Complex.I * (c₁ : ℂ)) *
        (-αplus * Complex.exp (Complex.I * ((splayPhase N k : ℝ) : ℂ))) := by
    push_cast; field_simp [hNc0]
  rw [hdiv, hδw k]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mfcglFullSplayMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul, map_neg, map_one,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj, conj_exp_I_ofReal,
    conj_exp_neg_I_ofReal, neg_mul]
  push_cast; ring

/-- Quadratic marginal stability polynomial in $\varepsilon$ for the $N \ge 3$ splay state of the
full MF-CGLE. -/
def mfcglFullSplayBoundaryPoly (c₁ c₂ ε : ℝ) : ℝ :=
  ε * (2 * ε - 1) * c₁ ^ 2 + 4 * (ε - 1) * (2 * ε - 1) * c₁ * c₂ -
    ε * (ε - 1) * c₂ ^ 2 + (3 * ε - 2) ^ 2

theorem mfcglFullSplayBoundaryPoly_def (c₁ c₂ ε : ℝ) :
    mfcglFullSplayBoundaryPoly c₁ c₂ ε =
      ε * (2 * ε - 1) * c₁ ^ 2 + 4 * (ε - 1) * (2 * ε - 1) * c₁ * c₂ -
        ε * (ε - 1) * c₂ ^ 2 + (3 * ε - 2) ^ 2 := rfl

/-- The trace of `mfcglFullSplayMatrix c₁ c₂ ε` equals $(3\varepsilon - 2) + i\varepsilon c_1$. -/
theorem mfcglFullSplayMatrix_trace (c₁ c₂ ε : ℝ) :
    (mfcglFullSplayMatrix c₁ c₂ ε).trace =
      ((3 * ε - 2 : ℝ) : ℂ) + Complex.I * ((ε * c₁ : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Matrix.trace_fin_two, mfcglFullSplayMatrix] <;> ring

/-- The real part of the trace of `mfcglFullSplayMatrix c₁ c₂ ε` equals $3\varepsilon - 2$. -/
theorem mfcglFullSplayMatrix_trace_re (c₁ c₂ ε : ℝ) :
    (mfcglFullSplayMatrix c₁ c₂ ε).trace.re = 3 * ε - 2 := by
  rw [mfcglFullSplayMatrix_trace]; simp

/-- The determinant of `mfcglFullSplayMatrix c₁ c₂ ε` equals
$\varepsilon(\varepsilon - 1)((1 + c_1 c_2) + i(c_1 - c_2))$. -/
theorem mfcglFullSplayMatrix_det (c₁ c₂ ε : ℝ) :
    (mfcglFullSplayMatrix c₁ c₂ ε).det =
      ((ε * (ε - 1) * (1 + c₁ * c₂) : ℝ) : ℂ) +
        Complex.I * ((ε * (ε - 1) * (c₁ - c₂) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Matrix.det_fin_two, mfcglFullSplayMatrix] <;> ring

/-- Purely imaginary root decomposition for any $2 \times 2$ complex matrix $M$:
$\det(i\sigma I_2 - M) = 0$ if and only if
$-\sigma^2 + \sigma\,\mathrm{Im}(\mathrm{tr}\,M) + \mathrm{Re}(\det M) = 0$ and
$-\sigma\,\mathrm{Re}(\mathrm{tr}\,M) + \mathrm{Im}(\det M) = 0$. -/
theorem det_sub_I_smul_fin_two_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℂ) (σ : ℝ) :
    (((Complex.I * (σ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det = 0) ↔
      (-σ ^ 2 + σ * M.trace.im + M.det.re = 0 ∧ -σ * M.trace.re + M.det.im = 0) := by
  have hchar : ((Complex.I * (σ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det =
      (Complex.I * (σ : ℂ)) ^ 2 - M.trace * (Complex.I * (σ : ℂ)) + M.det := by
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
      zero_sub]; ring
  rw [hchar, Complex.ext_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, sq, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im]
  constructor <;> rintro ⟨hre, him⟩ <;> constructor <;> linarith

/-- When $3\varepsilon - 2 \ne 0$, $\varepsilon \ne 0$, and $\varepsilon \ne 1$,
`mfcglFullSplayMatrix c₁ c₂ ε` admits a purely imaginary eigenvalue $i\sigma$ if and only if
`mfcglFullSplayBoundaryPoly c₁ c₂ ε = 0`. -/
theorem mfcglFullSplayMatrix_hopf_iff (c₁ c₂ : ℝ) {ε : ℝ}
    (h3 : 3 * ε - 2 ≠ 0) (h0 : ε ≠ 0) (h1 : ε ≠ 1) :
    (∃ σ : ℝ,
      (((Complex.I * (σ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        mfcglFullSplayMatrix c₁ c₂ ε).det = 0)) ↔
      mfcglFullSplayBoundaryPoly c₁ c₂ ε = 0 := by
  have htr_re := mfcglFullSplayMatrix_trace_re c₁ c₂ ε
  have htr_im : (mfcglFullSplayMatrix c₁ c₂ ε).trace.im = ε * c₁ := by
    rw [mfcglFullSplayMatrix_trace]; simp
  have hdet_re : (mfcglFullSplayMatrix c₁ c₂ ε).det.re = ε * (ε - 1) * (1 + c₁ * c₂) := by
    rw [mfcglFullSplayMatrix_det]; simp
  have hdet_im : (mfcglFullSplayMatrix c₁ c₂ ε).det.im = ε * (ε - 1) * (c₁ - c₂) := by
    rw [mfcglFullSplayMatrix_det]; simp
  have hfac : ε * (ε - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  have hpoly_id :
      (3 * ε - 2) ^ 2 *
        (-(ε * (ε - 1) * (c₁ - c₂) / (3 * ε - 2)) ^ 2 +
          ε * (ε - 1) * (c₁ - c₂) / (3 * ε - 2) * (ε * c₁) + ε * (ε - 1) * (1 + c₁ * c₂)) =
        ε * (ε - 1) * mfcglFullSplayBoundaryPoly c₁ c₂ ε := by
    dsimp only [mfcglFullSplayBoundaryPoly]
    have h1' : (3 * ε - 2) ^ 2 * (ε * (ε - 1) * (c₁ - c₂) / (3 * ε - 2)) ^ 2 =
        (ε * (ε - 1) * (c₁ - c₂)) ^ 2 := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 h3)]
    have h2' : (3 * ε - 2) ^ 2 * (ε * (ε - 1) * (c₁ - c₂) / (3 * ε - 2) * (ε * c₁)) =
        (3 * ε - 2) * (ε * (ε - 1) * (c₁ - c₂) * (ε * c₁)) := by
      linear_combination (3 * ε - 2) * (ε * c₁) * mul_div_cancel₀ (ε * (ε - 1) * (c₁ - c₂)) h3
    linear_combination -h1' + h2'
  constructor
  · rintro ⟨σ, hσ⟩
    rw [det_sub_I_smul_fin_two_eq_zero_iff, htr_re, htr_im, hdet_re, hdet_im] at hσ
    rcases hσ with ⟨hre, him⟩
    have hσ_eq : σ = ε * (ε - 1) * (c₁ - c₂) / (3 * ε - 2) := by rw [eq_div_iff h3]; linarith
    rw [hσ_eq] at hre; rw [hre, mul_zero] at hpoly_id
    exact (mul_eq_zero.mp hpoly_id.symm).resolve_left hfac
  · intro hpoly
    refine ⟨ε * (ε - 1) * (c₁ - c₂) / (3 * ε - 2), ?_⟩
    rw [det_sub_I_smul_fin_two_eq_zero_iff, htr_re, htr_im, hdet_re, hdet_im]
    refine ⟨?_, by rw [neg_mul, div_mul_cancel₀ _ h3]; ring⟩
    rw [hpoly, mul_zero] at hpoly_id
    exact (mul_eq_zero.mp hpoly_id).resolve_left (pow_ne_zero 2 h3)

end Papers.arxiv_2310_02725.MFCGL
