module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaoqing Chen, Ross Bannister, Gavin Shaddick, and James V. Zidek, "On the Stochasticity of
Reanalysis Outputs of 4D-Var", arXiv:2304.03648 (v1), https://arxiv.org/abs/2304.03648v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# 4D-Var Data Assimilation Cost Function, Normal Equations, and Closed-Form Minimizer

This module formalizes the mathematical mechanism of linear and tangent-linear 4D-Var data
assimilation under standard Lean axioms (Section 2 and Appendices A–C of
Chen–Bannister–Shaddick–Zidek, *On the Stochasticity of Reanalysis Outputs of 4D-Var*,
`arXiv:2304.03648v1`):

1. **Spatial interpolation weights and smoothed observations (Appendix B)**: linear interpolation
   coefficients `α = (x₃ - xT) / (x₃ - x₂)` and `β = (xT - x₂) / (x₃ - x₂)` satisfy `α ∈ (0, 1)`,
   `β ∈ (0, 1)`, and `α + β = 1` whenever `x₂ < xT < x₃`, and the smoothed observation
   `O_Ti = α O_2i + β O_3i` (`interpObs`) reproduces exact coordinates and lies strictly between
   distinct endpoint values.
2. **NWP Taylor linearization and forward propagation (Section 2, Appendix A)**: first-order
   Fréchet Taylor expansion `m(x) - (m(x_ref) + m'(x_ref)(x - x_ref)) = o(x - x_ref)`
   (`nwp_taylor_approx`), iterative tangent-linear propagator `nwpPropagator M k` (`∏` of step
   matrices `M_j`, with `M_0 = 1`), and composite observation operators
   `obsComposition H M k = H_k * nwpPropagator M k`.
3. **4D-Var cost functional, gradient, and unique global minimizer (Section 2, Appendix C)**:
   - Weighted 4D-Var quadratic objective `costFun` (and covariance-parameterized specialization via
     `B⁻¹` and `(R k)⁻¹` matching Equation `\eqref{J_fun}`), plus the unweighted specialization
     (`B = 1`, `R k = 1`) of Appendix C.
   - Exact Euclidean gradient (`hasGradientAt_costFun`, `gradient_costFun`, matching
     `\eqref{nablaJ}`).
   - Strict positive definiteness (`posDef_hessian`) and invertibility (`isUnit_det_hessian`) of
     the Hessian `B⁻¹ + ∑_k A_kᵀ R_k⁻¹ A_k` (and `I + ∑_k A_kᵀ A_k` in the unweighted case).
   - Closed-form analysis operator `analysisState` (`L x_B + ∑_k K_k y_k`, Equations
     `\eqref{eq:bfx}`, `\eqref{eq:bfx_tA}`, `\eqref{eq:bfx_tA_compact}`), gain partition-of-unity
     identity `L + ∑_k K_k A_k = 1` (`backgroundGain_add_sum_obsGain_mul`), normal-equation
     equivalence (`costGrad_eq_zero_iff`), global minimum characterization
     (`isMinOn_costFun_analysisState`, `eq_analysisState_of_isMinOn_costFun`), and uniqueness
     (`existsUnique_isMinOn_costFun`, `existsUnique_isMinOn_costFun_cov`).
   - Concrete non-degenerate `Fin 2` witness (`twoStateWitness`) verifying joint satisfiability.

## Main declarations

* `Papers.arxiv_2304_03648.interpAlpha`, `Papers.arxiv_2304_03648.interpBeta`,
  `Papers.arxiv_2304_03648.interpObs`, `Papers.arxiv_2304_03648.interpAlpha_mem_Ioo`,
  `Papers.arxiv_2304_03648.interpBeta_mem_Ioo`,
  `Papers.arxiv_2304_03648.interpAlpha_add_interpBeta`,
  `Papers.arxiv_2304_03648.interpObs_mem_Ioo`.
* `Papers.arxiv_2304_03648.nwp_taylor_approx`, `Papers.arxiv_2304_03648.nwpPropagator`,
  `Papers.arxiv_2304_03648.evolveState`, `Papers.arxiv_2304_03648.obsComposition`.
* `Papers.arxiv_2304_03648.costFun`, `Papers.arxiv_2304_03648.unweightedCostFun`,
  `Papers.arxiv_2304_03648.hessian`, `Papers.arxiv_2304_03648.unweightedHessian`,
  `Papers.arxiv_2304_03648.posDef_hessian`, `Papers.arxiv_2304_03648.isUnit_det_hessian`.
* `Papers.arxiv_2304_03648.backgroundGain`, `Papers.arxiv_2304_03648.obsGain`,
  `Papers.arxiv_2304_03648.backgroundGain_add_sum_obsGain_mul`,
  `Papers.arxiv_2304_03648.analysisState`, `Papers.arxiv_2304_03648.unweightedAnalysisState`.
* `Papers.arxiv_2304_03648.hasGradientAt_costFun`, `Papers.arxiv_2304_03648.gradient_costFun`,
  `Papers.arxiv_2304_03648.costGrad_eq_zero_iff`,
  `Papers.arxiv_2304_03648.isMinOn_costFun_analysisState`,
  `Papers.arxiv_2304_03648.existsUnique_isMinOn_costFun`,
  `Papers.arxiv_2304_03648.existsUnique_isMinOn_costFun_cov`,
  `Papers.arxiv_2304_03648.twoStateWitness`.

## Source correspondence

* `main.tex` (`arXiv:2304.03648v1`):
  * Section 2 (`\label{mechanism}`, Eqs. `\eqref{J_fun}`, `\eqref{eq:bfx}`):
    `costFun`, `backgroundGain`, `obsGain`, `analysisState`, `existsUnique_isMinOn_costFun_cov`.
  * Appendix A: `nwp_taylor_approx`, `nwpPropagator`, `evolveState`,
    `obsComposition`.
  * Appendix B: `interpAlpha`, `interpBeta`, `interpObs`, `interpAlpha_mem_Ioo`,
    `interpBeta_mem_Ioo`, `interpAlpha_add_interpBeta`, `interp_reproduce`, `interpObs_mem_Ioo`.
  * Appendix C (`\label{app:J&DJ}`, Eqs. `\eqref{nablaJ}`, `\eqref{eq:bfx_tA}`,
    `\eqref{eq:bfx_tA_compact}`): `unweightedCostFun`, `hasGradientAt_costFun`, `gradient_costFun`,
    `posDef_hessian`, `isUnit_det_hessian`, `costGrad_eq_zero_iff`, `existsUnique_isMinOn_costFun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03648

open Matrix Finset Topology

/-! ### 1. Spatial Interpolation Coefficients -/

section Interpolation

/-- First linear interpolation weight $\alpha = (x_3 - x_T)/(x_3 - x_2)$ for a target coordinate
$x_T$ between grid centroids $x_2$ and $x_3$. -/
noncomputable def interpAlpha (x₂ x₃ xT : ℝ) : ℝ :=
  (x₃ - xT) / (x₃ - x₂)

/-- Definitional unfolding of `interpAlpha`. -/
lemma interpAlpha_def (x₂ x₃ xT : ℝ) :
    interpAlpha x₂ x₃ xT = (x₃ - xT) / (x₃ - x₂) := by rfl

/-- Second linear interpolation weight $\beta = (x_T - x_2)/(x_3 - x_2)$ for a target coordinate
$x_T$ between grid centroids $x_2$ and $x_3$. -/
noncomputable def interpBeta (x₂ x₃ xT : ℝ) : ℝ :=
  (xT - x₂) / (x₃ - x₂)

/-- Definitional unfolding of `interpBeta`. -/
lemma interpBeta_def (x₂ x₃ xT : ℝ) :
    interpBeta x₂ x₃ xT = (xT - x₂) / (x₃ - x₂) := by rfl

/-- Linearly interpolated observation value $\alpha o_2 + \beta o_3$ at target coordinate $x_T$
between grid centroids $x_2$ and $x_3$. -/
noncomputable def interpObs (x₂ x₃ xT o₂ o₃ : ℝ) : ℝ :=
  interpAlpha x₂ x₃ xT * o₂ + interpBeta x₂ x₃ xT * o₃

/-- Definitional unfolding of `interpObs`. -/
lemma interpObs_def (x₂ x₃ xT o₂ o₃ : ℝ) :
    interpObs x₂ x₃ xT o₂ o₃ = interpAlpha x₂ x₃ xT * o₂ + interpBeta x₂ x₃ xT * o₃ := by rfl

/-- For ordered coordinates $x_2 < x_T < x_3$, the first interpolation coefficient lies in
$(0, 1)$. -/
theorem interpAlpha_mem_Ioo {x₂ x₃ xT : ℝ} (h₁ : x₂ < xT) (h₂ : xT < x₃) :
    interpAlpha x₂ x₃ xT ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < x₃ - x₂ := by linarith
  refine ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For ordered coordinates $x_2 < x_T < x_3$, the second interpolation coefficient lies in
$(0, 1)$. -/
theorem interpBeta_mem_Ioo {x₂ x₃ xT : ℝ} (h₁ : x₂ < xT) (h₂ : xT < x₃) :
    interpBeta x₂ x₃ xT ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < x₃ - x₂ := by linarith
  refine ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Whenever $x_2 \neq x_3$, the two linear interpolation weights sum to $1$. -/
@[simp, grind =]
theorem interpAlpha_add_interpBeta {x₂ x₃ xT : ℝ} (hne : x₂ ≠ x₃) :
    interpAlpha x₂ x₃ xT + interpBeta x₂ x₃ xT = 1 := by
  have hden : x₃ - x₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [interpAlpha_def, interpBeta_def, ← add_div]
  have hnum : (x₃ - xT) + (xT - x₂) = x₃ - x₂ := by ring
  rw [hnum, div_self hden]

/-- Linear interpolation reproduces the exact coordinate $x_T$ from distinct centroids
$x_2, x_3$. -/
theorem interp_reproduce {x₂ x₃ xT : ℝ} (hne : x₂ ≠ x₃) :
    interpObs x₂ x₃ xT x₂ x₃ = xT := by
  have hden : x₃ - x₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [interpObs_def, interpAlpha_def, interpBeta_def]
  field_simp [hden]
  ring

/-- For $x_2 < x_T < x_3$ and ordered endpoint observations $o_2 < o_3$, the smoothed observation
lies strictly in $(o_2, o_3)$. -/
theorem interpObs_mem_Ioo {x₂ x₃ xT o₂ o₃ : ℝ} (h₁ : x₂ < xT) (h₂ : xT < x₃) (ho : o₂ < o₃) :
    interpObs x₂ x₃ xT o₂ o₃ ∈ Set.Ioo o₂ o₃ := by
  have hβ := interpBeta_mem_Ioo h₁ h₂
  have hsum := interpAlpha_add_interpBeta (xT := xT) (lt_trans h₁ h₂).ne
  have hα_eq : interpAlpha x₂ x₃ xT = 1 - interpBeta x₂ x₃ xT := by linarith
  rw [interpObs_def, hα_eq]
  refine ⟨by nlinarith [hβ.1, hβ.2], by nlinarith [hβ.1, hβ.2]⟩

end Interpolation

/-! ### 2. Tangent-Linear NWP Approximation and Forward Propagator -/

section Propagator

variable {n m : ℕ}

/-- First-order Taylor approximation of a Fréchet-differentiable nonlinear evolution map
$m : \mathbb{R}^n \to \mathbb{R}^n$ around a reference state $x_{\mathrm{ref}}$:
$m(x) - (m(x_{\mathrm{ref}}) + L(x - x_{\mathrm{ref}})) = o(x - x_{\mathrm{ref}})$. -/
theorem nwp_taylor_approx {mF : (Fin n → ℝ) → (Fin n → ℝ)}
    {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {xRef : Fin n → ℝ}
    (hm : HasFDerivAt mF L xRef) :
    (fun x ↦ mF x - (mF xRef + L (x - xRef))) =o[𝓝 xRef] (fun x ↦ x - xRef) :=
  hm.isLittleO.congr_left fun _ ↦ by abel

/-- Iterative linear tangent-model propagator $M_k M_{k-1} \cdots M_1$ over $k$ incremental steps
inside an assimilation window, with step $0$ equal to the identity matrix. -/
def nwpPropagator (M : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => M (k + 1) * nwpPropagator M k

@[simp, grind =]
lemma nwpPropagator_zero (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    nwpPropagator M 0 = 1 := by rfl

@[simp, grind =]
lemma nwpPropagator_succ (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    nwpPropagator M (k + 1) = M (k + 1) * nwpPropagator M k := by rfl

/-- Evolved model state $x_{t + k \delta t} = M_k \cdots M_1 x_t$ acting on an initial state
$x \in \mathbb{R}^n$. -/
def evolveState (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (nwpPropagator M k).mulVec x

/-- Definitional unfolding of `evolveState`. -/
lemma evolveState_def (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) :
    evolveState M k x = (nwpPropagator M k).mulVec x := by rfl

@[simp, grind =]
lemma evolveState_zero (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    evolveState M 0 x = x := by
  simp [evolveState_def]

@[simp, grind =]
lemma evolveState_succ (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) :
    evolveState M (k + 1) x = (M (k + 1)).mulVec (evolveState M k x) := by
  simp [evolveState_def, Matrix.mulVec_mulVec]

/-- Composite observation-evolution operator $A_k = H_k M_k \cdots M_1$ mapping an initial state
$x \in \mathbb{R}^n$ to predicted observations in $\mathbb{R}^m$ at step $k$. -/
def obsComposition (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  H k * nwpPropagator M k

/-- Definitional unfolding of `obsComposition`. -/
lemma obsComposition_def (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    obsComposition H M k = H k * nwpPropagator M k := by rfl

@[simp, grind =]
lemma obsComposition_zero (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    obsComposition H M 0 = H 0 := by
  simp [obsComposition_def]

@[simp, grind =]
lemma obsComposition_mulVec (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) :
    (obsComposition H M k).mulVec x = (H k).mulVec (evolveState M k x) := by
  simp [obsComposition_def, evolveState_def, Matrix.mulVec_mulVec]

end Propagator

/-! ### 3. 4D-Var Cost Functional, Hessian, and Closed-Form Minimizer -/

section CostFunction

variable {n m W : ℕ}

/-- Weighted quadratic form $\frac{1}{2} v^\top Q v$ on $\mathbb{R}^d$. -/
noncomputable def quadForm {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct v (Q.mulVec v)

/-- Definitional unfolding of `quadForm`. -/
lemma quadForm_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm Q v = (1 / 2 : ℝ) * dotProduct v (Q.mulVec v) := by rfl

/-- Symmetric bilinear expansion of `quadForm Q (u + v)` when `Q` is symmetric (`Qᵀ = Q`). -/
lemma quadForm_add {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (u v : Fin d → ℝ) :
    quadForm Q (u + v) = quadForm Q u + dotProduct u (Q.mulVec v) + quadForm Q v := by
  have hcross : dotProduct v (Q.mulVec u) = dotProduct u (Q.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]
  simp only [quadForm_def, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hcross]
  ring

/-- `quadForm Q v ≥ 0` when `Q` is positive semidefinite. -/
lemma quadForm_nonneg {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (v : Fin d → ℝ) : 0 ≤ quadForm Q v := by
  rw [quadForm_def]
  have h := hQ.dotProduct_mulVec_nonneg v
  simp only [star_trivial] at h
  linarith

/-- `quadForm Q v > 0` for `v ≠ 0` when `Q` is positive definite. -/
lemma quadForm_pos {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < quadForm Q v := by
  rw [quadForm_def]
  have h := hQ.dotProduct_mulVec_pos hv
  simp only [star_trivial] at h
  linarith

/-- The 4D-Var variational cost functional with background precision matrix `Binv` ($B^{-1}$),
observation precision matrices `Rinv k` ($R_k^{-1}$), composite observation-evolution matrices
`A k`, background state `xB`, and window observations `y`:
$$J(x) = \frac{1}{2}(x_B - x)^\top B^{-1}(x_B - x)
  + \frac{1}{2} \sum_{k=0}^{W-1} (y_k - A_k x)^\top R_k^{-1} (y_k - A_k x).$$ -/
noncomputable def costFun (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  quadForm Binv (xB - x) + ∑ k : Fin W, quadForm (Rinv k) (y k - (A k).mulVec x)

/-- Definitional unfolding of `costFun`. -/
lemma costFun_def (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : Fin n → ℝ) :
    costFun Binv Rinv A xB y x =
      quadForm Binv (xB - x) + ∑ k : Fin W, quadForm (Rinv k) (y k - (A k).mulVec x) := by rfl

/-- Unweighted 4D-Var cost functional with unit background and observation covariances. -/
noncomputable def unweightedCostFun (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  costFun 1 (fun _ ↦ 1) A xB y x

/-- Definitional unfolding of `unweightedCostFun`. -/
lemma unweightedCostFun_def (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : Fin n → ℝ) :
    unweightedCostFun A xB y x = costFun 1 (fun _ ↦ 1) A xB y x := by rfl

/-- The 4D-Var Hessian matrix $Q = B^{-1} + \sum_{k=0}^{W-1} A_k^\top R_k^{-1} A_k$. -/
def hessian (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Binv + ∑ k : Fin W, (A k)ᵀ * Rinv k * A k

/-- Definitional unfolding of `hessian`. -/
lemma hessian_def (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) :
    hessian Binv Rinv A = Binv + ∑ k : Fin W, (A k)ᵀ * Rinv k * A k := by rfl

/-- Unweighted 4D-Var Hessian matrix $I + \sum_{k=0}^{W-1} A_k^\top A_k$. -/
def unweightedHessian (A : Fin W → Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  hessian 1 (fun _ ↦ 1) A

/-- Explicit sum formula for `unweightedHessian`. -/
lemma unweightedHessian_def (A : Fin W → Matrix (Fin m) (Fin n) ℝ) :
    unweightedHessian A = 1 + ∑ k : Fin W, (A k)ᵀ * A k := by
  simp [unweightedHessian, hessian_def]

private lemma posSemidef_obsTerm {Rinv : Matrix (Fin m) (Fin m) ℝ} (hR : Rinv.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) : (Aᵀ * Rinv * A).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hR.conjTranspose_mul_mul_same A

/-- The 4D-Var Hessian $B^{-1} + \sum_k A_k^\top R_k^{-1} A_k$ is symmetric positive definite
whenever $B^{-1}$ is positive definite and each $R_k^{-1}$ is positive semidefinite. -/
theorem posDef_hessian {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) :
    (hessian Binv Rinv A).PosDef := by
  rw [hessian_def]
  have hsum : (∑ k : Fin W, (A k)ᵀ * Rinv k * A k).PosSemidef := by
    classical
    refine Finset.sum_induction (fun k ↦ (A k)ᵀ * Rinv k * A k) Matrix.PosSemidef
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero (fun k _ ↦ posSemidef_obsTerm (hR k) (A k))
  exact hB.add_posSemidef hsum

/-- The unweighted 4D-Var Hessian $I + \sum_k A_k^\top A_k$ is unconditionally symmetric positive
definite. -/
theorem posDef_unweightedHessian (A : Fin W → Matrix (Fin m) (Fin n) ℝ) :
    (unweightedHessian A).PosDef :=
  posDef_hessian Matrix.PosDef.one (fun _ ↦ Matrix.PosDef.one.posSemidef) A

/-- The 4D-Var Hessian is nonsingular whenever $B^{-1}$ is positive definite and each $R_k^{-1}$
is positive semidefinite. -/
theorem isUnit_det_hessian {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) :
    IsUnit (hessian Binv Rinv A).det :=
  (posDef_hessian hB hR A).det_pos.ne'.isUnit

/-- The unweighted 4D-Var Hessian is unconditionally nonsingular. -/
theorem isUnit_det_unweightedHessian (A : Fin W → Matrix (Fin m) (Fin n) ℝ) :
    IsUnit (unweightedHessian A).det :=
  isUnit_det_hessian Matrix.PosDef.one (fun _ ↦ Matrix.PosDef.one.posSemidef) A

/-- The background gain matrix $L = Q^{-1} B^{-1}$ weighting the background state $x^B$ in the
closed-form 4D-Var minimizer. -/
noncomputable def backgroundGain (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (hessian Binv Rinv A)⁻¹ * Binv

/-- Definitional unfolding of `backgroundGain`. -/
lemma backgroundGain_def (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) :
    backgroundGain Binv Rinv A = (hessian Binv Rinv A)⁻¹ * Binv := by rfl

/-- The observation gain matrix $K_k = Q^{-1} A_k^\top R_k^{-1}$ weighting observation $y_k$ at
window step $k$ in the closed-form 4D-Var minimizer. -/
noncomputable def obsGain (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (k : Fin W) : Matrix (Fin n) (Fin m) ℝ :=
  (hessian Binv Rinv A)⁻¹ * (A k)ᵀ * Rinv k

/-- Definitional unfolding of `obsGain`. -/
lemma obsGain_def (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (k : Fin W) :
    obsGain Binv Rinv A k = (hessian Binv Rinv A)⁻¹ * (A k)ᵀ * Rinv k := by rfl

/-- Partition-of-unity identity for the 4D-Var gain matrices:
$L + \sum_{k=0}^{W-1} K_k A_k = I$ whenever $B^{-1}$ is positive definite and each $R_k^{-1}$ is
positive semidefinite. -/
theorem backgroundGain_add_sum_obsGain_mul {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) :
    backgroundGain Binv Rinv A + ∑ k : Fin W, obsGain Binv Rinv A k * A k = 1 := by
  have hfact : backgroundGain Binv Rinv A + ∑ k : Fin W, obsGain Binv Rinv A k * A k =
      (hessian Binv Rinv A)⁻¹ * hessian Binv Rinv A := by
    simp only [backgroundGain_def, obsGain_def, hessian_def, Matrix.mul_add, Finset.mul_sum,
      Matrix.mul_assoc]
  rw [hfact, Matrix.nonsing_inv_mul _ (isUnit_det_hessian hB hR A)]

/-- The closed-form 4D-Var reanalysis output $x^A = L x^B + \sum_{k=0}^{W-1} K_k y_k$. -/
noncomputable def analysisState (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) : Fin n → ℝ :=
  (backgroundGain Binv Rinv A).mulVec xB + ∑ k : Fin W, (obsGain Binv Rinv A k).mulVec (y k)

/-- Definitional unfolding of `analysisState`. -/
lemma analysisState_def (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    analysisState Binv Rinv A xB y =
      (backgroundGain Binv Rinv A).mulVec xB +
        ∑ k : Fin W, (obsGain Binv Rinv A k).mulVec (y k) := by rfl

/-- Unweighted closed-form 4D-Var reanalysis output with unit covariances. -/
noncomputable def unweightedAnalysisState (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) : Fin n → ℝ :=
  analysisState 1 (fun _ ↦ 1) A xB y

/-- Definitional unfolding of `unweightedAnalysisState`. -/
lemma unweightedAnalysisState_def (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    unweightedAnalysisState A xB y = analysisState 1 (fun _ ↦ 1) A xB y := by rfl

/-- The right-hand side vector $b = B^{-1} x^B + \sum_k A_k^\top R_k^{-1} y_k$ of the 4D-Var
normal equations. -/
def normalRhs (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) : Fin n → ℝ :=
  Binv.mulVec xB + ∑ k : Fin W, ((A k)ᵀ * Rinv k).mulVec (y k)

/-- Definitional unfolding of `normalRhs`. -/
lemma normalRhs_def (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    normalRhs Binv Rinv A xB y =
      Binv.mulVec xB + ∑ k : Fin W, ((A k)ᵀ * Rinv k).mulVec (y k) := by rfl

/-- The closed-form analysis state equals $Q^{-1} (B^{-1} x^B + \sum_k A_k^\top R_k^{-1} y_k)$. -/
theorem analysisState_eq_inv_mulVec_normalRhs (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    analysisState Binv Rinv A xB y =
      (hessian Binv Rinv A)⁻¹.mulVec (normalRhs Binv Rinv A xB y) := by
  simp only [analysisState_def, backgroundGain_def, obsGain_def, normalRhs_def,
    Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The closed-form analysis state solves the 4D-Var normal equation
$Q x^A = B^{-1} x^B + \sum_k A_k^\top R_k^{-1} y_k$. -/
theorem hessian_mulVec_analysisState {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    (hessian Binv Rinv A).mulVec (analysisState Binv Rinv A xB y) =
      normalRhs Binv Rinv A xB y := by
  rw [analysisState_eq_inv_mulVec_normalRhs, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_hessian hB hR A), Matrix.one_mulVec]

/-- Explicit gradient vector of the 4D-Var cost functional at $x$:
$$\nabla_x J(x) = -B^{-1}(x^B - x) - \sum_{k=0}^{W-1} A_k^\top R_k^{-1}(y_k - A_k x).$$ -/
def costGrad (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  -Binv.mulVec (xB - x) - ∑ k : Fin W, ((A k)ᵀ * Rinv k).mulVec (y k - (A k).mulVec x)

/-- Definitional unfolding of `costGrad`. -/
lemma costGrad_def (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : Fin n → ℝ) :
    costGrad Binv Rinv A xB y x =
      -Binv.mulVec (xB - x) -
        ∑ k : Fin W, ((A k)ᵀ * Rinv k).mulVec (y k - (A k).mulVec x) := by rfl

/-- Rearranged affine form of the gradient: $\nabla_x J(x) = Q x - b$. -/
theorem costGrad_eq_hessian_mulVec_sub (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : Fin n → ℝ) :
    costGrad Binv Rinv A xB y x =
      (hessian Binv Rinv A).mulVec x - normalRhs Binv Rinv A xB y := by
  simp only [costGrad_def, hessian_def, normalRhs_def, Matrix.mulVec_sub, Matrix.add_mulVec,
    Matrix.sum_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Finset.sum_sub_distrib]
  abel

/-- Exact quadratic completion-of-squares expansion of the 4D-Var cost functional around $x$:
$J(x + h) = J(x) + \langle \nabla_x J(x), h \rangle + \frac{1}{2} h^\top Q h$. -/
theorem costFun_add (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (hB : Binv.IsSymm) (hR : ∀ k, (Rinv k).IsSymm)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x h : Fin n → ℝ) :
    costFun Binv Rinv A xB y (x + h) =
      costFun Binv Rinv A xB y x + dotProduct (costGrad Binv Rinv A xB y x) h +
        quadForm (hessian Binv Rinv A) h := by
  have h1 : quadForm Binv (xB - (x + h)) =
      quadForm Binv (xB - x) - dotProduct (Binv.mulVec (xB - x)) h + quadForm Binv h := by
    have hsub : xB - (x + h) = (xB - x) + (-h) := by abel
    rw [hsub, quadForm_add hB (xB - x) (-h)]
    have hcross :
        dotProduct (xB - x) (Binv.mulVec (-h)) = -dotProduct (Binv.mulVec (xB - x)) h := by
      rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hB.eq]
    have hneg : quadForm Binv (-h) = quadForm Binv h := by
      simp [quadForm_def, Matrix.mulVec_neg]
    rw [hcross, hneg]
    ring
  have h2 : ∀ k : Fin W,
      quadForm (Rinv k) (y k - (A k).mulVec (x + h)) =
        quadForm (Rinv k) (y k - (A k).mulVec x) -
          dotProduct (((A k)ᵀ * Rinv k).mulVec (y k - (A k).mulVec x)) h +
          quadForm ((A k)ᵀ * Rinv k * A k) h := fun k ↦ by
    have hsub : y k - (A k).mulVec (x + h) = (y k - (A k).mulVec x) + (-((A k).mulVec h)) := by
      rw [Matrix.mulVec_add]; abel
    rw [hsub, quadForm_add (hR k) (y k - (A k).mulVec x) (-((A k).mulVec h))]
    have hcross :
        dotProduct (y k - (A k).mulVec x) ((Rinv k).mulVec (-((A k).mulVec h))) =
          -dotProduct (((A k)ᵀ * Rinv k).mulVec (y k - (A k).mulVec x)) h := by
      rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, (hR k).eq, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    have hq : quadForm (Rinv k) (-((A k).mulVec h)) = quadForm ((A k)ᵀ * Rinv k * A k) h := by
      rw [quadForm_def, quadForm_def, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
      congr 1
      calc (A k *ᵥ h) ⬝ᵥ (Rinv k *ᵥ (A k *ᵥ h))
          = (Rinv k *ᵥ (A k *ᵥ h)) ⬝ᵥ (A k *ᵥ h) := dotProduct_comm _ _
        _ = ((Rinv k *ᵥ (A k *ᵥ h)) ᵥ* A k) ⬝ᵥ h := Matrix.dotProduct_mulVec _ _ _
        _ = ((A k)ᵀ *ᵥ (Rinv k *ᵥ (A k *ᵥ h))) ⬝ᵥ h := by rw [← Matrix.mulVec_transpose]
        _ = (((A k)ᵀ * Rinv k * A k) *ᵥ h) ⬝ᵥ h := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = h ⬝ᵥ (((A k)ᵀ * Rinv k * A k) *ᵥ h) := dotProduct_comm _ _
    rw [hcross, hq]
    ring
  have hhess : quadForm (hessian Binv Rinv A) h =
      quadForm Binv h + ∑ k : Fin W, quadForm ((A k)ᵀ * Rinv k * A k) h := by
    simp only [quadForm_def, hessian_def, Matrix.add_mulVec, Matrix.sum_mulVec,
      dotProduct_add, dotProduct_sum, mul_add, Finset.mul_sum]
  rw [costFun_def, h1, Finset.sum_congr rfl (fun k _ ↦ h2 k),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hhess, costFun_def, costGrad_def,
    sub_dotProduct, neg_dotProduct, sum_dotProduct]
  ring

/-- Exact quadratic excess above the closed-form analysis state $x^A$:
$J(x) = J(x^A) + \frac{1}{2}(x - x^A)^\top Q (x - x^A)$. -/
theorem costFun_sub_analysisState {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : Fin n → ℝ) :
    costFun Binv Rinv A xB y x =
      costFun Binv Rinv A xB y (analysisState Binv Rinv A xB y) +
        quadForm (hessian Binv Rinv A) (x - analysisState Binv Rinv A xB y) := by
  have hx : x = analysisState Binv Rinv A xB y + (x - analysisState Binv Rinv A xB y) := by abel
  conv_lhs => rw [hx]
  rw [costFun_add Binv Rinv hB.isHermitian (fun k ↦ (hR k).isHermitian) A xB y]
  have hgrad : costGrad Binv Rinv A xB y (analysisState Binv Rinv A xB y) = 0 := by
    rw [costGrad_eq_hessian_mulVec_sub, hessian_mulVec_analysisState hB hR, sub_self]
  rw [hgrad, zero_dotProduct, add_zero]

/-- The gradient of `costFun` vanishes at $x$ if and only if $x$ equals `analysisState`. -/
theorem costGrad_eq_zero_iff {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : Fin n → ℝ) :
    costGrad Binv Rinv A xB y x = 0 ↔ x = analysisState Binv Rinv A xB y := by
  rw [costGrad_eq_hessian_mulVec_sub, sub_eq_zero]
  constructor
  · intro h
    rw [analysisState_eq_inv_mulVec_normalRhs, ← h, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_det_hessian hB hR A), Matrix.one_mulVec]
  · intro h
    rw [h, hessian_mulVec_analysisState hB hR]

/-- Differentiability of `costFun` on `EuclideanSpace ℝ (Fin n)` with Euclidean gradient given by
`costGrad` when `Binv` and every `Rinv k` are symmetric. -/
theorem hasGradientAt_costFun (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (hB : Binv.IsSymm) (hR : ∀ k, (Rinv k).IsSymm)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ costFun Binv Rinv A xB y z.ofLp)
      (WithLp.toLp 2 (costGrad Binv Rinv A xB y x.ofLp)) x := by
  rw [hasGradientAt_iff_isLittleO]
  have hQ : ∃ C : ℝ, ∀ h : EuclideanSpace ℝ (Fin n),
      |quadForm (hessian Binv Rinv A) h.ofLp| ≤ C * ‖h‖ ^ 2 := by
    let Q := hessian Binv Rinv A
    refine ⟨(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |Q i j|, fun h ↦ ?_⟩
    rw [quadForm_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hdot : |dotProduct h.ofLp (Q.mulVec h.ofLp)| ≤
        (∑ i : Fin n, ∑ j : Fin n, |Q i j|) * ‖h‖ ^ 2 := by
      calc |dotProduct h.ofLp (Q.mulVec h.ofLp)|
          = |∑ i : Fin n, h.ofLp i * ∑ j : Fin n, Q i j * h.ofLp j| := by
            simp [dotProduct, Matrix.mulVec]
        _ = |∑ i : Fin n, ∑ j : Fin n, Q i j * (h.ofLp i * h.ofLp j)| := by
            congr 1; apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ ∑ i : Fin n, |∑ j : Fin n, Q i j * (h.ofLp i * h.ofLp j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |Q i j * (h.ofLp i * h.ofLp j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |Q i j| * ‖h‖ ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro j _
            rw [abs_mul, abs_mul]
            have hi : |h.ofLp i| ≤ ‖h‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
            have hj : |h.ofLp j| ≤ ‖h‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j
            have hmul : |h.ofLp i| * |h.ofLp j| ≤ ‖h‖ ^ 2 := by
              nlinarith [abs_nonneg (h.ofLp i), abs_nonneg (h.ofLp j)]
            exact mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
        _ = (∑ i : Fin n, ∑ j : Fin n, |Q i j|) * ‖h‖ ^ 2 := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
    nlinarith
  obtain ⟨C, hC⟩ := hQ
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (|C| + 1), div_pos hc (by positivity), fun z hz ↦ ?_⟩
  have hdiff : costFun Binv Rinv A xB y z.ofLp - costFun Binv Rinv A xB y x.ofLp -
      inner ℝ (WithLp.toLp 2 (costGrad Binv Rinv A xB y x.ofLp)) (z - x) =
      quadForm (hessian Binv Rinv A) (z - x).ofLp := by
    have hz_eq : z.ofLp = x.ofLp + (z - x).ofLp := by
      ext i; simp
    have hinner :
        inner ℝ (WithLp.toLp 2 (costGrad Binv Rinv A xB y x.ofLp)) (z - x) =
          dotProduct (costGrad Binv Rinv A xB y x.ofLp) (z - x).ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hz_eq, costFun_add Binv Rinv hB hR A xB y x.ofLp (z - x).ofLp, hinner]
    ring
  rw [hdiff, Real.norm_eq_abs]
  have hdist : ‖z - x‖ < c / (|C| + 1) := by simpa [dist_eq_norm] using hz
  have hbound := hC (z - x)
  have hC_le : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have h1 : C * ‖z - x‖ ^ 2 ≤ (|C| + 1) * ‖z - x‖ * ‖z - x‖ := by
    have : C * ‖z - x‖ ^ 2 ≤ (|C| + 1) * ‖z - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
    linarith [sq ‖z - x‖]
  have h2 : (|C| + 1) * ‖z - x‖ ≤ c := by
    have hlt := mul_lt_mul_of_pos_left hdist (by positivity : (0 : ℝ) < |C| + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at hlt
    exact hlt.le
  calc |quadForm (hessian Binv Rinv A) (z - x).ofLp|
      ≤ C * ‖z - x‖ ^ 2 := hbound
    _ ≤ (|C| + 1) * ‖z - x‖ * ‖z - x‖ := h1
    _ ≤ c * ‖z - x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- The Euclidean gradient of `costFun` equals `costGrad` everywhere when `Binv` and every `Rinv k`
are symmetric. -/
theorem gradient_costFun (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (hB : Binv.IsSymm) (hR : ∀ k, (Rinv k).IsSymm)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ costFun Binv Rinv A xB y z.ofLp) x =
      WithLp.toLp 2 (costGrad Binv Rinv A xB y x.ofLp) :=
  (hasGradientAt_costFun Binv Rinv hB hR A xB y x).gradient

/-- The closed-form analysis state $x^A$ is a global minimizer of `costFun` over $\mathbb{R}^n$. -/
theorem isMinOn_costFun_analysisState {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    IsMinOn (costFun Binv Rinv A xB y) Set.univ (analysisState Binv Rinv A xB y) := by
  intro x _
  change costFun Binv Rinv A xB y (analysisState Binv Rinv A xB y) ≤
    costFun Binv Rinv A xB y x
  rw [costFun_sub_analysisState hB hR A xB y x]
  linarith [quadForm_nonneg (posDef_hessian hB hR A).posSemidef
    (x - analysisState Binv Rinv A xB y)]

/-- Strict global optimality: for every $x \neq x^A$, $J(x^A) < J(x)$. -/
theorem costFun_analysisState_lt {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ)
    {x : Fin n → ℝ} (hx : x ≠ analysisState Binv Rinv A xB y) :
    costFun Binv Rinv A xB y (analysisState Binv Rinv A xB y) <
      costFun Binv Rinv A xB y x := by
  rw [costFun_sub_analysisState hB hR A xB y x]
  have hne : x - analysisState Binv Rinv A xB y ≠ 0 := sub_ne_zero.mpr hx
  linarith [quadForm_pos (posDef_hessian hB hR A) hne]

/-- Every global minimizer of `costFun` equals the closed-form analysis state $x^A$. -/
theorem eq_analysisState_of_isMinOn_costFun {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ)
    {x : Fin n → ℝ} (hx : IsMinOn (costFun Binv Rinv A xB y) Set.univ x) :
    x = analysisState Binv Rinv A xB y := by
  by_contra hne
  have hlt := costFun_analysisState_lt hB hR A xB y hne
  have hle : costFun Binv Rinv A xB y x ≤
      costFun Binv Rinv A xB y (analysisState Binv Rinv A xB y) := hx (Set.mem_univ _)
  linarith

/-- Existence and uniqueness of the global minimizer of `costFun` when `Binv` is positive definite
and every `Rinv k` is positive semidefinite. -/
theorem existsUnique_isMinOn_costFun {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    ∃! x : Fin n → ℝ, IsMinOn (costFun Binv Rinv A xB y) Set.univ x :=
  ⟨analysisState Binv Rinv A xB y, isMinOn_costFun_analysisState hB hR A xB y,
    fun _ hx ↦ eq_analysisState_of_isMinOn_costFun hB hR A xB y hx⟩

/-- Covariance-matrix form of unique global minimization: for symmetric positive definite
background covariance $B$ and observation covariances $R_k$, `analysisState B⁻¹ (fun k ↦ (R k)⁻¹)`
is the unique global minimizer of `costFun B⁻¹ (fun k ↦ (R k)⁻¹)`. -/
theorem existsUnique_isMinOn_costFun_cov {B : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : B.PosDef) (hR : ∀ k, (R k).PosDef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    ∃! x : Fin n → ℝ, IsMinOn (costFun B⁻¹ (fun k ↦ (R k)⁻¹) A xB y) Set.univ x :=
  existsUnique_isMinOn_costFun hB.inv (fun k ↦ (hR k).inv.posSemidef) A xB y

/-- Existence and uniqueness of the global minimizer of `unweightedCostFun`. -/
theorem existsUnique_isMinOn_unweightedCostFun (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    ∃! x : Fin n → ℝ, IsMinOn (unweightedCostFun A xB y) Set.univ x :=
  existsUnique_isMinOn_costFun Matrix.PosDef.one (fun _ ↦ Matrix.PosDef.one.posSemidef) A xB y

/-- Continuity of the 4D-Var analysis map $y \mapsto L x^B + \sum_k K_k y_k$ as a function of the
window observations $y \in (\mathrm{Fin}\, W \to \mathrm{Fin}\, m \to \mathbb{R})$. -/
theorem continuous_analysisState (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (xB : Fin n → ℝ) :
    Continuous (fun y : Fin W → Fin m → ℝ ↦ analysisState Binv Rinv A xB y) := by
  simp only [analysisState_def]
  have hsum : Continuous (fun y : Fin W → Fin m → ℝ ↦
      ∑ k : Fin W, (obsGain Binv Rinv A k).mulVec (y k)) := by
    have hfun : (fun y : Fin W → Fin m → ℝ ↦
        ∑ k : Fin W, (obsGain Binv Rinv A k).mulVec (y k)) =
        ∑ k : Fin W, (fun y : Fin W → Fin m → ℝ ↦ (obsGain Binv Rinv A k).mulVec (y k)) := by
      funext y; simp [Finset.sum_apply]
    rw [hfun]
    refine Finset.sum_induction _ (fun f ↦ Continuous f) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      continuous_const fun k _ ↦ ?_
    exact (Matrix.mulVecLin (obsGain Binv Rinv A k)).continuous_of_finiteDimensional.comp
      (continuous_apply k)
  exact continuous_const.add hsum

/-- Joint continuity of the coupled 4D-Var analysis map $(x^B, y) \mapsto L x^B + \sum_k K_k y_k$
in both the background state and the window observations. -/
theorem continuous_analysisState_joint (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin W → Fin m → ℝ) ↦
      analysisState Binv Rinv A p.1 p.2) := by
  simp only [analysisState_def]
  have hsum : Continuous (fun p : (Fin n → ℝ) × (Fin W → Fin m → ℝ) ↦
      ∑ k : Fin W, (obsGain Binv Rinv A k).mulVec (p.2 k)) := by
    have hfun : (fun p : (Fin n → ℝ) × (Fin W → Fin m → ℝ) ↦
        ∑ k : Fin W, (obsGain Binv Rinv A k).mulVec (p.2 k)) =
        ∑ k : Fin W, (fun p : (Fin n → ℝ) × (Fin W → Fin m → ℝ) ↦
          (obsGain Binv Rinv A k).mulVec (p.2 k)) := by
      funext p; simp [Finset.sum_apply]
    rw [hfun]
    refine Finset.sum_induction _ (fun f ↦ Continuous f) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      continuous_const fun k _ ↦ ?_
    exact (Matrix.mulVecLin (obsGain Binv Rinv A k)).continuous_of_finiteDimensional.comp
      ((continuous_apply k).comp continuous_snd)
  exact ((Matrix.mulVecLin (backgroundGain Binv Rinv A)).continuous_of_finiteDimensional.comp
    continuous_fst).add hsum

end CostFunction

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete non-degenerate 2-state, 2-step 4D-Var witness verifying joint consistency of positive
definite background and observation covariances, interpolation operator $H$, forward evolution $M$,
and non-trivial closed-form global minimization ($x^A \neq x^B$). -/
theorem twoStateWitness :
    ∃ (Binv : Matrix (Fin 2) (Fin 2) ℝ) (Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (H : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (xB : Fin 2 → ℝ) (y : Fin 2 → Fin 2 → ℝ),
      Binv.PosDef ∧ (∀ k, (Rinv k).PosDef) ∧
        IsMinOn (costFun Binv Rinv (fun k ↦ obsComposition H M k.1) xB y) Set.univ
          (analysisState Binv Rinv (fun k ↦ obsComposition H M k.1) xB y) ∧
        analysisState Binv Rinv (fun k ↦ obsComposition H M k.1) xB y ≠ xB := by
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let H : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else (1 / 4 : ℝ)
  let M : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let xB : Fin 2 → ℝ := fun _ ↦ 0
  let y : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  refine ⟨Binv, Rinv, H, M, xB, y, Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one,
    isMinOn_costFun_analysisState Matrix.PosDef.one (fun _ ↦ Matrix.PosDef.one.posSemidef) _ xB y,
    ?_⟩
  intro heq
  have hgrad := (costGrad_eq_zero_iff Matrix.PosDef.one
    (fun _ ↦ Matrix.PosDef.one.posSemidef) (fun k ↦ obsComposition H M k.1) xB y xB).mpr heq.symm
  have h0 := congrFun hgrad 0
  have hmul0 : (Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4) *ᵥ
      (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := Matrix.mulVec_zero _
  simp only [costGrad_def, obsComposition_def, nwpPropagator, H, M, xB, y,
    Fin.sum_univ_two, Matrix.mul_one, Matrix.one_mulVec, sub_self, hmul0, sub_zero,
    Pi.zero_apply, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Fin.isValue] at h0
  have hval :
      ((Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4)ᵀ *ᵥ
        (fun _ : Fin 2 ↦ (1 : ℝ))) 0 = 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  linarith

end Witness

end Papers.arxiv_2304_03648
