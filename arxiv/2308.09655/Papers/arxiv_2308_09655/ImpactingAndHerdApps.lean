module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Coombes, Mustafa Sayli, Rüdiger
   Thul, Rachel Nicks, Mason A Porter, Yi Ming Lai, "Oscillatory Networks: Insights from
   Piecewise-Linear Modeling", arXiv:2308.09655v1, https://arxiv.org/abs/2308.09655v1, DOI:
   https://doi.org/10.1137/22m1534365. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PiecewiseLinear.MasterStability
public import PaperLib.Dynamics.PiecewiseLinear.Saltation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2308_09655.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Franklin-Bell Impacting Oscillator Networks and Coordination in Cow Herds

Lean 4 formalization under standard Lean axioms of Sections 6.8 and 6.9 of Stephen Coombes,
Mustafa Şayli, Rüdiger Thul, Rachel Nicks, Mason A. Porter, and Yi Ming Lai, *Oscillatory
networks: Insights from piecewise-linear modeling*, `arXiv:2308.09655`
(`SIAMRevMaintex-arxiv.tex`):
1. **Section 6.8**: Franklin-bell state-space ODE, weighted Laplacian rewriting, synchronization
   invariance, restitution reset derivative, exact saltation matrix $K(t)$ ($\det K = k^2$), MSF
   decoupling, ring symmetry for $N \ge 3$ (sharp at $N = 2$), real spectra, and orthogonal
   decoupling of the ring monodromy.
2. **Section 6.9**: Cow-herd three-state dynamics on $[\delta, 1]^2$, exact flow and power-law
   invariant, four-edge saltation matrices, closed-form $\mathcal{E} \to \mathcal{R} \to
   \mathcal{S} \to \mathcal{E}$ orbit and box bounds, $\kappa_{\mathrm{smooth}} = 0$, saltation
   determinant product $-\alpha_2 / \alpha_1$, characteristic polynomial $(X - 1)(X +
   \alpha_2 / \alpha_1)$, Floquet exponent $\kappa = T^{-1} \ln(\alpha_2 / \alpha_1)$, $N$-cow
   synchronous shift $(\alpha_2, \beta_2) \mapsto (\alpha_2 - \sigma, \beta_2 - \sigma)$,
   Kronecker decoupling of the $2N \times 2N$ herd monodromy, and critical coupling
   $\sigma_c = \alpha_2 - \alpha_1$.

## Main declarations
- **Section 6.8**: `franklinBellA`, `franklinBellForce`, `franklinBellField`, `franklinBellH`,
  `franklinBellDH`, `hasFDerivAt_franklinBellH`, `franklinBellNetworkRHS`,
  `franklinBell_laplacian_eq`, `franklinBellNetworkRHS_eq_laplacian`,
  `franklinBellNetworkRHS_sync`, `franklinBell_firstOrder_iff`,
  `erratum_franklinBell_secondOrder_sign`, `franklinBellReset`,
  `franklinBellDJ`, `hasFDerivAt_franklinBellReset`, `franklinBellSaltation`,
  `franklinBell_saltation_eq`, `franklinBell_saltation_field_eq`, `det_franklinBellSaltation`,
  `franklinBellMonodromy`, `franklinBellMonodromy_eq_msfMonodromy`,
  `franklinBell_network_monodromy_blockDiag`, `franklinBellRingAdj`,
  `franklinBellRingAdj_apply_finAdd`, `isSymm_franklinBellRingAdj`,
  `exists_franklinBellRingAdj_two_not_isSymm`, `franklinBellRingAdj_complex_eigval_im_eq_zero`,
  `outLaplacian_franklinBellRingAdj_complex_eigval_im_eq_zero`,
  `franklinBellRing_monodromy_orthogonal_decoupling`, `franklinBellRingAdjLiteral`,
  `erratum_franklinBell_ringconnectivity`, `franklinBellFig16Weights`,
  `isSymm_franklinBellRingAdj_fig16`.
- **Section 6.9**: `CowState`, `cowAlpha`, `cowBeta`, `cowMatrix`, `cowH1`, `cowH2`, `cowH3`,
  `cowH4`, `cowG1`, `cowG2`, `cowG3`, `cowG4`, `cowFlow`, `hasDerivAt_cowFlow`,
  `cowFlow_eq_exp_mulVec`, `cowFlow_powerLaw_invariant`, `cow_saltation_h1_h3_eq`,
  `cow_saltation_h2_h4_eq`, `cowW0`, `cowT1`, `cowV1`, `cowT2`, `cowV2`, `cowT3`, `cowPeriod`,
  `cow_ers_orbit_closing`, `cow_ers_v1_bound_of_le`, `cow_ers_box_bounds_iff`,
  `cow_ers_weak_box_bounds_iff`, `erratum_cow_ers_box_bounds_eq_corner`,
  `cow_ers_kappa_smooth_eq_zero`, `cowErsSaltationS2`,
  `cowErsSaltationS4`, `cowErsSaltationS1`, `cow_ers_saltation_det_prod`, `cowErsMonodromy`,
  `cow_ers_monodromy_floquet`, `cow_ers_floquet_eq`, `cow_ers_fig17_witness`, `cowChi`,
  `cowHerdRHS`, `cowEffectiveMatrix`, `cowEffectiveMatrix_eq_cowMatrix`, `cowHerdRHS_sync`,
  `cowHerdVariational`, `cowHerdMonodromy`, `cowHerdModeBlock`,
  `cowHerdMonodromy_conj_blockDiag`, `det_cowHerdMonodromy`,
  `cowHerdModeBlock_one_eq_cowErsMonodromy`, `cow_herd_sync_stabilization_iff`,
  `cow_fig17_sync_threshold_witness`.

## Source correspondence

`SIAMRevMaintex-arxiv.tex` (`\label{sec:strongly}`, lines
2004–2203): Section 6.8 (`\label{originalnetworkModelling}`, `\label{originalnetworkModelling1}`,
`\label{statespaceModellingnetwork}`, `\label{Af}`, `\label{graphlaplacian}`,
`\label{blockstabilitymatrix}`, `\label{ringconnectivity}`, `\label{Fig:Franklin Bell network}`)
and Section 6.9 (`\label{Fig:cow}`, `\label{bigGamma}`).

## Formalization notes

Three minor discrepancies in `arXiv:2308.09655` Sections 6.8–6.9 are documented with
counterexamples and repaired statements (see `README.md#formalization-notes`):
1. Lines 2013 and 2024: coupling sign between the second-order and first-order Franklin-bell
   equations (`franklinBell_firstOrder_iff` vs `erratum_franklinBell_secondOrder_sign`).
2. Line 2066 (`\label{ringconnectivity}`): wrap-around subscripts $\delta_{N-n+1, 1}$,
   $\delta_{1, N-m+1}$ instead of $\delta_{N-n+m, 1}$, $\delta_{1, N-m+n}$
   (`erratum_franklinBell_ringconnectivity`).
3. Lines 2148–2149: strict switching-point box bounds $\delta < v(T_1; \mathcal{E}) < 1$ require
   strict inequality $\beta_1^{-1} + \beta_2^{-1} < \alpha_1^{-1} + \alpha_2^{-1}$ when
   $\beta_1 < \alpha_2$ (`cow_ers_box_bounds_iff`), whereas equality in the weak condition
   $\alpha_1^{-1} + \alpha_2^{-1} \ge \beta_1^{-1} + \beta_2^{-1}$ (`cow_ers_weak_box_bounds_iff`)
   hits the corner $(v(T_1; \mathcal{E}), 1) = (\delta, 1)$
   (`erratum_cow_ers_box_bounds_eq_corner`).
-/

@[expose] public section
open scoped BigOperators Kronecker Matrix
namespace Papers.arxiv_2308_09655

/-! ### 1. Section 6.8: Franklin-Bell Impacting Oscillator Networks -/
section FranklinBell
/-- Linear drift matrix $A = \begin{bmatrix} 0 & 1 \\ -\gamma_2 & -\gamma_1 \end{bmatrix}$
(`\label{Af}`). -/
def franklinBellA (γ₁ γ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -γ₂ else -γ₁)
@[simp, grind =] theorem franklinBellA_apply (γ₁ γ₂ : ℝ) (i j : Fin 2) :
    franklinBellA γ₁ γ₂ i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -γ₂ else -γ₁) := rfl
/-- Electrostatic forcing vector $f_e(v) = [0, \mathrm{sgn}(v) f]^\top$ (`\label{Af}`). -/
noncomputable def franklinBellForce (f v : ℝ) : Fin 2 → ℝ :=
  ![0, (if 0 < v then 1 else if v < 0 then -1 else 0) * f]
/-- Positive-velocity regime $v > 0$ evaluation of `franklinBellForce`. -/
theorem franklinBellForce_of_pos {f v : ℝ} (hv : 0 < v) : franklinBellForce f v = ![0, f] := by
  simp [franklinBellForce, hv]
/-- Negative-velocity regime $v < 0$ evaluation of `franklinBellForce`. -/
theorem franklinBellForce_of_neg {f v : ℝ} (hv : v < 0) : franklinBellForce f v = ![0, -f] := by
  simp [franklinBellForce, not_lt.mpr hv.le, hv]
@[simp] theorem franklinBellForce_zero (f : ℝ) : franklinBellForce f 0 = 0 := by
  ext i; fin_cases i <;> simp [franklinBellForce]
/-- Uncoupled vector field $F(x) = A x + f_e(v)$ (`\label{statespaceModellingnetwork}`). -/
noncomputable def franklinBellField (γ₁ γ₂ f : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  franklinBellA γ₁ γ₂ *ᵥ x + franklinBellForce f (x 1)
/-- Position coupling output $\mathcal{H}(u, v) = [0, u]^\top$ (line 2041). -/
def franklinBellH (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![0, x 0]
@[simp, grind =] theorem franklinBellH_zero_apply (x : Fin 2 → ℝ) : franklinBellH x 0 = 0 := rfl
@[simp, grind =] theorem franklinBellH_one_apply (x : Fin 2 → ℝ) : franklinBellH x 1 = x 0 := rfl
/-- Coupling Jacobian $D\mathcal{H}$ (`\label{blockstabilitymatrix}`). -/
def franklinBellDH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 0 1
@[simp, grind =] theorem franklinBellDH_apply (i j : Fin 2) :
    franklinBellDH i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [franklinBellDH, Matrix.single]
/-- **Fréchet derivative of `franklinBellH`**: exact Jacobian `franklinBellDH`. -/
theorem hasFDerivAt_franklinBellH (x : Fin 2 → ℝ) :
    HasFDerivAt franklinBellH franklinBellDH.mulVecLin.toContinuousLinearMap x := by
  have heq : franklinBellH = ⇑franklinBellDH.mulVecLin.toContinuousLinearMap := by
    ext y i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  rw [heq]; exact franklinBellDH.mulVecLin.toContinuousLinearMap.hasFDerivAt
/-- First-order network vector field (`\label{statespaceModellingnetwork}`). -/
noncomputable def franklinBellNetworkRHS {N : ℕ} (γ₁ γ₂ f σ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Fin 2 → ℝ) (n : Fin N) : Fin 2 → ℝ :=
  franklinBellField γ₁ γ₂ f (x n) +
    σ • ∑ m : Fin N, W n m • (franklinBellH (x m) - franklinBellH (x n))
/-- **Graph Laplacian coupling identity** (`\label{graphlaplacian}`). -/
theorem franklinBell_laplacian_eq {N : ℕ} (σ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Fin 2 → ℝ) (n : Fin N) :
    σ • ∑ m : Fin N, W n m • (franklinBellH (x m) - franklinBellH (x n)) =
      -(σ • ∑ m : Fin N, W.outLaplacian n m • franklinBellH (x m)) := by
  have hsum : ∑ m : Fin N, W.outLaplacian n m • franklinBellH (x m) =
      -(∑ m : Fin N, W n m • (franklinBellH (x m) - franklinBellH (x n))) := by
    simp only [Matrix.outLaplacian_apply, Matrix.outWeight_def, sub_smul, Finset.sum_sub_distrib,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_smul,
      smul_sub]
    abel
  rw [hsum, smul_neg, neg_neg]
/-- **Laplacian state-space form** (`\label{graphlaplacian}`). -/
theorem franklinBellNetworkRHS_eq_laplacian {N : ℕ} (γ₁ γ₂ f σ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Fin 2 → ℝ) (n : Fin N) :
    franklinBellNetworkRHS γ₁ γ₂ f σ W x n = franklinBellField γ₁ γ₂ f (x n) -
      σ • ∑ m : Fin N, W.outLaplacian n m • franklinBellH (x m) := by
  rw [franklinBellNetworkRHS, franklinBell_laplacian_eq, sub_eq_add_neg]
/-- **Synchronous-manifold invariance** (line 2041): on $x_m = s$, the coupling sum vanishes. -/
theorem franklinBellNetworkRHS_sync {N : ℕ} (γ₁ γ₂ f σ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (s : Fin 2 → ℝ) (n : Fin N) :
    franklinBellNetworkRHS γ₁ γ₂ f σ W (fun _ ↦ s) n = franklinBellField γ₁ γ₂ f s := by
  simp [franklinBellNetworkRHS]
/-- **Equivalence of the 1st-order state-space system and 2nd-order impacting ODE**
(`\label{originalnetworkModelling}`, `\label{statespaceModellingnetwork}`). -/
theorem franklinBell_firstOrder_iff {N : ℕ} (γ₁ γ₂ f σ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    {u v : ℝ → Fin N → ℝ} {u' v' : Fin N → ℝ} {t : ℝ}
    (hu : ∀ n, HasDerivAt (fun τ ↦ u τ n) (u' n) t)
    (hv : ∀ n, HasDerivAt (fun τ ↦ v τ n) (v' n) t) :
    (∀ n : Fin N, HasDerivAt (fun τ ↦ ![u τ n, v τ n])
        (franklinBellNetworkRHS γ₁ γ₂ f σ W (fun m ↦ ![u t m, v t m]) n) t) ↔
      ∀ n : Fin N, u' n = v t n ∧
        v' n + γ₁ * u' n + γ₂ * u t n - σ * ∑ m : Fin N, W n m * (u t m - u t n) =
          (if 0 < u' n then 1 else if u' n < 0 then -1 else 0) * f := by
  have hpair : ∀ n : Fin N, HasDerivAt (fun τ ↦ ![u τ n, v τ n]) ![u' n, v' n] t := fun n ↦
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hu n; exact hv n]
  refine forall_congr' fun n ↦ ?_
  have hrhs0 : franklinBellNetworkRHS γ₁ γ₂ f σ W (fun m ↦ ![u t m, v t m]) n 0 = v t n := by
    simp only [franklinBellNetworkRHS, franklinBellField, franklinBellForce, franklinBellH,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, franklinBellA_apply, ↓reduceIte,
      one_ne_zero, Matrix.cons_val_one, smul_eq_mul, sub_self, mul_zero, Finset.sum_const_zero]
    ring
  have hrhs1 : franklinBellNetworkRHS γ₁ γ₂ f σ W (fun m ↦ ![u t m, v t m]) n 1 =
      -γ₂ * u t n - γ₁ * v t n + (if 0 < v t n then 1 else if v t n < 0 then -1 else 0) * f +
        σ * ∑ m : Fin N, W n m * (u t m - u t n) := by
    simp only [franklinBellNetworkRHS, franklinBellField, franklinBellForce, franklinBellH,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      franklinBellA_apply, ↓reduceIte, one_ne_zero, smul_eq_mul, neg_mul]
    congr 2
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ (hpair n).congr_deriv ?_⟩
  · have heq := (hpair n).unique h
    have h0 : u' n = v t n := by simpa [hrhs0] using congrFun heq 0
    have h1 : v' n = franklinBellNetworkRHS γ₁ γ₂ f σ W (fun m ↦ ![u t m, v t m]) n 1 := by
      simpa using congrFun heq 1
    rw [hrhs1, ← h0] at h1; exact ⟨h0, by linarith⟩
  · ext i; fin_cases i
    · simpa [hrhs0] using h0
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hrhs1, ← h0]; linarith
/-- **Coupling-sign discrepancy witness between lines 2013 and 2024**: the $C^2$ curve
$u(t) = [t + t^2 / 2, 1 + t - t^2]^\top$, $v(t) = [1 + t, 1 - 2t]^\top$ satisfies
$\dot{u}(t) = v(t)$ everywhere with $\dot{u}_n(0) = v_n(0) = 1 > 0$ (active forcing
$\mathrm{sgn}(\dot{u}_n) f = 1$) and solves the state-space system
`franklinBellNetworkRHS 1 1 1 1 W` at $t = 0$ for all $n \in \{0, 1\}$, yet fails the literal
coupling sign $+\sigma\sum_m w_{0m}(u_m - u_0)$ of `\label{originalnetworkModelling}`
($3 \neq 1$). -/
theorem erratum_franklinBell_secondOrder_sign :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let u : ℝ → Fin 2 → ℝ := fun τ ↦ ![τ + τ ^ 2 / 2, 1 + τ - τ ^ 2]
    let v : ℝ → Fin 2 → ℝ := fun τ ↦ ![1 + τ, 1 - 2 * τ]
    let v' : Fin 2 → ℝ := ![1, -2]
    (∀ τ : ℝ, ∀ n : Fin 2, HasDerivAt (fun s ↦ u s n) (v τ n) τ) ∧
    (∀ n : Fin 2, HasDerivAt (fun τ ↦ v τ n) (v' n) 0) ∧
    (∀ n : Fin 2, 0 < v 0 n) ∧
    (∀ n : Fin 2, HasDerivAt (fun τ ↦ ![u τ n, v τ n])
      (franklinBellNetworkRHS 1 1 1 1 W (fun m ↦ ![u 0 m, v 0 m]) n) 0) ∧
    v' 0 + 1 * v 0 0 + 1 * u 0 0 + 1 * ∑ m : Fin 2, W 0 m * (u 0 m - u 0 0) ≠
      (if 0 < v 0 0 then 1 else if v 0 0 < 0 then -1 else 0) * (1 : ℝ) := by
  intro W u v v'
  have hu : ∀ τ : ℝ, ∀ n : Fin 2, HasDerivAt (fun s ↦ u s n) (v τ n) τ := fun τ n ↦ by
    fin_cases n
    · dsimp only [Fin.zero_eta, u, v, Matrix.cons_val_zero]
      exact ((hasDerivAt_id τ).add ((hasDerivAt_pow 2 τ).div_const (2 : ℝ))).congr_deriv
        (by simp)
    · dsimp only [Fin.mk_one, u, v, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (((hasDerivAt_id τ).const_add (1 : ℝ)).sub (hasDerivAt_pow 2 τ)).congr_deriv
        (by simp)
  have hv : ∀ n : Fin 2, HasDerivAt (fun τ ↦ v τ n) (v' n) 0 := fun n ↦ by
    fin_cases n
    · dsimp only [Fin.zero_eta, v, v', Matrix.cons_val_zero]
      exact (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
    · dsimp only [Fin.mk_one, v, v', Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).const_sub (1 : ℝ)).congr_deriv
        (by ring)
  refine ⟨hu, hv, fun n ↦ by fin_cases n <;> norm_num [v],
    (franklinBell_firstOrder_iff 1 1 1 1 W (hu 0) hv).mpr fun n ↦ by
      (fin_cases n <;> simp [W, u, v, v', Fin.sum_univ_two]); norm_num, ?_⟩
  simp [W, u, v, v', Fin.sum_univ_two]
/-- Restitution impact reset $g(u, v) = [u, -k v]^\top$ (`\label{originalnetworkModelling1}`). -/
def franklinBellReset (k : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0, -k * x 1]
/-- Reset Jacobian $Dg = \mathrm{diag}(1, -k)$ of `franklinBellReset k`. -/
def franklinBellDJ (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -k]
/-- **Fréchet derivative of `franklinBellReset`**: exact Jacobian `franklinBellDJ k`. -/
theorem hasFDerivAt_franklinBellReset (k : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (franklinBellReset k) (franklinBellDJ k).mulVecLin.toContinuousLinearMap x := by
  have heq : franklinBellReset k = ⇑(franklinBellDJ k).mulVecLin.toContinuousLinearMap := by
    ext y i; fin_cases i <;> simp [franklinBellReset, franklinBellDJ, Matrix.mulVec_diagonal]
  rw [heq]; exact (franklinBellDJ k).mulVecLin.toContinuousLinearMap.hasFDerivAt
/-- Explicit Franklin-bell saltation operator $K(t)$ (line 2055). -/
noncomputable def franklinBellSaltation (k uDotMinus vDotMinus vDotPlus : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -k else 0)
    else (if j = 0 then (k * vDotMinus + vDotPlus) / uDotMinus else -k)
@[simp, grind =]
theorem franklinBellSaltation_apply (k uDotMinus vDotMinus vDotPlus : ℝ) (i j : Fin 2) :
    franklinBellSaltation k uDotMinus vDotMinus vDotPlus i j =
      if i = 0 then (if j = 0 then -k else 0)
      else (if j = 0 then (k * vDotMinus + vDotPlus) / uDotMinus else -k) := rfl
/-- **Exact Franklin-bell saltation matrix** (line 2055). -/
theorem franklinBell_saltation_eq (k : ℝ) {fMinus fPlus : Fin 2 → ℝ}
    (hf₀ : fMinus 0 ≠ 0) (hreset : fPlus 0 = -k * fMinus 0) :
    Dynamics.saltationMatrix (franklinBellDJ k) fMinus fPlus ![1, 0] =
      franklinBellSaltation k (fMinus 0) (fMinus 1) (fPlus 1) := by
  have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ fMinus = fMinus 0 := by rw [Matrix.vec2_dotProduct]; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [Dynamics.saltationMatrix_apply, franklinBellDJ, hdot, Fin.isValue,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Pi.sub_apply, Matrix.mulVec_diagonal,
      one_mul, mul_one, hreset, franklinBellSaltation_apply, ↓reduceIte]; field_simp [hf₀]; ring
  · simp [Dynamics.saltationMatrix_apply, franklinBellDJ, hdot]
  · simp only [Dynamics.saltationMatrix_apply, franklinBellDJ, hdot, Fin.isValue, ne_eq,
      one_ne_zero, not_false_eq_true, Matrix.diagonal_apply_ne, Pi.sub_apply,
      Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, zero_add,
      franklinBellSaltation_apply, ↓reduceIte]; ring
  · simp [Dynamics.saltationMatrix_apply, franklinBellDJ, hdot]
/-- **Trajectory specialization of `franklinBell_saltation_eq`** across `franklinBellReset k`. -/
theorem franklinBell_saltation_field_eq (γ₁ γ₂ f k : ℝ) {xMinus : Fin 2 → ℝ} (hv : xMinus 1 ≠ 0) :
    let fMinus := franklinBellField γ₁ γ₂ f xMinus
    let fPlus := franklinBellField γ₁ γ₂ f (franklinBellReset k xMinus)
    Dynamics.saltationMatrix (franklinBellDJ k) fMinus fPlus ![1, 0] =
      franklinBellSaltation k (fMinus 0) (fMinus 1) (fPlus 1) := by
  have hf₀ : franklinBellField γ₁ γ₂ f xMinus 0 = xMinus 1 := by
    simp [franklinBellField, franklinBellForce, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfPlus₀ : franklinBellField γ₁ γ₂ f (franklinBellReset k xMinus) 0 = -k * xMinus 1 := by
    simp [franklinBellField, franklinBellForce, franklinBellReset,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact franklinBell_saltation_eq k (hf₀ ▸ hv) (by rw [hfPlus₀, hf₀])
/-- **Determinant of the Franklin-bell saltation operator**: $\det K(t) = k^2$. -/
@[simp] theorem det_franklinBellSaltation (k uDotMinus vDotMinus vDotPlus : ℝ) :
    (franklinBellSaltation k uDotMinus vDotMinus vDotPlus).det = k ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, franklinBellSaltation_apply, ↓reduceIte, one_ne_zero]; ring
/-- Two-impact Master Stability monodromy matrix (`\label{blockstabilitymatrix}`, line 2062). -/
noncomputable def franklinBellMonodromy (γ₁ γ₂ Δ₁ Δ₂ η : ℝ)
    (K₁ K₂ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  K₂ * NormedSpace.exp (Δ₂ • (franklinBellA γ₁ γ₂ - η • franklinBellDH)) *
    (K₁ * NormedSpace.exp (Δ₁ • (franklinBellA γ₁ γ₂ - η • franklinBellDH)))
/-- `franklinBellMonodromy` agrees with the two-stage `Dynamics.msfMonodromy` specialization. -/
theorem franklinBellMonodromy_eq_msfMonodromy (γ₁ γ₂ Δ₁ Δ₂ η : ℝ)
    (K₁ K₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    franklinBellMonodromy γ₁ γ₂ Δ₁ Δ₂ η K₁ K₂ =
      Dynamics.msfMonodromy (fun _ : Fin 2 ↦ franklinBellA γ₁ γ₂) ![K₁, K₂]
        franklinBellDH ![Δ₁, Δ₂] η := by
  simp [Dynamics.msfMonodromy_def, franklinBellMonodromy]
/-- **Franklin-bell network MSF monodromy decoupling** (`\label{blockstabilitymatrix}`). -/
theorem franklinBell_network_monodromy_blockDiag {N : ℕ}
    {P Pinv L : Matrix (Fin N) (Fin N) ℝ} (hPinv : Pinv * P = 1) (hP : P * Pinv = 1)
    {lam : Fin N → ℝ} (hdiag : Pinv * L * P = Matrix.diagonal lam)
    (γ₁ γ₂ Δ₁ Δ₂ σ : ℝ) (K₁ K₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (List.ofFn fun i : Fin 2 ↦ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (![K₁, K₂] i)) *
          NormedSpace.exp ((![Δ₁, Δ₂] i) •
            ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ franklinBellA γ₁ γ₂ -
              σ • (L ⊗ₖ franklinBellDH)))).reverse.prod *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.blockDiagLeft (fun l ↦ franklinBellMonodromy γ₁ γ₂ Δ₁ Δ₂ (σ * lam l) K₁ K₂) := by
  rw [Dynamics.msf_monodromy_blockDiag hPinv hP hdiag
    (fun _ : Fin 2 ↦ franklinBellA γ₁ γ₂) ![K₁, K₂] franklinBellDH ![Δ₁, Δ₂] σ]
  congr 1; funext l
  exact (franklinBellMonodromy_eq_msfMonodromy γ₁ γ₂ Δ₁ Δ₂ (σ * lam l) K₁ K₂).symm
/-- Weighted $N$-node ring adjacency matrix (`\label{ringconnectivity}`). -/
def franklinBellRingAdj {N : ℕ} (c : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n m : Fin N ↦
    if (m : ℕ) = ((n : ℕ) + 1) % N then c n else if (n : ℕ) = ((m : ℕ) + 1) % N then c m else 0
@[simp, grind =] theorem franklinBellRingAdj_apply {N : ℕ} (c : Fin N → ℝ) (n m : Fin N) :
    franklinBellRingAdj c n m = if (m : ℕ) = ((n : ℕ) + 1) % N then c n
      else if (n : ℕ) = ((m : ℕ) + 1) % N then c m else 0 := rfl
private lemma fin_val_eq_succ_mod_iff {N : ℕ} [NeZero N] (n m : Fin N) :
    (m : ℕ) = ((n : ℕ) + 1) % N ↔ m = n + 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))) with h1 | h2
  · have hN1 : N = 1 := h1.symm; subst hN1; simp [Fin.eq_zero n, Fin.eq_zero m]
  · rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h2]
/-- Cyclic `Fin N` addition form of `franklinBellRingAdj` for `N ≠ 0`. -/
theorem franklinBellRingAdj_apply_finAdd {N : ℕ} [NeZero N] (c : Fin N → ℝ) (n m : Fin N) :
    franklinBellRingAdj c n m =
      if m = n + 1 then c n else if n = m + 1 then c m else 0 := by
  simp only [franklinBellRingAdj_apply, fin_val_eq_succ_mod_iff]
private lemma succ_mod_eq_ite {N a : ℕ} (ha : a < N) :
    (a + 1) % N = if a + 1 = N then 0 else a + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)
/-- **Symmetry of the weighted ring adjacency matrix** (line 2071) for every $N \ge 3$. -/
theorem isSymm_franklinBellRingAdj {N : ℕ} (hN : 3 ≤ N) (c : Fin N → ℝ) :
    (franklinBellRingAdj c).IsSymm := by
  ext n m; simp only [Matrix.transpose_apply, franklinBellRingAdj_apply]
  have hnotboth : ¬ ((m : ℕ) = ((n : ℕ) + 1) % N ∧ (n : ℕ) = ((m : ℕ) + 1) % N) := by
    rw [succ_mod_eq_ite n.isLt, succ_mod_eq_ite m.isLt]
    have hn := n.isLt; have hm := m.isLt; split_ifs <;> omega
  by_cases hmn : (m : ℕ) = ((n : ℕ) + 1) % N
  · rw [ite_eq_left hmn, ite_eq_right (fun h ↦ hnotboth ⟨hmn, h⟩), ite_eq_left hmn]
  · rw [ite_eq_right hmn]; by_cases hnm : (n : ℕ) = ((m : ℕ) + 1) % N
    · rw [ite_eq_left hnm, ite_eq_right hmn]
    · rw [ite_eq_right hnm, ite_eq_right hmn]
/-- **Sharpness of $N \ge 3$ in `isSymm_franklinBellRingAdj`**: asymmetric at $N = 2$. -/
theorem exists_franklinBellRingAdj_two_not_isSymm :
    ∃ c : Fin 2 → ℝ, ¬ (franklinBellRingAdj c).IsSymm := by
  refine ⟨![1, 2], fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h.eq 0) 1
  simp only [Matrix.transpose_apply, franklinBellRingAdj_apply, Fin.val_zero, Fin.val_one] at h01
  norm_num at h01
private lemma complex_eigval_im_eq_zero_of_isSymm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) {v : Fin N → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (heig : M.map Complex.ofReal *ᵥ v = μ • v) : μ.im = 0 := by
  let MC : Matrix (Fin N) (Fin N) ℂ := M.map Complex.ofReal
  let q : ℂ := ∑ i : Fin N, star (v i) * (MC *ᵥ v) i
  have hq_eig : q = μ * ↑(∑ i : Fin N, ‖v i‖ ^ 2) := by
    calc q = ∑ i : Fin N, star (v i) * (μ * v i) := Finset.sum_congr rfl fun i _ ↦ by
            have hi := congrFun heig i
            simp only [MC, Pi.smul_apply, smul_eq_mul] at hi ⊢; rw [hi]
      _ = μ * ∑ i : Fin N, ((‖v i‖ : ℂ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, mul_comm (star (v i)) μ, mul_assoc, Complex.star_def,
            Complex.conj_mul']
      _ = μ * ↑(∑ i : Fin N, ‖v i‖ ^ 2) := by simp [Complex.ofReal_sum]
  have hq_conj : star q = q := by
    simp only [q, MC, Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum, map_mul,
      Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : M j i = M i j := by simpa using congrFun (congrFun hM.eq i) j
    rw [hji, Complex.conj_conj]; ring
  have hq_im : q.im = 0 := by
    have him := congrArg Complex.im hq_conj; simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hpos : 0 < ∑ i : Fin N, ‖v i‖ ^ 2 := Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖v i‖)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  rw [hq_eig, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hq_im
  exact (mul_eq_zero.mp hq_im).resolve_right hpos.ne'
/-- **Reality of all weighted-ring adjacency eigenvalues** (line 2072). -/
theorem franklinBellRingAdj_complex_eigval_im_eq_zero {N : ℕ} (hN : 3 ≤ N) (c : Fin N → ℝ)
    {v : Fin N → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (heig : (franklinBellRingAdj c).map Complex.ofReal *ᵥ v = μ • v) : μ.im = 0 :=
  complex_eigval_im_eq_zero_of_isSymm (isSymm_franklinBellRingAdj hN c) hv heig
/-- **Reality of all weighted-ring Laplacian eigenvalues** (line 2072). -/
theorem outLaplacian_franklinBellRingAdj_complex_eigval_im_eq_zero {N : ℕ} (hN : 3 ≤ N)
    (c : Fin N → ℝ) {v : Fin N → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (heig : (franklinBellRingAdj c).outLaplacian.map Complex.ofReal *ᵥ v = μ • v) :
    μ.im = 0 :=
  complex_eigval_im_eq_zero_of_isSymm
    ((Matrix.isSymm_outLaplacian_iff _).mpr (isSymm_franklinBellRingAdj hN c)) hv heig
/-- **Unconditional real orthogonal MSF decoupling for Franklin-bell ring networks**
(`\label{blockstabilitymatrix}`, `\label{ringconnectivity}`, line 2072). -/
theorem franklinBellRing_monodromy_orthogonal_decoupling {N : ℕ} (hN : 3 ≤ N)
    (c : Fin N → ℝ) (γ₁ γ₂ Δ₁ Δ₂ σ : ℝ) (K₁ K₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    let L := (franklinBellRingAdj c).outLaplacian
    ∃ (P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
      Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧ Pᵀ * L * P = Matrix.diagonal lam ∧
      (Pᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          (List.ofFn fun i : Fin 2 ↦ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (![K₁, K₂] i)) *
            NormedSpace.exp ((![Δ₁, Δ₂] i) •
              ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ franklinBellA γ₁ γ₂ -
                σ • (L ⊗ₖ franklinBellDH)))).reverse.prod *
          (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Matrix.blockDiagLeft (fun l ↦ franklinBellMonodromy γ₁ γ₂ Δ₁ Δ₂ (σ * lam l) K₁ K₂) := by
  intro L
  have hSymm : L.IsSymm :=
    (Matrix.isSymm_outLaplacian_iff _).mpr (isSymm_franklinBellRingAdj hN c)
  have hHerm : L.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSymm.eq
  let U := hHerm.eigenvectorUnitary; let P : Matrix (Fin N) (Fin N) ℝ := U
  have hstar : star P = Pᵀ := rfl
  have hPtP : Pᵀ * P = 1 := by simp [P, ← hstar]
  have hPPt : P * Pᵀ = 1 := by simp [P, ← hstar]
  have hdiag : Pᵀ * L * P = Matrix.diagonal hHerm.eigenvalues := by
    simpa [P, ← hstar, Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc] using
      hHerm.conjStarAlgAut_star_eigenvectorUnitary
  exact ⟨P, hHerm.eigenvalues, hPtP, hPPt, hdiag,
    franklinBell_network_monodromy_blockDiag hPtP hPPt hdiag γ₁ γ₂ Δ₁ Δ₂ σ K₁ K₂⟩
/-- Literal weighted adjacency matrix from Eq. (`\label{ringconnectivity}`, line 2066) in 0-based
`Fin N` indexing ($1$-based $n, m \in \{1, \dots, N\}$ correspond to `n.val + 1`, `m.val + 1`). -/
def franklinBellRingAdjLiteral {N : ℕ} [NeZero N] (c : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n m : Fin N ↦
    c n * ((if (n : ℕ) + 1 = (m : ℕ) then 1 else 0) + (if N - (n : ℕ) = 1 then 1 else 0)) +
    (if (n : ℕ) = (m : ℕ) + 1 then c m else 0) +
    c ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) zero_lt_one⟩ *
      (if 1 = N - (m : ℕ) then 1 else 0)
/-- **Erratum witness for `\label{ringconnectivity}` (line 2066)**: for $N = 4$ and $c \equiv 1$,
the literal formula is symmetric but adds a full $N$-th row/column and diagonal self-loop
($w^{\mathrm{lit}}_{4,2} = 1 \ne 0$ and $w^{\mathrm{lit}}_{4,4} = 2 \ne 0$, vs. `0` in
`franklinBellRingAdj`). -/
theorem erratum_franklinBell_ringconnectivity :
    let c : Fin 4 → ℝ := fun _ ↦ 1
    (franklinBellRingAdjLiteral c).IsSymm ∧
    franklinBellRingAdjLiteral c 3 1 = 1 ∧
    franklinBellRingAdj c 3 1 = 0 ∧
    franklinBellRingAdjLiteral c 3 1 ≠ franklinBellRingAdj c 3 1 ∧
    franklinBellRingAdjLiteral c 3 3 = 2 ∧
    franklinBellRingAdj c 3 3 = 0 ∧
    franklinBellRingAdjLiteral c 3 3 ≠ 0 := by
  intro c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [franklinBellRingAdjLiteral, c]
  · simp [franklinBellRingAdjLiteral, c]
  · simp [franklinBellRingAdj]
  · simp [franklinBellRingAdjLiteral, franklinBellRingAdj, c]
  · simp [franklinBellRingAdjLiteral, c]; norm_num
  · simp [franklinBellRingAdj]
  · simp [franklinBellRingAdjLiteral, c]
/-- Concrete 15-node ring weight profile of Figure 16 (`\label{Fig:Franklin Bell network}`). -/
noncomputable def franklinBellFig16Weights (i : Fin 15) : ℝ :=
  if (i : ℕ) % 2 = 0 then 1 else if (i : ℕ) = 1 then -1 / 10 else 1 / 10
/-- **Figure 16 ring symmetry benchmark**: the 15-node ring and its Laplacian are symmetric. -/
theorem isSymm_franklinBellRingAdj_fig16 :
    (franklinBellRingAdj franklinBellFig16Weights).IsSymm ∧
    (franklinBellRingAdj franklinBellFig16Weights).outLaplacian.IsSymm := by
  have hsym := isSymm_franklinBellRingAdj (by omega : 3 ≤ 15) franklinBellFig16Weights
  exact ⟨hsym, (Matrix.isSymm_outLaplacian_iff _).mpr hsym⟩
end FranklinBell

/-! ### 2. Section 6.9: Coordination in Cow Herds (Sun–Bollt–Porter–Dawkins Model) -/
section CowSingle
/-- Finite enumeration of the three observable cow states. -/
instance instFintypeCowState : Fintype CowState where
  elems := {.eating, .lying, .standing}
  complete θ := by cases θ <;> simp
/-- Hunger rate coefficient $\alpha(\theta)$ (line 2110). -/
def cowAlpha (α₁ α₂ : ℝ) : CowState → ℝ | .eating => -α₂ | .lying => α₁ | .standing => α₁
@[simp, grind =] theorem cowAlpha_eating (α₁ α₂ : ℝ) : cowAlpha α₁ α₂ .eating = -α₂ := rfl
@[simp, grind =] theorem cowAlpha_lying (α₁ α₂ : ℝ) : cowAlpha α₁ α₂ .lying = α₁ := rfl
@[simp, grind =] theorem cowAlpha_standing (α₁ α₂ : ℝ) : cowAlpha α₁ α₂ .standing = α₁ := rfl
/-- Lying-desire rate coefficient $\beta(\theta)$ (line 2110). -/
def cowBeta (β₁ β₂ : ℝ) : CowState → ℝ | .eating => β₁ | .lying => -β₂ | .standing => β₁
@[simp, grind =] theorem cowBeta_eating (β₁ β₂ : ℝ) : cowBeta β₁ β₂ .eating = β₁ := rfl
@[simp, grind =] theorem cowBeta_lying (β₁ β₂ : ℝ) : cowBeta β₁ β₂ .lying = -β₂ := rfl
@[simp, grind =] theorem cowBeta_standing (β₁ β₂ : ℝ) : cowBeta β₁ β₂ .standing = β₁ := rfl
/-- Diagonal drift matrix $a(\theta) = \mathrm{diag}(\alpha(\theta), \beta(\theta))$
(line 2110). -/
def cowMatrix (α₁ α₂ β₁ β₂ : ℝ) (θ : CowState) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![cowAlpha α₁ α₂ θ, cowBeta β₁ β₂ θ]
@[simp, grind =] theorem cowMatrix_trace (α₁ α₂ β₁ β₂ : ℝ) (θ : CowState) :
    (cowMatrix α₁ α₂ β₁ β₂ θ).trace = cowAlpha α₁ α₂ θ + cowBeta β₁ β₂ θ := by
  simp [cowMatrix, Matrix.trace_diagonal, Fin.sum_univ_two]
/-- Right-edge switching indicator $h_1(v, w) = v - 1$ (line 2125). -/
def cowH1 (x : Fin 2 → ℝ) : ℝ := x 0 - 1
/-- Top-edge switching indicator $h_2(v, w) = w - 1$ (line 2125). -/
def cowH2 (x : Fin 2 → ℝ) : ℝ := x 1 - 1
/-- Left-edge switching indicator $h_3(v, w) = v - \delta$ (line 2125). -/
def cowH3 (δ : ℝ) (x : Fin 2 → ℝ) : ℝ := x 0 - δ
/-- Bottom-edge switching indicator $h_4(v, w) = w - \delta$ (line 2125). -/
def cowH4 (δ : ℝ) (x : Fin 2 → ℝ) : ℝ := x 1 - δ
@[simp, grind =] theorem cowH1_apply (x : Fin 2 → ℝ) : cowH1 x = x 0 - 1 := rfl
@[simp, grind =] theorem cowH2_apply (x : Fin 2 → ℝ) : cowH2 x = x 1 - 1 := rfl
@[simp, grind =] theorem cowH3_apply (δ : ℝ) (x : Fin 2 → ℝ) : cowH3 δ x = x 0 - δ := rfl
@[simp, grind =] theorem cowH4_apply (δ : ℝ) (x : Fin 2 → ℝ) : cowH4 δ x = x 1 - δ := rfl
/-- State-transition rule $g_1(\theta) = \mathcal{E}$ (line 2125). -/
def cowG1 (_ : CowState) : CowState := .eating
/-- State-transition rule $g_2(\theta) = \mathcal{R}$ (line 2125). -/
def cowG2 (_ : CowState) : CowState := .lying
/-- State-transition rule $g_3(\theta) = \mathcal{S}$ (line 2125). -/
def cowG3 (_ : CowState) : CowState := .standing
/-- State-transition rule $g_4(\theta) = \mathcal{S}$ (line 2125). -/
def cowG4 (_ : CowState) : CowState := .standing
@[simp] theorem cowG1_apply (θ : CowState) : cowG1 θ = .eating := rfl
@[simp] theorem cowG2_apply (θ : CowState) : cowG2 θ = .lying := rfl
@[simp] theorem cowG3_apply (θ : CowState) : cowG3 θ = .standing := rfl
@[simp] theorem cowG4_apply (θ : CowState) : cowG4 θ = .standing := rfl
/-- Closed-form trajectory $x(t; \theta) = (\mathrm{e}^{\alpha t} v_0, \mathrm{e}^{\beta t} w_0)$
(line 2141). -/
noncomputable def cowFlow (α₁ α₂ β₁ β₂ : ℝ) (θ : CowState) (t : ℝ) (x₀ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (cowAlpha α₁ α₂ θ * t) * x₀ 0, Real.exp (cowBeta β₁ β₂ θ * t) * x₀ 1]
@[simp] theorem cowFlow_zero (α₁ α₂ β₁ β₂ : ℝ) (θ : CowState) (x₀ : Fin 2 → ℝ) :
    cowFlow α₁ α₂ β₁ β₂ θ 0 x₀ = x₀ := by ext i; fin_cases i <;> simp [cowFlow]
/-- **ODE satisfaction of `cowFlow`**: $\dot{x}(t; \theta) = a(\theta) x(t; \theta)$. -/
theorem hasDerivAt_cowFlow (α₁ α₂ β₁ β₂ : ℝ) (θ : CowState) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ cowFlow α₁ α₂ β₁ β₂ θ s x₀)
      (cowMatrix α₁ α₂ β₁ β₂ θ *ᵥ cowFlow α₁ α₂ β₁ β₂ θ t x₀) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
  · simp only [Fin.zero_eta, cowFlow, Matrix.cons_val_zero, cowMatrix, Matrix.mulVec_diagonal]
    exact (((hasDerivAt_id t).const_mul (cowAlpha α₁ α₂ θ)).exp.mul_const (x₀ 0)).congr_deriv
      (by simp only [id_eq, mul_one]; ring)
  · simp only [Fin.mk_one, cowFlow, Matrix.cons_val_one, Matrix.cons_val_zero, cowMatrix,
      Matrix.mulVec_diagonal]
    exact (((hasDerivAt_id t).const_mul (cowBeta β₁ β₂ θ)).exp.mul_const (x₀ 1)).congr_deriv
      (by simp only [id_eq, mul_one]; ring)
/-- **Matrix-exponential representation of `cowFlow`**: equals $\mathrm{e}^{t a(\theta)} x_0$. -/
theorem cowFlow_eq_exp_mulVec (α₁ α₂ β₁ β₂ : ℝ) (θ : CowState) (t : ℝ) (x₀ : Fin 2 → ℝ) :
    cowFlow α₁ α₂ β₁ β₂ θ t x₀ = NormedSpace.exp (t • cowMatrix α₁ α₂ β₁ β₂ θ) *ᵥ x₀ := by
  rw [cowMatrix, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  ext i; fin_cases i <;>
    simp [cowFlow, Matrix.mulVec_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ, mul_comm]
/-- **Phase-plane power-law trajectory invariant** (line 2140). -/
theorem cowFlow_powerLaw_invariant (α₁ α₂ β₁ β₂ : ℝ) (θ : CowState) (t : ℝ)
    {x₀ : Fin 2 → ℝ} (hv₀ : 0 < x₀ 0) (hα : cowAlpha α₁ α₂ θ ≠ 0) :
    let x := cowFlow α₁ α₂ β₁ β₂ θ t x₀; let r := cowBeta β₁ β₂ θ / cowAlpha α₁ α₂ θ
    0 < x 0 ∧ x 1 = (x₀ 1 / (x₀ 0) ^ r) * (x 0) ^ r ∧
    x 1 * (x 0) ^ (-r) = x₀ 1 * (x₀ 0) ^ (-r) := by
  intro x r
  have hexp_pos : 0 < Real.exp (cowAlpha α₁ α₂ θ * t) := Real.exp_pos _
  have hx0_pos : 0 < x 0 := mul_pos hexp_pos hv₀
  have hrpow : (x 0) ^ r = Real.exp (cowBeta β₁ β₂ θ * t) * (x₀ 0) ^ r := by
    change (Real.exp (cowAlpha α₁ α₂ θ * t) * x₀ 0) ^ r = _
    rw [Real.mul_rpow hexp_pos.le hv₀.le, ← Real.exp_mul]; congr 1; dsimp [r]; field_simp [hα]
  have hpow_ne : (x₀ 0) ^ r ≠ 0 := (Real.rpow_pos_of_pos hv₀ r).ne'
  have hcurve : x 1 = (x₀ 1 / (x₀ 0) ^ r) * (x 0) ^ r := by
    rw [hrpow]; change Real.exp (cowBeta β₁ β₂ θ * t) * x₀ 1 = _; field_simp [hpow_ne]
  refine ⟨hx0_pos, hcurve, ?_⟩
  rw [Real.rpow_neg hx0_pos.le, Real.rpow_neg hv₀.le, hcurve]
  have hxpow_ne : (x 0) ^ r ≠ 0 := (Real.rpow_pos_of_pos hx0_pos r).ne'
  field_simp [hpow_ne, hxpow_ne]
/-- **Saltation matrices $S_1, S_3$ at the vertical box edges $h_1, h_3$** (line 2130). -/
theorem cow_saltation_h1_h3_eq {fMinus : Fin 2 → ℝ} (fPlus : Fin 2 → ℝ) (hf₀ : fMinus 0 ≠ 0) :
    Dynamics.saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus ![1, 0] =
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then fPlus 0 / fMinus 0 else 0)
        else (if j = 0 then (fPlus 1 - fMinus 1) / fMinus 0 else 1)) ∧
    (Dynamics.saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus ![1, 0]).det =
      fPlus 0 / fMinus 0 := by
  have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ fMinus = fMinus 0 := by rw [Matrix.vec2_dotProduct]; simp
  have hdot' : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ fPlus = fPlus 0 := by rw [Matrix.vec2_dotProduct]; simp
  refine ⟨?_, by rw [Dynamics.det_saltationMatrix_one fPlus (hdot ▸ hf₀), hdot, hdot']⟩
  rw [Dynamics.saltationMatrix_finTwo_fst fPlus hf₀]; ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- **Saltation matrices $S_2, S_4$ at the horizontal box edges $h_2, h_4$** (line 2134). -/
theorem cow_saltation_h2_h4_eq {fMinus : Fin 2 → ℝ} (fPlus : Fin 2 → ℝ) (hf₁ : fMinus 1 ≠ 0) :
    Dynamics.saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus ![0, 1] =
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else (fPlus 0 - fMinus 0) / fMinus 1)
        else (if j = 0 then 0 else fPlus 1 / fMinus 1)) ∧
    (Dynamics.saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus ![0, 1]).det =
      fPlus 1 / fMinus 1 := by
  have hdot : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ fMinus = fMinus 1 := by rw [Matrix.vec2_dotProduct]; simp
  have hdot' : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ fPlus = fPlus 1 := by rw [Matrix.vec2_dotProduct]; simp
  refine ⟨?_, by rw [Dynamics.det_saltationMatrix_one fPlus (hdot ▸ hf₁), hdot, hdot']⟩
  rw [Dynamics.saltationMatrix_finTwo_snd fPlus hf₁]; ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Initial lying-desire coordinate $w(0; \mathcal{E})$ (line 2146). -/
noncomputable def cowW0 (δ α₁ α₂ β₁ β₂ : ℝ) : ℝ := δ ^ ((1 + β₁ / β₂) / (1 + α₂ / α₁))
/-- First segment flight time $T_1 = -\beta_1^{-1} \ln w_0$ from $(1, w_0)$ to $w = 1$. -/
noncomputable def cowT1 (δ α₁ α₂ β₁ β₂ : ℝ) : ℝ := -β₁⁻¹ * Real.log (cowW0 δ α₁ α₂ β₁ β₂)
/-- Hunger coordinate $v(T_1; \mathcal{E}) = \mathrm{e}^{-\alpha_2 T_1}$. -/
noncomputable def cowV1 (δ α₁ α₂ β₁ β₂ : ℝ) : ℝ := Real.exp (-α₂ * cowT1 δ α₁ α₂ β₁ β₂)
/-- Second segment flight time $T_2 = -\beta_2^{-1} \ln \delta$ from $w = 1$ to $w = \delta$. -/
noncomputable def cowT2 (δ β₂ : ℝ) : ℝ := -β₂⁻¹ * Real.log δ
/-- Hunger coordinate $v(T_2; \mathcal{R}) = \mathrm{e}^{\alpha_1 T_2} v(T_1; \mathcal{E})$. -/
noncomputable def cowV2 (δ α₁ α₂ β₁ β₂ : ℝ) : ℝ :=
  Real.exp (α₁ * cowT2 δ β₂) * cowV1 δ α₁ α₂ β₁ β₂
/-- Third segment flight time $T_3 = -\alpha_1^{-1} \ln v(T_2; \mathcal{R})$ back to $v = 1$. -/
noncomputable def cowT3 (δ α₁ α₂ β₁ β₂ : ℝ) : ℝ := -α₁⁻¹ * Real.log (cowV2 δ α₁ α₂ β₁ β₂)
/-- Total period $T = T_1 + T_2 + T_3$ of the $\mathcal{E} \to \mathcal{R} \to \mathcal{S} \to
\mathcal{E}$ orbit. -/
noncomputable def cowPeriod (δ α₁ α₂ β₁ β₂ : ℝ) : ℝ :=
  cowT1 δ α₁ α₂ β₁ β₂ + cowT2 δ β₂ + cowT3 δ α₁ α₂ β₁ β₂
lemma log_cowW0_eq {δ : ℝ} (hδ : 0 < δ) (α₁ α₂ β₁ β₂ : ℝ) :
    Real.log (cowW0 δ α₁ α₂ β₁ β₂) = ((1 + β₁ / β₂) / (1 + α₂ / α₁)) * Real.log δ := by
  rw [cowW0, Real.log_rpow hδ, mul_comm]
lemma log_cowV1_eq {δ α₁ α₂ β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) :
    Real.log (cowV1 δ α₁ α₂ β₁ β₂) = (α₂ / β₁) * Real.log (cowW0 δ α₁ α₂ β₁ β₂) := by
  rw [cowV1, Real.log_exp, cowT1]; field_simp [hβ₁]
lemma log_cowV2_eq {δ α₁ α₂ β₁ β₂ : ℝ} (hδ : 0 < δ) (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hβ₂ : β₂ ≠ 0) (h1 : 1 + α₂ / α₁ ≠ 0) :
    Real.log (cowV2 δ α₁ α₂ β₁ β₂) =
      ((α₂ / β₁ - α₁ / β₂) / (1 + α₂ / α₁)) * Real.log δ := by
  have hv₁ : cowV1 δ α₁ α₂ β₁ β₂ ≠ 0 := (Real.exp_pos _).ne'
  rw [cowV2, Real.log_mul (Real.exp_pos _).ne' hv₁, Real.log_exp, log_cowV1_eq hβ₁,
    log_cowW0_eq hδ, cowT2]
  have h1eq : 1 + α₂ / α₁ = (α₁ + α₂) / α₁ := by field_simp [hα₁]
  have hsum : α₁ + α₂ ≠ 0 := fun h ↦ h1 (by rw [h1eq, h, zero_div])
  rw [h1eq]; field_simp [hα₁, hβ₁, hβ₂, hsum]; ring
/-- Closed-form logarithmic balance $\beta_1(T_1 + T_3) = \beta_2 T_2$ and
$\alpha_1(T_2 + T_3) = \alpha_2 T_1$. -/
theorem cow_ers_vw_balance {δ α₁ α₂ β₁ β₂ : ℝ} (hδ : 0 < δ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    β₁ * (cowT1 δ α₁ α₂ β₁ β₂ + cowT3 δ α₁ α₂ β₁ β₂) = β₂ * cowT2 δ β₂ ∧
    α₁ * (cowT2 δ β₂ + cowT3 δ α₁ α₂ β₁ β₂) = α₂ * cowT1 δ α₁ α₂ β₁ β₂ := by
  have hp : 1 + α₂ / α₁ ≠ 0 := (add_pos zero_lt_one (div_pos hα₂ hα₁)).ne'
  rw [cowT1, cowT2, cowT3, log_cowV2_eq hδ hα₁.ne' hβ₁.ne' hβ₂.ne' hp, log_cowW0_eq hδ]
  constructor <;> · field_simp [hα₁.ne', hα₂.ne', hβ₁.ne', hβ₂.ne', hp]; ring
private lemma cowPeriod_eq {δ α₁ α₂ β₁ β₂ : ℝ} (hδ : 0 < δ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    cowPeriod δ α₁ α₂ β₁ β₂ = -(β₁⁻¹ + β₂⁻¹) * Real.log δ := by
  have ⟨hbal1, hbal2⟩ := cow_ers_vw_balance hδ hα₁ hα₂ hβ₁ hβ₂
  have hp : 1 + α₂ / α₁ ≠ 0 := (add_pos zero_lt_one (div_pos hα₂ hα₁)).ne'
  have h1 : cowPeriod δ α₁ α₂ β₁ β₂ = (1 + α₂ / α₁) * cowT1 δ α₁ α₂ β₁ β₂ := by
    have h23 : cowT2 δ β₂ + cowT3 δ α₁ α₂ β₁ β₂ = (α₂ / α₁) * cowT1 δ α₁ α₂ β₁ β₂ := by
      field_simp [hα₁.ne']; linarith [hbal2]
    rw [cowPeriod, add_assoc, h23]; ring
  rw [h1, cowT1, log_cowW0_eq hδ]; field_simp [hβ₁.ne', hβ₂.ne', hp]
private lemma cowPeriod_pos {δ α₁ α₂ β₁ β₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    0 < cowPeriod δ α₁ α₂ β₁ β₂ := by
  rw [cowPeriod_eq hδ0 hα₁ hα₂ hβ₁ hβ₂]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (add_pos (inv_pos.mpr hβ₁) (inv_pos.mpr hβ₂)))
    (Real.log_neg hδ0 hδ1)
/-- **Closed-form closing of the $\mathcal{E} \to \mathcal{R} \to \mathcal{S} \to \mathcal{E}$
periodic orbit** (lines 2143–2147). -/
theorem cow_ers_orbit_closing {δ α₁ α₂ β₁ β₂ : ℝ} (hδ0 : 0 < δ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    let w₀ := cowW0 δ α₁ α₂ β₁ β₂
    let x₁ := cowFlow α₁ α₂ β₁ β₂ .eating (cowT1 δ α₁ α₂ β₁ β₂) ![1, w₀]
    let x₂ := cowFlow α₁ α₂ β₁ β₂ .lying (cowT2 δ β₂) x₁
    let x₃ := cowFlow α₁ α₂ β₁ β₂ .standing (cowT3 δ α₁ α₂ β₁ β₂) x₂
    x₁ = ![cowV1 δ α₁ α₂ β₁ β₂, 1] ∧ cowH2 x₁ = 0 ∧
    x₂ = ![cowV2 δ α₁ α₂ β₁ β₂, δ] ∧ cowH4 δ x₂ = 0 ∧
    x₃ = ![1, w₀] ∧ cowH1 x₃ = 0 := by
  intro w₀ x₁ x₂ x₃
  have hw₀ : 0 < w₀ := Real.rpow_pos_of_pos hδ0 _
  have hv₂ : 0 < cowV2 δ α₁ α₂ β₁ β₂ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hx₁ : x₁ = ![cowV1 δ α₁ α₂ β₁ β₂, 1] := by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, x₁, cowFlow, cowAlpha_eating,
      cowBeta_eating, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, cowV1]
    rw [show β₁ * cowT1 δ α₁ α₂ β₁ β₂ = -Real.log w₀ by
      dsimp [w₀]; rw [cowT1]; field_simp [hβ₁.ne'], Real.exp_neg, Real.exp_log hw₀,
      inv_mul_cancel₀ hw₀.ne']
  have hx₂ : x₂ = ![cowV2 δ α₁ α₂ β₁ β₂, δ] := by
    rw [show x₂ = cowFlow α₁ α₂ β₁ β₂ .lying (cowT2 δ β₂) ![cowV1 δ α₁ α₂ β₁ β₂, 1] by
      rw [← hx₁]]
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, cowFlow, cowAlpha_lying,
      cowBeta_lying, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, cowV2]
    rw [show -β₂ * cowT2 δ β₂ = Real.log δ by rw [cowT2]; field_simp [hβ₂.ne'], Real.exp_log hδ0]
  have hx₃ : x₃ = ![1, w₀] := by
    have ⟨hbal1, _⟩ := cow_ers_vw_balance hδ0 hα₁ hα₂ hβ₁ hβ₂
    rw [show x₃ = cowFlow α₁ α₂ β₁ β₂ .standing (cowT3 δ α₁ α₂ β₁ β₂)
      ![cowV2 δ α₁ α₂ β₁ β₂, δ] by rw [← hx₂]]
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, cowFlow, cowAlpha_standing,
      cowBeta_standing, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [show α₁ * cowT3 δ α₁ α₂ β₁ β₂ = -Real.log (cowV2 δ α₁ α₂ β₁ β₂) by
        rw [cowT3]; field_simp [hα₁.ne'], Real.exp_neg, Real.exp_log hv₂, inv_mul_cancel₀ hv₂.ne']
    · have hexp : β₁ * cowT3 δ α₁ α₂ β₁ β₂ = Real.log w₀ - Real.log δ := by
        have h2 : β₂ * cowT2 δ β₂ = -Real.log δ := by rw [cowT2]; field_simp [hβ₂.ne']
        have h1 : β₁ * cowT1 δ α₁ α₂ β₁ β₂ = -Real.log w₀ := by
          dsimp [w₀]; rw [cowT1]; field_simp [hβ₁.ne']
        linarith
      rw [hexp, Real.exp_sub, Real.exp_log hw₀, Real.exp_log hδ0, div_mul_cancel₀ _ hδ0.ne']
  refine ⟨hx₁, by simp [hx₁, cowH2], hx₂, by simp [hx₂, cowH4], hx₃, by simp [hx₃, cowH1]⟩
/-- When $\alpha_2 \le \beta_1$ and $(\alpha_2/\alpha_1)(\beta_2/\beta_1) > 1$, the lower bound
$\delta < v(T_1; \mathcal{E})$ holds automatically (lines 2148–2149). -/
theorem cow_ers_v1_bound_of_le {α₁ α₂ β₁ β₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hle : α₂ ≤ β₁) (hprod : 1 < (α₂ / α₁) * (β₂ / β₁)) :
    β₁⁻¹ + β₂⁻¹ < α₁⁻¹ + α₂⁻¹ := by
  have h1 : β₁ / β₂ < α₂ / α₁ := by
    rw [div_mul_div_comm, one_lt_div (mul_pos hα₁ hβ₁)] at hprod
    exact (div_lt_div_iff₀ hβ₂ hα₁).mpr (by linarith)
  have h2 : α₂ / α₁ ≤ β₁ / α₁ := div_le_div_of_nonneg_right hle hα₁.le
  have h3 : β₁ / β₂ < β₁ / α₁ := h1.trans_le h2
  have h4 : β₂⁻¹ < α₁⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv] at h3; exact lt_of_mul_lt_mul_left h3 hβ₁.le
  exact (add_lt_add_of_le_of_lt (inv_anti₀ hα₂ hle) h4).trans_eq (add_comm _ _)
/-- Shared upper/lower bounds $\delta < w_0 < 1$, $v_1 < 1$, and $v_2 < 1$ hold iff
$(\alpha_2/\alpha_1)(\beta_2/\beta_1) > 1$. -/
theorem cow_ers_shared_bounds {δ α₁ α₂ β₁ β₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (δ < cowW0 δ α₁ α₂ β₁ β₂ ∧ cowW0 δ α₁ α₂ β₁ β₂ < 1 ∧
      cowV1 δ α₁ α₂ β₁ β₂ < 1 ∧ cowV2 δ α₁ α₂ β₁ β₂ < 1) ↔
      1 < (α₂ / α₁) * (β₂ / β₁) := by
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hw₀ : 0 < cowW0 δ α₁ α₂ β₁ β₂ := Real.rpow_pos_of_pos hδ0 _
  have hv₁ : 0 < cowV1 δ α₁ α₂ β₁ β₂ := Real.exp_pos _
  have hv₂ : 0 < cowV2 δ α₁ α₂ β₁ β₂ := mul_pos (Real.exp_pos _) hv₁
  have hp : 0 < 1 + α₂ / α₁ := add_pos zero_lt_one (div_pos hα₂ hα₁)
  have hq : 0 < 1 + β₁ / β₂ := add_pos zero_lt_one (div_pos hβ₁ hβ₂)
  have heq : Real.log (cowV1 δ α₁ α₂ β₁ β₂) =
      (α₂ / β₁) * ((1 + β₁ / β₂) / (1 + α₂ / α₁)) * Real.log δ := by
    rw [log_cowV1_eq hβ₁.ne', log_cowW0_eq hδ0]; ring
  have hw₀1 : cowW0 δ α₁ α₂ β₁ β₂ < 1 := by
    rw [← Real.log_neg_iff hw₀, log_cowW0_eq hδ0]
    exact mul_neg_of_pos_of_neg (div_pos hq hp) hlogδ
  have hv₁1 : cowV1 δ α₁ α₂ β₁ β₂ < 1 := by
    rw [← Real.log_neg_iff hv₁, heq]
    exact mul_neg_of_pos_of_neg (mul_pos (div_pos hα₂ hβ₁) (div_pos hq hp)) hlogδ
  have hdw : δ < cowW0 δ α₁ α₂ β₁ β₂ ↔ 1 < (α₂ / α₁) * (β₂ / β₁) := by
    rw [← Real.log_lt_log_iff hδ0 hw₀, log_cowW0_eq hδ0]
    have hl : Real.log δ < ((1 + β₁ / β₂) / (1 + α₂ / α₁)) * Real.log δ ↔
        (1 + β₁ / β₂) / (1 + α₂ / α₁) < 1 := by
      constructor <;> intro h
      · nlinarith
      · nlinarith
    rw [hl, div_lt_one hp, add_lt_add_iff_left, div_lt_iff₀ hβ₂,
      show α₂ / α₁ * β₂ = β₁ * ((α₂ / α₁) * (β₂ / β₁)) by field_simp [hβ₁.ne']]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hv₂1 : cowV2 δ α₁ α₂ β₁ β₂ < 1 ↔ 1 < (α₂ / α₁) * (β₂ / β₁) := by
    rw [← Real.log_neg_iff hv₂, log_cowV2_eq hδ0 hα₁.ne' hβ₁.ne' hβ₂.ne' hp.ne']
    constructor
    · intro h
      have hpos : 0 < (α₂ / β₁ - α₁ / β₂) / (1 + α₂ / α₁) := by nlinarith
      have hsub : 0 < α₂ / β₁ - α₁ / β₂ := (div_pos_iff_of_pos_right hp).mp hpos
      have hlt : α₁ / β₂ < α₂ / β₁ := sub_pos.mp hsub
      have hprod : β₁ * α₁ < α₂ * β₂ := by
        rw [div_lt_div_iff₀ hβ₂ hβ₁] at hlt; linarith
      rw [div_mul_div_comm, one_lt_div (mul_pos hα₁ hβ₁)]; linarith
    · intro h
      rw [div_mul_div_comm, one_lt_div (mul_pos hα₁ hβ₁)] at h
      have hlt : α₁ / β₂ < α₂ / β₁ := by rw [div_lt_div_iff₀ hβ₂ hβ₁]; linarith
      exact mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr hlt) hp) hlogδ
  refine ⟨fun ⟨h, _⟩ ↦ hdw.mp h, fun h ↦ ⟨hdw.mpr h, hw₀1, hv₁1, hv₂1.mpr h⟩⟩
private lemma log_cowV1_ratio {δ α₁ α₂ β₁ β₂ : ℝ} (hδ0 : 0 < δ) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Real.log (cowV1 δ α₁ α₂ β₁ β₂) = ((β₁⁻¹ + β₂⁻¹) / (α₁⁻¹ + α₂⁻¹)) * Real.log δ := by
  rw [log_cowV1_eq hβ₁.ne', log_cowW0_eq hδ0]
  have hp : 1 + α₂ / α₁ ≠ 0 := (add_pos zero_lt_one (div_pos hα₂ hα₁)).ne'
  have hq : α₁⁻¹ + α₂⁻¹ ≠ 0 := (add_pos (inv_pos.mpr hα₁) (inv_pos.mpr hα₂)).ne'
  rw [← mul_assoc]; congr 1
  field_simp [hα₁.ne', hα₂.ne', hβ₁.ne', hβ₂.ne', hp, hq]; ring
/-- Exact criterion for $\delta < v(T_1; \mathcal{E})$:
$\beta_1^{-1} + \beta_2^{-1} < \alpha_1^{-1} + \alpha_2^{-1}$. -/
theorem cow_ers_v1_lt_iff {δ α₁ α₂ β₁ β₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    δ < cowV1 δ α₁ α₂ β₁ β₂ ↔ β₁⁻¹ + β₂⁻¹ < α₁⁻¹ + α₂⁻¹ := by
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hv₁ : 0 < cowV1 δ α₁ α₂ β₁ β₂ := Real.exp_pos _
  have ha : 0 < α₁⁻¹ + α₂⁻¹ := add_pos (inv_pos.mpr hα₁) (inv_pos.mpr hα₂)
  rw [← Real.log_lt_log_iff hδ0 hv₁, log_cowV1_ratio hδ0 hα₁ hα₂ hβ₁ hβ₂]
  rw [show Real.log δ < ((β₁⁻¹ + β₂⁻¹) / (α₁⁻¹ + α₂⁻¹)) * Real.log δ ↔
      (β₁⁻¹ + β₂⁻¹) / (α₁⁻¹ + α₂⁻¹) < 1 from ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    div_lt_one ha]
private lemma cowV1_lt_cowV2 {δ α₁ α₂ β₁ β₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα₁ : 0 < α₁) (hβ₂ : 0 < β₂) :
    cowV1 δ α₁ α₂ β₁ β₂ < cowV2 δ α₁ α₂ β₁ β₂ := by
  have hT2 : 0 < cowT2 δ β₂ :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hβ₂)) (Real.log_neg hδ0 hδ1)
  rw [cowV2]
  exact lt_mul_of_one_lt_left (Real.exp_pos _) (Real.one_lt_exp_iff.mpr (mul_pos hα₁ hT2))
/-- **Exact strict box-containment criterion** for the
$\mathcal{E} \to \mathcal{R} \to \mathcal{S} \to \mathcal{E}$ switching points
(lines 2148–2149). -/
theorem cow_ers_box_bounds_iff {δ α₁ α₂ β₁ β₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    ((δ < cowW0 δ α₁ α₂ β₁ β₂ ∧ cowW0 δ α₁ α₂ β₁ β₂ < 1) ∧
     (δ < cowV1 δ α₁ α₂ β₁ β₂ ∧ cowV1 δ α₁ α₂ β₁ β₂ < 1) ∧
     (δ < cowV2 δ α₁ α₂ β₁ β₂ ∧ cowV2 δ α₁ α₂ β₁ β₂ < 1)) ↔
      1 < (α₂ / α₁) * (β₂ / β₁) ∧ (β₁ < α₂ → β₁⁻¹ + β₂⁻¹ < α₁⁻¹ + α₂⁻¹) := by
  have hsh := cow_ers_shared_bounds hδ0 hδ1 hα₁ hα₂ hβ₁ hβ₂
  have hv1 := cow_ers_v1_lt_iff hδ0 hδ1 hα₁ hα₂ hβ₁ hβ₂
  have hv12 := cowV1_lt_cowV2 (α₂ := α₂) (β₁ := β₁) hδ0 hδ1 hα₁ hβ₂
  refine ⟨fun ⟨⟨hwl, hwu⟩, ⟨hv1l, hv1u⟩, ⟨_, hv2u⟩⟩ ↦ ⟨hsh.mp ⟨hwl, hwu, hv1u, hv2u⟩,
    fun _ ↦ hv1.mp hv1l⟩, fun ⟨hprod, hcond⟩ ↦ ?_⟩
  obtain ⟨hwl, hwu, hv1u, hv2u⟩ := hsh.mpr hprod
  have hv1l : δ < cowV1 δ α₁ α₂ β₁ β₂ := by
    by_cases h : β₁ < α₂
    · exact hv1.mpr (hcond h)
    · exact hv1.mpr (cow_ers_v1_bound_of_le hα₁ hα₂ hβ₁ hβ₂ (not_lt.mp h) hprod)
  exact ⟨⟨hwl, hwu⟩, ⟨hv1l, hv1u⟩, ⟨hv1l.trans hv12, hv2u⟩⟩
/-- **Weak box-containment criterion** matching the $\ge$ boundary in line 2149. -/
theorem cow_ers_weak_box_bounds_iff {δ α₁ α₂ β₁ β₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    ((δ < cowW0 δ α₁ α₂ β₁ β₂ ∧ cowW0 δ α₁ α₂ β₁ β₂ < 1) ∧
     (δ ≤ cowV1 δ α₁ α₂ β₁ β₂ ∧ cowV1 δ α₁ α₂ β₁ β₂ < 1) ∧
     (δ < cowV2 δ α₁ α₂ β₁ β₂ ∧ cowV2 δ α₁ α₂ β₁ β₂ < 1)) ↔
      1 < (α₂ / α₁) * (β₂ / β₁) ∧ (β₁ < α₂ → β₁⁻¹ + β₂⁻¹ ≤ α₁⁻¹ + α₂⁻¹) := by
  have hsh := cow_ers_shared_bounds hδ0 hδ1 hα₁ hα₂ hβ₁ hβ₂
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hv₁ : 0 < cowV1 δ α₁ α₂ β₁ β₂ := Real.exp_pos _
  have ha : 0 < α₁⁻¹ + α₂⁻¹ := add_pos (inv_pos.mpr hα₁) (inv_pos.mpr hα₂)
  have hle_iff : δ ≤ cowV1 δ α₁ α₂ β₁ β₂ ↔ β₁⁻¹ + β₂⁻¹ ≤ α₁⁻¹ + α₂⁻¹ := by
    rw [← Real.log_le_log_iff hδ0 hv₁, log_cowV1_ratio hδ0 hα₁ hα₂ hβ₁ hβ₂]
    rw [show Real.log δ ≤ ((β₁⁻¹ + β₂⁻¹) / (α₁⁻¹ + α₂⁻¹)) * Real.log δ ↔
        (β₁⁻¹ + β₂⁻¹) / (α₁⁻¹ + α₂⁻¹) ≤ 1 from ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
      div_le_one ha]
  have hv12 := cowV1_lt_cowV2 (α₂ := α₂) (β₁ := β₁) hδ0 hδ1 hα₁ hβ₂
  refine ⟨fun ⟨⟨hwl, hwu⟩, ⟨hv1l, hv1u⟩, ⟨_, hv2u⟩⟩ ↦ ⟨hsh.mp ⟨hwl, hwu, hv1u, hv2u⟩,
    fun _ ↦ hle_iff.mp hv1l⟩, fun ⟨hprod, hcond⟩ ↦ ?_⟩
  obtain ⟨hwl, hwu, hv1u, hv2u⟩ := hsh.mpr hprod
  have hv1l : δ ≤ cowV1 δ α₁ α₂ β₁ β₂ := by
    by_cases h : β₁ < α₂
    · exact hle_iff.mpr (hcond h)
    · exact (cow_ers_v1_lt_iff hδ0 hδ1 hα₁ hα₂ hβ₁ hβ₂ |>.mpr
        (cow_ers_v1_bound_of_le hα₁ hα₂ hβ₁ hβ₂ (not_lt.mp h) hprod)).le
  exact ⟨⟨hwl, hwu⟩, ⟨hv1l, hv1u⟩, ⟨hv1l.trans_lt hv12, hv2u⟩⟩
/-- At $\delta = 1/2$, $\alpha_1 = 1$, $\alpha_2 = 2$, $\beta_1 = 4/5$, $\beta_2 = 4$, the weak
inequality $\beta_1^{-1} + \beta_2^{-1} \le \alpha_1^{-1} + \alpha_2^{-1}$ holds with equality
while $v(T_1; \mathcal{E}) = \delta$, hitting the top-left corner $(\delta, 1)$ and violating the
strict lower bound $\delta < v(T_1; \mathcal{E})$. -/
theorem erratum_cow_ers_box_bounds_eq_corner :
    let δ : ℝ := 1 / 2
    let α₁ : ℝ := 1
    let α₂ : ℝ := 2
    let β₁ : ℝ := 4 / 5
    let β₂ : ℝ := 4
    0 < δ ∧ δ < 1 ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < β₁ ∧ 0 < β₂ ∧
      1 < (α₂ / α₁) * (β₂ / β₁) ∧ β₁ < α₂ ∧ β₁⁻¹ + β₂⁻¹ ≤ α₁⁻¹ + α₂⁻¹ ∧
      cowV1 δ α₁ α₂ β₁ β₂ = δ ∧ ¬ (δ < cowV1 δ α₁ α₂ β₁ β₂) := by
  intro δ α₁ α₂ β₁ β₂
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ < 1 := by norm_num [δ]
  have hα₁ : 0 < α₁ := by norm_num [α₁]
  have hα₂ : 0 < α₂ := by norm_num [α₂]
  have hβ₁ : 0 < β₁ := by norm_num [β₁]
  have hβ₂ : 0 < β₂ := by norm_num [β₂]
  have hprod : 1 < (α₂ / α₁) * (β₂ / β₁) := by norm_num [α₁, α₂, β₁, β₂]
  have hlt : β₁ < α₂ := by norm_num [α₂, β₁]
  have hle : β₁⁻¹ + β₂⁻¹ ≤ α₁⁻¹ + α₂⁻¹ := by norm_num [α₁, α₂, β₁, β₂]
  have hwk := (cow_ers_weak_box_bounds_iff hδ0 hδ1 hα₁ hα₂ hβ₁ hβ₂).mpr ⟨hprod, fun _ ↦ hle⟩
  have hnot_lt : ¬ (δ < cowV1 δ α₁ α₂ β₁ β₂) := fun h ↦ by
    have hstrict := (cow_ers_box_bounds_iff hδ0 hδ1 hα₁ hα₂ hβ₁ hβ₂).mp
      ⟨hwk.1, ⟨h, hwk.2.1.2⟩, hwk.2.2⟩
    have := hstrict.2 hlt
    norm_num [α₁, α₂, β₁, β₂] at this
  exact ⟨hδ0, hδ1, hα₁, hα₂, hβ₁, hβ₂, hprod, hlt, hle,
    le_antisymm (not_lt.mp hnot_lt) hwk.2.1.1, hnot_lt⟩
/-- **Vanishing smooth Floquet trace integral** $\kappa_{\mathrm{smooth}} = 0$ (line 2167). -/
theorem cow_ers_kappa_smooth_eq_zero {δ α₁ α₂ β₁ β₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (cowT1 δ α₁ α₂ β₁ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .eating).trace +
      cowT2 δ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .lying).trace +
      cowT3 δ α₁ α₂ β₁ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .standing).trace) /
        cowPeriod δ α₁ α₂ β₁ β₂ = 0 := by
  have hT : cowPeriod δ α₁ α₂ β₁ β₂ ≠ 0 := (cowPeriod_pos hδ0 hδ1 hα₁ hα₂ hβ₁ hβ₂).ne'
  have ⟨hbal1, hbal2⟩ := cow_ers_vw_balance hδ0 hα₁ hα₂ hβ₁ hβ₂
  simp only [cowMatrix_trace, cowAlpha_eating, cowBeta_eating, cowAlpha_lying, cowBeta_lying,
    cowAlpha_standing, cowBeta_standing]
  field_simp [hT]
  linear_combination hbal1 + hbal2
/-- Saltation matrix $S_2(T_1)$ at $(v_1, 1)$ for $\mathcal{E} \to \mathcal{R}$. -/
noncomputable def cowErsSaltationS2 (δ α₁ α₂ β₁ β₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Dynamics.saltationMatrix 1
    (cowMatrix α₁ α₂ β₁ β₂ .eating *ᵥ ![cowV1 δ α₁ α₂ β₁ β₂, 1])
    (cowMatrix α₁ α₂ β₁ β₂ .lying *ᵥ ![cowV1 δ α₁ α₂ β₁ β₂, 1]) ![0, 1]
/-- Saltation matrix $S_4(T_1 + T_2)$ at $(v_2, \delta)$ for $\mathcal{R} \to \mathcal{S}$. -/
noncomputable def cowErsSaltationS4 (δ α₁ α₂ β₁ β₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Dynamics.saltationMatrix 1
    (cowMatrix α₁ α₂ β₁ β₂ .lying *ᵥ ![cowV2 δ α₁ α₂ β₁ β₂, δ])
    (cowMatrix α₁ α₂ β₁ β₂ .standing *ᵥ ![cowV2 δ α₁ α₂ β₁ β₂, δ]) ![0, 1]
/-- Saltation matrix $S_1(T)$ at $(1, w_0)$ for $\mathcal{S} \to \mathcal{E}$. -/
noncomputable def cowErsSaltationS1 (δ α₁ α₂ β₁ β₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Dynamics.saltationMatrix 1
    (cowMatrix α₁ α₂ β₁ β₂ .standing *ᵥ ![1, cowW0 δ α₁ α₂ β₁ β₂])
    (cowMatrix α₁ α₂ β₁ β₂ .eating *ᵥ ![1, cowW0 δ α₁ α₂ β₁ β₂]) ![1, 0]
private lemma cowErsSaltationS2_eq {δ α₁ α₂ β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) :
    cowErsSaltationS2 δ α₁ α₂ β₁ β₂ = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else (α₁ + α₂) * cowV1 δ α₁ α₂ β₁ β₂ / β₁)
      else (if j = 0 then 0 else -β₂ / β₁)) := by
  have hf : (cowMatrix α₁ α₂ β₁ β₂ .eating *ᵥ ![cowV1 δ α₁ α₂ β₁ β₂, 1]) 1 ≠ 0 := by
    simpa [cowMatrix, Matrix.mulVec_diagonal] using hβ₁
  rw [cowErsSaltationS2, (cow_saltation_h2_h4_eq _ hf).1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [cowMatrix, Matrix.mulVec_diagonal]; ring
private lemma cowErsSaltationS4_eq {δ α₁ α₂ β₁ β₂ : ℝ} (hδ : δ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    cowErsSaltationS4 δ α₁ α₂ β₁ β₂ = Matrix.diagonal ![1, -β₁ / β₂] := by
  have hf : (cowMatrix α₁ α₂ β₁ β₂ .lying *ᵥ ![cowV2 δ α₁ α₂ β₁ β₂, δ]) 1 ≠ 0 := by
    simpa [cowMatrix, Matrix.mulVec_diagonal] using mul_ne_zero (neg_ne_zero.mpr hβ₂) hδ
  rw [cowErsSaltationS4, (cow_saltation_h2_h4_eq _ hf).1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [cowMatrix, Matrix.mulVec_diagonal]
  field_simp [hδ, hβ₂]
private lemma cowErsSaltationS1_eq {δ α₁ α₂ β₁ β₂ : ℝ} (hα₁ : α₁ ≠ 0) :
    cowErsSaltationS1 δ α₁ α₂ β₁ β₂ = Matrix.diagonal ![-α₂ / α₁, 1] := by
  have hf : (cowMatrix α₁ α₂ β₁ β₂ .standing *ᵥ ![1, cowW0 δ α₁ α₂ β₁ β₂]) 0 ≠ 0 := by
    simpa [cowMatrix, Matrix.mulVec_diagonal] using hα₁
  rw [cowErsSaltationS1, (cow_saltation_h1_h3_eq _ hf).1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [cowMatrix, Matrix.mulVec_diagonal]
/-- **Exact saltation determinant product** (line 2165):
$\det S_1(T) \det S_4(T_1+T_2) \det S_2(T_1) = -\alpha_2 / \alpha_1$. -/
theorem cow_ers_saltation_det_prod {δ α₁ α₂ β₁ β₂ : ℝ} (hδ : δ ≠ 0) (hα₁ : α₁ ≠ 0)
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    (cowErsSaltationS1 δ α₁ α₂ β₁ β₂).det * (cowErsSaltationS4 δ α₁ α₂ β₁ β₂).det *
      (cowErsSaltationS2 δ α₁ α₂ β₁ β₂).det = -α₂ / α₁ := by
  rw [cowErsSaltationS1_eq hα₁, cowErsSaltationS4_eq hδ hβ₂, cowErsSaltationS2_eq hβ₁,
    Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_fin_two, Fin.prod_univ_two,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero]
  field_simp [hα₁, hβ₁, hβ₂]; ring
/-- Three-stage monodromy matrix $\Psi$ of the single-cow $\mathcal{E} \to \mathcal{R} \to
\mathcal{S} \to \mathcal{E}$ orbit. -/
noncomputable def cowErsMonodromy (δ α₁ α₂ β₁ β₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Dynamics.pwlMonodromy
    ![cowMatrix α₁ α₂ β₁ β₂ .eating, cowMatrix α₁ α₂ β₁ β₂ .lying,
      cowMatrix α₁ α₂ β₁ β₂ .standing]
    ![cowErsSaltationS2 δ α₁ α₂ β₁ β₂, cowErsSaltationS4 δ α₁ α₂ β₁ β₂,
      cowErsSaltationS1 δ α₁ α₂ β₁ β₂]
    ![cowT1 δ α₁ α₂ β₁ β₂, cowT2 δ β₂, cowT3 δ α₁ α₂ β₁ β₂]
private lemma exp_cowMatrix (α₁ α₂ β₁ β₂ : ℝ) (θ : CowState) (t : ℝ) :
    NormedSpace.exp (t • cowMatrix α₁ α₂ β₁ β₂ θ) =
      Matrix.diagonal ![Real.exp (cowAlpha α₁ α₂ θ * t), Real.exp (cowBeta β₁ β₂ θ * t)] := by
  rw [cowMatrix, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pi.exp_def, Real.exp_eq_exp_ℝ, mul_comm]
private lemma cow_ers_exp_prod_x {δ α₁ α₂ β₁ β₂ : ℝ} (hδ : 0 < δ) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Real.exp (α₁ * cowT3 δ α₁ α₂ β₁ β₂) * Real.exp (α₁ * cowT2 δ β₂) *
      Real.exp (-α₂ * cowT1 δ α₁ α₂ β₁ β₂) = 1 := by
  have ⟨_, hbal2⟩ := cow_ers_vw_balance hδ hα₁ hα₂ hβ₁ hβ₂
  rw [← Real.exp_add, ← Real.exp_add]
  have h0 : α₁ * cowT3 δ α₁ α₂ β₁ β₂ + α₁ * cowT2 δ β₂ + -α₂ * cowT1 δ α₁ α₂ β₁ β₂ = 0 := by
    linarith
  rw [h0, Real.exp_zero]
private lemma cow_ers_exp_prod_y {δ α₁ α₂ β₁ β₂ : ℝ} (hδ : 0 < δ) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Real.exp (β₁ * cowT3 δ α₁ α₂ β₁ β₂) * Real.exp (-β₂ * cowT2 δ β₂) *
      Real.exp (β₁ * cowT1 δ α₁ α₂ β₁ β₂) = 1 := by
  have ⟨hbal1, _⟩ := cow_ers_vw_balance hδ hα₁ hα₂ hβ₁ hβ₂
  rw [← Real.exp_add, ← Real.exp_add]
  have h0 : β₁ * cowT3 δ α₁ α₂ β₁ β₂ + -β₂ * cowT2 δ β₂ + β₁ * cowT1 δ α₁ α₂ β₁ β₂ = 0 := by
    linarith
  rw [h0, Real.exp_zero]
/-- **Upper-triangular spectrum, tangent Floquet eigenvector, and characteristic polynomial** of
`cowErsMonodromy` (line 2168). -/
theorem cow_ers_monodromy_floquet {δ α₁ α₂ β₁ β₂ : ℝ} (hδ : 0 < δ) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    let Ψ := cowErsMonodromy δ α₁ α₂ β₁ β₂
    let f₀ : Fin 2 → ℝ := ![-α₂, β₁ * cowW0 δ α₁ α₂ β₁ β₂]
    Ψ 1 0 = 0 ∧ Ψ 0 0 = -α₂ / α₁ ∧ Ψ 1 1 = 1 ∧ Ψ *ᵥ f₀ = f₀ ∧
    Ψ.charpoly = (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (-α₂ / α₁)) ∧
    Ψ.det = -α₂ / α₁ := by
  intro Ψ f₀
  have hx := cow_ers_exp_prod_x hδ hα₁ hα₂ hβ₁ hβ₂
  have hy := cow_ers_exp_prod_y hδ hα₁ hα₂ hβ₁ hβ₂
  have hw₀ : 0 < cowW0 δ α₁ α₂ β₁ β₂ := Real.rpow_pos_of_pos hδ _
  have heb₁ : Real.exp (β₁ * cowT1 δ α₁ α₂ β₁ β₂) = (cowW0 δ α₁ α₂ β₁ β₂)⁻¹ := by
    rw [show β₁ * cowT1 δ α₁ α₂ β₁ β₂ = -Real.log (cowW0 δ α₁ α₂ β₁ β₂) by
      rw [cowT1]; field_simp [hβ₁.ne'], Real.exp_neg, Real.exp_log hw₀]
  have hψ : Ψ = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -α₂ / α₁
        else -α₂ * (α₁ + α₂) / (α₁ * β₁ * cowW0 δ α₁ α₂ β₁ β₂))
      else (if j = 0 then 0 else 1)) := by
    dsimp [Ψ, cowErsMonodromy]
    rw [Dynamics.pwlMonodromy_succ, Dynamics.pwlMonodromy_two]
    dsimp [Function.comp_def]
    rw [cowErsSaltationS1_eq hα₁.ne', cowErsSaltationS4_eq hδ.ne' hβ₂.ne',
      cowErsSaltationS2_eq hβ₁.ne', exp_cowMatrix, exp_cowMatrix, exp_cowMatrix]
    simp only [cowAlpha_eating, cowBeta_eating, cowAlpha_lying, cowBeta_lying,
      cowAlpha_standing, cowBeta_standing]
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.diagonal_mul_diagonal, neg_mul,
        Fin.isValue, Fin.zero_eta, Matrix.diagonal_mul, Matrix.cons_val_zero, one_mul,
        Matrix.mul_diagonal, Matrix.of_apply, ↓reduceIte]
      rw [← neg_mul]
      linear_combination (-α₂ / α₁) * hx
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero]
      simp only [Matrix.diagonal_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, heb₁,
        cowV1]
      trans (-α₂ * (α₁ + α₂) / (α₁ * β₁ * cowW0 δ α₁ α₂ β₁ β₂)) *
          (Real.exp (α₁ * cowT3 δ α₁ α₂ β₁ β₂) * Real.exp (α₁ * cowT2 δ β₂) *
            Real.exp (-α₂ * cowT1 δ α₁ α₂ β₁ β₂))
      · field_simp [hα₁.ne', hβ₁.ne', hw₀.ne']
      · rw [hx, mul_one]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, neg_mul]
      trans (Real.exp (β₁ * cowT3 δ α₁ α₂ β₁ β₂) * Real.exp (-β₂ * cowT2 δ β₂) *
          Real.exp (β₁ * cowT1 δ α₁ α₂ β₁ β₂))
      · field_simp [hβ₁.ne', hβ₂.ne']
      · exact hy
  have h10 : Ψ 1 0 = 0 := by simp [hψ]
  have h00 : Ψ 0 0 = -α₂ / α₁ := by simp [hψ]
  have h11 : Ψ 1 1 = 1 := by simp [hψ]
  have hvec : Ψ *ᵥ f₀ = f₀ := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, f₀, hψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [hα₁.ne', hβ₁.ne', hw₀.ne']; ring
    · simp [f₀, hψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hchar : Ψ.charpoly = (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (-α₂ / α₁)) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, h00, h10, h11]
    simp only [mul_zero, sub_zero, mul_one, map_add, map_one]; ring
  have hdet : Ψ.det = -α₂ / α₁ := by rw [Matrix.det_fin_two, h00, h10, h11]; ring
  exact ⟨h10, h00, h11, hvec, hchar, hdet⟩
/-- **Exact Floquet exponent and stability criterion** (line 2165, line 2168):
$\kappa = T^{-1} \ln(\alpha_2 / \alpha_1)$ and $|-q| < 1 \iff \alpha_2 < \alpha_1$. -/
theorem cow_ers_floquet_eq {δ α₁ α₂ β₁ β₂ κ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hμ : |-α₂ / α₁| = Real.exp (κ * cowPeriod δ α₁ α₂ β₁ β₂)) :
    κ = (cowPeriod δ α₁ α₂ β₁ β₂)⁻¹ * Real.log (α₂ / α₁) ∧
    (|-α₂ / α₁| < 1 ↔ α₂ < α₁) ∧ (κ < 0 ↔ α₂ < α₁) := by
  have hT := cowPeriod_pos hδ0 hδ1 hα₁ hα₂ hβ₁ hβ₂
  have hfl := cow_ers_monodromy_floquet hδ0 hα₁ hα₂ hβ₁ hβ₂
  have hSne : ∀ i : Fin 3, (![cowErsSaltationS2 δ α₁ α₂ β₁ β₂,
      cowErsSaltationS4 δ α₁ α₂ β₁ β₂, cowErsSaltationS1 δ α₁ α₂ β₁ β₂] i).det ≠ 0 := by
    rintro ⟨_ | _ | _ | i, hi⟩
    · change (cowErsSaltationS2 δ α₁ α₂ β₁ β₂).det ≠ 0
      rw [cowErsSaltationS2_eq hβ₁.ne', Matrix.det_fin_two]; simp [hβ₂.ne', hβ₁.ne']
    · change (cowErsSaltationS4 δ α₁ α₂ β₁ β₂).det ≠ 0
      rw [cowErsSaltationS4_eq hδ0.ne' hβ₂.ne', Matrix.det_diagonal]; simp [hβ₁.ne', hβ₂.ne']
    · change (cowErsSaltationS1 δ α₁ α₂ β₁ β₂).det ≠ 0
      rw [cowErsSaltationS1_eq hα₁.ne', Matrix.det_diagonal]; simp [hα₂.ne', hα₁.ne']
    · omega
  have hκ_raw := Dynamics.planar_floquetExponent_eq_of_charpoly _ _ _ hT hSne hfl.2.2.2.2.1 hμ
  have hdetp : (cowErsSaltationS1 δ α₁ α₂ β₁ β₂).det * (cowErsSaltationS4 δ α₁ α₂ β₁ β₂).det *
      (cowErsSaltationS2 δ α₁ α₂ β₁ β₂).det = -α₂ / α₁ :=
    cow_ers_saltation_det_prod hδ0.ne' hα₁.ne' hβ₁.ne' hβ₂.ne'
  have htr : cowT1 δ α₁ α₂ β₁ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .eating).trace +
      cowT2 δ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .lying).trace +
      cowT3 δ α₁ α₂ β₁ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .standing).trace = 0 :=
    (div_eq_zero_iff.mp (cow_ers_kappa_smooth_eq_zero hδ0 hδ1 hα₁ hα₂ hβ₁ hβ₂)).resolve_right
      hT.ne'
  have hκ : κ = (cowPeriod δ α₁ α₂ β₁ β₂)⁻¹ * Real.log (α₂ / α₁) := by
    rw [hκ_raw, Fin.sum_univ_three]
    change (cowPeriod δ α₁ α₂ β₁ β₂)⁻¹ *
      (cowT1 δ α₁ α₂ β₁ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .eating).trace +
        Real.log |(cowErsSaltationS2 δ α₁ α₂ β₁ β₂).det| +
        (cowT2 δ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .lying).trace +
        Real.log |(cowErsSaltationS4 δ α₁ α₂ β₁ β₂).det|) +
        (cowT3 δ α₁ α₂ β₁ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .standing).trace +
        Real.log |(cowErsSaltationS1 δ α₁ α₂ β₁ β₂).det|)) = _
    have hlogsum : Real.log |(cowErsSaltationS2 δ α₁ α₂ β₁ β₂).det| +
        Real.log |(cowErsSaltationS4 δ α₁ α₂ β₁ β₂).det| +
        Real.log |(cowErsSaltationS1 δ α₁ α₂ β₁ β₂).det| = Real.log (α₂ / α₁) := by
      have hs2 : |(cowErsSaltationS2 δ α₁ α₂ β₁ β₂).det| ≠ 0 := abs_ne_zero.mpr (hSne 0)
      have hs4 : |(cowErsSaltationS4 δ α₁ α₂ β₁ β₂).det| ≠ 0 := abs_ne_zero.mpr (hSne 1)
      have hs1 : |(cowErsSaltationS1 δ α₁ α₂ β₁ β₂).det| ≠ 0 := abs_ne_zero.mpr (hSne 2)
      rw [← Real.log_mul hs2 hs4, ← Real.log_mul (mul_ne_zero hs2 hs4) hs1, ← abs_mul,
        ← abs_mul, show (cowErsSaltationS2 δ α₁ α₂ β₁ β₂).det *
            (cowErsSaltationS4 δ α₁ α₂ β₁ β₂).det * (cowErsSaltationS1 δ α₁ α₂ β₁ β₂).det =
            (cowErsSaltationS1 δ α₁ α₂ β₁ β₂).det * (cowErsSaltationS4 δ α₁ α₂ β₁ β₂).det *
            (cowErsSaltationS2 δ α₁ α₂ β₁ β₂).det by ring,
        hdetp,
        abs_of_neg (show -α₂ / α₁ < 0 by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hα₂ hα₁)),
        neg_div, neg_neg]
    rw [show cowT1 δ α₁ α₂ β₁ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .eating).trace +
        Real.log |(cowErsSaltationS2 δ α₁ α₂ β₁ β₂).det| +
        (cowT2 δ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .lying).trace +
        Real.log |(cowErsSaltationS4 δ α₁ α₂ β₁ β₂).det|) +
        (cowT3 δ α₁ α₂ β₁ β₂ * (cowMatrix α₁ α₂ β₁ β₂ .standing).trace +
        Real.log |(cowErsSaltationS1 δ α₁ α₂ β₁ β₂).det|) = Real.log (α₂ / α₁) by
      linarith [htr, hlogsum]]
  have habs_lt : |-α₂ / α₁| < 1 ↔ α₂ < α₁ := by
    rw [abs_of_neg (show -α₂ / α₁ < 0 by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hα₂ hα₁)),
      neg_div, neg_neg, div_lt_one hα₁]
  have hκ_lt : κ < 0 ↔ α₂ < α₁ := by
    rw [hκ, mul_neg_iff, inv_pos, Real.log_neg_iff (div_pos hα₂ hα₁), div_lt_one hα₁]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd (inv_pos.mpr hT) h2.1.not_gt),
      fun h ↦ Or.inl ⟨hT, h⟩⟩
  exact ⟨hκ, habs_lt, hκ_lt⟩
/-- **Figure 17 single-cow witness**: $\delta = 0.25, \alpha_1 = \beta_1 = 0.05, \alpha_2 = 0.95
\alpha_1, \beta_2 = 0.125$ gives a valid strictly interior cycle with multiplier $-0.95$. -/
theorem cow_ers_fig17_witness :
    let δ : ℝ := 1 / 4; let α₁ : ℝ := 1 / 20; let α₂ : ℝ := (19 / 20) * (1 / 20)
    let β₁ : ℝ := 1 / 20; let β₂ : ℝ := 1 / 8
    (δ < cowW0 δ α₁ α₂ β₁ β₂ ∧ cowW0 δ α₁ α₂ β₁ β₂ < 1) ∧
    (δ < cowV1 δ α₁ α₂ β₁ β₂ ∧ cowV1 δ α₁ α₂ β₁ β₂ < 1) ∧
    (δ < cowV2 δ α₁ α₂ β₁ β₂ ∧ cowV2 δ α₁ α₂ β₁ β₂ < 1) ∧
    (cowErsMonodromy δ α₁ α₂ β₁ β₂).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (-19 / 20)) ∧
    |(-19 / 20 : ℝ)| < 1 := by
  dsimp only
  have hbox := (cow_ers_box_bounds_iff (δ := 1 / 4) (α₁ := 1 / 20) (α₂ := (19 / 20) * (1 / 20))
    (β₁ := 1 / 20) (β₂ := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr ⟨by norm_num, fun h ↦ by norm_num at h⟩
  have hfl := cow_ers_monodromy_floquet (δ := 1 / 4) (α₁ := 1 / 20) (α₂ := (19 / 20) * (1 / 20))
    (β₁ := 1 / 20) (β₂ := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨hbox.1, hbox.2.1, hbox.2.2, ?_, by norm_num⟩
  rw [hfl.2.2.2.2.1]; norm_num
end CowSingle

section CowHerd
/-- State-dependent coupling matrix $\chi(\theta) = \mathrm{diag}(\chi_{\mathcal{E}}(\theta),
\chi_{\mathcal{R}}(\theta))$ (line 2172). -/
def cowChi : CowState → Matrix (Fin 2) (Fin 2) ℝ
  | .eating => Matrix.diagonal ![1, 0]
  | .lying => Matrix.diagonal ![0, 1]
  | .standing => 0
@[simp, grind =] theorem cowChi_eating : cowChi .eating = Matrix.diagonal ![1, 0] := rfl
@[simp, grind =] theorem cowChi_lying : cowChi .lying = Matrix.diagonal ![0, 1] := rfl
@[simp, grind =] theorem cowChi_standing : cowChi .standing = 0 := rfl
/-- $N$-cow herd vector field $\dot{x}_i = a(\theta_i) x_i + \sigma \sum_j W_{ij}
\chi(\theta_j) x_j$ (line 2172). -/
def cowHerdRHS {N : ℕ} (α₁ α₂ β₁ β₂ σ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → CowState) (x : Fin N → Fin 2 → ℝ) (i : Fin N) : Fin 2 → ℝ :=
  cowMatrix α₁ α₂ β₁ β₂ (θ i) *ᵥ x i + σ • ∑ j : Fin N, W i j • (cowChi (θ j) *ᵥ x j)
/-- Effective synchronous single-cow drift matrix $a(\theta, \sigma) = a(\theta) + \sigma
\chi(\theta)$ (line 2185). -/
def cowEffectiveMatrix (α₁ α₂ β₁ β₂ σ : ℝ) (θ : CowState) : Matrix (Fin 2) (Fin 2) ℝ :=
  cowMatrix α₁ α₂ β₁ β₂ θ + σ • cowChi θ
/-- **Exact parameter shift under synchronous herd coupling** (lines 2185–2186):
$a(\theta, \sigma) = a(\theta; \alpha_1, \alpha_2 - \sigma, \beta_1, \beta_2 - \sigma)$. -/
theorem cowEffectiveMatrix_eq_cowMatrix (α₁ α₂ β₁ β₂ σ : ℝ) (θ : CowState) :
    cowEffectiveMatrix α₁ α₂ β₁ β₂ σ θ = cowMatrix α₁ (α₂ - σ) β₁ (β₂ - σ) θ := by
  cases θ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cowEffectiveMatrix, cowMatrix, cowChi] <;> ring
/-- **Synchronous-manifold reduction** for row-normalized cow herds ($\sum_j W_{ij} = 1$,
lines 2184–2185). -/
theorem cowHerdRHS_sync {N : ℕ} (α₁ α₂ β₁ β₂ σ : ℝ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hrow : ∀ i : Fin N, ∑ j : Fin N, W i j = 1) (θ : CowState) (s : Fin 2 → ℝ) (i : Fin N) :
    cowHerdRHS α₁ α₂ β₁ β₂ σ W (fun _ ↦ θ) (fun _ ↦ s) i =
      cowEffectiveMatrix α₁ α₂ β₁ β₂ σ θ *ᵥ s := by
  rw [cowHerdRHS, Dynamics.sum_coupling_const_rowSum hrow, one_smul, cowEffectiveMatrix,
    Matrix.add_mulVec, Matrix.smul_mulVec]
/-- $2N \times 2N$ variational drift matrix $A(\theta, \sigma) = I_N \otimes a(\theta) + \sigma W
\otimes \chi(\theta)$ (line 2193). -/
def cowHerdVariational {N : ℕ} (α₁ α₂ β₁ β₂ σ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (θ : CowState) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ cowMatrix α₁ α₂ β₁ β₂ θ + σ • (W ⊗ₖ cowChi θ)
/-- $2N \times 2N$ cow-herd monodromy matrix $\Psi$ along the synchronous $\mathcal{E} \to
\mathcal{R} \to \mathcal{S} \to \mathcal{E}$ cycle (`\label{bigGamma}`, line 2190). -/
noncomputable def cowHerdMonodromy {N : ℕ} (α₁ α₂ β₁ β₂ σ T₁ T₂ T₃ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (S₂ S₄ S₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S₁) *
    NormedSpace.exp (T₃ • cowHerdVariational α₁ α₂ β₁ β₂ σ W .standing) *
    (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S₄) *
      NormedSpace.exp (T₂ • cowHerdVariational α₁ α₂ β₁ β₂ σ W .lying) *
      (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S₂) *
        NormedSpace.exp (T₁ • cowHerdVariational α₁ α₂ β₁ β₂ σ W .eating)))
/-- $l$-th modal $2 \times 2$ monodromy block $\Psi_l(\eta)$ for coupling parameter
$\eta = \sigma \lambda_l$. -/
noncomputable def cowHerdModeBlock (α₁ α₂ β₁ β₂ T₁ T₂ T₃ : ℝ)
    (S₂ S₄ S₁ : Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  S₁ * NormedSpace.exp (T₃ • cowEffectiveMatrix α₁ α₂ β₁ β₂ η .standing) *
    (S₄ * NormedSpace.exp (T₂ • cowEffectiveMatrix α₁ α₂ β₁ β₂ η .lying) *
      (S₂ * NormedSpace.exp (T₁ • cowEffectiveMatrix α₁ α₂ β₁ β₂ η .eating)))
private lemma cowHerdStage_conj {N : ℕ} {P Pinv W : Matrix (Fin N) (Fin N) ℝ}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1) {lam : Fin N → ℝ}
    (hdiag : Pinv * W * P = Matrix.diagonal lam) (α₁ α₂ β₁ β₂ σ T : ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (θ : CowState) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S) *
          NormedSpace.exp (T • cowHerdVariational α₁ α₂ β₁ β₂ σ W θ)) *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.blockDiagLeft (fun l ↦
        S * NormedSpace.exp (T • cowEffectiveMatrix α₁ α₂ β₁ β₂ (σ * lam l) θ)) := by
  let U : (Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ)ˣ :=
    ⟨P ⊗ₖ 1, Pinv ⊗ₖ 1,
      by simp [← Matrix.mul_kronecker_mul, hP], by simp [← Matrix.mul_kronecker_mul, hPinv]⟩
  let Um : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := U
  let Uinvm : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := ↑(U⁻¹)
  have hUm : Um = P ⊗ₖ 1 := rfl
  have hUinvm : Uinvm = Pinv ⊗ₖ 1 := rfl
  have hUU : Um * Uinvm = 1 := by simp [hUm, hUinvm, ← Matrix.mul_kronecker_mul, hP]
  have hexp : Uinvm * NormedSpace.exp (T • cowHerdVariational α₁ α₂ β₁ β₂ σ W θ) * Um =
      Matrix.blockDiagLeft (fun l ↦
        NormedSpace.exp (T • cowEffectiveMatrix α₁ α₂ β₁ β₂ (σ * lam l) θ)) := by
    dsimp only [Um, Uinvm]
    rw [← Matrix.exp_units_conj' U, cowHerdVariational]
    have hvar : (↑(U⁻¹) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ) *
        (T • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ cowMatrix α₁ α₂ β₁ β₂ θ +
          σ • (W ⊗ₖ cowChi θ))) * (U : Matrix _ _ ℝ) =
        Matrix.blockDiagLeft (fun l ↦
          T • cowEffectiveMatrix α₁ α₂ β₁ β₂ (σ * lam l) θ) := by
      have hconj := Dynamics.kronecker_variational_conj hPinv W
        (cowMatrix α₁ α₂ β₁ β₂ θ) (cowChi θ) (-σ)
      simp only [neg_smul, sub_neg_eq_add] at hconj
      change (Pinv ⊗ₖ 1) * _ * (P ⊗ₖ 1) = _
      rw [Matrix.mul_smul, Matrix.smul_mul, hconj, hdiag]
      have heq := Dynamics.kronecker_variational_diagonal_eq lam
        (cowMatrix α₁ α₂ β₁ β₂ θ) (cowChi θ) (-σ)
      simp only [neg_smul, neg_mul, sub_neg_eq_add] at heq
      rw [heq, ← Matrix.blockDiagLeft_smul]; rfl
    rw [hvar, Matrix.exp_blockDiagLeft]
  have hleft : Uinvm * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S) * Um =
      Matrix.blockDiagLeft (fun _ ↦ S) := by
    change (Pinv ⊗ₖ 1) * _ * (P ⊗ₖ 1) = _
    simpa [Matrix.one_kronecker_eq_blockDiagLeft] using
      Dynamics.kronecker_saltation_conj hPinv S
  calc (Pinv ⊗ₖ 1) * (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S) *
        NormedSpace.exp (T • cowHerdVariational α₁ α₂ β₁ β₂ σ W θ)) * (P ⊗ₖ 1)
      = Uinvm * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S) * (Um * Uinvm) *
          NormedSpace.exp (T • cowHerdVariational α₁ α₂ β₁ β₂ σ W θ) * Um := by
          rw [← hUm, ← hUinvm, hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Uinvm * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S) * Um) *
          (Uinvm * NormedSpace.exp (T • cowHerdVariational α₁ α₂ β₁ β₂ σ W θ) * Um) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.blockDiagLeft (fun l ↦
          S * NormedSpace.exp (T • cowEffectiveMatrix α₁ α₂ β₁ β₂ (σ * lam l) θ)) := by
          rw [hleft, hexp, Matrix.blockDiagLeft_mul]
/-- **Kronecker modal decoupling of the cow-herd monodromy matrix** (`\label{bigGamma}`). -/
theorem cowHerdMonodromy_conj_blockDiag {N : ℕ} {P Pinv W : Matrix (Fin N) (Fin N) ℝ}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1) {lam : Fin N → ℝ}
    (hdiag : Pinv * W * P = Matrix.diagonal lam) (α₁ α₂ β₁ β₂ σ T₁ T₂ T₃ : ℝ)
    (S₂ S₄ S₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        cowHerdMonodromy α₁ α₂ β₁ β₂ σ T₁ T₂ T₃ W S₂ S₄ S₁ *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.blockDiagLeft (fun l ↦
        cowHerdModeBlock α₁ α₂ β₁ β₂ T₁ T₂ T₃ S₂ S₄ S₁ (σ * lam l)) := by
  let U : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := P ⊗ₖ 1
  let Uinv : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := Pinv ⊗ₖ 1
  have hUU : U * Uinv = 1 := by simp [U, Uinv, ← Matrix.mul_kronecker_mul, hP]
  have h3 := cowHerdStage_conj hPinv hP hdiag α₁ α₂ β₁ β₂ σ T₃ S₁ .standing
  have h2 := cowHerdStage_conj hPinv hP hdiag α₁ α₂ β₁ β₂ σ T₂ S₄ .lying
  have h1 := cowHerdStage_conj hPinv hP hdiag α₁ α₂ β₁ β₂ σ T₁ S₂ .eating
  calc Uinv * cowHerdMonodromy α₁ α₂ β₁ β₂ σ T₁ T₂ T₃ W S₂ S₄ S₁ * U
      = (Uinv * (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S₁) *
          NormedSpace.exp (T₃ • cowHerdVariational α₁ α₂ β₁ β₂ σ W .standing)) * U) *
        ((Uinv * (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S₄) *
          NormedSpace.exp (T₂ • cowHerdVariational α₁ α₂ β₁ β₂ σ W .lying)) * U) *
        (Uinv * (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S₂) *
          NormedSpace.exp (T₁ • cowHerdVariational α₁ α₂ β₁ β₂ σ W .eating)) * U)) := by
          dsimp [cowHerdMonodromy, U, Uinv]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uinv, hUU, Matrix.one_mul, ← Matrix.mul_assoc U Uinv, hUU,
            Matrix.one_mul]
    _ = Matrix.blockDiagLeft (fun l ↦
          cowHerdModeBlock α₁ α₂ β₁ β₂ T₁ T₂ T₃ S₂ S₄ S₁ (σ * lam l)) := by
          rw [h3, h2, h1, Matrix.blockDiagLeft_mul, Matrix.blockDiagLeft_mul]; rfl
/-- **Determinant factorization** of `cowHerdMonodromy` across coupling modes $\lambda_l$. -/
theorem det_cowHerdMonodromy {N : ℕ} {P Pinv W : Matrix (Fin N) (Fin N) ℝ}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1) {lam : Fin N → ℝ}
    (hdiag : Pinv * W * P = Matrix.diagonal lam) (α₁ α₂ β₁ β₂ σ T₁ T₂ T₃ : ℝ)
    (S₂ S₄ S₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    (cowHerdMonodromy α₁ α₂ β₁ β₂ σ T₁ T₂ T₃ W S₂ S₄ S₁).det =
      ∏ l : Fin N, (cowHerdModeBlock α₁ α₂ β₁ β₂ T₁ T₂ T₃ S₂ S₄ S₁ (σ * lam l)).det := by
  have hconj := cowHerdMonodromy_conj_blockDiag hPinv hP hdiag α₁ α₂ β₁ β₂ σ T₁ T₂ T₃ S₂ S₄ S₁
  have hdet := congrArg Matrix.det hconj
  rw [Matrix.det_blockDiagLeft, Matrix.det_mul, Matrix.det_mul] at hdet
  have hU : (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).det *
      (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.mul_kronecker_mul, hPinv, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.det_one]
  linear_combination hdet - (cowHerdMonodromy α₁ α₂ β₁ β₂ σ T₁ T₂ T₃ W S₂ S₄ S₁).det * hU
/-- **Synchronous mode ($\lambda_0 = 1$, $\eta = \sigma$) reduction** to `cowErsMonodromy`
(lines 2185–2186). -/
theorem cowHerdModeBlock_one_eq_cowErsMonodromy (δ α₁ α₂ β₁ β₂ σ : ℝ) :
    cowHerdModeBlock α₁ α₂ β₁ β₂
      (cowT1 δ α₁ (α₂ - σ) β₁ (β₂ - σ)) (cowT2 δ (β₂ - σ)) (cowT3 δ α₁ (α₂ - σ) β₁ (β₂ - σ))
      (cowErsSaltationS2 δ α₁ (α₂ - σ) β₁ (β₂ - σ)) (cowErsSaltationS4 δ α₁ (α₂ - σ) β₁ (β₂ - σ))
      (cowErsSaltationS1 δ α₁ (α₂ - σ) β₁ (β₂ - σ)) σ =
      cowErsMonodromy δ α₁ (α₂ - σ) β₁ (β₂ - σ) := by
  rw [cowHerdModeBlock, cowEffectiveMatrix_eq_cowMatrix, cowEffectiveMatrix_eq_cowMatrix,
    cowEffectiveMatrix_eq_cowMatrix, cowErsMonodromy, Dynamics.pwlMonodromy_succ,
    Dynamics.pwlMonodromy_two]
  simp [Fin.last]
/-- **Exact modal eigenvalues** of `cowHerdModeBlock` along a synchronous
$\mathcal{E} \to \mathcal{R} \to \mathcal{S} \to \mathcal{E}$ cycle for every coupling mode
$\eta = \sigma \lambda_l$. -/
theorem cowHerdModeBlock_charpoly {δ α₁ α₂ β₁ β₂ σ η : ℝ} (hδ : 0 < δ) (hα₁ : 0 < α₁)
    (hασ : σ < α₂) (hβ₁ : 0 < β₁) (hβσ : σ < β₂) :
    let T₁ := cowT1 δ α₁ (α₂ - σ) β₁ (β₂ - σ)
    let T₂ := cowT2 δ (β₂ - σ)
    let T₃ := cowT3 δ α₁ (α₂ - σ) β₁ (β₂ - σ)
    let B := cowHerdModeBlock α₁ α₂ β₁ β₂ T₁ T₂ T₃
      (cowErsSaltationS2 δ α₁ (α₂ - σ) β₁ (β₂ - σ))
      (cowErsSaltationS4 δ α₁ (α₂ - σ) β₁ (β₂ - σ))
      (cowErsSaltationS1 δ α₁ (α₂ - σ) β₁ (β₂ - σ)) η
    B 1 0 = 0 ∧
    B 0 0 = -((α₂ - σ) / α₁) * Real.exp ((η - σ) * T₁) ∧
    B 1 1 = Real.exp ((η - σ) * T₂) ∧
    B.charpoly = (Polynomial.X - Polynomial.C (-((α₂ - σ) / α₁) * Real.exp ((η - σ) * T₁))) *
      (Polynomial.X - Polynomial.C (Real.exp ((η - σ) * T₂))) := by
  intro T₁ T₂ T₃ B
  have hx := cow_ers_exp_prod_x hδ hα₁ (sub_pos.mpr hασ) hβ₁ (sub_pos.mpr hβσ)
  have hy := cow_ers_exp_prod_y hδ hα₁ (sub_pos.mpr hασ) hβ₁ (sub_pos.mpr hβσ)
  have hB : B 1 0 = 0 ∧ B 0 0 = -((α₂ - σ) / α₁) * Real.exp ((η - σ) * T₁) ∧
      B 1 1 = Real.exp ((η - σ) * T₂) := by
    dsimp [B, cowHerdModeBlock]
    simp only [cowEffectiveMatrix_eq_cowMatrix, exp_cowMatrix, cowAlpha_eating, cowBeta_eating,
      cowAlpha_lying, cowBeta_lying, cowAlpha_standing, cowBeta_standing,
      cowErsSaltationS1_eq hα₁.ne', cowErsSaltationS4_eq hδ.ne' (sub_pos.mpr hβσ).ne',
      cowErsSaltationS2_eq hβ₁.ne']
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
      have hsplit : -(α₂ - η) * T₁ = -(α₂ - σ) * T₁ + (η - σ) * T₁ := by ring
      rw [hsplit, Real.exp_add]
      linear_combination (-((α₂ - σ) / α₁) * Real.exp ((η - σ) * T₁)) * hx
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
      have hsplit : -(β₂ - η) * T₂ = -(β₂ - σ) * T₂ + (η - σ) * T₂ := by ring
      rw [hsplit, Real.exp_add]
      trans Real.exp ((η - σ) * T₂) *
          (Real.exp (β₁ * T₃) * Real.exp (-(β₂ - σ) * T₂) * Real.exp (β₁ * T₁))
      · field_simp [hβ₁.ne', (sub_pos.mpr hβσ).ne']
      · rw [hy, mul_one]
  refine ⟨hB.1, hB.2.1, hB.2.2, ?_⟩
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, hB.1, hB.2.1, hB.2.2]
  simp only [mul_zero, sub_zero, map_add, map_mul, map_neg]; ring
/-- **Synchronization stabilization by herd coupling** (lines 2197–2201): for $q = \alpha_2 /
\alpha_1 > 1$, the critical coupling is $\sigma_c = \alpha_2 - \alpha_1$, independent of $N$. -/
theorem cow_herd_sync_stabilization_iff {δ α₁ α₂ β₁ β₂ σ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα₁ : 0 < α₁) (hασ : σ < α₂) (hβ₁ : 0 < β₁) (hβσ : σ < β₂) :
    (|-((α₂ - σ) / α₁)| < 1 ↔ α₂ - α₁ < σ) ∧
    (0 < σ → α₂ - α₁ < σ → ∀ lam : ℝ, lam ≤ 1 →
      |-((α₂ - σ) / α₁) * Real.exp ((σ * lam - σ) * cowT1 δ α₁ (α₂ - σ) β₁ (β₂ - σ))| < 1 ∧
      Real.exp ((σ * lam - σ) * cowT2 δ (β₂ - σ)) ≤ 1) := by
  have h1 : |-((α₂ - σ) / α₁)| < 1 ↔ α₂ - α₁ < σ := by
    rw [abs_of_neg (neg_lt_zero.mpr (div_pos (sub_pos.mpr hασ) hα₁)), neg_neg, div_lt_one hα₁]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨h1, fun hσ hstab lam hlam ↦ ?_⟩
  have hT1 : 0 < cowT1 δ α₁ (α₂ - σ) β₁ (β₂ - σ) := by
    rw [cowT1, log_cowW0_eq hδ0]
    have hp : 0 < (1 + β₁ / (β₂ - σ)) / (1 + (α₂ - σ) / α₁) :=
      div_pos (add_pos zero_lt_one (div_pos hβ₁ (sub_pos.mpr hβσ)))
        (add_pos zero_lt_one (div_pos (sub_pos.mpr hασ) hα₁))
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hβ₁))
      (mul_neg_of_pos_of_neg hp (Real.log_neg hδ0 hδ1))
  have hT2 : 0 < cowT2 δ (β₂ - σ) :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr (sub_pos.mpr hβσ)))
      (Real.log_neg hδ0 hδ1)
  have hneg : σ * lam - σ ≤ 0 := by nlinarith
  have he1 : Real.exp ((σ * lam - σ) * cowT1 δ α₁ (α₂ - σ) β₁ (β₂ - σ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg hT1.le)
  have he2 : Real.exp ((σ * lam - σ) * cowT2 δ (β₂ - σ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg hT2.le)
  refine ⟨?_, he2⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) he1).trans_lt (h1.mpr hstab)
/-- **Figure 17 quantitative coupling threshold witness** (line 2201): for $q = 1.5$ ($\alpha_2 =
0.075, \alpha_1 = 0.05$), $\sigma_c = 0.025$ is the exact stabilization threshold. -/
theorem cow_fig17_sync_threshold_witness :
    let δ : ℝ := 1 / 4; let α₁ : ℝ := 1 / 20; let α₂ : ℝ := 3 / 40
    let β₁ : ℝ := 1 / 20; let β₂ : ℝ := 1 / 8
    α₂ / α₁ = 3 / 2 ∧ α₂ - α₁ = 1 / 40 ∧
    (∀ σ : ℝ, σ = 1 / 40 → |-(α₂ - σ) / α₁| = 1) ∧
    (1 < |-(α₂ - 1 / 100) / α₁|) ∧
    (let σ : ℝ := 3 / 100
     (δ < cowW0 δ α₁ (α₂ - σ) β₁ (β₂ - σ) ∧ cowW0 δ α₁ (α₂ - σ) β₁ (β₂ - σ) < 1) ∧
     (δ < cowV1 δ α₁ (α₂ - σ) β₁ (β₂ - σ) ∧ cowV1 δ α₁ (α₂ - σ) β₁ (β₂ - σ) < 1) ∧
     (δ < cowV2 δ α₁ (α₂ - σ) β₁ (β₂ - σ) ∧ cowV2 δ α₁ (α₂ - σ) β₁ (β₂ - σ) < 1) ∧
     |-(α₂ - σ) / α₁| < 1) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun σ hσ ↦ by rw [hσ]; norm_num, by norm_num, ?_⟩
  have hbox := (cow_ers_box_bounds_iff (δ := 1 / 4) (α₁ := 1 / 20) (α₂ := 3 / 40 - 3 / 100)
    (β₁ := 1 / 20) (β₂ := 1 / 8 - 3 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mpr ⟨by norm_num, fun h ↦ by norm_num at h⟩
  exact ⟨hbox.1, hbox.2.1, hbox.2.2, by norm_num⟩
end CowHerd
end Papers.arxiv_2308_09655
