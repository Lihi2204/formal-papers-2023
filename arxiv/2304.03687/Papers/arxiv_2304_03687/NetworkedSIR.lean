module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Karl H. Johansson,
   "Parameterization-Free Observer Design for Nonlinear Systems: Application to the State
   Estimation of Networked SIR Epidemics", arXiv:2304.03687 (v1),
   https://arxiv.org/abs/2304.03687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03687.ParameterFreeDesign

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Application to Networked SIR Epidemic Models, Structural Infeasibility, and Non-Vacuity

This module formalizes Section 6 of Muhammad Umar B. Niazi and Karl H. Johansson,
*"Parameterization-Free Observer Design for Nonlinear Systems: Application to the State
Estimation of Networked SIR Epidemics"* (`arXiv:2304.03687v1`), together with the exact
structural infeasibility of Theorem 4 (Eq. (14)) and the boxed LMI Eq. (19) for the Section 6
networked SIR model and concrete multi-dimensional joint satisfiability witnesses:

1. **Deterministic networked SIR epidemic model (Eqs. (20a)–(20b))**:
   - Nodewise compartments $(x_{\mathtt{S}}^i, x_{\mathtt{I}}^i, x_{\mathtt{R}}^i)$ with
     $x_{\mathtt{S}}^i = 1 - x_{\mathtt{I}}^i - x_{\mathtt{R}}^i$ (`sirSusceptible`,
     `sirSusceptible_def`, `sirSusceptible_add_eq_one`).
   - Nodewise drifts `sirInfectedDrift` (`sirInfectedDrift_def`, Eq. (20a)),
     `sirRecoveredDrift` (`sirRecoveredDrift_def`, Eq. (20b)), `sirSusceptibleDrift`, and total
     population conservation `sir_compartment_drift_sum_eq_zero`.
   - Trajectory predicate `IsNetworkedSIRTrajectory` (`isNetworkedSIRTrajectory_iff`) on
     $[0, \infty)$ via `HasDerivWithinAt ... (Ici 0) t`.
2. **State-space realization as Eq. (1) (Section 6)**:
   - Diagonal parameter matrices $B = \mathrm{diag}(\beta_1, \dots, \beta_n)$ (`sirMatrixB`) and
     $D = \mathrm{diag}(\delta_1, \dots, \delta_n)$ (`sirMatrixD`).
   - Stacked state $x = \begin{bmatrix} x_{\mathtt{I}} \\ x_{\mathtt{R}} \end{bmatrix}$
     (`sirState`, `sirState_def`), block system matrices
     $A = \begin{bmatrix} B W - D & 0 \\ D & 0 \end{bmatrix}$ (`sirMatrixA`),
     $G = \begin{bmatrix} -I_n \\ 0 \end{bmatrix}$ (`sirMatrixG`), $H = I_{2n}$ (`sirMatrixH`),
     $C = \begin{bmatrix} 0 & I_n \end{bmatrix}$ (`sirMatrixC`), and quadratic mass-action
     nonlinearity $f(x) = \mathrm{diag}(x_{\mathtt{I}} + x_{\mathtt{R}}) B W x_{\mathtt{I}}$
     (`sirNonlinearity`, `sirNonlinearity_sirState_apply`).
   - Exact equivalence theorems `systemDrift_sir_eq`, `systemOutput_sir_eq`, and
     `isSystemTrajectory_sir_iff`.
3. **Observability of $(A, C)$ and observer initialization (Section 6)**:
   - Two-step observability identities `sirMatrixC_mulVec` and `sirMatrixC_mul_sirMatrixA_mulVec`.
   - Observability theorems `isObservable_sirMatrix_of_ne_zero` and `isObservable_sirMatrix_of_pos`
     (plus PBH / Hautus detectability `isHautusDetectable_sirMatrix_of_pos`). Note that the
     two-step argument requires only $\delta_i \ne 0$ (and in particular the standing assumption
     $\delta_i > 0$), without needing the recovery rates $\delta_i$ to be distinct.
   - Zero initial estimate identities `observerEstimate_neg_mulVec_self` and
     `observerEstimate_neg_mulVec` for $z(0) = -L y(0)$.
4. **Structural infeasibility of Eqs. (14) and (19) for the networked SIR model (Section 6)**:
   - Because $C = \begin{bmatrix} 0 & I_n \end{bmatrix}$ and $G = \begin{bmatrix} -I_n \\ 0
     \end{bmatrix}$ satisfy $C G = 0$ (`sirMatrixC_mul_sirMatrixG`), every gain matrix $L$ obeys
     $N G = (I - L C) G = G \ne 0$ (`observerMatrixN_mul_sirMatrixG`,
     `observerMatrixN_mul_sirMatrixG_ne_zero`).
   - By `observerMatrixN_mul_eq_zero_of_parameterFree`, neither Theorem 4's inequalities
     Eq. (14) (`not_parameterFree_sirMatrix`) nor the boxed LMI Eq. (19)
     (`not_parameterFree_boxed_lmi_sirMatrix`) has an exact feasible solution for any nonempty
     finite node set $V$.
5. **Concrete non-degenerate intended-domain witnesses**:
   - Multi-node (`Fin 2`, 4-state `Fin 2 ⊕ Fin 2`) networked SIR instance with parameters in the
     paper's intervals $\beta_i \in (0, 1)$, $w_{ij} \in (0, 2)$ with self-loops, and distinct
     $\delta_i \in (0, 1)$ (`sir_two_node_observability_witness`).
   - Non-degenerate `Fin 2` joint satisfiability witnesses for Section 4 (Theorems 2 & 3,
     exponential Lipschitz ARI Eq. (10): `parameterized_design_fin_two_witness`) and
     Section 5 (Theorem 4, boxed LMI Eq. (19), Corollaries 4.1 & 4.2: both the full-output
     `parameterFree_design_fin_two_witness` and the genuine partial-output observable witness
     `parameterFree_partial_output_witness` with $n_x = 2$, $n_y = 1$, $N \ne 0$, and $N G = 0$).

## Main declarations

- `Papers.arxiv_2304_03687.sirSusceptible`, `Papers.arxiv_2304_03687.sirSusceptible_def`,
  `Papers.arxiv_2304_03687.sirSusceptible_add_eq_one`,
  `Papers.arxiv_2304_03687.sirInfectedDrift`, `Papers.arxiv_2304_03687.sirInfectedDrift_def`,
  `Papers.arxiv_2304_03687.sirRecoveredDrift`,
  `Papers.arxiv_2304_03687.sirRecoveredDrift_def`,
  `Papers.arxiv_2304_03687.sirSusceptibleDrift`,
  `Papers.arxiv_2304_03687.sir_compartment_drift_sum_eq_zero`,
  `Papers.arxiv_2304_03687.IsNetworkedSIRTrajectory`,
  `Papers.arxiv_2304_03687.isNetworkedSIRTrajectory_iff`.
- `Papers.arxiv_2304_03687.sirMatrixB`, `Papers.arxiv_2304_03687.sirMatrixD`,
  `Papers.arxiv_2304_03687.sirState`, `Papers.arxiv_2304_03687.sirState_def`,
  `Papers.arxiv_2304_03687.sirMatrixA`, `Papers.arxiv_2304_03687.sirMatrixG`,
  `Papers.arxiv_2304_03687.sirMatrixH`, `Papers.arxiv_2304_03687.sirMatrixC`,
  `Papers.arxiv_2304_03687.sirNonlinearity`,
  `Papers.arxiv_2304_03687.sirNonlinearity_sirState_apply`,
  `Papers.arxiv_2304_03687.systemDrift_sir_eq`, `Papers.arxiv_2304_03687.systemOutput_sir_eq`,
  `Papers.arxiv_2304_03687.isSystemTrajectory_sir_iff`.
- `Papers.arxiv_2304_03687.sirMatrixC_mulVec`,
  `Papers.arxiv_2304_03687.sirMatrixC_mul_sirMatrixA_mulVec`,
  `Papers.arxiv_2304_03687.isObservable_sirMatrix_of_ne_zero`,
  `Papers.arxiv_2304_03687.isObservable_sirMatrix_of_pos`,
  `Papers.arxiv_2304_03687.isHautusDetectable_sirMatrix_of_pos`,
  `Papers.arxiv_2304_03687.observerEstimate_neg_mulVec_self`,
  `Papers.arxiv_2304_03687.observerEstimate_neg_mulVec`.
- `Papers.arxiv_2304_03687.sirMatrixC_mul_sirMatrixG`,
  `Papers.arxiv_2304_03687.observerMatrixN_mul_sirMatrixG`,
  `Papers.arxiv_2304_03687.observerMatrixN_mul_sirMatrixG_ne_zero`,
  `Papers.arxiv_2304_03687.not_parameterFree_sirMatrix`,
  `Papers.arxiv_2304_03687.not_parameterFree_boxed_lmi_sirMatrix`.
- `Papers.arxiv_2304_03687.sir_two_node_observability_witness`,
  `Papers.arxiv_2304_03687.parameterized_design_fin_two_witness`,
  `Papers.arxiv_2304_03687.parameterFree_design_fin_two_witness`,
  `Papers.arxiv_2304_03687.parameterFree_partial_output_witness`.

## Source correspondence

- `main_31Mar23.tex` (`arXiv:2304.03687v1`), Section 6:
  - Equations (20a)–(20b), state-space matrices $A, G, H, C$ and nonlinearity
    $f(H x) = \mathrm{diag}(x_{\mathtt{I}} + x_{\mathtt{R}}) B W x_{\mathtt{I}}$.
  - Observability of $(A, C)$ for recovery rates $\delta_i > 0$.
  - Observer initialization $z(0) = -L y(0)$.
  - Exact structural infeasibility of Eqs. (14) and (19) for the networked SIR matrices whenever
    `[Nonempty V]` because $C G = 0$ forces $N G = G \ne 0$.
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2304_03687

/-! ### 1. Networked SIR Compartmental Dynamics and State-Space Realization -/

section NetworkedSIRModel

variable {V : Type*}

/-- Susceptible population fraction $x_{\mathtt{S}}^i = 1 - x_{\mathtt{I}}^i - x_{\mathtt{R}}^i$ at
node $i \in \mathcal{V}$ (Section 6, line 415). -/
def sirSusceptible (xI xR : V → ℝ) (i : V) : ℝ :=
  1 - xI i - xR i

/-- Definitional unfolding of `sirSusceptible`. -/
theorem sirSusceptible_def (xI xR : V → ℝ) (i : V) :
    sirSusceptible xI xR i = 1 - xI i - xR i := by rfl

/-- Nodewise population fraction partition identity
$x_{\mathtt{S}}^i + x_{\mathtt{I}}^i + x_{\mathtt{R}}^i = 1$. -/
@[simp, grind =]
theorem sirSusceptible_add_eq_one (xI xR : V → ℝ) (i : V) :
    sirSusceptible xI xR i + xI i + xR i = 1 := by
  dsimp [sirSusceptible]
  ring

/-- Nodewise infectious population rate of change (Eq. (20a)):
$$\dot{x}_{\mathtt{I}}^i = (1 - x_{\mathtt{I}}^i - x_{\mathtt{R}}^i)
\sum_{j=1}^n \beta_i w_{ij} x_{\mathtt{I}}^j - \delta_i x_{\mathtt{I}}^i.$$ -/
def sirInfectedDrift [Fintype V] (β : V → ℝ) (W : Matrix V V ℝ) (δ : V → ℝ)
    (xI xR : V → ℝ) (i : V) : ℝ :=
  (1 - xI i - xR i) * (∑ j : V, β i * W i j * xI j) - δ i * xI i

/-- Definitional unfolding of `sirInfectedDrift`. -/
theorem sirInfectedDrift_def [Fintype V] (β : V → ℝ) (W : Matrix V V ℝ) (δ : V → ℝ)
    (xI xR : V → ℝ) (i : V) :
    sirInfectedDrift β W δ xI xR i =
      (1 - xI i - xR i) * (∑ j : V, β i * W i j * xI j) - δ i * xI i := by rfl

/-- Nodewise recovered population rate of change (Eq. (20b)):
$$\dot{x}_{\mathtt{R}}^i = \delta_i x_{\mathtt{I}}^i.$$ -/
def sirRecoveredDrift (δ : V → ℝ) (xI : V → ℝ) (i : V) : ℝ :=
  δ i * xI i

/-- Definitional unfolding of `sirRecoveredDrift`. -/
theorem sirRecoveredDrift_def (δ : V → ℝ) (xI : V → ℝ) (i : V) :
    sirRecoveredDrift δ xI i = δ i * xI i := by rfl

/-- Nodewise susceptible population rate of change
$\dot{x}_{\mathtt{S}}^i = -(1 - x_{\mathtt{I}}^i - x_{\mathtt{R}}^i)
\sum_{j=1}^n \beta_i w_{ij} x_{\mathtt{I}}^j$. -/
def sirSusceptibleDrift [Fintype V] (β : V → ℝ) (W : Matrix V V ℝ)
    (xI xR : V → ℝ) (i : V) : ℝ :=
  -(1 - xI i - xR i) * (∑ j : V, β i * W i j * xI j)

/-- Nodewise conservation of total population fraction:
$\dot{x}_{\mathtt{S}}^i + \dot{x}_{\mathtt{I}}^i + \dot{x}_{\mathtt{R}}^i = 0$. -/
@[simp, grind =]
theorem sir_compartment_drift_sum_eq_zero [Fintype V] (β : V → ℝ) (W : Matrix V V ℝ)
    (δ : V → ℝ) (xI xR : V → ℝ) (i : V) :
    sirSusceptibleDrift β W xI xR i + sirInfectedDrift β W δ xI xR i +
      sirRecoveredDrift δ xI i = 0 := by
  dsimp [sirSusceptibleDrift, sirInfectedDrift, sirRecoveredDrift]
  ring

/-- Trajectory predicate for the deterministic networked SIR epidemic process Eq. (20)
on $[0, \infty)$. -/
def IsNetworkedSIRTrajectory [Fintype V] (β : V → ℝ) (W : Matrix V V ℝ) (δ : V → ℝ)
    (xI xR : ℝ → V → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt xI (sirInfectedDrift β W δ (xI t) (xR t)) (Ici 0) t ∧
    HasDerivWithinAt xR (sirRecoveredDrift δ (xI t)) (Ici 0) t

/-- Definitional unfolding of `IsNetworkedSIRTrajectory`. -/
theorem isNetworkedSIRTrajectory_iff [Fintype V] {β : V → ℝ} {W : Matrix V V ℝ} {δ : V → ℝ}
    {xI xR : ℝ → V → ℝ} :
    IsNetworkedSIRTrajectory β W δ xI xR ↔
      ∀ t ≥ 0, HasDerivWithinAt xI (sirInfectedDrift β W δ (xI t) (xR t)) (Ici 0) t ∧
        HasDerivWithinAt xR (sirRecoveredDrift δ (xI t)) (Ici 0) t :=
  Iff.rfl

/-- Diagonal infection-susceptibility matrix $B = \mathrm{diag}(\beta_1, \dots, \beta_n)$
(Section 6, line 417). -/
def sirMatrixB [DecidableEq V] (β : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal β

/-- Diagonal recovery-rate matrix $D = \mathrm{diag}(\delta_1, \dots, \delta_n)$
(Section 6, line 417). -/
def sirMatrixD [DecidableEq V] (δ : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal δ

/-- Stacked epidemic state vector
$x = \begin{bmatrix} x_{\mathtt{I}}^\top & x_{\mathtt{R}}^\top \end{bmatrix}^\top \in
\mathbb{R}^{V \oplus V}$ (Section 6, line 417). -/
def sirState (xI xR : V → ℝ) : V ⊕ V → ℝ :=
  Sum.elim xI xR

/-- Definitional unfolding of `sirState`. -/
theorem sirState_def (xI xR : V → ℝ) :
    sirState xI xR = Sum.elim xI xR := by rfl

/-- Networked SIR linear state matrix
$$A = \begin{bmatrix} B W - D & 0_{n \times n} \\ D & 0_{n \times n} \end{bmatrix}$$
(Section 6, lines 419–420). -/
def sirMatrixA [Fintype V] [DecidableEq V] (β : V → ℝ) (W : Matrix V V ℝ) (δ : V → ℝ) :
    Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks (sirMatrixB β * W - sirMatrixD δ) 0 (sirMatrixD δ) 0

/-- Networked SIR nonlinearity injection matrix
$$G = \begin{bmatrix} -I_n \\ 0_{n \times n} \end{bmatrix}$$
(Section 6, line 421). -/
def sirMatrixG [DecidableEq V] : Matrix (V ⊕ V) V ℝ :=
  Matrix.fromRows (-1) 0

/-- Networked SIR argument selection matrix $H = I_{2n}$ (Section 6, line 421). -/
def sirMatrixH [DecidableEq V] : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  1

/-- Networked SIR output measurement matrix $C = \begin{bmatrix} 0_{n \times n} & I_n \end{bmatrix}$
measuring the recovered fraction $y = x_{\mathtt{R}}$ (Section 6, line 422). -/
def sirMatrixC [DecidableEq V] : Matrix V (V ⊕ V) ℝ :=
  Matrix.fromCols 0 1

/-- Networked SIR quadratic mass-action nonlinearity
$f(x) = \mathrm{diag}(x_{\mathtt{I}} + x_{\mathtt{R}}) B W x_{\mathtt{I}}$
(Section 6, line 424). -/
def sirNonlinearity [Fintype V] [DecidableEq V] (β : V → ℝ) (W : Matrix V V ℝ)
    (x : V ⊕ V → ℝ) : V → ℝ :=
  (Matrix.diagonal (fun i ↦ x (Sum.inl i) + x (Sum.inr i)) * sirMatrixB β * W) *ᵥ
    (fun i ↦ x (Sum.inl i))

/-- Entrywise evaluation of `sirNonlinearity` on `sirState xI xR`:
$f(x)_i = (x_{\mathtt{I}}^i + x_{\mathtt{R}}^i) \sum_{j=1}^n \beta_i w_{ij} x_{\mathtt{I}}^j$. -/
@[simp, grind =]
theorem sirNonlinearity_sirState_apply [Fintype V] [DecidableEq V] (β : V → ℝ)
    (W : Matrix V V ℝ) (xI xR : V → ℝ) (i : V) :
    sirNonlinearity β W (sirState xI xR) i =
      (xI i + xR i) * (∑ j : V, β i * W i j * xI j) := by
  dsimp [sirNonlinearity, sirState, sirMatrixB]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- **Exact state-space drift equivalence for the networked SIR model** (Section 6,
lines 417–424):
$$A \begin{bmatrix} x_{\mathtt{I}} \\ x_{\mathtt{R}} \end{bmatrix} +
G f\left(H \begin{bmatrix} x_{\mathtt{I}} \\ x_{\mathtt{R}} \end{bmatrix}\right) =
\begin{bmatrix} \dot{x}_{\mathtt{I}} \\ \dot{x}_{\mathtt{R}} \end{bmatrix}.$$ -/
theorem systemDrift_sir_eq [Fintype V] [DecidableEq V] (β : V → ℝ) (W : Matrix V V ℝ)
    (δ : V → ℝ) (xI xR : V → ℝ) :
    systemDrift (sirMatrixA β W δ) sirMatrixG sirMatrixH (sirNonlinearity β W)
      (sirState xI xR) =
      Sum.elim (sirInfectedDrift β W δ xI xR) (sirRecoveredDrift δ xI) := by
  ext (i | i)
  · simp only [systemDrift_def, sirMatrixH, Matrix.one_mulVec,
      sirMatrixA, sirState, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero, Sum.elim_inl, Pi.add_apply, sirMatrixG,
      Matrix.fromRows_mulVec, Matrix.neg_mulVec, Pi.neg_apply, sirInfectedDrift_def,
      Matrix.sub_mulVec, Pi.sub_apply, sirMatrixD, Matrix.mulVec_diagonal, sirMatrixB,
      ← Matrix.mulVec_mulVec]
    rw [← sirState_def, sirNonlinearity_sirState_apply]
    have hBW : (W *ᵥ xI) i = ∑ j : V, W i j * xI j := rfl
    rw [hBW, Finset.mul_sum]
    have hsum : (∑ x : V, β i * (W i x * xI x)) = ∑ j : V, β i * W i j * xI j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring
  · simp [systemDrift_def, sirMatrixH, sirMatrixA, sirState, sirMatrixG, sirMatrixD,
      sirRecoveredDrift_def, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec,
      Matrix.mulVec_diagonal]

/-- **Exact output readout identity for the networked SIR model** (Section 6, line 422):
$C \begin{bmatrix} x_{\mathtt{I}} \\ x_{\mathtt{R}} \end{bmatrix} = x_{\mathtt{R}}$. -/
@[simp, grind =]
theorem systemOutput_sir_eq [Fintype V] [DecidableEq V] (xI xR : V → ℝ) :
    systemOutput sirMatrixC (sirState xI xR) = xR := by
  simp [systemOutput_def, sirMatrixC, sirState, Matrix.fromCols_mulVec]

/-- **Equivalence between the componentwise networked SIR ODE system Eq. (20) and the
matrix state-space system Eq. (1)** on $[0, \infty)$ (Section 6, lines 417–424). -/
theorem isSystemTrajectory_sir_iff [Fintype V] [DecidableEq V] {β : V → ℝ}
    {W : Matrix V V ℝ} {δ : V → ℝ} {xI xR y : ℝ → V → ℝ} :
    IsSystemTrajectory (sirMatrixA β W δ) sirMatrixG sirMatrixH sirMatrixC
      (sirNonlinearity β W) (fun t ↦ sirState (xI t) (xR t)) y ↔
      IsNetworkedSIRTrajectory β W δ xI xR ∧ ∀ t ≥ 0, y t = xR t := by
  have hderiv_iff : ∀ t : ℝ,
      HasDerivWithinAt (fun s ↦ sirState (xI s) (xR s))
        (Sum.elim (sirInfectedDrift β W δ (xI t) (xR t)) (sirRecoveredDrift δ (xI t))) (Ici 0) t ↔
      HasDerivWithinAt xI (sirInfectedDrift β W δ (xI t) (xR t)) (Ici 0) t ∧
        HasDerivWithinAt xR (sirRecoveredDrift δ (xI t)) (Ici 0) t := by
    intro t
    rw [hasDerivWithinAt_pi, hasDerivWithinAt_pi, hasDerivWithinAt_pi]
    refine ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun i ↦ h (Sum.inr i)⟩, ?_⟩
    rintro ⟨hI, hR⟩ (i | i)
    · exact hI i
    · exact hR i
  rw [isSystemTrajectory_iff, isNetworkedSIRTrajectory_iff]
  refine ⟨fun h ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun ⟨hSIR, hy⟩ t ht ↦ ⟨?_, ?_⟩⟩
  · have hd := (h t ht).1
    rw [systemDrift_sir_eq] at hd
    exact (hderiv_iff t).mp hd
  · have ho := (h t ht).2
    rwa [systemOutput_sir_eq] at ho
  · rw [systemDrift_sir_eq]
    exact (hderiv_iff t).mpr (hSIR t ht)
  · rw [systemOutput_sir_eq, hy t ht]

end NetworkedSIRModel

/-! ### 2. Observability of $(A, C)$, Observer Initialization, and Structural Infeasibility -/

section NetworkedSIRObservability

variable {V : Type*}

/-- Evaluation of $C v$ on a block vector $v = \begin{bmatrix} v_1 \\ v_2 \end{bmatrix}$:
$C \begin{bmatrix} v_1 \\ v_2 \end{bmatrix} = v_2$. -/
@[simp, grind =]
theorem sirMatrixC_mulVec [Fintype V] [DecidableEq V] (v₁ v₂ : V → ℝ) :
    sirMatrixC *ᵥ Sum.elim v₁ v₂ = v₂ := by
  simpa [systemOutput_def, sirState_def] using systemOutput_sir_eq v₁ v₂

/-- Evaluation of $(C A) v$ on a block vector $v = \begin{bmatrix} v_1 \\ v_2 \end{bmatrix}$:
$(C A) \begin{bmatrix} v_1 \\ v_2 \end{bmatrix} = D v_1 =
(\delta_i v_{1,i})_{i \in \mathcal{V}}$. -/
@[simp, grind =]
theorem sirMatrixC_mul_sirMatrixA_mulVec [Fintype V] [DecidableEq V]
    (β : V → ℝ) (W : Matrix V V ℝ) (δ : V → ℝ) (v₁ v₂ : V → ℝ) :
    (sirMatrixC * sirMatrixA β W δ) *ᵥ Sum.elim v₁ v₂ = fun i ↦ δ i * v₁ i := by
  rw [← Matrix.mulVec_mulVec, sirMatrixA, Matrix.fromBlocks_mulVec, sirMatrixC_mulVec]
  ext i
  simp [sirMatrixD, Matrix.mulVec_diagonal]

/-- **Observability of the networked SIR pair $(A, C)$ for nonvanishing recovery rates**:
if $\delta_i \ne 0$ for all $i \in \mathcal{V}$, then the two-step observability outputs $C v = 0$
and $C A v = 0$ already force $v = 0$, so $(A, C)$ is Kalman-observable
(`Matrix.IsObservable (sirMatrixA β W δ) sirMatrixC`). -/
theorem isObservable_sirMatrix_of_ne_zero [Fintype V] [DecidableEq V]
    (β : V → ℝ) (W : Matrix V V ℝ) {δ : V → ℝ} (hδ : ∀ i : V, δ i ≠ 0) :
    Matrix.IsObservable (sirMatrixA β W δ) sirMatrixC := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  let v₁ : V → ℝ := v ∘ Sum.inl
  let v₂ : V → ℝ := v ∘ Sum.inr
  have hv_eq : v = Sum.elim v₁ v₂ := (Sum.elim_comp_inl_inr v).symm
  have h0 : v₂ = 0 := by
    have h := hv 0
    rwa [pow_zero, Matrix.mul_one, hv_eq, sirMatrixC_mulVec] at h
  have h1 : v₁ = 0 := by
    have h := hv 1
    rw [pow_one, hv_eq, sirMatrixC_mul_sirMatrixA_mulVec] at h
    ext i
    have hi : δ i * v₁ i = 0 := congrFun h i
    exact (mul_eq_zero.mp hi).resolve_left (hδ i)
  rw [hv_eq, h0, h1]
  ext (i | i) <;> rfl

/-- **Observability of the networked SIR pair $(A, C)$ under the paper's standing positivity
assumption $\delta_i > 0$** (Section 6, lines 405 and 425; note that distinctness of the recovery
rates $\delta_i$ is not required for observability). -/
theorem isObservable_sirMatrix_of_pos [Fintype V] [DecidableEq V]
    (β : V → ℝ) (W : Matrix V V ℝ) {δ : V → ℝ} (hδ : ∀ i : V, 0 < δ i) :
    Matrix.IsObservable (sirMatrixA β W δ) sirMatrixC :=
  isObservable_sirMatrix_of_ne_zero β W fun i ↦ (hδ i).ne'

/-- **PBH / Hautus detectability of the networked SIR pair $(A, C)$** under $\delta_i > 0$. -/
theorem isHautusDetectable_sirMatrix_of_pos [Fintype V] [DecidableEq V]
    (β : V → ℝ) (W : Matrix V V ℝ) {δ : V → ℝ} (hδ : ∀ i : V, 0 < δ i) :
    IsHautusDetectable (sirMatrixA β W δ) sirMatrixC :=
  isHautusDetectable_of_isObservable (isObservable_sirMatrix_of_pos β W hδ)

/-- **Observer initialization identity $z(0) = -L y(0)$** (Section 6, line 436):
initializing the observer state as $z(0) = -L y(0)$ yields $\hat{x}(0) = 0$. -/
@[simp, grind =]
theorem observerEstimate_neg_mulVec_self {n_x n_y : Type*} [Fintype n_y]
    (L : Matrix n_x n_y ℝ) (y₀ : n_y → ℝ) :
    observerEstimate L (-(L *ᵥ y₀)) y₀ = 0 := by
  rw [observerEstimate_def, neg_add_cancel]

/-- **Observer initialization and initial error identity $z(0) = -L y(0)$** (Section 6, line 436):
initializing the observer state as $z(0) = -L y(0)$ yields $\hat{x}(0) = 0$ and initial estimation
error $\xi(0) = -x(0)$. -/
theorem observerEstimate_neg_mulVec {n_x n_y : Type*} [Fintype n_y]
    (L : Matrix n_x n_y ℝ) (y₀ : n_y → ℝ) (x₀ : n_x → ℝ) :
    observerEstimate L (-(L *ᵥ y₀)) y₀ = 0 ∧
      estimationError (observerEstimate L (-(L *ᵥ y₀)) y₀) x₀ = -x₀ := by
  refine ⟨observerEstimate_neg_mulVec_self L y₀, ?_⟩
  rw [observerEstimate_neg_mulVec_self, estimationError_def, zero_sub]

/-- **Orthogonality $C G = 0$ for the networked SIR matrices**:
$C = \begin{bmatrix} 0 & I_n \end{bmatrix}$ and $G = \begin{bmatrix} -I_n \\ 0 \end{bmatrix}$
satisfy $C G = 0$. -/
@[simp, grind =]
theorem sirMatrixC_mul_sirMatrixG [Fintype V] [DecidableEq V] :
    (sirMatrixC : Matrix V (V ⊕ V) ℝ) * (sirMatrixG : Matrix (V ⊕ V) V ℝ) = 0 := by
  ext i j
  simp [sirMatrixC, sirMatrixG, Matrix.mul_apply]

/-- For every observer gain $L$, the networked SIR observer matrix $N = I - L C$ satisfies
$N G = G$. -/
@[simp, grind =]
theorem observerMatrixN_mul_sirMatrixG [Fintype V] [DecidableEq V]
    (L : Matrix (V ⊕ V) V ℝ) :
    observerMatrixN (sirMatrixC : Matrix V (V ⊕ V) ℝ) L * sirMatrixG = sirMatrixG := by
  rw [observerMatrixN_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    sirMatrixC_mul_sirMatrixG, Matrix.mul_zero, sub_zero]

/-- For any nonempty finite node set $V$ and any observer gain $L$, $N G = G \ne 0$ for the
networked SIR matrices. -/
theorem observerMatrixN_mul_sirMatrixG_ne_zero [Fintype V] [DecidableEq V] [Nonempty V]
    (L : Matrix (V ⊕ V) V ℝ) :
    observerMatrixN (sirMatrixC : Matrix V (V ⊕ V) ℝ) L *
      (sirMatrixG : Matrix (V ⊕ V) V ℝ) ≠ 0 := by
  rw [observerMatrixN_mul_sirMatrixG]
  intro h
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hEntry := congrFun (congrFun h (Sum.inl v₀)) v₀
  simp [sirMatrixG] at hEntry

/-- **Exact infeasibility of Theorem 4 (Eq. (14)) for the Section 6 networked SIR model**:
for any nonempty finite node set $V$, any network parameters $(\beta, W, \delta)$, any $P > 0$,
any matrix $Q$, any observer gains $(J, K, L)$, any $\Lambda$, and any $\rho \in \mathbb{R}$,
Theorem 4's inequalities Eqs. (14a)–(14b) have **no** exact feasible solution. -/
theorem not_parameterFree_sirMatrix [Fintype V] [DecidableEq V] [Nonempty V]
    (β : V → ℝ) (W : Matrix V V ℝ) (δ : V → ℝ)
    {J L : Matrix (V ⊕ V) V ℝ} {K : Matrix (V ⊕ V) V ℝ}
    {P Q : Matrix (V ⊕ V) (V ⊕ V) ℝ}
    {Λ : Matrix ((V ⊕ V) ⊕ V) ((V ⊕ V) ⊕ V) ℝ} {ρ : ℝ}
    (hP : P.PosDef)
    (hPhiGam : (-(phiMatrix (observerMatrixM (sirMatrixA β W δ) sirMatrixC J L)
      (observerMatrixN sirMatrixC L) sirMatrixG P Q ρ +
      (gammaMatrix sirMatrixH sirMatrixC K)ᵀ * Λ *
        gammaMatrix sirMatrixH sirMatrixC K)).PosSemidef)
    (hΛρ : (Λ - ρ • (1 : Matrix ((V ⊕ V) ⊕ V) ((V ⊕ V) ⊕ V) ℝ)).PosSemidef) :
    False :=
  observerMatrixN_mul_sirMatrixG_ne_zero L
    (observerMatrixN_mul_eq_zero_of_parameterFree hP hPhiGam hΛρ)

/-- **Exact infeasibility of the boxed LMI Eq. (19) for the Section 6 networked SIR model**:
for any nonempty finite node set $V$, any network parameters $(\beta, W, \delta)$, any $P > 0$,
any $Q$, any gains $(J, K, L)$, any $\Lambda > 0$, and any $\rho > 0$, the boxed LMI
Eq. (19) has **no** exact feasible solution. -/
theorem not_parameterFree_boxed_lmi_sirMatrix [Fintype V] [DecidableEq V] [Nonempty V]
    (β : V → ℝ) (W : Matrix V V ℝ) (δ : V → ℝ)
    {J L : Matrix (V ⊕ V) V ℝ} {K : Matrix (V ⊕ V) V ℝ}
    {P Q : Matrix (V ⊕ V) (V ⊕ V) ℝ}
    {Λ : Matrix ((V ⊕ V) ⊕ V) ((V ⊕ V) ⊕ V) ℝ} {ρ : ℝ}
    (hP : P.PosDef) (hΛ : Λ.PosDef) (hρ : 0 < ρ)
    (hLMI₁ : (-Matrix.fromBlocks
      (phiMatrix (observerMatrixM (sirMatrixA β W δ) sirMatrixC J L)
        (observerMatrixN sirMatrixC L) sirMatrixG P Q ρ)
      (gammaMatrix sirMatrixH sirMatrixC K)ᵀ
      (gammaMatrix sirMatrixH sirMatrixC K) (-Λ⁻¹)).PosSemidef)
    (hLMI₂ : (ρ⁻¹ • (1 : Matrix ((V ⊕ V) ⊕ V) ((V ⊕ V) ⊕ V) ℝ) - Λ⁻¹).PosSemidef) :
    False :=
  observerMatrixN_mul_sirMatrixG_ne_zero L
    (observerMatrixN_mul_eq_zero_of_parameterFree_boxed_lmi hP hΛ hρ hLMI₁ hLMI₂)

end NetworkedSIRObservability

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

section IntendedDomainWitnesses

private lemma sum_elim_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (x u : m → ℝ) (y v : n → ℝ) :
    Sum.elim x y ⬝ᵥ Sum.elim u v = x ⬝ᵥ u + y ⬝ᵥ v := by
  simp [dotProduct]

/-- Susceptibility parameters $\beta = (1/2, 3/4) \in (0, 1)^2$ for a 2-node networked SIR
benchmark (Section 6, line 434). -/
noncomputable def sirTwoNodeBeta : Fin 2 → ℝ := ![1 / 2, 3 / 4]

/-- Bidirected weighted adjacency matrix $W \in (0, 2)^{2 \times 2}$ with self-loops for a 2-node
networked SIR benchmark (Section 6, line 434). -/
noncomputable def sirTwoNodeW : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 2], ![3 / 2, 1]]

/-- Distinct recovery rates $\delta = (1/3, 2/3) \in (0, 1)^2$ for a 2-node networked SIR
benchmark (Section 6, lines 425 and 434). -/
noncomputable def sirTwoNodeDelta : Fin 2 → ℝ := ![1 / 3, 2 / 3]

/-- **Multi-node networked SIR intended-domain witness**: the 2-node (`4`-state) networked SIR
system with parameters `sirTwoNodeBeta`, `sirTwoNodeW`, and `sirTwoNodeDelta` satisfies all
parameter-range assumptions $\beta_i \in (0, 1)$, $w_{ij} \in (0, 2)$, and distinct
$\delta_i \in (0, 1)$, and its linear pair $(A, C)$ is both Kalman-observable and PBH / Hautus
detectable. -/
theorem sir_two_node_observability_witness :
    (∀ i : Fin 2, 0 < sirTwoNodeBeta i ∧ sirTwoNodeBeta i < 1) ∧
      (∀ i j : Fin 2, 0 < sirTwoNodeW i j ∧ sirTwoNodeW i j < 2) ∧
      (∀ i : Fin 2, 0 < sirTwoNodeDelta i ∧ sirTwoNodeDelta i < 1) ∧
      Function.Injective sirTwoNodeDelta ∧
      Matrix.IsObservable (sirMatrixA sirTwoNodeBeta sirTwoNodeW sirTwoNodeDelta) sirMatrixC ∧
      IsHautusDetectable (sirMatrixA sirTwoNodeBeta sirTwoNodeW sirTwoNodeDelta) sirMatrixC := by
  have hβ : ∀ i : Fin 2, 0 < sirTwoNodeBeta i ∧ sirTwoNodeBeta i < 1 := by
    intro i
    fin_cases i <;> norm_num [sirTwoNodeBeta]
  have hW : ∀ i j : Fin 2, 0 < sirTwoNodeW i j ∧ sirTwoNodeW i j < 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [sirTwoNodeW]
  have hδ : ∀ i : Fin 2, 0 < sirTwoNodeDelta i ∧ sirTwoNodeDelta i < 1 := by
    intro i
    fin_cases i <;> norm_num [sirTwoNodeDelta]
  have hinj : Function.Injective sirTwoNodeDelta := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · norm_num [sirTwoNodeDelta] at hij
    · norm_num [sirTwoNodeDelta] at hij
    · rfl
  refine ⟨hβ, hW, hδ, hinj,
    isObservable_sirMatrix_of_pos sirTwoNodeBeta sirTwoNodeW (fun i ↦ (hδ i).1),
    isHautusDetectable_sirMatrix_of_pos sirTwoNodeBeta sirTwoNodeW (fun i ↦ (hδ i).1)⟩

/-- **Joint satisfiability witness for Section 4 (Theorems 2 & 3 and Exponential ARI)**:
on `Fin 2` ($\mathbb{R}^2$), with $A = -2 I_2$, $G = I_2$, $H = I_2$, $C = I_2$, $P = I_2 > 0$,
$Q = \frac{1}{4} I_2 > 0$, gains $J = 0, L = 0, K = \frac{1}{2} I_2$, and map
$f(u) = \frac{1}{2} u$ ($\ell = 1/2$), the hypotheses of Assumption 1, Theorem 2, the exponential
Lipschitz ARI Eq. (10) ($\alpha = 1/2$), Assumption 2, and Theorem 3 are all simultaneously
satisfied. -/
theorem parameterized_design_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let J : Matrix (Fin 2) (Fin 2) ℝ := 0
    let K : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ (1 / 2 : ℝ) • u
    IsLipschitzNonlinearity f (1 / 2) ∧
      IsQuadraticallyBounded f Q ∧
      P.PosDef ∧
      (-ariLipschitzMatrix A G H C J K L P (1 / 2)).PosDef ∧
      (-ariLipschitzExpMatrix A G H C J K L P (1 / 2) (1 / 2)).PosDef ∧
      (-ariQuadBoundedMatrix A G H C J K L P Q).PosDef := by
  dsimp only
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hQ : ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hlip : IsLipschitzNonlinearity (fun u : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • u) (1 / 2) := by
    rw [isLipschitzNonlinearity_iff]
    refine ⟨by norm_num, fun u v ↦ ?_⟩
    rw [← smul_sub, euclidNorm_smul]
    norm_num
  have hqb : IsQuadraticallyBounded (fun u : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • u)
      ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [isQuadraticallyBounded_iff]
    refine ⟨hQ, fun u v ↦ ?_⟩
    rw [← smul_sub, euclidNorm_smul, mul_pow, euclidNorm_sq, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    norm_num
  have hM : observerMatrixM ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [observerMatrixM_def]
  have hN : observerMatrixN (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp [observerMatrixN_def]
  have hHKC : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • 1 * 1 =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]; norm_num
  have hari_eq : -ariLipschitzMatrix ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ((1 / 2 : ℝ) • 1)
      0 1 (1 / 2) = (47 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [ariLipschitzMatrix_def, hM, hN, hHKC]
    ext i j
    by_cases hij : i = j <;> simp [hij]; norm_num
  have hari_exp_eq : -ariLipschitzExpMatrix ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ((1 / 2 : ℝ) • 1)
      0 1 (1 / 2) (1 / 2) = (31 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [ariLipschitzExpMatrix_eq_add, neg_add, hari_eq]
    ext i j
    by_cases hij : i = j <;> simp [hij]; norm_num
  have hari_qb_eq : -ariQuadBoundedMatrix ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ((1 / 2 : ℝ) • 1)
      0 1 ((1 / 4 : ℝ) • 1) = (47 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [ariQuadBoundedMatrix_def, hM, hN, hHKC]
    ext i j
    by_cases hij : i = j <;> simp [hij]; norm_num
  refine ⟨hlip, hqb, hP, ?_, ?_, ?_⟩
  · rw [hari_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  · rw [hari_exp_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  · rw [hari_qb_eq]
    exact Matrix.PosDef.one.smul (by norm_num)

/-- **Joint satisfiability witness for Section 5 (Theorem 4, Boxed LMI Eq. (19),
Corollary 4.1, and Corollary 4.2, full-output case)**:
on `Fin 2` ($\mathbb{R}^2$), with $A = -I_2$, $G = I_2$, $H = I_2$, $C = I_2$, gains $L = I_2$,
$J = 2 I_2$, $K = \frac{1}{2} I_2$, positive definite Lyapunov matrices $P = \frac{1}{2} I_2 > 0$,
$Q = \frac{1}{2} I_2 > 0$, parameters $\rho = 1 > 0$, $\alpha = \frac{1}{2} > 0$, and
$\Lambda = I_4$, all hypotheses of Theorem 4, the boxed LMI Eq. (19), Corollary 4.1
($Q \ge \alpha P > 0$), and Corollary 4.2 ($Q \ge \alpha I_2$ and $0 < P \le I_2$)
are jointly satisfied for any nonlinearity $f$. -/
theorem parameterFree_design_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let J : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let K : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Λ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := 1
    let ρ : ℝ := 1
    let α : ℝ := 1 / 2
    P.PosDef ∧
      Q.PosDef ∧
      Λ.PosDef ∧
      0 < ρ ∧
      0 < α ∧
      (Q - α • P).PosSemidef ∧
      (Q - α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - P).PosSemidef ∧
      (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ +
        (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef ∧
      (Λ - ρ • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)).PosSemidef ∧
      (-Matrix.fromBlocks
        (phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ)
        (gammaMatrix H C K)ᵀ (gammaMatrix H C K) (-Λ⁻¹)).PosSemidef ∧
      (ρ⁻¹ • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) - Λ⁻¹).PosSemidef := by
  dsimp only
  have hP : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hQ : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hΛ : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hQP : (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef := by
    have heq : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]; norm_num
    rw [heq]
    exact (Matrix.PosDef.one.smul (by norm_num)).posSemidef
  have hQI : (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  have hPI : ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]; norm_num
    rw [heq]
    exact hP.posSemidef
  have hM : observerMatrixM (-(1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1 =
      (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [observerMatrixM_def]
  have hN : observerMatrixN (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    simp [observerMatrixN_def]
  have hHKC : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • 1 * 1 =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]; norm_num
  have hPhiGam_eq : -(phiMatrix (observerMatrixM (-(1 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1)
        (observerMatrixN (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) 1 +
      (gammaMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 / 2 : ℝ) • 1))ᵀ * 1 *
        gammaMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((1 / 2 : ℝ) • 1)) =
      Matrix.fromBlocks ((5 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 0 := by
    rw [Matrix.mul_one, hM, hN, phiMatrix_def, gammaMatrix_def, hHKC,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.fromBlocks_neg]
    congr 1
    · ext i j
      by_cases hij : i = j <;> simp [hij]; norm_num
    · simp
    · simp
    · simp
  have hPhiGam : (-(phiMatrix (observerMatrixM (-(1 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1)
        (observerMatrixN (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) 1 +
      (gammaMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 / 2 : ℝ) • 1))ᵀ * 1 *
        gammaMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((1 / 2 : ℝ) • 1))).PosSemidef := by
    rw [hPhiGam_eq]
    have hHerm : (Matrix.fromBlocks ((5 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
      change (Matrix.fromBlocks ((5 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = _
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.transpose_zero]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun z ↦ ?_⟩
    let x : Fin 2 → ℝ := z ∘ Sum.inl
    let y : Fin 2 → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim x y := (Sum.elim_comp_inl_inr z).symm
    rw [hz_eq]
    simp only [star_trivial, Matrix.fromBlocks_mulVec, sum_elim_dotProduct, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, dotProduct_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hx : 0 ≤ x ⬝ᵥ x := by
      rw [← euclidNorm_sq]
      exact sq_nonneg _
    linarith
  have hΛρ : ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) -
      (1 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)).PosSemidef := by
    rw [one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  have hboxed := (parameterFree_boxed_lmi_iff hΛ (by norm_num : (0 : ℝ) < 1)).mpr
    ⟨hPhiGam, hΛρ⟩
  exact ⟨hP, hQ, hΛ, by norm_num, by norm_num, hQP, hQI, hPI, hPhiGam, hΛρ, hboxed.1, hboxed.2⟩

/-- **Partial-output non-vacuity witness for Section 5 (Theorem 4, Boxed LMI Eq. (19),
Corollaries 4.1 & 4.2 with $n_y = 1 < 2 = n_x$ and $N \ne 0$)**:
on the coupled observable plant $A = \begin{bmatrix} -1 & 1 \\ 0 & -2 \end{bmatrix}$,
$G = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $H = I_2$, $C = \begin{bmatrix} 1 & 0 \end{bmatrix}$
(measuring only $x_1$), the observer gains $L = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$,
$J = \begin{bmatrix} 2 \\ 0 \end{bmatrix}$, $K = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$ give
$N = \mathrm{diag}(0, 1) \ne 0$ and $N G = 0$, while $P = Q = \frac{1}{2} I_2$, $\rho = 1$,
$\alpha = \frac{1}{2}$, and $\Lambda = I_3$ jointly satisfy observability of $(A, C)$,
Theorem 4 (Eq. (14)), the boxed LMI Eq. (19), Corollary 4.1, and Corollary 4.2. -/
theorem parameterFree_partial_output_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -2]]
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let J : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![2], ![0]]
    let K : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Λ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := 1
    let ρ : ℝ := 1
    let α : ℝ := 1 / 2
    Matrix.IsObservable A C ∧
      observerMatrixN C L ≠ 0 ∧
      observerMatrixN C L * G = 0 ∧
      P.PosDef ∧
      Q.PosDef ∧
      Λ.PosDef ∧
      0 < ρ ∧
      0 < α ∧
      (Q - α • P).PosSemidef ∧
      (Q - α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - P).PosSemidef ∧
      (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ +
        (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef ∧
      (Λ - ρ • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)).PosSemidef ∧
      (-Matrix.fromBlocks
        (phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ)
        (gammaMatrix H C K)ᵀ (gammaMatrix H C K) (-Λ⁻¹)).PosSemidef ∧
      (ρ⁻¹ • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) - Λ⁻¹).PosSemidef := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -2]]
  set G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set H : Matrix (Fin 2) (Fin 2) ℝ := 1
  set C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  set J : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![2], ![0]]
  set K : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  set Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  set Λ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := 1
  have hObs : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 : v 0 = 0 := by
      have := congrFun (hv 0) 0
      simpa [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have h1 : -v 0 + v 1 = 0 := by
      have := congrFun (hv 1) 0
      simpa [A, C, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    ext i
    fin_cases i
    · exact h0
    · change v 1 = 0
      linarith
  have hN_eq : observerMatrixN C L = Matrix.diagonal ![(0 : ℝ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [observerMatrixN_def, C, L]
  have hN_ne : observerMatrixN C L ≠ 0 := by
    rw [hN_eq]
    intro h
    have := congrFun (congrFun h 1) 1
    simp at this
  have hNG : observerMatrixN C L * G = 0 := by
    rw [hN_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_eq : observerMatrixM A C J L = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [observerMatrixM_def, A, C, J, L]
  have hHKC : H - K * C = Matrix.diagonal ![(0 : ℝ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, K, C]
  have hP : P.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hQ : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hΛ : Λ.PosDef := Matrix.PosDef.one
  have hQP : (Q - (1 / 2 : ℝ) • P).PosSemidef := by
    have heq : Q - (1 / 2 : ℝ) • P = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [P, Q, hij]; norm_num
    rw [heq]
    exact (Matrix.PosDef.one.smul (by norm_num)).posSemidef
  have hQI : (Q - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  have hPI : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - P).PosSemidef := by
    have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ) - P = P := by
      ext i j
      by_cases hij : i = j <;> simp [P, hij]; norm_num
    rw [heq]
    exact hP.posSemidef
  have hPhiGam_eq : -(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q 1 +
      (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K) =
      Matrix.fromBlocks (Matrix.diagonal ![(3 / 2 : ℝ), 1 / 2]) 0 0 0 := by
    have hPNG : P * observerMatrixN C L * G = 0 := by
      rw [Matrix.mul_assoc, hNG, Matrix.mul_zero]
    have hGNtP : Gᵀ * (observerMatrixN C L)ᵀ * P = 0 := by
      have hGtNt : Gᵀ * (observerMatrixN C L)ᵀ = 0 := by
        rw [← Matrix.transpose_mul, hNG, Matrix.transpose_zero]
      rw [hGtNt, Matrix.zero_mul]
    rw [show Λ = 1 from rfl, Matrix.mul_one, phiMatrix_def, hM_eq, hPNG, hGNtP,
      gammaMatrix_def, hHKC, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, Matrix.fromBlocks_neg]
    congr 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Q] <;> norm_num
    · simp
    · simp
    · simp
  have hPhiGam : (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q 1 +
      (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef := by
    rw [hPhiGam_eq]
    have hHerm : (Matrix.fromBlocks (Matrix.diagonal ![(3 / 2 : ℝ), 1 / 2])
        (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian := by
      change (Matrix.fromBlocks (Matrix.diagonal ![(3 / 2 : ℝ), 1 / 2])
        (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 (0 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ = _
      simp [Matrix.fromBlocks_transpose, Matrix.diagonal_transpose]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun z ↦ ?_⟩
    let x : Fin 2 → ℝ := z ∘ Sum.inl
    let y : Fin 1 → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim x y := (Sum.elim_comp_inl_inr z).symm
    rw [hz_eq]
    simp only [star_trivial, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [sum_elim_dotProduct, dotProduct_zero, add_zero]
    simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hΛρ : (Λ - (1 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)).PosSemidef := by
    rw [one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  have hboxed := (parameterFree_boxed_lmi_iff hΛ (by norm_num : (0 : ℝ) < 1)).mpr
    ⟨hPhiGam, hΛρ⟩
  exact ⟨hObs, hN_ne, hNG, hP, hQ, hΛ, by norm_num, by norm_num, hQP, hQI, hPI, hPhiGam, hΛρ,
    hboxed.1, hboxed.2⟩

end IntendedDomainWitnesses

end Papers.arxiv_2304_03687
