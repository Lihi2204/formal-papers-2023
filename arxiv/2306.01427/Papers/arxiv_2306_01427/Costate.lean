module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, A. V. Sangeetha, D. K. K.
   Vamsi, "A Study of Qualitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction: A Deterministic Approach", arXiv:2306.01427 (v1),
   https://arxiv.org/abs/2306.01427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2306_01427.Model

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Pontryagin Hamiltonian, Backward Co-State System, and Displayed-Formula Reconciliation

This module formalizes the Pontryagin Hamiltonian, state and co-state differential systems,
vanishing of the six cytokine co-state variables, and reconciliation of the displayed co-state
formulas from Section 5.1 (Eq. (12)–(15)) of Nayak, Sangeetha, and Vamsi, `arXiv:2306.01427v1`, in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_01427.hamiltonian`, `Papers.arxiv_2306_01427.contDiff_runningCost`,
  `Papers.arxiv_2306_01427.contDiff_hamiltonian`: Pontryagin Hamiltonian
  $\mathcal{H}(x, u, \lambda) = L(x, u) + \langle \lambda, f(x, u) \rangle$.
* `Papers.arxiv_2306_01427.costateRHS`,
  `Papers.arxiv_2306_01427.hasFDerivAt_hamiltonian_costate`,
  `Papers.arxiv_2306_01427.hasFDerivAt_hamiltonian_state`: exact co-state vector field
  $-\nabla_x \mathcal{H}$ and Fréchet/partial-derivative identities.
* `Papers.arxiv_2306_01427.IsCostateTrajectory`,
  `Papers.arxiv_2306_01427.existsUnique_costateTrajectory`,
  `Papers.arxiv_2306_01427.cytokine_costate_eq_zero`: backward Carathéodory co-state
  trajectories with zero terminal condition, global existence and uniqueness, and identical
  vanishing of all six cytokine co-state coordinates on `[0, T]`.
* `Papers.arxiv_2306_01427.paperDisplayedCostateRHS`,
  `Papers.arxiv_2306_01427.costateRHS_eq_paperDisplayedCostateRHS_iff`,
  `Papers.arxiv_2306_01427.exists_costateRHS_ne_paperDisplayedCostateRHS_clinical`,
  `Papers.arxiv_2306_01427.isCostateTrajectory_iff_paperDisplayed`: literal displayed co-state
  vector field, algebraic comparison, clinical pointwise discrepancy, and exact trajectory
  equivalence on `[0, T]`.

## Source correspondence

* `arXiv:2306.01427v1`, Section 5.1, Eq. (12): `hamiltonian`, `contDiff_hamiltonian`.
* `arXiv:2306.01427v1`, Section 5.1, Eq. (13)–(15) and terminal
  transversality $\lambda_i(T) = 0$: `costateRHS`, `hasFDerivAt_hamiltonian_costate`,
  `hasFDerivAt_hamiltonian_state`, `IsCostateTrajectory`, `existsUnique_costateTrajectory`,
  `cytokine_costate_eq_zero`, `paperDisplayedCostateRHS`,
  `costateRHS_eq_paperDisplayedCostateRHS_iff`,
  `exists_costateRHS_ne_paperDisplayedCostateRHS_clinical`,
  `isCostateTrajectory_iff_paperDisplayed`.

## Formalization Notes

* In `arXiv:2306.01427v1`, Section 5.1, Eq. (15), the displayed expression for $d\lambda_2/dt$
  omits the cytokine-inhibition term
  $+(\delta^{I_\gamma}_{T_\alpha} T_\alpha + \delta^{I_\gamma}_{I_{12}} I_{12} +
  \delta^{I_\gamma}_{I_{15}} I_{15} + \delta^{I_\gamma}_{I_{17}} I_{17}) \lambda_4$ arising from
  $-\partial \mathcal{H} / \partial I$, and the displayed expression for $d\lambda_4/dt$ writes
  $\mu_{I_\gamma} I \lambda_4$ in place of $\mu_{I_\gamma} \lambda_4$. While the vector fields
  differ pointwise off $\lambda_4 = 0$ (`exists_costateRHS_ne_paperDisplayedCostateRHS_clinical`),
  both backward co-state systems have $\lambda_4(t) = \dots = \lambda_9(t) = 0$ identically on
  $[0, T]$ from $\lambda(T) = 0$, so their co-state trajectories coincide identically on $[0, T]$
  (`isCostateTrajectory_iff_paperDisplayed`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2306_01427

/-! ### Pontryagin Hamiltonian -/

/-- Pontryagin Hamiltonian $\mathcal{H}(x, u, \lambda) = L(x, u) + \langle \lambda, f(x, u) \rangle$
of the controlled nine-compartment Type-I Lepra reaction model in normal form (cost multiplier
equal to $1$). -/
noncomputable def hamiltonian (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) : ℝ :=
  runningCost w x u + inner ℝ lam (stateRHS p x u)

/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    hamiltonian w p x u lam = runningCost w x u + inner ℝ lam (stateRHS p x u) := by rfl

@[simp, grind =] theorem hamiltonian_apply (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    hamiltonian w p x u lam = runningCost w x u + inner ℝ lam (stateRHS p x u) := by rfl

private lemma sum_fin_nine (g : Fin 9 → ℝ) :
    ∑ j : Fin 9, g j =
      g idxS + g idxI + g idxB + g idxIgamma + g idxTalpha +
        g idxI10 + g idxI12 + g idxI15 + g idxI17 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change g idxS + (g idxI + g idxB + g idxIgamma + g idxTalpha +
    g idxI10 + g idxI12 + g idxI15 + g idxI17) = _
  ring

/-- Coordinatewise expansion of `hamiltonian` as running cost plus the nine-compartment co-state
pairing. -/
theorem hamiltonian_eq_sum (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    hamiltonian w p x u lam =
      runningCost w x u + ∑ j : Fin 9, lam j * stateRHS p x u j := by
  rw [hamiltonian_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Joint $C^\infty$ smoothness of `(x, u) ↦ runningCost w x u` on `State × Control`. -/
theorem contDiff_runningCost (w : CostWeights) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ runningCost w q.1 q.2) := by
  have hx (i : Fin 9) : ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ q.1 i) :=
    ((EuclideanSpace.proj i : State →L[ℝ] ℝ).contDiff :
      ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj i : State → ℝ)).comp contDiff_fst
  have hu (k : Fin 8) : ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ q.2 k) :=
    contDiff_pi.mp contDiff_snd k
  simp only [runningCost_apply]
  fun_prop

/-- Joint $C^\infty$ smoothness of `(x, u, lam) ↦ hamiltonian w p x u lam`. -/
theorem contDiff_hamiltonian (w : CostWeights) (p : LepraParams) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control × State ↦ hamiltonian w p q.1 q.2.1 q.2.2) := by
  let Q := State × Control × State
  have hx (i : Fin 9) : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ q.1 i) :=
    ((EuclideanSpace.proj i : State →L[ℝ] ℝ).contDiff :
      ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj i : State → ℝ)).comp contDiff_fst
  have hu (k : Fin 8) : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ q.2.1 k) :=
    contDiff_pi.mp (contDiff_fst.comp contDiff_snd) k
  have hlam (i : Fin 9) : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ q.2.2 i) :=
    ((EuclideanSpace.proj i : State →L[ℝ] ℝ).contDiff :
      ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj i : State → ℝ)).comp
      (contDiff_snd.comp contDiff_snd)
  have hrc : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ runningCost w q.1 q.2.1) := by
    simp only [runningCost_apply]; fun_prop
  have hf (j : Fin 9) : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ stateRHS p q.1 q.2.1 j) := by
    fin_cases j
    · change ContDiff ℝ _ (fun q : Q ↦ stateRHS p q.1 q.2.1 idxS)
      simp only [stateRHS_idxS]; fun_prop
    · change ContDiff ℝ _ (fun q : Q ↦ stateRHS p q.1 q.2.1 idxI)
      simp only [stateRHS_idxI]; fun_prop
    · change ContDiff ℝ _ (fun q : Q ↦ stateRHS p q.1 q.2.1 idxB)
      simp only [stateRHS_idxB]; fun_prop
    · change ContDiff ℝ _ (fun q : Q ↦ stateRHS p q.1 q.2.1 idxIgamma)
      simp only [stateRHS_idxIgamma]; fun_prop
    · change ContDiff ℝ _ (fun q : Q ↦ stateRHS p q.1 q.2.1 idxTalpha)
      simp only [stateRHS_idxTalpha]; fun_prop
    · change ContDiff ℝ _ (fun q : Q ↦ stateRHS p q.1 q.2.1 idxI10)
      simp only [stateRHS_idxI10]; fun_prop
    · change ContDiff ℝ _ (fun q : Q ↦ stateRHS p q.1 q.2.1 idxI12)
      simp only [stateRHS_idxI12]; fun_prop
    · change ContDiff ℝ _ (fun q : Q ↦ stateRHS p q.1 q.2.1 idxI15)
      simp only [stateRHS_idxI15]; fun_prop
    · change ContDiff ℝ _ (fun q : Q ↦ stateRHS p q.1 q.2.1 idxI17)
      simp only [stateRHS_idxI17]; fun_prop
  have heq : (fun q : Q ↦ hamiltonian w p q.1 q.2.1 q.2.2) =
      fun q : Q ↦ runningCost w q.1 q.2.1 + ∑ j : Fin 9, q.2.2 j * stateRHS p q.1 q.2.1 j :=
    funext fun q ↦ hamiltonian_eq_sum w p q.1 q.2.1 q.2.2
  rw [heq]; exact hrc.add (ContDiff.sum fun j _ ↦ (hlam j).mul (hf j))

/-! ### Exact co-state vector field and Hamiltonian derivative system -/

/-- Exact co-state right-hand side $-\nabla_x \mathcal{H}(x, u, \lambda)$ of the controlled
nine-compartment Type-I Lepra reaction model. -/
def costateRHS (p : LepraParams) (x : State) (u : Control) (lam : State) : State :=
  mkState
    ((p.beta * x idxB + p.mu1 + p.gamma + u ctrlD11 + u ctrlD21 - u ctrlD31) * lam idxS -
      p.beta * x idxB * lam idxI)
    ((p.mu1 + p.delta + u ctrlD12 + u ctrlD22) * lam idxI -
      (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * lam idxB -
      (p.alphaIgamma - (p.deltaIgammaTalpha * x idxTalpha + p.deltaIgammaI12 * x idxI12 +
        p.deltaIgammaI15 * x idxI15 + p.deltaIgammaI17 * x idxI17)) * lam idxIgamma -
      p.betaTalpha * x idxIgamma * lam idxTalpha - p.alphaI10 * lam idxI10 -
      p.betaI12 * x idxIgamma * lam idxI12 - p.betaI15 * x idxIgamma * lam idxI15 -
      p.betaI17 * x idxIgamma * lam idxI17 - 1)
    (p.beta * x idxS * lam idxS - p.beta * x idxS * lam idxI +
      (p.y + p.mu2 + (u ctrlD13) ^ 2) * lam idxB - 1)
    (p.muIgamma * lam idxIgamma - p.betaTalpha * x idxI * lam idxTalpha +
      p.deltaI10Igamma * lam idxI10 - p.betaI12 * x idxI * lam idxI12 -
      p.betaI15 * x idxI * lam idxI15 - p.betaI17 * x idxI * lam idxI17)
    (p.deltaIgammaTalpha * x idxI * lam idxIgamma + p.muTalpha * lam idxTalpha)
    (p.muI10 * lam idxI10)
    (p.deltaIgammaI12 * x idxI * lam idxIgamma + p.muI12 * lam idxI12)
    (p.deltaIgammaI15 * x idxI * lam idxIgamma + p.muI15 * lam idxI15)
    (p.deltaIgammaI17 * x idxI * lam idxIgamma + p.muI17 * lam idxI17)

/-- Definitional unfolding of `costateRHS`. -/
theorem costateRHS_def (p : LepraParams) (x : State) (u : Control) (lam : State) :
    costateRHS p x u lam = mkState
      ((p.beta * x idxB + p.mu1 + p.gamma + u ctrlD11 + u ctrlD21 - u ctrlD31) * lam idxS -
        p.beta * x idxB * lam idxI)
      ((p.mu1 + p.delta + u ctrlD12 + u ctrlD22) * lam idxI -
        (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * lam idxB -
        (p.alphaIgamma - (p.deltaIgammaTalpha * x idxTalpha + p.deltaIgammaI12 * x idxI12 +
          p.deltaIgammaI15 * x idxI15 + p.deltaIgammaI17 * x idxI17)) * lam idxIgamma -
        p.betaTalpha * x idxIgamma * lam idxTalpha - p.alphaI10 * lam idxI10 -
        p.betaI12 * x idxIgamma * lam idxI12 - p.betaI15 * x idxIgamma * lam idxI15 -
        p.betaI17 * x idxIgamma * lam idxI17 - 1)
      (p.beta * x idxS * lam idxS - p.beta * x idxS * lam idxI +
        (p.y + p.mu2 + (u ctrlD13) ^ 2) * lam idxB - 1)
      (p.muIgamma * lam idxIgamma - p.betaTalpha * x idxI * lam idxTalpha +
        p.deltaI10Igamma * lam idxI10 - p.betaI12 * x idxI * lam idxI12 -
        p.betaI15 * x idxI * lam idxI15 - p.betaI17 * x idxI * lam idxI17)
      (p.deltaIgammaTalpha * x idxI * lam idxIgamma + p.muTalpha * lam idxTalpha)
      (p.muI10 * lam idxI10)
      (p.deltaIgammaI12 * x idxI * lam idxIgamma + p.muI12 * lam idxI12)
      (p.deltaIgammaI15 * x idxI * lam idxIgamma + p.muI15 * lam idxI15)
      (p.deltaIgammaI17 * x idxI * lam idxIgamma + p.muI17 * lam idxI17) := by rfl

@[simp, grind =] theorem costateRHS_idxS (p : LepraParams) (x : State) (u : Control) (lam : State) :
    costateRHS p x u lam idxS =
      (p.beta * x idxB + p.mu1 + p.gamma + u ctrlD11 + u ctrlD21 - u ctrlD31) * lam idxS -
        p.beta * x idxB * lam idxI := by rfl

@[simp, grind =] theorem costateRHS_idxI (p : LepraParams) (x : State) (u : Control) (lam : State) :
    costateRHS p x u lam idxI =
      (p.mu1 + p.delta + u ctrlD12 + u ctrlD22) * lam idxI -
        (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * lam idxB -
        (p.alphaIgamma - (p.deltaIgammaTalpha * x idxTalpha + p.deltaIgammaI12 * x idxI12 +
          p.deltaIgammaI15 * x idxI15 + p.deltaIgammaI17 * x idxI17)) * lam idxIgamma -
        p.betaTalpha * x idxIgamma * lam idxTalpha - p.alphaI10 * lam idxI10 -
        p.betaI12 * x idxIgamma * lam idxI12 - p.betaI15 * x idxIgamma * lam idxI15 -
        p.betaI17 * x idxIgamma * lam idxI17 - 1 := by rfl

@[simp, grind =] theorem costateRHS_idxB (p : LepraParams) (x : State) (u : Control) (lam : State) :
    costateRHS p x u lam idxB =
      p.beta * x idxS * lam idxS - p.beta * x idxS * lam idxI +
        (p.y + p.mu2 + (u ctrlD13) ^ 2) * lam idxB - 1 := by rfl

@[simp, grind =]
theorem costateRHS_idxIgamma (p : LepraParams) (x : State) (u : Control) (lam : State) :
    costateRHS p x u lam idxIgamma =
      p.muIgamma * lam idxIgamma - p.betaTalpha * x idxI * lam idxTalpha +
        p.deltaI10Igamma * lam idxI10 - p.betaI12 * x idxI * lam idxI12 -
        p.betaI15 * x idxI * lam idxI15 - p.betaI17 * x idxI * lam idxI17 := by rfl

@[simp, grind =]
theorem costateRHS_idxTalpha (p : LepraParams) (x : State) (u : Control) (lam : State) :
    costateRHS p x u lam idxTalpha =
      p.deltaIgammaTalpha * x idxI * lam idxIgamma + p.muTalpha * lam idxTalpha := by rfl

@[simp, grind =]
theorem costateRHS_idxI10 (p : LepraParams) (x : State) (u : Control) (lam : State) :
    costateRHS p x u lam idxI10 = p.muI10 * lam idxI10 := by rfl

@[simp, grind =]
theorem costateRHS_idxI12 (p : LepraParams) (x : State) (u : Control) (lam : State) :
    costateRHS p x u lam idxI12 =
      p.deltaIgammaI12 * x idxI * lam idxIgamma + p.muI12 * lam idxI12 := by rfl

@[simp, grind =]
theorem costateRHS_idxI15 (p : LepraParams) (x : State) (u : Control) (lam : State) :
    costateRHS p x u lam idxI15 =
      p.deltaIgammaI15 * x idxI * lam idxIgamma + p.muI15 * lam idxI15 := by rfl

@[simp, grind =]
theorem costateRHS_idxI17 (p : LepraParams) (x : State) (u : Control) (lam : State) :
    costateRHS p x u lam idxI17 =
      p.deltaIgammaI17 * x idxI * lam idxIgamma + p.muI17 * lam idxI17 := by rfl

/-- Joint $C^\infty$ smoothness of `(x, u, lam) ↦ costateRHS p x u lam`. -/
theorem contDiff_costateRHS (p : LepraParams) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2) := by
  have heq : (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2) =
      (EuclideanSpace.equiv (Fin 9) ℝ).symm ∘
        fun q : State × Control × State ↦ fun j : Fin 9 ↦ costateRHS p q.1 q.2.1 q.2.2 j := by
    ext q j; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 9) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  have hx (i : Fin 9) : ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control × State ↦ q.1 i) :=
    ((EuclideanSpace.proj i : State →L[ℝ] ℝ).contDiff :
      ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj i : State → ℝ)).comp contDiff_fst
  have hu (k : Fin 8) : ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control × State ↦ q.2.1 k) :=
    contDiff_pi.mp (contDiff_fst.comp contDiff_snd) k
  have hlam (i : Fin 9) : ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control × State ↦ q.2.2 i) :=
    ((EuclideanSpace.proj i : State →L[ℝ] ℝ).contDiff :
      ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj i : State → ℝ)).comp
      (contDiff_snd.comp contDiff_snd)
  fin_cases j
  · change ContDiff ℝ _ (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2 idxS)
    simp only [costateRHS_idxS]; fun_prop
  · change ContDiff ℝ _ (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2 idxI)
    simp only [costateRHS_idxI]; fun_prop
  · change ContDiff ℝ _ (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2 idxB)
    simp only [costateRHS_idxB]; fun_prop
  · change ContDiff ℝ _ (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2 idxIgamma)
    simp only [costateRHS_idxIgamma]; fun_prop
  · change ContDiff ℝ _ (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2 idxTalpha)
    simp only [costateRHS_idxTalpha]; fun_prop
  · change ContDiff ℝ _ (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2 idxI10)
    simp only [costateRHS_idxI10]; fun_prop
  · change ContDiff ℝ _ (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2 idxI12)
    simp only [costateRHS_idxI12]; fun_prop
  · change ContDiff ℝ _ (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2 idxI15)
    simp only [costateRHS_idxI15]; fun_prop
  · change ContDiff ℝ _ (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2 idxI17)
    simp only [costateRHS_idxI17]; fun_prop

/-- Joint continuity of `(x, u, lam) ↦ costateRHS p x u lam`. -/
theorem continuous_costateRHS (p : LepraParams) :
    Continuous (fun q : State × Control × State ↦ costateRHS p q.1 q.2.1 q.2.2) :=
  (contDiff_costateRHS p).continuous

/-- Fréchet derivative of the Hamiltonian with respect to the co-state vector $\lambda$ equals
inner-product pairing with the state vector field $f(x, u)$. -/
theorem hasFDerivAt_hamiltonian_costate (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    HasFDerivAt (fun l ↦ hamiltonian w p x u l) (innerSL ℝ (stateRHS p x u)) lam := by
  have hsymm : (fun l : State ↦ hamiltonian w p x u l) =
      fun l : State ↦ runningCost w x u + inner ℝ (stateRHS p x u) l := by
    ext l
    rw [hamiltonian_apply, real_inner_comm]
  rw [hsymm]
  exact ((innerSL ℝ (stateRHS p x u)).hasFDerivAt.const_add (runningCost w x u))

private lemma hasDerivAt_add_single_zero (z : State) (j : Fin 9) :
    HasDerivAt (fun r : ℝ ↦ z + r • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
  refine (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
    z).congr_deriv ?_
  rw [one_smul]

/-- Coordinatewise partial derivative of the Hamiltonian with respect to the $j$-th co-state
coordinate $\lambda_j$ recovers the $j$-th state velocity $f_j(x, u)$. -/
theorem hasDerivAt_hamiltonian_costate_coord (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) (j : Fin 9) :
    HasDerivAt (fun r : ℝ ↦ hamiltonian w p x u (lam + r • EuclideanSpace.single j 1))
      (stateRHS p x u j) 0 := by
  have hbase : HasFDerivAt (fun l : State ↦ hamiltonian w p x u l)
      (innerSL ℝ (stateRHS p x u)) (lam + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact hasFDerivAt_hamiltonian_costate w p x u lam
  refine (hbase.comp_hasDerivAt 0 (hasDerivAt_add_single_zero lam j)).congr_deriv ?_
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]

private lemma hamiltonian_taylor_state (w : CostWeights) (p : LepraParams)
    (y x : State) (u : Control) (l : State) :
    hamiltonian w p y u l - hamiltonian w p x u l + inner ℝ (costateRHS p x u l) (y - x) =
      p.beta * (l idxI - l idxS) * (y idxS - x idxS) * (y idxB - x idxB) -
        l idxIgamma * (p.deltaIgammaTalpha * (y idxTalpha - x idxTalpha) +
          p.deltaIgammaI12 * (y idxI12 - x idxI12) + p.deltaIgammaI15 * (y idxI15 - x idxI15) +
          p.deltaIgammaI17 * (y idxI17 - x idxI17)) * (y idxI - x idxI) +
        (p.betaTalpha * l idxTalpha + p.betaI12 * l idxI12 + p.betaI15 * l idxI15 +
          p.betaI17 * l idxI17) * (y idxIgamma - x idxIgamma) * (y idxI - x idxI) := by
  simp only [hamiltonian_apply, runningCost_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, sum_fin_nine, PiLp.sub_apply, stateRHS_idxS, stateRHS_idxI,
    stateRHS_idxB, stateRHS_idxIgamma, stateRHS_idxTalpha, stateRHS_idxI10, stateRHS_idxI12,
    stateRHS_idxI15, stateRHS_idxI17, costateRHS_idxS, costateRHS_idxI, costateRHS_idxB,
    costateRHS_idxIgamma, costateRHS_idxTalpha, costateRHS_idxI10, costateRHS_idxI12,
    costateRHS_idxI15, costateRHS_idxI17]
  ring

/-- Fréchet derivative of the Hamiltonian with respect to the state vector $x$ equals
$-\langle \mathrm{costateRHS}(x, u, \lambda), \cdot \rangle$. -/
theorem hasFDerivAt_hamiltonian_state (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    HasFDerivAt (fun y ↦ hamiltonian w p y u lam) (-innerSL ℝ (costateRHS p x u lam)) x := by
  rw [hasFDerivAt_iff_isLittleO]
  let K : ℝ := |p.beta * (lam idxI - lam idxS)| +
    |lam idxIgamma| * (|p.deltaIgammaTalpha| + |p.deltaIgammaI12| + |p.deltaIgammaI15| +
      |p.deltaIgammaI17|) +
    |p.betaTalpha * lam idxTalpha + p.betaI12 * lam idxI12 + p.betaI15 * lam idxI15 +
      p.betaI17 * lam idxI17|
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε (by linarith : 0 < K + 1))] with y hy
  have hyx_lt : ‖y - x‖ < ε / (K + 1) := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  have hK_le : K * ‖y - x‖ ≤ ε := by
    have h1 := (lt_div_iff₀ (by linarith : 0 < K + 1)).mp hyx_lt
    nlinarith [norm_nonneg (y - x)]
  have hcoord (j : Fin 9) : |y j - x j| ≤ ‖y - x‖ := by
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply]; exact PiLp.norm_apply_le (y - x) j
  simp only [neg_apply, innerSL_apply_apply, sub_neg_eq_add,
    hamiltonian_taylor_state, Real.norm_eq_abs]
  have h1 : |p.beta * (lam idxI - lam idxS) * (y idxS - x idxS) * (y idxB - x idxB)| ≤
      |p.beta * (lam idxI - lam idxS)| * ‖y - x‖ * ‖y - x‖ := by
    rw [abs_mul, abs_mul]; gcongr; exacts [hcoord idxS, hcoord idxB]
  have h2 : |lam idxIgamma * (p.deltaIgammaTalpha * (y idxTalpha - x idxTalpha) +
        p.deltaIgammaI12 * (y idxI12 - x idxI12) + p.deltaIgammaI15 * (y idxI15 - x idxI15) +
        p.deltaIgammaI17 * (y idxI17 - x idxI17)) * (y idxI - x idxI)| ≤
      |lam idxIgamma| * (|p.deltaIgammaTalpha| + |p.deltaIgammaI12| + |p.deltaIgammaI15| +
        |p.deltaIgammaI17|) * ‖y - x‖ * ‖y - x‖ := by
    rw [abs_mul, abs_mul]
    have hsum4 : |p.deltaIgammaTalpha * (y idxTalpha - x idxTalpha) +
        p.deltaIgammaI12 * (y idxI12 - x idxI12) + p.deltaIgammaI15 * (y idxI15 - x idxI15) +
        p.deltaIgammaI17 * (y idxI17 - x idxI17)| ≤
        (|p.deltaIgammaTalpha| + |p.deltaIgammaI12| + |p.deltaIgammaI15| +
          |p.deltaIgammaI17|) * ‖y - x‖ := by
      have ha := abs_add_le (p.deltaIgammaTalpha * (y idxTalpha - x idxTalpha) +
        p.deltaIgammaI12 * (y idxI12 - x idxI12) + p.deltaIgammaI15 * (y idxI15 - x idxI15))
        (p.deltaIgammaI17 * (y idxI17 - x idxI17))
      have hb := abs_add_le (p.deltaIgammaTalpha * (y idxTalpha - x idxTalpha) +
        p.deltaIgammaI12 * (y idxI12 - x idxI12)) (p.deltaIgammaI15 * (y idxI15 - x idxI15))
      have hc := abs_add_le (p.deltaIgammaTalpha * (y idxTalpha - x idxTalpha))
        (p.deltaIgammaI12 * (y idxI12 - x idxI12))
      simp only [abs_mul] at ha hb hc
      nlinarith [hcoord idxTalpha, hcoord idxI12, hcoord idxI15, hcoord idxI17,
        abs_nonneg p.deltaIgammaTalpha, abs_nonneg p.deltaIgammaI12,
        abs_nonneg p.deltaIgammaI15, abs_nonneg p.deltaIgammaI17]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsum4 (abs_nonneg _)) (hcoord idxI)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : |(p.betaTalpha * lam idxTalpha + p.betaI12 * lam idxI12 + p.betaI15 * lam idxI15 +
        p.betaI17 * lam idxI17) * (y idxIgamma - x idxIgamma) * (y idxI - x idxI)| ≤
      |p.betaTalpha * lam idxTalpha + p.betaI12 * lam idxI12 + p.betaI15 * lam idxI15 +
        p.betaI17 * lam idxI17| * ‖y - x‖ * ‖y - x‖ := by
    rw [abs_mul, abs_mul]; gcongr; exacts [hcoord idxIgamma, hcoord idxI]
  have htot : |p.beta * (lam idxI - lam idxS) * (y idxS - x idxS) * (y idxB - x idxB) -
      lam idxIgamma * (p.deltaIgammaTalpha * (y idxTalpha - x idxTalpha) +
        p.deltaIgammaI12 * (y idxI12 - x idxI12) + p.deltaIgammaI15 * (y idxI15 - x idxI15) +
        p.deltaIgammaI17 * (y idxI17 - x idxI17)) * (y idxI - x idxI) +
      (p.betaTalpha * lam idxTalpha + p.betaI12 * lam idxI12 + p.betaI15 * lam idxI15 +
        p.betaI17 * lam idxI17) * (y idxIgamma - x idxIgamma) * (y idxI - x idxI)| ≤
      K * ‖y - x‖ * ‖y - x‖ := by
    have htri1 := abs_add_le
      (p.beta * (lam idxI - lam idxS) * (y idxS - x idxS) * (y idxB - x idxB) -
        lam idxIgamma * (p.deltaIgammaTalpha * (y idxTalpha - x idxTalpha) +
          p.deltaIgammaI12 * (y idxI12 - x idxI12) + p.deltaIgammaI15 * (y idxI15 - x idxI15) +
          p.deltaIgammaI17 * (y idxI17 - x idxI17)) * (y idxI - x idxI))
      ((p.betaTalpha * lam idxTalpha + p.betaI12 * lam idxI12 + p.betaI15 * lam idxI15 +
        p.betaI17 * lam idxI17) * (y idxIgamma - x idxIgamma) * (y idxI - x idxI))
    have htri2 := abs_sub
      (p.beta * (lam idxI - lam idxS) * (y idxS - x idxS) * (y idxB - x idxB))
      (lam idxIgamma * (p.deltaIgammaTalpha * (y idxTalpha - x idxTalpha) +
        p.deltaIgammaI12 * (y idxI12 - x idxI12) + p.deltaIgammaI15 * (y idxI15 - x idxI15) +
        p.deltaIgammaI17 * (y idxI17 - x idxI17)) * (y idxI - x idxI))
    dsimp only [K]; linarith
  exact htot.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))

/-- Coordinatewise partial derivative of the Hamiltonian with respect to the $j$-th state
coordinate $x_j$ equals $-\mathrm{costateRHS}(x, u, \lambda)_j$. -/
theorem hasDerivAt_hamiltonian_state_coord (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) (j : Fin 9) :
    HasDerivAt (fun r : ℝ ↦ hamiltonian w p (x + r • EuclideanSpace.single j 1) u lam)
      (-costateRHS p x u lam j) 0 := by
  have hbase : HasFDerivAt (fun y : State ↦ hamiltonian w p y u lam)
      (-innerSL ℝ (costateRHS p x u lam)) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    rw [zero_smul, add_zero]; exact hasFDerivAt_hamiltonian_state w p x u lam
  refine (hbase.comp_hasDerivAt 0 (hasDerivAt_add_single_zero x j)).congr_deriv ?_
  rw [neg_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]

/-! ### Backward co-state trajectories, vanishing cytokine co-states, and displayed-formula
reconciliation -/

/-- Backward Carathéodory co-state trajectory on `[0, T]` with terminal transversality condition
`lamTraj T = 0`. -/
def IsCostateTrajectory (p : LepraParams) (T : ℝ) (xTraj : ℝ → State)
    (dCtrl : ℝ → Control) (lamTraj : ℝ → State) : Prop :=
  ContinuousOn lamTraj (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, lamTraj t = -∫ s in t..T, costateRHS p (xTraj s) (dCtrl s) (lamTraj s)

/-- Definitional unfolding of `IsCostateTrajectory`. -/
theorem isCostateTrajectory_def (p : LepraParams) (T : ℝ) (xTraj : ℝ → State)
    (dCtrl : ℝ → Control) (lamTraj : ℝ → State) :
    IsCostateTrajectory p T xTraj dCtrl lamTraj =
      (ContinuousOn lamTraj (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          lamTraj t = -∫ s in t..T, costateRHS p (xTraj s) (dCtrl s) (lamTraj s)) := by rfl

@[simp, grind =]
theorem isCostateTrajectory_iff (p : LepraParams) (T : ℝ) (xTraj : ℝ → State)
    (dCtrl : ℝ → Control) (lamTraj : ℝ → State) :
    IsCostateTrajectory p T xTraj dCtrl lamTraj ↔
      ContinuousOn lamTraj (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          lamTraj t = -∫ s in t..T, costateRHS p (xTraj s) (dCtrl s) (lamTraj s) := by rfl

/-- Every co-state trajectory satisfies the terminal transversality condition `lamTraj T = 0`
when `0 ≤ T`. -/
theorem IsCostateTrajectory.terminal {p : LepraParams} {T : ℝ} {xTraj : ℝ → State}
    {dCtrl : ℝ → Control} {lamTraj : ℝ → State}
    (hlam : IsCostateTrajectory p T xTraj dCtrl lamTraj) (hT : 0 ≤ T) :
    lamTraj T = 0 := by
  have h := hlam.2 T ⟨hT, le_rfl⟩; rw [intervalIntegral.integral_same, neg_zero] at h; exact h

private def costateHom (p : LepraParams) (x : State) (u : Control) (d : State) : State :=
  costateRHS p x u d - costateRHS p x u 0

private lemma continuous_costateRHS_state (p : LepraParams) (u : Control) (l : State) :
    Continuous (fun x : State ↦ costateRHS p x u l) := by
  have heq : (fun x : State ↦ costateRHS p x u l) =
      (EuclideanSpace.equiv (Fin 9) ℝ).symm ∘
        fun x : State ↦ fun j : Fin 9 ↦ costateRHS p x u l j := by
    ext x j; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
  have hx (i : Fin 9) : Continuous (fun x : State ↦ x i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous
  fin_cases j
  · change Continuous (fun x ↦ costateRHS p x u l idxS); simp only [costateRHS_idxS]; fun_prop
  · change Continuous (fun x ↦ costateRHS p x u l idxI); simp only [costateRHS_idxI]; fun_prop
  · change Continuous (fun x ↦ costateRHS p x u l idxB); simp only [costateRHS_idxB]; fun_prop
  · change Continuous (fun x ↦ costateRHS p x u l idxIgamma)
    simp only [costateRHS_idxIgamma]; fun_prop
  · change Continuous (fun x ↦ costateRHS p x u l idxTalpha)
    simp only [costateRHS_idxTalpha]; fun_prop
  · change Continuous (fun x ↦ costateRHS p x u l idxI10); simp only [costateRHS_idxI10]; fun_prop
  · change Continuous (fun x ↦ costateRHS p x u l idxI12); simp only [costateRHS_idxI12]; fun_prop
  · change Continuous (fun x ↦ costateRHS p x u l idxI15); simp only [costateRHS_idxI15]; fun_prop
  · change Continuous (fun x ↦ costateRHS p x u l idxI17); simp only [costateRHS_idxI17]; fun_prop

private lemma continuous_costateRHS_ctrl (p : LepraParams) (x : State) (l : State) :
    Continuous (fun u : Control ↦ costateRHS p x u l) := by
  have heq : (fun u : Control ↦ costateRHS p x u l) =
      (EuclideanSpace.equiv (Fin 9) ℝ).symm ∘
        fun u : Control ↦ fun j : Fin 9 ↦ costateRHS p x u l j := by ext u j; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
  have hu (k : Fin 8) : Continuous (fun u : Control ↦ u k) := continuous_apply k
  fin_cases j
  · change Continuous (fun u ↦ costateRHS p x u l idxS); simp only [costateRHS_idxS]; fun_prop
  · change Continuous (fun u ↦ costateRHS p x u l idxI); simp only [costateRHS_idxI]; fun_prop
  · change Continuous (fun u ↦ costateRHS p x u l idxB); simp only [costateRHS_idxB]; fun_prop
  · change Continuous (fun u ↦ costateRHS p x u l idxIgamma)
    simp only [costateRHS_idxIgamma]; fun_prop
  · change Continuous (fun u ↦ costateRHS p x u l idxTalpha)
    simp only [costateRHS_idxTalpha]; fun_prop
  · change Continuous (fun u ↦ costateRHS p x u l idxI10); simp only [costateRHS_idxI10]; fun_prop
  · change Continuous (fun u ↦ costateRHS p x u l idxI12); simp only [costateRHS_idxI12]; fun_prop
  · change Continuous (fun u ↦ costateRHS p x u l idxI15); simp only [costateRHS_idxI15]; fun_prop
  · change Continuous (fun u ↦ costateRHS p x u l idxI17); simp only [costateRHS_idxI17]; fun_prop

private lemma costateRHS_split_state_ctrl (p : LepraParams) (x : State) (u : Control) (l : State) :
    costateRHS p x u l = costateRHS p x 0 l + (costateRHS p 0 u l - costateRHS p 0 0 l) := by
  refine state_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, Pi.zero_apply,
      costateRHS_idxS, costateRHS_idxI, costateRHS_idxB, costateRHS_idxIgamma,
      costateRHS_idxTalpha, costateRHS_idxI10, costateRHS_idxI12, costateRHS_idxI15,
      costateRHS_idxI17] <;>
    ring

private lemma costateRHS_const_lam_meas_bound (p : LepraParams) {T : ℝ} {dMax : Control}
    {xTraj : ℝ → State} {dCtrl : ℝ → Control}
    (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax) (l : State) :
    AEStronglyMeasurable (fun t ↦ costateRHS p (xTraj t) (dCtrl t) l)
        (volume.restrict (Icc 0 T)) ∧
      ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ‖costateRHS p (xTraj t) (dCtrl t) l‖ ≤ M := by
  obtain ⟨hu_meas, hu_box⟩ := mem_admissibleControls_iff.mp hu
  have hx_part_cont : ContinuousOn (fun t ↦ costateRHS p (xTraj t) 0 l) (Icc 0 T) :=
    (continuous_costateRHS_state p 0 l).comp_continuousOn hx
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_part_cont
  have hu_part_cont : Continuous (fun u : Control ↦ costateRHS p 0 u l - costateRHS p 0 0 l) :=
    (continuous_costateRHS_ctrl p 0 l).sub continuous_const
  obtain ⟨Mu, hMu⟩ :=
    (isCompact_controlBox dMax).exists_bound_of_continuousOn hu_part_cont.continuousOn
  have heq : (fun t ↦ costateRHS p (xTraj t) (dCtrl t) l) =
      fun t ↦ costateRHS p (xTraj t) 0 l +
        (costateRHS p 0 (dCtrl t) l - costateRHS p 0 0 l) :=
    funext fun t ↦ costateRHS_split_state_ctrl p (xTraj t) (dCtrl t) l
  refine ⟨heq ▸ (hx_part_cont.aestronglyMeasurable measurableSet_Icc).add
    (hu_part_cont.comp_aestronglyMeasurable hu_meas),
    max Mx 0 + max Mu 0, add_nonneg (le_max_right Mx 0) (le_max_right Mu 0), fun t ht ↦ ?_⟩
  rw [costateRHS_split_state_ctrl]
  exact (norm_add_le _ _).trans (add_le_add ((hMx t ht).trans (le_max_left Mx 0))
    ((hMu (dCtrl t) (hu_box t ht)).trans (le_max_left Mu 0)))

private lemma costateHom_const_meas_bound (p : LepraParams) {T : ℝ} {dMax : Control}
    {xTraj : ℝ → State} {dCtrl : ℝ → Control}
    (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax) (d : State) :
    AEStronglyMeasurable (fun t ↦ costateHom p (xTraj t) (dCtrl t) d)
        (volume.restrict (Icc 0 T)) ∧
      ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ‖costateHom p (xTraj t) (dCtrl t) d‖ ≤ M := by
  obtain ⟨hm1, M1, hM1_nn, hM1⟩ := costateRHS_const_lam_meas_bound p hx hu d
  obtain ⟨hm0, M0, hM0_nn, hM0⟩ := costateRHS_const_lam_meas_bound p hx hu 0
  refine ⟨hm1.sub hm0, M1 + M0, add_nonneg hM1_nn hM0_nn, fun t ht ↦ ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hM1 t ht) (hM0 t ht))

private lemma costateRHS_sub_eq_sum_basis (p : LepraParams) (x : State) (u : Control)
    (l1 l2 : State) :
    costateRHS p x u l1 - costateRHS p x u l2 =
      ∑ i : Fin 9, (l1 i - l2 i) • costateHom p x u (EuclideanSpace.single i 1) := by
  have hsum_coord (j : Fin 9) :
      (∑ i : Fin 9, (l1 i - l2 i) • costateHom p x u (EuclideanSpace.single i 1)) j =
        ∑ i : Fin 9, (l1 i - l2 i) * costateHom p x u (EuclideanSpace.single i 1) j := by
    have h := map_sum (EuclideanSpace.proj j : State →L[ℝ] ℝ)
      (fun i : Fin 9 ↦ (l1 i - l2 i) • costateHom p x u (EuclideanSpace.single i 1)) Finset.univ
    exact h
  refine state_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · rw [PiLp.sub_apply, hsum_coord, sum_fin_nine]
    simp [costateHom, idxS_def, idxI_def, idxB_def, idxIgamma_def, idxTalpha_def, idxI10_def,
      idxI12_def, idxI15_def, idxI17_def]
    ring

private lemma costateRHS_eq_zero_add_sum_basis (p : LepraParams) (x : State) (u : Control)
    (l : State) :
    costateRHS p x u l =
      costateRHS p x u 0 +
        ∑ i : Fin 9, l i • costateHom p x u (EuclideanSpace.single i 1) := by
  have h := costateRHS_sub_eq_sum_basis p x u l 0
  simp only [PiLp.zero_apply, sub_zero] at h
  exact eq_add_of_sub_eq' h

/-- Integrability of `t ↦ costateRHS p (xTraj t) (dCtrl t) (lamTraj t)` on `[0, T]` for continuous
state and co-state curves and an admissible control curve. -/
theorem integrableOn_costateRHS (p : LepraParams) {T : ℝ} {dMax : Control}
    {xTraj lamTraj : ℝ → State} {dCtrl : ℝ → Control}
    (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax)
    (hlam : ContinuousOn lamTraj (Icc 0 T)) :
    IntegrableOn (fun t ↦ costateRHS p (xTraj t) (dCtrl t) (lamTraj t)) (Icc 0 T) := by
  have heq : (fun t ↦ costateRHS p (xTraj t) (dCtrl t) (lamTraj t)) =
      fun t ↦ costateRHS p (xTraj t) (dCtrl t) 0 +
        ∑ i : Fin 9, lamTraj t i • costateHom p (xTraj t) (dCtrl t) (EuclideanSpace.single i 1) :=
    funext fun t ↦ costateRHS_eq_zero_add_sum_basis p (xTraj t) (dCtrl t) (lamTraj t)
  rw [heq]
  obtain ⟨hm0, M0, _, hM0⟩ := costateRHS_const_lam_meas_bound p hx hu 0
  have hint0 : IntegrableOn (fun t ↦ costateRHS p (xTraj t) (dCtrl t) 0) (Icc 0 T) := by
    refine (integrableOn_const (C := M0) (hs := measure_Icc_lt_top.ne)).mono' hm0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hM0 t ht
  have hint_i (i : Fin 9) : IntegrableOn (fun t ↦
      lamTraj t i • costateHom p (xTraj t) (dCtrl t) (EuclideanSpace.single i 1)) (Icc 0 T) := by
    obtain ⟨hmi, Mi, _, hMi⟩ := costateHom_const_meas_bound p hx hu (EuclideanSpace.single i 1)
    obtain ⟨Ml, hMl⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam
    have hli_meas : AEStronglyMeasurable (fun t ↦ lamTraj t i) (volume.restrict (Icc 0 T)) :=
      ((EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.comp_continuousOn
        hlam).aestronglyMeasurable measurableSet_Icc
    refine (integrableOn_const (C := max Ml 0 * Mi) (hs := measure_Icc_lt_top.ne)).mono'
      (hli_meas.smul hmi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_smul]
    exact mul_le_mul ((PiLp.norm_apply_le (lamTraj t) i).trans
      ((hMl t ht).trans (le_max_left Ml 0))) (hMi t ht) (norm_nonneg _) (le_max_right Ml 0)
  have hsum_int : IntegrableOn (fun t ↦
      ∑ i : Fin 9, lamTraj t i • costateHom p (xTraj t) (dCtrl t) (EuclideanSpace.single i 1))
      (Icc 0 T) := by
    have hfn : (fun t ↦
        ∑ i : Fin 9, lamTraj t i • costateHom p (xTraj t) (dCtrl t) (EuclideanSpace.single i 1)) =
        ∑ i : Fin 9, fun t ↦
          lamTraj t i • costateHom p (xTraj t) (dCtrl t) (EuclideanSpace.single i 1) := by
      ext t j; simp
    rw [hfn]
    exact Finset.sum_induction _ (fun f : ℝ → State ↦ IntegrableOn f (Icc 0 T))
      (fun _ _ hf hg ↦ hf.add hg) integrableOn_zero fun i _ ↦ hint_i i
  exact hint0.add hsum_int

/-- Equivalence between `IsCostateTrajectory` and absolute continuity on `[0, T]` with terminal
condition `lamTraj T = 0` and almost-everywhere derivative `costateRHS`. -/
theorem isCostateTrajectory_iff_absolutelyContinuousOnInterval {p : LepraParams} {T : ℝ}
    {dMax : Control} {xTraj : ℝ → State} {dCtrl : ℝ → Control} {lamTraj : ℝ → State}
    (hT : 0 ≤ T) (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax) :
    IsCostateTrajectory p T xTraj dCtrl lamTraj ↔
      AbsolutelyContinuousOnInterval lamTraj 0 T ∧ lamTraj T = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt lamTraj (costateRHS p (xTraj t) (dCtrl t) (lamTraj t)) t := by
  constructor
  · intro hlam
    have hT0 : lamTraj T = 0 := hlam.terminal hT
    have hac :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        (x := lamTraj) hT (integrableOn_costateRHS p hx hu hlam.1)).mpr fun t ht ↦ by
        rw [hT0, zero_sub]; exact hlam.2 t ht
    exact ⟨hac.1, hT0, hac.2⟩
  · rintro ⟨hac, hT0, hderiv⟩
    have hcont : ContinuousOn lamTraj (Icc 0 T) := hac.continuousOn.mono (by rw [uIcc_of_le hT])
    have heq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        (x := lamTraj) hT (integrableOn_costateRHS p hx hu hcont)).mp ⟨hac, hderiv⟩
    refine ⟨hcont, fun t ht ↦ ?_⟩
    have ht_eq := heq t ht; rwa [hT0, zero_sub] at ht_eq

private lemma exists_caratheodoryLipschitzOn_costateRHS (p : LepraParams) {T : ℝ}
    {dMax : Control} {xTraj : ℝ → State} {dCtrl : ℝ → Control}
    (hT : 0 ≤ T) (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax) :
    ∃ L : ℝ, ODE.IsCaratheodoryLipschitzOn
      (fun t l ↦ costateRHS p (xTraj t) (dCtrl t) l) 0 T (fun _ ↦ L) := by
  have hcol (i : Fin 9) := (costateHom_const_meas_bound p hx hu (EuclideanSpace.single i 1)).2
  choose K hK_nn hK using hcol
  let L : ℝ := ∑ i : Fin 9, K i
  refine ⟨L, hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun i _ ↦ hK_nn i,
    fun l ↦ (costateRHS_const_lam_meas_bound p hx hu l).1,
    integrableOn_costateRHS p hx hu continuousOn_const, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht l1 l2
  rw [costateRHS_sub_eq_sum_basis]
  calc ‖∑ i : Fin 9, (l1 i - l2 i) • costateHom p (xTraj t) (dCtrl t)
        (EuclideanSpace.single i 1)‖
    _ ≤ ∑ i : Fin 9, ‖(l1 i - l2 i) • costateHom p (xTraj t) (dCtrl t)
          (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 9, K i * ‖l1 - l2‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, mul_comm]
        exact mul_le_mul (hK i t ht) (PiLp.norm_apply_le (l1 - l2) i) (norm_nonneg _) (hK_nn i)
    _ = L * ‖l1 - l2‖ := (Finset.sum_mul _ _ _).symm

/-- Global existence and uniqueness on `[0, T]` of the backward Carathéodory co-state trajectory
for any continuous state trajectory `xTraj` and admissible control `dCtrl`. -/
theorem existsUnique_costateTrajectory (p : LepraParams) {T : ℝ} {dMax : Control}
    {xTraj : ℝ → State} {dCtrl : ℝ → Control}
    (hT : 0 ≤ T) (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax) :
    ∃ lamTraj : ℝ → State, IsCostateTrajectory p T xTraj dCtrl lamTraj ∧
      ∀ lam2 : ℝ → State, IsCostateTrajectory p T xTraj dCtrl lam2 →
        EqOn lam2 lamTraj (Icc 0 T) := by
  obtain ⟨L, hf⟩ := exists_caratheodoryLipschitzOn_costateRHS p hT hx hu
  refine ⟨hf.backwardSol 0, ⟨hf.continuousOn_backwardSol 0, fun t ht ↦ ?_⟩, fun lam2 hlam2 ↦ ?_⟩
  · have h := hf.backwardSol_eq_sub_intervalIntegral 0 t ht; rwa [zero_sub] at h
  · refine hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hlam2.1 fun t ht ↦ ?_
    rw [zero_sub]; exact hlam2.2 t ht

private lemma coord_eq_neg_intervalIntegral {T : ℝ} {lamTraj rhs : ℝ → State}
    (hrhs_int : IntegrableOn rhs (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, lamTraj t = -∫ s in t..T, rhs s)
    {t : ℝ} (ht : t ∈ Icc 0 T) (j : Fin 9) :
    lamTraj t j = -∫ s in t..T, rhs s j := by
  have hint_iv : IntervalIntegrable rhs volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (hrhs_int.mono_set (Icc_subset_Icc_left ht.1))
  have hproj := (EuclideanSpace.proj j : State →L[ℝ] ℝ).intervalIntegral_comp_comm hint_iv
  have h := congrArg (EuclideanSpace.proj j : State →L[ℝ] ℝ) (hsol t ht)
  change lamTraj t j = _ at h; rw [map_neg] at h
  exact h.trans (congrArg Neg.neg hproj.symm)

private lemma abs_six_term_bound {a b c d e f : ℝ} :
    |a - b + c - d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  linarith [abs_sub (a - b + c - d - e) f, abs_sub (a - b + c - d) e,
    abs_sub (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]

private lemma cytokine_vanish_of_coeff (p : LepraParams) {T Ma : ℝ}
    {xTraj lamTraj rhs : ℝ → State} {a : ℝ → ℝ}
    (hMa : 0 ≤ Ma) (hx : ContinuousOn xTraj (Icc 0 T)) (hcont : ContinuousOn lamTraj (Icc 0 T))
    (hrhs_int : IntegrableOn rhs (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, lamTraj t = -∫ s in t..T, rhs s) (ha_le : ∀ s ∈ Icc 0 T, |a s| ≤ Ma)
    (hr4 : ∀ s ∈ Icc 0 T, rhs s idxIgamma =
      a s * lamTraj s idxIgamma - p.betaTalpha * xTraj s idxI * lamTraj s idxTalpha +
        p.deltaI10Igamma * lamTraj s idxI10 - p.betaI12 * xTraj s idxI * lamTraj s idxI12 -
        p.betaI15 * xTraj s idxI * lamTraj s idxI15 - p.betaI17 * xTraj s idxI * lamTraj s idxI17)
    (hr_rest : ∀ s ∈ Icc 0 T,
      rhs s idxTalpha = p.deltaIgammaTalpha * xTraj s idxI * lamTraj s idxIgamma +
        p.muTalpha * lamTraj s idxTalpha ∧
      rhs s idxI10 = p.muI10 * lamTraj s idxI10 ∧
      rhs s idxI12 = p.deltaIgammaI12 * xTraj s idxI * lamTraj s idxIgamma +
        p.muI12 * lamTraj s idxI12 ∧
      rhs s idxI15 = p.deltaIgammaI15 * xTraj s idxI * lamTraj s idxIgamma +
        p.muI15 * lamTraj s idxI15 ∧
      rhs s idxI17 = p.deltaIgammaI17 * xTraj s idxI * lamTraj s idxIgamma +
        p.muI17 * lamTraj s idxI17) :
    ∀ t ∈ Icc 0 T,
      lamTraj t idxIgamma = 0 ∧ lamTraj t idxTalpha = 0 ∧ lamTraj t idxI10 = 0 ∧
        lamTraj t idxI12 = 0 ∧ lamTraj t idxI15 = 0 ∧ lamTraj t idxI17 = 0 := by
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  let R : ℝ := max Mx 0
  have hR : 0 ≤ R := le_max_right Mx 0
  have hI_le : ∀ s ∈ Icc 0 T, |xTraj s idxI| ≤ R := fun s hs ↦ by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (xTraj s) idxI).trans ((hMx s hs).trans (le_max_left Mx 0))
  let c4 : ℝ := Ma + (|p.deltaIgammaTalpha| + |p.deltaIgammaI12| +
    |p.deltaIgammaI15| + |p.deltaIgammaI17|) * R
  let c5 : ℝ := |p.betaTalpha| * R + |p.muTalpha|
  let c6 : ℝ := |p.deltaI10Igamma| + |p.muI10|
  let c7 : ℝ := |p.betaI12| * R + |p.muI12|
  let c8 : ℝ := |p.betaI15| * R + |p.muI15|
  let c9 : ℝ := |p.betaI17| * R + |p.muI17|
  let K : ℝ := c4 + c5 + c6 + c7 + c8 + c9
  have hK_nn : 0 ≤ K := by dsimp only [K, c4, c5, c6, c7, c8, c9]; positivity
  let φ : ℝ → ℝ := fun s ↦
    |lamTraj s idxIgamma| + |lamTraj s idxTalpha| + |lamTraj s idxI10| +
      |lamTraj s idxI12| + |lamTraj s idxI15| + |lamTraj s idxI17|
  have hcoord_cont (j : Fin 9) : ContinuousOn (fun s ↦ |lamTraj s j|) (Icc 0 T) :=
    continuous_abs.comp_continuousOn
      ((EuclideanSpace.proj j : State →L[ℝ] ℝ).continuous.comp_continuousOn hcont)
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (((((hcoord_cont idxIgamma).add (hcoord_cont idxTalpha)).add (hcoord_cont idxI10)).add
      (hcoord_cont idxI12)).add (hcoord_cont idxI15)).add (hcoord_cont idxI17)
  have hrhs_j_abs_int (j : Fin 9) (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s ↦ |rhs s j|) volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (((EuclideanSpace.proj j : State →L[ℝ] ℝ).integrable_comp
        (hrhs_int.mono_set (Icc_subset_Icc_left ht.1))).norm)
  have hcoord_le (j : Fin 9) {t : ℝ} (ht : t ∈ Icc 0 T) :
      |lamTraj t j| ≤ ∫ s in t..T, |rhs s j| := by
    rw [coord_eq_neg_intervalIntegral hrhs_int hsol ht j, abs_neg, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le ht.2
      (Eventually.of_forall fun _ _ ↦ le_rfl) (hrhs_j_abs_int j t ht)
  have hbnd : ∀ s ∈ Icc 0 T,
      |rhs s idxIgamma| + |rhs s idxTalpha| + |rhs s idxI10| +
        |rhs s idxI12| + |rhs s idxI15| + |rhs s idxI17| ≤ K * φ s := by
    intro s hs
    have hIs := hI_le s hs; have has := ha_le s hs
    obtain ⟨he5, he6, he7, he8, he9⟩ := hr_rest s hs
    have h4 : |rhs s idxIgamma| ≤ Ma * |lamTraj s idxIgamma| +
        |p.betaTalpha| * R * |lamTraj s idxTalpha| + |p.deltaI10Igamma| * |lamTraj s idxI10| +
        |p.betaI12| * R * |lamTraj s idxI12| + |p.betaI15| * R * |lamTraj s idxI15| +
        |p.betaI17| * R * |lamTraj s idxI17| := by
      rw [hr4 s hs]; refine abs_six_term_bound.trans ?_; simp only [abs_mul]; gcongr
    have htwo {b m v : ℝ} {j : Fin 9}
        (he : v = b * xTraj s idxI * lamTraj s idxIgamma + m * lamTraj s j) :
        |v| ≤ |b| * R * |lamTraj s idxIgamma| + |m| * |lamTraj s j| := by
      rw [he]; refine (abs_add_le _ _).trans ?_; simp only [abs_mul]; gcongr
    have h5 := htwo (j := idxTalpha) he5
    have h6 : |rhs s idxI10| ≤ |p.muI10| * |lamTraj s idxI10| := by rw [he6, abs_mul]
    have h7 := htwo (j := idxI12) he7
    have h8 := htwo (j := idxI15) he8
    have h9 := htwo (j := idxI17) he9
    have hlin : |rhs s idxIgamma| + |rhs s idxTalpha| + |rhs s idxI10| +
        |rhs s idxI12| + |rhs s idxI15| + |rhs s idxI17| ≤
        c4 * |lamTraj s idxIgamma| + c5 * |lamTraj s idxTalpha| + c6 * |lamTraj s idxI10| +
          c7 * |lamTraj s idxI12| + c8 * |lamTraj s idxI15| + c9 * |lamTraj s idxI17| :=
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h4 h5) h6) h7) h8)
        h9).trans_eq (by dsimp only [c4, c5, c6, c7, c8, c9]; ring)
    have hc4 : 0 ≤ c4 := by dsimp only [c4]; positivity
    have hc5 : 0 ≤ c5 := by dsimp only [c5]; positivity
    have hc6 : 0 ≤ c6 := by dsimp only [c6]; positivity
    have hc7 : 0 ≤ c7 := by dsimp only [c7]; positivity
    have hc8 : 0 ≤ c8 := by dsimp only [c8]; positivity
    have hc9 : 0 ≤ c9 := by dsimp only [c9]; positivity
    calc |rhs s idxIgamma| + |rhs s idxTalpha| + |rhs s idxI10| +
          |rhs s idxI12| + |rhs s idxI15| + |rhs s idxI17|
      _ ≤ c4 * |lamTraj s idxIgamma| + c5 * |lamTraj s idxTalpha| + c6 * |lamTraj s idxI10| +
            c7 * |lamTraj s idxI12| + c8 * |lamTraj s idxI15| + c9 * |lamTraj s idxI17| := hlin
      _ ≤ K * |lamTraj s idxIgamma| + K * |lamTraj s idxTalpha| + K * |lamTraj s idxI10| +
            K * |lamTraj s idxI12| + K * |lamTraj s idxI15| + K * |lamTraj s idxI17| := by
          gcongr <;> dsimp only [K] <;> linarith
      _ = K * φ s := by dsimp only [φ]; ring
  have hgron : ∀ t ∈ Icc 0 T, φ t ≤ 0 + ∫ s in t..T, K * φ s := by
    intro t ht; rw [zero_add]
    have hi4 := hrhs_j_abs_int idxIgamma t ht; have hi5 := hrhs_j_abs_int idxTalpha t ht
    have hi6 := hrhs_j_abs_int idxI10 t ht; have hi7 := hrhs_j_abs_int idxI12 t ht
    have hi8 := hrhs_j_abs_int idxI15 t ht; have hi9 := hrhs_j_abs_int idxI17 t ht
    have hsum_int : (∫ s in t..T, |rhs s idxIgamma|) + (∫ s in t..T, |rhs s idxTalpha|) +
        (∫ s in t..T, |rhs s idxI10|) + (∫ s in t..T, |rhs s idxI12|) +
        (∫ s in t..T, |rhs s idxI15|) + (∫ s in t..T, |rhs s idxI17|) =
        ∫ s in t..T, (|rhs s idxIgamma| + |rhs s idxTalpha| + |rhs s idxI10| +
          |rhs s idxI12| + |rhs s idxI15| + |rhs s idxI17|) := by
      rw [← intervalIntegral.integral_add hi4 hi5,
        ← intervalIntegral.integral_add (hi4.add hi5) hi6,
        ← intervalIntegral.integral_add ((hi4.add hi5).add hi6) hi7,
        ← intervalIntegral.integral_add (((hi4.add hi5).add hi6).add hi7) hi8,
        ← intervalIntegral.integral_add ((((hi4.add hi5).add hi6).add hi7).add hi8) hi9]
    refine ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (hcoord_le idxIgamma ht) (hcoord_le idxTalpha ht)) (hcoord_le idxI10 ht))
      (hcoord_le idxI12 ht)) (hcoord_le idxI15 ht)) (hcoord_le idxI17 ht)).trans_eq
      hsum_int).trans ?_
    exact intervalIntegral.integral_mono_on ht.2
      (((((hi4.add hi5).add hi6).add hi7).add hi8).add hi9)
      (((hφ_cont.const_mul K).mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
      fun s hs ↦ hbnd s ⟨ht.1.trans hs.1, hs.2⟩
  have hle0 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hφ_cont
    (integrableOn_const (C := K) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hK_nn) hgron
  intro t ht
  have h0 : φ t ≤ 0 := by have h := hle0 t ht; rwa [zero_mul] at h
  dsimp only [φ] at h0
  have ha4 := abs_nonneg (lamTraj t idxIgamma); have ha5 := abs_nonneg (lamTraj t idxTalpha)
  have ha6 := abs_nonneg (lamTraj t idxI10); have ha7 := abs_nonneg (lamTraj t idxI12)
  have ha8 := abs_nonneg (lamTraj t idxI15); have ha9 := abs_nonneg (lamTraj t idxI17)
  exact ⟨abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith),
    abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith),
    abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith)⟩

/-- For any backward co-state trajectory on `[0, T]` along a continuous state trajectory and an
admissible control, all six cytokine co-state coordinates vanish identically on `[0, T]`. -/
theorem cytokine_costate_eq_zero {p : LepraParams} {T : ℝ} {dMax : Control}
    {xTraj : ℝ → State} {dCtrl : ℝ → Control} {lamTraj : ℝ → State}
    (_hT : 0 ≤ T) (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax)
    (hlam : IsCostateTrajectory p T xTraj dCtrl lamTraj) :
    ∀ t ∈ Icc 0 T,
      lamTraj t idxIgamma = 0 ∧ lamTraj t idxTalpha = 0 ∧ lamTraj t idxI10 = 0 ∧
        lamTraj t idxI12 = 0 ∧ lamTraj t idxI15 = 0 ∧ lamTraj t idxI17 = 0 :=
  cytokine_vanish_of_coeff p (Ma := |p.muIgamma|) (a := fun _ ↦ p.muIgamma)
    (abs_nonneg _) hx hlam.1 (integrableOn_costateRHS p hx hu hlam.1) hlam.2
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- Literal displayed co-state right-hand side from the source manuscript, differing from
`costateRHS` in `idxI` (omitting cytokine-inhibition terms multiplying $\lambda_4$) and in
`idxIgamma` (multiplying $\mu_{I_\gamma} \lambda_4$ by $I$). -/
def paperDisplayedCostateRHS (p : LepraParams) (x : State) (u : Control) (lam : State) : State :=
  mkState
    ((p.beta * x idxB + p.mu1 + p.gamma + u ctrlD11 + u ctrlD21 - u ctrlD31) * lam idxS -
      p.beta * x idxB * lam idxI)
    ((p.mu1 + p.delta + u ctrlD12 + u ctrlD22) * lam idxI -
      (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * lam idxB - p.alphaIgamma * lam idxIgamma -
      p.betaTalpha * x idxIgamma * lam idxTalpha - p.alphaI10 * lam idxI10 -
      p.betaI12 * x idxIgamma * lam idxI12 - p.betaI15 * x idxIgamma * lam idxI15 -
      p.betaI17 * x idxIgamma * lam idxI17 - 1)
    (p.beta * x idxS * lam idxS - p.beta * x idxS * lam idxI +
      (p.y + p.mu2 + (u ctrlD13) ^ 2) * lam idxB - 1)
    (p.muIgamma * x idxI * lam idxIgamma - p.betaTalpha * x idxI * lam idxTalpha +
      p.deltaI10Igamma * lam idxI10 - p.betaI12 * x idxI * lam idxI12 -
      p.betaI15 * x idxI * lam idxI15 - p.betaI17 * x idxI * lam idxI17)
    (p.deltaIgammaTalpha * x idxI * lam idxIgamma + p.muTalpha * lam idxTalpha)
    (p.muI10 * lam idxI10)
    (p.deltaIgammaI12 * x idxI * lam idxIgamma + p.muI12 * lam idxI12)
    (p.deltaIgammaI15 * x idxI * lam idxIgamma + p.muI15 * lam idxI15)
    (p.deltaIgammaI17 * x idxI * lam idxIgamma + p.muI17 * lam idxI17)

/-- Definitional unfolding of `paperDisplayedCostateRHS`. -/
theorem paperDisplayedCostateRHS_def (p : LepraParams) (x : State) (u : Control) (lam : State) :
    paperDisplayedCostateRHS p x u lam = mkState
      ((p.beta * x idxB + p.mu1 + p.gamma + u ctrlD11 + u ctrlD21 - u ctrlD31) * lam idxS -
        p.beta * x idxB * lam idxI)
      ((p.mu1 + p.delta + u ctrlD12 + u ctrlD22) * lam idxI -
        (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * lam idxB - p.alphaIgamma * lam idxIgamma -
        p.betaTalpha * x idxIgamma * lam idxTalpha - p.alphaI10 * lam idxI10 -
        p.betaI12 * x idxIgamma * lam idxI12 - p.betaI15 * x idxIgamma * lam idxI15 -
        p.betaI17 * x idxIgamma * lam idxI17 - 1)
      (p.beta * x idxS * lam idxS - p.beta * x idxS * lam idxI +
        (p.y + p.mu2 + (u ctrlD13) ^ 2) * lam idxB - 1)
      (p.muIgamma * x idxI * lam idxIgamma - p.betaTalpha * x idxI * lam idxTalpha +
        p.deltaI10Igamma * lam idxI10 - p.betaI12 * x idxI * lam idxI12 -
        p.betaI15 * x idxI * lam idxI15 - p.betaI17 * x idxI * lam idxI17)
      (p.deltaIgammaTalpha * x idxI * lam idxIgamma + p.muTalpha * lam idxTalpha)
      (p.muI10 * lam idxI10)
      (p.deltaIgammaI12 * x idxI * lam idxIgamma + p.muI12 * lam idxI12)
      (p.deltaIgammaI15 * x idxI * lam idxIgamma + p.muI15 * lam idxI15)
      (p.deltaIgammaI17 * x idxI * lam idxIgamma + p.muI17 * lam idxI17) := by rfl

/-- Exact necessary and sufficient algebraic condition for `costateRHS` and
`paperDisplayedCostateRHS` to agree at `(x, u, lam)`. -/
theorem costateRHS_eq_paperDisplayedCostateRHS_iff (p : LepraParams) (x : State)
    (u : Control) (lam : State) :
    costateRHS p x u lam = paperDisplayedCostateRHS p x u lam ↔
      (p.deltaIgammaTalpha * x idxTalpha + p.deltaIgammaI12 * x idxI12 +
          p.deltaIgammaI15 * x idxI15 + p.deltaIgammaI17 * x idxI17) * lam idxIgamma = 0 ∧
        p.muIgamma * (x idxI - 1) * lam idxIgamma = 0 := by
  constructor
  · intro h
    have hI := congrArg (fun z : State ↦ z idxI) h
    have hIg := congrArg (fun z : State ↦ z idxIgamma) h
    simp only [costateRHS_idxI, costateRHS_idxIgamma, paperDisplayedCostateRHS,
      mkState_idxI, mkState_idxIgamma] at hI hIg
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine state_ext rfl ?_ rfl ?_ rfl rfl rfl rfl rfl
    · simp only [costateRHS_idxI, paperDisplayedCostateRHS, mkState_idxI]; linarith
    · simp only [costateRHS_idxIgamma, paperDisplayedCostateRHS, mkState_idxIgamma]; linarith

/-- Whenever `lam idxIgamma = 0`, `costateRHS` and `paperDisplayedCostateRHS` agree identically. -/
theorem costateRHS_eq_paperDisplayedCostateRHS_of_idxIgamma_eq_zero (p : LepraParams)
    (x : State) (u : Control) {lam : State} (hlam : lam idxIgamma = 0) :
    costateRHS p x u lam = paperDisplayedCostateRHS p x u lam := by
  rw [costateRHS_eq_paperDisplayedCostateRHS_iff, hlam, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩

/-- Pointwise non-equality between `costateRHS` and `paperDisplayedCostateRHS` on the clinical
parameter and initial-state benchmark `(clinicalParams, clinicalInitState)`. -/
theorem exists_costateRHS_ne_paperDisplayedCostateRHS_clinical :
    ∃ (u : Control) (lam : State),
      costateRHS clinicalParams clinicalInitState u lam ≠
        paperDisplayedCostateRHS clinicalParams clinicalInitState u lam := by
  refine ⟨0, EuclideanSpace.single idxIgamma 1, ?_⟩
  rw [ne_eq, costateRHS_eq_paperDisplayedCostateRHS_iff]
  rintro ⟨_, h2⟩
  have hsingle : (EuclideanSpace.single idxIgamma (1 : ℝ) : State) idxIgamma = 1 := by simp
  rw [hsingle, clinicalParams_def, clinicalInitState_def, mkState_idxI] at h2; norm_num at h2

private lemma integrableOn_paperDisplayedCostateRHS (p : LepraParams) {T : ℝ} {dMax : Control}
    {xTraj lamTraj : ℝ → State} {dCtrl : ℝ → Control}
    (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax)
    (hlam : ContinuousOn lamTraj (Icc 0 T)) :
    IntegrableOn (fun t ↦ paperDisplayedCostateRHS p (xTraj t) (dCtrl t) (lamTraj t))
      (Icc 0 T) := by
  have hxc (i : Fin 9) : ContinuousOn (fun t ↦ xTraj t i) (Icc 0 T) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.comp_continuousOn hx
  have hlc : ContinuousOn (fun t ↦ lamTraj t idxIgamma) (Icc 0 T) :=
    (EuclideanSpace.proj idxIgamma : State →L[ℝ] ℝ).continuous.comp_continuousOn hlam
  let diffState : ℝ → State := fun t ↦
    (-(p.deltaIgammaTalpha * xTraj t idxTalpha + p.deltaIgammaI12 * xTraj t idxI12 +
      p.deltaIgammaI15 * xTraj t idxI15 + p.deltaIgammaI17 * xTraj t idxI17) *
      lamTraj t idxIgamma) • EuclideanSpace.single idxI 1 +
      (p.muIgamma * (xTraj t idxI - 1) * lamTraj t idxIgamma) • EuclideanSpace.single idxIgamma 1
  have hdiff_eq : ∀ t, paperDisplayedCostateRHS p (xTraj t) (dCtrl t) (lamTraj t) =
      diffState t + costateRHS p (xTraj t) (dCtrl t) (lamTraj t) := fun t ↦ by
    refine state_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [diffState, paperDisplayedCostateRHS, idxS_def, idxI_def, idxB_def, idxIgamma_def,
        idxTalpha_def, idxI10_def, idxI12_def, idxI15_def, idxI17_def] <;> ring
  have hdiff_cont : ContinuousOn diffState (Icc 0 T) :=
    (((((((hxc idxTalpha).const_mul _).add ((hxc idxI12).const_mul _)).add
      ((hxc idxI15).const_mul _)).add ((hxc idxI17).const_mul _)).neg).mul hlc |>.smul
      continuousOn_const).add
      ((((hxc idxI).sub continuousOn_const).const_mul p.muIgamma).mul hlc |>.smul
        continuousOn_const)
  exact (hdiff_cont.integrableOn_Icc.add (integrableOn_costateRHS p hx hu hlam)).congr_fun
    (fun t _ ↦ (hdiff_eq t).symm) measurableSet_Icc

private lemma cytokine_paperDisplayed_eq_zero {p : LepraParams} {T : ℝ} {dMax : Control}
    {xTraj : ℝ → State} {dCtrl : ℝ → Control} {lamTraj : ℝ → State}
    (_hT : 0 ≤ T) (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax)
    (hcont : ContinuousOn lamTraj (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T,
      lamTraj t = -∫ s in t..T, paperDisplayedCostateRHS p (xTraj s) (dCtrl s) (lamTraj s)) :
    ∀ t ∈ Icc 0 T, lamTraj t idxIgamma = 0 := by
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  let R : ℝ := max Mx 0
  have hMa : 0 ≤ |p.muIgamma| * R := mul_nonneg (abs_nonneg _) (le_max_right Mx 0)
  have hall := cytokine_vanish_of_coeff p (Ma := |p.muIgamma| * R)
    (a := fun s ↦ p.muIgamma * xTraj s idxI) hMa hx hcont
    (integrableOn_paperDisplayedCostateRHS p hx hu hcont) hsol
    (fun s hs ↦ by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (xTraj s) idxI).trans ((hMx s hs).trans (le_max_left Mx 0)))
    (fun _ _ ↦ rfl) (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩)
  exact fun t ht ↦ (hall t ht).1

/-- Exact trajectory equivalence on `[0, T]` between the true co-state system `costateRHS` and the
literal displayed co-state system `paperDisplayedCostateRHS`, since `lamTraj s idxIgamma = 0`
identically on `[0, T]` under both backward terminal-value systems. -/
theorem isCostateTrajectory_iff_paperDisplayed {p : LepraParams} {T : ℝ} {dMax : Control}
    {xTraj : ℝ → State} {dCtrl : ℝ → Control} {lamTraj : ℝ → State}
    (hT : 0 ≤ T) (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax) :
    IsCostateTrajectory p T xTraj dCtrl lamTraj ↔
      ContinuousOn lamTraj (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          lamTraj t =
            -∫ s in t..T, paperDisplayedCostateRHS p (xTraj s) (dCtrl s) (lamTraj s) := by
  constructor
  · intro hlam
    have h0 := cytokine_costate_eq_zero hT hx hu hlam
    refine ⟨hlam.1, fun t ht ↦ ?_⟩
    rw [hlam.2 t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc 0 T := ⟨ht.1.trans (uIcc_of_le ht.2 ▸ hs).1, (uIcc_of_le ht.2 ▸ hs).2⟩
    exact costateRHS_eq_paperDisplayedCostateRHS_of_idxIgamma_eq_zero p (xTraj s) (dCtrl s)
      (h0 s hs').1
  · rintro ⟨hcont, hsol⟩
    have h0 := cytokine_paperDisplayed_eq_zero hT hx hu hcont hsol
    refine ⟨hcont, fun t ht ↦ ?_⟩
    rw [hsol t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc 0 T := ⟨ht.1.trans (uIcc_of_le ht.2 ▸ hs).1, (uIcc_of_le ht.2 ▸ hs).2⟩
    exact (costateRHS_eq_paperDisplayedCostateRHS_of_idxIgamma_eq_zero p (xTraj s) (dCtrl s)
      (h0 s hs')).symm

end Papers.arxiv_2306_01427
