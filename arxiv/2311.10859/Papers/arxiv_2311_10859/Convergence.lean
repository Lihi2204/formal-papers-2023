module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisca Vasconcelos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Panayotis Mertikopoulos, Georgios Piliouras, Michael I. Jordan, "A
   Quadratic Speedup in Finding Nash Equilibria of Quantum Zero-Sum Games", arXiv:2311.10859
   (v2), https://arxiv.org/abs/2311.10859, DOI: https://doi.org/10.22331/q-2025-05-06-1737.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10859.Algorithms
public import Papers.arxiv_2311_10859.GradientBounds

import Mathlib.Analysis.Matrix.Order

/-!
# Convergence Analysis of OMMP, OMMWU, OMEG, and MDA (`arXiv:2311.10859v2`)

This module formalizes Section 4, Appendix D, and the dimension-dependent iteration complexity
corollaries of Vasconcelos–Vlatakis-Gkaragkounis–Mertikopoulos–Piliouras–Jordan (*A Quadratic
Speedup in Finding Nash Equilibria of Quantum Zero-Sum Games*, `arXiv:2311.10859v2`):

- Strong convexity of the proximal objective (`proxObj_stronglyConvex`, `momObj_stronglyConvex`,
  `stateObj_stronglyConvex`);
- Variational error decomposition into `(A_t)`, `(B_t)`, `(C_t)` and proximal/stability bounds;
- General `O_d(1 / ε)` convergence and iteration complexity of OMMP (`ommp_viError_le`,
  `ommp_iteration_complexity`, `ommp_isEpsNashEquilibrium`);
- `O_d(1 / ε²)` convergence of MDA and `O(d / ε²)` rate of MMWU (`mda_viError_le`,
  `mmwu_iteration_complexity`);
- Regularizer-induced dimensionality bounds for Frobenius and von Neumann Bregman divergences,
  including formal proofs correcting the paper's stated Frobenius initialization bound (`< 1 < 2`)
  and von Neumann argument order / `log(4^d)` vs `log(4^d - 1)` bound;
- Explicit `O(d / ε)` OMMWU and `O(2^d / ε)` OMEG complexity guarantees;
- Joint non-vacuity witness on a non-degenerate 1-qubit quantum matching pennies game.

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_10859

open Matrix Set
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### Section 1: Proximal Objective Strong Convexity -/

section ProximalObjective

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- Proximal optimization objective `-⟨D, Z - P⟩ + η⁻¹ D_h(Z ‖ P)`. -/
def proxObj (R : BregmanRegularizer ιA ιB) (η : ℝ)
    (P D Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  -jointInner D (Z - P) + η⁻¹ * bregDiv R.h R.gradH Z P

/-- Definition lemma for `proxObj`. -/
theorem proxObj_def (R : BregmanRegularizer ιA ιB) (η : ℝ)
    (P D Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    proxObj R η P D Z = -jointInner D (Z - P) + η⁻¹ * bregDiv R.h R.gradH Z P := by rfl

/-- Momentum proximal subproblem objective `φ_{t+1}` of an `OMMPSequence`. -/
def momObj {Ω : Type*} [Fintype Ω] {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (t : ℕ)
    (Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  proxObj R η (S.mom t) (G.jointGrad (S.state (t + 1))) Z

/-- Definition lemma for `momObj`. -/
theorem momObj_def {Ω : Type*} [Fintype Ω] {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (t : ℕ)
    (Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    momObj S t Z = proxObj R η (S.mom t) (G.jointGrad (S.state (t + 1))) Z := by rfl

/-- State proximal subproblem objective `ψ_{t+1}` of an `OMMPSequence`. -/
def stateObj {Ω : Type*} [Fintype Ω] {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (t : ℕ)
    (Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  proxObj R η (S.mom t) (G.jointGrad (S.state t)) Z

/-- Definition lemma for `stateObj`. -/
theorem stateObj_def {Ω : Type*} [Fintype Ω] {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (t : ℕ)
    (Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    stateObj S t Z = proxObj R η (S.mom t) (G.jointGrad (S.state t)) Z := by rfl

/-- For `η > 0`, `proxObj R η P D` is `(R.μ / η)`-strongly convex with respect to `R.primalNorm`. -/
theorem proxObj_stronglyConvex (R : BregmanRegularizer ιA ιB) {η : ℝ} (hη : 0 < η)
    (P D : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : X ∈ jointSpectraplex ιA ιB) (hY : Y ∈ R.domGrad) :
    (R.μ / (2 * η)) * R.primalNorm (X - Y) ^ 2 ≤
      proxObj R η P D X - proxObj R η P D Y -
        jointInner (-D + η⁻¹ • (R.gradH Y - R.gradH P)) (X - Y) := by
  have hlin : -jointInner D (X - P) - (-jointInner D (Y - P)) - jointInner (-D) (X - Y) = 0 := by
    rw [jointInner_neg_left, jointInner_sub_right, jointInner_sub_right, jointInner_sub_right]
    ring
  have hdiv : η⁻¹ * bregDiv R.h R.gradH X P - η⁻¹ * bregDiv R.h R.gradH Y P -
      jointInner (η⁻¹ • (R.gradH Y - R.gradH P)) (X - Y) =
      η⁻¹ * bregDiv R.h R.gradH X Y := by
    rw [jointInner_smul_left, bregDiv_three_point R.h R.gradH Y P X]
    ring
  have heq : proxObj R η P D X - proxObj R η P D Y -
      jointInner (-D + η⁻¹ • (R.gradH Y - R.gradH P)) (X - Y) =
      η⁻¹ * bregDiv R.h R.gradH X Y := by
    rw [proxObj_def, proxObj_def, jointInner_add_left]
    linarith
  rw [heq]
  have hsc := mul_le_mul_of_nonneg_left (R.strongConvex X hX Y hY) (inv_nonneg.mpr hη.le)
  have hcoeff : η⁻¹ * ((R.μ / 2) * R.primalNorm (X - Y) ^ 2) =
      (R.μ / (2 * η)) * R.primalNorm (X - Y) ^ 2 := by
    field_simp [hη.ne']
  linarith

/-- For `η > 0`, the momentum proximal objective `momObj S t` is `(R.μ / η)`-strongly convex
with respect to `R.primalNorm`. -/
theorem momObj_stronglyConvex {Ω : Type*} [Fintype Ω] {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (hη : 0 < η) (t : ℕ)
    {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : X ∈ jointSpectraplex ιA ιB) (hY : Y ∈ R.domGrad) :
    (R.μ / (2 * η)) * R.primalNorm (X - Y) ^ 2 ≤
      momObj S t X - momObj S t Y -
        jointInner (-G.jointGrad (S.state (t + 1)) +
          η⁻¹ • (R.gradH Y - R.gradH (S.mom t))) (X - Y) := by
  rw [momObj_def, momObj_def]
  exact proxObj_stronglyConvex R hη (S.mom t) (G.jointGrad (S.state (t + 1))) hX hY

/-- For `η > 0`, the state proximal objective `stateObj S t` is `(R.μ / η)`-strongly convex
with respect to `R.primalNorm`. -/
theorem stateObj_stronglyConvex {Ω : Type*} [Fintype Ω] {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (hη : 0 < η) (t : ℕ)
    {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : X ∈ jointSpectraplex ιA ιB) (hY : Y ∈ R.domGrad) :
    (R.μ / (2 * η)) * R.primalNorm (X - Y) ^ 2 ≤
      stateObj S t X - stateObj S t Y -
        jointInner (-G.jointGrad (S.state t) +
          η⁻¹ • (R.gradH Y - R.gradH (S.mom t))) (X - Y) := by
  rw [stateObj_def, stateObj_def]
  exact proxObj_stronglyConvex R hη (S.mom t) (G.jointGrad (S.state t)) hX hY

end ProximalObjective

/-! ### Section 2: Error Decomposition and Bounds on `(A_t)`, `(B_t)`, `(C_t)` -/

section ErrorDecomposition

variable {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype Ω]

/-- Variational inequality error bound for a zero-indexed average iterate from uniform bounds
on the linearized regret sum. -/
theorem viError_avgIterateZero_le_of_forall (G : QuantumZeroSumGame ιA ιB Ω)
    {X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} {N : ℕ} (hN : 0 < N)
    (hX : ∀ t < N, X t ∈ jointSpectraplex ιA ιB) {B : ℝ}
    (hreg : ∀ Z ∈ jointSpectraplex ιA ιB,
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, jointInner (G.jointGrad (X t)) (Z - X t) ≤ B) :
    G.viError (avgIterateZero X N) ≤ B := by
  rw [QuantumZeroSumGame.viError_def]
  have hne : ((fun Z ↦ jointInner (Z - avgIterateZero X N) (G.jointGrad Z)) ''
      jointSpectraplex ιA ιB).Nonempty :=
    ⟨_, ⟨X 0, hX 0 hN, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨Z, hZ, rfl⟩
  dsimp only
  rw [jointInner_avgIterateZero_sub_eq_avg X hN Z (G.jointGrad Z)]
  have hsum : ∑ t ∈ Finset.range N, jointInner (Z - X t) (G.jointGrad Z) =
      ∑ t ∈ Finset.range N, jointInner (G.jointGrad (X t)) (Z - X t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hXt : X t ∈ jointSpectraplex ιA ιB := hX t (Finset.mem_range.mp ht)
    have hskew := G.jointInner_jointGrad_sub_eq_zero
      (isJointHermitian_of_mem_jointSpectraplex hZ)
      (isJointHermitian_of_mem_jointSpectraplex hXt)
    rw [jointInner_sub_left] at hskew
    rw [jointInner_comm (Z - X t) (G.jointGrad Z)]
    linarith
  rw [hsum]
  exact hreg Z hZ

/-- Variational inequality error bound for a one-indexed average iterate from uniform bounds
on the linearized regret sum. -/
theorem viError_avgIterate_le_of_forall (G : QuantumZeroSumGame ιA ιB Ω)
    {X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} {T : ℕ} (hT : 0 < T)
    (hX : ∀ t < T, X (t + 1) ∈ jointSpectraplex ιA ιB) {B : ℝ}
    (hreg : ∀ Z ∈ jointSpectraplex ιA ιB,
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, jointInner (G.jointGrad (X (t + 1))) (Z - X (t + 1)) ≤ B) :
    G.viError (avgIterate X T) ≤ B := by
  rw [avgIterate_eq_avgIterateZero_shift]
  exact viError_avgIterateZero_le_of_forall G hT hX hreg

/-- Per-step OMMP error decomposition into `(A_t)`, `(B_t)`, and `(C_t)`. -/
theorem ommp_step_decomp {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (t : ℕ)
    (Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (G.jointGrad (S.state (t + 1))) (Z - S.state (t + 1)) =
      jointInner (G.jointGrad (S.state (t + 1))) (Z - S.mom (t + 1)) +
        jointInner (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t))
          (S.mom (t + 1) - S.state (t + 1)) +
        jointInner (G.jointGrad (S.state t)) (S.mom (t + 1) - S.state (t + 1)) := by
  have h1 : Z - S.state (t + 1) = (Z - S.mom (t + 1)) + (S.mom (t + 1) - S.state (t + 1)) := by
    abel
  rw [h1, jointInner_add_right, jointInner_sub_left]
  ring

/-- Three-point Bregman upper bound on the `(A_t)` term in OMMP. -/
theorem ommp_termA_le {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (hη : 0 < η) (t : ℕ)
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB) :
    jointInner (G.jointGrad (S.state (t + 1))) (Z - S.mom (t + 1)) ≤
      η⁻¹ * (bregDiv R.h R.gradH Z (S.mom t) - bregDiv R.h R.gradH (S.mom (t + 1)) (S.mom t) -
        bregDiv R.h R.gradH Z (S.mom (t + 1))) := by
  have htp := R.prox_three_point_le hη (S.mom_firstOrder t) hZ
  have hmul := mul_le_mul_of_nonneg_left htp (inv_nonneg.mpr hη.le)
  have hηne : η ≠ 0 := hη.ne'
  calc jointInner (G.jointGrad (S.state (t + 1))) (Z - S.mom (t + 1))
      = η⁻¹ * (η * jointInner (G.jointGrad (S.state (t + 1))) (Z - S.mom (t + 1))) := by
        field_simp [hηne]
    _ ≤ η⁻¹ * (bregDiv R.h R.gradH Z (S.mom t) - bregDiv R.h R.gradH Z (S.mom (t + 1)) -
        bregDiv R.h R.gradH (S.mom (t + 1)) (S.mom t)) := hmul
    _ = η⁻¹ * (bregDiv R.h R.gradH Z (S.mom t) - bregDiv R.h R.gradH (S.mom (t + 1)) (S.mom t) -
        bregDiv R.h R.gradH Z (S.mom (t + 1))) := by ring

/-- Three-point Bregman upper bound on the `(C_t)` term in OMMP. -/
theorem ommp_termC_le {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (hη : 0 < η) (t : ℕ) :
    jointInner (G.jointGrad (S.state t)) (S.mom (t + 1) - S.state (t + 1)) ≤
      η⁻¹ * (bregDiv R.h R.gradH (S.mom (t + 1)) (S.mom t) -
        bregDiv R.h R.gradH (S.state (t + 1)) (S.mom t) -
        bregDiv R.h R.gradH (S.mom (t + 1)) (S.state (t + 1))) := by
  have htp := R.prox_three_point_le hη (S.state_firstOrder t) (S.mom_mem_jointSpectraplex (t + 1))
  have hmul := mul_le_mul_of_nonneg_left htp (inv_nonneg.mpr hη.le)
  have hηne : η ≠ 0 := hη.ne'
  calc jointInner (G.jointGrad (S.state t)) (S.mom (t + 1) - S.state (t + 1))
      = η⁻¹ * (η * jointInner (G.jointGrad (S.state t)) (S.mom (t + 1) - S.state (t + 1))) := by
        field_simp [hηne]
    _ ≤ η⁻¹ * (bregDiv R.h R.gradH (S.mom (t + 1)) (S.mom t) -
        bregDiv R.h R.gradH (S.mom (t + 1)) (S.state (t + 1)) -
        bregDiv R.h R.gradH (S.state (t + 1)) (S.mom t)) := hmul
    _ = η⁻¹ * (bregDiv R.h R.gradH (S.mom (t + 1)) (S.mom t) -
        bregDiv R.h R.gradH (S.state (t + 1)) (S.mom t) -
        bregDiv R.h R.gradH (S.mom (t + 1)) (S.state (t + 1))) := by ring

/-- Primal-norm stability bound comparing consecutive OMMP momentum and state iterates:
`‖Φ_{t+1} - Ψ_{t+1}‖ ≤ (η / μ) ‖F(Ψ_{t+1}) - F(Ψ_t)‖_*`. -/
theorem ommp_primalNorm_mom_sub_state_le {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (hη : 0 < η) (t : ℕ) :
    R.primalNorm (S.mom (t + 1) - S.state (t + 1)) ≤
      (η / R.μ) * R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t)) := by
  let Φ' := S.mom (t + 1)
  let Ψ' := S.state (t + 1)
  have hfo_st := S.state_firstOrder t Φ' (S.mom_mem_jointSpectraplex (t + 1))
  have hfo_mom := S.mom_firstOrder t Ψ' (S.state_mem_jointSpectraplex (t + 1))
  rw [jointInner_add_left, jointInner_neg_left, jointInner_smul_left,
    jointInner_sub_left] at hfo_st hfo_mom
  have hneg_diff : Ψ' - Φ' = -(Φ' - Ψ') := by abel
  rw [hneg_diff, jointInner_neg_right, jointInner_neg_right, jointInner_neg_right,
    neg_neg] at hfo_mom
  have hgrad_le : η⁻¹ * jointInner (R.gradH Φ' - R.gradH Ψ') (Φ' - Ψ') ≤
      jointInner (G.jointGrad Ψ' - G.jointGrad (S.state t)) (Φ' - Ψ') := by
    rw [jointInner_sub_left, jointInner_sub_left]
    linarith
  have hsymm : bregDiv R.h R.gradH Φ' Ψ' + bregDiv R.h R.gradH Ψ' Φ' =
      jointInner (R.gradH Φ' - R.gradH Ψ') (Φ' - Ψ') := by
    rw [bregDiv_def, bregDiv_def, jointInner_sub_left, hneg_diff, jointInner_neg_right]
    ring
  have hsc1 := R.strongConvex Φ' (S.mom_mem_jointSpectraplex (t + 1)) Ψ' (S.state_mem_dom (t + 1))
  have hsc2 := R.strongConvex Ψ' (S.state_mem_jointSpectraplex (t + 1)) Φ' (S.mom_mem_dom (t + 1))
  rw [hneg_diff, R.primalNorm_neg] at hsc2
  have hsc_sum : R.μ * R.primalNorm (Φ' - Ψ') ^ 2 ≤
      jointInner (R.gradH Φ' - R.gradH Ψ') (Φ' - Ψ') := by
    linarith
  have hhold : jointInner (G.jointGrad Ψ' - G.jointGrad (S.state t)) (Φ' - Ψ') ≤
      R.dualNorm (G.jointGrad Ψ' - G.jointGrad (S.state t)) * R.primalNorm (Φ' - Ψ') := by
    rw [jointInner_comm]
    refine R.holder (Φ' - Ψ') (G.jointGrad Ψ' - G.jointGrad (S.state t)) ?_ ?_
    · exact isJointHermitian_sub
        (isJointHermitian_of_mem_jointSpectraplex (S.mom_mem_jointSpectraplex (t + 1)))
        (isJointHermitian_of_mem_jointSpectraplex (S.state_mem_jointSpectraplex (t + 1)))
    · exact isJointHermitian_sub
        (G.jointGrad_isJointHermitian
          (isJointHermitian_of_mem_jointSpectraplex (S.state_mem_jointSpectraplex (t + 1))))
        (G.jointGrad_isJointHermitian
          (isJointHermitian_of_mem_jointSpectraplex (S.state_mem_jointSpectraplex t)))
  have hquad : η⁻¹ * (R.μ * R.primalNorm (Φ' - Ψ') ^ 2) ≤
      R.dualNorm (G.jointGrad Ψ' - G.jointGrad (S.state t)) * R.primalNorm (Φ' - Ψ') :=
    (mul_le_mul_of_nonneg_left hsc_sum (inv_nonneg.mpr hη.le)).trans (hgrad_le.trans hhold)
  rcases eq_or_lt_of_le (R.primalNorm_nonneg (Φ' - Ψ')) with hp0 | hp_pos
  · rw [← hp0]
    have hμ := R.hμ
    exact mul_nonneg (div_nonneg hη.le hμ.le) (R.dualNorm_nonneg _)
  · have hμ : 0 < R.μ := R.hμ
    have hlin : η⁻¹ * R.μ * R.primalNorm (Φ' - Ψ') ≤
        R.dualNorm (G.jointGrad Ψ' - G.jointGrad (S.state t)) := by
      have hmul : (η⁻¹ * R.μ * R.primalNorm (Φ' - Ψ')) * R.primalNorm (Φ' - Ψ') ≤
          R.dualNorm (G.jointGrad Ψ' - G.jointGrad (S.state t)) * R.primalNorm (Φ' - Ψ') := by
        linarith [show (η⁻¹ * R.μ * R.primalNorm (Φ' - Ψ')) * R.primalNorm (Φ' - Ψ') =
          η⁻¹ * (R.μ * R.primalNorm (Φ' - Ψ') ^ 2) by ring]
      exact le_of_mul_le_mul_right hmul hp_pos
    have hres : R.primalNorm (Φ' - Ψ') ≤
        (η / R.μ) * R.dualNorm (G.jointGrad Ψ' - G.jointGrad (S.state t)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      have hmul := mul_le_mul_of_nonneg_left hlin hη.le
      have hid : η * (η⁻¹ * R.μ * R.primalNorm (Φ' - Ψ')) = R.μ * R.primalNorm (Φ' - Ψ') := by
        field_simp [hη.ne']
      linarith
    exact hres

/-- Upper bound on the `(B_t)` term in OMMP:
`⟨F(Ψ_{t+1}) - F(Ψ_t), Φ_{t+1} - Ψ_{t+1}⟩ ≤ (η / μ) ‖F(Ψ_{t+1}) - F(Ψ_t)‖_*²`. -/
theorem ommp_termB_le {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (hη : 0 < η) (t : ℕ) :
    jointInner (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t))
        (S.mom (t + 1) - S.state (t + 1)) ≤
      (η / R.μ) * R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t)) ^ 2 := by
  have hhold : jointInner (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t))
      (S.mom (t + 1) - S.state (t + 1)) ≤
      R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t)) *
        R.primalNorm (S.mom (t + 1) - S.state (t + 1)) := by
    rw [jointInner_comm]
    refine R.holder _ _ ?_ ?_
    · exact isJointHermitian_sub
        (isJointHermitian_of_mem_jointSpectraplex (S.mom_mem_jointSpectraplex (t + 1)))
        (isJointHermitian_of_mem_jointSpectraplex (S.state_mem_jointSpectraplex (t + 1)))
    · exact isJointHermitian_sub
        (G.jointGrad_isJointHermitian
          (isJointHermitian_of_mem_jointSpectraplex (S.state_mem_jointSpectraplex (t + 1))))
        (G.jointGrad_isJointHermitian
          (isJointHermitian_of_mem_jointSpectraplex (S.state_mem_jointSpectraplex t)))
  have hstab := ommp_primalNorm_mom_sub_state_le S hη t
  calc jointInner (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t))
        (S.mom (t + 1) - S.state (t + 1))
      ≤ R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t)) *
          R.primalNorm (S.mom (t + 1) - S.state (t + 1)) := hhold
    _ ≤ R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t)) *
          ((η / R.μ) * R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t))) :=
        mul_le_mul_of_nonneg_left hstab (R.dualNorm_nonneg _)
    _ = (η / R.μ) *
          R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t)) ^ 2 := by ring

end ErrorDecomposition

/-! ### Section 3: Main OMMP Convergence Theorem -/

section OMMPConvergence

variable {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype Ω]

private lemma sum_range_sub_succ_real (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (g t - g (t + 1)) = g 0 - g T := by
  induction T with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_range_shift_real (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, g (t + 1) = (∑ t ∈ Finset.range T, g t) + g T - g 0 := by
  induction T with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- **Main OMMP `O(1 / T)` variational error bound**:
for Lipschitz constant `γ ≥ 0`, step size `0 < η` satisfying `2 γ η ≤ μ`, and initialization
Bregman bound `D₀`, the average iterate achieves `viError ≤ D₀ / (η T)`. -/
theorem ommp_viError_le {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η γ D₀ : ℝ} (S : OMMPSequence G R η)
    (hη : 0 < η) (hγ : 0 ≤ γ)
    (hlip : ∀ X ∈ jointSpectraplex ιA ιB, ∀ Y ∈ jointSpectraplex ιA ιB,
      R.dualNorm (G.jointGrad X - G.jointGrad Y) ≤ γ * R.primalNorm (X - Y))
    (hstep : 2 * γ * η ≤ R.μ)
    (hD : ∀ Z ∈ jointSpectraplex ιA ιB, bregDiv R.h R.gradH Z (initJointState ιA ιB) ≤ D₀)
    {T : ℕ} (hT : 0 < T) :
    G.viError (avgIterate S.state T) ≤ D₀ / (η * (T : ℝ)) := by
  refine viError_avgIterate_le_of_forall G hT (fun t _ ↦ S.state_mem_jointSpectraplex (t + 1)) ?_
  intro Z hZ
  have hμ : 0 < R.μ := R.hμ
  let Γ : ℝ := ∑ t ∈ Finset.range T,
    (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 + R.primalNorm (S.state t - S.mom t) ^ 2)
  have hΓ_nonneg : 0 ≤ Γ :=
    Finset.sum_nonneg fun t _ ↦ by positivity
  have hstep_le : ∀ t : ℕ,
      jointInner (G.jointGrad (S.state (t + 1))) (Z - S.state (t + 1)) ≤
        η⁻¹ * (bregDiv R.h R.gradH Z (S.mom t) - bregDiv R.h R.gradH Z (S.mom (t + 1))) -
          (R.μ / (2 * η)) *
            (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
              R.primalNorm (S.state (t + 1) - S.mom (t + 1)) ^ 2) +
          (2 * γ ^ 2 * η / R.μ) *
            (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
              R.primalNorm (S.state t - S.mom t) ^ 2) := by
    intro t
    have hdec := ommp_step_decomp S t Z
    have hA := ommp_termA_le S hη t hZ
    have hB := ommp_termB_le S hη t
    have hC := ommp_termC_le S hη t
    have hsc1 := R.strongConvex (S.state (t + 1))
      (S.state_mem_jointSpectraplex (t + 1)) (S.mom t) (S.mom_mem_dom t)
    have hsc2 := R.strongConvex (S.mom (t + 1))
      (S.mom_mem_jointSpectraplex (t + 1)) (S.state (t + 1)) (S.state_mem_dom (t + 1))
    rw [show S.mom (t + 1) - S.state (t + 1) = -(S.state (t + 1) - S.mom (t + 1)) by abel,
      R.primalNorm_neg] at hsc2
    have hinv : η⁻¹ * (bregDiv R.h R.gradH (S.state (t + 1)) (S.mom t) +
        bregDiv R.h R.gradH (S.mom (t + 1)) (S.state (t + 1))) ≥
        (R.μ / (2 * η)) * (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
          R.primalNorm (S.state (t + 1) - S.mom (t + 1)) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add hsc1 hsc2) (inv_nonneg.mpr hη.le)
      have hid : η⁻¹ * ((R.μ / 2) * R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
            (R.μ / 2) * R.primalNorm (S.state (t + 1) - S.mom (t + 1)) ^ 2) =
          (R.μ / (2 * η)) * (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
            R.primalNorm (S.state (t + 1) - S.mom (t + 1)) ^ 2) := by
        field_simp [hη.ne']
      linarith
    have hlip_t : R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t)) ≤
        γ * R.primalNorm (S.state (t + 1) - S.state t) :=
      hlip _ (S.state_mem_jointSpectraplex (t + 1)) _ (S.state_mem_jointSpectraplex t)
    have htri : R.primalNorm (S.state (t + 1) - S.state t) ≤
        R.primalNorm (S.state (t + 1) - S.mom t) + R.primalNorm (S.state t - S.mom t) := by
      have hsplit : S.state (t + 1) - S.state t =
          (S.state (t + 1) - S.mom t) + (-(S.state t - S.mom t)) := by abel
      rw [hsplit]
      exact (R.primalNorm_add_le _ _).trans_eq (by rw [R.primalNorm_neg])
    have hsq1 : R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t)) ^ 2 ≤
        γ ^ 2 * R.primalNorm (S.state (t + 1) - S.state t) ^ 2 := by
      have h1 := pow_le_pow_left₀ (R.dualNorm_nonneg _) hlip_t 2
      rwa [mul_pow] at h1
    have hsq2 : R.primalNorm (S.state (t + 1) - S.state t) ^ 2 ≤
        2 * (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
          R.primalNorm (S.state t - S.mom t) ^ 2) := by
      have h1 := pow_le_pow_left₀ (R.primalNorm_nonneg _) htri 2
      have h2 := sq_nonneg
        (R.primalNorm (S.state (t + 1) - S.mom t) - R.primalNorm (S.state t - S.mom t))
      linarith
    have hB_bound : (η / R.μ) *
        R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t)) ^ 2 ≤
        (2 * γ ^ 2 * η / R.μ) *
          (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
            R.primalNorm (S.state t - S.mom t) ^ 2) := by
      have hcomb : R.dualNorm (G.jointGrad (S.state (t + 1)) - G.jointGrad (S.state t)) ^ 2 ≤
          2 * γ ^ 2 * (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
            R.primalNorm (S.state t - S.mom t) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg γ)
        linarith
      have hm := mul_le_mul_of_nonneg_left hcomb (div_nonneg hη.le hμ.le)
      have hid : (η / R.μ) * (2 * γ ^ 2 * (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
            R.primalNorm (S.state t - S.mom t) ^ 2)) =
          (2 * γ ^ 2 * η / R.μ) * (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
            R.primalNorm (S.state t - S.mom t) ^ 2) := by
        ring
      linarith
    have hAC : η⁻¹ * (bregDiv R.h R.gradH Z (S.mom t) -
          bregDiv R.h R.gradH (S.mom (t + 1)) (S.mom t) -
          bregDiv R.h R.gradH Z (S.mom (t + 1))) +
        η⁻¹ * (bregDiv R.h R.gradH (S.mom (t + 1)) (S.mom t) -
          bregDiv R.h R.gradH (S.state (t + 1)) (S.mom t) -
          bregDiv R.h R.gradH (S.mom (t + 1)) (S.state (t + 1))) =
        η⁻¹ * (bregDiv R.h R.gradH Z (S.mom t) - bregDiv R.h R.gradH Z (S.mom (t + 1))) -
          η⁻¹ * (bregDiv R.h R.gradH (S.state (t + 1)) (S.mom t) +
            bregDiv R.h R.gradH (S.mom (t + 1)) (S.state (t + 1))) := by
      ring
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦ hstep_le t
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_range_sub_succ_real] at hsum
  have h0_eq : R.primalNorm (S.state 0 - S.mom 0) = 0 := by
    have hsc0 := R.strongConvex (S.state 0) (S.state_mem_jointSpectraplex 0)
      (S.mom 0) (S.mom_mem_dom 0)
    rw [S.init_state, S.init_mom, bregDiv_self] at hsc0
    rw [S.init_state, S.init_mom]
    exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
  have hshift : ∑ t ∈ Finset.range T, (R.primalNorm (S.state (t + 1) - S.mom t) ^ 2 +
        R.primalNorm (S.state (t + 1) - S.mom (t + 1)) ^ 2) =
      Γ + R.primalNorm (S.state T - S.mom T) ^ 2 := by
    rw [Finset.sum_add_distrib,
      sum_range_shift_real (fun t ↦ R.primalNorm (S.state t - S.mom t) ^ 2) T, h0_eq]
    simp only [Γ, Finset.sum_add_distrib, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    ring
  rw [hshift] at hsum
  have hI : η⁻¹ * (bregDiv R.h R.gradH Z (S.mom 0) - bregDiv R.h R.gradH Z (S.mom T)) ≤
      η⁻¹ * D₀ := by
    have hbT : 0 ≤ bregDiv R.h R.gradH Z (S.mom T) :=
      R.bregDiv_nonneg hZ (S.mom_mem_dom T)
    have hb0 : bregDiv R.h R.gradH Z (S.mom 0) ≤ D₀ := by
      rw [S.init_mom]; exact hD Z hZ
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hη.le)
  have hcoeff_nonpos : (2 * γ ^ 2 * η / R.μ - R.μ / (2 * η)) * Γ ≤ 0 := by
    have hnum : 2 * γ ^ 2 * η / R.μ - R.μ / (2 * η) ≤ 0 := by
      have hsq : (2 * γ * η) ^ 2 ≤ R.μ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hstep 2
      have hid : 2 * γ ^ 2 * η / R.μ - R.μ / (2 * η) =
          ((2 * γ * η) ^ 2 - R.μ ^ 2) / (2 * R.μ * η) := by
        field_simp [hμ.ne', hη.ne']
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg hnum hΓ_nonneg
  have hT_nonneg : 0 ≤ (R.μ / (2 * η)) * R.primalNorm (S.state T - S.mom T) ^ 2 := by
    positivity
  have hsum_le : ∑ t ∈ Finset.range T, jointInner (G.jointGrad (S.state (t + 1)))
      (Z - S.state (t + 1)) ≤ η⁻¹ * D₀ := by
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hfinal := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hT_pos.le)
  have hid : (T : ℝ)⁻¹ * (η⁻¹ * D₀) = D₀ / (η * (T : ℝ)) := by
    field_simp [hT_pos.ne', hη.ne']
  linarith

/-- **OMMP `O_d(1 / ε)` iteration complexity (`thm:main-result`)**:
for any `ε > 0` and horizon `T > 0` with `D₀ / (η ε) ≤ T`, the average iterate achieves
`viError ≤ ε` and is an additive `ε`-Nash equilibrium. -/
theorem ommp_iteration_complexity {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η γ D₀ ε : ℝ} (S : OMMPSequence G R η)
    (hη : 0 < η) (hγ : 0 ≤ γ)
    (hlip : ∀ X ∈ jointSpectraplex ιA ιB, ∀ Y ∈ jointSpectraplex ιA ιB,
      R.dualNorm (G.jointGrad X - G.jointGrad Y) ≤ γ * R.primalNorm (X - Y))
    (hstep : 2 * γ * η ≤ R.μ)
    (hD : ∀ Z ∈ jointSpectraplex ιA ιB, bregDiv R.h R.gradH Z (initJointState ιA ιB) ≤ D₀)
    (hε : 0 < ε) {T : ℕ} (hT : 0 < T) (hT_ge : D₀ / (η * ε) ≤ (T : ℝ)) :
    G.viError (avgIterate S.state T) ≤ ε ∧
      G.IsAdditiveEpsNash ε (avgIterate S.state T) := by
  have herr := ommp_viError_le S hη hγ hlip hstep hD hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hle : D₀ / (η * (T : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hη hT_pos)]
    have hmul := mul_le_mul_of_nonneg_left hT_ge (mul_pos hη hε).le
    have hid : η * ε * (D₀ / (η * ε)) = D₀ := by
      field_simp [hη.ne', hε.ne']
    linarith
  have hvi : G.viError (avgIterate S.state T) ≤ ε := herr.trans hle
  have hmem := avgIterate_mem_jointSpectraplex hT (fun t _ ↦ S.state_mem_jointSpectraplex (t + 1))
  exact ⟨hvi, G.isAdditiveEpsNash_of_viError_le hmem hvi⟩

/-- Explicit ceiling horizon version of `ommp_iteration_complexity` at `T = max 1 ⌈D₀ / (η ε)⌉₊`. -/
theorem ommp_iteration_complexity_ceil {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η γ D₀ ε : ℝ} (S : OMMPSequence G R η)
    (hη : 0 < η) (hγ : 0 ≤ γ)
    (hlip : ∀ X ∈ jointSpectraplex ιA ιB, ∀ Y ∈ jointSpectraplex ιA ιB,
      R.dualNorm (G.jointGrad X - G.jointGrad Y) ≤ γ * R.primalNorm (X - Y))
    (hstep : 2 * γ * η ≤ R.μ)
    (hD : ∀ Z ∈ jointSpectraplex ιA ιB, bregDiv R.h R.gradH Z (initJointState ιA ιB) ≤ D₀)
    (hε : 0 < ε) :
    let T := max 1 (Nat.ceil (D₀ / (η * ε)))
    G.viError (avgIterate S.state T) ≤ ε ∧
      G.IsAdditiveEpsNash ε (avgIterate S.state T) := by
  intro T
  have hT : 0 < T := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hT_ge : D₀ / (η * ε) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (D₀ / (η * ε))))
  exact ommp_iteration_complexity S hη hγ hlip hstep hD hε hT hT_ge

/-- Jain–Watrous scaled `ε`-Nash equilibrium guarantee for OMMP when `0 < ‖G.payoffObservable‖`. -/
theorem ommp_isEpsNashEquilibrium {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η γ D₀ ε : ℝ} (S : OMMPSequence G R η)
    (hη : 0 < η) (hγ : 0 ≤ γ)
    (hlip : ∀ X ∈ jointSpectraplex ιA ιB, ∀ Y ∈ jointSpectraplex ιA ιB,
      R.dualNorm (G.jointGrad X - G.jointGrad Y) ≤ γ * R.primalNorm (X - Y))
    (hstep : 2 * γ * η ≤ R.μ)
    (hD : ∀ Z ∈ jointSpectraplex ιA ιB, bregDiv R.h R.gradH Z (initJointState ιA ιB) ≤ D₀)
    (hε : 0 < ε) (hU : 0 < ‖G.payoffObservable‖) {T : ℕ} (hT : 0 < T)
    (hT_ge : D₀ / (η * ε * ‖G.payoffObservable‖) ≤ (T : ℝ)) :
    G.IsEpsNashEquilibrium ε (avgIterate S.state T) := by
  rw [QuantumZeroSumGame.isEpsNashEquilibrium_def]
  have hT_ge' : D₀ / (η * (ε * ‖G.payoffObservable‖)) ≤ (T : ℝ) := by
    simpa [mul_assoc] using hT_ge
  exact (ommp_iteration_complexity S hη hγ hlip hstep hD (mul_pos hε hU) hT hT_ge').2

end OMMPConvergence

/-! ### Section 4: MDA and MMWU Convergence on `QuantumZeroSumGame` -/

section MDAConvergence

variable {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype Ω]

/-- Variational inequality error bound for Matrix Dual Averaging (MDA) on a quantum zero-sum
game (`thm:mdarate`). -/
theorem mda_viError_le {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η G_bound D₀ : ℝ} (S : MDASequence G R η)
    (hη : 0 < η) {N : ℕ} (hN : 0 < N)
    (hinit : ∀ Z ∈ jointSpectraplex ιA ιB,
      0 ≤ jointInner (R.gradH (S.state 0)) (Z - S.state 0))
    (hbound : ∀ t < N, R.dualNorm (G.jointGrad (S.state t)) ≤ G_bound)
    (hD : ∀ Z ∈ jointSpectraplex ιA ιB, R.h Z - R.h (S.state 0) ≤ D₀) :
    G.viError (avgIterateZero S.state N) ≤
      D₀ / (η * (N : ℝ)) + (η / (2 * R.μ)) * G_bound ^ 2 := by
  refine viError_avgIterateZero_le_of_forall G hN (fun t _ ↦ S.state_mem_jointSpectraplex t) ?_
  intro Z hZ
  have hgrad : ∀ t < N, IsJointHermitian (G.jointGrad (S.state t)) := fun t _ ↦
    G.jointGrad_isJointHermitian (isJointHermitian_of_mem_jointSpectraplex
      (S.state_mem_jointSpectraplex t))
  have hreg := S.avg_regret_le hη hN hinit hgrad hbound hZ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : (R.h Z - R.h (S.state 0)) / (η * (N : ℝ)) ≤ D₀ / (η * (N : ℝ)) :=
    div_le_div_of_nonneg_right (hD Z hZ) (mul_pos hη hN_pos).le
  linarith

/-- **MDA `O_d(1 / ε²)` iteration complexity (`thm:mdarate`)**:
with `η = μ ε / G_bound²` and `N ≥ ⌈2 D₀ G_bound² / (μ ε²)⌉₊`, MDA outputs an additive
`ε`-Nash equilibrium. -/
theorem mda_iteration_complexity {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η G_bound D₀ ε : ℝ} (S : MDASequence G R η)
    (hG : 0 < G_bound) (hε : 0 < ε) (hη_eq : η = R.μ * ε / G_bound ^ 2)
    {N : ℕ} (hN_pos : 0 < N)
    (hN : Nat.ceil (2 * D₀ * G_bound ^ 2 / (R.μ * ε ^ 2)) ≤ N)
    (hinit : ∀ Z ∈ jointSpectraplex ιA ιB,
      0 ≤ jointInner (R.gradH (S.state 0)) (Z - S.state 0))
    (hbound : ∀ t < N, R.dualNorm (G.jointGrad (S.state t)) ≤ G_bound)
    (hD : ∀ Z ∈ jointSpectraplex ιA ιB, R.h Z - R.h (S.state 0) ≤ D₀) :
    G.viError (avgIterateZero S.state N) ≤ ε ∧
      G.IsAdditiveEpsNash ε (avgIterateZero S.state N) := by
  have hgrad : ∀ t < N, IsJointHermitian (G.jointGrad (S.state t)) := fun t _ ↦
    G.jointGrad_isJointHermitian (isJointHermitian_of_mem_jointSpectraplex
      (S.state_mem_jointSpectraplex t))
  have hvi : G.viError (avgIterateZero S.state N) ≤ ε := by
    refine viError_avgIterateZero_le_of_forall G hN_pos
      (fun t _ ↦ S.state_mem_jointSpectraplex t) ?_
    intro Z hZ
    exact S.avg_regret_le_eps_of_steps hG hε hη_eq hN_pos hN hinit hgrad hbound hZ (hD Z hZ)
  have hmem := avgIterateZero_mem_jointSpectraplex hN_pos
    (fun t _ ↦ S.state_mem_jointSpectraplex t)
  exact ⟨hvi, G.isAdditiveEpsNash_of_viError_le hmem hvi⟩

private lemma schattenNorm_one_eq_one_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) : Matrix.schattenNorm 1 ρ = 1 := by
  calc Matrix.schattenNorm 1 ρ
      = (Complex.re ((CFC.abs ρ ^ (1 : ℝ)).trace)) ^ (1 / (1 : ℝ)) :=
        Matrix.schattenNorm_eq_re_trace_rpow 1 ρ
    _ = Complex.re ρ.trace := by
        rw [Matrix.abs_of_posSemidef hρ.posSemidef, div_one, Real.rpow_one,
          CFC.rpow_one (ha := hρ.posSemidef.nonneg)]
    _ = 1 := by rw [hρ.trace, Complex.one_re]

private lemma jointOpNorm_jointGrad_le_sqrt_two_mul_opNorm (G : QuantumZeroSumGame ιA ιB Ω)
    {X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hX : X ∈ jointSpectraplex ιA ιB) :
    jointOpNorm (G.jointGrad X) ≤ Real.sqrt 2 * ‖G.payoffObservable‖ := by
  have hX' := mem_jointSpectraplex_iff.mp hX
  have h1 : ‖G.aliceGrad X.2‖ ≤ ‖G.payoffObservable‖ := by
    simpa [schattenNorm_one_eq_one_of_isDensityMatrix hX'.2] using G.l2_opNorm_aliceGrad_le X.2
  have h2 : ‖G.bobGrad X.1‖ ≤ ‖G.payoffObservable‖ := by
    simpa [schattenNorm_one_eq_one_of_isDensityMatrix hX'.1] using G.l2_opNorm_bobGrad_le X.1
  rw [jointOpNorm_def, G.jointGrad_fst, G.jointGrad_snd]
  have hsq1 : ‖G.aliceGrad X.2‖ ^ 2 ≤ ‖G.payoffObservable‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 : ‖G.bobGrad X.1‖ ^ 2 ≤ ‖G.payoffObservable‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  calc Real.sqrt (‖G.aliceGrad X.2‖ ^ 2 + ‖G.bobGrad X.1‖ ^ 2)
      ≤ Real.sqrt (2 * ‖G.payoffObservable‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * ‖G.payoffObservable‖ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

private lemma jointOpNorm_jointGrad_le_sqrt_two (G : QuantumZeroSumGame ιA ιB Ω)
    {X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hX : X ∈ jointSpectraplex ιA ιB) :
    jointOpNorm (G.jointGrad X) ≤ Real.sqrt 2 :=
  (jointOpNorm_jointGrad_le_sqrt_two_mul_opNorm G hX).trans <| by
    simpa using mul_le_mul_of_nonneg_left G.l2_opNorm_payoffObservable_le_one (Real.sqrt_nonneg 2)

private lemma vnReg_sub_initJointState_eq [Nonempty ιA] [Nonempty ιB]
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} :
    vnReg Z - vnReg (initJointState ιA ιB) =
      Real.log (Fintype.card ιA : ℝ) + Real.log (Fintype.card ιB : ℝ) -
        Z.1.vonNeumannEntropy - Z.2.vonNeumannEntropy := by
  rw [vnReg_def, vnReg_def, initJointState_fst, initJointState_snd,
    maximallyMixed_def, maximallyMixed_def,
    Matrix.vonNeumannEntropy_inv_card_smul_one, Matrix.vonNeumannEntropy_inv_card_smul_one]
  ring

private lemma vnReg_sub_initJointState_le [Nonempty ιA] [Nonempty ιB]
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB) :
    vnReg Z - vnReg (initJointState ιA ιB) ≤
      Real.log ((Fintype.card ιA : ℝ) * Fintype.card ιB) := by
  have hZ' := mem_jointSpectraplex_iff.mp hZ
  have hA : 0 ≤ Z.1.vonNeumannEntropy := hZ'.1.vonNeumannEntropy_nonneg
  have hB : 0 ≤ Z.2.vonNeumannEntropy := hZ'.2.vonNeumannEntropy_nonneg
  have hcA : (Fintype.card ιA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcB : (Fintype.card ιB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [vnReg_sub_initJointState_eq, Real.log_mul hcA hcB]
  linarith

private lemma vnReg_sub_initJointState_le_qubit (d : ℕ)
    {Z : Matrix (QubitIdx d) (QubitIdx d) ℂ × Matrix (QubitIdx d) (QubitIdx d) ℂ}
    (hZ : Z ∈ jointSpectraplex (QubitIdx d) (QubitIdx d)) :
    vnReg Z - vnReg (initJointState (QubitIdx d) (QubitIdx d)) ≤
      2 * (d : ℝ) * Real.log 2 := by
  have h := vnReg_sub_initJointState_le hZ
  rw [card_qubitIdx d, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Real.log_pow] at h
  push_cast at h
  linarith

/-- Variational inequality error bound for MMWU on an arbitrary finite-dimensional quantum
zero-sum game. -/
theorem mmwu_viError_le [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω)
    {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : 0 < N) :
    G.viError (avgIterateZero (mmwuState G η) N) ≤
      Real.log ((Fintype.card ιA : ℝ) * Fintype.card ιB) / (η * (N : ℝ)) + η := by
  let hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X) := fun X hX ↦
    G.jointGrad_isJointHermitian (isJointHermitian_of_mem_jointSpectraplex hX)
  let S := mmwu_isMDASequence G η hgrad
  have hbound : ∀ t < N, (vnRegularizer ιA ιB).dualNorm (G.jointGrad (S.state t)) ≤
      Real.sqrt 2 := fun t _ ↦ by
    rw [vnRegularizer_dualNorm]
    exact jointOpNorm_jointGrad_le_sqrt_two G (S.state_mem_jointSpectraplex t)
  have hinit : ∀ Z ∈ jointSpectraplex ιA ιB,
      0 ≤ jointInner ((vnRegularizer ιA ιB).gradH (S.state 0)) (Z - S.state 0) :=
    fun Z hZ ↦ by rw [S.init_state]; exact (vnRegularizer_init_firstOrder hZ).ge
  have hD : ∀ Z ∈ jointSpectraplex ιA ιB,
      (vnRegularizer ιA ιB).h Z - (vnRegularizer ιA ιB).h (S.state 0) ≤
        Real.log ((Fintype.card ιA : ℝ) * Fintype.card ιB) := fun Z hZ ↦ by
    rw [vnRegularizer_h, S.init_state]
    exact vnReg_sub_initJointState_le hZ
  have hmda := mda_viError_le S hη hN hinit hbound hD
  have hstate : S.state = mmwuState G η := funext (mmwu_isMDASequence_state G η hgrad)
  rw [hstate, vnRegularizer_μ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hmda
  linarith [hmda]

/-- **MMWU `O(d / ε²)` iteration complexity on `d`-qubit spaces (`thm:mdarate`)**:
with `η = ε / 2` and `N ≥ ⌈(8 log 2) d / ε²⌉₊`, MMWU computes an additive `ε`-Nash equilibrium. -/
theorem mmwu_iteration_complexity {d : ℕ}
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN_pos : 0 < N)
    (hN : Nat.ceil ((8 * Real.log 2 * (d : ℝ)) / ε ^ 2) ≤ N) :
    G.viError (avgIterateZero (mmwuState G (ε / 2)) N) ≤ ε ∧
      G.IsAdditiveEpsNash ε (avgIterateZero (mmwuState G (ε / 2)) N) := by
  let hgrad : ∀ X ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
      IsJointHermitian (G.jointGrad X) := fun X hX ↦
    G.jointGrad_isJointHermitian (isJointHermitian_of_mem_jointSpectraplex hX)
  let S := mmwu_isMDASequence G (ε / 2) hgrad
  have hres := mda_iteration_complexity (G_bound := Real.sqrt 2) (D₀ := 2 * (d : ℝ) * Real.log 2)
    S (Real.sqrt_pos.mpr (by norm_num)) hε
    (by rw [vnRegularizer_μ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring) hN_pos
    (by rw [vnRegularizer_μ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        convert hN using 2; ring)
    (fun Z hZ ↦ by rw [S.init_state]; exact (vnRegularizer_init_firstOrder hZ).ge)
    (fun t _ ↦ by rw [vnRegularizer_dualNorm]
                  exact jointOpNorm_jointGrad_le_sqrt_two G (S.state_mem_jointSpectraplex t))
    (fun Z hZ ↦ by rw [vnRegularizer_h, S.init_state]
                   exact vnReg_sub_initJointState_le_qubit d hZ)
  rwa [funext (mmwu_isMDASequence_state G (ε / 2) hgrad)] at hres

/-- Explicit ceiling horizon version of `mmwu_iteration_complexity`. -/
theorem mmwu_iteration_complexity_ceil {d : ℕ}
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {ε : ℝ} (hε : 0 < ε) :
    let N := max 1 (Nat.ceil ((8 * Real.log 2 * (d : ℝ)) / ε ^ 2))
    G.viError (avgIterateZero (mmwuState G (ε / 2)) N) ≤ ε ∧
      G.IsAdditiveEpsNash ε (avgIterateZero (mmwuState G (ε / 2)) N) := by
  intro N
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  exact mmwu_iteration_complexity G hε hN_pos (le_max_right 1 _)

/-- **Scale-invariant MMWU `O(d / ε²)` complexity (`thm:mdarate`, `prelims.tex:166`)**:
for any game with `0 < ‖G.payoffObservable‖`, `η = ε / (2 ‖U‖)`, and
`N ≥ ⌈(8 log 2) d / ε²⌉₊`, MMWU computes a Jain–Watrous `ε`-Nash equilibrium
(`IsEpsNashEquilibrium ε`, tolerance `ε ‖U‖`). -/
theorem mmwu_isEpsNashEquilibrium {d : ℕ}
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {ε : ℝ} (hε : 0 < ε)
    (hU : 0 < ‖G.payoffObservable‖) {N : ℕ} (hN_pos : 0 < N)
    (hN : Nat.ceil ((8 * Real.log 2 * (d : ℝ)) / ε ^ 2) ≤ N) :
    G.viError (avgIterateZero (mmwuState G (ε / (2 * ‖G.payoffObservable‖))) N) ≤
        ε * ‖G.payoffObservable‖ ∧
      G.IsEpsNashEquilibrium ε
        (avgIterateZero (mmwuState G (ε / (2 * ‖G.payoffObservable‖))) N) := by
  let hgrad : ∀ X ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
      IsJointHermitian (G.jointGrad X) := fun X hX ↦
    G.jointGrad_isJointHermitian (isJointHermitian_of_mem_jointSpectraplex hX)
  let S := mmwu_isMDASequence G (ε / (2 * ‖G.payoffObservable‖)) hgrad
  have hres := mda_iteration_complexity
    (G_bound := Real.sqrt 2 * ‖G.payoffObservable‖) (D₀ := 2 * (d : ℝ) * Real.log 2)
    S (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hU) (mul_pos hε hU)
    (by rw [vnRegularizer_μ, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [hU.ne'])
    hN_pos
    (by rw [vnRegularizer_μ, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        convert hN using 2; field_simp [hU.ne', hε.ne']; ring)
    (fun Z hZ ↦ by rw [S.init_state]; exact (vnRegularizer_init_firstOrder hZ).ge)
    (fun t _ ↦ by rw [vnRegularizer_dualNorm]
                  exact jointOpNorm_jointGrad_le_sqrt_two_mul_opNorm G
                    (S.state_mem_jointSpectraplex t))
    (fun Z hZ ↦ by rw [vnRegularizer_h, S.init_state]
                   exact vnReg_sub_initJointState_le_qubit d hZ)
  rw [funext (mmwu_isMDASequence_state G (ε / (2 * ‖G.payoffObservable‖)) hgrad)] at hres
  exact ⟨hres.1, (QuantumZeroSumGame.isEpsNashEquilibrium_def ..).mpr hres.2⟩

end MDAConvergence

/-! ### Section 5: Regularizer-Induced Dimensionality Dependence -/

section DimensionalityDependence

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

private lemma single_diag_mem_spectraplex_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) : Matrix.single a a (1 : ℂ) ∈ spectraplex ι := by
  rw [mem_spectraplex_iff, Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    · simp only [dotProduct, Matrix.mulVec, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp only [and_self, ↓reduceIte, one_mul, Pi.star_apply, Complex.star_def,
            Complex.conj_mul']
          exact_mod_cast sq_nonneg ‖v a‖
        · intro j _ hja; simp [Ne.symm hja]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro i _ hia
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
        simp [Ne.symm hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp [Matrix.trace, Matrix.diag, Matrix.single_apply]

private lemma single_conjTranspose {ι : Type*} [DecidableEq ι] (a : ι) :
    (Matrix.single a a (1 : ℂ))ᴴ = Matrix.single a a (1 : ℂ) := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]

private lemma schattenNorm_two_sq_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) :
    Matrix.schattenNorm 2 (Matrix.single a a (1 : ℂ)) ^ 2 = 1 := by
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, single_conjTranspose]
  simp

private lemma schattenNorm_two_sq_le_one_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) : Matrix.schattenNorm 2 ρ ^ 2 ≤ 1 := by
  have hle := Matrix.schattenNorm_anti_left zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) ρ
  have h1 : Matrix.schattenNorm 1 ρ = 1 := schattenNorm_one_eq_one_of_isDensityMatrix hρ
  have hle1 : Matrix.schattenNorm 2 ρ ≤ 1 := hle.trans_eq h1
  have hsq := pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 ρ) hle1 2
  linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]

private lemma re_trace_mul_nonneg_of_psd {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Complex.re (A * B).trace := by
  classical
  obtain ⟨U, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨V, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have htr : (star U * U * (star V * V)).trace = ((U * Vᴴ)ᴴ * (U * Vᴴ)).trace := by
    simp only [Matrix.star_eq_conjTranspose]
    rw [← Matrix.mul_assoc (Uᴴ * U) Vᴴ V, Matrix.trace_mul_comm _ V,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [htr]
  change 0 ≤ RCLike.re ((U * Vᴴ)ᴴ * (U * Vᴴ)).trace
  rw [← Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  exact sq_nonneg _

private lemma schattenNorm_two_sq_sub_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : P.IsDensityMatrix) (hQ : Q.IsDensityMatrix) :
    Matrix.schattenNorm 2 (P - Q) ^ 2 ≤ 2 := by
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
    (hP.isHermitian.sub hQ.isHermitian).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, RCLike.re_to_complex,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, Matrix.trace_mul_comm Q P]
  have hP2 : Complex.re (P * P).trace ≤ 1 := by
    have h := schattenNorm_two_sq_le_one_of_isDensityMatrix hP
    rwa [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hP.isHermitian.eq,
      RCLike.re_to_complex] at h
  have hQ2 : Complex.re (Q * Q).trace ≤ 1 := by
    have h := schattenNorm_two_sq_le_one_of_isDensityMatrix hQ
    rwa [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hQ.isHermitian.eq,
      RCLike.re_to_complex] at h
  have hPQ : 0 ≤ Complex.re (P * Q).trace :=
    re_trace_mul_nonneg_of_psd hP.posSemidef hQ.posSemidef
  linarith

private lemma schattenNorm_two_sq_single_sub_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u v : ι} (huv : u ≠ v) :
    Matrix.schattenNorm 2 (Matrix.single u u (1 : ℂ) - Matrix.single v v (1 : ℂ)) ^ 2 = 2 := by
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  have htr : ((Matrix.single u u (1 : ℂ) - Matrix.single v v (1 : ℂ))ᴴ *
      (Matrix.single u u (1 : ℂ) - Matrix.single v v (1 : ℂ))).trace = 2 := by
    rw [Matrix.conjTranspose_sub, single_conjTranspose, single_conjTranspose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp [huv, huv.symm]
    norm_num
  rw [htr, RCLike.re_to_complex]
  norm_num

/-- Symmetry of the squared Frobenius Bregman divergence:
`bregDiv frobReg frobGradH X Y = bregDiv frobReg frobGradH Y X`. -/
theorem bregDiv_frobReg_comm (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    bregDiv frobReg frobGradH X Y = bregDiv frobReg frobGradH Y X := by
  rw [bregDiv_frobReg, bregDiv_frobReg, ← neg_sub Y X, jointFrobNorm_neg]

private lemma re_trace_maximallyMixed_conjTranspose_mul (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    Complex.re ((maximallyMixed ι)ᴴ * maximallyMixed ι).trace = (Fintype.card ι : ℝ)⁻¹ := by
  have h0 : (maximallyMixed ι).IsDensityMatrix :=
    mem_spectraplex_iff.mp (maximallyMixed_mem_spectraplex ι)
  rw [h0.isHermitian.eq]
  nth_rw 1 [maximallyMixed_def]
  rw [smul_mul_assoc, one_mul, Matrix.trace_smul, h0.trace]
  simp [Complex.real_smul]

/-- Exact squared Frobenius Bregman divergence from `initJointState ιA ιB` on `jointSpectraplex`. -/
theorem bregDiv_frobReg_initJointState_eq [Nonempty ιA] [Nonempty ιB]
    {X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hX : X ∈ jointSpectraplex ιA ιB) :
    bregDiv frobReg frobGradH X (initJointState ιA ιB) =
      (1 / 2 : ℝ) * (Matrix.schattenNorm 2 X.1 ^ 2 - (Fintype.card ιA : ℝ)⁻¹ +
        Matrix.schattenNorm 2 X.2 ^ 2 - (Fintype.card ιB : ℝ)⁻¹) := by
  have hX' := mem_jointSpectraplex_iff.mp hX
  have hinner : jointInner (initJointState ιA ιB) X =
      (Fintype.card ιA : ℝ)⁻¹ + (Fintype.card ιB : ℝ)⁻¹ := by
    rw [jointInner_def, initJointState_fst, initJointState_snd,
      maximallyMixed_def, maximallyMixed_def,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_trivial, star_trivial,
      Matrix.conjTranspose_one, Matrix.conjTranspose_one, smul_mul_assoc, smul_mul_assoc,
      one_mul, one_mul, Matrix.trace_smul, Matrix.trace_smul, hX'.1.trace, hX'.2.trace]
    simp [Complex.real_smul]
  have hnorm0 : jointInner (initJointState ιA ιB) (initJointState ιA ιB) =
      (Fintype.card ιA : ℝ)⁻¹ + (Fintype.card ιB : ℝ)⁻¹ := by
    rw [jointInner_def, initJointState_fst, initJointState_snd,
      re_trace_maximallyMixed_conjTranspose_mul, re_trace_maximallyMixed_conjTranspose_mul]
  rw [bregDiv_frobReg, ← jointInner_self_eq_sq, jointInner_sub_left, jointInner_sub_right,
    jointInner_sub_right, jointInner_comm X (initJointState ιA ιB),
    jointInner_self_eq_jointFrobNormSq, jointFrobNormSq_def, hinner, hnorm0]
  ring

/-- Sharp upper bound on the squared Frobenius Bregman divergence from `initJointState ιA ιB`:
`bregDiv frobReg frobGradH X (initJointState ιA ιB) ≤ 1 - (2 |ιA|)⁻¹ - (2 |ιB|)⁻¹`. -/
theorem bregDiv_frobReg_initJointState_le [Nonempty ιA] [Nonempty ιB]
    {X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hX : X ∈ jointSpectraplex ιA ιB) :
    bregDiv frobReg frobGradH X (initJointState ιA ιB) ≤
      1 - (2 * (Fintype.card ιA : ℝ))⁻¹ - (2 * (Fintype.card ιB : ℝ))⁻¹ := by
  have hX' := mem_jointSpectraplex_iff.mp hX
  rw [bregDiv_frobReg_initJointState_eq hX]
  have h1 := schattenNorm_two_sq_le_one_of_isDensityMatrix hX'.1
  have h2 := schattenNorm_two_sq_le_one_of_isDensityMatrix hX'.2
  have hcA : (1 / 2 : ℝ) * (Fintype.card ιA : ℝ)⁻¹ = (2 * (Fintype.card ιA : ℝ))⁻¹ := by ring
  have hcB : (1 / 2 : ℝ) * (Fintype.card ιB : ℝ)⁻¹ = (2 * (Fintype.card ιB : ℝ))⁻¹ := by ring
  linarith

/-- Exact value of the squared Frobenius Bregman divergence from `initJointState ιA ιB` at any
product pure basis state `(single a a 1, single b b 1)`. -/
theorem bregDiv_frobReg_initJointState_pure_eq [Nonempty ιA] [Nonempty ιB] (a : ιA) (b : ιB) :
    bregDiv frobReg frobGradH (Matrix.single a a (1 : ℂ), Matrix.single b b (1 : ℂ))
        (initJointState ιA ιB) =
      1 - (2 * (Fintype.card ιA : ℝ))⁻¹ - (2 * (Fintype.card ιB : ℝ))⁻¹ := by
  have hmem : (Matrix.single a a (1 : ℂ), Matrix.single b b (1 : ℂ)) ∈ jointSpectraplex ιA ιB := by
    rw [jointSpectraplex_def, Set.mem_prod]
    exact ⟨single_diag_mem_spectraplex_general a, single_diag_mem_spectraplex_general b⟩
  rw [bregDiv_frobReg_initJointState_eq hmem, schattenNorm_two_sq_single,
    schattenNorm_two_sq_single]
  ring

/-- Exact supremum of the squared Frobenius Bregman divergence from `initJointState ιA ιB`:
`sup_{X ∈ C} D_h(Φ₀ ‖ X) = 1 - (2 |ιA|)⁻¹ - (2 |ιB|)⁻¹`. -/
theorem bregDiv_frobReg_initJointState_sSup_eq [Nonempty ιA] [Nonempty ιB] :
    sSup ((fun X ↦ bregDiv frobReg frobGradH (initJointState ιA ιB) X) ''
        jointSpectraplex ιA ιB) =
      1 - (2 * (Fintype.card ιA : ℝ))⁻¹ - (2 * (Fintype.card ιB : ℝ))⁻¹ := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty ιA)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty ιB)
  let X₀ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
    (Matrix.single a₀ a₀ (1 : ℂ), Matrix.single b₀ b₀ (1 : ℂ))
  have hX₀ : X₀ ∈ jointSpectraplex ιA ιB := by
    rw [jointSpectraplex_def, Set.mem_prod]
    exact ⟨single_diag_mem_spectraplex_general a₀, single_diag_mem_spectraplex_general b₀⟩
  have hbdd : BddAbove ((fun X ↦ bregDiv frobReg frobGradH (initJointState ιA ιB) X) ''
      jointSpectraplex ιA ιB) := by
    refine ⟨1 - (2 * (Fintype.card ιA : ℝ))⁻¹ - (2 * (Fintype.card ιB : ℝ))⁻¹, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    dsimp only
    rw [bregDiv_frobReg_comm]
    exact bregDiv_frobReg_initJointState_le hX
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨X₀, hX₀, rfl⟩⟩ ?_
    rintro _ ⟨X, hX, rfl⟩
    dsimp only
    rw [bregDiv_frobReg_comm]
    exact bregDiv_frobReg_initJointState_le hX
  · have heq : bregDiv frobReg frobGradH (initJointState ιA ιB) X₀ =
        1 - (2 * (Fintype.card ιA : ℝ))⁻¹ - (2 * (Fintype.card ιB : ℝ))⁻¹ := by
      rw [bregDiv_frobReg_comm]
      exact bregDiv_frobReg_initJointState_pure_eq a₀ b₀
    rw [← heq]
    exact le_csSup hbdd ⟨X₀, hX₀, rfl⟩

/-- **Erratum disproof (`convergence.tex:304`)**:
the maximum squared Frobenius Bregman divergence from `initJointState ιA ιB` is strictly less
than `1`, and in particular is not equal to `2`. -/
theorem not_bregDiv_frobReg_initJointState_max_eq_two [Nonempty ιA] [Nonempty ιB] :
    sSup ((fun X ↦ bregDiv frobReg frobGradH (initJointState ιA ιB) X) ''
        jointSpectraplex ιA ιB) < 1 ∧
      sSup ((fun X ↦ bregDiv frobReg frobGradH (initJointState ιA ιB) X) ''
        jointSpectraplex ιA ιB) ≠ 2 := by
  rw [bregDiv_frobReg_initJointState_sSup_eq]
  have hposA : (0 : ℝ) < (2 * (Fintype.card ιA : ℝ))⁻¹ := by
    have : 0 < (Fintype.card ιA : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hposB : (0 : ℝ) < (2 * (Fintype.card ιB : ℝ))⁻¹ := by
    have : 0 < (Fintype.card ιB : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  constructor <;> linarith

/-- The full squared Frobenius Bregman diameter of `jointSpectraplex` is at most `2`. -/
theorem bregDiv_frobReg_le_two {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : X ∈ jointSpectraplex ιA ιB) (hY : Y ∈ jointSpectraplex ιA ιB) :
    bregDiv frobReg frobGradH X Y ≤ 2 := by
  have hX' := mem_jointSpectraplex_iff.mp hX
  have hY' := mem_jointSpectraplex_iff.mp hY
  rw [bregDiv_frobReg, jointFrobNorm_sq, jointFrobNormSq_def, Prod.fst_sub, Prod.snd_sub]
  have h1 := schattenNorm_two_sq_sub_le_two hX'.1 hY'.1
  have h2 := schattenNorm_two_sq_sub_le_two hX'.2 hY'.2
  linarith

/-- Attainment of the full squared Frobenius Bregman diameter `2` when both factor dimensions are
at least `2`. -/
theorem bregDiv_frobReg_sSup_eq_two (hA : 2 ≤ Fintype.card ιA) (hB : 2 ≤ Fintype.card ιB) :
    ∃ X ∈ jointSpectraplex ιA ιB, ∃ Y ∈ jointSpectraplex ιA ιB,
      bregDiv frobReg frobGradH X Y = 2 := by
  have : Nontrivial ιA := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial ιB := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne ιA
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne ιB
  let X := (Matrix.single a₁ a₁ (1 : ℂ), Matrix.single b₁ b₁ (1 : ℂ))
  let Y := (Matrix.single a₂ a₂ (1 : ℂ), Matrix.single b₂ b₂ (1 : ℂ))
  refine ⟨X, ?_, Y, ?_, ?_⟩
  · rw [jointSpectraplex_def, Set.mem_prod]
    exact ⟨single_diag_mem_spectraplex_general a₁, single_diag_mem_spectraplex_general b₁⟩
  · rw [jointSpectraplex_def, Set.mem_prod]
    exact ⟨single_diag_mem_spectraplex_general a₂, single_diag_mem_spectraplex_general b₂⟩
  · rw [bregDiv_frobReg, jointFrobNorm_sq, jointFrobNormSq_def]
    simp only [X, Y, Prod.fst_sub, Prod.snd_sub]
    rw [schattenNorm_two_sq_single_sub_single ha, schattenNorm_two_sq_single_sub_single hb]
    norm_num

/-- Exact negative von Neumann entropy Bregman divergence from `initJointState ιA ιB` on
`jointSpectraplex`. -/
theorem bregDiv_vnReg_initJointState_eq [Nonempty ιA] [Nonempty ιB]
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB) :
    bregDiv vnReg vnGradH Z (initJointState ιA ιB) =
      Real.log (Fintype.card ιA : ℝ) + Real.log (Fintype.card ιB : ℝ) -
        Z.1.vonNeumannEntropy - Z.2.vonNeumannEntropy := by
  have h1 := vnRegularizer_init_firstOrder hZ
  rw [vnRegularizer_gradH] at h1
  rw [bregDiv_def, h1, sub_zero]
  exact vnReg_sub_initJointState_eq

/-- Logarithmic upper bound on the von Neumann Bregman divergence from `initJointState ιA ιB`:
`D_h(Z ‖ Φ₀) ≤ log (|ιA| |ιB|)`. -/
theorem bregDiv_vnReg_initJointState_le [Nonempty ιA] [Nonempty ιB]
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB) :
    bregDiv vnReg vnGradH Z (initJointState ιA ιB) ≤
      Real.log ((Fintype.card ιA : ℝ) * Fintype.card ιB) := by
  have h1 := vnRegularizer_init_firstOrder hZ
  rw [vnRegularizer_gradH] at h1
  rw [bregDiv_def, h1, sub_zero]
  exact vnReg_sub_initJointState_le hZ

/-- Linear-in-`d` upper bound on the von Neumann Bregman divergence from `initJointState` on
`d`-qubit systems: `D_h(Z ‖ Φ₀) ≤ 2 d log 2`. -/
theorem bregDiv_vnReg_initJointState_le_qubit (d : ℕ)
    {Z : Matrix (QubitIdx d) (QubitIdx d) ℂ × Matrix (QubitIdx d) (QubitIdx d) ℂ}
    (hZ : Z ∈ jointSpectraplex (QubitIdx d) (QubitIdx d)) :
    bregDiv vnReg vnGradH Z (initJointState (QubitIdx d) (QubitIdx d)) ≤
      2 * (d : ℝ) * Real.log 2 := by
  have h1 := vnRegularizer_init_firstOrder hZ
  rw [vnRegularizer_gradH] at h1
  rw [bregDiv_def, h1, sub_zero]
  exact vnReg_sub_initJointState_le_qubit d hZ

private lemma vonNeumannEntropy_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) :
    (Matrix.single a a (1 : ℂ)).vonNeumannEntropy = 0 := by
  let A : Matrix ι ι ℂ := Matrix.single a a (1 : ℂ)
  have hA : A.IsHermitian := single_conjTranspose a
  have hAA : A * A = A := by simp [A]
  rw [hA.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let v := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hv_ne : v.ofLp ≠ 0 := by
    intro h0
    have hvn : (v : EuclideanSpace ℂ ι) = 0 := by ext k; exact congr_fun h0 k
    rw [hvn, norm_zero] at hv_norm
    norm_num at hv_norm
  have hmul : A *ᵥ v.ofLp = (hA.eigenvalues i : ℂ) • v.ofLp := by
    simpa [v] using hA.mulVec_eigenvectorBasis i
  have hmul2 : (A * A) *ᵥ v.ofLp =
      (hA.eigenvalues i * hA.eigenvalues i : ℂ) • v.ofLp := by
    rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul]
  rw [hAA, hmul] at hmul2
  have hsub : (((hA.eigenvalues i : ℂ) * (hA.eigenvalues i : ℂ) -
      (hA.eigenvalues i : ℂ))) • v.ofLp = 0 := by
    rw [sub_smul, sub_eq_zero]; exact hmul2.symm
  rcases smul_eq_zero.mp hsub with hlam | h0
  · have hre : hA.eigenvalues i * hA.eigenvalues i = hA.eigenvalues i := by
      have := congr_arg Complex.re hlam
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.zero_re] at this
      linarith
    have hfac : hA.eigenvalues i * (hA.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · simp [h0]
    · have : hA.eigenvalues i = 1 := by linarith
      simp [this]
  · exact absurd h0 hv_ne

/-- Exact value of the von Neumann Bregman divergence from `initJointState ιA ιB` at any product
pure basis state `(single a a 1, single b b 1)`. -/
theorem bregDiv_vnReg_initJointState_pure_eq [Nonempty ιA] [Nonempty ιB] (a : ιA) (b : ιB) :
    bregDiv vnReg vnGradH (Matrix.single a a (1 : ℂ), Matrix.single b b (1 : ℂ))
        (initJointState ιA ιB) =
      Real.log ((Fintype.card ιA : ℝ) * Fintype.card ιB) := by
  have hmem : (Matrix.single a a (1 : ℂ), Matrix.single b b (1 : ℂ)) ∈ jointSpectraplex ιA ιB := by
    rw [jointSpectraplex_def, Set.mem_prod]
    exact ⟨single_diag_mem_spectraplex_general a, single_diag_mem_spectraplex_general b⟩
  have hcA : (Fintype.card ιA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcB : (Fintype.card ιB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [bregDiv_vnReg_initJointState_eq hmem, vonNeumannEntropy_single, vonNeumannEntropy_single,
    Real.log_mul hcA hcB]
  ring

/-- Exact supremum of the von Neumann Bregman divergence from `initJointState ιA ιB`:
`sup_{Z ∈ C} D_h(Z ‖ Φ₀) = log (|ιA| |ιB|)`. -/
theorem bregDiv_vnReg_initJointState_sSup_eq [Nonempty ιA] [Nonempty ιB] :
    sSup ((fun Z ↦ bregDiv vnReg vnGradH Z (initJointState ιA ιB)) ''
        jointSpectraplex ιA ιB) =
      Real.log ((Fintype.card ιA : ℝ) * Fintype.card ιB) := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty ιA)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty ιB)
  let Z₀ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
    (Matrix.single a₀ a₀ (1 : ℂ), Matrix.single b₀ b₀ (1 : ℂ))
  have hZ₀ : Z₀ ∈ jointSpectraplex ιA ιB := by
    rw [jointSpectraplex_def, Set.mem_prod]
    exact ⟨single_diag_mem_spectraplex_general a₀, single_diag_mem_spectraplex_general b₀⟩
  have hbdd : BddAbove ((fun Z ↦ bregDiv vnReg vnGradH Z (initJointState ιA ιB)) ''
      jointSpectraplex ιA ιB) :=
    ⟨Real.log ((Fintype.card ιA : ℝ) * Fintype.card ιB),
      by rintro _ ⟨Z, hZ, rfl⟩; exact bregDiv_vnReg_initJointState_le hZ⟩
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨Z₀, hZ₀, rfl⟩⟩ ?_
    rintro _ ⟨Z, hZ, rfl⟩
    exact bregDiv_vnReg_initJointState_le hZ
  · rw [← bregDiv_vnReg_initJointState_pure_eq a₀ b₀]
    exact le_csSup hbdd ⟨Z₀, hZ₀, rfl⟩

/-- **Erratum disproof (`convergence.tex:276, 280, 314`, reversed argument order)**:
when `|ι| ≥ 2`, the quantum relative entropy `D(Φ₀ ‖ |a⟩⟨a|)` with reversed argument order is
`+∞` (`⊤`) at every pure basis state. -/
theorem relativeEntropy_maximallyMixed_pure_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (a : ι) :
    Matrix.relativeEntropy (maximallyMixed ι) (Matrix.single a a (1 : ℂ)) = ⊤ := by
  rw [Matrix.relativeEntropy_eq_top_iff]
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b, hba⟩ := exists_ne a
  intro hker
  let v : ι → ℂ := Pi.single b 1
  have hv_in : v ∈ LinearMap.ker (Matrix.single a a (1 : ℂ)).mulVecLin := by
    rw [LinearMap.mem_ker]
    change (Matrix.single a a (1 : ℂ)) *ᵥ v = 0
    ext i
    simp [Matrix.mulVec, dotProduct, v, Matrix.single_apply, Pi.single_apply, hba.symm]
  have hv_out := hker hv_in
  rw [LinearMap.mem_ker] at hv_out
  have hval : ((maximallyMixed ι).mulVecLin v) b = (((Fintype.card ι : ℝ) : ℂ)⁻¹) := by
    change ((maximallyMixed ι) *ᵥ v) b = _
    rw [maximallyMixed_def]
    simp [Matrix.mulVec, dotProduct, v, Pi.single_apply]
  rw [hv_out, Pi.zero_apply] at hval
  have hc : (((Fintype.card ι : ℝ) : ℂ)⁻¹) ≠ 0 := by
    have h0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr h0)
  exact hc hval.symm

/-- **Erratum disproof (`convergence.tex:314`, `log(4^d)` vs `log(4^d - 1)`)**:
for `1 ≤ d`, at any pure state `Z₀ = (|a₀⟩⟨a₀|, |a₀⟩⟨a₀|)`, the von Neumann Bregman divergence
from `initJointState` equals `log(4^d) = 2 d log 2`, which is strictly greater than
`log(4^d - 1)`. -/
theorem bregDiv_vnReg_initJointState_pure_gt_log_sub_one {d : ℕ} (hd : 1 ≤ d) (a₀ : QubitIdx d) :
    Real.log ((4 : ℝ) ^ d - 1) <
      bregDiv vnReg vnGradH
        (Matrix.single a₀ a₀ (1 : ℂ), Matrix.single a₀ a₀ (1 : ℂ))
        (initJointState (QubitIdx d) (QubitIdx d)) := by
  rw [bregDiv_vnReg_initJointState_pure_eq, card_qubitIdx d]
  have hpow4 : ((2 ^ d : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) = (4 : ℝ) ^ d := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [hpow4]
  have hge4 : (4 : ℝ) ≤ (4 : ℝ) ^ d := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  exact Real.log_lt_log (by linarith) (by linarith)

/-- **OMMWU `O(d / T)` variational error bound (`thm:main-result-entroy`)**:
with step size `η = 1 / 2`, OMMWU satisfies `viError ≤ (4 log 2 · d) / T`. -/
theorem ommw_viError_le {d : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {T : ℕ} (hT : 0 < T) :
    G.viError (avgIterate (ommwState G (1 / 2)) T) ≤ (4 * Real.log 2 * (d : ℝ)) / (T : ℝ) := by
  let hgrad : ∀ X ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
      IsJointHermitian (G.jointGrad X) := fun X hX ↦
    G.jointGrad_isJointHermitian (isJointHermitian_of_mem_jointSpectraplex hX)
  let S := ommwSequence G (by norm_num : (0 : ℝ) < 1 / 2) hgrad
  have hlip : ∀ X ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
      ∀ Y ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
        (vnRegularizer (QubitIdx d) (QubitIdx d)).dualNorm (G.jointGrad X - G.jointGrad Y) ≤
          (1 : ℝ) * (vnRegularizer (QubitIdx d) (QubitIdx d)).primalNorm (X - Y) := by
    intro X _ Y _
    rw [vnRegularizer_dualNorm, vnRegularizer_primalNorm, one_mul]
    exact G.jointOpNorm_jointGrad_sub_le_one X Y
  have hstep : 2 * (1 : ℝ) * (1 / 2 : ℝ) ≤ (vnRegularizer (QubitIdx d) (QubitIdx d)).μ := by
    rw [vnRegularizer_μ]; norm_num
  have hD : ∀ Z ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
      bregDiv (vnRegularizer (QubitIdx d) (QubitIdx d)).h
          (vnRegularizer (QubitIdx d) (QubitIdx d)).gradH Z
          (initJointState (QubitIdx d) (QubitIdx d)) ≤ 2 * (d : ℝ) * Real.log 2 := by
    intro Z hZ
    rw [vnRegularizer_h, vnRegularizer_gradH]
    exact bregDiv_vnReg_initJointState_le_qubit d hZ
  have hvi := ommp_viError_le S (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one hlip hstep hD hT
  have hstate : S.state = ommwState G (1 / 2) :=
    funext (ommwSequence_state G (by norm_num : (0 : ℝ) < 1 / 2) hgrad)
  have hid : (2 * (d : ℝ) * Real.log 2) / ((1 / 2 : ℝ) * (T : ℝ)) =
      (4 * Real.log 2 * (d : ℝ)) / (T : ℝ) := by
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    field_simp [hT_pos.ne']; ring
  rw [hstate, hid] at hvi
  exact hvi

/-- **OMMWU `O(d / ε)` iteration complexity (`thm:main-result-entroy`)**:
for any `ε > 0` and `T > 0` with `(4 log 2 · d) / ε ≤ T`, OMMWU with `η = 1 / 2` computes an
additive `ε`-Nash equilibrium. -/
theorem ommw_iteration_complexity {d : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {ε : ℝ} (hε : 0 < ε)
    {T : ℕ} (hT : 0 < T) (hT_ge : (4 * Real.log 2 * (d : ℝ)) / ε ≤ (T : ℝ)) :
    G.viError (avgIterate (ommwState G (1 / 2)) T) ≤ ε ∧
      G.IsAdditiveEpsNash ε (avgIterate (ommwState G (1 / 2)) T) := by
  have herr := ommw_viError_le G hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hle : (4 * Real.log 2 * (d : ℝ)) / (T : ℝ) ≤ ε := by
    rw [div_le_iff₀ hT_pos]
    have hmul := mul_le_mul_of_nonneg_left hT_ge hε.le
    have hid : ε * ((4 * Real.log 2 * (d : ℝ)) / ε) = 4 * Real.log 2 * (d : ℝ) := by
      field_simp [hε.ne']
    linarith
  have hvi := herr.trans hle
  let hgrad : ∀ X ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
      IsJointHermitian (G.jointGrad X) := fun X hX ↦
    G.jointGrad_isJointHermitian (isJointHermitian_of_mem_jointSpectraplex hX)
  let S := ommwSequence G (by norm_num : (0 : ℝ) < 1 / 2) hgrad
  have hmem : avgIterate (ommwState G (1 / 2)) T ∈ jointSpectraplex (QubitIdx d) (QubitIdx d) :=
    avgIterate_mem_jointSpectraplex hT fun t _ ↦ by
      rw [← ommwSequence_state G (by norm_num : (0 : ℝ) < 1 / 2) hgrad (t + 1)]
      exact S.state_mem_jointSpectraplex (t + 1)
  exact ⟨hvi, G.isAdditiveEpsNash_of_viError_le hmem hvi⟩

/-- Explicit ceiling horizon version of `ommw_iteration_complexity`. -/
theorem ommw_iteration_complexity_ceil {d : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {ε : ℝ} (hε : 0 < ε) :
    let T := max 1 (Nat.ceil ((4 * Real.log 2 * (d : ℝ)) / ε))
    G.viError (avgIterate (ommwState G (1 / 2)) T) ≤ ε ∧
      G.IsAdditiveEpsNash ε (avgIterate (ommwState G (1 / 2)) T) := by
  intro N
  have hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hN_ge : (4 * Real.log 2 * (d : ℝ)) / ε ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  exact ommw_iteration_complexity G hε hN hN_ge

/-- **OMEG `O(2^d / T)` variational error bound (`thm:main-result-l2`)**:
with step size `η = (2 · 2^d)⁻¹`, OMEG satisfies `viError ≤ (2 · 2^d) / T`. -/
theorem omeg_viError_le {d : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {T : ℕ} (hT : 0 < T) :
    G.viError (avgIterate (omegState G (2 * (2 : ℝ) ^ d)⁻¹) T) ≤
      (2 * (2 : ℝ) ^ d) / (T : ℝ) := by
  have hη : (0 : ℝ) < (2 * (2 : ℝ) ^ d)⁻¹ := by positivity
  let S := omegSequence G hη
  have hlip : ∀ X ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
      ∀ Y ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
        (frobRegularizer (QubitIdx d) (QubitIdx d)).dualNorm (G.jointGrad X - G.jointGrad Y) ≤
          (2 : ℝ) ^ d * (frobRegularizer (QubitIdx d) (QubitIdx d)).primalNorm (X - Y) := by
    intro X _ Y _
    rw [frobRegularizer_dualNorm, frobRegularizer_primalNorm]
    exact G.jointFrobNorm_jointGrad_sub_le_two_pow_qubit X Y
  have hstep : 2 * (2 : ℝ) ^ d * (2 * (2 : ℝ) ^ d)⁻¹ ≤
      (frobRegularizer (QubitIdx d) (QubitIdx d)).μ := by
    rw [frobRegularizer_μ, mul_inv_cancel₀ (by positivity)]
  have hD : ∀ Z ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
      bregDiv (frobRegularizer (QubitIdx d) (QubitIdx d)).h
          (frobRegularizer (QubitIdx d) (QubitIdx d)).gradH Z
          (initJointState (QubitIdx d) (QubitIdx d)) ≤ 1 := by
    intro Z hZ
    rw [frobRegularizer_h, frobRegularizer_gradH]
    have h1 := bregDiv_frobReg_initJointState_le hZ
    have hposA : (0 : ℝ) ≤ (2 * (Fintype.card (QubitIdx d) : ℝ))⁻¹ := by positivity
    linarith
  have hvi := ommp_viError_le S hη (by positivity) hlip hstep hD hT
  have hstate : S.state = omegState G (2 * (2 : ℝ) ^ d)⁻¹ :=
    funext (omegSequence_state G hη)
  have hid : (1 : ℝ) / ((2 * (2 : ℝ) ^ d)⁻¹ * (T : ℝ)) = (2 * (2 : ℝ) ^ d) / (T : ℝ) := by
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    field_simp [hT_pos.ne']
  rw [hstate, hid] at hvi
  exact hvi

/-- **OMEG `O(2^d / ε)` iteration complexity (`thm:main-result-l2`)**:
for any `ε > 0` and `T > 0` with `(2 · 2^d) / ε ≤ T`, OMEG with `η = (2 · 2^d)⁻¹` computes an
additive `ε`-Nash equilibrium. -/
theorem omeg_iteration_complexity {d : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {ε : ℝ} (hε : 0 < ε)
    {T : ℕ} (hT : 0 < T) (hT_ge : (2 * (2 : ℝ) ^ d) / ε ≤ (T : ℝ)) :
    G.viError (avgIterate (omegState G (2 * (2 : ℝ) ^ d)⁻¹) T) ≤ ε ∧
      G.IsAdditiveEpsNash ε (avgIterate (omegState G (2 * (2 : ℝ) ^ d)⁻¹) T) := by
  have herr := omeg_viError_le G hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hle : (2 * (2 : ℝ) ^ d) / (T : ℝ) ≤ ε := by
    rw [div_le_iff₀ hT_pos]
    have hmul := mul_le_mul_of_nonneg_left hT_ge hε.le
    have hid : ε * ((2 * (2 : ℝ) ^ d) / ε) = 2 * (2 : ℝ) ^ d := by
      field_simp [hε.ne']
    linarith
  have hvi := herr.trans hle
  have hη : (0 : ℝ) < (2 * (2 : ℝ) ^ d)⁻¹ := by positivity
  let S := omegSequence G hη
  have hmem : avgIterate (omegState G (2 * (2 : ℝ) ^ d)⁻¹) T ∈
      jointSpectraplex (QubitIdx d) (QubitIdx d) :=
    avgIterate_mem_jointSpectraplex hT fun t _ ↦ by
      rw [← omegSequence_state G hη (t + 1)]
      exact S.state_mem_jointSpectraplex (t + 1)
  exact ⟨hvi, G.isAdditiveEpsNash_of_viError_le hmem hvi⟩

/-- Explicit ceiling horizon version of `omeg_iteration_complexity`. -/
theorem omeg_iteration_complexity_ceil {d : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {ε : ℝ} (hε : 0 < ε) :
    let T := max 1 (Nat.ceil ((2 * (2 : ℝ) ^ d) / ε))
    G.viError (avgIterate (omegState G (2 * (2 : ℝ) ^ d)⁻¹) T) ≤ ε ∧
      G.IsAdditiveEpsNash ε (avgIterate (omegState G (2 * (2 : ℝ) ^ d)⁻¹) T) := by
  intro N
  have hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hN_ge : (2 * (2 : ℝ) ^ d) / ε ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  exact omeg_iteration_complexity G hε hN hN_ge

/-- **Scale-invariant OMMWU `O(d / ε)` complexity (`thm:main-result-entroy`, `prelims.tex:166`)**:
for any game with `0 < ‖G.payoffObservable‖`, `η = (2 ‖U‖)⁻¹`, and `(4 log 2 · d) / ε ≤ T`, OMMWU
computes a Jain–Watrous `ε`-Nash equilibrium (`IsEpsNashEquilibrium ε`, tolerance `ε ‖U‖`). -/
theorem ommw_isEpsNashEquilibrium {d : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {ε : ℝ} (hε : 0 < ε)
    (hU : 0 < ‖G.payoffObservable‖) {T : ℕ} (hT : 0 < T)
    (hT_ge : (4 * Real.log 2 * (d : ℝ)) / ε ≤ (T : ℝ)) :
    G.viError (avgIterate (ommwState G (2 * ‖G.payoffObservable‖)⁻¹) T) ≤
        ε * ‖G.payoffObservable‖ ∧
      G.IsEpsNashEquilibrium ε (avgIterate (ommwState G (2 * ‖G.payoffObservable‖)⁻¹) T) := by
  have hη : (0 : ℝ) < (2 * ‖G.payoffObservable‖)⁻¹ := by positivity
  let hgrad : ∀ X ∈ jointSpectraplex (QubitIdx d) (QubitIdx d),
      IsJointHermitian (G.jointGrad X) := fun X hX ↦
    G.jointGrad_isJointHermitian (isJointHermitian_of_mem_jointSpectraplex hX)
  let S := ommwSequence G hη hgrad
  have hres := ommp_iteration_complexity S hη (norm_nonneg _)
    (fun X _ Y _ ↦ by rw [vnRegularizer_dualNorm, vnRegularizer_primalNorm]
                      exact G.jointOpNorm_jointGrad_sub_le X Y)
    (by rw [vnRegularizer_μ, mul_inv_cancel₀ (by positivity)])
    (fun Z hZ ↦ by rw [vnRegularizer_h, vnRegularizer_gradH]
                   exact bregDiv_vnReg_initJointState_le_qubit d hZ)
    (mul_pos hε hU) hT (by convert hT_ge using 1; field_simp [hU.ne', hε.ne']; ring)
  rw [funext (ommwSequence_state G hη hgrad)] at hres
  exact ⟨hres.1, (QuantumZeroSumGame.isEpsNashEquilibrium_def ..).mpr hres.2⟩

/-- **Scale-invariant OMEG `O(2^d / ε)` complexity (`thm:main-result-l2`, `prelims.tex:166`)**:
for any game with `0 < ‖G.payoffObservable‖`, `η = (2 · 2^d ‖U‖)⁻¹`, and `(2 · 2^d) / ε ≤ T`,
OMEG computes a Jain–Watrous `ε`-Nash equilibrium (`IsEpsNashEquilibrium ε`, tolerance `ε ‖U‖`). -/
theorem omeg_isEpsNashEquilibrium {d : ℕ} {Ω : Type*} [Fintype Ω]
    (G : QuantumZeroSumGame (QubitIdx d) (QubitIdx d) Ω) {ε : ℝ} (hε : 0 < ε)
    (hU : 0 < ‖G.payoffObservable‖) {T : ℕ} (hT : 0 < T)
    (hT_ge : (2 * (2 : ℝ) ^ d) / ε ≤ (T : ℝ)) :
    G.viError (avgIterate (omegState G (2 * (2 : ℝ) ^ d * ‖G.payoffObservable‖)⁻¹) T) ≤
        ε * ‖G.payoffObservable‖ ∧
      G.IsEpsNashEquilibrium ε
        (avgIterate (omegState G (2 * (2 : ℝ) ^ d * ‖G.payoffObservable‖)⁻¹) T) := by
  have hη : (0 : ℝ) < (2 * (2 : ℝ) ^ d * ‖G.payoffObservable‖)⁻¹ := by positivity
  let S := omegSequence G hη
  have hres := ommp_iteration_complexity (γ := (2 : ℝ) ^ d * ‖G.payoffObservable‖) (D₀ := 1)
    S hη (by positivity)
    (fun X _ Y _ ↦ by rw [frobRegularizer_dualNorm, frobRegularizer_primalNorm]
                      exact G.jointFrobNorm_jointGrad_sub_le_qubit X Y)
    (by rw [frobRegularizer_μ]; have hne : 2 * (2 : ℝ) ^ d * ‖G.payoffObservable‖ ≠ 0 := by
          positivity
        rw [← mul_assoc, mul_inv_cancel₀ hne])
    (fun Z hZ ↦ by rw [frobRegularizer_h, frobRegularizer_gradH]
                   have h1 := bregDiv_frobReg_initJointState_le hZ
                   have hposA : (0 : ℝ) ≤ (2 * (Fintype.card (QubitIdx d) : ℝ))⁻¹ := by positivity
                   linarith)
    (mul_pos hε hU) hT (by convert hT_ge using 1; field_simp [hU.ne', hε.ne'])
  rw [funext (omegSequence_state G hη)] at hres
  exact ⟨hres.1, (QuantumZeroSumGame.isEpsNashEquilibrium_def ..).mpr hres.2⟩

end DimensionalityDependence

/-! ### Section 6: Non-Vacuity Witness (1-Qubit Quantum Matching Pennies Game) -/

section NonVacuityWitness

/-- Explicit 1-qubit quantum matching pennies game: Roger measures both qubits in the
computational basis and assigns Alice `+1` on matching bits and `-1` on disagreeing bits. -/
def matchingPenniesGame : QuantumZeroSumGame (QubitIdx 1) (QubitIdx 1) (Fin 2) where
  povm
    | 0 => Matrix.diagonal (fun p ↦ if p.1 0 = p.2 0 then (1 : ℂ) else 0)
    | 1 => Matrix.diagonal (fun p ↦ if p.1 0 ≠ p.2 0 then (1 : ℂ) else 0)
  povm_posSemidef := fun ω ↦ by
    fin_cases ω <;> refine Matrix.PosSemidef.diagonal fun p ↦ ?_ <;> split_ifs <;> norm_num
  povm_sum_eq_one := by
    rw [Fin.sum_univ_two]
    ext p q
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; by_cases hbit : p.1 0 = p.2 0 <;> simp [hbit]
    · simp [hpq]
  utility
    | 0 => 1
    | 1 => -1
  utility_mem_Icc := fun ω ↦ by fin_cases ω <;> norm_num

/-- Definition lemma for `matchingPenniesGame`. -/
theorem matchingPenniesGame_def :
    matchingPenniesGame =
      { povm := fun
          | 0 => Matrix.diagonal (fun p ↦ if p.1 0 = p.2 0 then (1 : ℂ) else 0)
          | 1 => Matrix.diagonal (fun p ↦ if p.1 0 ≠ p.2 0 then (1 : ℂ) else 0)
        povm_posSemidef := fun ω ↦ by
          fin_cases ω <;> refine Matrix.PosSemidef.diagonal fun p ↦ ?_ <;>
            split_ifs <;> norm_num
        povm_sum_eq_one := by
          rw [Fin.sum_univ_two]
          ext p q
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
          by_cases hpq : p = q
          · subst hpq; by_cases hbit : p.1 0 = p.2 0 <;> simp [hbit]
          · simp [hpq]
        utility := fun
          | 0 => 1
          | 1 => -1
        utility_mem_Icc := fun ω ↦ by fin_cases ω <;> norm_num } := by rfl

/-- The payoff observable of `matchingPenniesGame` has unit L2 operator norm `‖U‖ = 1`. -/
theorem matchingPenniesGame_opNorm : ‖matchingPenniesGame.payoffObservable‖ = 1 := by
  refine le_antisymm matchingPenniesGame.l2_opNorm_payoffObservable_le_one ?_
  let p₀ : QubitIdx 1 × QubitIdx 1 := (fun _ ↦ 0, fun _ ↦ 0)
  have hentry : matchingPenniesGame.payoffObservable p₀ p₀ = 1 := by
    rw [QuantumZeroSumGame.payoffObservable_def, Fin.sum_univ_two]
    simp [matchingPenniesGame_def, p₀]
  have hle := Matrix.norm_apply_le_l2_opNorm matchingPenniesGame.payoffObservable p₀ p₀
  rwa [hentry, norm_one] at hle

/-- On `matchingPenniesGame`, `IsEpsNashEquilibrium ε` coincides with `IsAdditiveEpsNash ε`. -/
theorem matchingPenniesGame_isEpsNashEquilibrium_iff (ε : ℝ)
    (Ψ : Matrix (QubitIdx 1) (QubitIdx 1) ℂ × Matrix (QubitIdx 1) (QubitIdx 1) ℂ) :
    matchingPenniesGame.IsEpsNashEquilibrium ε Ψ ↔
      matchingPenniesGame.IsAdditiveEpsNash ε Ψ := by
  rw [QuantumZeroSumGame.isEpsNashEquilibrium_def, matchingPenniesGame_opNorm, mul_one]

/-- **Joint non-vacuity witness**: for any `ε > 0`, explicit positive iteration counts exist
certifying `IsEpsNashEquilibrium ε` on `matchingPenniesGame` for OMMWU, OMEG, and MMWU. -/
theorem nonvacuity_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ T_ommw T_omeg T_mmwu : ℕ, 0 < T_ommw ∧ 0 < T_omeg ∧ 0 < T_mmwu ∧
      matchingPenniesGame.IsEpsNashEquilibrium ε
        (avgIterate (ommwState matchingPenniesGame (1 / 2)) T_ommw) ∧
      matchingPenniesGame.IsEpsNashEquilibrium ε
        (avgIterate (omegState matchingPenniesGame (2 * (2 : ℝ) ^ 1)⁻¹) T_omeg) ∧
      matchingPenniesGame.IsEpsNashEquilibrium ε
        (avgIterateZero (mmwuState matchingPenniesGame (ε / 2)) T_mmwu) := by
  let T_ommw := max 1 (Nat.ceil ((4 * Real.log 2 * (1 : ℕ)) / ε))
  let T_omeg := max 1 (Nat.ceil ((2 * (2 : ℝ) ^ 1) / ε))
  let T_mmwu := max 1 (Nat.ceil ((8 * Real.log 2 * (1 : ℕ)) / ε ^ 2))
  refine ⟨T_ommw, T_omeg, T_mmwu,
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _),
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _),
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _), ?_, ?_, ?_⟩
  · rw [matchingPenniesGame_isEpsNashEquilibrium_iff]
    exact (ommw_iteration_complexity_ceil matchingPenniesGame hε).2
  · rw [matchingPenniesGame_isEpsNashEquilibrium_iff]
    exact (omeg_iteration_complexity_ceil matchingPenniesGame hε).2
  · rw [matchingPenniesGame_isEpsNashEquilibrium_iff]
    exact (mmwu_iteration_complexity_ceil matchingPenniesGame hε).2

end NonVacuityWitness

end Papers.arxiv_2311_10859

end
