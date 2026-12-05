module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant R. Hecht, Eleonora M. Botta,
   "Particle Swarm Optimization-Based Co-State Initialization for Low-Thrust Minimum-Fuel
   Trajectory Optimization", arXiv:2302.04128, https://arxiv.org/abs/2302.04128. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04128.OptimalControl
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.Wronskian
public import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Indirect Shooting, Variational State Transition Matrix, and Saltation Jump Calculus

Formalizes the single-shooting TPBVP formulation, energy-to-fuel homotopy continuation schedule,
state transition matrix (STM) variational ODE, Hamiltonian trace-zero determinant conservation,
bang-bang saltation jump matrix via the implicit function theorem and backward Kolmogorov
sensitivity, multi-jump STM product, and 7-by-7 shooting Jacobian from Section 3 of Hecht and
Botta (`arXiv:2302.04128`) under standard Lean axioms.

## Main declarations

- `continuationEps`, `paperContinuationN`: quadratic energy-to-fuel continuation schedule
  $\epsilon_j = (j^2 - 1)/(N^2 - 1)$ with endpoints $\epsilon_N = 1$, $\epsilon_1 = 0$,
  monotonicity, and `[0, 1]` range bounds.
- `initFullState`, `initCostateCLM`, `terminalResidualCLM`, `terminalResidual`, `matOfCLM`,
  `shootingJacOfSTM`, `hasFDerivAt_shootingResidual`: initial state embedding, terminal shooting
  residual $\mathbf{e}(t_f)$, matrix-operator equivalence, and extraction of the 7-by-7 shooting
  Jacobian from the 14-by-14 STM.
- `exists_contDiff_compactSupport_extension`, `smoothFlow`, `contDiff_smoothFlow`,
  `hasDerivWithinAt_stm_variational`, `hasDerivAt_stm_variational`, `det_stm_eq_exp_integral_trace`,
  `trace_fderiv_fullODERHSWithThrottle_eq_zero`, `det_stm_eq_one_of_withThrottle`: local $C^\infty$
  compactly supported ODE extension, variational equation $\dot{\boldsymbol{\Phi}} =
  (\partial\dot{\mathbf{y}}/\partial\mathbf{y})\boldsymbol{\Phi}$, Liouville–Jacobi formula, and
  unit determinant along CR3BP optimal state-costate segments.
- `switchingDeriv`, `inner_switchingGradVec_fullODERHSWithThrottle`,
  `hasDerivAt_switchingFun_along_ode`, `saltationMatrix`, `det_saltationMatrix`,
  `saltationMatrix_mul_inv`, `hasFDerivAt_switchedFlow_eq_saltation`, `multiJumpSTM`,
  `det_multiJumpSTM_eq_one`: throttle-independent switching derivative $\dot{S}$, unimodular
  rank-one saltation matrix $\boldsymbol{\Psi}(t_n)$, rigorous implicit-function derivation of
  the jump sensitivity $\boldsymbol{\Phi}_+ \boldsymbol{\Psi}(t_n) \boldsymbol{\Phi}_-$, and
  interleaved multi-jump STM determinant conservation.
- `sampleSwitchState`: explicit Earth–Moon switching-surface witness in `cr3bpFullDomain
  earthMoonMu` certifying nonzero $\dot{S}$, zero ODE Jacobian trace, unit saltation determinant,
  and nontrivial jump matrix ($\boldsymbol{\Psi} \ne \mathbf{I}$).

## Source correspondence

- Section 3.2, Eqs. (29)–(30) (`ms.tex:241-249`): `initFullState`, `terminalResidual`,
  `terminalResidual_eq_zero_iff`.
- Section 3.3, Eqs. (32)–(33) (`ms.tex:261-272`): `continuationEps`, `paperContinuationN`.
- Section 3.3, Eqs. (34)–(39) (`ms.tex:273-294`): `hasDerivAt_stm_variational`,
  `switchingDeriv`, `saltationMatrix`, `hasFDerivAt_switchedFlow_eq_saltation`, `multiJumpSTM`.
- Section 3.3, Eq. (40) (`ms.tex:295-304`): `shootingJacOfSTM`, `hasFDerivAt_shootingResidual`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_04128

open Filter
open scoped ContDiff Interval Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

/-! ### Homotopy Continuation Schedule -/

/-- Quadratic energy-to-fuel homotopy continuation parameter
$\epsilon_j = (j^2 - 1) / (N^2 - 1)$. -/
def continuationEps (N j : ℕ) : ℝ := ((j : ℝ) ^ 2 - 1) / ((N : ℝ) ^ 2 - 1)

theorem continuationEps_def (N j : ℕ) :
    continuationEps N j = ((j : ℝ) ^ 2 - 1) / ((N : ℝ) ^ 2 - 1) := rfl

private lemma continuationEps_denom_pos {N : ℕ} (hN : 1 < N) : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  nlinarith

@[simp] theorem continuationEps_self {N : ℕ} (hN : 1 < N) : continuationEps N N = 1 := by
  rw [continuationEps_def, div_self (continuationEps_denom_pos hN).ne']
@[simp] theorem continuationEps_one (N : ℕ) : continuationEps N 1 = 0 := by
  simp [continuationEps_def]

theorem continuationEps_mem_Icc {N j : ℕ} (hN : 1 < N) (hj₁ : 1 ≤ j) (hj₂ : j ≤ N) :
    continuationEps N j ∈ Set.Icc 0 1 := by
  have hden := continuationEps_denom_pos hN
  have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj₁
  have hjNr : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj₂
  rw [continuationEps_def, Set.mem_Icc, div_le_one hden]
  exact ⟨div_nonneg (by nlinarith) hden.le, by nlinarith⟩

theorem continuationEps_strictMono {N j₁ j₂ : ℕ} (hN : 1 < N) (hj : j₁ < j₂) :
    continuationEps N j₁ < continuationEps N j₂ := by
  have hden := continuationEps_denom_pos hN
  have hjr : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hj
  have hj1_nn : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg j₁
  rw [continuationEps_def, continuationEps_def]; exact div_lt_div_of_pos_right (by nlinarith) hden

theorem strictMono_continuationEps {N : ℕ} (hN : 1 < N) : StrictMono (continuationEps N) :=
  fun _ _ hj => continuationEps_strictMono hN hj

/-- Default number of homotopy continuation iterations $N = 25$ used in the paper. -/
def paperContinuationN : ℕ := 25

theorem paperContinuationN_def : paperContinuationN = 25 := rfl
theorem one_lt_paperContinuationN : 1 < paperContinuationN := by rw [paperContinuationN_def]; decide
theorem continuationEps_paper_start : continuationEps paperContinuationN paperContinuationN = 1 :=
  continuationEps_self one_lt_paperContinuationN
theorem continuationEps_paper_end : continuationEps paperContinuationN 1 = 0 :=
  continuationEps_one paperContinuationN

/-! ### Initial State Embedding, Terminal Residual, Matrix-CLM Algebra, and 7x7 Jacobian -/

/-- Construct the 14D initial state-costate vector
$\mathbf{y}(t_i) = [\mathbf{r}_i^T, \mathbf{v}_i^T, 1, \boldsymbol{\lambda}^T(t_i)]^T$. -/
def initFullState (r_i v_i : EuclideanSpace ℝ (Fin 3)) (lam_i : EuclideanSpace ℝ (Fin 7)) :
    EuclideanSpace ℝ (Fin 14) :=
  packFullState (packState r_i v_i 1) lam_i

theorem initFullState_def (r_i v_i : EuclideanSpace ℝ (Fin 3)) (lam_i : EuclideanSpace ℝ (Fin 7)) :
    initFullState r_i v_i lam_i = packFullState (packState r_i v_i 1) lam_i := rfl

/-- Continuous linear inclusion of the 7D initial costate $\boldsymbol{\lambda}(t_i)$ into the
costate block of `EuclideanSpace ℝ (Fin 14)`. -/
def initCostateCLM : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 14) :=
  let L : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] EuclideanSpace ℝ (Fin 14) :=
    { toFun := fun lam => packFullState 0 lam
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  ⟨L, L.continuous_of_finiteDimensional⟩

@[simp, grind =] theorem initCostateCLM_apply (lam : EuclideanSpace ℝ (Fin 7)) :
    initCostateCLM lam = packFullState 0 lam := rfl

theorem hasFDerivAt_initFullState (r_i v_i : EuclideanSpace ℝ (Fin 3))
    (lam_i : EuclideanSpace ℝ (Fin 7)) :
    HasFDerivAt (initFullState r_i v_i) initCostateCLM lam_i := by
  have heq : initFullState r_i v_i =
      fun lam => packFullState (packState r_i v_i 1) 0 + initCostateCLM lam := by
    ext lam k; simp [initFullState_def, initCostateCLM_apply]
  rw [heq]; exact initCostateCLM.hasFDerivAt.const_add _

/-- Continuous linear extraction of the 7D shooting output components
$(\mathbf{r}_f, \mathbf{v}_f, \lambda_m)$ from a 14D terminal state-costate vector. -/
def terminalResidualCLM : EuclideanSpace ℝ (Fin 14) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  packStateCLM.comp (fullPosPart.prod (fullVelPart.prod fullMassCostate))

@[simp, grind =] theorem terminalResidualCLM_apply (y : EuclideanSpace ℝ (Fin 14)) :
    terminalResidualCLM y = packState (fullPosPart y) (fullVelPart y) (fullMassCostate y) := rfl

/-- Terminal TPBVP residual vector
$\mathbf{e}(t_f) = [\mathbf{r}(t_f) - \mathbf{r}_f;\, \mathbf{v}(t_f) - \mathbf{v}_f;\,
\lambda_m(t_f)]$. -/
def terminalResidual (r_f v_f : EuclideanSpace ℝ (Fin 3)) (y_f : EuclideanSpace ℝ (Fin 14)) :
    EuclideanSpace ℝ (Fin 7) :=
  terminalResidualCLM y_f - packState r_f v_f 0

theorem terminalResidual_def (r_f v_f : EuclideanSpace ℝ (Fin 3))
    (y_f : EuclideanSpace ℝ (Fin 14)) :
    terminalResidual r_f v_f y_f = terminalResidualCLM y_f - packState r_f v_f 0 := rfl

theorem terminalResidual_eq_zero_iff (r_f v_f : EuclideanSpace ℝ (Fin 3))
    (y_f : EuclideanSpace ℝ (Fin 14)) :
    terminalResidual r_f v_f y_f = 0 ↔
      fullPosPart y_f = r_f ∧ fullVelPart y_f = v_f ∧ fullMassCostate y_f = 0 := by
  rw [terminalResidual_def, sub_eq_zero, terminalResidualCLM_apply, packState_inj]

theorem hasFDerivAt_terminalResidual (r_f v_f : EuclideanSpace ℝ (Fin 3))
    (y_f : EuclideanSpace ℝ (Fin 14)) :
    HasFDerivAt (terminalResidual r_f v_f) terminalResidualCLM y_f :=
  terminalResidualCLM.hasFDerivAt.sub_const _

/-- Matrix representation of a continuous linear endomorphism on `EuclideanSpace ℝ (Fin d)` in
the standard orthonormal basis. -/
def matOfCLM {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm L.toLinearMap

theorem matOfCLM_def {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    matOfCLM L = Matrix.toEuclideanLin.symm L.toLinearMap := rfl
@[simp] theorem toEuclideanLin_matOfCLM {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (matOfCLM L).toEuclideanLin = L.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply L.toLinearMap
theorem toContinuousLinearMap_matOfCLM {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (matOfCLM L).toEuclideanLin.toContinuousLinearMap = L := by
  ext x i
  exact congrArg (fun f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) => f x i)
    (toEuclideanLin_matOfCLM L)
@[simp] theorem matOfCLM_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matOfCLM M.toEuclideanLin.toContinuousLinearMap = M :=
  Matrix.toEuclideanLin.symm_apply_apply M
@[simp] theorem matOfCLM_id {d : ℕ} :
    matOfCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = 1 := by simp [matOfCLM_def]
@[simp] theorem matOfCLM_comp {d : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    matOfCLM (L₁.comp L₂) = matOfCLM L₁ * matOfCLM L₂ := by
  simpa [matOfCLM_def] using
    (Matrix.toLpLin_symm_comp (p := 2) (q := 2) (r := 2) L₁.toLinearMap L₂.toLinearMap)
@[simp] theorem matOfCLM_add {d : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    matOfCLM (L₁ + L₂) = matOfCLM L₁ + matOfCLM L₂ := by simp [matOfCLM_def]
@[simp] theorem matOfCLM_smul {d : ℕ} (a : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    matOfCLM (a • L) = a • matOfCLM L := by simp [matOfCLM_def]

theorem matOfCLM_apply {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : matOfCLM L i j = L (WithLp.toLp 2 (Pi.single j (1 : ℝ))) i := by
  have h := congrArg (fun f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) =>
    f (WithLp.toLp 2 (Pi.single j (1 : ℝ))) i) (toEuclideanLin_matOfCLM L)
  change (matOfCLM L *ᵥ Pi.single j (1 : ℝ)) i = L (WithLp.toLp 2 (Pi.single j (1 : ℝ))) i at h
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at h; exact h.symm

private def matOfCLMCLM (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  let M : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      Matrix (Fin d) (Fin d) ℝ :=
    { toFun := matOfCLM, map_add' := matOfCLM_add, map_smul' := matOfCLM_smul }
  ⟨M, M.continuous_of_finiteDimensional⟩

theorem hasDerivAt_matOfCLM {d : ℕ}
    {L : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {L' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hL : HasDerivAt L L' t) : HasDerivAt (fun s => matOfCLM (L s)) (matOfCLM L') t :=
  (matOfCLMCLM d).hasFDerivAt.comp_hasDerivAt t hL

theorem hasDerivWithinAt_matOfCLM {d : ℕ}
    {L : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {L' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {S : Set ℝ} {t : ℝ}
    (hL : HasDerivWithinAt L L' S t) :
    HasDerivWithinAt (fun s => matOfCLM (L s)) (matOfCLM L') S t :=
  (matOfCLMCLM d).hasFDerivAt.comp_hasDerivWithinAt t hL

/-- Extract the 7-by-7 shooting Jacobian $\partial\mathbf{Z}/\partial\boldsymbol{\lambda}(t_i)$
from the 14-by-14 state transition matrix $\boldsymbol{\Phi}(t_f, t_i)$, taking rows
`0..5, 13` (`r_f, v_f, λ_m(t_f)`) and columns `7..13` (`λ_r, λ_v, λ_m` at `t_i`). -/
def shootingJacOfSTM (Φ : Matrix (Fin 14) (Fin 14) ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j => Φ (if i = 6 then 13 else Fin.castAdd 7 i) (Fin.natAdd 7 j)

theorem shootingJacOfSTM_def (Φ : Matrix (Fin 14) (Fin 14) ℝ) :
    shootingJacOfSTM Φ =
      Matrix.of fun i j => Φ (if i = 6 then 13 else Fin.castAdd 7 i) (Fin.natAdd 7 j) := rfl

@[simp, grind =] theorem shootingJacOfSTM_apply (Φ : Matrix (Fin 14) (Fin 14) ℝ) (i j : Fin 7) :
    shootingJacOfSTM Φ i j = Φ (if i = 6 then 13 else Fin.castAdd 7 i) (Fin.natAdd 7 j) := rfl

theorem shootingJacOfSTM_toEuclideanLin (Φ : Matrix (Fin 14) (Fin 14) ℝ) :
    (shootingJacOfSTM Φ).toEuclideanLin.toContinuousLinearMap =
      terminalResidualCLM.comp (Φ.toEuclideanLin.toContinuousLinearMap.comp initCostateCLM) := by
  ext lam i
  have hsum : ∀ r : Fin 14, ∑ j : Fin 7, Φ r (Fin.natAdd 7 j) * lam j =
      (Φ *ᵥ (packFullState 0 lam).ofLp) r := fun r => by
    rw [Matrix.mulVec, dotProduct,
      Fin.sum_univ_add (fun k : Fin 14 => Φ r k * packFullState 0 lam k) (a := 7) (b := 7)]
    simp [packFullState_apply_castAdd, packFullState_apply_natAdd]
  simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
    initCostateCLM_apply, terminalResidualCLM_apply, Matrix.toLpLin_apply, dotProduct,
    Matrix.mulVec_apply]
  fin_cases i
  · exact (hsum 0).trans (by simp [fullPosPart_def, posPart_apply, statePart_apply_fin])
  · exact (hsum 1).trans (by simp [fullPosPart_def, posPart_apply, statePart_apply_fin])
  · exact (hsum 2).trans (by simp [fullPosPart_def, posPart_apply, statePart_apply_fin])
  · exact (hsum 3).trans (by simp [fullVelPart_def, velPart_apply, statePart_apply_fin])
  · exact (hsum 4).trans (by simp [fullVelPart_def, velPart_apply, statePart_apply_fin])
  · exact (hsum 5).trans (by simp [fullVelPart_def, velPart_apply, statePart_apply_fin])
  · exact (hsum 13).trans (by simp [fullMassCostate_def, massPart_apply, costatePart_apply_fin])

private lemma shootingJacOfSTM_apply_lt_six (Φ : Matrix (Fin 14) (Fin 14) ℝ) {i j : Fin 7}
    (hi : i.val < 6) : shootingJacOfSTM Φ i j = Φ (Fin.castAdd 7 i) (Fin.natAdd 7 j) := by
  rw [shootingJacOfSTM_apply, ite_eq_right_iff.mpr fun h => by
    have hv := congrArg Fin.val h; dsimp at hv; omega]

theorem shootingJacOfSTM_pos_posCostate (Φ : Matrix (Fin 14) (Fin 14) ℝ) (i j : Fin 3) :
    shootingJacOfSTM Φ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      Φ ⟨i.val, by omega⟩ ⟨j.val + 7, by omega⟩ := by
  rw [shootingJacOfSTM_apply_lt_six _ (by simp; omega)]; congr 1; exact Fin.ext (Nat.add_comm _ _)

theorem shootingJacOfSTM_pos_velCostate (Φ : Matrix (Fin 14) (Fin 14) ℝ) (i j : Fin 3) :
    shootingJacOfSTM Φ ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩ =
      Φ ⟨i.val, by omega⟩ ⟨j.val + 10, by omega⟩ := by
  rw [shootingJacOfSTM_apply_lt_six _ (by simp; omega)]; congr 1; exact Fin.ext (Nat.add_comm _ _)

theorem shootingJacOfSTM_pos_massCostate (Φ : Matrix (Fin 14) (Fin 14) ℝ) (i : Fin 3) :
    shootingJacOfSTM Φ ⟨i.val, by omega⟩ 6 = Φ ⟨i.val, by omega⟩ 13 :=
  shootingJacOfSTM_apply_lt_six _ (by simp; omega)

theorem shootingJacOfSTM_vel_posCostate (Φ : Matrix (Fin 14) (Fin 14) ℝ) (i j : Fin 3) :
    shootingJacOfSTM Φ ⟨i.val + 3, by omega⟩ ⟨j.val, by omega⟩ =
      Φ ⟨i.val + 3, by omega⟩ ⟨j.val + 7, by omega⟩ := by
  rw [shootingJacOfSTM_apply_lt_six _ (by simp; omega)]; congr 1; exact Fin.ext (Nat.add_comm _ _)

theorem shootingJacOfSTM_vel_velCostate (Φ : Matrix (Fin 14) (Fin 14) ℝ) (i j : Fin 3) :
    shootingJacOfSTM Φ ⟨i.val + 3, by omega⟩ ⟨j.val + 3, by omega⟩ =
      Φ ⟨i.val + 3, by omega⟩ ⟨j.val + 10, by omega⟩ := by
  rw [shootingJacOfSTM_apply_lt_six _ (by simp; omega)]; congr 1; exact Fin.ext (Nat.add_comm _ _)

theorem shootingJacOfSTM_vel_massCostate (Φ : Matrix (Fin 14) (Fin 14) ℝ) (i : Fin 3) :
    shootingJacOfSTM Φ ⟨i.val + 3, by omega⟩ 6 = Φ ⟨i.val + 3, by omega⟩ 13 :=
  shootingJacOfSTM_apply_lt_six _ (by simp; omega)

theorem shootingJacOfSTM_mass_posCostate (Φ : Matrix (Fin 14) (Fin 14) ℝ) (j : Fin 3) :
    shootingJacOfSTM Φ 6 ⟨j.val, by omega⟩ = Φ 13 ⟨j.val + 7, by omega⟩ := by
  simp only [shootingJacOfSTM_apply, ↓reduceIte]; congr 1; exact Fin.ext (Nat.add_comm _ _)

theorem shootingJacOfSTM_mass_velCostate (Φ : Matrix (Fin 14) (Fin 14) ℝ) (j : Fin 3) :
    shootingJacOfSTM Φ 6 ⟨j.val + 3, by omega⟩ = Φ 13 ⟨j.val + 10, by omega⟩ := by
  simp only [shootingJacOfSTM_apply, ↓reduceIte]; congr 1; exact Fin.ext (Nat.add_comm _ _)

theorem shootingJacOfSTM_mass_massCostate (Φ : Matrix (Fin 14) (Fin 14) ℝ) :
    shootingJacOfSTM Φ 6 6 = Φ 13 13 := rfl

/-- Chain rule relating the shooting residual Jacobian
$\partial\mathbf{Z}/\partial\boldsymbol{\lambda}(t_i)$ directly to the 14-by-14 STM. -/
theorem hasFDerivAt_shootingResidual
    {flow : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {Φ_lin : EuclideanSpace ℝ (Fin 14) →L[ℝ] EuclideanSpace ℝ (Fin 14)}
    {r_i v_i r_f v_f : EuclideanSpace ℝ (Fin 3)} {lam_i : EuclideanSpace ℝ (Fin 7)}
    (hflow : HasFDerivAt flow Φ_lin (initFullState r_i v_i lam_i)) :
    HasFDerivAt (fun lam => terminalResidual r_f v_f (flow (initFullState r_i v_i lam)))
      (shootingJacOfSTM (matOfCLM Φ_lin)).toEuclideanLin.toContinuousLinearMap lam_i := by
  have hcomp := (hasFDerivAt_terminalResidual r_f v_f (flow (initFullState r_i v_i lam_i))).comp
    lam_i (hflow.comp lam_i (hasFDerivAt_initFullState r_i v_i lam_i))
  rw [shootingJacOfSTM_toEuclideanLin, toContinuousLinearMap_matOfCLM]; exact hcomp

/-! ### Local $C^\infty$ Compactly Supported Extension, Variational STM, and Trace-Zero Flow -/

/-- Any $C^\infty$ vector field on an open subset `U` of `EuclideanSpace ℝ (Fin 14)` admits a
global $C^\infty$ compactly supported extension agreeing with `F` on an open neighborhood `W`
of any compact subset `K ⊆ U`, with globally bounded Fréchet derivative. -/
theorem exists_contDiff_compactSupport_extension
    {U K : Set (EuclideanSpace ℝ (Fin 14))}
    {F : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F U) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 14)))
      (F_ext : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ F_ext ∧ HasCompactSupport F_ext ∧
        Set.EqOn F_ext F W ∧ ∃ L : ℝ, ∀ y, ‖fderiv ℝ F_ext y‖ ≤ L := by
  classical
  have hball_ex : ∀ x ∈ K, ∃ r > (0 : ℝ), Metric.closedBall x (2 * r) ⊆ U := fun x hx => by
    obtain ⟨δ, _, hδ_sub⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    exact ⟨δ / 3, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hδ_sub⟩
  choose r hr_pos hr_sub using hball_ex
  obtain ⟨s, hs_cover⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x.1 x.2))
    (fun _ => Metric.isOpen_ball) fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
  let W : Set (EuclideanSpace ℝ (Fin 14)) := ⋃ x ∈ s, Metric.ball x.1 (r x.1 x.2)
  let C : Set (EuclideanSpace ℝ (Fin 14)) := ⋃ x ∈ s, Metric.closedBall x.1 (2 * r x.1 x.2)
  have hCU : C ⊆ U := Set.iUnion₂_subset fun x _ => hr_sub x.1 x.2
  have hWU : W ⊆ U := (Set.iUnion₂_mono fun x _ => Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith [hr_pos x.1 x.2]))).trans hCU
  have hC_compact : IsCompact C :=
    s.isCompact_biUnion fun x _ => isCompact_closedBall x.1 (2 * r x.1 x.2)
  let bump : K → ContDiffBump (0 : EuclideanSpace ℝ (Fin 14)) := fun x =>
    ⟨r x.1 x.2, 2 * r x.1 x.2, hr_pos x.1 x.2, by linarith [hr_pos x.1 x.2]⟩
  let χ : EuclideanSpace ℝ (Fin 14) → ℝ := fun y => 1 - ∏ x ∈ s, (1 - bump x (y - x.1))
  have hprod_cd : ∀ t : Finset K, ContDiff ℝ ∞ (fun y => ∏ x ∈ t, (1 - bump x (y - x.1))) := by
    intro t; induction t using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a t ha ih => simpa [Finset.prod_insert ha] using
        (contDiff_const.sub ((bump a).contDiff.comp (contDiff_id.sub contDiff_const))).mul ih
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_const.sub (hprod_cd s)
  have hχ_one : ∀ y ∈ W, χ y = 1 := fun y hy => by
    obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp hy
    have hzero : 1 - bump x (y - x.1) = 0 := by
      rw [(bump x).one_of_mem_closedBall (by simpa [bump, Metric.mem_closedBall, Metric.mem_ball,
        dist_eq_norm] using hyx.le), sub_self]
    simp [χ, Finset.prod_eq_zero (f := fun z => 1 - bump z (y - z.1)) hxs hzero]
  have hχ_zero : ∀ y ∉ C, χ y = 0 := fun y hyC => by
    have hprod : ∏ x ∈ s, (1 - bump x (y - x.1)) = 1 := Finset.prod_eq_one fun x hxs => by
      have hdist : (bump x).rOut ≤ dist (y - x.1) 0 := by
        have hyx : y ∉ Metric.closedBall x.1 (2 * r x.1 x.2) := fun hm =>
          hyC (Set.mem_biUnion hxs hm)
        simp only [bump, Metric.mem_closedBall, dist_eq_norm, not_le] at hyx ⊢
        rw [sub_zero]; exact hyx.le
      rw [(bump x).zero_of_le_dist hdist, sub_zero]
    simp [χ, hprod]
  let F_ext : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14) := fun y =>
    if y ∈ U then χ y • F y else 0
  have hF_ext_U : Set.EqOn F_ext (fun y => χ y • F y) U := fun y hy => by simp [F_ext, hy]
  have hF_ext_C : Set.EqOn F_ext 0 Cᶜ := fun y hy => by
    simp only [F_ext, Pi.zero_apply]; split_ifs <;> [rw [hχ_zero y hy, zero_smul]; rfl]
  have hF_ext_cd : ContDiff ℝ ∞ F_ext := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hyC : y ∈ C
    · exact (hχ_cd.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds (hCU hyC)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds (hCU hyC)) fun z hz => hF_ext_U hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hC_compact.isClosed.isOpen_compl.mem_nhds hyC) fun z hz => hF_ext_C hz)
  have hF_ext_supp : HasCompactSupport F_ext :=
    HasCompactSupport.of_support_subset_isCompact hC_compact fun y hy => by
      by_contra hyC; exact hy (hF_ext_C hyC)
  obtain ⟨L, hL⟩ :=
    (hF_ext_supp.fderiv ℝ).exists_bound_of_continuous (hF_ext_cd.continuous_fderiv (by simp))
  exact ⟨W, F_ext, isOpen_biUnion fun _ _ => Metric.isOpen_ball, by simpa [W] using hs_cover,
    hWU, hF_ext_cd, hF_ext_supp, fun y hy => by
      have h := hF_ext_U (hWU hy); dsimp only at h; rw [h, hχ_one y hy, one_smul], L, hL⟩

/-- Canonical global smooth flow induced by a $C^\infty$ globally bounded-derivative autonomous
field `F_ext` on `EuclideanSpace ℝ (Fin 14)`. -/
def smoothFlow (F_ext : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14))
    (ti tf t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin 14)) (t : ℝ) : EuclideanSpace ℝ (Fin 14) :=
  ODE.nonautFlow (fun _ => F_ext) ti tf t₀ y₀ t

theorem smoothFlow_def (F_ext : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14))
    (ti tf t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin 14)) (t : ℝ) :
    smoothFlow F_ext ti tf t₀ y₀ t = ODE.nonautFlow (fun _ => F_ext) ti tf t₀ y₀ t := rfl

private lemma lipschitz_of_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {L : ℝ} (hF : ContDiff ℝ ∞ F) (hL : ∀ y, ‖fderiv ℝ F y‖ ≤ L) :
    ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖ := fun x y =>
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hF.differentiable (by simp) z) (fun z _ => hL z) (Set.mem_univ y) (Set.mem_univ x)

/-- $C^\infty$ smooth dependence of `smoothFlow` on the initial state `y₀`. -/
theorem contDiff_smoothFlow {F_ext : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {L ti tf t₀ t : ℝ} (hF : ContDiff ℝ ∞ F_ext) (hL : ∀ y, ‖fderiv ℝ F_ext y‖ ≤ L)
    (ht₀ : t₀ ∈ Set.Icc ti tf) (ht : t ∈ Set.Icc ti tf) :
    ContDiff ℝ ∞ (fun y₀ => smoothFlow F_ext ti tf t₀ y₀ t) :=
  ODE.contDiff_infty_nonautFlow ht₀ ht (fun _ _ => hF)
    (fun k => ((hF.continuous_iteratedFDeriv (hm := by simp)).comp continuous_snd).continuousOn)
    (fun _ _ y => hL y)

private lemma hasFDerivAt_flow_integral_aux
    {F_ext : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {L ti tf t₀ s : ℝ} (hF : ContDiff ℝ ∞ F_ext) (hL : ∀ y, ‖fderiv ℝ F_ext y‖ ≤ L)
    (ht₀ : t₀ ∈ Set.Icc ti tf) (hs : s ∈ Set.Icc ti tf) (y₀ : EuclideanSpace ℝ (Fin 14)) :
    let E := EuclideanSpace ℝ (Fin 14)
    let G' : E → ℝ → (E →L[ℝ] E) := fun y r =>
      (fderiv ℝ F_ext (smoothFlow F_ext ti tf t₀ y r)).comp
        (fderiv ℝ (fun z => smoothFlow F_ext ti tf t₀ z r) y)
    ContinuousOn (G' y₀) (Set.Icc ti tf) ∧
    fderiv ℝ (fun y => smoothFlow F_ext ti tf t₀ y s) y₀ =
      ContinuousLinearMap.id ℝ E + ∫ r in t₀..s, G' y₀ r := by
  let E := EuclideanSpace ℝ (Fin 14)
  have hF_lip := lipschitz_of_fderiv_le hF hL
  have hF_cont : ContinuousOn (Function.uncurry fun _ : ℝ => F_ext) (Set.Icc ti tf ×ˢ Set.univ) :=
    (hF.continuous.comp continuous_snd).continuousOn
  let Φ_path : E → C(Set.Icc ti tf, E) := fun y =>
    ⟨fun r : Set.Icc ti tf => ODE.nonautFlow (fun _ => F_ext) ti tf t₀ y r,
      (ODE.continuousOn_nonautFlow ht₀ hF_cont (fun _ _ => hF_lip) y).comp_continuous
        continuous_subtype_val fun r => r.2⟩
  have hpath : ContDiff ℝ ∞ Φ_path := by
    have htop : ((⊤ : ℕ∞) : ℕ∞ω) + 1 = ∞ := by rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    simpa [Φ_path, htop] using ODE.contDiff_nonautFlow_path (n := (⊤ : ℕ∞)) ht₀ hF_cont
      (fun _ _ => hF)
      (fun k _ => ((hF.continuous_iteratedFDeriv (hm := by simp)).comp continuous_snd).continuousOn)
      (fun _ _ => hF_lip)
  let DΦ₀ : E →L[ℝ] C(Set.Icc ti tf, E) := fderiv ℝ Φ_path y₀
  have hDΦ₀ : HasFDerivAt Φ_path DΦ₀ y₀ := (hpath.differentiable (by simp) y₀).hasFDerivAt
  let toCLML : Matrix (Fin 14) (Fin 14) ℝ →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := fun M => M.toEuclideanLin.toContinuousLinearMap
      map_add' := fun M N => by
        apply ContinuousLinearMap.ext; intro x
        change (M + N).toEuclideanLin x = M.toEuclideanLin x + N.toEuclideanLin x
        rw [map_add]; rfl
      map_smul' := fun a M => by
        apply ContinuousLinearMap.ext; intro x
        change (a • M).toEuclideanLin x = a • M.toEuclideanLin x
        rw [map_smul]; rfl }
  let toCLM : Matrix (Fin 14) (Fin 14) ℝ →L[ℝ] (E →L[ℝ] E) :=
    ⟨toCLML, toCLML.continuous_of_finiteDimensional⟩
  let e : Fin 14 → E := fun j => WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hflow_deriv_cont :
      ContinuousOn (fun r : ℝ => fderiv ℝ (fun z => smoothFlow F_ext ti tf t₀ z r) y₀)
        (Set.Icc ti tf) := by
    have hab : ti ≤ tf := ht₀.1.trans ht₀.2
    let M_sub : Set.Icc ti tf → Matrix (Fin 14) (Fin 14) ℝ := fun r i j => DΦ₀ (e j) r i
    have hM_cont : Continuous M_sub := continuous_pi fun i => continuous_pi fun j =>
      (PiLp.continuous_apply 2 (fun _ : Fin 14 => ℝ) i).comp (DΦ₀ (e j)).continuous
    have hsub' : ContinuousOn (fun r : ℝ => toCLM (M_sub (Set.projIcc ti tf hab r)))
        (Set.Icc ti tf) :=
      ((toCLM.continuous.comp hM_cont).comp (continuous_projIcc (h := hab))).continuousOn
    refine hsub'.congr fun r hr => ?_
    have hM_eq : M_sub (Set.projIcc ti tf hab r) =
        matOfCLM (fderiv ℝ (fun z => smoothFlow F_ext ti tf t₀ z r) y₀) := by
      ext i j
      have hr_eval : (fun z => smoothFlow F_ext ti tf t₀ z r) =
          (ContinuousMap.evalCLM (R := ℝ) (⟨r, hr⟩ : Set.Icc ti tf)) ∘ Φ_path := by ext z; rfl
      rw [matOfCLM_apply, hr_eval, ((ContinuousMap.evalCLM (R := ℝ)
        (⟨r, hr⟩ : Set.Icc ti tf)).hasFDerivAt.comp y₀ hDΦ₀).fderiv]
      simp [M_sub, e, Set.projIcc_of_mem hab hr]
    have hval : toCLM (M_sub (Set.projIcc ti tf hab r)) =
        fderiv ℝ (fun z => smoothFlow F_ext ti tf t₀ z r) y₀ := by
      rw [hM_eq]; exact toContinuousLinearMap_matOfCLM _
    exact hval.symm
  have hG'_cont : ContinuousOn (fun r =>
      (fderiv ℝ F_ext (smoothFlow F_ext ti tf t₀ y₀ r)).comp
        (fderiv ℝ (fun z => smoothFlow F_ext ti tf t₀ z r) y₀)) (Set.Icc ti tf) :=
    ((hF.continuous_fderiv (by simp)).comp_continuousOn
      (ODE.continuousOn_nonautFlow ht₀ hF_cont (fun _ _ => hF_lip) y₀)).clm_comp
      hflow_deriv_cont
  refine ⟨hG'_cont, ?_⟩
  let G : E → ℝ → E := fun y r => F_ext (smoothFlow F_ext ti tf t₀ y r)
  let G' : E → ℝ → (E →L[ℝ] E) := fun y r =>
    (fderiv ℝ F_ext (smoothFlow F_ext ti tf t₀ y r)).comp
      (fderiv ℝ (fun z => smoothFlow F_ext ti tf t₀ z r) y)
  have hsub_uIoc : Set.uIoc t₀ s ⊆ Set.Icc ti tf :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₀ hs)
  have hF_lip' : ∀ τ ∈ Set.Icc ti tf, ∀ x y, ‖F_ext x - F_ext y‖ ≤ max L 0 * ‖x - y‖ :=
    fun _ _ x y => (hF_lip x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have hint_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le'' (μ := MeasureTheory.volume)
    (F := G) (F' := G') (x₀ := y₀) (a := t₀) (b := s) (s := Metric.ball y₀ 1)
    (bound := fun _ => max L 0 * Real.exp (max L 0 * (tf - ti))) (Metric.ball_mem_nhds y₀ one_pos)
    (Filter.Eventually.of_forall fun y => ((hF.continuous.comp_continuousOn
      (ODE.continuousOn_nonautFlow ht₀ hF_cont (fun _ _ => hF_lip) y)).mono
      hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)
    (((hF.continuous.comp_continuousOn (ODE.continuousOn_nonautFlow ht₀ hF_cont
      (fun _ _ => hF_lip) y₀)).mono (Set.uIcc_subset_Icc ht₀ hs)).intervalIntegrable)
    ((hG'_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)
    (by rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        refine Filter.Eventually.of_forall fun r hr y _ => ?_
        have hr_mem := hsub_uIoc hr
        have hr_dist : |r - t₀| ≤ tf - ti := by
          rw [abs_le]; constructor <;> linarith [hr_mem.1, hr_mem.2, ht₀.1, ht₀.2]
        exact ((fderiv ℝ F_ext _).opNorm_comp_le _).trans
          (mul_le_mul ((hL _).trans (le_max_left L 0))
            ((ODE.norm_fderiv_nonautFlow_le ht₀ hr_mem hF_cont hF_lip' y).trans
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_dist (le_max_right L 0))))
            (norm_nonneg _) (le_max_right L 0)))
    intervalIntegrable_const
    (by rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        exact Filter.Eventually.of_forall fun r hr y _ =>
          ((hF.differentiable (by simp) _).hasFDerivAt).comp y
            ((contDiff_smoothFlow hF hL ht₀ (hsub_uIoc hr)).differentiable
              (by simp) y).hasFDerivAt)
  rw [show (fun y => smoothFlow F_ext ti tf t₀ y s) = fun y => y + ∫ r in t₀..s, G y r from
    funext fun y => ODE.nonautFlow_eq_integral ht₀ hF_cont (fun _ _ => hF_lip) y hs]
  exact ((hasFDerivAt_id y₀).add hint_deriv).fderiv

/-- Within-interval variational differential equation for the 14-by-14 state transition matrix
$\dot{\boldsymbol{\Phi}}(t, t_0) = (\partial F_{\mathrm{ext}} / \partial \mathbf{y})
\boldsymbol{\Phi}(t, t_0)$ with $\boldsymbol{\Phi}(t_0, t_0) = \mathbf{I}_{14}$. -/
theorem hasDerivWithinAt_stm_variational
    {F_ext : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {L ti tf t₀ : ℝ} (hF : ContDiff ℝ ∞ F_ext) (hL : ∀ y, ‖fderiv ℝ F_ext y‖ ≤ L)
    (ht₀ : t₀ ∈ Set.Icc ti tf) (y₀ : EuclideanSpace ℝ (Fin 14)) :
    let Φ := fun t => matOfCLM (fderiv ℝ (fun y => smoothFlow F_ext ti tf t₀ y t) y₀)
    Φ t₀ = 1 ∧
      ∀ t ∈ Set.Icc ti tf,
        HasDerivWithinAt Φ
          (matOfCLM (fderiv ℝ F_ext (smoothFlow F_ext ti tf t₀ y₀ t)) * Φ t)
          (Set.Icc ti tf) t := by
  intro Φ
  have hinit : Φ t₀ = 1 := by
    have hfun : (fun y => smoothFlow F_ext ti tf t₀ y t₀) = fun y => y :=
      funext fun y => ODE.nonautFlow_init (fun _ => F_ext) ht₀ y
    simp only [Φ, hfun, fderiv_fun_id, matOfCLM_id]
  refine ⟨hinit, fun t ht => ?_⟩
  let E := EuclideanSpace ℝ (Fin 14)
  let G' : ℝ → (E →L[ℝ] E) := fun r =>
    (fderiv ℝ F_ext (smoothFlow F_ext ti tf t₀ y₀ r)).comp
      (fderiv ℝ (fun z => smoothFlow F_ext ti tf t₀ z r) y₀)
  have hab : ti ≤ tf := ht₀.1.trans ht₀.2
  let g : ℝ → (E →L[ℝ] E) := fun r => G' (Set.projIcc ti tf hab r)
  have hg_cont : Continuous g := (hasFDerivAt_flow_integral_aux hF hL ht₀ ht y₀).1.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
    fun r => (Set.projIcc ti tf hab r).2
  have hprim : HasDerivAt (fun s => ContinuousLinearMap.id ℝ E + ∫ r in t₀..s, g r) (g t) t :=
    (hg_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add _
  have hcongr : ∀ s ∈ Set.Icc ti tf,
      fderiv ℝ (fun y => smoothFlow F_ext ti tf t₀ y s) y₀ =
        ContinuousLinearMap.id ℝ E + ∫ r in t₀..s, g r := fun s hs => by
    rw [(hasFDerivAt_flow_integral_aux hF hL ht₀ hs y₀).2]
    congr 1; exact intervalIntegral.integral_congr fun r hr => by
      dsimp only [g]; rw [Set.projIcc_of_mem hab (Set.uIcc_subset_Icc ht₀ hs hr)]
  have hlin : HasDerivWithinAt (fun s => fderiv ℝ (fun y => smoothFlow F_ext ti tf t₀ y s) y₀)
      (G' t) (Set.Icc ti tf) t := by
    refine (hprim.hasDerivWithinAt.congr hcongr (hcongr t ht)).congr_deriv ?_
    dsimp only [g]; rw [Set.projIcc_of_mem hab ht]
  refine (hasDerivWithinAt_matOfCLM hlin).congr_deriv ?_
  dsimp only [G', Φ]; rw [matOfCLM_comp]

/-- Interior variational differential equation for the 14-by-14 state transition matrix. -/
theorem hasDerivAt_stm_variational
    {F_ext : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {L ti tf t₀ : ℝ} (hF : ContDiff ℝ ∞ F_ext) (hL : ∀ y, ‖fderiv ℝ F_ext y‖ ≤ L)
    (ht₀ : t₀ ∈ Set.Icc ti tf) (y₀ : EuclideanSpace ℝ (Fin 14)) :
    let Φ := fun t => matOfCLM (fderiv ℝ (fun y => smoothFlow F_ext ti tf t₀ y t) y₀)
    Φ t₀ = 1 ∧
      ∀ t ∈ Set.Ioo ti tf,
        HasDerivAt Φ
          (matOfCLM (fderiv ℝ F_ext (smoothFlow F_ext ti tf t₀ y₀ t)) * Φ t) t := by
  obtain ⟨hinit, hwithin⟩ := hasDerivWithinAt_stm_variational hF hL ht₀ y₀
  exact ⟨hinit, fun t ht => (hwithin t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

/-- Liouville–Abel–Jacobi determinant formula for the 14-by-14 STM along `smoothFlow`. -/
theorem det_stm_eq_exp_integral_trace
    {F_ext : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {L ti tf t₀ t : ℝ} (hF : ContDiff ℝ ∞ F_ext) (hL : ∀ y, ‖fderiv ℝ F_ext y‖ ≤ L)
    (ht₀ : t₀ ∈ Set.Icc ti tf) (ht : t ∈ Set.Icc ti tf) (y₀ : EuclideanSpace ℝ (Fin 14)) :
    (matOfCLM (fderiv ℝ (fun y => smoothFlow F_ext ti tf t₀ y t) y₀)).det =
      Real.exp (∫ s in t₀..t,
        (matOfCLM (fderiv ℝ F_ext (smoothFlow F_ext ti tf t₀ y₀ s))).trace) := by
  have hF_lip := lipschitz_of_fderiv_le hF hL
  have hF_cont : ContinuousOn (Function.uncurry fun _ : ℝ => F_ext) (Set.Icc ti tf ×ˢ Set.univ) :=
    (hF.continuous.comp continuous_snd).continuousOn
  have hA_cont : ContinuousOn
      (fun s => matOfCLM (fderiv ℝ F_ext (smoothFlow F_ext ti tf t₀ y₀ s))) (Set.Icc ti tf) :=
    (matOfCLMCLM 14).continuous.comp_continuousOn
      ((hF.continuous_fderiv (by simp)).comp_continuousOn
        (ODE.continuousOn_nonautFlow ht₀ hF_cont (fun _ _ => hF_lip) y₀))
  obtain ⟨hinit, hwithin⟩ := hasDerivWithinAt_stm_variational hF hL ht₀ y₀
  have hdet := Matrix.det_eq_exp_integral_trace_mul Set.ordConnected_Icc hA_cont hwithin ht₀ ht
  simpa [hinit] using hdet

private lemma fullODERHSWithThrottle_coord_const_along_axis (μ Tmax c u : ℝ)
    (y : EuclideanSpace ℝ (Fin 14)) (k : Fin 14) (t : ℝ) :
    fullODERHSWithThrottle μ Tmax c u
        (y + t • WithLp.toLp 2 (Pi.single k (1 : ℝ) : Fin 14 → ℝ)) k =
      fullODERHSWithThrottle μ Tmax c u y k := by
  let e : EuclideanSpace ℝ (Fin 14) := WithLp.toLp 2 (Pi.single k (1 : ℝ) : Fin 14 → ℝ)
  have hm : ∀ (m : Fin 14), m ≠ k → (y + t • e) m = y m := fun m hm' => by simp [e, hm']
  have hr_all : k ≠ 0 → k ≠ 1 → k ≠ 2 → fullPosPart (y + t • e) = fullPosPart y :=
    fun h0 h1 h2 => by
      rw [fullPosPart_def, fullPosPart_def, posPart_apply, posPart_apply]
      simp only [statePart_apply_fin]; ext i
      fin_cases i; { exact hm 0 h0.symm }; { exact hm 1 h1.symm }; { exact hm 2 h2.symm }
  have hlr_all : k ≠ 7 → k ≠ 8 → k ≠ 9 → fullPosCostate (y + t • e) = fullPosCostate y :=
    fun h7 h8 h9 => by
      rw [fullPosCostate_def, fullPosCostate_def, posPart_apply, posPart_apply]
      simp only [costatePart_apply_fin]; ext i
      fin_cases i; { exact hm 7 h7.symm }; { exact hm 8 h8.symm }; { exact hm 9 h9.symm }
  have hlv_all : k ≠ 10 → k ≠ 11 → k ≠ 12 → fullVelCostate (y + t • e) = fullVelCostate y :=
    fun h10 h11 h12 => by
      rw [fullVelCostate_def, fullVelCostate_def, velPart_apply, velPart_apply]
      simp only [costatePart_apply_fin]; ext i
      fin_cases i; { exact hm 10 h10.symm }; { exact hm 11 h11.symm }; { exact hm 12 h12.symm }
  have hv_j : ∀ (j : Fin 3), ⟨j.val + 3, by omega⟩ ≠ k →
      fullVelPart (y + t • e) j = fullVelPart y j := fun j hmk => by
    rw [fullVelPart_def, fullVelPart_def, velPart_apply, velPart_apply]
    simp only [statePart_apply_fin]
    fin_cases j <;> exact hm _ (by intro h; apply hmk; rw [← h]; decide)
  have hlv_j : ∀ (j : Fin 3), ⟨j.val + 10, by omega⟩ ≠ k →
      fullVelCostate (y + t • e) j = fullVelCostate y j := fun j hmk => by
    rw [fullVelCostate_def, fullVelCostate_def, velPart_apply, velPart_apply]
    simp only [costatePart_apply_fin]
    fin_cases j <;> exact hm _ (by intro h; apply hmk; rw [← h]; decide)
  have hm_eq : k ≠ 6 → fullMassPart (y + t • e) = fullMassPart y := fun hk => by
    rw [fullMassPart_def, fullMassPart_def, massPart_apply, massPart_apply]
    simp only [statePart_apply_fin]; exact hm 6 hk.symm
  fin_cases k
  · change fullPosPart (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 0 =
      fullPosPart (fullODERHSWithThrottle μ Tmax c u y) 0
    rw [fullPosPart_fullODERHSWithThrottle, fullPosPart_fullODERHSWithThrottle]
    exact hv_j 0 (by decide)
  · change fullPosPart (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 1 =
      fullPosPart (fullODERHSWithThrottle μ Tmax c u y) 1
    rw [fullPosPart_fullODERHSWithThrottle, fullPosPart_fullODERHSWithThrottle]
    exact hv_j 1 (by decide)
  · change fullPosPart (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 2 =
      fullPosPart (fullODERHSWithThrottle μ Tmax c u y) 2
    rw [fullPosPart_fullODERHSWithThrottle, fullPosPart_fullODERHSWithThrottle]
    exact hv_j 2 (by decide)
  · change fullVelPart (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 0 =
      fullVelPart (fullODERHSWithThrottle μ Tmax c u y) 0
    rw [fullVelPart_fullODERHSWithThrottle, fullVelPart_fullODERHSWithThrottle,
      hr_all (by decide) (by decide) (by decide), hm_eq (by decide),
      hlv_all (by decide) (by decide) (by decide)]
    simp only [PiLp.sub_apply, PiLp.add_apply, coriolisAccel_apply_zero]; rw [hv_j 1 (by decide)]
  · change fullVelPart (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 1 =
      fullVelPart (fullODERHSWithThrottle μ Tmax c u y) 1
    rw [fullVelPart_fullODERHSWithThrottle, fullVelPart_fullODERHSWithThrottle,
      hr_all (by decide) (by decide) (by decide), hm_eq (by decide),
      hlv_all (by decide) (by decide) (by decide)]
    simp only [PiLp.sub_apply, PiLp.add_apply, coriolisAccel_apply_one]; rw [hv_j 0 (by decide)]
  · change fullVelPart (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 2 =
      fullVelPart (fullODERHSWithThrottle μ Tmax c u y) 2
    rw [fullVelPart_fullODERHSWithThrottle, fullVelPart_fullODERHSWithThrottle,
      hr_all (by decide) (by decide) (by decide), hm_eq (by decide),
      hlv_all (by decide) (by decide) (by decide)]
    simp [coriolisAccel_apply_two]
  · change fullMassPart (fullODERHSWithThrottle μ Tmax c u (y + t • e)) =
      fullMassPart (fullODERHSWithThrottle μ Tmax c u y)
    rw [fullMassPart_fullODERHSWithThrottle, fullMassPart_fullODERHSWithThrottle]
  · change fullPosCostate (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 0 =
      fullPosCostate (fullODERHSWithThrottle μ Tmax c u y) 0
    rw [fullPosCostate_fullODERHSWithThrottle, fullPosCostate_fullODERHSWithThrottle,
      hr_all (by decide) (by decide) (by decide), hlv_all (by decide) (by decide) (by decide)]
  · change fullPosCostate (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 1 =
      fullPosCostate (fullODERHSWithThrottle μ Tmax c u y) 1
    rw [fullPosCostate_fullODERHSWithThrottle, fullPosCostate_fullODERHSWithThrottle,
      hr_all (by decide) (by decide) (by decide), hlv_all (by decide) (by decide) (by decide)]
  · change fullPosCostate (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 2 =
      fullPosCostate (fullODERHSWithThrottle μ Tmax c u y) 2
    rw [fullPosCostate_fullODERHSWithThrottle, fullPosCostate_fullODERHSWithThrottle,
      hr_all (by decide) (by decide) (by decide), hlv_all (by decide) (by decide) (by decide)]
  · change fullVelCostate (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 0 =
      fullVelCostate (fullODERHSWithThrottle μ Tmax c u y) 0
    rw [fullVelCostate_fullODERHSWithThrottle, fullVelCostate_fullODERHSWithThrottle,
      hlr_all (by decide) (by decide) (by decide)]
    simp only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.transpose_apply, coriolisJac_def]
    rw [hlv_j 1 (by decide)]; ring
  · change fullVelCostate (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 1 =
      fullVelCostate (fullODERHSWithThrottle μ Tmax c u y) 1
    rw [fullVelCostate_fullODERHSWithThrottle, fullVelCostate_fullODERHSWithThrottle,
      hlr_all (by decide) (by decide) (by decide)]
    simp only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.transpose_apply, coriolisJac_def]
    rw [hlv_j 0 (by decide)]; ring
  · change fullVelCostate (fullODERHSWithThrottle μ Tmax c u (y + t • e)) 2 =
      fullVelCostate (fullODERHSWithThrottle μ Tmax c u y) 2
    rw [fullVelCostate_fullODERHSWithThrottle, fullVelCostate_fullODERHSWithThrottle,
      hlr_all (by decide) (by decide) (by decide)]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, coriolisJac_def]
  · change fullMassCostate (fullODERHSWithThrottle μ Tmax c u (y + t • e)) =
      fullMassCostate (fullODERHSWithThrottle μ Tmax c u y)
    rw [fullMassCostate_fullODERHSWithThrottle, fullMassCostate_fullODERHSWithThrottle,
      hm_eq (by decide), hlv_all (by decide) (by decide) (by decide)]

/-- Exact Hamiltonian trace-zero identity: the Jacobian of the 14D state-costate vector field
`fullODERHSWithThrottle` has zero trace everywhere on `cr3bpFullDomain μ`. -/
theorem trace_fderiv_fullODERHSWithThrottle_eq_zero {μ Tmax c u : ℝ}
    {y : EuclideanSpace ℝ (Fin 14)} (hy : y ∈ cr3bpFullDomain μ) (hc : c ≠ 0) :
    (matOfCLM (fderiv ℝ (fullODERHSWithThrottle μ Tmax c u) y)).trace = 0 := by
  have hdiff : DifferentiableAt ℝ (fullODERHSWithThrottle μ Tmax c u) y :=
    ((contDiffOn_fullODERHSWithThrottle μ Tmax c u hc).contDiffAt
      ((isOpen_cr3bpFullDomain μ).mem_nhds hy)).differentiableAt (by simp)
  have hdiag : ∀ k : Fin 14,
      matOfCLM (fderiv ℝ (fullODERHSWithThrottle μ Tmax c u) y) k k = 0 := fun k => by
    let e : EuclideanSpace ℝ (Fin 14) := WithLp.toLp 2 (Pi.single k (1 : ℝ) : Fin 14 → ℝ)
    have hline : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have hf1 : HasDerivAt (fun t : ℝ => fullODERHSWithThrottle μ Tmax c u (y + t • e) k)
        (fderiv ℝ (fullODERHSWithThrottle μ Tmax c u) y e k) 0 := by
      have hp : HasFDerivAt
          ((fun f : EuclideanSpace ℝ (Fin 14) => f k) ∘ fullODERHSWithThrottle μ Tmax c u)
          ((PiLp.proj 2 (fun _ : Fin 14 => ℝ) k).comp
            (fderiv ℝ (fullODERHSWithThrottle μ Tmax c u) y)) (y + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using
          (PiLp.hasFDerivAt_apply 2 (fullODERHSWithThrottle μ Tmax c u y) k).comp y
            hdiff.hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, PiLp.proj_apply] using
        hp.comp_hasDerivAt 0 hline
    have hf2 : HasDerivAt (fun t : ℝ => fullODERHSWithThrottle μ Tmax c u (y + t • e) k) 0 0 := by
      have hconst : (fun t : ℝ => fullODERHSWithThrottle μ Tmax c u (y + t • e) k) =
          fun _ => fullODERHSWithThrottle μ Tmax c u y k :=
        funext fun t => fullODERHSWithThrottle_coord_const_along_axis μ Tmax c u y k t
      rw [hconst]; exact hasDerivAt_const 0 _
    rw [matOfCLM_apply]; exact hf1.unique hf2
  simp [Matrix.trace, Matrix.diag, hdiag]

/-- Unimodularity ($\det \boldsymbol{\Phi} = 1$) along any smooth segment solving
`fullODERHSWithThrottle` inside `cr3bpFullDomain μ`. -/
theorem det_stm_eq_one_of_withThrottle
    {W : Set (EuclideanSpace ℝ (Fin 14))}
    {F_ext : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {μ Tmax c u L ti tf t₀ t : ℝ} {y₀ : EuclideanSpace ℝ (Fin 14)}
    (hF : ContDiff ℝ ∞ F_ext) (hL : ∀ y, ‖fderiv ℝ F_ext y‖ ≤ L)
    (ht₀ : t₀ ∈ Set.Icc ti tf) (ht : t ∈ Set.Icc ti tf)
    (hW_open : IsOpen W) (hW_dom : W ⊆ cr3bpFullDomain μ)
    (hEq : Set.EqOn F_ext (fullODERHSWithThrottle μ Tmax c u) W)
    (hmem : ∀ s ∈ Set.Icc ti tf, smoothFlow F_ext ti tf t₀ y₀ s ∈ W)
    (hc : c ≠ 0) :
    (matOfCLM (fderiv ℝ (fun y => smoothFlow F_ext ti tf t₀ y t) y₀)).det = 1 := by
  rw [det_stm_eq_exp_integral_trace hF hL ht₀ ht y₀]
  have hint : ∫ s in t₀..t,
      (matOfCLM (fderiv ℝ F_ext (smoothFlow F_ext ti tf t₀ y₀ s))).trace = 0 := by
    trans ∫ _ in t₀..t, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun s hs => ?_
      have hy_W := hmem s (Set.uIcc_subset_Icc ht₀ ht hs)
      have hev : F_ext =ᶠ[𝓝 (smoothFlow F_ext ti tf t₀ y₀ s)]
          fullODERHSWithThrottle μ Tmax c u :=
        Filter.eventually_of_mem (hW_open.mem_nhds hy_W) hEq
      rw [hev.fderiv_eq]; exact trace_fderiv_fullODERHSWithThrottle_eq_zero (hW_dom hy_W) hc
    · simp
  rw [hint, Real.exp_zero]

/-! ### Saltation Matrix, Switching-Time Sensitivity via IFT, and Multi-Jump STM -/

/-- Analytical time derivative $\dot{S}$ of the switching function, independent of the
throttling factor $u$. -/
def switchingDeriv (c : ℝ) (y : EuclideanSpace ℝ (Fin 14)) : ℝ :=
  (c / fullMassPart y) *
    inner ℝ (fullPosCostate y + coriolisJacᵀ.toEuclideanLin (fullVelCostate y))
      (‖fullVelCostate y‖⁻¹ • fullVelCostate y)

theorem switchingDeriv_def (c : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    switchingDeriv c y = (c / fullMassPart y) *
      inner ℝ (fullPosCostate y + coriolisJacᵀ.toEuclideanLin (fullVelCostate y))
        (‖fullVelCostate y‖⁻¹ • fullVelCostate y) := rfl

/-- Exact cancellation of $u$-dependent terms in
$\langle \nabla S(\mathbf{y}), \mathbf{f}(\mathbf{y}, u) \rangle = \dot{S}(\mathbf{y})$. -/
theorem inner_switchingGradVec_fullODERHSWithThrottle {μ Tmax c u : ℝ}
    {y : EuclideanSpace ℝ (Fin 14)} (hy : y ∈ cr3bpFullDomain μ) (hc : c ≠ 0) :
    inner ℝ (switchingGradVec c y) (fullODERHSWithThrottle μ Tmax c u y) = switchingDeriv c y := by
  have hm_ne : fullMassPart y ≠ 0 :=
    (mem_cr3bpStateDomain_iff.mp (mem_cr3bpFullDomain_iff.mp hy).1).2.ne'
  rw [switchingGradVec_def, fullODERHSWithThrottle_def, inner_packFullState, inner_packState_eq,
    inner_packState_eq]
  simp only [posPart_packState, velPart_packState, massPart_packState, inner_zero_left, zero_add,
    posPart_cr3bpCtrlDyn, velPart_cr3bpCtrlDyn, massPart_cr3bpCtrlDyn, posPart_costateRHS,
    velPart_costateRHS, massPart_costateRHS]
  have h1 : inner ℝ (-(c / fullMassPart y) • (‖fullVelCostate y‖⁻¹ • fullVelCostate y))
      (-posPart (costatePart y) - coriolisJacᵀ.toEuclideanLin (velPart (costatePart y))) =
      switchingDeriv c y := by
    rw [inner_smul_left, RCLike.conj_to_real, switchingDeriv_def]
    have hneg : -posPart (costatePart y) - coriolisJacᵀ.toEuclideanLin (velPart (costatePart y)) =
        -(fullPosCostate y + coriolisJacᵀ.toEuclideanLin (fullVelCostate y)) := by
      simp [fullPosCostate_def, fullVelCostate_def]; abel
    rw [hneg, inner_neg_right, real_inner_comm]; simp only [fullVelCostate_def]; ring
  rw [h1, ← fullVelCostate_def, inner_self_optThrustDir]
  simp only [fullMassPart_def, fullVelCostate_def] at hm_ne ⊢; field_simp [hc, hm_ne]; ring

/-- Time derivative of the switching function along any trajectory solving
`fullODERHSWithThrottle` inside `cr3bpFullDomain μ`. -/
theorem hasDerivAt_switchingFun_along_ode {μ Tmax c u t : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 14)}
    (hγ : HasDerivAt γ (fullODERHSWithThrottle μ Tmax c u (γ t)) t)
    (hdom : γ t ∈ cr3bpFullDomain μ) (hc : c ≠ 0) :
    HasDerivAt (fun s => switchingFun c (statePart (γ s)) (costatePart (γ s)))
      (switchingDeriv c (γ t)) t := by
  have hc' := (hasFDerivAt_switchingFun (c := c) hdom).comp_hasDerivAt t hγ
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply,
    inner_switchingGradVec_fullODERHSWithThrottle hdom hc] using hc'

/-- Rank-one saltation matrix $\boldsymbol{\Psi}(t_n)$ across a throttling jump from
$u^-$ to $u^+$ at a switching state $\mathbf{y}$. -/
def saltationMatrix (μ Tmax c uMinus uPlus : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    Matrix (Fin 14) (Fin 14) ℝ :=
  1 + Matrix.vecMulVec
    (⇑(fullODERHSWithThrottle μ Tmax c uPlus y - fullODERHSWithThrottle μ Tmax c uMinus y))
    (⇑((switchingDeriv c y)⁻¹ • switchingGradVec c y))

theorem saltationMatrix_def (μ Tmax c uMinus uPlus : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    saltationMatrix μ Tmax c uMinus uPlus y =
      1 + Matrix.vecMulVec
        (⇑(fullODERHSWithThrottle μ Tmax c uPlus y - fullODERHSWithThrottle μ Tmax c uMinus y))
        (⇑((switchingDeriv c y)⁻¹ • switchingGradVec c y)) := rfl

@[simp, grind =]
theorem saltationMatrix_apply (μ Tmax c uMinus uPlus : ℝ) (y : EuclideanSpace ℝ (Fin 14))
    (i j : Fin 14) :
    saltationMatrix μ Tmax c uMinus uPlus y i j =
      (1 : Matrix (Fin 14) (Fin 14) ℝ) i j +
        (fullODERHSWithThrottle μ Tmax c uPlus y - fullODERHSWithThrottle μ Tmax c uMinus y) i *
          ((switchingDeriv c y)⁻¹ * switchingGradVec c y j) := by
  rw [saltationMatrix_def, Matrix.add_apply, Matrix.vecMulVec_apply]
  change (1 : Matrix (Fin 14) (Fin 14) ℝ) i j +
    (fullODERHSWithThrottle μ Tmax c uPlus y - fullODERHSWithThrottle μ Tmax c uMinus y) i *
      ((switchingDeriv c y)⁻¹ * switchingGradVec c y j) = _
  rfl

@[simp] theorem saltationMatrix_self (μ Tmax c u : ℝ) (y : EuclideanSpace ℝ (Fin 14)) :
    saltationMatrix μ Tmax c u u y = 1 := by simp [saltationMatrix_def]

/-- The switching-surface normal $\nabla S$ is orthogonal to the vector field jump
$\mathbf{f}(u^+) - \mathbf{f}(u^-)$ on `cr3bpFullDomain μ`. -/
theorem inner_switchingGradVec_jump_eq_zero {μ Tmax c uMinus uPlus : ℝ}
    {y : EuclideanSpace ℝ (Fin 14)} (hy : y ∈ cr3bpFullDomain μ) (hc : c ≠ 0) :
    inner ℝ (switchingGradVec c y)
      (fullODERHSWithThrottle μ Tmax c uPlus y - fullODERHSWithThrottle μ Tmax c uMinus y) = 0 := by
  rw [inner_sub_right, inner_switchingGradVec_fullODERHSWithThrottle hy hc,
    inner_switchingGradVec_fullODERHSWithThrottle hy hc, sub_self]

private lemma saltationMatrix_eq_one_sub_vecMulVec (μ Tmax c uMinus uPlus : ℝ)
    (y : EuclideanSpace ℝ (Fin 14)) :
    saltationMatrix μ Tmax c uMinus uPlus y =
      1 - Matrix.vecMulVec
        (⇑(fullODERHSWithThrottle μ Tmax c uPlus y - fullODERHSWithThrottle μ Tmax c uMinus y))
        (-(⇑((switchingDeriv c y)⁻¹ • switchingGradVec c y))) := by
  ext i j; simp [saltationMatrix_apply, Matrix.vecMulVec_apply, sub_eq_add_neg]; ring

private lemma saltationMatrix_dot_jump {μ Tmax c uMinus uPlus : ℝ}
    {y : EuclideanSpace ℝ (Fin 14)} (hy : y ∈ cr3bpFullDomain μ) (hc : c ≠ 0) :
    (-(⇑((switchingDeriv c y)⁻¹ • switchingGradVec c y))) ⬝ᵥ
      (⇑(fullODERHSWithThrottle μ Tmax c uPlus y - fullODERHSWithThrottle μ Tmax c uMinus y)) =
      ((-1 : ℝˣ) : ℝ) + 1 := by
  have hinner : (⇑(switchingGradVec c y)) ⬝ᵥ
      (⇑(fullODERHSWithThrottle μ Tmax c uPlus y - fullODERHSWithThrottle μ Tmax c uMinus y)) =
        0 := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      inner_switchingGradVec_jump_eq_zero (Tmax := Tmax) (uMinus := uMinus) (uPlus := uPlus) hy hc
  have hsmul : (⇑((switchingDeriv c y)⁻¹ • switchingGradVec c y)) =
      (switchingDeriv c y)⁻¹ • (⇑(switchingGradVec c y)) := rfl
  rw [neg_dotProduct, hsmul, smul_dotProduct, hinner, smul_zero, neg_zero]; norm_num

/-- Unimodularity of the saltation matrix: $\det \boldsymbol{\Psi}(t_n) = 1$. -/
theorem det_saltationMatrix {μ Tmax c uMinus uPlus : ℝ}
    {y : EuclideanSpace ℝ (Fin 14)} (hy : y ∈ cr3bpFullDomain μ) (hc : c ≠ 0) :
    (saltationMatrix μ Tmax c uMinus uPlus y).det = 1 := by
  rw [saltationMatrix_eq_one_sub_vecMulVec, TauCeti.det_one_sub_vecMulVec,
    saltationMatrix_dot_jump hy hc]; norm_num

/-- Swapping $u^-$ and $u^+$ produces the exact two-sided inverse of `saltationMatrix`. -/
theorem saltationMatrix_mul_inv {μ Tmax c uMinus uPlus : ℝ}
    {y : EuclideanSpace ℝ (Fin 14)} (hy : y ∈ cr3bpFullDomain μ) (hc : c ≠ 0) :
    saltationMatrix μ Tmax c uMinus uPlus y * saltationMatrix μ Tmax c uPlus uMinus y = 1 := by
  rw [saltationMatrix_eq_one_sub_vecMulVec]
  have hinv1 : ((((-1 : ℝˣ)⁻¹ : ℝˣ) : ℝ)) = -1 := by norm_num
  have hswap : saltationMatrix μ Tmax c uPlus uMinus y =
      1 - Matrix.vecMulVec
        (⇑(fullODERHSWithThrottle μ Tmax c uPlus y - fullODERHSWithThrottle μ Tmax c uMinus y))
        ((((-1 : ℝˣ)⁻¹ : ℝˣ) : ℝ) •
          (-(⇑((switchingDeriv c y)⁻¹ • switchingGradVec c y)))) := by
    rw [hinv1]; ext i j
    simp only [saltationMatrix_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, Pi.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hswap]; exact TauCeti.one_sub_vecMulVec_mul_inv (-1 : ℝˣ) (saltationMatrix_dot_jump hy hc)

theorem isUnit_saltationMatrix {μ Tmax c uMinus uPlus : ℝ}
    {y : EuclideanSpace ℝ (Fin 14)} (hy : y ∈ cr3bpFullDomain μ) (hc : c ≠ 0) :
    IsUnit (saltationMatrix μ Tmax c uMinus uPlus y) :=
  ⟨⟨saltationMatrix μ Tmax c uMinus uPlus y, saltationMatrix μ Tmax c uPlus uMinus y,
    saltationMatrix_mul_inv hy hc, saltationMatrix_mul_inv hy hc⟩, rfl⟩

theorem inv_saltationMatrix {μ Tmax c uMinus uPlus : ℝ}
    {y : EuclideanSpace ℝ (Fin 14)} (hy : y ∈ cr3bpFullDomain μ) (hc : c ≠ 0) :
    (saltationMatrix μ Tmax c uMinus uPlus y)⁻¹ = saltationMatrix μ Tmax c uPlus uMinus y :=
  Matrix.inv_eq_right_inv (saltationMatrix_mul_inv hy hc)

private lemma hasFDerivAt_prod_of_inl_inr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → E} {x₀ : E} {t₀ : ℝ} {L₁ : E →L[ℝ] E} {v₂ : E}
    (hdiff : DifferentiableAt ℝ g (x₀, t₀))
    (h1 : (fderiv ℝ g (x₀, t₀)).comp (ContinuousLinearMap.inl ℝ E ℝ) = L₁)
    (h2 : (fderiv ℝ g (x₀, t₀)).comp (ContinuousLinearMap.inr ℝ E ℝ) =
      ContinuousLinearMap.toSpanSingleton ℝ v₂) :
    HasFDerivAt g (L₁.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ v₂).comp (ContinuousLinearMap.snd ℝ E ℝ))
      (x₀, t₀) := by
  convert hdiff.hasFDerivAt using 1
  apply ContinuousLinearMap.ext; rintro ⟨δx, δt⟩
  have hdecomp : (δx, δt) =
      ContinuousLinearMap.inl ℝ E ℝ δx + ContinuousLinearMap.inr ℝ E ℝ δt := by ext <;> simp
  conv_rhs => rw [hdecomp, map_add]
  have ha := congrArg (fun L : E →L[ℝ] E => L δx) h1
  have hb := congrArg (fun L : ℝ →L[ℝ] E => L δt) h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.toSpanSingleton_apply] at ha hb
  simp [← ha, ← hb]

private lemma contDiffAt_nonautFlow_joint
    {F : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {L ti tb ta t' : ℝ} {x₀ : EuclideanSpace ℝ (Fin 14)}
    (hF : ContDiff ℝ ∞ F) (hL : ∀ y, ‖fderiv ℝ F y‖ ≤ L)
    (hta : ta ∈ Set.Icc ti tb) (ht' : t' ∈ Set.Ioo ti tb) :
    ContDiffAt ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 14) × ℝ => ODE.nonautFlow (fun _ => F) ti tb ta p.1 p.2)
      (x₀, t') := by
  let E := EuclideanSpace ℝ (Fin 14)
  let φ : E → ℝ → E := fun x t => ODE.nonautFlow (fun _ => F) ti tb ta x t
  let z₀ : E := φ x₀ t'
  obtain ⟨W, F_loc, _, hKW, _, hF_loc, hF_loc_supp, hEq_loc, L_loc, hL_loc⟩ :=
    exists_contDiff_compactSupport_extension isOpen_univ (isCompact_closedBall z₀ 1)
      (Set.subset_univ _) hF.contDiffOn
  let δ : ℝ := min (t' - ti) (tb - t') / 2
  have hδ_pos : 0 < δ := by
    have h1 := sub_pos.mpr ht'.1; have h2 := sub_pos.mpr ht'.2; positivity
  have hδ_Ioo : Set.Icc (t' - δ) (t' + δ) ⊆ Set.Ioo ti tb := fun s hs => by
    have h1 : δ ≤ (t' - ti) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : δ ≤ (tb - t') / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 2)
    exact ⟨by linarith [hs.1, ht'.1], by linarith [hs.2, ht'.2]⟩
  let b : ContDiffBump (0 : ℝ) := ⟨δ, 2 * δ, hδ_pos, by linarith⟩
  let κ : ℝ → ℝ := fun α => α * b α
  have hκ_supp : HasCompactSupport κ := b.hasCompactSupport.mul_left
  let G_aug : E × ℝ → E × ℝ := fun p => (κ p.2 • F_loc p.1, 0)
  have hG_cd : ContDiff ℝ ∞ G_aug :=
    (((contDiff_id.mul b.contDiff).comp contDiff_snd).smul
      (hF_loc.comp contDiff_fst)).prodMk contDiff_const
  have hG_supp : HasCompactSupport G_aug :=
    HasCompactSupport.of_support_subset_isCompact (hF_loc_supp.isCompact.prod hκ_supp.isCompact)
      fun p hp => by
        by_contra hp_not; rw [Set.mem_prod, not_and_or] at hp_not; apply hp
        rcases hp_not with hp1 | hp2
        · simp [G_aug, image_eq_zero_of_notMem_tsupport hp1]
        · simp [G_aug, image_eq_zero_of_notMem_tsupport hp2]
  obtain ⟨L_aug, hL_aug⟩ :=
    (hG_supp.fderiv ℝ).exists_bound_of_continuous (hG_cd.continuous_fderiv (by simp))
  let ψ_aug : E × ℝ → E := fun p => (ODE.nonautFlow (fun _ => G_aug) 0 1 0 p 1).1
  have hψ_aug_cd : ContDiff ℝ ∞ ψ_aug :=
    contDiff_fst.comp (ODE.contDiff_infty_nonautFlow ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (fun _ _ => hG_cd) (fun k => ((hG_cd.continuous_iteratedFDeriv
        (hm := by simp)).comp continuous_snd).continuousOn) (fun _ _ p => hL_aug p))
  have hF_lip := lipschitz_of_fderiv_le hF hL
  have hF_cont : ContinuousOn (Function.uncurry fun _ : ℝ => F) (Set.Icc ti tb ×ˢ Set.univ) :=
    (hF.continuous.comp continuous_snd).continuousOn
  have hF_loc_lip := lipschitz_of_fderiv_le hF_loc hL_loc
  have hF_loc_cont :
      ContinuousOn (Function.uncurry fun _ : ℝ => F_loc) (Set.Icc ti tb ×ˢ Set.univ) :=
    (hF_loc.continuous.comp continuous_snd).continuousOn
  have hG_cont : ContinuousOn (Function.uncurry fun _ : ℝ => G_aug) (Set.Icc 0 1 ×ˢ Set.univ) :=
    (hG_cd.continuous.comp continuous_snd).continuousOn
  have hψ_aug_eq : ∀ z α, |α| ≤ δ →
      ψ_aug (z, α) = ODE.nonautFlow (fun _ => F_loc) ti tb t' z (t' + α) := fun z α hα => by
    let γ : ℝ → E := fun s => ODE.nonautFlow (fun _ => F_loc) ti tb t' z (t' + α * s)
    let w : ℝ → E × ℝ := fun s => (γ s, α)
    have ht'_Icc := Set.Ioo_subset_Icc_self ht'
    have hmap : ∀ s ∈ Set.Icc (0 : ℝ) 1, t' + α * s ∈ Set.Ioo ti tb := fun s hs => by
      rw [abs_le] at hα; exact hδ_Ioo ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hκ_eq : κ α = α := by
      have hm : α ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        simpa [b, Metric.mem_closedBall, dist_zero_right] using hα
      simp [κ, b.one_of_mem_closedBall hm]
    have hw_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w (G_aug (w s)) s := fun s hs => by
      have hlin : HasDerivAt (fun r : ℝ => t' + α * r) α s := by
        simpa using ((hasDerivAt_id s).const_mul α).const_add t'
      have hγ_d : HasDerivAt γ (α • F_loc (γ s)) s :=
        (ODE.hasDerivAt_nonautFlow ht'_Icc hF_loc_cont (fun _ _ => hF_loc_lip) z
          (hmap s (Set.Ioo_subset_Icc_self hs))).scomp s hlin
      exact (by simpa [hκ_eq] using hγ_d : HasDerivAt γ (κ α • F_loc (γ s)) s).prodMk
        (hasDerivAt_const s α)
    simpa [ψ_aug, w, γ] using (congrArg Prod.fst (ODE.eq_nonautFlow_of_hasDerivAt
      ⟨le_rfl, zero_le_one⟩ hG_cont (fun _ _ => lipschitz_of_fderiv_le hG_cd hL_aug)
      (((ODE.continuousOn_nonautFlow ht'_Icc hF_loc_cont (fun _ _ => hF_loc_lip) z).comp
        (by fun_prop) fun s hs => Set.Ioo_subset_Icc_self (hmap s hs)).prodMk continuousOn_const)
      (by simp [ODE.nonautFlow_init (fun _ => F_loc) ht'_Icc z])
      hw_deriv ⟨zero_le_one, le_rfl⟩)).symm
  obtain ⟨δ₁_raw, hδ₁_raw_pos, hδ₁_ball⟩ := Metric.continuousAt_iff.mp
    ((ODE.continuousOn_nonautFlow hta hF_cont (fun _ _ => hF_lip) x₀ t'
      (Set.Ioo_subset_Icc_self ht')).continuousAt (Icc_mem_nhds ht'.1 ht'.2)) (1 / 2) (by norm_num)
  let δ₁ : ℝ := min δ δ₁_raw
  let K_exp : ℝ := Real.exp (max L 0 * (tb - ti))
  let ε₁ : ℝ := 1 / (2 * K_exp)
  have hF_lip' : ∀ τ ∈ Set.Icc ti tb, ∀ x y, ‖F x - F y‖ ≤ max L 0 * ‖x - y‖ :=
    fun _ _ x y => (hF_lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have hev : (fun p : E × ℝ => φ p.1 p.2) =ᶠ[𝓝 (x₀, t')]
      fun p : E × ℝ => ψ_aug (φ p.1 t', p.2 - t') := by
    refine Filter.eventually_of_mem
      ((Metric.isOpen_ball (x := x₀) (ε := ε₁)).prod (Metric.isOpen_ball (x := t') (ε := δ₁))
        |>.mem_nhds ⟨Metric.mem_ball_self (by positivity),
          Metric.mem_ball_self (lt_min hδ_pos hδ₁_raw_pos)⟩) ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht_dist : |t - t'| < δ₁ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_le_δ : |t - t'| ≤ δ := ht_dist.le.trans (min_le_left _ _)
    have hsub_uIcc : Set.uIcc t' t ⊆ Set.Ioo ti tb := fun s hs => by
      have hs_abs : |s - t'| ≤ δ := by
        rw [Set.mem_uIcc] at hs; rw [abs_le] at ht_le_δ ⊢
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [abs_le] at hs_abs; exact hδ_Ioo ⟨by linarith [hs_abs.1], by linarith [hs_abs.2]⟩
    have hstay : ∀ s ∈ Set.uIcc t' t, φ x s ∈ W := fun s hs => by
      have hs_Icc := Set.Ioo_subset_Icc_self (hsub_uIcc hs)
      have hs_dist : |s - t'| < δ₁_raw := by
        have hs_le : |s - t'| ≤ |t - t'| := by
          rw [Set.mem_uIcc] at hs; rw [abs_le]
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            constructor <;> linarith [le_abs_self (t - t'), neg_le_abs (t - t')]
        exact hs_le.trans_lt (ht_dist.trans_le (min_le_right _ _))
      have h1 : dist (φ x₀ s) z₀ < 1 / 2 :=
        hδ₁_ball (by simpa [Metric.mem_ball, Real.dist_eq] using hs_dist)
      have hst : |s - ta| ≤ tb - ti := by
        rw [abs_le]; constructor <;> linarith [hs_Icc.1, hs_Icc.2, hta.1, hta.2]
      have h2 : dist (φ x s) (φ x₀ s) < 1 / 2 := by
        have hd := ODE.dist_nonautFlow_self_le hta hs_Icc hF_cont hF_lip' x x₀
        have hd2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hst (le_max_right L 0))) (dist_nonneg (x := x) (y := x₀))
        have hx_lt : dist x x₀ * K_exp < 1 / 2 := by
          have hK_ne : K_exp ≠ 0 := (Real.exp_pos _).ne'
          rw [Metric.mem_ball] at hx
          calc dist x x₀ * K_exp < ε₁ * K_exp := mul_lt_mul_of_pos_right hx (Real.exp_pos _)
            _ = 1 / 2 := by simp [ε₁]; field_simp [hK_ne]
        exact hd.trans_lt (hd2.trans_lt hx_lt)
      exact hKW (Metric.mem_closedBall.mpr ((dist_triangle _ (φ x₀ s) _).trans (by linarith)))
    have hsub_Icc : Set.Icc (min t' t) (max t' t) ⊆ Set.Icc ti tb :=
      fun s hs => Set.Ioo_subset_Icc_self (hsub_uIcc (by simpa [Set.uIcc] using hs))
    have hloc_eq := ODE.eq_nonautFlow_of_hasDerivAt
      (a := min t' t) (b := max t' t) (t₀ := t') ⟨min_le_left _ _, le_max_left _ _⟩
      (hF_loc_cont.mono (Set.prod_mono_left hsub_Icc)) (fun _ _ => hF_loc_lip)
      ((ODE.continuousOn_nonautFlow hta hF_cont (fun _ _ => hF_lip) x).mono hsub_Icc) rfl
      (fun s hs => by
        have hs_u : s ∈ Set.uIcc t' t := by simpa [Set.uIcc] using Set.Ioo_subset_Icc_self hs
        have hd := ODE.hasDerivAt_nonautFlow hta hF_cont (fun _ _ => hF_lip) x (hsub_uIcc hs_u)
        rwa [← hEq_loc (hstay s hs_u)] at hd) ⟨min_le_right _ _, le_max_right _ _⟩
    have hglob_eq := ODE.nonautFlowGlobal_eq_nonautFlow (F := fun _ => F_loc)
      (a := ti) (b := tb) (t₀ := t') (t := t) (Set.Ioo_subset_Icc_self ht')
      (Set.Ioo_subset_Icc_self (hsub_uIcc Set.right_mem_uIcc)) hF_loc_cont
      (fun _ _ => hF_loc_lip) (φ x t')
    change φ x t = ψ_aug (φ x t', t - t')
    rw [hψ_aug_eq (φ x t') (t - t') ht_le_δ, add_sub_cancel, ← hglob_eq, ODE.nonautFlowGlobal_def]
    exact hloc_eq
  exact (hψ_aug_cd.contDiffAt.comp (x₀, t') (((contDiff_smoothFlow hF hL hta
    (Set.Ioo_subset_Icc_self ht')).comp contDiff_fst).contDiffAt.prodMk
      (contDiffAt_snd.sub contDiffAt_const))).congr_of_eventuallyEq hev

private lemma hasFDerivAt_nonautFlow_joint
    {F : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {L ti tb ta t' : ℝ} {x₀ : EuclideanSpace ℝ (Fin 14)}
    (hF : ContDiff ℝ ∞ F) (hL : ∀ y, ‖fderiv ℝ F y‖ ≤ L)
    (hta : ta ∈ Set.Icc ti tb) (ht' : t' ∈ Set.Ioo ti tb) :
    let E := EuclideanSpace ℝ (Fin 14)
    let φ : E → ℝ → E := fun x t => ODE.nonautFlow (fun _ => F) ti tb ta x t
    HasFDerivAt (fun p : E × ℝ => φ p.1 p.2)
      ((fderiv ℝ (fun y => φ y t') x₀).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.toSpanSingleton ℝ (F (φ x₀ t'))).comp
          (ContinuousLinearMap.snd ℝ E ℝ)) (x₀, t') := by
  let E := EuclideanSpace ℝ (Fin 14)
  let φ : E → ℝ → E := fun x t => ODE.nonautFlow (fun _ => F) ti tb ta x t
  have hdiff : DifferentiableAt ℝ (fun p : E × ℝ => φ p.1 p.2) (x₀, t') :=
    (contDiffAt_nonautFlow_joint hF hL hta ht').differentiableAt (by simp)
  have hF_lip := lipschitz_of_fderiv_le hF hL
  have hF_cont : ContinuousOn (Function.uncurry fun _ : ℝ => F) (Set.Icc ti tb ×ˢ Set.univ) :=
    (hF.continuous.comp continuous_snd).continuousOn
  have hx_part : HasFDerivAt ((fun p : E × ℝ => φ p.1 p.2) ∘ fun x => (x, t'))
      (fderiv ℝ (fun y => φ y t') x₀) x₀ :=
    ((contDiff_smoothFlow hF hL hta (Set.Ioo_subset_Icc_self ht')).differentiable
      (by simp) x₀).hasFDerivAt
  have ht_part : HasDerivAt ((fun p : E × ℝ => φ p.1 p.2) ∘ fun t => (x₀, t))
      (F (φ x₀ t')) t' := ODE.hasDerivAt_nonautFlow hta hF_cont (fun _ _ => hF_lip) x₀ ht'
  exact hasFDerivAt_prod_of_inl_inr hdiff
    ((hdiff.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_left x₀ t')).unique hx_part)
    ((hdiff.hasFDerivAt.comp t' (hasFDerivAt_prodMk_right x₀ t')).unique ht_part.hasFDerivAt)

private lemma hasFDerivAt_nonautFlow_initTime_joint
    {F : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {L ti tb t_n : ℝ} {y_n : EuclideanSpace ℝ (Fin 14)}
    (hF : ContDiff ℝ ∞ F) (hL : ∀ y, ‖fderiv ℝ F y‖ ≤ L) (htn : t_n ∈ Set.Ioo ti tb) :
    let E := EuclideanSpace ℝ (Fin 14)
    let ψ : E → ℝ → E := fun z τ => ODE.nonautFlow (fun _ => F) ti tb τ z tb
    HasFDerivAt (fun p : E × ℝ => ψ p.1 p.2)
      ((fderiv ℝ (fun z => ψ z t_n) y_n).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.toSpanSingleton ℝ
          (fderiv ℝ (fun z => ψ z t_n) y_n (-F y_n))).comp
            (ContinuousLinearMap.snd ℝ E ℝ)) (y_n, t_n) := by
  let E := EuclideanSpace ℝ (Fin 14)
  let ψ : E → ℝ → E := fun z τ => ODE.nonautFlow (fun _ => F) ti tb τ z tb
  let g : E → E := fun z => ψ z t_n
  have htn_Icc := Set.Ioo_subset_Icc_self htn
  have htb_Icc : tb ∈ Set.Icc ti tb := ⟨htn_Icc.1.trans htn_Icc.2, le_rfl⟩
  have htitb : 0 ≤ tb - ti := sub_nonneg.mpr (htn_Icc.1.trans htn_Icc.2)
  have hF_lip := lipschitz_of_fderiv_le hF hL
  have hF_cont : ContinuousOn (Function.uncurry fun _ : ℝ => F) (Set.Icc ti tb ×ˢ Set.univ) :=
    (hF.continuous.comp continuous_snd).continuousOn
  have hF_cont0 :
      ContinuousOn (Function.uncurry fun _ : ℝ => F) (Set.Icc 0 (tb - ti) ×ˢ Set.univ) :=
    (hF.continuous.comp continuous_snd).continuousOn
  have hev_eq : (fun p : E × ℝ => ψ p.1 p.2) =ᶠ[𝓝 (y_n, t_n)]
      fun p : E × ℝ => ODE.nonautFlow (fun _ => F) 0 (tb - ti) 0 p.1 (tb - p.2) := by
    refine Filter.eventually_of_mem
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ _, htn⟩) ?_
    rintro ⟨z, τ⟩ ⟨_, hτ⟩
    have hτ_Icc := Set.Ioo_subset_Icc_self hτ
    let γ : ℝ → E := fun s => ODE.nonautFlow (fun _ => F) 0 (tb - ti) 0 z (s - τ)
    have hsub0 : (fun s => s - τ) '' Set.Icc τ tb ⊆ Set.Icc 0 (tb - ti) := by
      rintro u ⟨s, hs, rfl⟩; exact ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, hτ_Icc.1]⟩
    have hγ_deriv : ∀ s ∈ Set.Ioo τ tb, HasDerivAt γ (F (γ s)) s := fun s hs => by
      have hs0 : s - τ ∈ Set.Ioo 0 (tb - ti) := ⟨sub_pos.mpr hs.1, by linarith [hs.2, hτ.1]⟩
      have hlin : HasDerivAt (fun r : ℝ => r - τ) 1 s := by
        simpa using (hasDerivAt_id s).sub_const τ
      convert (ODE.hasDerivAt_nonautFlow ⟨le_rfl, htitb⟩ hF_cont0
        (fun _ _ => hF_lip) z hs0).scomp s hlin using 1
      · rfl
      · exact (one_smul ℝ _).symm
    have hloc := ODE.eq_nonautFlow_of_hasDerivAt (a := τ) (b := tb) (t₀ := τ)
      ⟨le_rfl, hτ.2.le⟩ (hF_cont.mono (Set.prod_mono_left fun s hs => ⟨hτ_Icc.1.trans hs.1, hs.2⟩))
      (fun _ _ => hF_lip)
      ((ODE.continuousOn_nonautFlow ⟨le_rfl, htitb⟩ hF_cont0 (fun _ _ => hF_lip) z).comp
        (continuous_id.sub continuous_const).continuousOn fun s hs => hsub0 ⟨s, hs, rfl⟩)
      (by simpa [γ] using ODE.nonautFlow_init (fun _ => F) ⟨le_rfl, htitb⟩ z)
      hγ_deriv ⟨hτ.2.le, le_rfl⟩
    have hglob := ODE.nonautFlowGlobal_eq_nonautFlow (F := fun _ => F)
      (a := ti) (b := tb) (t₀ := τ) (t := tb) hτ_Icc htb_Icc hF_cont (fun _ _ => hF_lip) z
    dsimp only [ψ]
    rw [← hglob, ODE.nonautFlowGlobal_def, min_eq_left hτ.2.le, max_eq_right hτ.2.le]
    exact hloc.symm
  have hdiff : DifferentiableAt ℝ (fun p : E × ℝ => ψ p.1 p.2) (y_n, t_n) :=
    (((contDiffAt_nonautFlow_joint hF hL ⟨le_rfl, htitb⟩
      ⟨sub_pos.mpr htn.2, by linarith [htn.1]⟩ (x₀ := y_n)).comp (y_n, t_n)
      (contDiffAt_fst.prodMk (contDiffAt_const.sub contDiffAt_snd))).congr_of_eventuallyEq
      hev_eq).differentiableAt (by simp)
  have hg_cd : ContDiff ℝ ∞ g := contDiff_smoothFlow hF hL htn_Icc htb_Icc
  have hx_part : HasFDerivAt ((fun p : E × ℝ => ψ p.1 p.2) ∘ fun z => (z, t_n))
      (fderiv ℝ g y_n) y_n := (hg_cd.differentiable (by simp) y_n).hasFDerivAt
  have ht_part : HasDerivAt ((fun p : E × ℝ => ψ p.1 p.2) ∘ fun τ => (y_n, τ))
      (fderiv ℝ g y_n (-F y_n)) t_n :=
    (ODE.hasDerivWithinAt_nonautFlow_initTime htn_Icc htb_Icc hF_cont (fun _ _ => hF_lip)
      (hg_cd.differentiable (by simp) y_n)).hasDerivAt (Icc_mem_nhds htn.1 htn.2)
  exact hasFDerivAt_prod_of_inl_inr hdiff
    ((hdiff.hasFDerivAt.comp y_n (hasFDerivAt_prodMk_left y_n t_n)).unique hx_part)
    ((hdiff.hasFDerivAt.comp t_n (hasFDerivAt_prodMk_right y_n t_n)).unique ht_part.hasFDerivAt)

/-- **Implicit-function and backward-Kolmogorov derivation of the saltation matrix**:
switching across $S(\mathbf{y}(t_n)) = 0$ with $\dot{S}(\mathbf{y}(t_n)) \ne 0$ yields a local
$C^\infty$ switching-time map $\tau$ and switched flow whose STM equals
$\boldsymbol{\Phi}_+ \boldsymbol{\Psi}(t_n) \boldsymbol{\Phi}_-$. -/
theorem hasFDerivAt_switchedFlow_eq_saltation
    {F_minus F_plus : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {L_minus L_plus μ Tmax c uMinus uPlus ti tb ta t_n : ℝ}
    {y_a : EuclideanSpace ℝ (Fin 14)}
    (hF_minus : ContDiff ℝ ∞ F_minus) (hL_minus : ∀ y, ‖fderiv ℝ F_minus y‖ ≤ L_minus)
    (hF_plus : ContDiff ℝ ∞ F_plus) (hL_plus : ∀ y, ‖fderiv ℝ F_plus y‖ ≤ L_plus)
    (hta : ta ∈ Set.Icc ti tb) (htn : t_n ∈ Set.Ioo ti tb)
    (hy_n_dom : ODE.nonautFlow (fun _ => F_minus) ti tb ta y_a t_n ∈ cr3bpFullDomain μ)
    (hc : c ≠ 0)
    (hS_zero : switchingFun c
      (statePart (ODE.nonautFlow (fun _ => F_minus) ti tb ta y_a t_n))
      (costatePart (ODE.nonautFlow (fun _ => F_minus) ti tb ta y_a t_n)) = 0)
    (hS_dot : switchingDeriv c (ODE.nonautFlow (fun _ => F_minus) ti tb ta y_a t_n) ≠ 0)
    (hF_minus_eq : F_minus =ᶠ[𝓝 (ODE.nonautFlow (fun _ => F_minus) ti tb ta y_a t_n)]
      fullODERHSWithThrottle μ Tmax c uMinus)
    (hF_plus_eq : F_plus =ᶠ[𝓝 (ODE.nonautFlow (fun _ => F_minus) ti tb ta y_a t_n)]
      fullODERHSWithThrottle μ Tmax c uPlus) :
    let y_n := ODE.nonautFlow (fun _ => F_minus) ti tb ta y_a t_n
    ∃ (U : Set (EuclideanSpace ℝ (Fin 14))) (τ : EuclideanSpace ℝ (Fin 14) → ℝ),
      IsOpen U ∧ y_a ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧ τ y_a = t_n ∧
      (∀ y ∈ U, τ y ∈ Set.Ioo ti tb) ∧
      (∀ y ∈ U, switchingFun c
        (statePart (ODE.nonautFlow (fun _ => F_minus) ti tb ta y (τ y)))
        (costatePart (ODE.nonautFlow (fun _ => F_minus) ti tb ta y (τ y))) = 0) ∧
      matOfCLM (fderiv ℝ (fun y => ODE.nonautFlow (fun _ => F_plus) ti tb (τ y)
        (ODE.nonautFlow (fun _ => F_minus) ti tb ta y (τ y)) tb) y_a) =
          matOfCLM (fderiv ℝ (fun z => ODE.nonautFlow (fun _ => F_plus) ti tb t_n z tb) y_n) *
            saltationMatrix μ Tmax c uMinus uPlus y_n *
            matOfCLM (fderiv ℝ
              (fun y => ODE.nonautFlow (fun _ => F_minus) ti tb ta y t_n) y_a) := by
  let E := EuclideanSpace ℝ (Fin 14)
  let φ_minus : E × ℝ → E := fun p => ODE.nonautFlow (fun _ => F_minus) ti tb ta p.1 p.2
  let y_n : E := φ_minus (y_a, t_n)
  let S_fn : E → ℝ := fun z => switchingFun c (statePart z) (costatePart z)
  let g_S : E × ℝ → ℝ := fun p => S_fn (φ_minus p)
  have hφ_cd_at : ∀ p ∈ Set.univ ×ˢ Set.Ioo ti tb, ContDiffAt ℝ ∞ φ_minus p := fun p hp =>
    contDiffAt_nonautFlow_joint hF_minus hL_minus hta hp.2
  let D_dom : Set (E × ℝ) := (Set.univ ×ˢ Set.Ioo ti tb) ∩ φ_minus ⁻¹' cr3bpFullDomain μ
  have hD_open : IsOpen D_dom := by
    rw [isOpen_iff_mem_nhds]; intro p hp
    exact Filter.inter_mem ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp.1)
      ((hφ_cd_at p hp.1).continuousAt.preimage_mem_nhds
        ((isOpen_cr3bpFullDomain μ).mem_nhds hp.2))
  have hp_mem : (y_a, t_n) ∈ D_dom := ⟨⟨Set.mem_univ _, htn⟩, hy_n_dom⟩
  have hg_S_cd : ContDiffOn ℝ ∞ g_S D_dom := fun p hp =>
    (((contDiffOn_switchingFun μ c).contDiffAt
      ((isOpen_cr3bpFullDomain μ).mem_nhds hp.2)).comp p (hφ_cd_at p hp.1)).contDiffWithinAt
  let Φ_m_lin : E →L[ℝ] E :=
    fderiv ℝ (fun y => ODE.nonautFlow (fun _ => F_minus) ti tb ta y t_n) y_a
  let f_minus : E := fullODERHSWithThrottle μ Tmax c uMinus y_n
  let dφ_minus : E × ℝ →L[ℝ] E :=
    Φ_m_lin.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ f_minus).comp (ContinuousLinearMap.snd ℝ E ℝ)
  have hφ_fderiv : HasFDerivAt φ_minus dφ_minus (y_a, t_n) := by
    have h := hasFDerivAt_nonautFlow_joint hF_minus hL_minus hta htn (x₀ := y_a)
    change HasFDerivAt φ_minus (Φ_m_lin.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ (F_minus y_n)).comp
        (ContinuousLinearMap.snd ℝ E ℝ)) (y_a, t_n) at h
    rwa [hF_minus_eq.self_of_nhds] at h
  let dg_S : E × ℝ →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E (switchingGradVec c y_n)).comp dφ_minus
  have hg_S_fderiv_eq : fderiv ℝ g_S (y_a, t_n) = dg_S :=
    ((hasFDerivAt_switchingFun (c := c) hy_n_dom).comp (y_a, t_n) hφ_fderiv :
      HasFDerivAt (S_fn ∘ φ_minus) dg_S (y_a, t_n)).fderiv
  let g_inv : ℝ →L[ℝ] ℝ := (switchingDeriv c y_n)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have h_inr_apply : ∀ δt : ℝ,
      (fderiv ℝ g_S (y_a, t_n) ∘L ContinuousLinearMap.inr ℝ E ℝ) δt = switchingDeriv c y_n * δt :=
    fun δt => by
      rw [hg_S_fderiv_eq]
      simp only [dg_S, dφ_minus, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.toSpanSingleton_apply, map_zero, zero_add,
        InnerProductSpace.toDual_apply_apply, inner_smul_right]
      rw [show f_minus = fullODERHSWithThrottle μ Tmax c uMinus y_n from rfl,
        inner_switchingGradVec_fullODERHSWithThrottle hy_n_dom hc]; ring
  have hfg : (fderiv ℝ g_S (y_a, t_n) ∘L ContinuousLinearMap.inr ℝ E ℝ) ∘L g_inv =
      ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, h_inr_apply, g_inv, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]; rw [mul_inv_cancel_left₀ hS_dot]
  have hgf : g_inv ∘L (fderiv ℝ g_S (y_a, t_n) ∘L ContinuousLinearMap.inr ℝ E ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, h_inr_apply, g_inv, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]; rw [mul_left_comm, mul_inv_cancel_left₀ hS_dot]
  have hi : (fderiv ℝ g_S (y_a, t_n) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hfg hgf
  have hinv_eq : (fderiv ℝ g_S (y_a, t_n) ∘L ContinuousLinearMap.inr ℝ E ℝ).inverse = g_inv :=
    ContinuousLinearMap.inverse_eq hfg hgf
  have hn_ne : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨U₀, hU₀_open, hy_a_U₀, hτ_U₀⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hg_S_cd hD_open hp_mem hn_ne hi
  let hg_at := hg_S_cd.contDiffAt (hD_open.mem_nhds hp_mem)
  let τ : E → ℝ := hg_at.implicitFunction hn_ne hi
  have hτ_self : τ y_a = t_n := hg_at.implicitFunction_apply_self hn_ne hi
  have hτ_ev_eq : ∀ᶠ y in 𝓝 y_a, S_fn (φ_minus (y, τ y)) = 0 := by
    filter_upwards [hg_at.eventually_apply_implicitFunction hn_ne hi] with y hy
    change g_S (y, τ y) = g_S (y_a, t_n) at hy; simpa [g_S, S_fn, φ_minus, hS_zero] using hy
  have hτ_mem_Ioo : τ y_a ∈ Set.Ioo ti tb := by rw [hτ_self]; exact htn
  have hτ_ev_Ioo : ∀ᶠ y in 𝓝 y_a, τ y ∈ Set.Ioo ti tb :=
    (hτ_U₀.continuousOn.continuousAt (hU₀_open.mem_nhds hy_a_U₀)).eventually
      (isOpen_Ioo.mem_nhds hτ_mem_Ioo)
  obtain ⟨U, hU_sub, hU_open, hy_a_U⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hU₀_open.mem_nhds hy_a_U₀) (hτ_ev_eq.and hτ_ev_Ioo))
  let dτ : E →L[ℝ] ℝ := -(fderiv ℝ g_S (y_a, t_n) ∘L ContinuousLinearMap.inr ℝ E ℝ).inverse ∘L
    (fderiv ℝ g_S (y_a, t_n) ∘L ContinuousLinearMap.inl ℝ E ℝ)
  have hτ_fderiv : HasFDerivAt τ dτ y_a :=
    (hg_at.hasStrictFDerivAt_implicitFunction hn_ne hi).hasFDerivAt
  have hdτ_apply : ∀ δy : E,
      dτ δy = -((switchingDeriv c y_n)⁻¹ * inner ℝ (switchingGradVec c y_n) (Φ_m_lin δy)) :=
    fun δy => by
      change -((fderiv ℝ g_S (y_a, t_n) ∘L ContinuousLinearMap.inr ℝ E ℝ).inverse
        (fderiv ℝ g_S (y_a, t_n) (δy, 0))) = _
      rw [hinv_eq, hg_S_fderiv_eq]
      simp [g_inv, dg_S, dφ_minus, InnerProductSpace.toDual_apply_apply]
  let dz : E →L[ℝ] E := Φ_m_lin + ContinuousLinearMap.smulRight dτ f_minus
  have hz_fderiv : HasFDerivAt (fun y => φ_minus (y, τ y)) dz y_a := by
    have hφ' : HasFDerivAt φ_minus dφ_minus (y_a, τ y_a) := by simpa [hτ_self] using hφ_fderiv
    refine (hφ'.comp y_a ((hasFDerivAt_id y_a).prodMk hτ_fderiv) :
      HasFDerivAt (φ_minus ∘ fun y => (y, τ y)) _ y_a).congr_fderiv ?_
    ext δy i; simp [dz, dφ_minus]
  let ψ_plus : E × ℝ → E := fun p => ODE.nonautFlow (fun _ => F_plus) ti tb p.2 p.1 tb
  let Φ_p_lin : E →L[ℝ] E :=
    fderiv ℝ (fun z => ODE.nonautFlow (fun _ => F_plus) ti tb t_n z tb) y_n
  let f_plus : E := fullODERHSWithThrottle μ Tmax c uPlus y_n
  let dψ_plus : E × ℝ →L[ℝ] E := Φ_p_lin.comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.toSpanSingleton ℝ (Φ_p_lin (-f_plus))).comp (ContinuousLinearMap.snd ℝ E ℝ)
  have hψ_fderiv : HasFDerivAt ψ_plus dψ_plus (y_n, t_n) := by
    have h := hasFDerivAt_nonautFlow_initTime_joint hF_plus hL_plus htn (y_n := y_n)
    change HasFDerivAt ψ_plus (Φ_p_lin.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ (Φ_p_lin (-F_plus y_n))).comp
        (ContinuousLinearMap.snd ℝ E ℝ)) (y_n, t_n) at h
    rwa [hF_plus_eq.self_of_nhds] at h
  have hfull_fderiv : HasFDerivAt (fun y => ψ_plus (φ_minus (y, τ y), τ y))
      (dψ_plus.comp (dz.prod dτ)) y_a := by
    change HasFDerivAt (ψ_plus ∘ fun y => (φ_minus (y, τ y), τ y)) _ y_a
    exact (by simpa [hτ_self, y_n] using hψ_fderiv : HasFDerivAt ψ_plus dψ_plus
      (φ_minus (y_a, τ y_a), τ y_a)).comp y_a (hz_fderiv.prodMk hτ_fderiv)
  have hcomp_lin : dψ_plus.comp (dz.prod dτ) = Φ_p_lin.comp
      ((saltationMatrix μ Tmax c uMinus uPlus y_n).toEuclideanLin.toContinuousLinearMap.comp
        Φ_m_lin) := by
    ext δy i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, dψ_plus, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply]
    have hinside : dz δy + dτ δy • (-f_plus) =
        (saltationMatrix μ Tmax c uMinus uPlus y_n).toEuclideanLin (Φ_m_lin δy) := by
      ext j
      have hdot : (∑ k : Fin 14, (1 : Matrix (Fin 14) (Fin 14) ℝ) j k * Φ_m_lin δy k) =
          Φ_m_lin δy j := by simp [Matrix.one_apply]
      have hinner_eq : inner ℝ (switchingGradVec c y_n) (Φ_m_lin δy) =
          ∑ k : Fin 14, switchingGradVec c y_n k * Φ_m_lin δy k := by
        simp [PiLp.inner_apply, mul_comm]
      simp only [dz, add_apply, ContinuousLinearMap.smulRight_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, saltationMatrix_apply, hdτ_apply, hinner_eq, add_mul,
        Finset.sum_add_distrib, hdot, mul_assoc, ← Finset.mul_sum, PiLp.sub_apply]
      change (Φ_m_lin δy) j + -((switchingDeriv c y_n)⁻¹ *
          ∑ k : Fin 14, (switchingGradVec c y_n) k * (Φ_m_lin δy) k) * f_minus j +
        -((switchingDeriv c y_n)⁻¹ *
          ∑ k : Fin 14, (switchingGradVec c y_n) k * (Φ_m_lin δy) k) * (-f_plus j) =
        (Φ_m_lin δy) j + (f_plus j - f_minus j) * ((switchingDeriv c y_n)⁻¹ *
          ∑ k : Fin 14, (switchingGradVec c y_n) k * (Φ_m_lin δy) k)
      ring
    rw [← map_smul, ← map_add, hinside]; rfl
  refine ⟨U, τ, hU_open, hy_a_U, hτ_U₀.mono (hU_sub.trans Set.inter_subset_left), hτ_self,
    fun y hy => (hU_sub hy).2.2, fun y hy => (hU_sub hy).2.1, ?_⟩
  rw [hfull_fderiv.fderiv, hcomp_lin, matOfCLM_comp, matOfCLM_comp, matOfCLM_toEuclideanLin,
    ← Matrix.mul_assoc]

/-! ### Multi-Jump State Transition Matrix Product -/

/-- Interleaved multi-jump state transition matrix product
$\boldsymbol{\Phi}(t_f, t_i) = \boldsymbol{\Phi}_M \boldsymbol{\Psi}_M \cdots
\boldsymbol{\Psi}_1 \boldsymbol{\Phi}_0$ for chronological segment STMs `segs` and saltation
matrices `jumps`. -/
def multiJumpSTM : List (Matrix (Fin 14) (Fin 14) ℝ) → List (Matrix (Fin 14) (Fin 14) ℝ) →
    Matrix (Fin 14) (Fin 14) ℝ
  | [], _ => 1
  | [Φ], _ => Φ
  | Φ₁ :: Φ₂ :: segs, [] => multiJumpSTM (Φ₂ :: segs) [] * Φ₁
  | Φ₁ :: Φ₂ :: segs, Ψ :: jumps => multiJumpSTM (Φ₂ :: segs) jumps * Ψ * Φ₁

@[simp] theorem multiJumpSTM_nil (jumps : List (Matrix (Fin 14) (Fin 14) ℝ)) :
    multiJumpSTM [] jumps = 1 := rfl
@[simp] theorem multiJumpSTM_singleton (Φ : Matrix (Fin 14) (Fin 14) ℝ)
    (jumps : List (Matrix (Fin 14) (Fin 14) ℝ)) : multiJumpSTM [Φ] jumps = Φ := rfl
@[simp] theorem multiJumpSTM_cons_nil (Φ₁ Φ₂ : Matrix (Fin 14) (Fin 14) ℝ)
    (segs : List (Matrix (Fin 14) (Fin 14) ℝ)) :
    multiJumpSTM (Φ₁ :: Φ₂ :: segs) [] = multiJumpSTM (Φ₂ :: segs) [] * Φ₁ := rfl
@[simp] theorem multiJumpSTM_cons_cons (Φ₁ Φ₂ : Matrix (Fin 14) (Fin 14) ℝ)
    (segs : List (Matrix (Fin 14) (Fin 14) ℝ)) (Ψ : Matrix (Fin 14) (Fin 14) ℝ)
    (jumps : List (Matrix (Fin 14) (Fin 14) ℝ)) :
    multiJumpSTM (Φ₁ :: Φ₂ :: segs) (Ψ :: jumps) = multiJumpSTM (Φ₂ :: segs) jumps * Ψ * Φ₁ := rfl
theorem multiJumpSTM_two (Φ₀ Φ₁ Ψ₁ : Matrix (Fin 14) (Fin 14) ℝ) :
    multiJumpSTM [Φ₀, Φ₁] [Ψ₁] = Φ₁ * Ψ₁ * Φ₀ := rfl
theorem multiJumpSTM_three (Φ₀ Φ₁ Φ₂ Ψ₁ Ψ₂ : Matrix (Fin 14) (Fin 14) ℝ) :
    multiJumpSTM [Φ₀, Φ₁, Φ₂] [Ψ₁, Ψ₂] = Φ₂ * Ψ₂ * Φ₁ * Ψ₁ * Φ₀ := by simp [Matrix.mul_assoc]

/-- Determinant preservation ($\det = 1$) across any multi-jump STM product when all segment
STMs and jump saltation matrices have unit determinant. -/
theorem det_multiJumpSTM_eq_one : ∀ (segs jumps : List (Matrix (Fin 14) (Fin 14) ℝ)),
    (∀ Φ ∈ segs, Φ.det = 1) → (∀ Ψ ∈ jumps, Ψ.det = 1) → (multiJumpSTM segs jumps).det = 1
  | [], _, _, _ => by simp
  | [Φ], _, hsegs, _ => hsegs Φ (by simp)
  | Φ₁ :: Φ₂ :: segs, [], hsegs, hjumps => by
      simp [Matrix.det_mul, det_multiJumpSTM_eq_one (Φ₂ :: segs) []
        (fun Φ hΦ => hsegs Φ (by simp [hΦ])) hjumps, hsegs Φ₁ (by simp)]
  | Φ₁ :: Φ₂ :: segs, Ψ :: jumps, hsegs, hjumps => by
      simp [Matrix.det_mul, det_multiJumpSTM_eq_one (Φ₂ :: segs) jumps
        (fun Φ hΦ => hsegs Φ (by simp [hΦ])) (fun M hM => hjumps M (by simp [hM])),
        hjumps Ψ (by simp), hsegs Φ₁ (by simp)]

theorem isUnit_multiJumpSTM {segs jumps : List (Matrix (Fin 14) (Fin 14) ℝ)}
    (hsegs : ∀ Φ ∈ segs, Φ.det = 1) (hjumps : ∀ Ψ ∈ jumps, Ψ.det = 1) :
    IsUnit (multiJumpSTM segs jumps) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_multiJumpSTM_eq_one segs jumps hsegs hjumps]
  exact isUnit_one

/-! ### Non-Vacuity Earth–Moon Witness -/

/-- Explicit Earth–Moon state-costate witness lying on the $S = 0$ switching surface for
$c = 30$, with regular primary distance, unit mass, and transverse switching derivative
$\dot{S} = 30 \ne 0$. -/
def sampleSwitchState : EuclideanSpace ℝ (Fin 14) :=
  packFullState (packState sampleRegularPos (vec3 0 (1 / 2) 0) 1)
    (packState (vec3 1 0 0) (vec3 (1 / 60) 0 0) (1 / 2))

theorem sampleSwitchState_def :
    sampleSwitchState = packFullState (packState sampleRegularPos (vec3 0 (1 / 2) 0) 1)
      (packState (vec3 1 0 0) (vec3 (1 / 60) 0 0) (1 / 2)) := rfl
theorem sampleSwitchState_mem_cr3bpFullDomain :
    sampleSwitchState ∈ cr3bpFullDomain earthMoonMu := by
  rw [mem_cr3bpFullDomain_iff, mem_cr3bpStateDomain_iff, sampleSwitchState_def]
  simp only [statePart_packFullState, posPart_packState, massPart_packState,
    fullVelCostate_packFullState, velPart_packState]
  refine ⟨⟨sampleRegularPos_mem_cr3bpPosDomain, zero_lt_one⟩, fun h => ?_⟩
  have h0 := congrArg (fun v => v 0) h; simp at h0
private lemma norm_sampleVelCostate : ‖vec3 (1 / 60 : ℝ) 0 0‖ = 1 / 60 := by
  rw [norm_vec3, show (1 / 60 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 / 60 : ℝ) ^ 2 by ring,
    Real.sqrt_sq (by norm_num)]
theorem switchingFun_sampleSwitchState :
    switchingFun 30 (statePart sampleSwitchState) (costatePart sampleSwitchState) = 0 := by
  rw [switchingFun_def, sampleSwitchState_def, statePart_packFullState, costatePart_packFullState,
    massPart_packState, velPart_packState, norm_sampleVelCostate]; norm_num
theorem switchingDeriv_sampleSwitchState : switchingDeriv 30 sampleSwitchState = 30 := by
  rw [switchingDeriv_def, sampleSwitchState_def, fullMassPart_packFullState,
    fullPosCostate_packFullState, fullVelCostate_packFullState, massPart_packState,
    posPart_packState, velPart_packState, norm_sampleVelCostate]
  have hcor : coriolisJacᵀ.toEuclideanLin (vec3 (1 / 60 : ℝ) 0 0) = vec3 0 (1 / 30) 0 := by
    ext i; fin_cases i
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, coriolisJac_def]
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, coriolisJac_def]
      norm_num
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, coriolisJac_def]
  rw [hcor]; simp
theorem switchingDeriv_sampleSwitchState_ne_zero : switchingDeriv 30 sampleSwitchState ≠ 0 := by
  rw [switchingDeriv_sampleSwitchState]; norm_num
theorem trace_fderiv_fullODERHSWithThrottle_sampleSwitchState (u : ℝ) :
    (matOfCLM (fderiv ℝ (fullODERHSWithThrottle earthMoonMu 1 30 u) sampleSwitchState)).trace = 0 :=
  trace_fderiv_fullODERHSWithThrottle_eq_zero sampleSwitchState_mem_cr3bpFullDomain (by norm_num)
theorem det_saltationMatrix_sampleSwitchState :
    (saltationMatrix earthMoonMu 1 30 0 1 sampleSwitchState).det = 1 :=
  det_saltationMatrix sampleSwitchState_mem_cr3bpFullDomain (by norm_num)
theorem saltationMatrix_sampleSwitchState_mul_inv :
    saltationMatrix earthMoonMu 1 30 0 1 sampleSwitchState *
      saltationMatrix earthMoonMu 1 30 1 0 sampleSwitchState = 1 :=
  saltationMatrix_mul_inv sampleSwitchState_mem_cr3bpFullDomain (by norm_num)

theorem saltationMatrix_sampleSwitchState_ne_one :
    saltationMatrix earthMoonMu 1 30 0 1 sampleSwitchState ≠ 1 := by
  intro h; have h613 := congrArg (fun M : Matrix (Fin 14) (Fin 14) ℝ => M 6 13) h
  rw [saltationMatrix_apply, switchingDeriv_sampleSwitchState] at h613
  have hm1 : fullODERHSWithThrottle earthMoonMu 1 30 1 sampleSwitchState 6 = -(1 / 30 : ℝ) := by
    change fullMassPart (fullODERHSWithThrottle earthMoonMu 1 30 1 sampleSwitchState) = -(1 / 30)
    rw [fullMassPart_fullODERHSWithThrottle]; norm_num
  have hm0 : fullODERHSWithThrottle earthMoonMu 1 30 0 sampleSwitchState 6 = 0 := by
    change fullMassPart (fullODERHSWithThrottle earthMoonMu 1 30 0 sampleSwitchState) = 0
    rw [fullMassPart_fullODERHSWithThrottle]; norm_num
  have hg13 : switchingGradVec 30 sampleSwitchState 13 = -1 := by
    change fullMassCostate (switchingGradVec 30 sampleSwitchState) = -1
    rw [switchingGradVec_def, fullMassCostate_packFullState, massPart_packState]
  have h1_613 : (1 : Matrix (Fin 14) (Fin 14) ℝ) 6 13 = 0 := Matrix.one_apply_ne (by decide)
  simp only [PiLp.sub_apply, hm1, hm0, hg13, h1_613] at h613; norm_num at h613

end

end Papers.arxiv_2302_04128
