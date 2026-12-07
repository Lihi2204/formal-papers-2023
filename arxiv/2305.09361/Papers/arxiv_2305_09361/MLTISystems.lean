module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361v2, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2305_09361.EinsteinTensor

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Multidimensional Linear Time-Invariant (MLTI) Systems, Stability, and Gramians

This module formalizes Section 2 and the fourth-order MLTI system carrier of
Sections 3–4 of Hamadi, Jbilou, and Ratnani, *A model reduction method for large-scale linear
multidimensional dynamical systems* (`arXiv:2305.09361v2`), under standard Lean axioms inside
`namespace Papers.arxiv_2305_09361`:

1. **Discrete-time and continuous-time MLTI systems & transfer functions** (Equations `oryml`,
   `orymlc`, `tf_mlti`, Proposition 2.1): `MLTISystem`, `discreteState`,
   `discreteOutput`, `discreteState_eq`, `continuousState`, `continuousOutput`,
   `continuousState_zero`, `continuousState_hasDerivAt`, `MLTISystem.tensorTransfer`,
   `MLTISystem.tensorTransferC`, `psiUnfold_tensorTransfer`, `psiUnfold_tensorTransferC`, and
   `tensorTransfer_eq_psiUnfold_symm`.
2. **Stability of discrete MLTI systems** (Definition 7 repaired, Proposition 2.2 repaired):
   `IsLyapunovStable` (`∃ κ > 0, ∀ X₀ k, ‖toLp 2 ((A ^ k) *ᵥ X₀)‖ ≤ κ * ‖toLp 2 X₀‖`),
   `IsAsymptoticallyStable` (`∀ X₀, Tendsto (fun k ↦ (A ^ k) *ᵥ X₀) atTop (𝓝 0)`),
   equivalence with `IsSchurStable (psiUnfold J J ℝ A)`, full spectral characterizations:
   - Proposition 2.2 (part 1, repaired): `IsLyapunovStable A` iff every eigenvalue `μ` satisfies
     `‖μ‖ ≤ 1` and every unit-circle eigenvalue (`‖μ‖ = 1`) has equal algebraic and geometric
     multiplicity (`isLyapunovStable_iff_eigenvalues`), plus
     `prop5_part1_eigenvalue_one_counterexample` and `def7_swapped_labels_counterexample` on
     fourth-order `2 × 2 × 2 × 2` tensors.
   - Proposition 2.2 (part 2): `IsAsymptoticallyStable A` iff every eigenvalue `μ` satisfies
     `‖μ‖ < 1` (`isAsymptoticallyStable_iff_forall_eigenvalue_norm_lt_one`).
3. **Reachability and observability on `[k₀, k₁]` and infinite-horizon Gramians** (Definitions
   8–9, Equations `layptenre`, `layptenob`): finite-horizon `reachGramianFin`, `obsGramianFin`,
   `IsReachableOn`, `IsObservableOn`, shift invariance (`reachGramianFin_eq_zero_sub`,
   `obsGramianFin_eq_zero_sub`), general-`[k₀, k₁]` positive semidefiniteness, `psiUnfold`
   characterizations, Kalman equivalences (`isReachableOn_iff_isControllable`,
   `isObservableOn_iff_isObservable`), finite-horizon state steering
   (`exists_input_of_isReachableOn`, `isReachableOn_iff_forall_exists_input`) and output
   distinguishability (`isObservableOn_iff_exists_output_ne_zero`,
   `isObservableOn_iff_zero_output_imp_eq_zero`, `eq_zero_of_isObservableOn`), infinite-horizon
   `MLTISystem.reachGramian`, `MLTISystem.obsGramian` via `Matrix.steinSeries`, unique solvability
   of the discrete Lyapunov/Stein tensor equations, and positive (semi)definiteness under
   controllability/observability.
4. **Fourth-order MLTI system carrier and transfer functions**: `MLTISystem4`, real
   `MLTISystem4.transfer`, complex `MLTISystem4.transferC`, and `psiUnfold4_transferC` (Section 4
   tensor balanced truncation is formalized in `Papers.arxiv_2305_09361.BalancedTruncation`).

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 2:
* Equations (`oryml`, `orymlc`, `tf_mlti`) & Proposition 2.1: `MLTISystem`,
  `discreteState`, `discreteState_eq`, `continuousState`, `continuousState_hasDerivAt`,
  `MLTISystem.tensorTransfer`, `MLTISystem.tensorTransferC`, `psiUnfold_tensorTransfer`,
  `tensorTransfer_eq_psiUnfold_symm`.
* Definition 7 & Proposition 2.2: `IsLyapunovStable`, `IsAsymptoticallyStable`,
  `def7_swapped_labels_counterexample`, `isLyapunovStable_iff_eigenvalues`,
  `prop5_part1_eigenvalue_one_counterexample`,
  `isAsymptoticallyStable_iff_psiUnfold_isSchurStable`,
  `isAsymptoticallyStable_iff_forall_eigenvalue_norm_lt_one`.
* Definitions 8–9 & Equations (`layptenre`, `layptenob`): `reachGramianFin`, `obsGramianFin`,
  `IsReachableOn`, `IsObservableOn`, `reachGramianFin_eq_zero_sub`, `obsGramianFin_eq_zero_sub`,
  `posSemidef_reachGramianFin_general`, `posSemidef_obsGramianFin_general`,
  `psiUnfold_reachGramianFin_general`, `psiUnfold_obsGramianFin_general`,
  `isReachableOn_iff_psiUnfold`, `isObservableOn_iff_psiUnfold`,
  `isReachableOn_iff_isControllable`, `isObservableOn_iff_isObservable`,
  `exists_input_of_isReachableOn`, `isReachableOn_iff_forall_exists_input`,
  `dotProduct_obsGramianFin_mulVec`, `isObservableOn_iff_exists_output_ne_zero`,
  `isObservableOn_iff_zero_output_imp_eq_zero`, `eq_zero_of_isObservableOn`,
  `MLTISystem.reachGramian`, `MLTISystem.obsGramian`, `reachGramian_stein_eq`,
  `obsGramian_stein_eq`, `reachGramian_posDef_of_isControllable`,
  `obsGramian_posDef_of_isObservable`.
* Fourth-order system carrier (Sections 3–4): `MLTISystem4`, `MLTISystem4.transfer`,
  `MLTISystem4.transferC`, `psiUnfold4_transferC`.

## Formalization Notes

* Definition 7 (lines 385–386) swaps the labels "Asymptotically stable" and "Stable" (and uses
  `t → ∞` for discrete time); formalized with standard mathematical definitions and witnessed on
  fourth-order `2 × 2 × 2 × 2` tensors by `def7_swapped_labels_counterexample`.
* Proposition 2.2, part 1 (line 393) requires equal algebraic and geometric multiplicity only "for
  any eigenvalues equal to `1`", omitting other unit-circle eigenvalues `‖λ‖ = 1` (e.g. `-1` with a
  Jordan block); formalized with the sharp `‖μ‖ = 1` condition and witnessed by
  `prop5_part1_eigenvalue_one_counterexample`.
* Equation (`layptenre`, line 410) writes `B *ₙ Bᵀ` instead of `B *ₘ Bᵀ`.
-/

public section

namespace Papers.arxiv_2305_09361

open Filter
open scoped Topology Matrix Matrix.Norms.Frobenius

/-! ### 1. Discrete-Time MLTI Systems, Trajectory, and Transfer Function -/

/-- Discrete-time Multidimensional Linear Time-Invariant (MLTI) system `(A, B, C)` with state
modes `J`, input modes `K`, and output modes `I`. -/
@[ext]
structure MLTISystem {N M L : ℕ} (J : Fin N → ℕ) (K : Fin M → ℕ) (I : Fin L → ℕ) where
  /-- State transition tensor `A ∈ ℝ^{J × J}`. -/
  A : Tensor J J ℝ
  /-- Input tensor `B ∈ ℝ^{J × K}`. -/
  B : Tensor J K ℝ
  /-- Output tensor `C ∈ ℝ^{I × J}`. -/
  C : Tensor I J ℝ

/-- Discrete-time MLTI state evolution `X_{k+1} = A *ₙ X_k + B *ₘ U_k` starting from `X₀`. -/
@[expose] def discreteState {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (X₀ : StateTensor J ℝ) (u : ℕ → StateTensor K ℝ) :
    ℕ → StateTensor J ℝ
  | 0 => X₀
  | k + 1 => sys.A *ᵥ discreteState sys X₀ u k + sys.B *ᵥ u k

/-- Discrete-time MLTI output `Y_k = C *ₙ X_k`. -/
@[expose] def discreteOutput {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (X₀ : StateTensor J ℝ) (u : ℕ → StateTensor K ℝ) (k : ℕ) :
    StateTensor I ℝ :=
  sys.C *ᵥ discreteState sys X₀ u k

/-- Explicit discrete trajectory formula:
`X_k = A^k *ₙ X₀ + ∑_{j=0}^{k-1} A^{k-1-j} *ₙ (B *ₘ U_j)`. -/
theorem discreteState_eq {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (X₀ : StateTensor J ℝ) (u : ℕ → StateTensor K ℝ) :
    ∀ k : ℕ, discreteState sys X₀ u k =
      (sys.A ^ k) *ᵥ X₀ +
        ∑ j ∈ Finset.range k, (sys.A ^ (k - 1 - j)) *ᵥ (sys.B *ᵥ u j) := by
  intro k
  induction k with
  | zero => simp [discreteState]
  | succ k ih =>
    rw [discreteState, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', Matrix.mulVec_sum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    have hcongr :
        (∑ j ∈ Finset.range k, sys.A *ᵥ ((sys.A ^ (k - 1 - j)) *ᵥ (sys.B *ᵥ u j))) =
          ∑ j ∈ Finset.range k, (sys.A ^ (k - j)) *ᵥ (sys.B *ᵥ u j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      congr 2
      omega
    rw [hcongr]
    abel

/-- Transfer function `F(s) = C *ₙ (s I - A)⁻¹ *ₙ B` of a discrete or continuous MLTI system. -/
@[expose] noncomputable def MLTISystem.tensorTransfer {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (s : ℝ) : Tensor I K ℝ :=
  sys.C * (s • (1 : Tensor J J ℝ) - sys.A)⁻¹ * sys.B

/-- Unfolding `Ψ(F(s))` equals the matrix transfer function `Ψ(C) (s I - Ψ(A))⁻¹ Ψ(B)`. -/
theorem psiUnfold_tensorTransfer {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (s : ℝ) :
    psiUnfold I K ℝ (sys.tensorTransfer s) =
      psiUnfold I J ℝ sys.C *
        (s • (1 : Matrix (Fin (∏ i, J i)) (Fin (∏ i, J i)) ℝ) - psiUnfold J J ℝ sys.A)⁻¹ *
        psiUnfold J K ℝ sys.B := by
  have hdef : sys.tensorTransfer s = sys.C * (s • (1 : Tensor J J ℝ) - sys.A)⁻¹ * sys.B := rfl
  rw [hdef, psiUnfold_mul, psiUnfold_mul, psiUnfold_inv, map_sub, map_smul, psiUnfold_one]

/-- Inverse-unfolding form of the transfer function:
`F(s) = Ψ⁻¹(Ψ(C) (s I - Ψ(A))⁻¹ Ψ(B))`. -/
theorem tensorTransfer_eq_psiUnfold_symm {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (s : ℝ) :
    sys.tensorTransfer s =
      (psiUnfold I K ℝ).symm
        (psiUnfold I J ℝ sys.C *
          (s • (1 : Matrix (Fin (∏ i, J i)) (Fin (∏ i, J i)) ℝ) - psiUnfold J J ℝ sys.A)⁻¹ *
          psiUnfold J K ℝ sys.B) := by
  apply (psiUnfold I K ℝ).injective
  rw [psiUnfold_tensorTransfer sys s, (psiUnfold I K ℝ).apply_symm_apply]

/-- Complex-frequency transfer function `F(s) = C *ₙ (s I - A)⁻¹ *ₙ B` for `s : ℂ` (used for
frequency-response / `H_∞` evaluation on `s = exp(i θ)`). -/
@[expose] noncomputable def MLTISystem.tensorTransferC {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (s : ℂ) : Tensor I K ℂ :=
  sys.C.map Complex.ofRealHom * (s • (1 : Tensor J J ℂ) - sys.A.map Complex.ofRealHom)⁻¹ *
    sys.B.map Complex.ofRealHom

/-- Complex unfolding identity: unfolding `Ψ(F(s))` over `ℂ`. -/
theorem psiUnfold_tensorTransferC {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (s : ℂ) :
    psiUnfold I K ℂ (sys.tensorTransferC s) =
      psiUnfold I J ℂ (sys.C.map Complex.ofRealHom) *
        (s • (1 : Matrix (Fin (∏ i, J i)) (Fin (∏ i, J i)) ℂ) -
          psiUnfold J J ℂ (sys.A.map Complex.ofRealHom))⁻¹ *
        psiUnfold J K ℂ (sys.B.map Complex.ofRealHom) := by
  rw [MLTISystem.tensorTransferC, psiUnfold_mul, psiUnfold_mul, psiUnfold_inv, map_sub, map_smul,
    psiUnfold_one]

/-- On real frequencies `(s : ℂ)`, `tensorTransferC` coincides with the real `tensorTransfer`. -/
theorem tensorTransferC_ofReal {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (s : ℝ) :
    sys.tensorTransferC (s : ℂ) = (sys.tensorTransfer s).map Complex.ofRealHom := by
  classical
  have hsub : (s • (1 : Tensor J J ℝ) - sys.A).map Complex.ofRealHom =
      (s : ℂ) • (1 : Tensor J J ℂ) - sys.A.map Complex.ofRealHom := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hdet : Complex.ofRealHom (s • (1 : Tensor J J ℝ) - sys.A).det =
      ((s : ℂ) • (1 : Tensor J J ℂ) - sys.A.map Complex.ofRealHom).det := by
    rw [← hsub, ← RingHom.mapMatrix_apply, RingHom.map_det]
  have hadj : Complex.ofRealHom.mapMatrix (s • (1 : Tensor J J ℝ) - sys.A).adjugate =
      ((s : ℂ) • (1 : Tensor J J ℂ) - sys.A.map Complex.ofRealHom).adjugate := by
    rw [← hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  have hinv : ((s • (1 : Tensor J J ℝ) - sys.A)⁻¹).map Complex.ofRealHom =
      ((s : ℂ) • (1 : Tensor J J ℂ) - sys.A.map Complex.ofRealHom)⁻¹ := by
    rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
      Matrix.map_smul' _ _ _ (map_mul _), map_inv₀, ← RingHom.mapMatrix_apply, hdet, hadj]
  have hm_CB : (sys.C * (s • (1 : Tensor J J ℝ) - sys.A)⁻¹ * sys.B).map Complex.ofRealHom =
      sys.C.map Complex.ofRealHom * ((s • (1 : Tensor J J ℝ) - sys.A)⁻¹).map Complex.ofRealHom *
        sys.B.map Complex.ofRealHom := by
    ext i k
    simp [Matrix.mul_apply, Finset.sum_mul]
  rw [MLTISystem.tensorTransferC, MLTISystem.tensorTransfer, hm_CB, hinv]

/-- Continuous-time MLTI state solution (variation of constants):
`X(t) = exp(t A) *ᵥ X₀ + ∫ τ in 0..t, exp((t - τ) A) *ᵥ (B *ᵥ u τ)`. -/
noncomputable def continuousState {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (X₀ : StateTensor J ℝ) (u : ℝ → StateTensor K ℝ)
    (t : ℝ) : StateTensor J ℝ :=
  NormedSpace.exp (t • sys.A) *ᵥ X₀ +
    ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • sys.A) *ᵥ (sys.B *ᵥ u τ)

/-- Continuous-time MLTI output `Y(t) = C *ₙ X(t)`. -/
@[expose] noncomputable def continuousOutput {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (X₀ : StateTensor J ℝ) (u : ℝ → StateTensor K ℝ)
    (t : ℝ) : StateTensor I ℝ :=
  sys.C *ᵥ continuousState sys X₀ u t

/-- Initial condition `X(0) = X₀` for the continuous-time MLTI trajectory. -/
theorem continuousState_zero {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (X₀ : StateTensor J ℝ) (u : ℝ → StateTensor K ℝ) :
    continuousState sys X₀ u 0 = X₀ := by
  change NormedSpace.exp ((0 : ℝ) • sys.A) *ᵥ X₀ +
      ∫ τ in (0 : ℝ)..0, NormedSpace.exp (((0 : ℝ) - τ) • sys.A) *ᵥ (sys.B *ᵥ u τ) = X₀
  simp [NormedSpace.exp_zero]

/-- Continuous-time MLTI differential equation: for any continuous control input `u`,
`continuousState sys X₀ u` satisfies `d/dt X(t) = A *ᵥ X(t) + B *ᵥ u(t)` everywhere. -/
theorem continuousState_hasDerivAt {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (X₀ : StateTensor J ℝ) {u : ℝ → StateTensor K ℝ}
    (hu : Continuous u) (t : ℝ) :
    HasDerivAt (continuousState sys X₀ u)
      (sys.A *ᵥ continuousState sys X₀ u t + sys.B *ᵥ u t) t := by
  let mulVecBilin : Tensor J J ℝ →L[ℝ] StateTensor J ℝ →L[ℝ] StateTensor J ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap M.mulVecLin
        map_add' := fun M₁ M₂ ↦ by ext x i; simp
        map_smul' := fun r M ↦ by ext x i; simp }
  have hmb : ∀ (M : Tensor J J ℝ) (v : StateTensor J ℝ), mulVecBilin M v = M *ᵥ v :=
    fun _ _ ↦ rfl
  let g : ℝ → StateTensor J ℝ := fun τ ↦
    NormedSpace.exp ((-τ) • sys.A) *ᵥ (sys.B *ᵥ u τ)
  have hg_cont : Continuous g := by
    change Continuous fun τ ↦
      mulVecBilin (NormedSpace.exp ((-τ) • sys.A)) (sys.B *ᵥ u τ)
    refine Continuous.clm_apply ?_ ?_
    · exact mulVecBilin.continuous.comp
        (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const))
    · exact (LinearMap.continuous_of_finiteDimensional sys.B.mulVecLin).comp hu
  have hsplit : ∀ s : ℝ, continuousState sys X₀ u s =
      NormedSpace.exp (s • sys.A) *ᵥ (X₀ + ∫ τ in (0 : ℝ)..s, g τ) := by
    intro s
    have hcomm : ∀ τ : ℝ, Commute (s • sys.A) ((-τ) • sys.A) := fun τ ↦
      ((Commute.refl sys.A).smul_left s).smul_right (-τ)
    have hfactor : (fun τ ↦ NormedSpace.exp ((s - τ) • sys.A) *ᵥ (sys.B *ᵥ u τ)) =
        fun τ ↦ mulVecBilin (NormedSpace.exp (s • sys.A)) (g τ) := by
      ext τ
      have hexp : NormedSpace.exp ((s - τ) • sys.A) =
          NormedSpace.exp (s • sys.A) * NormedSpace.exp ((-τ) • sys.A) := by
        rw [sub_smul, sub_eq_add_neg, ← neg_smul]
        exact NormedSpace.exp_add_of_commute (hcomm τ)
      change (NormedSpace.exp ((s - τ) • sys.A) *ᵥ (sys.B *ᵥ u τ)) _ =
        (NormedSpace.exp (s • sys.A) *ᵥ (NormedSpace.exp ((-τ) • sys.A) *ᵥ (sys.B *ᵥ u τ))) _
      rw [hexp, ← Matrix.mulVec_mulVec]
    have hint_comm :
        ∫ τ in (0 : ℝ)..s, mulVecBilin (NormedSpace.exp (s • sys.A)) (g τ) =
          mulVecBilin (NormedSpace.exp (s • sys.A)) (∫ τ in (0 : ℝ)..s, g τ) :=
      ContinuousLinearMap.intervalIntegral_comp_comm
        (mulVecBilin (NormedSpace.exp (s • sys.A))) (hg_cont.intervalIntegrable 0 s)
    rw [continuousState, hfactor, hint_comm, hmb, Matrix.mulVec_add]
  have hexp : HasDerivAt (fun s ↦ NormedSpace.exp (s • sys.A))
      (sys.A * NormedSpace.exp (t • sys.A)) t :=
    _root_.hasDerivAt_exp_smul_const' sys.A t
  have hv : HasDerivAt (fun s ↦ X₀ + ∫ τ in (0 : ℝ)..s, g τ) (g t) t := by
    simpa using (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add X₀
  have hprod : HasDerivAt (fun s ↦ NormedSpace.exp (s • sys.A) *ᵥ (X₀ + ∫ τ in (0 : ℝ)..s, g τ))
      ((sys.A * NormedSpace.exp (t • sys.A)) *ᵥ (X₀ + ∫ τ in (0 : ℝ)..t, g τ) +
        NormedSpace.exp (t • sys.A) *ᵥ g t) t := by
    rw [hasDerivAt_pi]
    intro i
    have hsum :
        (fun s ↦ (NormedSpace.exp (s • sys.A) *ᵥ (X₀ + ∫ τ in (0 : ℝ)..s, g τ)) i) =
          ∑ j : MultiIdx J, fun s ↦
            NormedSpace.exp (s • sys.A) i j * (X₀ + ∫ τ in (0 : ℝ)..s, g τ) j := by
      ext s
      simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    have hderiv_sum :
        ((sys.A * NormedSpace.exp (t • sys.A)) *ᵥ (X₀ + ∫ τ in (0 : ℝ)..t, g τ) +
            NormedSpace.exp (t • sys.A) *ᵥ g t) i =
          ∑ j : MultiIdx J,
            ((sys.A * NormedSpace.exp (t • sys.A)) i j * (X₀ + ∫ τ in (0 : ℝ)..t, g τ) j +
              NormedSpace.exp (t • sys.A) i j * g t j) := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    rw [hderiv_sum]
    let entryCLM : MultiIdx J → MultiIdx J → Tensor J J ℝ →L[ℝ] ℝ := fun a b ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hterm : ∀ j : MultiIdx J, HasDerivAt
        (fun s ↦ NormedSpace.exp (s • sys.A) i j * (X₀ + ∫ τ in (0 : ℝ)..s, g τ) j)
        ((sys.A * NormedSpace.exp (t • sys.A)) i j * (X₀ + ∫ τ in (0 : ℝ)..t, g τ) j +
          NormedSpace.exp (t • sys.A) i j * g t j) t := fun j ↦
      ((entryCLM i j).hasFDerivAt.comp_hasDerivAt t hexp).mul ((hasDerivAt_pi.mp hv) j)
    exact HasDerivAt.sum (u := (Finset.univ : Finset (MultiIdx J))) fun j _ ↦ hterm j
  have heq : (sys.A * NormedSpace.exp (t • sys.A)) *ᵥ (X₀ + ∫ τ in (0 : ℝ)..t, g τ) +
      NormedSpace.exp (t • sys.A) *ᵥ g t =
      sys.A *ᵥ continuousState sys X₀ u t + sys.B *ᵥ u t := by
    rw [hsplit t, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hadd : NormedSpace.exp (t • sys.A + (-t) • sys.A) =
        NormedSpace.exp (t • sys.A) * NormedSpace.exp ((-t) • sys.A) :=
      NormedSpace.exp_add_of_commute (((Commute.refl sys.A).smul_left t).smul_right (-t))
    have h1 : NormedSpace.exp (t • sys.A) * NormedSpace.exp ((-t) • sys.A) = 1 := by
      rw [← hadd, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    change (sys.A * NormedSpace.exp (t • sys.A)) *ᵥ (X₀ + ∫ τ in (0 : ℝ)..t, g τ) +
        (NormedSpace.exp (t • sys.A) * NormedSpace.exp ((-t) • sys.A) * sys.B) *ᵥ u t = _
    rw [h1, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  rw [← heq]
  exact hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall hsplit)

/-! ### 2. Stability of Discrete MLTI Systems -/

/-- Lyapunov stability of a discrete-time MLTI system: homogeneous trajectories `(A^k) *ᵥ X₀`
remain uniformly bounded in Euclidean norm relative to `X₀`. -/
def IsLyapunovStable {N : ℕ} {J : Fin N → ℕ} (A : Tensor J J ℝ) : Prop :=
  ∃ κ > 0, ∀ X₀ : StateTensor J ℝ, ∀ k : ℕ,
    ‖WithLp.toLp 2 ((A ^ k) *ᵥ X₀)‖ ≤ κ * ‖WithLp.toLp 2 X₀‖

/-- Asymptotic stability of a discrete-time MLTI system: every homogeneous trajectory
`(A^k) *ᵥ X₀` converges to `0` as `k → ∞`. -/
def IsAsymptoticallyStable {N : ℕ} {J : Fin N → ℕ} (A : Tensor J J ℝ) : Prop :=
  ∀ X₀ : StateTensor J ℝ, Tendsto (fun k : ℕ ↦ (A ^ k) *ᵥ X₀) atTop (𝓝 0)

private lemma psiUnfold_pow {N : ℕ} (J : Fin N → ℕ) (A : Tensor J J ℝ) :
    ∀ k : ℕ, psiUnfold J J ℝ (A ^ k) = (psiUnfold J J ℝ A) ^ k
  | 0 => by simpa using psiUnfold_one J ℝ
  | k + 1 => by rw [pow_succ, pow_succ, psiUnfold_mul, psiUnfold_pow J A k]

private lemma tendsto_matrix_atTop_zero_of_mulVec {m n : Type*} [Finite m] [Fintype n]
    {M : ℕ → Matrix m n ℝ}
    (h : ∀ v : n → ℝ, Tendsto (fun k ↦ M k *ᵥ v) atTop (𝓝 0)) :
    Tendsto M atTop (𝓝 0) := by
  classical
  let L : (n → m → ℝ) →ₗ[ℝ] Matrix m n ℝ :=
    { toFun := fun f i j ↦ f j i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL : ∀ k : ℕ, L (fun j ↦ M k *ᵥ Pi.single j 1) = M k := by
    intro k
    ext i j
    change (M k *ᵥ Pi.single j 1) i = M k i j
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  rw [show M = fun k ↦ L (fun j ↦ M k *ᵥ Pi.single j 1) from funext fun k ↦ (hL k).symm]
  have hcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hpi : Tendsto (fun k j ↦ M k *ᵥ Pi.single j 1) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j ↦ h (Pi.single j 1)
  have hlim : Tendsto (fun k ↦ L (fun j ↦ M k *ᵥ Pi.single j 1)) atTop (𝓝 (L 0)) :=
    (hcont.tendsto 0).comp hpi
  simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, map_zero] using hlim

/-- A discrete MLTI system is asymptotically stable if and only if its unfolded state matrix
`Ψ(A)` is Schur stable. -/
theorem isAsymptoticallyStable_iff_psiUnfold_isSchurStable {N : ℕ} {J : Fin N → ℕ}
    (A : Tensor J J ℝ) :
    IsAsymptoticallyStable A ↔ (psiUnfold J J ℝ A).IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  constructor
  · intro hA
    have hA_lim : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) :=
      tendsto_matrix_atTop_zero_of_mulVec hA
    have hcont : Continuous (psiUnfold J J ℝ :
        Tensor J J ℝ → Matrix (Fin (∏ i, J i)) (Fin (∏ i, J i)) ℝ) :=
      LinearMap.continuous_of_finiteDimensional (psiUnfold J J ℝ).toLinearMap
    have hlim := (hcont.tendsto 0).comp hA_lim
    simpa only [Function.comp_def, psiUnfold_pow, map_zero] using hlim
  · intro hS X₀
    have hA_lim : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := by
      have hsymm : ∀ k : ℕ, A ^ k = (psiUnfold J J ℝ).symm ((psiUnfold J J ℝ A) ^ k) := by
        intro k
        apply (psiUnfold J J ℝ).injective
        rw [(psiUnfold J J ℝ).apply_symm_apply, psiUnfold_pow]
      simp_rw [hsymm]
      have hcont : Continuous ((psiUnfold J J ℝ).symm :
          Matrix (Fin (∏ i, J i)) (Fin (∏ i, J i)) ℝ → Tensor J J ℝ) :=
        LinearMap.continuous_of_finiteDimensional (psiUnfold J J ℝ).symm.toLinearMap
      have hlim := (hcont.tendsto 0).comp hS
      simpa only [Function.comp_def, map_zero] using hlim
    let ev : Tensor J J ℝ →ₗ[ℝ] StateTensor J ℝ :=
      { toFun := fun M ↦ M *ᵥ X₀
        map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ X₀
        map_smul' := fun r M ↦ Matrix.smul_mulVec r M X₀ }
    have heval : Continuous ev := LinearMap.continuous_of_finiteDimensional ev
    have hlim : Tendsto (fun k : ℕ ↦ ev (A ^ k)) atTop (𝓝 (ev 0)) :=
      (heval.tendsto 0).comp hA_lim
    simpa only [ev, LinearMap.coe_mk, AddHom.coe_mk, Matrix.zero_mulVec] using hlim

/-- A discrete MLTI system is asymptotically stable iff every complex eigenvalue `μ` of `A` has
modulus `‖μ‖ < 1`. -/
theorem isAsymptoticallyStable_iff_forall_eigenvalue_norm_lt_one {N : ℕ} {J : Fin N → ℕ}
    (A : Tensor J J ℝ) :
    IsAsymptoticallyStable A ↔ ∀ μ : ℂ, IsTensorEigenvalue A μ → ‖μ‖ < 1 := by
  rw [isAsymptoticallyStable_iff_psiUnfold_isSchurStable,
    Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  refine ⟨fun h μ hμ ↦ h μ ((isTensorEigenvalue_iff_mem_spectrum_psiUnfold J A μ).mp hμ),
    fun h μ hμ ↦ h μ ((isTensorEigenvalue_iff_mem_spectrum_psiUnfold J A μ).mpr hμ)⟩

section LyapunovStabilityProof

private lemma toLp_real_eq_complex {α : Type*} [Fintype α] (x : α → ℝ) :
    ‖WithLp.toLp 2 (Complex.ofReal ∘ x)‖ = ‖WithLp.toLp 2 x‖ := by
  simp [EuclideanSpace.norm_eq]

private lemma toLp_complex_re_le {α : Type*} [Fintype α] (z : α → ℂ) :
    ‖WithLp.toLp 2 (fun i ↦ (z i).re)‖ ≤ ‖WithLp.toLp 2 z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have h1 : (z i).re ^ 2 ≤ ‖z i‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, sq]
    exact Complex.re_sq_le_normSq (z i)
  simpa using h1

private lemma toLp_complex_im_le {α : Type*} [Fintype α] (z : α → ℂ) :
    ‖WithLp.toLp 2 (fun i ↦ (z i).im)‖ ≤ ‖WithLp.toLp 2 z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have h1 : (z i).im ^ 2 ≤ ‖z i‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, sq]
    exact Complex.im_sq_le_normSq (z i)
  simpa using h1

private lemma pow_apply_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} {v : V} {μ : ℂ} (hv : f v = μ • v) :
    ∀ k : ℕ, (f ^ k) v = (μ ^ k) • v
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, mul_apply_eq_comp, hv, map_smul, pow_apply_eigenvector hv k, smul_smul]
    congr 1
    ring

private lemma pow_apply_jordan_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} {z v : V} {μ : ℂ}
    (hv : f v = μ • v) (hz : f z = μ • z + v) :
    ∀ k : ℕ, 1 ≤ k → (f ^ k) z = (μ ^ k) • z + ((k : ℂ) * μ ^ (k - 1)) • v
  | 0, hk => by omega
  | 1, _ => by simp [hz]
  | k + 2, _ => by
    have ih := pow_apply_jordan_two hv hz (k + 1) (by omega)
    have hfv : (f ^ (k + 1)) v = (μ ^ (k + 1)) • v := pow_apply_eigenvector hv (k + 1)
    rw [pow_succ, mul_apply_eq_comp, hz, map_add, map_smul, ih, hfv]
    have hadd :
        μ • (μ ^ (k + 1) • z + ((↑(k + 1) : ℂ) * μ ^ k) • v) + μ ^ (k + 1) • v =
          μ ^ (k + 2) • z + ((↑(k + 2) : ℂ) * μ ^ (k + 1)) • v := by
      rw [smul_add, smul_smul, smul_smul, ← pow_succ', add_assoc, ← add_smul]
      congr 2
      push_cast
      ring
    simpa [Nat.add_sub_cancel] using hadd

private lemma bound_on_maxGenEigenspace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : Module.End ℂ V} {μ : ℂ} (hμ : ‖μ‖ ≤ 1)
    (hss : ‖μ‖ = 1 → Module.End.eigenspace f μ = f.maxGenEigenspace μ)
    {x : V} (hx : x ∈ f.maxGenEigenspace μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖(f ^ k) x‖ ≤ C := by
  by_cases hμ1 : ‖μ‖ = 1
  · have hx_eig : x ∈ Module.End.eigenspace f μ := (hss hμ1).symm ▸ hx
    have hfx : f x = μ • x := Module.End.mem_eigenspace_iff.mp hx_eig
    refine ⟨‖x‖, norm_nonneg _, fun k ↦ ?_⟩
    rw [pow_apply_eigenvector hfx k, norm_smul, norm_pow, hμ1, one_pow, one_mul]
  · have hμlt : ‖μ‖ < 1 := lt_of_le_of_ne hμ hμ1
    obtain ⟨d, hd⟩ := (Module.End.mem_maxGenEigenspace f μ x).mp hx
    let g : Module.End ℂ V := f - μ • 1
    have hcomm : Commute (μ • (1 : Module.End ℂ V)) g := Algebra.commute_algebraMap_left μ g
    have hfg : f = μ • (1 : Module.End ℂ V) + g := by simp [g]
    have hpow_g : ∀ j : ℕ, d ≤ j → (g ^ j) x = 0 := by
      intro j hj
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [add_comm, pow_add, mul_apply_eq_comp]
      rw [show (g ^ d) x = 0 from hd, map_zero]
    have hterm : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
        ∀ k : ℕ, (k.choose j : ℝ) * ‖μ‖ ^ (k - j) * ‖(g ^ j) x‖ ≤ B := by
      intro j
      have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ j * ‖μ‖ ^ k) atTop (𝓝 0) :=
        tendsto_pow_const_mul_const_pow_of_abs_lt_one j
          (abs_lt.mpr ⟨by linarith [norm_nonneg μ], hμlt⟩)
      obtain ⟨M₀, hM₀⟩ := htend.bddAbove_range
      have hM₀_nonneg : 0 ≤ M₀ := le_trans (by positivity) (hM₀ ⟨0, rfl⟩)
      by_cases hμ0 : ‖μ‖ = 0
      · refine ⟨‖(g ^ j) x‖, norm_nonneg _, fun k ↦ ?_⟩
        by_cases hkj : k = j
        · subst hkj
          simp [Nat.choose_self]
        · by_cases hle : j ≤ k
          · have hpos : 0 < k - j := Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Ne.symm hkj))
            rw [hμ0, zero_pow (Nat.ne_of_gt hpos), mul_zero, zero_mul]
            exact norm_nonneg _
          · rw [Nat.choose_eq_zero_of_lt (not_le.mp hle)]
            simp [norm_nonneg _]
      · have hμpos : 0 < ‖μ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hμ0)
        refine ⟨(‖μ‖ ^ j)⁻¹ * M₀ * ‖(g ^ j) x‖, by positivity, fun k ↦ ?_⟩
        by_cases hjk : j ≤ k
        · have hch : (k.choose j : ℝ) ≤ (k : ℝ) ^ j := by
            exact_mod_cast Nat.choose_le_pow k j
          have hpow_eq : ‖μ‖ ^ (k - j) = (‖μ‖ ^ j)⁻¹ * ‖μ‖ ^ k := by
            rw [pow_sub₀ _ (ne_of_gt hμpos) hjk, mul_comm]
          have hle_M : (k : ℝ) ^ j * ‖μ‖ ^ k ≤ M₀ := hM₀ ⟨k, rfl⟩
          calc
            (k.choose j : ℝ) * ‖μ‖ ^ (k - j) * ‖(g ^ j) x‖
                ≤ (k : ℝ) ^ j * ((‖μ‖ ^ j)⁻¹ * ‖μ‖ ^ k) * ‖(g ^ j) x‖ := by
                  gcongr
                  rw [hpow_eq]
            _ = (‖μ‖ ^ j)⁻¹ * ((k : ℝ) ^ j * ‖μ‖ ^ k) * ‖(g ^ j) x‖ := by ring
            _ ≤ (‖μ‖ ^ j)⁻¹ * M₀ * ‖(g ^ j) x‖ := by gcongr
        · rw [Nat.choose_eq_zero_of_lt (not_le.mp hjk)]
          simp only [Nat.cast_zero, zero_mul]
          positivity
    choose B hB0 hB using hterm
    refine ⟨∑ j ∈ Finset.range d, B j, Finset.sum_nonneg fun j _ ↦ hB0 j, fun k ↦ ?_⟩
    have hsmul_pow : ∀ m (w : V), ((μ • (1 : Module.End ℂ V)) ^ m) w = μ ^ m • w := by
      intro m w
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, ihm, LinearMap.smul_apply,
          one_apply_eq_self, smul_smul, ← pow_succ']
    have hbin : (f ^ k) x =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) • (μ ^ (k - j) • (g ^ j) x) := by
      have hcomm' : Commute g (μ • (1 : Module.End ℂ V)) := hcomm.symm
      calc
        (f ^ k) x = ((g + μ • (1 : Module.End ℂ V)) ^ k) x := by rw [hfg, add_comm]
        _ = (∑ j ∈ Finset.range (k + 1),
              g ^ j * (μ • (1 : Module.End ℂ V)) ^ (k - j) * ↑(k.choose j)) x := by
            rw [hcomm'.add_pow]
        _ = ∑ j ∈ Finset.range (k + 1),
              (g ^ j * (μ • (1 : Module.End ℂ V)) ^ (k - j) * ↑(k.choose j)) x :=
            LinearMap.sum_apply _ _ _
        _ = ∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℂ) • (μ ^ (k - j) • (g ^ j) x) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcomm_j : Commute (g ^ j) ((μ • (1 : Module.End ℂ V)) ^ (k - j)) :=
              (hcomm'.pow_left j).pow_right (k - j)
            calc
              (g ^ j * (μ • (1 : Module.End ℂ V)) ^ (k - j) * (↑(k.choose j) : Module.End ℂ V)) x
                  = (g ^ j * (μ • (1 : Module.End ℂ V)) ^ (k - j)) (k.choose j • x) := by
                      rw [mul_apply_eq_comp]
                      congr 1
              _ = (((μ • (1 : Module.End ℂ V)) ^ (k - j)) * g ^ j) (k.choose j • x) := by
                      rw [hcomm_j.eq]
              _ = ((μ • (1 : Module.End ℂ V)) ^ (k - j)) ((g ^ j) (k.choose j • x)) := by
                      rw [mul_apply_eq_comp]
              _ = μ ^ (k - j) • (g ^ j) (k.choose j • x) := hsmul_pow (k - j) _
              _ = μ ^ (k - j) • (k.choose j • (g ^ j) x) := by rw [map_nsmul]
              _ = (k.choose j : ℂ) • (μ ^ (k - j) • (g ^ j) x) := by
                    rw [smul_comm, ← Nat.cast_smul_eq_nsmul ℂ]
    have htrunc : (f ^ k) x =
        ∑ j ∈ Finset.range d, (k.choose j : ℂ) • (μ ^ (k - j) • (g ^ j) x) := by
      rw [hbin]
      by_cases hkd : k + 1 ≤ d
      · refine Finset.sum_subset (Finset.range_mono hkd) fun j hj hjk ↦ ?_
        have hlt : k < j := by
          simp only [Finset.mem_range, not_lt] at hjk
          exact Nat.lt_of_succ_le hjk
        rw [Nat.choose_eq_zero_of_lt hlt]
        simp
      · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjd ↦ ?_).symm
        simp only [Finset.mem_range, not_lt] at hjd
        rw [hpow_g j hjd, smul_zero, smul_zero]
    rw [htrunc]
    calc
      ‖∑ j ∈ Finset.range d, (k.choose j : ℂ) • (μ ^ (k - j) • (g ^ j) x)‖
          ≤ ∑ j ∈ Finset.range d, ‖(k.choose j : ℂ) • (μ ^ (k - j) • (g ^ j) x)‖ :=
            norm_sum_le _ _
      _ = ∑ j ∈ Finset.range d, (k.choose j : ℝ) * ‖μ‖ ^ (k - j) * ‖(g ^ j) x‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [norm_smul, mul_assoc]
      _ ≤ ∑ j ∈ Finset.range d, B j := Finset.sum_le_sum fun j _ ↦ hB j k

end LyapunovStabilityProof

/-- A discrete MLTI system is Lyapunov stable (`∃ κ > 0` such that `‖(A^k) *ᵥ X₀‖₂ ≤ κ ‖X₀‖₂`
for all `X₀, k`) if and only if every eigenvalue `μ` of `A` satisfies `‖μ‖ ≤ 1`, and every
eigenvalue on the unit circle (`‖μ‖ = 1`) has equal algebraic and geometric multiplicity. -/
theorem isLyapunovStable_iff_eigenvalues {N : ℕ} {J : Fin N → ℕ} (A : Tensor J J ℝ) :
    IsLyapunovStable A ↔
      (∀ μ : ℂ, IsTensorEigenvalue A μ → ‖μ‖ ≤ 1) ∧
      (∀ μ : ℂ, IsTensorEigenvalue A μ → ‖μ‖ = 1 →
        (Matrix.toLin' (A.map Complex.ofRealHom)).charpoly.rootMultiplicity μ =
          Module.finrank ℂ
            (Module.End.eigenspace (Matrix.toLin' (A.map Complex.ofRealHom)) μ)) := by
  let Aℂ : Matrix (MultiIdx J) (MultiIdx J) ℂ := A.map Complex.ofRealHom
  let f : Module.End ℂ (MultiIdx J → ℂ) := Matrix.toLin' Aℂ
  have hf_apply : ∀ v : MultiIdx J → ℂ, f v = Aℂ *ᵥ v := fun _ ↦ rfl
  have hpow_apply : ∀ (k : ℕ) (v : MultiIdx J → ℂ), (f ^ k) v = (Aℂ ^ k) *ᵥ v := by
    intro k v
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hf_apply, Matrix.mulVec_mulVec, ← pow_succ']
  have hmap_pow : ∀ k : ℕ, Aℂ ^ k = (A ^ k).map Complex.ofRealHom := fun k ↦
    (map_pow Complex.ofRealHom.mapMatrix A k).symm
  have hmem_iff : ∀ μ : ℂ, IsTensorEigenvalue A μ ↔ f.HasEigenvalue μ := by
    intro μ
    rw [isTensorEigenvalue_iff_mem_spectrum, ← Matrix.spectrum_toLin',
      Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨κ, hκ, hbound⟩
    have hcbound : ∀ (z : MultiIdx J → ℂ) (k : ℕ),
        ‖WithLp.toLp 2 ((f ^ k) z)‖ ≤ (2 * κ) * ‖WithLp.toLp 2 z‖ := by
      intro z k
      let x : MultiIdx J → ℝ := fun i ↦ (z i).re
      let y : MultiIdx J → ℝ := fun i ↦ (z i).im
      have hz_eq : z = (Complex.ofReal ∘ x) + Complex.I • (Complex.ofReal ∘ y) := by
        ext i
        change z i = (z i).re + Complex.I * (z i).im
        rw [mul_comm Complex.I]
        exact (Complex.re_add_im (z i)).symm
      have hlin : (f ^ k) z =
          (Complex.ofReal ∘ ((A ^ k) *ᵥ x)) + Complex.I • (Complex.ofReal ∘ ((A ^ k) *ᵥ y)) := by
        rw [hpow_apply, hz_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hmap_pow]
        congr 1 <;>
        · ext i
          simp [Matrix.mulVec, dotProduct]
      have hnorm :
          ‖WithLp.toLp 2 ((f ^ k) z)‖ ≤
            ‖WithLp.toLp 2 ((A ^ k) *ᵥ x)‖ + ‖WithLp.toLp 2 ((A ^ k) *ᵥ y)‖ := by
        rw [hlin]
        have htri := norm_add_le (WithLp.toLp 2 (Complex.ofReal ∘ ((A ^ k) *ᵥ x)))
          (Complex.I • WithLp.toLp 2 (Complex.ofReal ∘ ((A ^ k) *ᵥ y)))
        have hI : ‖Complex.I • WithLp.toLp 2 (Complex.ofReal ∘ ((A ^ k) *ᵥ y))‖ =
            ‖WithLp.toLp 2 ((A ^ k) *ᵥ y)‖ := by
          rw [norm_smul, Complex.norm_I, one_mul, toLp_real_eq_complex]
        rw [toLp_real_eq_complex] at htri
        simpa [hI] using htri
      have hx_le := hbound x k
      have hy_le := hbound y k
      have hxr := toLp_complex_re_le z
      have hyr := toLp_complex_im_le z
      nlinarith
    refine ⟨fun μ hμ ↦ ?_, fun μ hμ hμ1 ↦ ?_⟩
    · rw [isTensorEigenvalue_iff_mem_spectrum, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
      obtain ⟨v, hv0, hAv⟩ := hμ
      have hfv : f v = μ • v := by simpa [hf_apply, Aℂ] using hAv
      have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := by
        rw [norm_pos_iff]
        intro h
        exact hv0 (by ext i; simpa using congrArg (fun w : EuclideanSpace ℂ (MultiIdx J) ↦ w i) h)
      by_contra! hgt
      have htend : Tendsto (fun k : ℕ ↦ ‖μ‖ ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hgt
      obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (2 * κ)).exists
      have hb := hcbound v k
      rw [pow_apply_eigenvector hfv k] at hb
      have hnorm_smul : ‖WithLp.toLp 2 ((μ ^ k) • v)‖ = ‖μ‖ ^ k * ‖WithLp.toLp 2 v‖ := by
        change ‖μ ^ k • WithLp.toLp 2 v‖ = _
        rw [norm_smul, norm_pow]
      rw [hnorm_smul] at hb
      nlinarith
    · change f.charpoly.rootMultiplicity μ = Module.finrank ℂ (Module.End.eigenspace f μ)
      rw [← LinearMap.finrank_maxGenEigenspace_eq]
      by_contra hne
      have hlt : Module.finrank ℂ (Module.End.eigenspace f μ) <
          Module.finrank ℂ (f.maxGenEigenspace μ) :=
        lt_of_le_of_ne (Submodule.finrank_mono (f.genEigenspace_le_maximal μ 1)) (Ne.symm hne)
      have hnotle : ¬ f.maxGenEigenspace μ ≤ Module.End.eigenspace f μ := fun hle ↦
        (ne_of_lt hlt) (le_antisymm (Submodule.finrank_mono (f.genEigenspace_le_maximal μ 1))
          (Submodule.finrank_mono hle))
      rw [IsConcreteLE.not_le_iff_exists] at hnotle
      obtain ⟨w, hw_max, hw_not_eig⟩ := hnotle
      obtain ⟨m, hm_ker⟩ := (Module.End.mem_maxGenEigenspace f μ w).mp hw_max
      have hm_ge : 2 ≤ m := by
        rcases m with _ | _ | m
        · rw [pow_zero, one_apply_eq_self] at hm_ker
          rw [hm_ker] at hw_not_eig
          exact False.elim (hw_not_eig (Module.End.eigenspace f μ).zero_mem)
        · rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply,
            one_apply_eq_self, sub_eq_zero] at hm_ker
          exact False.elim (hw_not_eig (Module.End.mem_eigenspace_iff.mpr hm_ker))
        · omega
      have hex : ∃ n : ℕ, 2 ≤ n ∧ ((f - μ • 1) ^ n) w = 0 := ⟨m, hm_ge, hm_ker⟩
      classical
      let n := Nat.find hex
      have hn_spec := Nat.find_spec hex
      have hn2 : 2 ≤ n := hn_spec.1
      have hwn : ((f - μ • 1) ^ n) w = 0 := hn_spec.2
      let z : MultiIdx J → ℂ := ((f - μ • 1) ^ (n - 2)) w
      let v : MultiIdx J → ℂ := (f - μ • 1) z
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hmem : ((f - μ • 1) ^ (n - 1)) w = 0 := by
          have hsub : n - 1 = (n - 2) + 1 := by omega
          rw [hsub, pow_succ', mul_apply_eq_comp]
          exact hv0
        by_cases hn2eq : n = 2
        · have h1 : ((f - μ • 1) ^ (1 : ℕ)) w = 0 := by simpa [hn2eq] using hmem
          rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply,
            one_apply_eq_self, sub_eq_zero] at h1
          exact hw_not_eig (Module.End.mem_eigenspace_iff.mpr h1)
        · exact Nat.find_min hex (show n - 1 < n by omega) ⟨by omega, hmem⟩
      have hfv : f v = μ • v := by
        rw [← sub_eq_zero]
        have hcomp : (f - μ • 1) v = ((f - μ • 1) ^ n) w := by
          have hn_eq : n = 1 + (1 + (n - 2)) := by omega
          calc
            (f - μ • 1) v = (f - μ • 1) ((f - μ • 1) z) := rfl
            _ = (((f - μ • 1) * (f - μ • 1)) * (f - μ • 1) ^ (n - 2)) w := rfl
            _ = ((f - μ • 1) ^ (1 + (1 + (n - 2)))) w := by
                  rw [pow_add, pow_add, pow_one, mul_assoc]
            _ = ((f - μ • 1) ^ n) w := by rw [← hn_eq]
        change (f - μ • 1) v = 0
        rw [hcomp, hwn]
      have hfz : f z = μ • z + v := by
        simp only [v, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
        abel_nf
      have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := by
        rw [norm_pos_iff]
        intro h
        exact hv_ne (by ext i; simpa using congrArg (fun u : EuclideanSpace ℂ (MultiIdx J) ↦ u i) h)
      obtain ⟨k, hk1, hk_large⟩ :
          ∃ k : ℕ, 1 ≤ k ∧ (2 * κ + 1) * ‖WithLp.toLp 2 z‖ < (k : ℝ) * ‖WithLp.toLp 2 v‖ := by
        obtain ⟨k, hk⟩ :=
          exists_nat_gt (((2 * κ + 1) * ‖WithLp.toLp 2 z‖) / ‖WithLp.toLp 2 v‖ + 1)
        refine ⟨k, by
          have : (0 : ℝ) ≤ ((2 * κ + 1) * ‖WithLp.toLp 2 z‖) / ‖WithLp.toLp 2 v‖ := by positivity
          exact_mod_cast (by linarith : (1 : ℝ) ≤ k), ?_⟩
        have hk' : ((2 * κ + 1) * ‖WithLp.toLp 2 z‖) / ‖WithLp.toLp 2 v‖ < (k : ℝ) := by linarith
        exact (div_lt_iff₀ hv_pos).mp hk'
      have hpk := pow_apply_jordan_two hfv hfz k hk1
      have hlower :
          (k : ℝ) * ‖WithLp.toLp 2 v‖ - ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 ((f ^ k) z)‖ := by
        rw [hpk]
        have h1 : ‖WithLp.toLp 2 (((k : ℂ) * μ ^ (k - 1)) • v)‖ = (k : ℝ) * ‖WithLp.toLp 2 v‖ := by
          change ‖((k : ℂ) * μ ^ (k - 1)) • WithLp.toLp 2 v‖ = _
          rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, hμ1, one_pow, mul_one]
        have h2 : ‖WithLp.toLp 2 (μ ^ k • z)‖ = ‖WithLp.toLp 2 z‖ := by
          change ‖μ ^ k • WithLp.toLp 2 z‖ = _
          rw [norm_smul, norm_pow, hμ1, one_pow, one_mul]
        have htri := norm_le_norm_add_norm_sub'
          (WithLp.toLp 2 (((k : ℂ) * μ ^ (k - 1)) • v))
          (WithLp.toLp 2 (μ ^ k • z) + WithLp.toLp 2 (((k : ℂ) * μ ^ (k - 1)) • v))
        have hdiff : WithLp.toLp 2 (((k : ℂ) * μ ^ (k - 1)) • v) -
            (WithLp.toLp 2 (μ ^ k • z) + WithLp.toLp 2 (((k : ℂ) * μ ^ (k - 1)) • v)) =
            -(WithLp.toLp 2 (μ ^ k • z)) := by
          abel
        rw [hdiff, norm_neg, h1, h2] at htri
        have hsum : WithLp.toLp 2 (μ ^ k • z + ((k : ℂ) * μ ^ (k - 1)) • v) =
            WithLp.toLp 2 (μ ^ k • z) + WithLp.toLp 2 (((k : ℂ) * μ ^ (k - 1)) • v) := rfl
        rw [hsum]
        linarith
      have hb := hcbound z k
      nlinarith [norm_nonneg (WithLp.toLp 2 z)]
  · rintro ⟨hle, hunit⟩
    let e_std : MultiIdx J → (MultiIdx J → ℂ) := fun i ↦ Pi.single i 1
    have he_mem : ∀ i : MultiIdx J, e_std i ∈ ⨆ μ : ℂ, f.maxGenEigenspace μ := by
      intro i
      rw [Module.End.iSup_maxGenEigenspace_eq_top f]
      trivial
    have hss_eq : ∀ μ : ℂ, ‖μ‖ = 1 → Module.End.eigenspace f μ = f.maxGenEigenspace μ := by
      intro μ hμ1
      by_cases heig : IsTensorEigenvalue A μ
      · have hfr : f.charpoly.rootMultiplicity μ = Module.finrank ℂ (Module.End.eigenspace f μ) :=
          hunit μ heig hμ1
        rw [← LinearMap.finrank_maxGenEigenspace_eq] at hfr
        have hle_sub : Module.End.eigenspace f μ ≤ f.maxGenEigenspace μ :=
          f.genEigenspace_le_maximal μ 1
        exact Submodule.eq_of_le_of_finrank_eq hle_sub (by linarith)
      · have hnot : ¬ f.HasEigenvalue μ := fun he ↦ heig ((hmem_iff μ).mpr he)
        have hbot : f.maxGenEigenspace μ = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro x hx
          by_contra hx0
          obtain ⟨d, hd⟩ := (Module.End.mem_maxGenEigenspace f μ x).mp hx
          have hgen : f.HasGenEigenvalue μ d := by
            rw [Module.End.hasGenEigenvalue_iff, ne_eq, Submodule.eq_bot_iff]
            intro hbotd
            exact hx0 (hbotd x ((Module.End.mem_genEigenspace_nat (f := f) (μ := μ) (k := d)).mpr
              (LinearMap.mem_ker.mpr hd)))
          exact hnot (Module.End.hasEigenvalue_of_hasGenEigenvalue hgen)
        have hle_bot : Module.End.eigenspace f μ ≤ ⊥ :=
          (f.genEigenspace_le_maximal μ 1).trans (le_of_eq hbot)
        have hbot_eig : Module.End.eigenspace f μ = ⊥ := le_antisymm hle_bot bot_le
        rw [hbot_eig, hbot]
    have hbasis_bound : ∀ i : MultiIdx J, ∃ Cᵢ : ℝ, 0 ≤ Cᵢ ∧
        ∀ k : ℕ, ‖(f ^ k) (e_std i)‖ ≤ Cᵢ := by
      intro i
      have hP : ∃ Cₓ : ℝ, 0 ≤ Cₓ ∧ ∀ k : ℕ, ‖(f ^ k) (e_std i)‖ ≤ Cₓ := by
        refine Submodule.iSup_induction (p := fun μ ↦ f.maxGenEigenspace μ)
          (motive := fun x ↦ ∃ Cₓ : ℝ, 0 ≤ Cₓ ∧ ∀ k : ℕ, ‖(f ^ k) x‖ ≤ Cₓ)
          (he_mem i) (fun μ x hx ↦ ?_) ⟨0, le_rfl, fun _ ↦ by simp⟩
          (fun _ _ ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩ ↦
            ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun k ↦ by
              rw [map_add]
              exact (norm_add_le _ _).trans (add_le_add (h1 k) (h2 k))⟩)
        by_cases hμ_eig : IsTensorEigenvalue A μ
        · exact bound_on_maxGenEigenspace (hle μ hμ_eig) (hss_eq μ) hx
        · have hnot : ¬ f.HasEigenvalue μ := fun he ↦ hμ_eig ((hmem_iff μ).mpr he)
          have hx0 : x = 0 := by
            by_contra hxne
            obtain ⟨d, hd⟩ := (Module.End.mem_maxGenEigenspace f μ x).mp hx
            have hgen : f.HasGenEigenvalue μ d := by
              rw [Module.End.hasGenEigenvalue_iff, ne_eq, Submodule.eq_bot_iff]
              intro hbotd
              exact hxne (hbotd x ((Module.End.mem_genEigenspace_nat (f := f) (μ := μ) (k := d)).mpr
                (LinearMap.mem_ker.mpr hd)))
            exact hnot (Module.End.hasEigenvalue_of_hasGenEigenvalue hgen)
          exact ⟨0, le_rfl, fun k ↦ by simp [hx0]⟩
      exact hP
    choose C_i hC_nonneg hC_bd using hbasis_bound
    let κ₀ : ℝ := ∑ i : MultiIdx J, C_i i
    let nCard : ℝ := Real.sqrt (Fintype.card (MultiIdx J))
    refine ⟨nCard * κ₀ + 1, by
      have : 0 ≤ κ₀ := Finset.sum_nonneg fun i _ ↦ hC_nonneg i
      positivity, fun X₀ k ↦ ?_⟩
    have hX₀_eq : (Complex.ofReal ∘ X₀) = ∑ i : MultiIdx J, (X₀ i : ℂ) • e_std i := by
      ext j
      simp [e_std, Pi.single_apply]
    have htoLp_le : ∀ w : MultiIdx J → ℂ, ‖WithLp.toLp 2 w‖ ≤ nCard * ‖w‖ := by
      intro w
      rw [EuclideanSpace.norm_eq]
      calc
        Real.sqrt (∑ j : MultiIdx J, ‖w j‖ ^ 2)
            ≤ Real.sqrt (∑ _j : MultiIdx J, ‖w‖ ^ 2) := by
              refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) 2
        _ = Real.sqrt ((Fintype.card (MultiIdx J) : ℝ) * ‖w‖ ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = nCard * ‖w‖ := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hpi_le : ‖(f ^ k) (Complex.ofReal ∘ X₀)‖ ≤ κ₀ * ‖WithLp.toLp 2 X₀‖ := by
      have hfX₀' : (f ^ k) (Complex.ofReal ∘ X₀) =
          ∑ i : MultiIdx J, (X₀ i : ℂ) • (f ^ k) (e_std i) := by
        rw [hX₀_eq, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      rw [hfX₀']
      calc
        ‖∑ i : MultiIdx J, (X₀ i : ℂ) • (f ^ k) (e_std i)‖
            ≤ ∑ i : MultiIdx J, ‖(X₀ i : ℂ) • (f ^ k) (e_std i)‖ := norm_sum_le _ _
        _ = ∑ i : MultiIdx J, |X₀ i| * ‖(f ^ k) (e_std i)‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ i : MultiIdx J, ‖WithLp.toLp 2 X₀‖ * C_i i := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ (hC_bd i k) (norm_nonneg _)
                (norm_nonneg _)
              have hsq : |X₀ i| ^ 2 ≤ ∑ j : MultiIdx J, ‖X₀ j‖ ^ 2 := by
                simpa [Real.norm_eq_abs] using
                  Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖X₀ j‖) (Finset.mem_univ i)
              rw [EuclideanSpace.norm_eq]
              exact (Real.sqrt_sq (abs_nonneg _)).symm ▸ Real.sqrt_le_sqrt hsq
        _ = κ₀ * ‖WithLp.toLp 2 X₀‖ := by rw [← Finset.mul_sum, mul_comm]
    calc
      ‖WithLp.toLp 2 ((A ^ k) *ᵥ X₀)‖
          = ‖WithLp.toLp 2 (Complex.ofReal ∘ ((A ^ k) *ᵥ X₀))‖ := (toLp_real_eq_complex _).symm
      _ ≤ nCard * ‖Complex.ofReal ∘ ((A ^ k) *ᵥ X₀)‖ := htoLp_le _
      _ = nCard * ‖(f ^ k) (Complex.ofReal ∘ X₀)‖ := by
            congr 1
            rw [hpow_apply, hmap_pow]
            congr 1
            ext j
            simp [Matrix.mulVec, dotProduct]
      _ ≤ nCard * (κ₀ * ‖WithLp.toLp 2 X₀‖) := mul_le_mul_of_nonneg_left hpi_le (Real.sqrt_nonneg _)
      _ ≤ (nCard * κ₀ + 1) * ‖WithLp.toLp 2 X₀‖ := by
            rw [← mul_assoc]
            nlinarith [norm_nonneg (WithLp.toLp 2 X₀)]

/-- Counterexample on fourth-order `2 × 2 × 2 × 2` tensors separating Lyapunov stability from
asymptotic stability: the identity state tensor `A = 1` satisfies uniform trajectory boundedness
(`IsLyapunovStable A`), yet fails asymptotic convergence `(A ^ k) *ᵥ X₀ → 0`. -/
theorem def7_swapped_labels_counterexample :
    ∃ A : Tensor ![2, 2] ![2, 2] ℝ, IsLyapunovStable A ∧ ¬ IsAsymptoticallyStable A := by
  refine ⟨1, ⟨1, zero_lt_one, fun X₀ k ↦ by simp⟩, fun h ↦ ?_⟩
  let x₀ : StateTensor ![2, 2] ℝ := fun _ ↦ 1
  let z0 : MultiIdx ![2, 2] := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
  have hlim := tendsto_pi_nhds.mp (h x₀) z0
  have hconst : (fun k : ℕ ↦ ((1 : Tensor ![2, 2] ![2, 2] ℝ) ^ k *ᵥ x₀) z0) =
      fun _ ↦ (1 : ℝ) := by
    ext k; simp [x₀]
  rw [hconst] at hlim
  simp only [Pi.zero_apply] at hlim
  exact zero_ne_one
    (tendsto_nhds_unique hlim (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))

/-- Counterexample showing that requiring equal algebraic and geometric multiplicity only for
eigenvalue `1` does not suffice for Lyapunov stability: a `2×1×2×1` Jordan block for `-1` has
`-1` as its sole complex eigenvalue (hence `‖μ‖ ≤ 1` holds and the `μ = 1` condition is
vacuously satisfied), yet its trajectories grow linearly in norm. -/
theorem prop5_part1_eigenvalue_one_counterexample :
    ∃ A : Tensor ![2, 1] ![2, 1] ℝ,
      (∀ μ : ℂ, IsTensorEigenvalue A μ → ‖μ‖ ≤ 1) ∧
      (∀ μ : ℂ, IsTensorEigenvalue A μ → μ = 1 →
        (Matrix.toLin' (A.map Complex.ofRealHom)).charpoly.rootMultiplicity μ =
          Module.finrank ℂ
            (Module.End.eigenspace (Matrix.toLin' (A.map Complex.ofRealHom)) μ)) ∧
      ¬ IsLyapunovStable A := by
  let M : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then -1 else if p.1 = 0 ∧ q.1 = 1 then 1 else 0
  let A : Tensor ![2, 1] ![2, 1] ℝ :=
    M.submatrix (fun i ↦ (i 0, i 1)) (fun j ↦ (j 0, j 1))
  let idx0 : MultiIdx ![2, 1] := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
  let idx1 : MultiIdx ![2, 1] := fun i ↦ ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide⟩
  have hz0 : idx0 0 = (0 : Fin 2) := Fin.ext rfl
  have hz1 : idx1 0 = (1 : Fin 2) := Fin.ext rfl
  have hmem : ∀ j : MultiIdx ![2, 1], j = idx0 ∨ j = idx1 := fun j ↦ by
    have hj1 : (j 1 : ℕ) = 0 := Nat.lt_one_iff.mp (j 1).isLt
    have hj0_lt : (j 0 : ℕ) < 2 := (j 0).isLt
    by_cases hj0 : (j 0 : ℕ) = 0
    · left; funext k; apply Fin.ext; fin_cases k
      · exact hj0
      · exact hj1
    · right; funext k; apply Fin.ext; fin_cases k
      · change (j 0 : ℕ) = 1
        omega
      · exact hj1
  have hne : idx0 ≠ idx1 := fun h ↦ by
    have h01 := congrArg Fin.val (congrFun h 0)
    change 0 = 1 at h01
    omega
  have huniv : (Finset.univ : Finset (MultiIdx ![2, 1])) = {idx0, idx1} := by
    ext j; simp [hmem j]
  have heig : ∀ μ : ℂ, IsTensorEigenvalue A μ → μ = -1 := by
    intro μ hμ
    rw [isTensorEigenvalue_iff_mem_spectrum, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    rcases hμ with ⟨x, hx0, hAx⟩
    have hrow0 : -x idx0 + x idx1 = μ * x idx0 := by
      have h := congrFun hAx idx0
      rw [Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hne] at h
      simpa [A, M, idx0, idx1] using h
    have hrow1 : -x idx1 = μ * x idx1 := by
      have h := congrFun hAx idx1
      rw [Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hne] at h
      simpa [A, M, idx0, idx1] using h
    by_contra hmu
    have hmu1 : μ + 1 ≠ 0 := fun h ↦ hmu (eq_neg_of_add_eq_zero_left h)
    have hx1 : x idx1 = 0 := by
      have h0 : (μ + 1) * x idx1 = 0 := by linear_combination -hrow1
      exact (mul_eq_zero.mp h0).resolve_left hmu1
    have hx0' : x idx0 = 0 := by
      have h0 : (μ + 1) * x idx0 = 0 := by linear_combination -hrow0 + hx1
      exact (mul_eq_zero.mp h0).resolve_left hmu1
    apply hx0
    ext j
    rcases hmem j with rfl | rfl <;> assumption
  refine ⟨A, fun μ hμ ↦ by rw [heig μ hμ]; simp, fun μ hμ h1 ↦ ?_, ?_⟩
  · exfalso
    have hneg := heig μ hμ
    rw [h1] at hneg
    norm_num at hneg
  · rintro ⟨κ, hκ, hbound⟩
    classical
    let x₀ : StateTensor ![2, 1] ℝ := Pi.single idx1 1
    have hA00 : A idx0 idx0 = -1 := by simp [A, M, hz0]
    have hA01 : A idx0 idx1 = 1 := by simp [A, M, hz0, hz1]
    have hA10 : A idx1 idx0 = 0 := by simp [A, M, hz0, hz1]
    have hA11 : A idx1 idx1 = -1 := by simp [A, M, hz1]
    have hpow : ∀ k : ℕ, ((A ^ k) *ᵥ x₀) idx0 = -(k : ℝ) * (-1 : ℝ) ^ k ∧
        ((A ^ k) *ᵥ x₀) idx1 = (-1 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp [x₀, hne]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        change (A *ᵥ ((A ^ k) *ᵥ x₀)) idx0 = _ ∧ (A *ᵥ ((A ^ k) *ᵥ x₀)) idx1 = _
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, huniv,
          Finset.sum_pair hne, Finset.sum_pair hne, hA00, hA01, hA10, hA11, ih.1, ih.2]
        constructor <;> (push_cast; ring)
    obtain ⟨k, hk⟩ := exists_nat_gt (κ * ‖WithLp.toLp 2 x₀‖)
    have hnorm_k : (k : ℝ) ≤ ‖WithLp.toLp 2 ((A ^ k) *ᵥ x₀)‖ := by
      have hcoord : ‖((A ^ k) *ᵥ x₀) idx0‖ ≤ ‖WithLp.toLp 2 ((A ^ k) *ᵥ x₀)‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 ((A ^ k) *ᵥ x₀)) idx0
      rw [(hpow k).1, Real.norm_eq_abs, abs_mul, abs_neg, abs_pow] at hcoord
      simpa using hcoord
    linarith [hbound x₀ k]

/-! ### 3. Reachability and Observability Gramians (Definitions 8–9) -/

/-- Finite-horizon reachability Gramian
`P_d(k₀, k₁) = ∑_{k=k₀}^{k₁-1} A^{k₁-k-1} * B * Bᵀ * (A^{k₁-k-1})ᵀ`. -/
def reachGramianFin {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) : Tensor J J ℝ :=
  ∑ k ∈ Finset.Ico k₀ k₁,
    (sys.A ^ (k₁ - k - 1)) * sys.B * sys.Bᵀ * (sys.A ^ (k₁ - k - 1))ᵀ

/-- Finite-horizon observability Gramian
`Q_d(k₀, k₁) = ∑_{k=k₀}^{k₁-1} (A^{k₁-k-1})ᵀ * Cᵀ * C * A^{k₁-k-1}`. -/
def obsGramianFin {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) : Tensor J J ℝ :=
  ∑ k ∈ Finset.Ico k₀ k₁,
    (sys.A ^ (k₁ - k - 1))ᵀ * sys.Cᵀ * sys.C * (sys.A ^ (k₁ - k - 1))

/-- Infinite-horizon **reachability Gramian** `P_d = ∑' k, A^k * (B * Bᵀ) * (A^k)ᵀ`. -/
noncomputable def MLTISystem.reachGramian {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) : Tensor J J ℝ :=
  Matrix.steinSeries sys.Aᵀ (sys.B * sys.Bᵀ)

/-- Infinite-horizon **observability Gramian** `Q_d = ∑' k, (A^k)ᵀ * (Cᵀ * C) * A^k`. -/
noncomputable def MLTISystem.obsGramian {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) : Tensor J J ℝ :=
  Matrix.steinSeries sys.A (sys.Cᵀ * sys.C)

private lemma isSchurStable_of_isAsymptoticallyStable {N : ℕ} {J : Fin N → ℕ}
    {A : Tensor J J ℝ} (hstab : IsAsymptoticallyStable A) : A.IsSchurStable := by
  have hS : (psiUnfold J J ℝ A).IsSchurStable :=
    (isAsymptoticallyStable_iff_psiUnfold_isSchurStable A).mp hstab
  rw [Matrix.isSchurStable_iff]
  have hpow : ∀ k : ℕ, A ^ k = (psiUnfold J J ℝ).symm ((psiUnfold J J ℝ A) ^ k) := by
    intro k
    apply (psiUnfold J J ℝ).injective
    rw [(psiUnfold J J ℝ).apply_symm_apply, psiUnfold_pow]
  simp_rw [hpow]
  have hcont : Continuous ((psiUnfold J J ℝ).symm :
      Matrix (Fin (∏ i, J i)) (Fin (∏ i, J i)) ℝ → Tensor J J ℝ) :=
    LinearMap.continuous_of_finiteDimensional (psiUnfold J J ℝ).symm.toLinearMap
  have hlim := (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hS)
  simpa only [Function.comp_def, map_zero] using hlim

/-- Under asymptotic stability (`IsAsymptoticallyStable A`), the infinite-horizon reachability
Gramian satisfies and uniquely solves the discrete Lyapunov/Stein equation
`P - A * P * Aᵀ = B * Bᵀ`. -/
theorem reachGramian_stein_eq {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    {sys : MLTISystem J K I} (hstab : IsAsymptoticallyStable sys.A) :
    sys.reachGramian - sys.A * sys.reachGramian * sys.Aᵀ = sys.B * sys.Bᵀ ∧
      ∀ P : Tensor J J ℝ, P - sys.A * P * sys.Aᵀ = sys.B * sys.Bᵀ → P = sys.reachGramian := by
  have hST := (isSchurStable_of_isAsymptoticallyStable hstab).transpose
  refine ⟨?_, fun P hP ↦ ?_⟩
  · simpa [MLTISystem.reachGramian, Matrix.steinLinearMap_apply] using
      hST.steinLinearMap_steinSeries (sys.B * sys.Bᵀ)
  · exact hST.eq_steinSeries_of_steinLinearMap_eq (by simpa [Matrix.steinLinearMap_apply] using hP)

/-- Under asymptotic stability (`IsAsymptoticallyStable A`), the infinite-horizon observability
Gramian satisfies and uniquely solves the discrete Lyapunov/Stein equation
`Q - Aᵀ * Q * A = Cᵀ * C`. -/
theorem obsGramian_stein_eq {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    {sys : MLTISystem J K I} (hstab : IsAsymptoticallyStable sys.A) :
    sys.obsGramian - sys.Aᵀ * sys.obsGramian * sys.A = sys.Cᵀ * sys.C ∧
      ∀ Q : Tensor J J ℝ, Q - sys.Aᵀ * Q * sys.A = sys.Cᵀ * sys.C → Q = sys.obsGramian := by
  have hSA := isSchurStable_of_isAsymptoticallyStable hstab
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · simpa [MLTISystem.obsGramian, Matrix.steinLinearMap_apply] using
      hSA.steinLinearMap_steinSeries (sys.Cᵀ * sys.C)
  · exact hSA.eq_steinSeries_of_steinLinearMap_eq (by simpa [Matrix.steinLinearMap_apply] using hQ)

/-- Bridge identifying the finite-horizon tensor reachability Gramian `reachGramianFin sys 0 N`
with `Matrix.controllabilityGramian sys.A sys.B N`. -/
theorem reachGramianFin_eq_controllabilityGramian {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (H : ℕ) :
    reachGramianFin sys 0 H = Matrix.controllabilityGramian sys.A sys.B H := by
  unfold reachGramianFin
  rw [Nat.Ico_zero_eq_range, Matrix.controllabilityGramian_eq_sum_mul_transpose_pow,
    ← Finset.sum_range_reflect (fun k ↦ sys.A ^ k * sys.B * sys.Bᵀ * (sys.Aᵀ ^ k)) H]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_pow, show H - k - 1 = H - 1 - k by omega]

/-- Bridge identifying the finite-horizon tensor observability Gramian `obsGramianFin sys 0 N`
with `Matrix.observabilityGramian sys.A sys.C N`. -/
theorem obsGramianFin_eq_observabilityGramian {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (H : ℕ) :
    obsGramianFin sys 0 H = Matrix.observabilityGramian sys.A sys.C H := by
  unfold obsGramianFin
  rw [Nat.Ico_zero_eq_range, Matrix.observabilityGramian_eq_sum_transpose_pow_mul,
    ← Finset.sum_range_reflect (fun k ↦ (sys.Aᵀ ^ k) * sys.Cᵀ * sys.C * sys.A ^ k) H]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_pow, show H - k - 1 = H - 1 - k by omega]

/-- Unfolding `Ψ` maps `reachGramianFin sys 0 H` to the unfolded matrix controllability Gramian. -/
theorem psiUnfold_reachGramianFin {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (H : ℕ) :
    psiUnfold J J ℝ (reachGramianFin sys 0 H) =
      Matrix.controllabilityGramian (psiUnfold J J ℝ sys.A) (psiUnfold J K ℝ sys.B) H := by
  rw [reachGramianFin_eq_controllabilityGramian sys H, Matrix.controllabilityGramian_def,
    Matrix.controllabilityGramian_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [psiUnfold_mul, psiUnfold_transpose, psiUnfold_mul, psiUnfold_pow]

/-- Unfolding `Ψ` maps `obsGramianFin sys 0 H` to the unfolded matrix observability Gramian. -/
theorem psiUnfold_obsGramianFin {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (H : ℕ) :
    psiUnfold J J ℝ (obsGramianFin sys 0 H) =
      Matrix.observabilityGramian (psiUnfold J J ℝ sys.A) (psiUnfold I J ℝ sys.C) H := by
  rw [obsGramianFin_eq_observabilityGramian sys H, Matrix.observabilityGramian_def,
    Matrix.observabilityGramian_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [psiUnfold_mul, psiUnfold_transpose, psiUnfold_mul, psiUnfold_pow]

/-- Every finite-horizon reachability Gramian `reachGramianFin sys 0 H` is positive semidefinite. -/
theorem posSemidef_reachGramianFin {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (H : ℕ) : (reachGramianFin sys 0 H).PosSemidef := by
  rw [reachGramianFin_eq_controllabilityGramian]
  exact Matrix.posSemidef_controllabilityGramian sys.A sys.B H

/-- Every finite-horizon observability Gramian `obsGramianFin sys 0 H` is positive semidefinite. -/
theorem posSemidef_obsGramianFin {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (H : ℕ) : (obsGramianFin sys 0 H).PosSemidef := by
  rw [obsGramianFin_eq_observabilityGramian]
  exact Matrix.posSemidef_observabilityGramian sys.A sys.C H

/-- Under asymptotic stability, the infinite-horizon reachability Gramian is positive semidefinite.
-/
theorem posSemidef_reachGramian {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    {sys : MLTISystem J K I} (hstab : IsAsymptoticallyStable sys.A) :
    sys.reachGramian.PosSemidef := by
  have hST := (isSchurStable_of_isAsymptoticallyStable hstab).transpose
  exact hST.posSemidef_steinSeries (Matrix.posSemidef_self_mul_conjTranspose sys.B)

/-- Under asymptotic stability, the infinite-horizon observability Gramian is positive semidefinite.
-/
theorem posSemidef_obsGramian {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    {sys : MLTISystem J K I} (hstab : IsAsymptoticallyStable sys.A) :
    sys.obsGramian.PosSemidef := by
  have hSA := isSchurStable_of_isAsymptoticallyStable hstab
  exact hSA.posSemidef_steinSeries (Matrix.posSemidef_conjTranspose_mul_self sys.C)

private lemma steinSeries_sub_range_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℝ} (hA : A.IsSchurStable) (hQ : Q.PosSemidef) (H : ℕ) :
    (Matrix.steinSeries A Q - ∑ k ∈ Finset.range H, (Aᵀ ^ k) * Q * (A ^ k)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hlim : Tendsto (fun P : ℕ ↦
      (∑ k ∈ Finset.range (P + H), (Aᵀ ^ k) * Q * (A ^ k)) -
        ∑ k ∈ Finset.range H, (Aᵀ ^ k) * Q * (A ^ k)) atTop
      (𝓝 (Matrix.steinSeries A Q - ∑ k ∈ Finset.range H, (Aᵀ ^ k) * Q * (A ^ k))) :=
    ((hA.hasSum_steinSeries Q).tendsto_sum_nat.comp (tendsto_add_atTop_nat H)).sub_const _
  have hsum_psd : ∀ m : ℕ, (∑ k ∈ Finset.range m, (Aᵀ ^ k) * Q * (A ^ k)).PosSemidef := by
    intro m
    refine Matrix.posSemidef_sum _ fun k _ ↦ ?_
    rw [← Matrix.transpose_pow, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQ.conjTranspose_mul_mul_same (A ^ k)
  refine ⟨(Matrix.isHermitian_iff_isSymm.mpr (hA.isSymm_steinSeries hQ.isHermitian)).sub
    (hsum_psd H).isHermitian, fun x ↦ ?_⟩
  have hcont : Continuous fun M : Matrix n n ℝ ↦ star x ⬝ᵥ (M *ᵥ x) := by fun_prop
  refine ge_of_tendsto ((hcont.tendsto _).comp hlim) (Eventually.of_forall fun P ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [add_comm P H, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right H P), add_sub_cancel_left]
  refine (Matrix.posSemidef_sum _ fun k _ ↦ ?_).dotProduct_mulVec_nonneg x
  rw [← Matrix.transpose_pow, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hQ.conjTranspose_mul_mul_same (A ^ k)

/-- Under asymptotic stability and controllability (`Matrix.IsControllable sys.A sys.B`), the
infinite-horizon reachability Gramian `sys.reachGramian` is positive definite. -/
theorem reachGramian_posDef_of_isControllable {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} {sys : MLTISystem J K I} (hstab : IsAsymptoticallyStable sys.A)
    (hctrl : Matrix.IsControllable sys.A sys.B) : sys.reachGramian.PosDef := by
  have hST := (isSchurStable_of_isAsymptoticallyStable hstab).transpose
  let H := Fintype.card (MultiIdx J)
  have hgram : (Matrix.controllabilityGramian sys.A sys.B H).PosDef :=
    Matrix.isControllable_iff_posDef_controllabilityGramian_card.mp hctrl
  have hsub : (sys.reachGramian - Matrix.controllabilityGramian sys.A sys.B H).PosSemidef := by
    have heq : Matrix.controllabilityGramian sys.A sys.B H =
        ∑ k ∈ Finset.range H, ((sys.Aᵀ)ᵀ ^ k) * (sys.B * sys.Bᵀ) * (sys.Aᵀ ^ k) := by
      rw [Matrix.controllabilityGramian_eq_sum_mul_transpose_pow]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [heq]
    exact steinSeries_sub_range_posSemidef hST (Matrix.posSemidef_self_mul_conjTranspose sys.B) H
  exact Matrix.posDef_of_posDef_of_posSemidef_sub hgram hsub

/-- Under asymptotic stability and observability (`Matrix.IsObservable sys.A sys.C`), the
infinite-horizon observability Gramian `sys.obsGramian` is positive definite. -/
theorem obsGramian_posDef_of_isObservable {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} {sys : MLTISystem J K I} (hstab : IsAsymptoticallyStable sys.A)
    (hobs : Matrix.IsObservable sys.A sys.C) : sys.obsGramian.PosDef := by
  have hSA := isSchurStable_of_isAsymptoticallyStable hstab
  let H := Fintype.card (MultiIdx J)
  have hgram : (Matrix.observabilityGramian sys.A sys.C H).PosDef :=
    Matrix.isObservable_iff_posDef_observabilityGramian_card.mp hobs
  have hsub : (sys.obsGramian - Matrix.observabilityGramian sys.A sys.C H).PosSemidef := by
    have heq : Matrix.observabilityGramian sys.A sys.C H =
        ∑ k ∈ Finset.range H, (sys.Aᵀ ^ k) * (sys.Cᵀ * sys.C) * (sys.A ^ k) := by
      rw [Matrix.observabilityGramian_eq_sum_transpose_pow_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.mul_assoc]
    rw [heq]
    exact steinSeries_sub_range_posSemidef hSA (Matrix.posSemidef_conjTranspose_mul_self sys.C) H
  exact Matrix.posDef_of_posDef_of_posSemidef_sub hgram hsub

/-- Finite-horizon reachability on `[k₀, k₁]` (Definition 8): the pair `(A, B)` is reachable on
`[k₀, k₁]` iff `reachGramianFin sys k₀ k₁` is positive definite (symmetric positive-definite). -/
def IsReachableOn {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) : Prop :=
  (reachGramianFin sys k₀ k₁).PosDef

theorem isReachableOn_def {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    IsReachableOn sys k₀ k₁ ↔ (reachGramianFin sys k₀ k₁).PosDef := by rfl

/-- Finite-horizon observability on `[k₀, k₁]` (Definition 9): the pair `(A, C)` is observable on
`[k₀, k₁]` iff `obsGramianFin sys k₀ k₁` is positive definite (symmetric positive-definite). -/
def IsObservableOn {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) : Prop :=
  (obsGramianFin sys k₀ k₁).PosDef

theorem isObservableOn_def {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    IsObservableOn sys k₀ k₁ ↔ (obsGramianFin sys k₀ k₁).PosDef := by rfl

/-- Shift invariance of the finite-horizon reachability Gramian:
`P_d(k₀, k₁) = P_d(0, k₁ - k₀)`. -/
theorem reachGramianFin_eq_zero_sub {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    reachGramianFin sys k₀ k₁ = reachGramianFin sys 0 (k₁ - k₀) := by
  unfold reachGramianFin
  rw [Nat.Ico_zero_eq_range]
  refine Finset.sum_bij (fun k _ ↦ k - k₀)
    (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
    (fun k₁' hk₁' k₂' hk₂' h ↦ by rw [Finset.mem_Ico] at hk₁' hk₂'; omega)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact ⟨k₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left k₀ j⟩)
    (fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      rw [show k₁ - k₀ - (k - k₀) - 1 = k₁ - k - 1 by omega])

/-- Shift invariance of the finite-horizon observability Gramian:
`Q_d(k₀, k₁) = Q_d(0, k₁ - k₀)`. -/
theorem obsGramianFin_eq_zero_sub {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    obsGramianFin sys k₀ k₁ = obsGramianFin sys 0 (k₁ - k₀) := by
  unfold obsGramianFin
  rw [Nat.Ico_zero_eq_range]
  refine Finset.sum_bij (fun k _ ↦ k - k₀)
    (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
    (fun k₁' hk₁' k₂' hk₂' h ↦ by rw [Finset.mem_Ico] at hk₁' hk₂'; omega)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact ⟨k₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left k₀ j⟩)
    (fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      rw [show k₁ - k₀ - (k - k₀) - 1 = k₁ - k - 1 by omega])

/-- Positive semidefiniteness of `reachGramianFin sys k₀ k₁` for arbitrary `[k₀, k₁]`. -/
theorem posSemidef_reachGramianFin_general {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    (reachGramianFin sys k₀ k₁).PosSemidef := by
  rw [reachGramianFin_eq_zero_sub]
  exact posSemidef_reachGramianFin sys (k₁ - k₀)

/-- Positive semidefiniteness of `obsGramianFin sys k₀ k₁` for arbitrary `[k₀, k₁]`. -/
theorem posSemidef_obsGramianFin_general {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    (obsGramianFin sys k₀ k₁).PosSemidef := by
  rw [obsGramianFin_eq_zero_sub]
  exact posSemidef_obsGramianFin sys (k₁ - k₀)

/-- Unfolding `Ψ` maps `reachGramianFin sys k₀ k₁` to the unfolded controllability Gramian on
`[0, k₁ - k₀]`. -/
theorem psiUnfold_reachGramianFin_general {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    psiUnfold J J ℝ (reachGramianFin sys k₀ k₁) =
      Matrix.controllabilityGramian (psiUnfold J J ℝ sys.A) (psiUnfold J K ℝ sys.B)
        (k₁ - k₀) := by
  rw [reachGramianFin_eq_zero_sub sys k₀ k₁, psiUnfold_reachGramianFin sys]

/-- Unfolding `Ψ` maps `obsGramianFin sys k₀ k₁` to the unfolded observability Gramian on
`[0, k₁ - k₀]`. -/
theorem psiUnfold_obsGramianFin_general {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    psiUnfold J J ℝ (obsGramianFin sys k₀ k₁) =
      Matrix.observabilityGramian (psiUnfold J J ℝ sys.A) (psiUnfold I J ℝ sys.C)
        (k₁ - k₀) := by
  rw [obsGramianFin_eq_zero_sub sys k₀ k₁, psiUnfold_obsGramianFin sys]

private lemma posDef_iff_posDef_psiUnfold {N : ℕ} {J : Fin N → ℕ} (P : Tensor J J ℝ) :
    P.PosDef ↔ (psiUnfold J J ℝ P).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  have hsymm : P.IsHermitian ↔ (psiUnfold J J ℝ P).IsHermitian := by
    simp only [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    constructor
    · intro h
      rw [← psiUnfold_transpose, h]
    · intro h
      apply (psiUnfold J J ℝ).injective
      rwa [psiUnfold_transpose]
  refine and_congr hsymm ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · let y : StateTensor J ℝ := (Matrix.colMajorVecEquiv ℝ J).symm x
    have hy : y ≠ 0 := fun hy0 ↦
      hx ((Matrix.colMajorVecEquiv ℝ J).symm.injective (by simpa [y] using hy0))
    have hdot : star x ⬝ᵥ (psiUnfold J J ℝ P *ᵥ x) = star y ⬝ᵥ (P *ᵥ y) := by
      have hxy : x = Matrix.colMajorVecEquiv ℝ J y :=
        ((Matrix.colMajorVecEquiv ℝ J).apply_symm_apply x).symm
      rw [hxy, ← psiUnfold_mulVec]
      simp only [star_trivial, dotProduct, Matrix.colMajorVecEquiv_apply]
      exact (Matrix.colMajorEquiv J).symm.sum_comp (fun i ↦ y i * (P *ᵥ y) i)
    rw [hdot]
    exact @h y hy
  · let y := Matrix.colMajorVecEquiv ℝ J x
    have hy : y ≠ 0 := fun hy0 ↦
      hx ((Matrix.colMajorVecEquiv ℝ J).injective (by simpa [y] using hy0))
    have hdot : star x ⬝ᵥ (P *ᵥ x) = star y ⬝ᵥ (psiUnfold J J ℝ P *ᵥ y) := by
      rw [← psiUnfold_mulVec]
      simp only [star_trivial, dotProduct, Matrix.colMajorVecEquiv_apply, y]
      exact ((Matrix.colMajorEquiv J).symm.sum_comp (fun i ↦ x i * (P *ᵥ x) i)).symm
    rw [hdot]
    exact @h y hy

/-- Reachability on `[k₀, k₁]` is equivalent to positive definiteness of the unfolded matrix
controllability Gramian on `[0, k₁ - k₀]`. -/
theorem isReachableOn_iff_psiUnfold {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    IsReachableOn sys k₀ k₁ ↔
      (Matrix.controllabilityGramian (psiUnfold J J ℝ sys.A) (psiUnfold J K ℝ sys.B)
        (k₁ - k₀)).PosDef := by
  rw [isReachableOn_def sys, posDef_iff_posDef_psiUnfold, psiUnfold_reachGramianFin_general sys]

/-- Observability on `[k₀, k₁]` is equivalent to positive definiteness of the unfolded matrix
observability Gramian on `[0, k₁ - k₀]`. -/
theorem isObservableOn_iff_psiUnfold {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    IsObservableOn sys k₀ k₁ ↔
      (Matrix.observabilityGramian (psiUnfold J J ℝ sys.A) (psiUnfold I J ℝ sys.C)
        (k₁ - k₀)).PosDef := by
  rw [isObservableOn_def sys, posDef_iff_posDef_psiUnfold, psiUnfold_obsGramianFin_general sys]

/-- Reachability on a horizon of length at least the state dimension is equivalent to
Kalman controllability `Matrix.IsControllable sys.A sys.B`. -/
theorem isReachableOn_iff_isControllable {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) {k₀ k₁ : ℕ}
    (hk : Fintype.card (MultiIdx J) ≤ k₁ - k₀) :
    IsReachableOn sys k₀ k₁ ↔ Matrix.IsControllable sys.A sys.B := by
  rw [isReachableOn_def, reachGramianFin_eq_zero_sub, reachGramianFin_eq_controllabilityGramian,
    Matrix.posDef_controllabilityGramian_iff, Matrix.reachableSubmoduleUpTo_eq_of_card_le hk,
    Matrix.isControllable_iff]

/-- Observability on a horizon of length at least the state dimension is equivalent to
Kalman observability `Matrix.IsObservable sys.A sys.C`. -/
theorem isObservableOn_iff_isObservable {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) {k₀ k₁ : ℕ}
    (hk : Fintype.card (MultiIdx J) ≤ k₁ - k₀) :
    IsObservableOn sys k₀ k₁ ↔ Matrix.IsObservable sys.A sys.C := by
  rw [isObservableOn_def sys, obsGramianFin_eq_zero_sub sys,
    obsGramianFin_eq_observabilityGramian sys,
    Matrix.posDef_observabilityGramian_iff, Matrix.unobservableSubmoduleUpTo_eq_of_card_le hk,
    Matrix.isObservable_iff]

/-- If `(A, B)` is reachable on `[k₀, k₁]`, every target state `X_target` is steered from any
initial state `X₀` in `k₁ - k₀` steps. -/
theorem exists_input_of_isReachableOn {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    {sys : MLTISystem J K I} {k₀ k₁ : ℕ} (hreach : IsReachableOn sys k₀ k₁)
    (X₀ X_target : StateTensor J ℝ) :
    ∃ u : ℕ → StateTensor K ℝ, discreteState sys X₀ u (k₁ - k₀) = X_target := by
  rw [isReachableOn_def, reachGramianFin_eq_zero_sub, reachGramianFin_eq_controllabilityGramian,
    Matrix.posDef_controllabilityGramian_iff] at hreach
  have hmem : X_target - (sys.A ^ (k₁ - k₀)) *ᵥ X₀ ∈
      Matrix.reachableSubmoduleUpTo sys.A sys.B (k₁ - k₀) := by
    rw [hreach]; trivial
  obtain ⟨u, hu⟩ := Matrix.mem_reachableSubmoduleUpTo_iff_exists_control.mp hmem
  refine ⟨u, ?_⟩
  have htraj := Matrix.controlTrajectory_eq_pow_add_sum sys.A sys.B 0 u (k₁ - k₀)
  simp only [Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec] at htraj
  rw [discreteState_eq, ← htraj, hu]
  abel

/-- Reachability on `[k₀, k₁]` is equivalent to steering every target state from the zero
initial state in `k₁ - k₀` steps. -/
theorem isReachableOn_iff_forall_exists_input {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    IsReachableOn sys k₀ k₁ ↔
      ∀ X_target : StateTensor J ℝ, ∃ u : ℕ → StateTensor K ℝ,
        discreteState sys 0 u (k₁ - k₀) = X_target := by
  constructor
  · intro hreach X_target
    exact exists_input_of_isReachableOn hreach 0 X_target
  · intro hsteer
    rw [isReachableOn_def, reachGramianFin_eq_zero_sub, reachGramianFin_eq_controllabilityGramian,
      Matrix.posDef_controllabilityGramian_iff, eq_top_iff]
    intro X_target _
    obtain ⟨u, hu⟩ := hsteer X_target
    rw [Matrix.mem_reachableSubmoduleUpTo_iff_exists_control]
    refine ⟨u, ?_⟩
    have htraj := Matrix.controlTrajectory_eq_pow_add_sum sys.A sys.B 0 u (k₁ - k₀)
    simp only [Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec] at htraj
    rw [discreteState_eq, Matrix.mulVec_zero, zero_add] at hu
    rwa [htraj]

/-- Energy identity for the finite-horizon observability Gramian:
`X₀ ⬝ᵥ Q_d(k₀, k₁) X₀ = ∑ j < k₁ - k₀, ‖Y_j(X₀, 0)‖₂²`. -/
theorem dotProduct_obsGramianFin_mulVec {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    (sys : MLTISystem J K I) (k₀ k₁ : ℕ) (X₀ : StateTensor J ℝ) :
    X₀ ⬝ᵥ (obsGramianFin sys k₀ k₁ *ᵥ X₀) =
      ∑ j ∈ Finset.range (k₁ - k₀),
        discreteOutput sys X₀ 0 j ⬝ᵥ discreteOutput sys X₀ 0 j := by
  rw [obsGramianFin_eq_zero_sub sys, obsGramianFin_eq_observabilityGramian sys,
    Matrix.dotProduct_observabilityGramian_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [discreteOutput, discreteState_eq, Matrix.mulVec_mulVec]

/-- Observability on `[k₀, k₁]` is equivalent to nonzero unforced outputs for every nonzero
initial state `X₀` on `0 ≤ j < k₁ - k₀`. -/
theorem isObservableOn_iff_exists_output_ne_zero {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    IsObservableOn sys k₀ k₁ ↔
      ∀ X₀ : StateTensor J ℝ, X₀ ≠ 0 →
        ∃ j < k₁ - k₀, discreteOutput sys X₀ 0 j ≠ 0 := by
  rw [isObservableOn_def, obsGramianFin_eq_zero_sub, obsGramianFin_eq_observabilityGramian,
    Matrix.posDef_observabilityGramian_iff, Submodule.eq_bot_iff]
  constructor
  · intro hobs X₀ hX₀
    by_contra! hall
    apply hX₀
    apply hobs
    rw [Matrix.mem_unobservableSubmoduleUpTo_iff]
    intro j hj
    simpa [discreteOutput, discreteState_eq, Matrix.mulVec_mulVec] using hall j hj
  · intro hnz X₀ hX₀
    by_contra h0
    obtain ⟨j, hj, hYj⟩ := hnz X₀ h0
    rw [Matrix.mem_unobservableSubmoduleUpTo_iff] at hX₀
    apply hYj
    simpa [discreteOutput, discreteState_eq, Matrix.mulVec_mulVec] using hX₀ j hj

/-- Observability on `[k₀, k₁]` is equivalent to vanishing unforced outputs on `j < k₁ - k₀`
forcing `X₀ = 0`. -/
theorem isObservableOn_iff_zero_output_imp_eq_zero {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ}
    {I : Fin L → ℕ} (sys : MLTISystem J K I) (k₀ k₁ : ℕ) :
    IsObservableOn sys k₀ k₁ ↔
      ∀ X₀ : StateTensor J ℝ, (∀ j < k₁ - k₀, discreteOutput sys X₀ 0 j = 0) → X₀ = 0 := by
  rw [isObservableOn_iff_exists_output_ne_zero]
  constructor
  · intro h X₀ hall
    by_contra hne
    obtain ⟨j, hj, hYj⟩ := h X₀ hne
    exact hYj (hall j hj)
  · intro h X₀ hne
    by_contra! hall
    exact hne (h X₀ hall)

/-- On an observable horizon `[k₀, k₁]`, identical input-output behavior over `k₁ - k₀` steps
forces equal initial states (`X₀ = X₀'`). -/
theorem eq_zero_of_isObservableOn {N M L : ℕ} {J : Fin N → ℕ} {K : Fin M → ℕ} {I : Fin L → ℕ}
    {sys : MLTISystem J K I} {k₀ k₁ : ℕ} (hobs : IsObservableOn sys k₀ k₁)
    {X₀ : StateTensor J ℝ} (hY : ∀ j < k₁ - k₀, discreteOutput sys X₀ 0 j = 0) :
    X₀ = 0 :=
  (isObservableOn_iff_zero_output_imp_eq_zero sys k₀ k₁).mp hobs X₀ hY

/-! ### 4. Fourth-Order MLTI Systems -/

/-- Fourth-order MLTI system `(A, B, C)` on `Tensor4` carriers. -/
@[ext]
structure MLTISystem4 (J₁ J₂ K₁ K₂ I₁ I₂ : ℕ) where
  /-- State tensor `A ∈ ℝ^{J₁ × J₂ × J₁ × J₂}`. -/
  A : Tensor4 J₁ J₂ J₁ J₂ ℝ
  /-- Input tensor `B ∈ ℝ^{J₁ × J₂ × K₁ × K₂}`. -/
  B : Tensor4 J₁ J₂ K₁ K₂ ℝ
  /-- Output tensor `C ∈ ℝ^{I₁ × I₂ × J₁ × J₂}`. -/
  C : Tensor4 I₁ I₂ J₁ J₂ ℝ

/-- Transfer function `F(s) = C * (s I - A)⁻¹ * B` of a 4th-order MLTI system. -/
@[expose] noncomputable def MLTISystem4.transfer {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (s : ℝ) : Tensor4 I₁ I₂ K₁ K₂ ℝ :=
  sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹ * sys.B

/-- Complex-frequency transfer function `F(s) = C * (s I - A)⁻¹ * B` of a 4th-order MLTI system. -/
@[expose] noncomputable def MLTISystem4.transferC {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (s : ℂ) : Tensor4 I₁ I₂ K₁ K₂ ℂ :=
  sys.C.map Complex.ofRealHom * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℂ) - sys.A.map Complex.ofRealHom)⁻¹ *
    sys.B.map Complex.ofRealHom

/-- Unfolding `Ψ` maps `MLTISystem4.transferC` to the unfolded complex matrix transfer function. -/
theorem psiUnfold4_transferC {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (s : ℂ) :
    psiUnfold4 I₁ I₂ K₁ K₂ ℂ (sys.transferC s) =
      psiUnfold4 I₁ I₂ J₁ J₂ ℂ (sys.C.map Complex.ofRealHom) *
        (s • (1 : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℂ) -
          psiUnfold4 J₁ J₂ J₁ J₂ ℂ (sys.A.map Complex.ofRealHom))⁻¹ *
        psiUnfold4 J₁ J₂ K₁ K₂ ℂ (sys.B.map Complex.ofRealHom) := by
  rw [MLTISystem4.transferC, psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_inv, map_sub, map_smul,
    psiUnfold4_one]

end Papers.arxiv_2305_09361
