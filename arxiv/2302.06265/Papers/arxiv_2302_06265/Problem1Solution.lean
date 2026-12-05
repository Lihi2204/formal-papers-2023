module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_06265.ObserverStability
public import PaperLib.Analysis.ODE.ControlBarrier

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Zero-Quaternion Non-Equilibrium and Complete Problem 1 Resolution

Lean 4 formalization of Theorem 1 Part (c)–(d) (`\label{Theorem:DREBounds}`, Appendix A.1(c)–(d))
and Problem 1 (`\label{prob:LeanAngleEstimation}`) in Nicola Mimmo and Matteo Zanzi,
*High-Performance Motorbike Lean Angle Estimation* (`arXiv:2302.06265`), proved unconditionally
under standard Lean axioms:

1. **Finite-horizon strict positive definiteness & dual Riccati equation (Theorem 1 Part (c))**:
   finite-horizon positive definiteness of $S(t)$ along arbitrary continuous trajectories without
   requiring UCO lower bounds or $\hat{q}(t) \ne 0$, the dual Riccati equation for
   $P_{22}(t) = (S(t)^{-1})_{22}$, singular-escape impossibility, and proof that $\hat{q} = 0$
   cannot be an EKF equilibrium manifold.
2. **Problem 1 resolution & moving witness (Theorem 1 Part (d) & Problem 1)**:
   `SolvesLeanAngleProblem`, wiring the pre-filter error decomposition, closed-loop EKF ISS, and
   repaired local Lipschitz roll extraction bound into `theorem1_solves_problem1`, together with
   the moving steady banked-turn witness `ekf_problem1_joint_witness`.

## Main declarations

- **Theorem 1 Part (c) & Appendix A.1(c) non-equilibrium at $\hat{q} = 0$**:
  `Papers.«arxiv-2302.06265».riccatiSol_posDef_on_Icc`,
  `Papers.«arxiv-2302.06265».hasDerivWithinAt_dualRiccatiBlock22`,
  `Papers.«arxiv-2302.06265».not_eq_zero_quat_equilibrium`,
  `Papers.«arxiv-2302.06265».not_eq_zero_quat_equilibrium_of_tunedProcCov`.
- **Problem 1 resolution & moving witness**:
  `Papers.«arxiv-2302.06265».SolvesLeanAngleProblem`,
  `Papers.«arxiv-2302.06265».solvesLeanAngleProblem_iff`,
  `Papers.«arxiv-2302.06265».theorem1_solves_problem1`,
  `Papers.«arxiv-2302.06265».ekf_problem1_joint_witness`.

## Source correspondence

- Section 2 (`\label{prob:LeanAngleEstimation}`, `\label{Theorem:DREBounds}`, lines 171–174,
  385–393): `SolvesLeanAngleProblem`, `theorem1_solves_problem1`.
- Appendix A.1(c)–(d) (`\label{sec:ProofOfTheorem1}`, lines 1248–1272):
  `riccatiSol_posDef_on_Icc`, `hasDerivWithinAt_dualRiccatiBlock22`,
  `not_eq_zero_quat_equilibrium`, `not_eq_zero_quat_equilibrium_of_tunedProcCov`,
  `theorem1_solves_problem1`.

## Formalization Notes

- Appendix A.1(d) (line 1271): `theorem1_solves_problem1` uses the repaired local Lipschitz roll
  error bound from `RollExtraction.lean` and `ObserverAnalysis.lean`; see
  `Papers/arxiv-2302.06265/README.md`.
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix InnerProductSpace Topology

private abbrev StateIdx := Fin 3 ⊕ Fin 4
private abbrev StateSpace := EuclideanSpace ℝ StateIdx

private lemma dot_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma dot_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u := by
  refine lt_of_le_of_ne (dot_self_nonneg u) fun h0 => hu (funext fun i => ?_)
  have hsq : u i ^ 2 ≤ u ⬝ᵥ u := by
    simpa [dotProduct, sq] using
      Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hsq.trans_eq h0.symm) (sq_nonneg _))

private lemma two_mul_dot_le_add_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    2 * (u ⬝ᵥ v) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
  have hnn : 0 ≤ (u - v) ⬝ᵥ (u - v) := dot_self_nonneg (u - v)
  have hid : (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
    simp only [dotProduct, Pi.sub_apply]
    have hsum : ∑ i : ι, (u i - v i) * (u i - v i) =
        ∑ i : ι, (u i * u i + v i * v i - 2 * (u i * v i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  linarith

private lemma quadForm_le_entryAbsSum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ u) ≤ (∑ i : ι, ∑ j : ι, |M i j|) * (u ⬝ᵥ u) := by
  have hu_le : ∀ i : ι, u i ^ 2 ≤ u ⬝ᵥ u := fun i => by
    simpa [dotProduct, sq] using
      Finset.single_le_sum (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ i)
  calc u ⬝ᵥ (M *ᵥ u)
      = ∑ i : ι, ∑ j : ι, M i j * (u i * u j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ∑ i : ι, ∑ j : ι, |M i j| * (u ⬝ᵥ u) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : M i j * (u i * u j) ≤ |M i j| * (|u i| * |u j|) := by
          calc M i j * (u i * u j) ≤ |M i j * (u i * u j)| := le_abs_self _
            _ = |M i j| * (|u i| * |u j|) := by rw [abs_mul, abs_mul]
        have h2 : |u i| * |u j| ≤ u ⬝ᵥ u := by
          have hsq : |u i| * |u j| ≤ (u i ^ 2 + u j ^ 2) / 2 := by
            nlinarith [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
          linarith [hu_le i, hu_le j]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (∑ i : ι, ∑ j : ι, |M i j|) * (u ⬝ᵥ u) := by
        simp_rw [← Finset.sum_mul]

private lemma continuousOn_vecEntry {ι : Type*} {f : ℝ → ι → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (i : ι) : ContinuousOn (fun t => f t i) s :=
  (continuous_apply i).comp_continuousOn hf

private lemma continuousOn_matEntry {ι₁ ι₂ : Type*} {f : ℝ → ι₁ → ι₂ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (i : ι₁) (j : ι₂) : ContinuousOn (fun t => f t i j) s :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

private lemma noiseGram_lower_zero {q0 : ℝ} (hq0 : 0 ≤ q0)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (xHat : Fin 3 ⊕ Fin 4 → ℝ) (v : Fin 3 ⊕ Fin 4 → ℝ) :
    q0 * (v ⬝ᵥ v) ≤
      v ⬝ᵥ ((observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) *ᵥ v) := by
  have hquad : v ⬝ᵥ ((observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) *ᵥ v) =
      ((observerNoiseMatrix xHat)ᵀ *ᵥ v) ⬝ᵥ (Q *ᵥ ((observerNoiseMatrix xHat)ᵀ *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hquad]
  let u := (observerNoiseMatrix xHat)ᵀ *ᵥ v
  have hu_inl : ∀ idx : Fin 3 ⊕ Fin 4, u (Sum.inl idx) = v idx := fun idx => by
    simp [u, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hu_ge : v ⬝ᵥ v ≤ u ⬝ᵥ u := by
    have hsplit : u ⬝ᵥ u = (u ∘ Sum.inl) ⬝ᵥ (u ∘ Sum.inl) + (u ∘ Sum.inr) ⬝ᵥ (u ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type]
    have h1 : (u ∘ Sum.inl) ⬝ᵥ (u ∘ Sum.inl) = v ⬝ᵥ v := by simp [dotProduct, hu_inl]
    linarith [dot_self_nonneg (u ∘ Sum.inr)]
  exact (mul_le_mul_of_nonneg_left hu_ge hq0).trans (hQ_lo u)

/-! ### Theorem 1 Part (c) & Appendix A.1(c): Non-equilibrium at $\hat{q} = 0$ -/

private def matToOpCLM : (StateIdx → StateIdx → ℝ) →L[ℝ] (StateSpace →L[ℝ] StateSpace) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ) (Matrix.of M)
      map_add' := fun M₁ M₂ => map_add (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ))
        (Matrix.of M₁) (Matrix.of M₂)
      map_smul' := fun r M => map_smul (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ))
        r (Matrix.of M) }

private lemma continuousOn_observerJacobian_loc {yg : ℝ → Fin 3 → ℝ} {xHat : ℝ → StateIdx → ℝ}
    {s : Set ℝ} (hyg : ContinuousOn yg s) (hxHat : ContinuousOn xHat s) :
    ContinuousOn (fun t i j => observerJacobian (yg t) (xHat t) i j) s := by
  rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
  rcases i with i | i <;> rcases j with j | j
  · simp [continuousOn_const]
  · simp [continuousOn_const]
  · fin_cases i <;> fin_cases j <;>
      simp only [observerJacobian_apply₂₁, quatKinMat_apply, Function.comp_apply] <;>
      fun_prop
  · fin_cases i <;> fin_cases j <;>
      simp only [observerJacobian_apply₂₂, omegaQuatMat_apply, Pi.sub_apply,
        Function.comp_apply] <;>
      fun_prop

private lemma continuousOn_observerNoiseMatrix_loc {xHat : ℝ → StateIdx → ℝ} {s : Set ℝ}
    (hxHat : ContinuousOn xHat s) :
    ContinuousOn (fun t i j => observerNoiseMatrix (xHat t) i j) s := by
  rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
  rcases i with i | i <;> rcases j with (j | j) | (j | j)
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
      observerNoiseMatrix3_def, continuousOn_const]
  · simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
      observerNoiseMatrix3_def, continuousOn_const]
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · fin_cases i <;> fin_cases j <;>
      simp only [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
        observerNoiseMatrix3_def, Matrix.add_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Sum.elim_inl, Pi.neg_apply, quatKinMat_apply,
        Function.comp_apply] <;>
      fun_prop
  · fin_cases i <;> fin_cases j <;>
      simp only [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
        observerNoiseMatrix3_def, Matrix.add_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Sum.elim_inr, Function.comp_apply] <;>
      fun_prop

/-- Finite-horizon strict positive definiteness of any DRE solution on `[0, T]` with
`S(0) ≻ 0`, `Q ≻ 0`, and `R⁻¹(t) ⪰ 0`, without requiring UCO lower bounds or `\hat{q} ≠ 0`. -/
theorem riccatiSol_posDef_on_Icc {T lam q0 s0Min s0Max : ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lam) (hq0 : 0 < q0) (hs0Min : 0 < s0Min) (hs0Max : s0Min ≤ s0Max)
    {yg : ℝ → Fin 3 → ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hyg : ContinuousOn yg (Set.Icc 0 T)) (hRinv : ContinuousOn Rinv (Set.Icc 0 T))
    (hxHat : ContinuousOn xHat (Set.Icc 0 T))
    (hQsym : Q.IsSymm) (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hRsym : ∀ t ∈ Set.Icc 0 T, (Rinv t).IsSymm)
    (hR_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ, 0 ≤ w ⬝ᵥ (Rinv t *ᵥ w))
    (hS : IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Icc 0 T))
    (hS0sym : (S 0).IsSymm)
    (hS0_lo : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, s0Min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S 0 *ᵥ v))
    (hS0_hi : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) :
    ∃ sPos > 0, ∃ sMax > 0, ∀ t ∈ Set.Icc 0 T, IsMatBound (S t) sPos sMax := by
  have hR_norm_cont :
      ContinuousOn (fun t => ∑ i : Fin 4, ∑ j : Fin 4, |Rinv t i j|) (Set.Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (continuousOn_matEntry hRinv i j).abs
  let rInvMax : ℝ :=
    max 0 (sSup ((fun t => ∑ i : Fin 4, ∑ j : Fin 4, |Rinv t i j|) '' Set.Icc 0 T))
  have hrInvMax0 : 0 ≤ rInvMax := le_max_left _ _
  have hR_bdd : BddAbove ((fun t => ∑ i : Fin 4, ∑ j : Fin 4, |Rinv t i j|) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hR_norm_cont).bddAbove
  have hR_hi : ∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ, w ⬝ᵥ (Rinv t *ᵥ w) ≤ rInvMax * (w ⬝ᵥ w) :=
    fun t ht w => (quadForm_le_entryAbsSum (Rinv t) w).trans (mul_le_mul_of_nonneg_right
      ((le_csSup hR_bdd ⟨t, ht, rfl⟩).trans (le_max_right _ _)) (dot_self_nonneg w))
  have hq_norm_cont :
      ContinuousOn (fun t => (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr)) (Set.Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_vecEntry hxHat (Sum.inr i)).mul (continuousOn_vecEntry hxHat (Sum.inr i))
  let qMaxSq : ℝ :=
    max 0 (sSup ((fun t => (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr)) '' Set.Icc 0 T))
  let qMax : ℝ := Real.sqrt qMaxSq
  have hqMax0 : 0 ≤ qMax := Real.sqrt_nonneg _
  have hq_bdd :
      BddAbove ((fun t => (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr)) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hq_norm_cont).bddAbove
  have hq_hi :
      ∀ t ∈ Set.Icc 0 T, (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr) ≤ qMax ^ 2 := fun t ht => by
    rw [Real.sq_sqrt (le_max_left _ _)]
    exact (le_csSup hq_bdd ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  have hω_cont : ContinuousOn (fun t => (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl))
      (Set.Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ =>
      ((continuousOn_vecEntry hyg i).sub (continuousOn_vecEntry hxHat (Sum.inl i))).mul
        ((continuousOn_vecEntry hyg i).sub (continuousOn_vecEntry hxHat (Sum.inl i)))
  let ωMaxSq : ℝ := max 0 (sSup
    ((fun t => (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl)) '' Set.Icc 0 T))
  let ωMax : ℝ := Real.sqrt ωMaxSq
  have hωMax0 : 0 ≤ ωMax := Real.sqrt_nonneg _
  have hω_bdd : BddAbove
      ((fun t => (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl)) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hω_cont).bddAbove
  have hω_hi : ∀ t ∈ Set.Icc 0 T,
      (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl) ≤ ωMax ^ 2 := fun t ht => by
    rw [Real.sq_sqrt (le_max_left _ _)]
    exact (le_csSup hω_bdd ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  have hS_psd := isSymm_nonneg_of_isRiccatiSolOn hyg hRinv hxHat hlam.le hQsym
    (fun u => (mul_nonneg hq0.le (dot_self_nonneg u)).trans (hQ_lo u))
    hRsym hR_nonneg hS hS0sym (fun v => (mul_nonneg hs0Min.le (dot_self_nonneg v)).trans (hS0_lo v))
  obtain ⟨sMax, hsMax, hS_up⟩ := riccatiSol_upper_bound hlam hq0 hrInvMax0 hqMax0 hωMax0
    (hs0Min.le.trans hs0Max) hyg hRinv hxHat hQsym hQ_lo hRsym
    (fun t ht w => ⟨hR_nonneg t ht w, hR_hi t ht w⟩) hq_hi hω_hi hS hS0sym
    (fun v => ⟨(mul_nonneg hs0Min.le (dot_self_nonneg v)).trans (hS0_lo v), hS0_hi v⟩)
  let clamp0T : ℝ → ℝ := fun τ => max 0 (min τ T)
  have hclamp_cont : Continuous clamp0T := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ τ : ℝ, clamp0T τ ∈ Set.Icc 0 T := fun τ =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hclamp_eq : ∀ {τ : ℝ}, τ ∈ Set.Icc 0 T → clamp0T τ = τ := fun hτ => by
    simp only [clamp0T, min_eq_left hτ.2, max_eq_right hτ.1]
  let Qtilde : ℝ → Matrix StateIdx StateIdx ℝ := fun τ =>
    observerNoiseMatrix (xHat τ) * Q * (observerNoiseMatrix (xHat τ))ᵀ
  let M_mat : ℝ → Matrix StateIdx StateIdx ℝ := fun τ =>
    observerJacobian (yg τ) (xHat τ) + lam • (Qtilde τ * S τ)
  let M_op : ℝ → StateSpace →L[ℝ] StateSpace := fun τ => matToOpCLM (M_mat (clamp0T τ))
  have hG_cont := continuousOn_observerNoiseMatrix_loc hxHat
  have hQtilde_cont : ContinuousOn (fun τ i j => Qtilde τ i j) (Set.Icc 0 T) := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    simp only [Qtilde, Matrix.mul_apply, Matrix.transpose_apply]
    refine continuousOn_finsetSum _ fun k _ => ?_
    refine (continuousOn_finsetSum _ fun l _ => ?_).mul (continuousOn_matEntry hG_cont j k)
    exact (continuousOn_matEntry hG_cont i l).mul continuousOn_const
  have hS_cont : ContinuousOn (fun τ i j => S τ i j) (Set.Icc 0 T) :=
    fun τ hτ => ((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS τ hτ).continuousWithinAt
  have hJ_cont := continuousOn_observerJacobian_loc hyg hxHat
  have hM_mat_cont : ContinuousOn (fun τ i j => M_mat τ i j) (Set.Icc 0 T) := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    simp only [M_mat, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    refine (continuousOn_matEntry hJ_cont i j).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => ?_))
    exact (continuousOn_matEntry hQtilde_cont i k).mul (continuousOn_matEntry hS_cont k j)
  have hM_op_cont : Continuous M_op :=
    matToOpCLM.continuous.comp (hM_mat_cont.comp_continuous hclamp_cont hclamp_mem)
  have hM_entry_bdd : ∃ mMat > 0, ∀ τ ∈ Set.Icc 0 T, ∀ u : StateIdx → ℝ,
      (M_mat τ *ᵥ u) ⬝ᵥ (M_mat τ *ᵥ u) ≤ mMat * (u ⬝ᵥ u) := by
    have hMn_cont : ContinuousOn (fun τ => ∑ i : StateIdx, ∑ j : StateIdx, |M_mat τ i j|)
        (Set.Icc 0 T) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (continuousOn_matEntry hM_mat_cont i j).abs
    have hMn_bdd : BddAbove
        ((fun τ => ∑ i : StateIdx, ∑ j : StateIdx, |M_mat τ i j|) '' Set.Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn hMn_cont).bddAbove
    let C : ℝ := max 1 (sSup
      ((fun τ => ∑ i : StateIdx, ∑ j : StateIdx, |M_mat τ i j|) '' Set.Icc 0 T))
    refine ⟨C ^ 2, by dsimp [C]; positivity, fun τ hτ u => ?_⟩
    have hCτ : ∑ i : StateIdx, ∑ j : StateIdx, |M_mat τ i j| ≤ C :=
      (le_csSup hMn_bdd ⟨τ, hτ, rfl⟩).trans (le_max_right _ _)
    have h0 : 0 ≤ ∑ i : StateIdx, ∑ j : StateIdx, |M_mat τ i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hquad_eq : (M_mat τ *ᵥ u) ⬝ᵥ (M_mat τ *ᵥ u) = u ⬝ᵥ (((M_mat τ)ᵀ * M_mat τ) *ᵥ u) := by
      calc (M_mat τ *ᵥ u) ⬝ᵥ (M_mat τ *ᵥ u)
          = ((M_mat τ *ᵥ u) ᵥ* M_mat τ) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
        _ = ((M_mat τ)ᵀ *ᵥ (M_mat τ *ᵥ u)) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
        _ = u ⬝ᵥ ((M_mat τ)ᵀ *ᵥ (M_mat τ *ᵥ u)) := dotProduct_comm _ _
        _ = u ⬝ᵥ (((M_mat τ)ᵀ * M_mat τ) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
    have hent_prod : ∑ i : StateIdx, ∑ j : StateIdx, |((M_mat τ)ᵀ * M_mat τ) i j| ≤ C ^ 2 := by
      calc ∑ i : StateIdx, ∑ j : StateIdx, |∑ k : StateIdx, M_mat τ k i * M_mat τ k j|
          ≤ ∑ i : StateIdx, ∑ j : StateIdx, ∑ k : StateIdx, |M_mat τ k i| * |M_mat τ k j| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun k _ => abs_mul _ _)
        _ = ∑ i : StateIdx, ∑ k : StateIdx, ∑ j : StateIdx, |M_mat τ k i| * |M_mat τ k j| :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : StateIdx, ∑ i : StateIdx, ∑ j : StateIdx, |M_mat τ k i| * |M_mat τ k j| :=
            Finset.sum_comm
        _ = ∑ k : StateIdx, (∑ i : StateIdx, |M_mat τ k i|) * (∑ j : StateIdx, |M_mat τ k j|) :=
            Finset.sum_congr rfl fun k _ => by
              simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ (∑ k : StateIdx, ∑ i : StateIdx, |M_mat τ k i|) *
              (∑ l : StateIdx, ∑ j : StateIdx, |M_mat τ l j|) := by
            have hterm : ∀ k : StateIdx,
                (∑ i : StateIdx, |M_mat τ k i|) * (∑ j : StateIdx, |M_mat τ k j|) ≤
                  (∑ i : StateIdx, |M_mat τ k i|) *
                    (∑ l : StateIdx, ∑ j : StateIdx, |M_mat τ l j|) := fun k =>
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun l : StateIdx => ∑ j : StateIdx, |M_mat τ l j|)
                  (fun (_ : StateIdx) _ => Finset.sum_nonneg fun (_ : StateIdx) _ => abs_nonneg _)
                  (Finset.mem_univ k))
                (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            exact (Finset.sum_le_sum fun k _ => hterm k).trans_eq (Finset.sum_mul _ _ _).symm
        _ ≤ C * C := mul_le_mul hCτ hCτ h0 (by dsimp [C]; positivity)
        _ = C ^ 2 := by ring
    rw [hquad_eq]
    exact (quadForm_le_entryAbsSum _ u).trans
      (mul_le_mul_of_nonneg_right hent_prod (dot_self_nonneg u))
  obtain ⟨mMat, _, hM_sq⟩ := hM_entry_bdd
  let cExp : ℝ := 1 + mMat
  have hcExp : 0 < cExp := by dsimp [cExp]; positivity
  let sPos : ℝ := min (s0Min * Real.exp (-cExp * T)) sMax
  have hsPos : 0 < sPos := lt_min (by positivity) hsMax
  refine ⟨sPos, hsPos, sMax, hsMax, fun t ht => ?_⟩
  rw [isMatBound_iff]
  refine ⟨(hS_psd t ht).1, fun v => ⟨?_, hS_up t ht v⟩⟩
  let ofLpCLM : StateSpace →L[ℝ] (StateIdx → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := WithLp.ofLp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let z_eucl : ℝ → StateSpace := fun τ => TauCeti.linearPropagator M_op τ t (WithLp.toLp 2 v)
  let z : ℝ → StateIdx → ℝ := fun τ => WithLp.ofLp (z_eucl τ)
  have hz_t : z t = v := by simp [z, z_eucl, TauCeti.linearPropagator_self hM_op_cont t]
  have hz_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivAt z (M_mat τ *ᵥ z τ) τ := fun τ hτ => by
    have hd1 := TauCeti.hasDerivAt_linearPropagator_apply hM_op_cont t (WithLp.toLp 2 v) τ
    have hd2 := ofLpCLM.hasFDerivAt.comp_hasDerivAt τ hd1
    refine hd2.congr_deriv ?_
    change WithLp.ofLp (M_op τ (z_eucl τ)) = M_mat τ *ᵥ z τ
    dsimp [M_op]
    rw [hclamp_eq hτ]
    exact Matrix.ofLp_toEuclideanCLM (M_mat τ) (z_eucl τ)
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hquad_nonneg : ∀ τ ∈ Set.Icc 0 t, 0 ≤
      lam * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ))) +
        (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ)) := fun τ hτ => by
    have h1 : 0 ≤ lam * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ))) :=
      mul_nonneg hlam.le
        ((mul_nonneg hq0.le (dot_self_nonneg _)).trans (noiseGram_lower_zero hq0.le hQ_lo _ _))
    have h2 : 0 ≤ (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ)) :=
      hR_nonneg τ (hsub hτ) _
    linarith
  have hquad_mono : MonotoneOn (fun τ => z τ ⬝ᵥ (S τ *ᵥ z τ)) (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun τ hτ => ?_) (fun τ hτ => ?_) (fun τ hτ => ?_)
    · have hτT := hsub hτ
      have hd := hasDerivWithinAt_riccati_quadForm
        (((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS τ hτT).mono hsub)
        (hS_psd τ hτT).1 (hz_deriv τ hτT).hasDerivWithinAt
      exact hd.continuousWithinAt
    · have hτT := hsub (interior_subset hτ)
      have hd := hasDerivWithinAt_riccati_quadForm
        (((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS τ hτT).mono hsub)
        (hS_psd τ hτT).1 (hz_deriv τ hτT).hasDerivWithinAt
      exact (hd.mono interior_subset).differentiableWithinAt
    · have hτIcc := interior_subset hτ
      have hτT := hsub hτIcc
      have hd := hasDerivWithinAt_riccati_quadForm
        (((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS τ hτT).mono hsub)
        (hS_psd τ hτT).1 (hz_deriv τ hτT).hasDerivWithinAt
      have hd_at := (hd.mono interior_subset).hasDerivAt (isOpen_interior.mem_nhds hτ)
      rw [hd_at.deriv]
      have hdiff : M_mat τ *ᵥ z τ - observerJacobian (yg τ) (xHat τ) *ᵥ z τ =
          lam • (Qtilde τ *ᵥ (S τ *ᵥ z τ)) := by
        dsimp [M_mat]; rw [Matrix.add_mulVec, add_sub_cancel_left, Matrix.smul_mulVec,
          Matrix.mulVec_mulVec]
      rw [hdiff, dotProduct_smul, smul_eq_mul]
      simpa [Qtilde, mul_assoc, two_mul] using hquad_nonneg τ hτIcc
  have hS_ge0 : z 0 ⬝ᵥ (S 0 *ᵥ z 0) ≤ v ⬝ᵥ (S t *ᵥ v) := by
    have h := hquad_mono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp only at h
    rwa [hz_t] at h
  let gNorm : ℝ → ℝ := fun τ => z τ ⬝ᵥ z τ
  have hg_deriv : ∀ τ ∈ Set.Icc 0 t, HasDerivAt gNorm (2 * (z τ ⬝ᵥ (M_mat τ *ᵥ z τ))) τ :=
    fun τ hτ => by
      have hzτ := hz_deriv τ (hsub hτ)
      let proj (i : StateIdx) : (StateIdx → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have hzi (i : StateIdx) : HasDerivAt (fun σ => z σ i) ((M_mat τ *ᵥ z τ) i) τ :=
        (proj i).hasFDerivAt.comp_hasDerivAt τ hzτ
      have hsum : HasDerivAt (fun σ => ∑ i : StateIdx, z σ i * z σ i)
          (∑ i : StateIdx, ((M_mat τ *ᵥ z τ) i * z τ i + z τ i * (M_mat τ *ᵥ z τ) i)) τ :=
        HasDerivAt.fun_sum fun i _ => (hzi i).mul (hzi i)
      refine hsum.congr_deriv ?_
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  have hg_cont : ContinuousOn gNorm (Set.Icc 0 t) := fun τ hτ =>
    (hg_deriv τ hτ).continuousAt.continuousWithinAt
  have hg_le : ∀ τ ∈ Set.Ico 0 t,
      2 * (z τ ⬝ᵥ (M_mat τ *ᵥ z τ)) ≤ -(-cExp) * gNorm τ := fun τ hτ => by
    have h2 := two_mul_dot_le_add_sq (z τ) (M_mat τ *ᵥ z τ)
    have hM := hM_sq τ (hsub (Set.Ico_subset_Icc_self hτ)) (z τ)
    dsimp [gNorm, cExp]; linarith
  have hgronwall := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hg_cont
    (fun τ hτ => (hg_deriv τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt) hg_le ⟨ht.1, le_rfl⟩
  simp only [gNorm, sub_zero, neg_mul, neg_neg, hz_t] at hgronwall
  have hz0_ge : Real.exp (-cExp * T) * (v ⬝ᵥ v) ≤ z 0 ⬝ᵥ z 0 := by
    have h1 : Real.exp (-cExp * t) * (v ⬝ᵥ v) ≤ z 0 ⬝ᵥ z 0 := by
      calc Real.exp (-cExp * t) * (v ⬝ᵥ v)
          ≤ Real.exp (-cExp * t) * (z 0 ⬝ᵥ z 0 * Real.exp (cExp * t)) :=
            mul_le_mul_of_nonneg_left hgronwall (Real.exp_nonneg _)
        _ = z 0 ⬝ᵥ z 0 * (Real.exp (-cExp * t) * Real.exp (cExp * t)) := by ring
        _ = z 0 ⬝ᵥ z 0 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hexp_mono : Real.exp (-cExp * T) ≤ Real.exp (-cExp * t) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2, hcExp])
    exact (mul_le_mul_of_nonneg_right hexp_mono (dot_self_nonneg v)).trans h1
  calc sPos * (v ⬝ᵥ v)
      ≤ (s0Min * Real.exp (-cExp * T)) * (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (dot_self_nonneg v)
    _ = s0Min * (Real.exp (-cExp * T) * (v ⬝ᵥ v)) := by ring
    _ ≤ s0Min * (z 0 ⬝ᵥ z 0) := mul_le_mul_of_nonneg_left hz0_ge hs0Min.le
    _ ≤ z 0 ⬝ᵥ (S 0 *ᵥ z 0) := hS0_lo (z 0)
    _ ≤ v ⬝ᵥ (S t *ᵥ v) := hS_ge0

section MatInvDeriv
open scoped Matrix.Norms.L2Operator

private def piToMatL2CLM (ι : Type*) [Fintype ι] :
    (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def matL2ToPiCLM (ι : Type*) [Fintype ι] :
    Matrix ι ι ℝ →L[ℝ] (ι → ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i j => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma hasDerivWithinAt_mat_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {s : Set ℝ} {t : ℝ}
    (hS : HasDerivWithinAt (fun τ i j => S τ i j) (fun i j => S' i j) s t)
    (hunit : IsUnit (S t).det) :
    HasDerivWithinAt (fun τ i j => (S τ)⁻¹ i j)
      (fun i j => (-(S t)⁻¹ * S' * (S t)⁻¹) i j) s t := by
  have hS_l2 : HasDerivWithinAt S S' s t :=
    (piToMatL2CLM ι).hasFDerivAt.comp_hasDerivWithinAt t hS
  have hu_mat : IsUnit (S t) := (Matrix.isUnit_iff_isUnit_det (S t)).mpr hunit
  let u : (Matrix ι ι ℝ)ˣ := hu_mat.unit
  have hu : (u : Matrix ι ι ℝ) = S t := IsUnit.unit_spec hu_mat
  have hu_inv : (↑u⁻¹ : Matrix ι ι ℝ) = (S t)⁻¹ := by
    rw [← Ring.inverse_unit u, hu, ← Matrix.nonsing_inv_eq_ringInverse]
  have hinv_l2 := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivWithinAt_of_eq t hS_l2 hu
  have hinv_pi := (matL2ToPiCLM ι).hasFDerivAt.comp_hasDerivWithinAt t hinv_l2
  have hfun : (matL2ToPiCLM ι ∘ Ring.inverse ∘ S) = fun τ i j => (S τ)⁻¹ i j := by
    ext τ i j
    exact congrFun (congrFun (Matrix.nonsing_inv_eq_ringInverse (S τ)).symm i) j
  rw [hfun] at hinv_pi
  refine hinv_pi.congr_deriv ?_
  ext i j
  dsimp [matL2ToPiCLM]
  simp [hu_inv, neg_mul, Matrix.mul_assoc]
  rfl

end MatInvDeriv

private lemma observerNoiseMatrix_zero_quat_mul_tunedProcCov (bStar : Fin 3 → ℝ)
    (Qb : Matrix (Fin 3) (Fin 3) ℝ) (eps : ℝ) (Qnu Qz : Matrix (Fin 3) (Fin 3) ℝ)
    (betaQ : ℝ) :
    observerNoiseMatrix (Sum.elim bStar 0) * tunedProcCov Qb eps Qnu Qz betaQ *
        (observerNoiseMatrix (Sum.elim bStar 0))ᵀ =
      Matrix.fromBlocks Qb 0 0 (eps • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  have hM0 : quatKinMat (0 : Fin 4 → ℝ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [quatKinMat_apply]
  have hG_inr : ∀ idx : StateIdx, ∀ j : Fin 3 ⊕ Fin 2,
      observerNoiseMatrix (Sum.elim bStar 0) idx (Sum.inr j) = 0 := fun idx j => by
    rcases idx with i | i <;> rcases j with r | r <;>
      simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
        observerNoiseMatrix3_def, hM0]
  ext idx1 idx2
  rcases idx1 with i | i <;> rcases idx2 with j | j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      observerNoiseMatrix_apply_inl, hG_inr, tunedProcCov_def, Matrix.one_apply]

/-- **Appendix A.1(c) dual Riccati ODE for $P_{22}(t)$**: along any trajectory
$x^\star(t) = \mathtt{col}(\bar{b}_g^\star(t), 0)$ with $Q = \mathrm{tunedProcCov}(Q_b, \epsilon,
Q_\nu, Q_z, \beta_Q)$ and invertible $S(t)$, the quaternion covariance block
$P_{22}(t) := (S(t)^{-1})_{22}$ satisfies
$\dot{P}_{22} = X(t) P_{22} + P_{22} X^\top(t) - P_{22} R^{-1}(t) P_{22} + (\lambda \epsilon) I_4$
with $X(t) = \Omega(y_g(t) - \bar{b}_g^\star(t))$. -/
theorem hasDerivWithinAt_dualRiccatiBlock22
    {yg bStar : ℝ → Fin 3 → ℝ} {lam eps betaQ : ℝ}
    {Qb Qnu Qz : Matrix (Fin 3) (Fin 3) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    {s : Set ℝ} {t : ℝ}
    (hS : IsRiccatiSolOn yg lam (tunedProcCov Qb eps Qnu Qz betaQ) Rinv
      (fun τ => Sum.elim (bStar τ) 0) S s)
    (ht : t ∈ s) (hunit : IsUnit (S t).det) :
    let P22 : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun τ => (S τ)⁻¹.submatrix Sum.inr Sum.inr
    let X : Matrix (Fin 4) (Fin 4) ℝ := omegaQuatMat (yg t - bStar t)
    HasDerivWithinAt P22
      (X * P22 t + P22 t * Xᵀ - P22 t * Rinv t * P22 t + (lam * eps) • 1) s t := by
  intro P22 X
  let Q := tunedProcCov Qb eps Qnu Qz betaQ
  let S' := riccatiRhs (yg t) lam Q (Rinv t) (Sum.elim (bStar t) 0) (S t)
  have hP_inv := hasDerivWithinAt_mat_inv ((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS t ht) hunit
  let proj22 : (StateIdx → StateIdx → ℝ) →L[ℝ] (Fin 4 → Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M i j => M (Sum.inr i) (Sum.inr j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hP22 : HasDerivWithinAt (fun τ i j => P22 τ i j)
      (proj22 (fun i j => (-(S t)⁻¹ * S' * (S t)⁻¹) i j)) s t :=
    proj22.hasFDerivAt.comp_hasDerivWithinAt t hP_inv
  suffices HasDerivWithinAt (fun τ i j => P22 τ i j)
      (fun i j =>
        (X * P22 t + P22 t * Xᵀ - P22 t * Rinv t * P22 t + (lam * eps) • 1) i j) s t from
    this
  refine hP22.congr_deriv ?_
  let P := (S t)⁻¹
  have hPS : P * S t = 1 := Matrix.nonsing_inv_mul (S t) hunit
  have hSP : S t * P = 1 := Matrix.mul_nonsing_inv (S t) hunit
  let A := observerJacobian (yg t) (Sum.elim (bStar t) 0)
  let G := observerNoiseMatrix (Sum.elim (bStar t) 0)
  have hA_eq : A = Matrix.fromBlocks 0 0 0 X :=
    observerJacobian_at_zero_quat (yg t) (bStar t)
  have hGQG : G * Q * Gᵀ = Matrix.fromBlocks Qb 0 0 (eps • (1 : Matrix (Fin 4) (Fin 4) ℝ)) :=
    observerNoiseMatrix_zero_quat_mul_tunedProcCov (bStar t) Qb eps Qnu Qz betaQ
  have hP'_eq : -(P * S' * P) =
      A * P + P * Aᵀ + lam • (G * Q * Gᵀ) -
        (P * observerOutputMatrixᵀ) * Rinv t * (observerOutputMatrix * P) := by
    dsimp [S']
    rw [riccatiRhs_def]
    have hq_assoc : S t * G * Q * Gᵀ * S t = S t * (G * Q * Gᵀ) * S t := by
      simp only [Matrix.mul_assoc]
    have ht1 : P * (S t * A) * P = A * P := by
      rw [← Matrix.mul_assoc P (S t) A, hPS, Matrix.one_mul]
    have ht2 : P * (Aᵀ * S t) * P = P * Aᵀ := by
      rw [← Matrix.mul_assoc P Aᵀ (S t), Matrix.mul_assoc (P * Aᵀ) (S t) P, hSP, Matrix.mul_one]
    have ht3 : P * (lam • (S t * G * Q * Gᵀ * S t)) * P = lam • (G * Q * Gᵀ) := by
      rw [hq_assoc, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc P * (S t * (G * Q * Gᵀ) * S t) * P
          = (P * S t) * (G * Q * Gᵀ) * (S t * P) := by simp only [Matrix.mul_assoc]
        _ = G * Q * Gᵀ := by rw [hPS, hSP, Matrix.one_mul, Matrix.mul_one]
    have ht4 : P * (observerOutputMatrixᵀ * Rinv t * observerOutputMatrix) * P =
        (P * observerOutputMatrixᵀ) * Rinv t * (observerOutputMatrix * P) := by
      simp only [Matrix.mul_assoc]
    calc -(P * (-(S t * A) - Aᵀ * S t - lam • (S t * G * Q * Gᵀ * S t) +
            observerOutputMatrixᵀ * Rinv t * observerOutputMatrix) * P)
        = P * (S t * A) * P + P * (Aᵀ * S t) * P + P * (lam • (S t * G * Q * Gᵀ * S t)) * P -
            P * (observerOutputMatrixᵀ * Rinv t * observerOutputMatrix) * P := by
          simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
            Matrix.mul_neg, Matrix.neg_mul]; abel
      _ = A * P + P * Aᵀ + lam • (G * Q * Gᵀ) -
            (P * observerOutputMatrixᵀ) * Rinv t * (observerOutputMatrix * P) := by
          rw [ht1, ht2, ht3, ht4]
  have hmat : (-(P * S' * P)).submatrix Sum.inr Sum.inr =
      X * P22 t + P22 t * Xᵀ - P22 t * Rinv t * P22 t + (lam * eps) • 1 := by
    rw [hP'_eq]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hAP : (A * P) (Sum.inr i) (Sum.inr j) = (X * P22 t) i j := by
      rw [hA_eq, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Matrix.mul_apply, P22, P]
    have hPA : (P * Aᵀ) (Sum.inr i) (Sum.inr j) = (P22 t * Xᵀ) i j := by
      rw [hA_eq, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Matrix.transpose_apply, P22, P]
    have hGQ : lam * (G * Q * Gᵀ) (Sum.inr i) (Sum.inr j) =
        lam * eps * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
      rw [hGQG]
      simp [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    have hHR : ((P * observerOutputMatrixᵀ) * Rinv t * (observerOutputMatrix * P))
        (Sum.inr i) (Sum.inr j) = (P22 t * Rinv t * P22 t) i j := by
      have hPH : ∀ r : StateIdx, ∀ k : Fin 4,
          (P * observerOutputMatrixᵀ) r k = P r (Sum.inr k) := fun r k => by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [Matrix.transpose_apply, Matrix.one_apply]
      have hHP : ∀ l : Fin 4, ∀ c : StateIdx,
          (observerOutputMatrix * P) l c = P (Sum.inr l) c := fun l c => by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [Matrix.one_apply]
      simp only [Matrix.mul_apply, hPH, hHP, P22, P]
      rfl
    rw [hAP, hPA, hGQ, hHR]
    ring
  ext i j
  simpa [proj22, P] using congrFun (congrFun hmat i) j

/-- **Theorem 1 Part (c) (Non-equilibrium at $\hat{q} = 0$)**: along any trajectory
$x^\star(t) = \mathtt{col}(\bar{b}_g^\star(t), 0)$ with $S(0) \succ 0$, $Q \succ 0$,
$R^{-1}(t) \succ 0$, and $\|q_1(t)\|_2 = 1$, at every time $t \ge 0$ the DRE solution $S(t)$ is
positive definite, its $(2,2)$ inverse block $P_{22}(t) = (S(t)^{-1})_{22}$ is positive definite,
the quaternion drift `(ekfRhs ...) ∘ Sum.inr` is nonzero, and hence $x^\star$ cannot solve the EKF
differential equation on $[0, \infty)$. -/
theorem not_eq_zero_quat_equilibrium
    {lam q0 rInvMin s0Min s0Max : ℝ}
    (hlam : 0 < lam) (hq0 : 0 < q0) (hrInvMin : 0 < rInvMin)
    (hs0Min : 0 < s0Min) (hs0Max : s0Min ≤ s0Max)
    {yg bStar : ℝ → Fin 3 → ℝ} {q1 : ℝ → Fin 4 → ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hyg : ContinuousOn yg (Set.Ici 0)) (hbStar : ContinuousOn bStar (Set.Ici 0))
    (hRinv : ContinuousOn Rinv (Set.Ici 0))
    (hQsym : Q.IsSymm) (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hRsym : ∀ t ∈ Set.Ici (0 : ℝ), (Rinv t).IsSymm)
    (hR_lo : ∀ t ∈ Set.Ici (0 : ℝ), ∀ w : Fin 4 → ℝ, rInvMin * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Rinv t *ᵥ w))
    (hq1 : ∀ t ∈ Set.Ici (0 : ℝ), q1 t ⬝ᵥ q1 t = 1)
    (hS : IsRiccatiSolOn yg lam Q Rinv (fun τ => Sum.elim (bStar τ) 0) S (Set.Ici 0))
    (hS0sym : (S 0).IsSymm)
    (hS0_lo : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, s0Min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S 0 *ᵥ v))
    (hS0_hi : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) :
    (∀ t ∈ Set.Ici (0 : ℝ), (S t).PosDef ∧ IsUnit (S t).det ∧
      (∀ u : Fin 4 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ ((S t)⁻¹.submatrix Sum.inr Sum.inr *ᵥ u)) ∧
      (ekfRhs (yg t) (q1 t) (S t)⁻¹ (Rinv t) (Sum.elim (bStar t) 0)) ∘ Sum.inr ≠ 0) ∧
    ¬ (∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun τ => Sum.elim (bStar τ) (0 : Fin 4 → ℝ))
        (ekfRhs (yg t) (q1 t) (S t)⁻¹ (Rinv t) (Sum.elim (bStar t) 0)) (Set.Ici 0) t) := by
  have hxStar_cont : ContinuousOn (fun τ => Sum.elim (bStar τ) (0 : Fin 4 → ℝ)) (Set.Ici 0) := by
    rw [continuousOn_pi]
    rintro (i | i)
    · simpa using continuousOn_vecEntry hbStar i
    · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ici 0))
  have hpoint : ∀ t ∈ Set.Ici (0 : ℝ), (S t).PosDef ∧ IsUnit (S t).det ∧
      (∀ u : Fin 4 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ ((S t)⁻¹.submatrix Sum.inr Sum.inr *ᵥ u)) ∧
      (ekfRhs (yg t) (q1 t) (S t)⁻¹ (Rinv t) (Sum.elim (bStar t) 0)) ∘ Sum.inr ≠ 0 := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Ici (0 : ℝ) := Set.Icc_subset_Ici_self
    obtain ⟨sPos, hsPos, sMax, hsMax, hBnds⟩ := riccatiSol_posDef_on_Icc ht hlam hq0 hs0Min hs0Max
      (hyg.mono hsub) (hRinv.mono hsub) (hxStar_cont.mono hsub) hQsym hQ_lo
      (fun τ hτ => hRsym τ (hsub hτ))
      (fun τ hτ w => (mul_nonneg hrInvMin.le (dot_self_nonneg w)).trans (hR_lo τ (hsub hτ) w))
      (hS.mono hsub) hS0sym hS0_lo hS0_hi
    have hBt := hBnds t ⟨ht, le_rfl⟩
    have hBt' := (isMatBound_iff _ _ _).mp hBt
    have hsPos_le : sPos ≤ sMax := by
      let v0 : StateIdx → ℝ := fun _ => 1
      have hv0_pos : 0 < v0 ⬝ᵥ v0 := by simp [v0, dotProduct]
      exact le_of_mul_le_mul_right ((hBt'.2 v0).1.trans (hBt'.2 v0).2) hv0_pos
    have hPD := posDef_of_isMatBound hsPos hBt
    have hdet := isUnit_det_of_isMatBound hsPos hBt
    have hInv := (isMatBound_iff _ _ _).mp (isMatBound_inv_of_isMatBound hsPos hsPos_le hBt)
    let P := (S t)⁻¹
    let P11 : Matrix (Fin 3) (Fin 3) ℝ := P.submatrix Sum.inl Sum.inl
    let P12 : Matrix (Fin 3) (Fin 4) ℝ := P.submatrix Sum.inl Sum.inr
    let P21 : Matrix (Fin 4) (Fin 3) ℝ := P.submatrix Sum.inr Sum.inl
    let P22 : Matrix (Fin 4) (Fin 4) ℝ := P.submatrix Sum.inr Sum.inr
    have hP22_pos : ∀ u : Fin 4 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (P22 *ᵥ u) := fun u hu => by
      have hquad : u ⬝ᵥ (P22 *ᵥ u) =
          (Sum.elim (0 : Fin 3 → ℝ) u) ⬝ᵥ (P *ᵥ Sum.elim (0 : Fin 3 → ℝ) u) := by
        simp [P22, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      have hsum_ne : Sum.elim (0 : Fin 3 → ℝ) u ≠ 0 := fun h0 =>
        hu (funext fun i => congrFun h0 (Sum.inr i))
      have hlo := (hInv.2 (Sum.elim (0 : Fin 3 → ℝ) u)).1
      rw [hquad]
      exact lt_of_lt_of_le (mul_pos (one_div_pos.mpr hsMax) (dot_self_pos_of_ne_zero hsum_ne)) hlo
    have hekf_ne : (ekfRhs (yg t) (q1 t) P (Rinv t) (Sum.elim (bStar t) 0)) ∘ Sum.inr ≠ 0 := by
      have hP_blocks : P = Matrix.fromBlocks P11 P12 P21 P22 := by
        ext idx1 idx2
        rcases idx1 with i | i <;> rcases idx2 with j | j <;> rfl
      intro h0
      rw [hP_blocks] at h0
      have hsing := ekfRhs_zero_quat_singular_of_eq_zero (hq1 t ht)
        (fun w hw => lt_of_lt_of_le (mul_pos hrInvMin (dot_self_pos_of_ne_zero hw)) (hR_lo t ht w))
        h0
      have hpos := hP22_pos (Rinv t *ᵥ q1 t) hsing.2
      rw [hsing.1, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨hPD, hdet, hP22_pos, hekf_ne⟩
  refine ⟨hpoint, fun heq => ?_⟩
  have hekf_ne := (hpoint 0 le_rfl).2.2.2
  apply hekf_ne
  let projInr : (StateIdx → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => z ∘ Sum.inr
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hd_inr := projInr.hasFDerivAt.comp_hasDerivWithinAt 0 (heq 0 le_rfl)
  have hzero : HasDerivWithinAt (fun _ : ℝ => (0 : Fin 4 → ℝ)) 0 (Set.Ici 0) 0 :=
    hasDerivWithinAt_const 0 (Set.Ici 0) 0
  have huniq : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici (0 : ℝ)
  exact huniq.eq_deriv _ hd_inr hzero

/-- **Appendix A.1(c) dual-Riccati singular-escape contradiction**: with
$Q = \mathrm{tunedProcCov}(Q_b, \epsilon, Q_\nu, Q_z, \beta_Q)$ ($\epsilon > 0$), $P_{22}(t)$ solves
the $4 \times 4$ dual Riccati equation `hasDerivWithinAt_dualRiccatiBlock22`, triggers a strictly
positive escape derivative $\lambda\epsilon \|u\|_2^2 > 0$ at any singular direction via
`riccatiBlock22_escape_singular`, and rules out $x^\star(t) = \mathtt{col}(\bar{b}_g^\star(t), 0)$
as an EKF solution on $[0, \infty)$. -/
theorem not_eq_zero_quat_equilibrium_of_tunedProcCov
    {lam eps q0 rInvMin s0Min s0Max betaQ : ℝ}
    (hlam : 0 < lam) (heps : 0 < eps) (hq0 : 0 < q0) (hrInvMin : 0 < rInvMin)
    (hs0Min : 0 < s0Min) (hs0Max : s0Min ≤ s0Max)
    {Qb Qnu Qz : Matrix (Fin 3) (Fin 3) ℝ}
    {yg bStar : ℝ → Fin 3 → ℝ} {q1 : ℝ → Fin 4 → ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hyg : ContinuousOn yg (Set.Ici 0)) (hbStar : ContinuousOn bStar (Set.Ici 0))
    (hRinv : ContinuousOn Rinv (Set.Ici 0))
    (hQsym : (tunedProcCov Qb eps Qnu Qz betaQ).IsSymm)
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (tunedProcCov Qb eps Qnu Qz betaQ *ᵥ u))
    (hRsym : ∀ t ∈ Set.Ici (0 : ℝ), (Rinv t).IsSymm)
    (hR_lo : ∀ t ∈ Set.Ici (0 : ℝ), ∀ w : Fin 4 → ℝ, rInvMin * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Rinv t *ᵥ w))
    (hq1 : ∀ t ∈ Set.Ici (0 : ℝ), q1 t ⬝ᵥ q1 t = 1)
    (hS : IsRiccatiSolOn yg lam (tunedProcCov Qb eps Qnu Qz betaQ) Rinv
      (fun τ => Sum.elim (bStar τ) 0) S (Set.Ici 0))
    (hS0sym : (S 0).IsSymm)
    (hS0_lo : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, s0Min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S 0 *ᵥ v))
    (hS0_hi : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) :
    (∀ {t₀ : ℝ}, 0 < t₀ →
      let P22 : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun τ => (S τ)⁻¹.submatrix Sum.inr Sum.inr
      let X : Matrix (Fin 4) (Fin 4) ℝ := omegaQuatMat (yg t₀ - bStar t₀)
      HasDerivAt P22
        (X * P22 t₀ + P22 t₀ * Xᵀ - P22 t₀ * Rinv t₀ * P22 t₀ + (lam * eps) • 1) t₀ ∧
      (∀ {u : Fin 4 → ℝ}, u ≠ 0 → P22 t₀ *ᵥ u = 0 →
        HasDerivAt (fun τ => u ⬝ᵥ (P22 τ *ᵥ u)) ((lam * eps) * (u ⬝ᵥ u)) t₀ ∧
          0 < (lam * eps) * (u ⬝ᵥ u))) ∧
    ¬ (∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun τ => Sum.elim (bStar τ) (0 : Fin 4 → ℝ))
        (ekfRhs (yg t) (q1 t) (S t)⁻¹ (Rinv t) (Sum.elim (bStar t) 0)) (Set.Ici 0) t) := by
  have hmain := not_eq_zero_quat_equilibrium hlam hq0 hrInvMin hs0Min hs0Max hyg hbStar hRinv
    hQsym hQ_lo hRsym hR_lo hq1 hS hS0sym hS0_lo hS0_hi
  refine ⟨fun {t₀} ht₀ => ?_, hmain.2⟩
  intro P22 X
  have hpt := hmain.1 t₀ ht₀.le
  have hwithin : HasDerivWithinAt (fun τ i j => P22 τ i j)
      (fun i j => (X * P22 t₀ + P22 t₀ * Xᵀ - P22 t₀ * Rinv t₀ * P22 t₀ + (lam * eps) • 1) i j)
      (Set.Ici 0) t₀ :=
    hasDerivWithinAt_dualRiccatiBlock22 hS ht₀.le hpt.2.1
  have hd_at : HasDerivAt P22
      (X * P22 t₀ + P22 t₀ * Xᵀ - P22 t₀ * Rinv t₀ * P22 t₀ + (lam * eps) • 1) t₀ :=
    hwithin.hasDerivAt (Ici_mem_nhds ht₀)
  have hSsym : (S t₀).IsSymm := Matrix.isHermitian_iff_isSymm.mp hpt.1.isHermitian
  have hP22sym : (P22 t₀)ᵀ = P22 t₀ := by
    ext i j
    exact (congrFun (congrFun hSsym.inv.eq (Sum.inr i)) (Sum.inr j) :
      (S t₀)⁻¹ (Sum.inr j) (Sum.inr i) = (S t₀)⁻¹ (Sum.inr i) (Sum.inr j))
  refine ⟨hd_at, fun {u} hu_ne hu_ker => ?_⟩
  exact riccatiBlock22_escape_singular hd_at hP22sym (mul_pos hlam heps) hu_ne hu_ker

/-! ### Problem 1 resolution and moving banked-turn witness -/

/-- Problem 1 (`\label{prob:LeanAngleEstimation}`, lines 171–174): the EKF + roll-extraction
system `(10)–(11)` initialized in a nonempty set $\mathcal{X}_0$ keeps $\hat{x}(t)$ uniformly
bounded for all $t \ge 0$ and guarantees $\limsup_{t \to \infty} |\hat{\phi}(t) - \phi(t)| <
\bar{\phi}$ for some $\bar{\phi} > 0$. -/
def SolvesLeanAngleProblem (yg : ℝ → Fin 3 → ℝ) (q1 : ℝ → Fin 4 → ℝ) (lam : ℝ)
    (Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ)
    (Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (S0 : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ)
    (φ : ℝ → ℝ) : Prop :=
  ∃ X0 : Set (Fin 3 ⊕ Fin 4 → ℝ), X0.Nonempty ∧ ∃ φBar : ℝ, 0 < φBar ∧
    ∀ xHat S,
      xHat 0 ∈ X0 → S 0 = S0 →
      IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt xHat (ekfRhs (yg t) (q1 t) (S t)⁻¹ (Rinv t) (xHat t)) (Set.Ici 0) t) →
      (∃ M > 0, ∀ t ∈ Set.Ici (0 : ℝ), ‖xHat t‖ ≤ M) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun t => |quatRollExtract (xHat t ∘ Sum.inr) - φ t|) ∧
        Filter.limsup (fun t => |quatRollExtract (xHat t ∘ Sum.inr) - φ t|) Filter.atTop < φBar

theorem solvesLeanAngleProblem_iff (yg : ℝ → Fin 3 → ℝ) (q1 : ℝ → Fin 4 → ℝ) (lam : ℝ)
    (Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ)
    (Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (S0 : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ)
    (φ : ℝ → ℝ) :
    SolvesLeanAngleProblem yg q1 lam Q Rinv S0 φ ↔
      ∃ X0 : Set (Fin 3 ⊕ Fin 4 → ℝ), X0.Nonempty ∧ ∃ φBar : ℝ, 0 < φBar ∧
        ∀ xHat S,
          xHat 0 ∈ X0 → S 0 = S0 →
          IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt xHat
              (ekfRhs (yg t) (q1 t) (S t)⁻¹ (Rinv t) (xHat t)) (Set.Ici 0) t) →
          (∃ M > 0, ∀ t ∈ Set.Ici (0 : ℝ), ‖xHat t‖ ≤ M) ∧
            Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
              (fun t => |quatRollExtract (xHat t ∘ Sum.inr) - φ t|) ∧
            Filter.limsup (fun t => |quatRollExtract (xHat t ∘ Sum.inr) - φ t|)
              Filter.atTop < φBar :=
  Iff.rfl

/-- **Theorem 1 (Complete conclusion — Problem 1 resolution & roll error ISS bound)**:
under Assumptions 1–4 (`Q, R(t), S_0 ≻ 0`, bounded angular rate `ω`, non-ballistic condition,
bounded roll `|φ(t)| ≤ φBar < π` and pitch `|θ(t)| ≤ θBar < π/2`), feeding `q₁(t) =
\bar{h}(f_\Theta(y_a(t), \hat{\xi}_e(t), \hat{\mathtt{g}}(t)))` into the EKF solves Problem 1
with uniform DRE bounds `sMin I ⪯ S(t) ⪯ sMax I`, bounded EKF trajectories, and the asymptotic
roll error ISS bound
$\limsup_{t \to \infty} |\hat{\phi}(t) - \phi(t)| \le L\,\beta(\|(\nu, w)\|_\infty)$. -/
theorem theorem1_solves_problem1
    {lam q0 q1 rInvMin rInvMax s0Min s0Max ωTrueMax θBar φBar : ℝ}
    (hlam : 0 < lam) (hq0 : 0 < q0) (hq1 : q0 ≤ q1)
    (hrInvMin : 0 < rInvMin) (hrInvMax : rInvMin ≤ rInvMax)
    (hs0Min : 0 < s0Min) (hs0Max : s0Min ≤ s0Max) (hωTrue : 0 ≤ ωTrueMax)
    (hθBar0 : 0 ≤ θBar) (hθBar : θBar < Real.pi / 2)
    (hφBar0 : 0 ≤ φBar) (hφBar : φBar < Real.pi)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQsym : Q.IsSymm)
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hQ_hi : ∀ u, u ⬝ᵥ (Q *ᵥ u) ≤ q1 * (u ⬝ᵥ u)) :
    ∃ sMin > 0, ∃ sMax > 0, ∃ ρ > 0, ∃ dBar > 0, ∃ L > 0,
      ∃ β : ℝ → ℝ, ODE.IsClassK β ∧
      ∀ {yg ya w nuA : ℝ → Fin 3 → ℝ} {xiEHat xiETilde : ℝ → Fin 6 → ℝ}
        {gHat gTilde : ℝ → ℝ} {Θ : ℝ → Fin 3 → ℝ}
        {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
        {x : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
        {S0 : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ},
        ContinuousOn yg (Set.Ici 0) → ContinuousOn Rinv (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), (Rinv t).IsSymm) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ u : Fin 4 → ℝ, rInvMin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Rinv t *ᵥ u)) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ u : Fin 4 → ℝ, u ⬝ᵥ (Rinv t *ᵥ u) ≤ rInvMax * (u ⬝ᵥ u)) →
        (∀ t ∈ Set.Ici (0 : ℝ), x t ∘ Sum.inr = eulerToQuat (Θ t)) →
        (∀ t ∈ Set.Ici (0 : ℝ), |Θ t 0| ≤ φBar) →
        (∀ t ∈ Set.Ici (0 : ℝ), |Θ t 1| ≤ θBar) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          (yg t - x t ∘ Sum.inl - w t) ⬝ᵥ (yg t - x t ∘ Sum.inl - w t) ≤ ωTrueMax ^ 2) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x
          (Sum.elim (0 : Fin 3 → ℝ)
            (quatKinMat (x t ∘ Sum.inr) *ᵥ (yg t - x t ∘ Sum.inl - w t)))
          (Set.Ici 0) t) →
        S0.IsSymm →
        (∀ v : Fin 3 ⊕ Fin 4 → ℝ, s0Min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S0 *ᵥ v)) →
        (∀ v : Fin 3 ⊕ Fin 4 → ℝ, v ⬝ᵥ (S0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) →
        (let q1Meas := fun t => eulerToQuat (fTheta (ya t) (xiEHat t) (gHat t))
         let nu := fun t =>
           nuSensorEst (ya t) (nuA t) (xiEHat t) (xiETilde t) (gHat t) (gTilde t) +
             nuModelMismatch (ya t - nuA t) (xiEHat t - xiETilde t) (gHat t - gTilde t)
               (x t ∘ Sum.inr)
         (∀ t ∈ Set.Ici (0 : ℝ), ‖Sum.elim (nu t) (w t)‖ ≤ dBar) →
         let dInf := ⨆ s : {t : ℝ // 0 ≤ t}, ‖Sum.elim (nu s.1) (w s.1)‖
         SolvesLeanAngleProblem yg q1Meas lam Q Rinv S0 (fun t => Θ t 0) ∧
           ∀ {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
             {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ},
             ‖xHat 0 - x 0‖ ≤ ρ → S 0 = S0 →
             IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Ici 0) →
             (∀ t ∈ Set.Ici (0 : ℝ),
               HasDerivWithinAt xHat
                 (ekfRhs (yg t) (q1Meas t) (S t)⁻¹ (Rinv t) (xHat t)) (Set.Ici 0) t) →
             (∀ t ∈ Set.Ici (0 : ℝ), IsMatBound (S t) sMin sMax) ∧
               Filter.limsup (fun t => |quatRollExtract (xHat t ∘ Sum.inr) - Θ t 0|)
                 Filter.atTop ≤ L * β dInf) := by
  obtain ⟨δ_roll, hδ_roll, L, hL, hroll_bnd⟩ :=
    rollError_bound_of_quatError_bound hθBar0 hθBar hφBar0 hφBar
  obtain ⟨sMin, hsMin, sMax, hsMax, ρ, hρ, dBar, hdBar, rBound, hrBound_pos, hrBound_le,
      β, hβ, hiss⟩ :=
    ekf_iss_of_target hlam hq0 hq1 hrInvMin hrInvMax hs0Min hs0Max hωTrue hδ_roll
      hQsym hQ_lo hQ_hi
  refine ⟨sMin, hsMin, sMax, hsMax, ρ, hρ, dBar, hdBar, L, hL, β, hβ, ?_⟩
  intro yg ya w nuA xiEHat xiETilde gHat gTilde Θ Rinv x S0 hyg hRinv hRsym hR_lo hR_hi
    hxq hφ_bnd hθ_bnd hω_bnd hx_deriv hS0sym hS0_lo hS0_hi q1Meas nu hd_bnd dInf
  have hnu_eq : ∀ t ∈ Set.Ici (0 : ℝ), q1Meas t - x t ∘ Sum.inr = nu t := fun t _ =>
    nu_eq_nuSensorEst_add_nuModelMismatch (x t ∘ Sum.inr) rfl rfl rfl
  have hq_unit : ∀ t ∈ Set.Ici (0 : ℝ), (x t ∘ Sum.inr) ⬝ᵥ (x t ∘ Sum.inr) = 1 := fun t ht => by
    rw [hxq t ht]; exact eulerToQuat_dot_self (Θ t)
  have hd_bnd' : ∀ t ∈ Set.Ici (0 : ℝ), ‖Sum.elim (q1Meas t - x t ∘ Sum.inr) (w t)‖ ≤ dBar :=
    fun t ht => by rw [hnu_eq t ht]; exact hd_bnd t ht
  have hdInf_eq :
      (⨆ s : {t : ℝ // 0 ≤ t}, ‖Sum.elim (q1Meas s.1 - x s.1 ∘ Sum.inr) (w s.1)‖) = dInf := by
    congr 1; ext s; rw [hnu_eq s.1 s.2]
  have hrun : ∀ {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
      {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ},
      ‖xHat 0 - x 0‖ ≤ ρ → S 0 = S0 →
      IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt xHat
          (ekfRhs (yg t) (q1Meas t) (S t)⁻¹ (Rinv t) (xHat t)) (Set.Ici 0) t) →
      (∀ t ∈ Set.Ici (0 : ℝ), IsMatBound (S t) sMin sMax) ∧
        (∃ M > 0, ∀ t ∈ Set.Ici (0 : ℝ), ‖xHat t‖ ≤ M) ∧
        (∀ t ≥ (0 : ℝ), |quatRollExtract (xHat t ∘ Sum.inr) - Θ t 0| ≤ L * (rBound / 2)) ∧
        Filter.limsup (fun t => |quatRollExtract (xHat t ∘ Sum.inr) - Θ t 0|)
          Filter.atTop ≤ L * β dInf := by
    intro xHat S hx0 hS0eq hS hxHat_deriv
    obtain ⟨hS_bnd, hball, hM, _, hq_limsup⟩ := hiss hyg hRinv hRsym hR_lo hR_hi hq_unit
      hω_bnd hx_deriv hxHat_deriv hS (hS0eq.symm ▸ hS0sym)
      (fun v => by rw [hS0eq]; exact hS0_lo v) (fun v => by rw [hS0eq]; exact hS0_hi v)
      hx0 hd_bnd'
    rw [hdInf_eq] at hq_limsup
    have hq_sub_ball : ∀ t ≥ (0 : ℝ),
        (xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr - x t ∘ Sum.inr) ≤
          (rBound / 2) ^ 2 := fun t ht => by
      have hs : (xHat t - x t) ⬝ᵥ (xHat t - x t) =
          ((xHat t - x t) ∘ Sum.inl) ⬝ᵥ ((xHat t - x t) ∘ Sum.inl) +
            ((xHat t - x t) ∘ Sum.inr) ⬝ᵥ ((xHat t - x t) ∘ Sum.inr) := by
        simp [dotProduct, Fintype.sum_sum_type]
      have hc : (xHat t - x t) ∘ Sum.inr = xHat t ∘ Sum.inr - x t ∘ Sum.inr := rfl
      rw [hc] at hs
      have hle : (xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr - x t ∘ Sum.inr) ≤
          (xHat t - x t) ⬝ᵥ (xHat t - x t) := by
        linarith [dot_self_nonneg ((xHat t - x t) ∘ Sum.inl)]
      exact hle.trans (hball t ht)
    have hroll_pt : ∀ t ≥ (0 : ℝ),
        |quatRollExtract (xHat t ∘ Sum.inr) - Θ t 0| ≤
          L * Real.sqrt ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
            (xHat t ∘ Sum.inr - x t ∘ Sum.inr)) := fun t ht => by
      have hq_dist : Real.sqrt ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
          (xHat t ∘ Sum.inr - x t ∘ Sum.inr)) ≤ δ_roll := by
        calc Real.sqrt _ ≤ Real.sqrt ((rBound / 2) ^ 2) := Real.sqrt_le_sqrt (hq_sub_ball t ht)
          _ = rBound / 2 := Real.sqrt_sq (by positivity)
          _ ≤ rBound := by linarith
          _ ≤ δ_roll := hrBound_le
      have hΘ_eq : Θ t = ![Θ t 0, Θ t 1, Θ t 2] := by
        ext i; fin_cases i <;> rfl
      have hqt_eq : x t ∘ Sum.inr = eulerToQuat ![Θ t 0, Θ t 1, Θ t 2] := by
        rw [hxq t ht, ← hΘ_eq]
      rw [hqt_eq] at hq_dist ⊢
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      exact hroll_bnd (Θ t 0) (Θ t 1) (Θ t 2) _ (hφ_bnd t ht) (hθ_bnd t ht)
        (xHat t ∘ Sum.inr) hq_dist (lt_add_of_pos_right _ hε)
    have hroll_const : ∀ t ≥ (0 : ℝ),
        |quatRollExtract (xHat t ∘ Sum.inr) - Θ t 0| ≤ L * (rBound / 2) := fun t ht => by
      have hdist : Real.sqrt ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
          (xHat t ∘ Sum.inr - x t ∘ Sum.inr)) ≤ rBound / 2 :=
        (Real.sqrt_le_sqrt (hq_sub_ball t ht)).trans_eq (Real.sqrt_sq (by positivity))
      exact (hroll_pt t ht).trans (mul_le_mul_of_nonneg_left hdist hL.le)
    have hroll_limsup : Filter.limsup (fun t => |quatRollExtract (xHat t ∘ Sum.inr) - Θ t 0|)
        Filter.atTop ≤ L * β dInf := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hεL : 0 < ε / L := div_pos hε hL
      have hev_lt : ∀ᶠ t in Filter.atTop,
          Real.sqrt ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
            (xHat t ∘ Sum.inr - x t ∘ Sum.inr)) < β dInf + ε / L := by
        have hbd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
            (fun t => Real.sqrt ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
              (xHat t ∘ Sum.inr - x t ∘ Sum.inr))) :=
          ⟨rBound / 2, Filter.eventually_atTop.mpr ⟨0, fun t ht =>
            (Real.sqrt_le_sqrt (hq_sub_ball t ht)).trans_eq (Real.sqrt_sq (by positivity))⟩⟩
        exact Filter.eventually_lt_of_limsup_lt (hq_limsup.trans_lt (lt_add_of_pos_right _ hεL)) hbd
      refine Filter.limsup_le_of_le
        (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)) ?_
      filter_upwards [hev_lt, Filter.eventually_ge_atTop (0 : ℝ)] with t ht_lt ht0
      calc |quatRollExtract (xHat t ∘ Sum.inr) - Θ t 0|
          ≤ L * Real.sqrt ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
              (xHat t ∘ Sum.inr - x t ∘ Sum.inr)) := hroll_pt t ht0
        _ ≤ L * (β dInf + ε / L) := mul_le_mul_of_nonneg_left ht_lt.le hL.le
        _ = L * β dInf + ε := by field_simp [hL.ne']
    exact ⟨hS_bnd, hM, hroll_const, hroll_limsup⟩
  refine ⟨⟨Metric.closedBall (x 0) ρ, ⟨x 0, Metric.mem_closedBall_self hρ.le⟩,
    L * rBound + 1, by positivity, fun xHat S hx0 hS0 hS hxHat_deriv => ?_⟩,
    fun {xHat S} hx0 hS0 hS hxHat_deriv => ?_⟩
  · have hx0' : ‖xHat 0 - x 0‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx0
    obtain ⟨_, hM, hconst, _⟩ := hrun hx0' hS0 hS hxHat_deriv
    refine ⟨hM, ⟨L * (rBound / 2), Filter.eventually_atTop.mpr ⟨0, hconst⟩⟩, ?_⟩
    have hlim_le : Filter.limsup (fun t => |quatRollExtract (xHat t ∘ Sum.inr) - Θ t 0|)
        Filter.atTop ≤ L * (rBound / 2) :=
      Filter.limsup_le_of_le
        (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
          (Filter.Eventually.of_forall fun _ => abs_nonneg _))
        (Filter.eventually_atTop.mpr ⟨0, hconst⟩)
    exact hlim_le.trans_lt (by nlinarith [hL, hrBound_pos])
  · obtain ⟨hS_bnd, _, _, hlim⟩ := hrun hx0 hS0 hS hxHat_deriv
    exact ⟨hS_bnd, hlim⟩

private lemma continuousOn_quatKinMat_entry {q : ℝ → Fin 4 → ℝ} {s : Set ℝ}
    (hq : ContinuousOn q s) (r : Fin 4) (c : Fin 3) :
    ContinuousOn (fun t => quatKinMat (q t) r c) s := by
  have hk : ∀ m : Fin 4, ContinuousOn (fun τ => q τ m) s :=
    fun m => continuousOn_vecEntry hq m
  simp only [quatKinMat_apply]
  fin_cases r <;> fin_cases c <;>
    first | exact (hk _).div_const 2 | exact (hk _).neg.div_const 2

/-- **Concrete moving banked-turn non-vacuity witness**: a true steady banked circular turn
($\varphi = \pi/6$, $\theta = 0$, $\psi(t) = t/5$, speed $\mathtt{v} = 30$, nonzero gyro bias
$\bar{b}_g = [0.1, -0.05, 0.02]$, `tunedMeasCov` regularization, and global DRE solution $S(t)$ via
`exists_isRiccatiSolOn_Ici`) jointly satisfying every hypothesis of `theorem1_solves_problem1` and
yielding an actual closed-loop EKF solution `(xHat, S)` on $[0, \infty)$ resolving Problem 1. -/
theorem ekf_problem1_joint_witness :
    let φ₀ : ℝ := Real.pi / 6
    let r₀ : ℝ := 1 / 5
    let gMag : ℝ := 981 / 100
    let Θ : ℝ → Fin 3 → ℝ := fun t => ![φ₀, 0, r₀ * t]
    let ξe : ℝ → Fin 6 → ℝ := fun t => ![30, 0, r₀ * t, 0, 0, r₀]
    let a : ℝ → Fin 3 → ℝ := fun t =>
      eulerToRotMat (Θ t) *ᵥ (velDotFromAero (ξe t) - gravityVec gMag)
    let q1Meas : ℝ → Fin 4 → ℝ := fun t => eulerToQuat (fTheta (a t) (ξe t) gMag)
    let bTrue : Fin 3 → ℝ := ![1 / 10, -1 / 20, 1 / 50]
    let ωTrue : Fin 3 → ℝ := ![0, r₀ * Real.sin φ₀, r₀ * Real.cos φ₀]
    let yg : ℝ → Fin 3 → ℝ := fun _ => ωTrue + bTrue
    let R : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t => tunedMeasCov 1 (q1Meas t) 1
    let Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t => (R t)⁻¹
    let x : ℝ → Fin 3 ⊕ Fin 4 → ℝ := fun t => Sum.elim bTrue (eulerToQuat (Θ t))
    ∃ S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ,
      S 0 = 1 ∧
      IsRiccatiSolOn yg 1 1 Rinv x S (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (ekfRhs (yg t) (q1Meas t) (S t)⁻¹ (Rinv t) (x t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), NonBallisticCond (a t) (ξe t) gMag 1) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), q1Meas t = x t ∘ Sum.inr) ∧
      SolvesLeanAngleProblem yg q1Meas 1 1 Rinv 1 (fun t => Θ t 0) := by
  intro φ₀ r₀ gMag Θ ξe a q1Meas bTrue ωTrue yg R Rinv x
  have hNB : ∀ t ∈ Set.Ici (0 : ℝ), NonBallisticCond (a t) (ξe t) gMag 1 := fun t _ => by
    rw [nonBallisticCond_iff]
    have hden_eq : phiAvDen (a t) (ξe t) gMag =
        ((30 * r₀ * Real.cos 0) ^ 2 + (gMag * Real.cos 0 - 30 * 0) ^ 2) *
          Real.cos φ₀ := by
      simpa [a, Θ, ξe, gMag, φ₀, r₀] using
        phiAvDen_of_coordinated φ₀ 30 0 (r₀ * t) 0 0 r₀ gMag
    have hsqrt3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [hden_eq, Real.cos_zero, show Real.cos φ₀ = Real.sqrt 3 / 2 by
      simp [φ₀, Real.cos_pi_div_six]]
    dsimp [r₀, gMag]; nlinarith
  have hq1_eq : ∀ t ∈ Set.Ici (0 : ℝ), q1Meas t = x t ∘ Sum.inr := fun t ht => by
    have hφ_Ioo : φ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by dsimp [φ₀]; linarith [Real.pi_pos], by dsimp [φ₀]; linarith [Real.pi_pos]⟩
    have hden_pos : 0 < phiAvDen (a t) (ξe t) gMag :=
      lt_trans zero_lt_one ((nonBallisticCond_iff _ _ _ 1).mp (hNB t ht))
    have hphi : phiAv (a t) (ξe t) gMag = φ₀ := by
      simpa [a, Θ, ξe, gMag] using phiAv_eq_roll_of_coordinated rfl hden_pos hφ_Ioo
    have hfTheta : fTheta (a t) (ξe t) gMag = Θ t := by
      ext i; fin_cases i
      · simpa [fTheta_def, Θ] using hphi
      · simp [fTheta_def, ξe, Θ]
      · simp [fTheta_def, ξe, Θ]
    dsimp [q1Meas, x]
    rw [hfTheta]
  have hq_unit : ∀ t ∈ Set.Ici (0 : ℝ), q1Meas t ⬝ᵥ q1Meas t = 1 := fun t ht => by
    rw [hq1_eq t ht]; exact eulerToQuat_dot_self (Θ t)
  have hR_bnds : ∀ t ∈ Set.Ici (0 : ℝ), IsMatBound (Rinv t) 1 4 := fun t ht => by
    have hb := isMatBound_inv_tunedMeasCov zero_lt_one le_rfl le_rfl zero_lt_one
      (hq_unit t ht) Matrix.isSymm_one (fun u => by rw [Matrix.one_mulVec, one_mul])
      (fun u => by rw [Matrix.one_mulVec, one_mul])
    have hb' : IsMatBound (Rinv t) (1 / max ((1 : ℝ) ^ 2) (1 / 4))
        (1 / min ((1 : ℝ) ^ 2) (1 / 4)) := hb.2.2
    rw [isMatBound_iff] at hb' ⊢
    refine ⟨hb'.1, fun w => ⟨?_, ?_⟩⟩
    · have hlo : (1 : ℝ) ≤ 1 / max ((1 : ℝ) ^ 2) (1 / 4) := by norm_num
      exact (mul_le_mul_of_nonneg_right hlo (dot_self_nonneg w)).trans (hb'.2 w).1
    · have hhi : 1 / min ((1 : ℝ) ^ 2) (1 / 4) ≤ (4 : ℝ) := by norm_num
      exact (hb'.2 w).2.trans (mul_le_mul_of_nonneg_right hhi (dot_self_nonneg w))
  have hx_cont : ContinuousOn x (Set.Ici 0) := by
    rw [continuousOn_pi]
    rintro (i | i)
    · simpa [x] using (continuousOn_const : ContinuousOn (fun _ : ℝ => bTrue i) (Set.Ici 0))
    · rw [show (fun τ => x τ (Sum.inr i)) = fun τ => eulerToQuat (Θ τ) i from rfl]
      simp_rw [eulerToQuat_def]
      fin_cases i <;> fun_prop
  have hq_cont : ContinuousOn q1Meas (Set.Ici 0) := by
    refine continuousOn_pi.mpr fun k => ?_
    have heq : Set.EqOn (fun τ => q1Meas τ k) (fun τ => (x τ ∘ Sum.inr) k) (Set.Ici 0) :=
      fun τ hτ => congrFun (hq1_eq τ hτ) k
    exact (continuousOn_vecEntry hx_cont (Sum.inr k)).congr heq
  have hR_cont : ContinuousOn R (Set.Ici 0) := by
    change ContinuousOn (fun t i j => R t i j) (Set.Ici 0)
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    simp only [R, tunedMeasCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.mul_one, Matrix.transpose_apply, smul_eq_mul]
    have hM_entry : ∀ r : Fin 4, ∀ c : Fin 3,
        ContinuousOn (fun t => quatKinMat (q1Meas t) r c) (Set.Ici 0) :=
      fun r c => continuousOn_quatKinMat_entry hq_cont r c
    refine (continuousOn_const.mul ((continuousOn_vecEntry hq_cont i).mul
      (continuousOn_vecEntry hq_cont j))).add (continuousOn_finsetSum _ fun k _ =>
        (hM_entry i k).mul (hM_entry j k))
  have hR_sym : ∀ t ∈ Set.Ici (0 : ℝ), (R t).IsSymm := fun t _ => by
    ext a b
    simp only [R, Matrix.transpose_apply, tunedMeasCov_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, mul_comm (q1Meas t b) (q1Meas t a)]
    congr 1
    have ht' : (quatKinMat (q1Meas t) * (1 : Matrix (Fin 3) (Fin 3) ℝ) *
          (quatKinMat (q1Meas t))ᵀ) b a =
        (quatKinMat (q1Meas t) * (1 : Matrix (Fin 3) (Fin 3) ℝ) *
          (quatKinMat (q1Meas t))ᵀ)ᵀ a b := rfl
    rw [ht', Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, Matrix.mul_assoc]
  have hRinv_cont : ContinuousOn Rinv (Set.Ici 0) := by
    change ContinuousOn (fun t i j => Rinv t i j) (Set.Ici 0)
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    have hdet_ne : ∀ t ∈ Set.Ici (0 : ℝ), (R t).det ≠ 0 := fun t ht => by
      have hR_pos : IsMatBound (R t) (1 / 4) 1 := by
        rw [isMatBound_iff]
        have hlo : ∀ w : Fin 4 → ℝ, (1 / 4 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (R t *ᵥ w) := fun w => by
          have hge := (tunedMeasCov_quadForm_ge (hq_unit t ht) zero_lt_one zero_lt_one
            (fun u => by rw [Matrix.one_mulVec, one_mul]) w).2
          have hmin : (1 / 4 : ℝ) ≤ min ((1 : ℝ) ^ 2) ((1 : ℝ) / 4) := by norm_num
          exact (mul_le_mul_of_nonneg_right hmin (dot_self_nonneg w)).trans hge
        have hhi : ∀ w : Fin 4 → ℝ, w ⬝ᵥ (R t *ᵥ w) ≤ 1 * (w ⬝ᵥ w) := fun w => by
          have hle := tunedMeasCov_quadForm_le (betaR := 1) (hq_unit t ht)
            (fun u => by rw [Matrix.one_mulVec, one_mul]) w
          have hmax : max ((1 : ℝ) ^ 2) ((1 : ℝ) / 4) ≤ 1 := by norm_num
          exact hle.trans (mul_le_mul_of_nonneg_right hmax (dot_self_nonneg w))
        exact ⟨hR_sym t ht, fun w => ⟨hlo w, hhi w⟩⟩
      exact (isUnit_det_of_isMatBound (by norm_num) hR_pos).ne_zero
    have hinv_eq : ∀ t, (R t)⁻¹ i j = (R t).adjugate i j / (R t).det := fun t => by
      simp [Matrix.inv_def, smul_eq_mul, Matrix.smul_apply, div_eq_inv_mul]
    simp_rw [Rinv, hinv_eq]
    have hdet_cont : ContinuousOn (fun t => (R t).det) (Set.Ici 0) :=
      (continuous_id.matrix_det).comp_continuousOn hR_cont
    have hadj_mat : ContinuousOn (fun t => (R t).adjugate) (Set.Ici 0) :=
      continuous_id.matrix_adjugate.comp_continuousOn hR_cont
    have hadj_cont : ContinuousOn (fun t => (R t).adjugate i j) (Set.Ici 0) :=
      continuousOn_matEntry hadj_mat i j
    exact hadj_cont.div hdet_cont hdet_ne
  obtain ⟨S, hS0, hS, _⟩ := exists_isRiccatiSolOn_Ici (yg := yg) (lam := 1) (Q := 1) (S0 := 1)
    continuousOn_const hRinv_cont hx_cont zero_le_one Matrix.isSymm_one
    (fun u => by rw [Matrix.one_mulVec]; exact dot_self_nonneg u)
    (fun t ht => ((isMatBound_iff _ _ _).mp (hR_bnds t ht)).1)
    (fun t ht w =>
      (mul_nonneg zero_le_one (dot_self_nonneg w)).trans
        ((((isMatBound_iff _ _ _).mp (hR_bnds t ht)).2 w).1))
    Matrix.isSymm_one (fun v => by rw [Matrix.one_mulVec]; exact dot_self_nonneg v)
  have hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x
      (Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (x t ∘ Sum.inr) *ᵥ (yg t - x t ∘ Sum.inl - 0)))
      (Set.Ici 0) t := fun t _ => by
    have hq_d : HasDerivAt (fun τ => eulerToQuat (Θ τ))
        (quatKinMat (eulerToQuat (Θ t)) *ᵥ ωTrue) t := by
      have hc2 : HasDerivAt (fun τ => Real.cos (r₀ * τ / 2))
          (-(r₀ / 2) * Real.sin (r₀ * t / 2)) t := by
        have hlin : HasDerivAt (fun τ : ℝ => r₀ * τ / 2) (r₀ / 2) t := by
          simpa using ((hasDerivAt_id t).const_mul r₀).div_const 2
        exact ((Real.hasDerivAt_cos _).comp t hlin).congr_deriv (by ring)
      have hs2 : HasDerivAt (fun τ => Real.sin (r₀ * τ / 2))
          ((r₀ / 2) * Real.cos (r₀ * t / 2)) t := by
        have hlin : HasDerivAt (fun τ : ℝ => r₀ * τ / 2) (r₀ / 2) t := by
          simpa using ((hasDerivAt_id t).const_mul r₀).div_const 2
        exact ((Real.hasDerivAt_sin _).comp t hlin).congr_deriv (by ring)
      let q' : Fin 4 → ℝ :=
        ![-(r₀ / 2) * (Real.cos (φ₀ / 2) * Real.sin (r₀ * t / 2)),
          -(r₀ / 2) * (Real.sin (φ₀ / 2) * Real.sin (r₀ * t / 2)),
          (r₀ / 2) * (Real.sin (φ₀ / 2) * Real.cos (r₀ * t / 2)),
          (r₀ / 2) * (Real.cos (φ₀ / 2) * Real.cos (r₀ * t / 2))]
      have hcomp : ∀ i : Fin 4, HasDerivAt (fun τ => eulerToQuat (Θ τ) i) (q' i) t := fun i => by
        fin_cases i
        · have hd := (hc2.const_mul (Real.cos (φ₀ / 2))).congr_deriv
            (show _ = -(r₀ / 2 * (Real.cos (φ₀ / 2) * Real.sin (r₀ * t / 2))) by ring)
          simpa [q', Θ, eulerToQuat_zero, Real.cos_zero, Real.sin_zero] using hd
        · have hd := (hc2.const_mul (Real.sin (φ₀ / 2))).congr_deriv
            (show _ = -(r₀ / 2 * (Real.sin (φ₀ / 2) * Real.sin (r₀ * t / 2))) by ring)
          simpa [q', Θ, eulerToQuat_one, Real.cos_zero, Real.sin_zero] using hd
        · have hd := (hs2.const_mul (Real.sin (φ₀ / 2))).congr_deriv
            (show _ = r₀ / 2 * (Real.sin (φ₀ / 2) * Real.cos (r₀ * t / 2)) by ring)
          simpa [q', Θ, eulerToQuat_two, Real.cos_zero, Real.sin_zero] using hd
        · have hd := (hs2.const_mul (Real.cos (φ₀ / 2))).congr_deriv
            (show _ = r₀ / 2 * (Real.cos (φ₀ / 2) * Real.cos (r₀ * t / 2)) by ring)
          simpa [q', Θ, eulerToQuat_three, Real.cos_zero, Real.sin_zero] using hd
      have hpi : HasDerivAt (fun τ => eulerToQuat (Θ τ)) q' t :=
        (hasFDerivAt_pi.mpr fun i => (hcomp i).hasFDerivAt).hasDerivAt.congr_deriv
          (by ext i; simp)
      refine hpi.congr_deriv ?_
      have hsinφ : Real.sin φ₀ = 2 * Real.sin (φ₀ / 2) * Real.cos (φ₀ / 2) := by
        simpa [two_mul] using Real.sin_two_mul (φ₀ / 2)
      have hcosφ : Real.cos φ₀ = Real.cos (φ₀ / 2) ^ 2 - Real.sin (φ₀ / 2) ^ 2 := by
        simpa [two_mul] using Real.cos_two_mul' (φ₀ / 2)
      have hsc : Real.sin (φ₀ / 2) ^ 2 + Real.cos (φ₀ / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      have hmul : ∀ u v : ℝ,
          u * (Real.sin (φ₀ / 2) ^ 2 + Real.cos (φ₀ / 2) ^ 2) = v → u = v :=
        fun u v h => by rwa [hsc, mul_one] at h
      have hq_vals : eulerToQuat (Θ t) =
          ![Real.cos (φ₀ / 2) * Real.cos (r₀ * t / 2),
            Real.sin (φ₀ / 2) * Real.cos (r₀ * t / 2),
            Real.sin (φ₀ / 2) * Real.sin (r₀ * t / 2),
            Real.cos (φ₀ / 2) * Real.sin (r₀ * t / 2)] := by
        ext k
        fin_cases k <;>
          simp [Θ, eulerToQuat_zero, eulerToQuat_one, eulerToQuat_two, eulerToQuat_three,
            Real.cos_zero, Real.sin_zero]
      rw [hq_vals]
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [quatKinMat_apply]
      dsimp [q', ωTrue]
      rw [hsinφ, hcosφ]
      fin_cases i
      · exact hmul _ _ (by
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val]
          ring)
      · exact hmul _ _ (by
          simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val]
          ring)
      · exact hmul _ _ (by
          simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val]
          ring)
      · exact hmul _ _ (by
          simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val]
          ring)
    let injInr : (Fin 4 → ℝ) →L[ℝ] (StateIdx → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := Sum.elim 0
          map_add' := fun u v => by ext (i | i) <;> simp
          map_smul' := fun c u => by ext (i | i) <;> simp }
    have hx_d :
        HasDerivAt x (Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (eulerToQuat (Θ t)) *ᵥ ωTrue)) t := by
      have hd := (hasDerivAt_const t (Sum.elim bTrue (0 : Fin 4 → ℝ))).add
        (injInr.hasFDerivAt.comp_hasDerivAt t hq_d)
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
      · ext (i | i) <;> simp [x, injInr]
      · ext (i | i) <;> simp [injInr]
    refine hx_d.hasDerivWithinAt.congr_deriv ?_
    have hyg_eq : yg t - x t ∘ Sum.inl - 0 = ωTrue := by ext j; simp [yg, x]
    rw [hyg_eq]; rfl
  have hx_ekf : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (ekfRhs (yg t) (q1Meas t) (S t)⁻¹ (Rinv t) (x t)) (Set.Ici 0) t :=
    fun t ht => (hx_deriv t ht).congr_deriv (by
      have hq_diff : q1Meas t - observerOutputMatrix *ᵥ x t = 0 := by
        rw [observerOutputMatrix_mulVec, hq1_eq t ht, sub_self]
      rw [ekfRhs_def, hq_diff, Matrix.mulVec_zero, add_zero]
      have hyg_eq : yg t - x t ∘ Sum.inl - 0 = yg t - x t ∘ Sum.inl := sub_zero _
      rw [hyg_eq]
      ext idx; rcases idx with i | i <;> simp [observerDrift_inl, observerDrift_inr])
  obtain ⟨_, _, _, _, _, _, dBar, hdBar, _, _, _, _, hprob⟩ :=
    theorem1_solves_problem1 (lam := 1) (q0 := 1) (q1 := 1) (rInvMin := 1) (rInvMax := 4)
      (s0Min := 1) (s0Max := 1) (ωTrueMax := r₀) (θBar := 0) (φBar := Real.pi / 4)
      zero_lt_one zero_lt_one le_rfl zero_lt_one (by norm_num) zero_lt_one le_rfl
      (by dsimp [r₀]; norm_num) le_rfl Real.pi_div_two_pos (by positivity)
      (by linarith [Real.pi_pos]) Matrix.isSymm_one
      (fun u => by rw [Matrix.one_mulVec, one_mul])
      (fun u => by rw [Matrix.one_mulVec, one_mul])
  have hω_bnd : ∀ t ∈ Set.Ici (0 : ℝ),
      (yg t - x t ∘ Sum.inl - 0) ⬝ᵥ (yg t - x t ∘ Sum.inl - 0) ≤ r₀ ^ 2 := fun t _ => by
    have hyg_eq : yg t - x t ∘ Sum.inl - 0 = ωTrue := by ext j; simp [yg, x]
    rw [hyg_eq]
    simp only [ωTrue, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq φ₀]
  have hsol := (hprob (yg := yg) (ya := a) (w := fun _ => 0) (nuA := fun _ => 0) (xiEHat := ξe)
    (xiETilde := fun _ => 0) (gHat := fun _ => gMag) (gTilde := fun _ => 0)
    (Θ := Θ) (S0 := 1) continuousOn_const hRinv_cont
    (fun t ht => ((isMatBound_iff _ _ _).mp (hR_bnds t ht)).1)
    (fun t ht w => (((isMatBound_iff _ _ _).mp (hR_bnds t ht)).2 w).1)
    (fun t ht w => (((isMatBound_iff _ _ _).mp (hR_bnds t ht)).2 w).2)
    (fun t _ => rfl)
    (fun t _ => by
      simp only [Θ, Matrix.cons_val_zero]
      dsimp [φ₀]
      rw [abs_of_pos (by positivity)]
      linarith [Real.pi_pos])
    (fun t _ => by simp [Θ])
    hω_bnd hx_deriv Matrix.isSymm_one
    (fun v => by rw [Matrix.one_mulVec, one_mul])
    (fun v => by rw [Matrix.one_mulVec, one_mul])
    (fun t ht => by
      have hnu0 : nuSensorEst (a t) 0 (ξe t) 0 gMag 0 +
          nuModelMismatch (a t - 0) (ξe t - 0) (gMag - 0) (x t ∘ Sum.inr) = 0 := by
        rw [← nu_eq_nuSensorEst_add_nuModelMismatch (x t ∘ Sum.inr) rfl rfl rfl]
        exact sub_eq_zero.mpr (hq1_eq t ht)
      dsimp only
      rw [hnu0]
      have h0 : Sum.elim (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ) = 0 := by
        ext (i | i) <;> rfl
      rw [h0, norm_zero]
      exact hdBar.le)).1
  exact ⟨S, hS0, hS, hx_ekf, hNB, hq1_eq, hsol⟩

end

end Papers.arxiv_2302_06265

end
