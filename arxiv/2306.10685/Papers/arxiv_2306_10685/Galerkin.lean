module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10685.WeakSolution

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Galerkin Approximations and Initial-Data Lipschitz Bounds (`arXiv:2306.10685`)

This module formalizes Section 3.1 (`sec:Galerkin`) and Section 3.2 (`sec:lips`, Lemma 3.1
`ICNS:lips`) of `arXiv:2306.10685`: the finite-dimensional Galerkin approximation `galerkinSol`
solving the periodic Navier-Stokes ODE system globally on `[0, T]` (`lop83.tex:844-895`),
its energy equality, projected weak identities, solution operator `galerkinSolOp : H d → Y d T`,
and quantitative initial-data Lipschitz bounds in dimensions $d = 2$ (uniform in `m` and `T`)
and $d = 3$ (exponential in $\lambda_{m-1} R^4$, uniform in `T`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 1. Finite-Dimensional Galerkin Basis Expansion `galerkinBasisSumV` -/

section GalerkinBasis

/-- Finite Galerkin expansion $\sum_{i < m} c_i w_i$ in `V d`. -/
def galerkinBasisSumV (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (c : EuclideanSpace ℝ (Fin m)) : V d :=
  ∑ i : Fin m, c i • UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) i.1

/-- Definitional unfolding of `galerkinBasisSumV`. -/
theorem galerkinBasisSumV_def (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    galerkinBasisSumV d hd m c =
      ∑ i : Fin m, c i • UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) i.1 := by
  rfl

/-- Additivity of `galerkinBasisSumV`. -/
theorem galerkinBasisSumV_add (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (c₁ c₂ : EuclideanSpace ℝ (Fin m)) :
    galerkinBasisSumV d hd m (c₁ + c₂) =
      galerkinBasisSumV d hd m c₁ + galerkinBasisSumV d hd m c₂ := by
  simp only [galerkinBasisSumV_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

/-- Subtractivity of `galerkinBasisSumV`. -/
theorem galerkinBasisSumV_sub (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (c₁ c₂ : EuclideanSpace ℝ (Fin m)) :
    galerkinBasisSumV d hd m (c₁ - c₂) =
      galerkinBasisSumV d hd m c₁ - galerkinBasisSumV d hd m c₂ := by
  simp only [galerkinBasisSumV_def, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `galerkinBasisSumV`. -/
theorem galerkinBasisSumV_smul (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (r : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) :
    galerkinBasisSumV d hd m (r • c) = r • galerkinBasisSumV d hd m c := by
  simp only [galerkinBasisSumV_def, PiLp.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

/-- Zero evaluation of `galerkinBasisSumV`. -/
@[simp]
theorem galerkinBasisSumV_zero (d : ℕ) (hd : 2 ≤ d) (m : ℕ) :
    galerkinBasisSumV d hd m 0 = 0 := by
  simp [galerkinBasisSumV_def]

/-- Embedding `galerkinBasisSumV` into `H d` agrees with `decoderH`. -/
@[simp]
theorem galerkinBasisSumV_toL2 (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    (galerkinBasisSumV d hd m c).toL2 = decoderH d hd m c := by
  rw [galerkinBasisSumV_def, decoderH_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, UnitAddTorus.stokesEigenbasisH1_toL2]

/-- The $H$-norm of `galerkinBasisSumV d hd m c` equals the Euclidean norm `‖c‖`. -/
theorem norm_galerkinBasisSumV_toL2 (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin m)) :
    ‖(galerkinBasisSumV d hd m c).toL2‖ = ‖c‖ := by
  rw [galerkinBasisSumV_toL2, norm_decoderH]

/-- Inner product formula in `V d` for `galerkinBasisSumV`. -/
theorem inner_galerkinBasisSumV_eq (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (c₁ c₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪galerkinBasisSumV d hd m c₁, galerkinBasisSumV d hd m c₂⟫_ℝ =
      ∑ i : Fin m, UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) i.1 * (c₁ i * c₂ i) := by
  rw [galerkinBasisSumV_def, galerkinBasisSumV_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  have hterm (j : Fin m) :
      ⟪c₁ i • UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) i.1,
        c₂ j • UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) j.1⟫_ℝ =
        if i = j then UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) i.1 * (c₁ i * c₂ i)
        else 0 := by
    rw [inner_smul_left, inner_smul_right, UnitAddTorus.inner_stokesEigenbasisH1_eq]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij, Fin.val_ne_of_ne hij]
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Squared $V$-norm of `galerkinBasisSumV` in terms of Stokes eigenvalues. -/
theorem norm_sq_galerkinBasisSumV_eq (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin m)) :
    ‖galerkinBasisSumV d hd m c‖ ^ 2 =
      ∑ i : Fin m, UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) i.1 * (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_galerkinBasisSumV_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Inverse Poincaré inequality for `galerkinBasisSumV` when `1 ≤ m`. -/
theorem norm_galerkinBasisSumV_le_of_pos (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (hm : 1 ≤ m)
    (c : EuclideanSpace ℝ (Fin m)) :
    ‖galerkinBasisSumV d hd m c‖ ≤
      Real.sqrt (UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) (m - 1)) * ‖c‖ := by
  have hnn : 0 ≤ UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) (m - 1) :=
    (UnitAddTorus.stokesEigenvalue_pos d hd Real.two_pi_pos.ne' (m - 1)).le
  have hsq : ‖galerkinBasisSumV d hd m c‖ ^ 2 ≤
      (Real.sqrt (UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) (m - 1)) * ‖c‖) ^ 2 := by
    rw [norm_sq_galerkinBasisSumV_eq, mul_pow, Real.sq_sqrt hnn, PiLp.norm_sq_eq_of_L2,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : i.1 ≤ m - 1 := by have := i.2; omega
    have hlam := UnitAddTorus.monotone_stokesEigenvalue d hd (2 * Real.pi) hi
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right hlam (sq_nonneg _)
  nlinarith [norm_nonneg (galerkinBasisSumV d hd m c),
    mul_nonneg (Real.sqrt_nonneg (UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) (m - 1)))
      (norm_nonneg c)]

end GalerkinBasis

/-! ### 2. Galerkin ODE Vector Field `galerkinCoeffField` -/

section GalerkinField

private theorem norm_galerkinBasisSumV_le_succ (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin m)) :
    ‖galerkinBasisSumV d hd m c‖ ≤
      Real.sqrt (UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) m) * ‖c‖ := by
  by_cases hm : m = 0
  · subst hm
    have hc : c = 0 := Subsingleton.elim _ _
    simp [hc]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
    have hlam : UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) (m - 1) ≤
        UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) m :=
      UnitAddTorus.monotone_stokesEigenvalue d hd (2 * Real.pi) (Nat.sub_le m 1)
    exact (norm_galerkinBasisSumV_le_of_pos d hd hm1 c).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlam) (norm_nonneg c))

private theorem stokesConvective_sum_left {d : ℕ} (hd3 : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    {ι : Type*} (s : Finset ι) (u : ι → UnitAddTorus.PeriodicSolenoidalH1 d L)
    (v w : UnitAddTorus.PeriodicSolenoidalH1 d L) :
    UnitAddTorus.stokesConvective (∑ i ∈ s, u i) v w =
      ∑ i ∈ s, UnitAddTorus.stokesConvective (u i) v w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [UnitAddTorus.stokesConvective_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, UnitAddTorus.stokesConvective_add_left hd3, ih]

private theorem stokesConvective_sum_mid {d : ℕ} (hd3 : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    {ι : Type*} (s : Finset ι) (u : UnitAddTorus.PeriodicSolenoidalH1 d L)
    (v : ι → UnitAddTorus.PeriodicSolenoidalH1 d L)
    (w : UnitAddTorus.PeriodicSolenoidalH1 d L) :
    UnitAddTorus.stokesConvective u (∑ i ∈ s, v i) w =
      ∑ i ∈ s, UnitAddTorus.stokesConvective u (v i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [UnitAddTorus.stokesConvective_zero_mid]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, UnitAddTorus.stokesConvective_add_mid hd3, ih]

private theorem stokesConvective_sum_right {d : ℕ} (hd3 : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    {ι : Type*} (s : Finset ι) (u v : UnitAddTorus.PeriodicSolenoidalH1 d L)
    (w : ι → UnitAddTorus.PeriodicSolenoidalH1 d L) :
    UnitAddTorus.stokesConvective u v (∑ i ∈ s, w i) =
      ∑ i ∈ s, UnitAddTorus.stokesConvective u v (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [UnitAddTorus.stokesConvective_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, UnitAddTorus.stokesConvective_add_right hd3, ih]

/-- Right-hand side vector field `F_m(c)` of the $m$-mode Galerkin ODE system (`eq. (21)`). -/
def galerkinCoeffField (d : ℕ) (hd : 2 ≤ d) (ν : ℝ) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦
    -ν * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) k.1 * c k -
      UnitAddTorus.stokesConvective (galerkinBasisSumV d hd m c) (galerkinBasisSumV d hd m c)
        (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1)

/-- Coordinate formula for `galerkinCoeffField`. -/
@[simp]
theorem galerkinCoeffField_apply (d : ℕ) (hd : 2 ≤ d) (ν : ℝ) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    galerkinCoeffField d hd ν m c k =
      -ν * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) k.1 * c k -
        UnitAddTorus.stokesConvective (galerkinBasisSumV d hd m c) (galerkinBasisSumV d hd m c)
          (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1) := by
  rfl

/-- Expansion of `galerkinCoeffField` into the quadratic ODE system (`eq. (21)`,
`lop83.tex:864`). -/
theorem galerkinCoeffField_eq_ode_system (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν : ℝ)
    (m : ℕ) (c : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    galerkinCoeffField d hd ν m c k =
      -ν * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) k.1 * c k -
        ∑ j : Fin m, ∑ l : Fin m, c j * c l *
          UnitAddTorus.stokesConvective
            (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) j.1)
            (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) l.1)
            (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1) := by
  rw [galerkinCoeffField_apply, galerkinBasisSumV_def, stokesConvective_sum_left hd3]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [UnitAddTorus.stokesConvective_smul_left, stokesConvective_sum_mid hd3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [UnitAddTorus.stokesConvective_smul_mid]
  ring

/-- Inner product identity for `galerkinCoeffField` against any Galerkin test vector. -/
theorem inner_galerkinCoeffField (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν : ℝ) (m : ℕ)
    (c η : EuclideanSpace ℝ (Fin m)) :
    ⟪galerkinCoeffField d hd ν m c, η⟫_ℝ =
      -ν * ⟪galerkinBasisSumV d hd m c, galerkinBasisSumV d hd m η⟫_ℝ -
        UnitAddTorus.stokesConvective (galerkinBasisSumV d hd m c) (galerkinBasisSumV d hd m c)
          (galerkinBasisSumV d hd m η) := by
  rw [PiLp.inner_apply, inner_galerkinBasisSumV_eq]
  conv_rhs => rw [galerkinBasisSumV_def (c := η)]
  rw [stokesConvective_sum_right hd3, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, galerkinCoeffField_apply,
    UnitAddTorus.stokesConvective_smul_right]
  ring

/-- Self-inner product identity for `galerkinCoeffField`, encoding skew-symmetry of convection. -/
theorem inner_self_galerkinCoeffField (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν : ℝ) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin m)) :
    ⟪c, galerkinCoeffField d hd ν m c⟫_ℝ = -ν * ‖galerkinBasisSumV d hd m c‖ ^ 2 := by
  rw [real_inner_comm, inner_galerkinCoeffField d hd hd3 ν m c c, real_inner_self_eq_norm_sq,
    UnitAddTorus.stokesConvective_self hd3, sub_zero]

/-- Local Lipschitz property of `galerkinCoeffField` on any closed ball `closedBall 0 R`. -/
theorem exists_lipschitzOnWith_galerkinCoeffField (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν : ℝ)
    (m : ℕ) (R : ℝ) :
    ∃ L : ℝ≥0,
      LipschitzOnWith L (galerkinCoeffField d hd ν m)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) := by
  obtain ⟨C, hC, hconv⟩ := UnitAddTorus.exists_stokesConvective_norm_bound hd3 (2 * Real.pi)
  let Λ : ℝ := UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) m
  have hΛ : 0 ≤ Λ := (UnitAddTorus.stokesEigenvalue_pos d hd Real.two_pi_pos.ne' m).le
  let L₀ : ℝ := |ν| * Λ + Real.sqrt (m : ℝ) * (2 * C * Real.sqrt Λ ^ 3 * max R 0)
  have hL₀ : 0 ≤ L₀ := by positivity
  refine ⟨⟨L₀, hL₀⟩, LipschitzOnWith.of_dist_le_mul fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right] at hc₁ hc₂
  have hc₁' : ‖c₁‖ ≤ max R 0 := hc₁.trans (le_max_left R 0)
  have hc₂' : ‖c₂‖ ≤ max R 0 := hc₂.trans (le_max_left R 0)
  rw [dist_eq_norm, dist_eq_norm]
  let lin : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun k ↦ -ν * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) k.1 * (c₁ k - c₂ k)
  let nonlin : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun k ↦
      UnitAddTorus.stokesConvective (galerkinBasisSumV d hd m c₁) (galerkinBasisSumV d hd m c₁)
          (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1) -
        UnitAddTorus.stokesConvective (galerkinBasisSumV d hd m c₂) (galerkinBasisSumV d hd m c₂)
          (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1)
  have hsplit : galerkinCoeffField d hd ν m c₁ - galerkinCoeffField d hd ν m c₂ = lin - nonlin := by
    ext k
    simp only [PiLp.sub_apply, galerkinCoeffField_apply, lin, nonlin]
    ring
  have hlin_norm : ‖lin‖ ≤ |ν| * Λ * ‖c₁ - c₂‖ := by
    have hsq : ‖lin‖ ^ 2 ≤ (|ν| * Λ * ‖c₁ - c₂‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hlam_k : UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) k.1 ≤ Λ :=
        UnitAddTorus.monotone_stokesEigenvalue d hd (2 * Real.pi) k.2.le
      have hlam_k0 : 0 ≤ UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) k.1 :=
        (UnitAddTorus.stokesEigenvalue_pos d hd Real.two_pi_pos.ne' k.1).le
      simp only [lin, Real.norm_eq_abs, sq_abs]
      calc (-ν * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) k.1 * (c₁ k - c₂ k)) ^ 2
          = (|ν| * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) k.1) ^ 2 *
              (c₁ k - c₂ k) ^ 2 := by simp only [mul_pow, sq_abs]; ring
        _ ≤ (|ν| * Λ) ^ 2 * (c₁ k - c₂ k) ^ 2 := by gcongr
    nlinarith [norm_nonneg lin, mul_nonneg (mul_nonneg (abs_nonneg ν) hΛ) (norm_nonneg (c₁ - c₂))]
  have hnonlin_coord (k : Fin m) :
      |nonlin k| ≤ 2 * C * Real.sqrt Λ ^ 3 * max R 0 * ‖c₁ - c₂‖ := by
    let u₁ := galerkinBasisSumV d hd m c₁
    let u₂ := galerkinBasisSumV d hd m c₂
    let w := UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1
    have hu₁ : ‖u₁‖ ≤ Real.sqrt Λ * max R 0 :=
      (norm_galerkinBasisSumV_le_succ d hd m c₁).trans
        (mul_le_mul_of_nonneg_left hc₁' (Real.sqrt_nonneg Λ))
    have hu₂ : ‖u₂‖ ≤ Real.sqrt Λ * max R 0 :=
      (norm_galerkinBasisSumV_le_succ d hd m c₂).trans
        (mul_le_mul_of_nonneg_left hc₂' (Real.sqrt_nonneg Λ))
    have hudiff : ‖u₁ - u₂‖ ≤ Real.sqrt Λ * ‖c₁ - c₂‖ := by
      simpa only [u₁, u₂, ← galerkinBasisSumV_sub] using
        norm_galerkinBasisSumV_le_succ d hd m (c₁ - c₂)
    have hw : ‖w‖ ≤ Real.sqrt Λ := by
      have hlam_k : UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) k.1 ≤ Λ :=
        UnitAddTorus.monotone_stokesEigenvalue d hd (2 * Real.pi) k.2.le
      have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt Λ) ^ 2 := by
        rw [UnitAddTorus.norm_sq_stokesEigenbasisH1, Real.sq_sqrt hΛ]
        exact hlam_k
      nlinarith [norm_nonneg w, Real.sqrt_nonneg Λ]
    have hdiff : nonlin k =
        UnitAddTorus.stokesConvective (u₁ - u₂) u₁ w +
          UnitAddTorus.stokesConvective u₂ (u₁ - u₂) w := by
      simp only [nonlin]
      rw [UnitAddTorus.stokesConvective_sub_left hd3, UnitAddTorus.stokesConvective_sub_mid hd3]
      ring
    rw [hdiff]
    calc |UnitAddTorus.stokesConvective (u₁ - u₂) u₁ w +
            UnitAddTorus.stokesConvective u₂ (u₁ - u₂) w|
        ≤ |UnitAddTorus.stokesConvective (u₁ - u₂) u₁ w| +
            |UnitAddTorus.stokesConvective u₂ (u₁ - u₂) w| := abs_add_le _ _
      _ ≤ C * ‖u₁ - u₂‖ * ‖u₁‖ * ‖w‖ + C * ‖u₂‖ * ‖u₁ - u₂‖ * ‖w‖ :=
          add_le_add (hconv _ _ _) (hconv _ _ _)
      _ ≤ C * (Real.sqrt Λ * ‖c₁ - c₂‖) * (Real.sqrt Λ * max R 0) * Real.sqrt Λ +
            C * (Real.sqrt Λ * max R 0) * (Real.sqrt Λ * ‖c₁ - c₂‖) * Real.sqrt Λ := by
          gcongr
      _ = 2 * C * Real.sqrt Λ ^ 3 * max R 0 * ‖c₁ - c₂‖ := by ring
  have hnonlin_norm :
      ‖nonlin‖ ≤ Real.sqrt (m : ℝ) * (2 * C * Real.sqrt Λ ^ 3 * max R 0) * ‖c₁ - c₂‖ := by
    have hsq : ‖nonlin‖ ^ 2 ≤
        (Real.sqrt (m : ℝ) * (2 * C * Real.sqrt Λ ^ 3 * max R 0) * ‖c₁ - c₂‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ k : Fin m, ‖nonlin.ofLp k‖ ^ 2
          ≤ ∑ _k : Fin m, (2 * C * Real.sqrt Λ ^ 3 * max R 0 * ‖c₁ - c₂‖) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hnonlin_coord k) 2
        _ = (m : ℝ) * (2 * C * Real.sqrt Λ ^ 3 * max R 0 * ‖c₁ - c₂‖) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Real.sqrt (m : ℝ) * (2 * C * Real.sqrt Λ ^ 3 * max R 0) * ‖c₁ - c₂‖) ^ 2 := by
            conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            ring
    nlinarith [norm_nonneg nonlin,
      show 0 ≤ Real.sqrt (m : ℝ) * (2 * C * Real.sqrt Λ ^ 3 * max R 0) * ‖c₁ - c₂‖ by positivity]
  rw [hsplit]
  calc ‖lin - nonlin‖ ≤ ‖lin‖ + ‖nonlin‖ := norm_sub_le _ _
    _ ≤ |ν| * Λ * ‖c₁ - c₂‖ +
          Real.sqrt (m : ℝ) * (2 * C * Real.sqrt Λ ^ 3 * max R 0) * ‖c₁ - c₂‖ :=
        add_le_add hlin_norm hnonlin_norm
    _ = L₀ * ‖c₁ - c₂‖ := by dsimp [L₀]; ring

/-- Global continuity of `galerkinCoeffField` for `d ≤ 3`. -/
theorem continuous_galerkinCoeffField (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν : ℝ) (m : ℕ) :
    Continuous (galerkinCoeffField d hd ν m) := by
  rw [continuous_iff_continuousAt]
  intro c
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_galerkinCoeffField d hd hd3 ν m (‖c‖ + 1)
  have hmem : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (‖c‖ + 1) ∈ 𝓝 c := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds c one_pos) fun x hx ↦ ?_
    rw [mem_closedBall, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 1 + ‖c‖ := add_le_add hx.le le_rfl
      _ = ‖c‖ + 1 := add_comm 1 ‖c‖
  exact hL.continuousOn.continuousAt hmem

end GalerkinField

/-! ### 3. Global Galerkin ODE Solution `galerkinCoeffSol` -/

section GalerkinODESolution

private theorem hasDerivWithinAt_intervalIntegral_of_continuousOn {T : ℝ} (hT : 0 ≤ T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) (Set.Icc 0 T) t := by
  let gext : ℝ → E := fun r ↦ g (Set.projIcc 0 T hT r)
  have hgext : Continuous gext :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (Set.projIcc 0 T hT r).2
  have hd : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, gext s) (gext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hgext.intervalIntegrable 0 t)
      hgext.stronglyMeasurable.stronglyMeasurableAtFilter hgext.continuousAt
  have heq : ∀ r ∈ Set.Icc 0 T,
      (∫ s in (0 : ℝ)..r, g s) = ∫ s in (0 : ℝ)..r, gext s := fun r hr ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hs
    exact congrArg g (congrArg Subtype.val (Set.projIcc_of_mem hT ⟨hs.1, hs.2.trans hr.2⟩)).symm
  have hd' : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (gext t) (Set.Icc 0 T) t :=
    hd.hasDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq) (heq t ht)
  simpa only [gext, Set.projIcc_of_mem hT ht] using hd'

private def clampedCoeffField (d : ℕ) (hd : 2 ≤ d) (ν : ℝ) (m : ℕ) (R : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  galerkinCoeffField d hd ν m (radialBallProj R c)

private theorem continuous_clampedCoeffField (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν : ℝ)
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : Continuous (clampedCoeffField d hd ν m R) :=
  (continuous_galerkinCoeffField d hd hd3 ν m).comp (lipschitzWith_radialBallProj hR).continuous

private def clampedLipschitzConst (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν : ℝ)
    (m : ℕ) (R : ℝ) : ℝ≥0 :=
  Classical.choose (exists_lipschitzOnWith_galerkinCoeffField d hd hd3 ν m R)

private theorem lipschitzWith_clampedCoeffField (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν : ℝ)
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith (clampedLipschitzConst d hd hd3 ν m R) (clampedCoeffField d hd ν m R) := by
  have hL : LipschitzOnWith (clampedLipschitzConst d hd hd3 ν m R) (galerkinCoeffField d hd ν m)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :=
    Classical.choose_spec (exists_lipschitzOnWith_galerkinCoeffField d hd hd3 ν m R)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hx := radialBallProj_mem_closedBall hR x
  have hy := radialBallProj_mem_closedBall hR y
  calc dist (clampedCoeffField d hd ν m R x) (clampedCoeffField d hd ν m R y)
      ≤ (clampedLipschitzConst d hd hd3 ν m R : ℝ) *
          dist (radialBallProj R x) (radialBallProj R y) := hL.dist_le_mul _ hx _ hy
    _ ≤ (clampedLipschitzConst d hd hd3 ν m R : ℝ) * dist x y := by
        gcongr
        simpa using (lipschitzWith_radialBallProj hR).dist_le_mul x y

private theorem isCaratheodoryLipschitzOn_clamped (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ)
    (hT : 0 ≤ T) (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ODE.IsCaratheodoryLipschitzOn (fun _ c ↦ clampedCoeffField d hd ν m R c) 0 T
      (fun _ ↦ (clampedLipschitzConst d hd hd3 ν m R : ℝ)) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hT, continuousOn_const.integrableOn_Icc, Filter.Eventually.of_forall fun _ ↦
      (clampedLipschitzConst d hd hd3 ν m R).coe_nonneg,
    fun _ ↦ aestronglyMeasurable_const, continuousOn_const.integrableOn_Icc,
    Filter.Eventually.of_forall fun _ x y ↦ ?_⟩
  simpa only [dist_eq_norm] using (lipschitzWith_clampedCoeffField d hd hd3 ν m hR).dist_le_mul x y

private def galerkinCoeffSolOfInit (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (c₀ : EuclideanSpace ℝ (Fin m)) : ℝ → EuclideanSpace ℝ (Fin m) :=
  (isCaratheodoryLipschitzOn_clamped d hd hd3 ν T hT m
    (by positivity : 0 ≤ ‖c₀‖ + 1)).forwardSol c₀

/-- Global Galerkin ODE coefficient trajectory `t ↦ d^m(t)` on `[0, T]`, constructed via
a radial ball clamp and `ODE.IsCaratheodoryLipschitzOn.forwardSol`. -/
def galerkinCoeffSol (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T) (m : ℕ)
    (u₀ : H d) : ℝ → EuclideanSpace ℝ (Fin m) :=
  galerkinCoeffSolOfInit d hd hd3 ν T hT m (encoderH d hd m u₀)

/-- `galerkinCoeffSol` depends on `u₀` only through `projH d hd m u₀`. -/
theorem galerkinCoeffSol_projH (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (u₀ : H d) :
    galerkinCoeffSol d hd hd3 ν T hT m (projH d hd m u₀) =
      galerkinCoeffSol d hd hd3 ν T hT m u₀ := by
  simp only [galerkinCoeffSol, projH_def, encoderH_decoderH]

/-- Continuity of `galerkinCoeffSol` on `[0, T]`. -/
theorem continuousOn_galerkinCoeffSol (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (u₀ : H d) :
    ContinuousOn (galerkinCoeffSol d hd hd3 ν T hT m u₀) (Set.Icc 0 T) :=
  ODE.IsCaratheodoryLipschitzOn.continuousOn_forwardSol _ _

/-- Initial value of `galerkinCoeffSol` at `t = 0`. -/
@[simp]
theorem galerkinCoeffSol_zero (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (u₀ : H d) :
    galerkinCoeffSol d hd hd3 ν T hT m u₀ 0 = encoderH d hd m u₀ :=
  ODE.IsCaratheodoryLipschitzOn.forwardSol_initial _ _

private theorem inner_clampedCoeffField_nonpos (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) {ν : ℝ}
    (hν : 0 ≤ ν) (m : ℕ) {R : ℝ} (hR : 0 < R) (c : EuclideanSpace ℝ (Fin m)) :
    ⟪c, clampedCoeffField d hd ν m R c⟫_ℝ ≤ 0 := by
  rw [clampedCoeffField, radialBallProj_def]
  split_ifs with hc
  · rw [inner_self_galerkinCoeffField d hd hd3 ν m c]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hν) (sq_nonneg _)
  · have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le hR (lt_of_not_ge hc).le
    let p : EuclideanSpace ℝ (Fin m) := (R / ‖c‖) • c
    have hc_eq : c = (‖c‖ / R) • p := by
      rw [smul_smul, show (‖c‖ / R) * (R / ‖c‖) = 1 by field_simp [hR.ne', hc_pos.ne'], one_smul]
    calc ⟪c, galerkinCoeffField d hd ν m p⟫_ℝ
        = (‖c‖ / R) * ⟪p, galerkinCoeffField d hd ν m p⟫_ℝ := by
          conv_lhs => rw [hc_eq]
          rw [real_inner_smul_left]
      _ = (‖c‖ / R) * (-ν * ‖galerkinBasisSumV d hd m p‖ ^ 2) := by
          rw [inner_self_galerkinCoeffField d hd hd3 ν m p]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc_pos.le hR.le)
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hν) (sq_nonneg _))

private theorem hasDerivWithinAt_galerkinCoeffSol_clamped (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3)
    (ν T : ℝ) (hT : 0 ≤ T) (m : ℕ) (u₀ : H d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (galerkinCoeffSol d hd hd3 ν T hT m u₀)
      (clampedCoeffField d hd ν m (‖encoderH d hd m u₀‖ + 1)
        (galerkinCoeffSol d hd hd3 ν T hT m u₀ t)) (Set.Icc 0 T) t := by
  let c₀ := encoderH d hd m u₀
  let R := ‖c₀‖ + 1
  have hR : 0 ≤ R := by positivity
  let hf := isCaratheodoryLipschitzOn_clamped d hd hd3 ν T hT m hR
  have hcont_g : ContinuousOn (fun s ↦ clampedCoeffField d hd ν m R (hf.forwardSol c₀ s))
      (Set.Icc 0 T) :=
    (continuous_clampedCoeffField d hd hd3 ν m hR).comp_continuousOn (hf.continuousOn_forwardSol c₀)
  have hd_int := (hasDerivWithinAt_intervalIntegral_of_continuousOn hT hcont_g ht).const_add c₀
  have heq : ∀ r ∈ Set.Icc 0 T,
      galerkinCoeffSol d hd hd3 ν T hT m u₀ r =
        c₀ + ∫ s in (0 : ℝ)..r, clampedCoeffField d hd ν m R (hf.forwardSol c₀ s) := fun r hr ↦
    hf.forwardSol_eq_add_intervalIntegral c₀ r hr
  exact hd_int.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq) (heq t ht)

/-- A priori energy bound: for `0 ≤ ν`, `‖galerkinCoeffSol ... t‖ ≤ ‖encoderH d hd m u₀‖` on
`[0, T]`, keeping the solution strictly inside the radial clamp ball. -/
theorem norm_galerkinCoeffSol_le (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) {ν T : ℝ} (hν : 0 ≤ ν)
    (hT : 0 ≤ T) (m : ℕ) (u₀ : H d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖galerkinCoeffSol d hd hd3 ν T hT m u₀ t‖ ≤ ‖encoderH d hd m u₀‖ := by
  let c := galerkinCoeffSol d hd hd3 ν T hT m u₀
  let R := ‖encoderH d hd m u₀‖ + 1
  have hR : 0 < R := by positivity
  have hcont : ContinuousOn (fun s ↦ ‖c s‖ ^ 2) (Set.Icc 0 T) :=
    ((continuousOn_galerkinCoeffSol d hd hd3 ν T hT m u₀).norm).pow 2
  have hanti : AntitoneOn (fun s ↦ ‖c s‖ ^ 2) (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r ↦ 2 * ⟪c r, clampedCoeffField d hd ν m R (c r)⟫_ℝ)
      (convex_Icc 0 T) hcont (fun r hr ↦ ?_) (fun r _ ↦ ?_)
    · exact ((hasDerivWithinAt_galerkinCoeffSol_clamped d hd hd3 ν T hT m u₀
        (interior_subset hr)).norm_sq).mono interior_subset
    · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (inner_clampedCoeffField_nonpos d hd hd3 hν m hR (c r))
  have hsq : ‖c t‖ ^ 2 ≤ ‖encoderH d hd m u₀‖ ^ 2 := by
    simpa only [c, galerkinCoeffSol_zero] using hanti (Set.left_mem_Icc.2 hT) ht ht.1
  nlinarith [norm_nonneg (c t), norm_nonneg (encoderH d hd m u₀)]

private theorem clampedCoeffField_eq_galerkinCoeffField_of_nonneg (d : ℕ) (hd : 2 ≤ d)
    (hd3 : d ≤ 3) {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) (m : ℕ) (u₀ : H d) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    clampedCoeffField d hd ν m (‖encoderH d hd m u₀‖ + 1)
        (galerkinCoeffSol d hd hd3 ν T hT m u₀ t) =
      galerkinCoeffField d hd ν m (galerkinCoeffSol d hd hd3 ν T hT m u₀ t) := by
  have hle : ‖galerkinCoeffSol d hd hd3 ν T hT m u₀ t‖ ≤ ‖encoderH d hd m u₀‖ + 1 :=
    (norm_galerkinCoeffSol_le d hd hd3 hν hT m u₀ ht).trans (by linarith)
  rw [clampedCoeffField, radialBallProj_of_mem_closedBall]
  rwa [mem_closedBall, dist_zero_right]

/-- Unclamped integral equation satisfied by `galerkinCoeffSol` on `[0, T]` when `0 ≤ ν`. -/
theorem galerkinCoeffSol_eq_add_intervalIntegral (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) {ν T : ℝ}
    (hν : 0 ≤ ν) (hT : 0 ≤ T) (m : ℕ) (u₀ : H d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    galerkinCoeffSol d hd hd3 ν T hT m u₀ t =
      encoderH d hd m u₀ +
        ∫ s in (0 : ℝ)..t,
          galerkinCoeffField d hd ν m (galerkinCoeffSol d hd hd3 ν T hT m u₀ s) := by
  let c₀ := encoderH d hd m u₀
  let hf := isCaratheodoryLipschitzOn_clamped d hd hd3 ν T hT m (by positivity : 0 ≤ ‖c₀‖ + 1)
  have heq := hf.forwardSol_eq_add_intervalIntegral c₀ t ht
  change galerkinCoeffSol d hd hd3 ν T hT m u₀ t = _ at heq
  rw [heq]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  exact clampedCoeffField_eq_galerkinCoeffField_of_nonneg d hd hd3 hν hT m u₀
    ⟨hs.1, hs.2.trans ht.2⟩

/-- Pointwise `HasDerivWithinAt` on `[0, T]` for `galerkinCoeffSol` when `0 ≤ ν`. -/
theorem hasDerivWithinAt_galerkinCoeffSol (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) {ν T : ℝ}
    (hν : 0 ≤ ν) (hT : 0 ≤ T) (m : ℕ) (u₀ : H d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (galerkinCoeffSol d hd hd3 ν T hT m u₀)
      (galerkinCoeffField d hd ν m (galerkinCoeffSol d hd hd3 ν T hT m u₀ t)) (Set.Icc 0 T) t := by
  rw [← clampedCoeffField_eq_galerkinCoeffField_of_nonneg d hd hd3 hν hT m u₀ ht]
  exact hasDerivWithinAt_galerkinCoeffSol_clamped d hd hd3 ν T hT m u₀ ht

/-- Interior `HasDerivAt` on `(0, T)` for `galerkinCoeffSol` when `0 ≤ ν`. -/
theorem hasDerivAt_galerkinCoeffSol (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) {ν T : ℝ} (hν : 0 ≤ ν)
    (hT : 0 ≤ T) (m : ℕ) (u₀ : H d) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (galerkinCoeffSol d hd hd3 ν T hT m u₀)
      (galerkinCoeffField d hd ν m (galerkinCoeffSol d hd hd3 ν T hT m u₀ t)) t :=
  (hasDerivWithinAt_galerkinCoeffSol d hd hd3 hν hT m u₀ (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Uniqueness on `[0, T]` of any continuous solution to the unclamped Galerkin ODE. -/
theorem eqOn_galerkinCoeffSol_of_hasDerivWithinAt (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) (m : ℕ) (u₀ : H d)
    {x : ℝ → EuclideanSpace ℝ (Fin m)} (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx0 : x 0 = encoderH d hd m u₀)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x (galerkinCoeffField d hd ν m (x t)) (Set.Icc 0 T) t) :
    Set.EqOn x (galerkinCoeffSol d hd hd3 ν T hT m u₀) (Set.Icc 0 T) := by
  let c₀ := encoderH d hd m u₀
  let R := ‖c₀‖ + 1
  have hnorm_anti : AntitoneOn (fun s ↦ ‖x s‖ ^ 2) (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) ((hx_cont.norm).pow 2)
      (fun r hr ↦ ((hx_deriv r (interior_subset hr)).norm_sq).mono interior_subset)
      (fun r _ ↦ ?_)
    rw [inner_self_galerkinCoeffField d hd hd3 ν m (x r)]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hν) (sq_nonneg _))
  have hx_bound : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ R := fun t ht ↦ by
    have hsq : ‖x t‖ ^ 2 ≤ ‖c₀‖ ^ 2 := by
      simpa only [hx0] using hnorm_anti (Set.left_mem_Icc.2 hT) ht ht.1
    have hle : ‖x t‖ ≤ ‖c₀‖ := by nlinarith [norm_nonneg (x t), norm_nonneg c₀]
    exact hle.trans (by dsimp [R]; linarith)
  have hfield_cont : ContinuousOn (fun s ↦ galerkinCoeffField d hd ν m (x s)) (Set.Icc 0 T) :=
    (continuous_galerkinCoeffField d hd hd3 ν m).comp_continuousOn hx_cont
  let hf := isCaratheodoryLipschitzOn_clamped d hd hd3 ν T hT m (by positivity : 0 ≤ R)
  refine hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont fun t ht ↦ ?_
  have hint : IntervalIntegrable (fun s ↦ galerkinCoeffField d hd ν m (x s)) volume 0 t :=
    (hfield_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx_cont.mono (Set.Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hx_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hs.1
      (hs.2.trans_le ht.2))) hint
  have hcongr : (∫ s in (0 : ℝ)..t, galerkinCoeffField d hd ν m (x s)) =
      ∫ s in (0 : ℝ)..t, clampedCoeffField d hd ν m R (x s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hmem : x s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
      rw [mem_closedBall, dist_zero_right]
      exact hx_bound s ⟨hs.1, hs.2.trans ht.2⟩
    rw [clampedCoeffField, radialBallProj_of_mem_closedBall hmem]
  rw [← hcongr, hftc, hx0]
  abel

end GalerkinODESolution

end Papers.arxiv_2306_10685

