module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xintai Chen, Biqian Feng, Yongpeng Wu,
   Derrick Wing Kwan Ng, Robert Schober, "Joint Beamforming and Antenna Movement Design for
   Moveable Antenna Systems Based on Statistical CSI", arXiv:2308.06720 (v1),
   https://arxiv.org/abs/2308.06720v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06720.ChannelModel
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Smoothness and Lipschitz Gradient of MIMO Achievable Rate Objectives

This module proves $C^2$ smoothness, Fréchet differentiability, explicit Hermitian covariance
gradients, and Lipschitz continuity of the Hilbert-space gradient for the far-field
movable-antenna MIMO channel model and achievable rate objectives (Section II-A, eqs. (2)–(10) of
`arXiv:2308.06720v1`) on compact convex subsets of the joint position-covariance design space
`JointDesignSpace m n`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_06720.JointDesignSpace`, `Papers.arxiv_2308_06720.coordToMatrix`:
  joint real Hilbert space `(t, r, Q)` and matrix identification for the covariance block.
* `Papers.arxiv_2308_06720.contDiff_propagationDistDiff`,
  `Papers.arxiv_2308_06720.contDiff_steeringVector`,
  `Papers.arxiv_2308_06720.contDiff_losChannelMatrix`: global `ContDiff ℝ 2` regularity of
  the propagation distance difference, steering vectors, and line-of-sight channel matrix, plus
  finite-sum and composite channel smoothness (`contDiff_channelMatrix`,
  `contDiff_sum_channelMatrix`, `contDiff_finiteScatterChannelMatrix`).
* `Papers.arxiv_2308_06720.contDiffOn_achievableRate_of_contDiff`,
  `Papers.arxiv_2308_06720.mem_det_re_signalPlusNoiseMatrix_pos_of_posSemidef`: `C²` regularity
  of `achievableRate` on the open positive-determinant locus, containing every point with
  positive semidefinite covariance `Q`.
* `Papers.arxiv_2308_06720.covGradAchievableRate`,
  `Papers.arxiv_2308_06720.isHermitian_covGradAchievableRate`,
  `Papers.arxiv_2308_06720.norm_re_trace_conjTranspose_mul_le`,
  `Papers.arxiv_2308_06720.hasFDerivAt_achievableRate_cov`,
  `Papers.arxiv_2308_06720.hasGradientAt_achievableRate_coord`,
  `Papers.arxiv_2308_06720.isHermitian_coordToMatrix_grad_achievableRate_coord`: explicit
  Hermitian matrix gradient, Fréchet derivative, and `PiLp 2` Hilbert-space gradient of
  `Q ↦ achievableRate σ H Q` at positive semidefinite `Q`.
* `Papers.arxiv_2308_06720.differentiableAt_and_lipschitz_gradient_of_contDiffOn`,
  `Papers.arxiv_2308_06720.achievableRate_diff_and_lipOn`,
  `Papers.arxiv_2308_06720.avgAchievableRate_diff_and_lipOn`,
  `Papers.arxiv_2308_06720.avgAchievableRate_diff_and_lipOn_of_dominated`,
  `Papers.arxiv_2308_06720.isHermitian_coordToMatrix_grad_avgAchievableRate`,
  `Papers.arxiv_2308_06720.isHermitian_coordToMatrix_grad_avgAchievableRate_of_finite`:
  differentiability, Lipschitz-continuous Hilbert-space gradient on convex compact subsets `C`, and
  Hermitian symmetry of the covariance-block gradient for deterministic, finite-space, and
  general-measure dominated stochastic achievable-rate objectives (eq. (12c)).
-/

public section

namespace Papers.arxiv_2308_06720

open Matrix Complex MeasureTheory Filter Topology

section DetOperatorBridge
open scoped Matrix.Norms.Operator

private noncomputable def detAffineLin {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype m] [DecidableEq m]
    (A₀ : Matrix m m ℂ) (L : E →ₗ[ℂ] Matrix m m ℂ) (x : E) : E →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v : E ↦ (A₀ + L x).det * ((A₀ + L x)⁻¹ * L v).trace
       map_add' := fun u v ↦ by rw [map_add, mul_add, Matrix.trace_add, mul_add]
       map_smul' := fun c v ↦ by
         simp only [RingHom.id_apply, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
         ring } : E →ₗ[ℂ] ℂ)

private lemma hasFDerivAt_det_affine_op {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype m] [DecidableEq m]
    (A₀ : Matrix m m ℂ) (L : E →ₗ[ℂ] Matrix m m ℂ) {x : E}
    (hdet : IsUnit (A₀ + L x).det) :
    HasFDerivAt (fun y : E ↦ (A₀ + L y).det) (detAffineLin A₀ L x) x := by
  let Lc : E →L[ℂ] Matrix m m ℂ := LinearMap.toContinuousLinearMap L
  have haff : HasFDerivAt (fun y : E ↦ A₀ + L y) Lc x :=
    ((hasFDerivAt_const A₀ x).add Lc.hasFDerivAt).congr_fderiv (zero_add Lc)
  have hcomp := (Matrix.hasFDerivAt_det hdet).comp x haff
  refine hcomp.congr_fderiv ?_
  ext v
  rfl

end DetOperatorBridge

open scoped Matrix.Norms.Frobenius ComplexOrder InnerProductSpace

noncomputable section

variable {k m n : Type*}

/-! ### Joint Design Hilbert Space and Matrix Identification -/

/-- Joint finite-dimensional real Hilbert space of transmit antenna positions `t`, receive antenna
positions `r`, and transmit covariance matrix coordinates `Q`. -/
abbrev JointDesignSpace (m n : Type*) :=
  WithLp 2 (WithLp 2 (PiLp 2 (fun _ : n ↦ EuclideanSpace ℝ (Fin 2)) ×
    PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 2))) × PiLp 2 (fun _ : n × n ↦ ℂ))

/-- Canonical identification of `PiLp 2 (fun _ : n × n ↦ ℂ)` with `Matrix n n ℂ`. -/
def coordToMatrix {n : Type*} (q : PiLp 2 (fun _ : n × n ↦ ℂ)) : Matrix n n ℂ :=
  fun i j ↦ q (i, j)

lemma coordToMatrix_def {n : Type*} (q : PiLp 2 (fun _ : n × n ↦ ℂ)) :
    coordToMatrix q = fun i j ↦ q (i, j) := by
  unfold coordToMatrix
  rfl

@[simp]
lemma coordToMatrix_apply {n : Type*} (q : PiLp 2 (fun _ : n × n ↦ ℂ)) (i j : n) :
    coordToMatrix q i j = q (i, j) := by
  unfold coordToMatrix
  rfl

/-- `coordToMatrix` preserves the Frobenius norm. -/
theorem norm_coordToMatrix {n : Type*} [Fintype n] (q : PiLp 2 (fun _ : n × n ↦ ℂ)) :
    ‖coordToMatrix q‖ = ‖q‖ := by
  have hsq : ‖coordToMatrix q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [frobenius_norm_sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    rfl
  nlinarith [norm_nonneg (coordToMatrix q), norm_nonneg q]

private def matrixFrobeniusCLE (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℂ ≃L[ℝ] (m → n → ℂ) :=
  let e : Matrix m n ℂ ≃ₗ[ℝ] (m → n → ℂ) :=
    { toFun := fun M i j ↦ M i j
      invFun := fun M ↦ Matrix.of M
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  e.toContinuousLinearEquivOfBounds 1 (Real.sqrt (Fintype.card m * Fintype.card n))
    (fun M ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg M)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg M)]
      intro j
      exact Matrix.norm_apply_le_frobenius_norm M i j)
    (fun f ↦ by
      have hsq : ‖Matrix.of f‖ ^ 2 ≤ (Real.sqrt (Fintype.card m * Fintype.card n) * ‖f‖) ^ 2 := by
        rw [frobenius_norm_sq, mul_pow,
          Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        calc
          ∑ i : m, ∑ j : n, ‖f i j‖ ^ 2
            ≤ ∑ _i : m, ∑ _j : n, ‖f‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) 2
          _ = (Fintype.card m * Fintype.card n : ℝ) * ‖f‖ ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).2)

private lemma contDiff_of_matrix_entries {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] {r : WithTop ℕ∞} {f : E → Matrix m n ℂ}
    (hf : ∀ i j, ContDiff ℝ r (fun x ↦ f x i j)) :
    ContDiff ℝ r f := by
  rw [← (matrixFrobeniusCLE m n).comp_contDiff_iff]
  exact contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ hf i j

private lemma contDiff_matrix_entry {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] {r : WithTop ℕ∞} {f : E → Matrix m n ℂ}
    (hf : ContDiff ℝ r f) (i : m) (j : n) :
    ContDiff ℝ r (fun x ↦ f x i j) := by
  have hcomp : ContDiff ℝ r (fun x ↦ (matrixFrobeniusCLE m n) (f x)) :=
    (matrixFrobeniusCLE m n).contDiff.comp hf
  exact contDiff_pi.mp ((contDiff_pi.mp hcomp) i) j

/-- Smoothness of the transmit-position coordinate projection out of `JointDesignSpace m n`. -/
theorem contDiff_joint_tx [Fintype m] [Fintype n] :
    ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦
      (z.ofLp.1.ofLp.1 : n → EuclideanSpace ℝ (Fin 2))) :=
  PiLp.contDiff_ofLp.comp (contDiff_fst.comp (WithLp.contDiff_ofLp.comp
    (contDiff_fst.comp WithLp.contDiff_ofLp)))

/-- Smoothness of the receive-position coordinate projection out of `JointDesignSpace m n`. -/
theorem contDiff_joint_rx [Fintype m] [Fintype n] :
    ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦
      (z.ofLp.1.ofLp.2 : m → EuclideanSpace ℝ (Fin 2))) :=
  PiLp.contDiff_ofLp.comp (contDiff_snd.comp (WithLp.contDiff_ofLp.comp
    (contDiff_fst.comp WithLp.contDiff_ofLp)))

/-- Smoothness of each matrix entry of `coordToMatrix z.ofLp.2` on `JointDesignSpace m n`. -/
theorem contDiff_joint_coordToMatrix_apply [Fintype m] [Fintype n] (i j : n) :
    ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦ coordToMatrix z.ofLp.2 i j) := by
  have hq : ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦ z.ofLp.2) :=
    contDiff_snd.comp WithLp.contDiff_ofLp
  have heq : (fun z : JointDesignSpace m n ↦ coordToMatrix z.ofLp.2 i j) =
      (fun q : PiLp 2 (fun _ : n × n ↦ ℂ) ↦ q (i, j)) ∘
        (fun z : JointDesignSpace m n ↦ z.ofLp.2) := by
    ext z
    exact coordToMatrix_apply z.ofLp.2 i j
  rw [heq]
  exact (contDiff_piLp_apply (p := 2) (i := (i, j))).comp hq

/-! ### Smoothness of Propagation Distance, Steering Vectors, and Channel Matrices -/

/-- The far-field propagation distance difference `ρ(p, θ, φ)` is `C²` on `ℝ²`. -/
theorem contDiff_propagationDistDiff (θ φ : ℝ) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ propagationDistDiff p θ φ) := by
  have h0 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    contDiff_piLp_apply (p := 2)
  have h1 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    contDiff_piLp_apply (p := 2)
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ propagationDistDiff p θ φ) =
      fun p ↦ p 0 * Real.sin θ * Real.cos φ + p 1 * Real.cos θ := by
    ext p
    exact propagationDistDiff_def p θ φ
  rw [heq]
  exact ((h0.mul contDiff_const).mul contDiff_const).add (h1.mul contDiff_const)

/-- The far-field steering/response vector `p ↦ steeringVector lam p θ φ` is `C²`. -/
theorem contDiff_steeringVector [Fintype k] (lam θ φ : ℝ) :
    ContDiff ℝ 2 (fun p : k → EuclideanSpace ℝ (Fin 2) ↦ steeringVector lam p θ φ) := by
  refine contDiff_pi' fun i ↦ ?_
  have heq : (fun p : k → EuclideanSpace ℝ (Fin 2) ↦ steeringVector lam p θ φ i) =
      fun p ↦ ((1 / Real.sqrt (Fintype.card k) : ℝ) : ℂ) *
        Complex.exp (-((2 * Real.pi / lam *
          propagationDistDiff (p i) θ φ : ℝ) : ℂ) * Complex.I) := by
    ext p
    exact steeringVector_apply lam p θ φ i
  rw [heq]
  have hdist : ContDiff ℝ 2 (fun p : k → EuclideanSpace ℝ (Fin 2) ↦
      propagationDistDiff (p i) θ φ) :=
    (contDiff_propagationDistDiff θ φ).comp (contDiff_apply ℝ _ i)
  have hreal : ContDiff ℝ 2 (fun p : k → EuclideanSpace ℝ (Fin 2) ↦
      ((2 * Real.pi / lam * propagationDistDiff (p i) θ φ : ℝ) : ℂ)) := by
    have hmul : ContDiff ℝ 2 (fun p : k → EuclideanSpace ℝ (Fin 2) ↦
        2 * Real.pi / lam * propagationDistDiff (p i) θ φ) :=
      contDiff_const.mul hdist
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.contDiff.comp hmul
  exact contDiff_const.mul ((hreal.neg.mul contDiff_const).cexp)

/-- The line-of-sight Rician MIMO channel matrix `(t, r) ↦ losChannelMatrix ... t r` is `C²`. -/
theorem contDiff_losChannelMatrix [Fintype m] [Fintype n] (lam : ℝ) (c₀ : ℂ)
    (θR₀ φR₀ θT₀ φT₀ : ℝ) :
    ContDiff ℝ 2 (fun x : (n → EuclideanSpace ℝ (Fin 2)) × (m → EuclideanSpace ℝ (Fin 2)) ↦
      losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀ x.1 x.2) := by
  refine contDiff_of_matrix_entries fun i j ↦ ?_
  have heq : (fun x : (n → EuclideanSpace ℝ (Fin 2)) × (m → EuclideanSpace ℝ (Fin 2)) ↦
      losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀ x.1 x.2 i j) =
      fun x ↦ c₀ * (steeringVector lam x.2 θR₀ φR₀ i *
        Complex.conjCLE (steeringVector lam x.1 θT₀ φT₀ j)) := by
    ext x
    rw [losChannelMatrix_apply, Complex.conjCLE_apply, Complex.star_def]
  rw [heq]
  have hr : ContDiff ℝ 2 (fun x : (n → EuclideanSpace ℝ (Fin 2)) ×
      (m → EuclideanSpace ℝ (Fin 2)) ↦ steeringVector lam x.2 θR₀ φR₀ i) :=
    (contDiff_pi.mp (contDiff_steeringVector lam θR₀ φR₀) i).comp contDiff_snd
  have ht : ContDiff ℝ 2 (fun x : (n → EuclideanSpace ℝ (Fin 2)) ×
      (m → EuclideanSpace ℝ (Fin 2)) ↦ steeringVector lam x.1 θT₀ φT₀ j) :=
    (contDiff_pi.mp (contDiff_steeringVector lam θT₀ φT₀) j).comp contDiff_fst
  exact contDiff_const.mul (hr.mul (Complex.conjCLE.contDiff.comp ht))

/-- Line-of-sight MIMO channel smoothness viewed directly on `JointDesignSpace m n`. -/
theorem contDiff_losChannelMatrix_joint [Fintype m] [Fintype n] (lam : ℝ) (c₀ : ℂ)
    (θR₀ φR₀ θT₀ φT₀ : ℝ) :
    ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦
      losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀ z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2) :=
  (contDiff_losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀).comp
    (contDiff_joint_tx.prodMk contDiff_joint_rx)

/-- Composite Rician/Rayleigh channel sum `channelMatrix Hbar Htilde` is `C²` when both
components are `C²`. -/
theorem contDiff_channelMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] {Hbar Htilde : E → Matrix m n ℂ}
    (hBar : ContDiff ℝ 2 Hbar) (hTilde : ContDiff ℝ 2 Htilde) :
    ContDiff ℝ 2 (fun x ↦ channelMatrix (Hbar x) (Htilde x)) := by
  refine contDiff_of_matrix_entries fun i j ↦ ?_
  have heq : (fun x ↦ channelMatrix (Hbar x) (Htilde x) i j) =
      fun x ↦ Hbar x i j + Htilde x i j := by
    ext x
    exact channelMatrix_apply (Hbar x) (Htilde x) i j
  rw [heq]
  exact (contDiff_matrix_entry hBar i j).add (contDiff_matrix_entry hTilde i j)

/-- Any finite sum of `C²` channel matrices is `C²`. -/
theorem contDiff_sum_channelMatrix {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] (s : Finset ι) (H : ι → E → Matrix m n ℂ)
    (hH : ∀ l ∈ s, ContDiff ℝ 2 (H l)) :
    ContDiff ℝ 2 (fun x ↦ ∑ l ∈ s, H l x) :=
  ContDiff.sum hH

/-- Any finite-cluster multipath channel built from finitely many steering/response rays is `C²`. -/
theorem contDiff_finiteScatterChannelMatrix {ι : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (lam : ℝ) (c : ι → ℂ) (θR φR θT φT : ι → ℝ) :
    ContDiff ℝ 2 (fun x : (n → EuclideanSpace ℝ (Fin 2)) × (m → EuclideanSpace ℝ (Fin 2)) ↦
      ∑ l ∈ s, losChannelMatrix lam (c l) (θR l) (φR l) (θT l) (φT l) x.1 x.2) :=
  contDiff_sum_channelMatrix s _ fun l _ ↦
    contDiff_losChannelMatrix lam (c l) (θR l) (φR l) (θT l) (φT l)

/-! ### Smoothness of Achievable Rate on the Positive-Determinant Locus -/

/-- For any `C²` channel map `H : JointDesignSpace m n → Matrix m n ℂ`, the real part of the
determinant of `signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2)` is `C²` on all of
`JointDesignSpace m n`. -/
theorem contDiff_det_re_signalPlusNoiseMatrix_of_contDiff [Fintype m] [Fintype n] [DecidableEq m]
    (σ : ℝ) {H : JointDesignSpace m n → Matrix m n ℂ} (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦
      (signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2)).det.re) := by
  have hentry : ∀ i j : m, ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦
      signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2) i j) := by
    intro i j
    have heq : (fun z : JointDesignSpace m n ↦
        signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2) i j) =
        fun z ↦ (1 : Matrix m m ℂ) i j + (1 / σ ^ 2 : ℝ) • ∑ a : n,
          (∑ b : n, H z i b * coordToMatrix z.ofLp.2 b a) *
            Complex.conjCLE (H z j a) := by
      ext z
      simp only [signalPlusNoiseMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.conjCLE_apply, Complex.star_def]
    rw [heq]
    refine contDiff_const.add ((ContDiff.sum fun a _ ↦ ?_).const_smul (1 / σ ^ 2 : ℝ))
    have hleft : ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦
        ∑ b : n, H z i b * coordToMatrix z.ofLp.2 b a) :=
      ContDiff.sum fun b _ ↦
        (contDiff_matrix_entry hH i b).mul (contDiff_joint_coordToMatrix_apply b a)
    have hright : ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦
        Complex.conjCLE (H z j a)) :=
      Complex.conjCLE.contDiff.comp (contDiff_matrix_entry hH j a)
    exact hleft.mul hright
  have hdet : ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦
      (signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2)).det) := by
    simp_rw [Matrix.det_apply']
    exact ContDiff.sum fun σp _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ hentry (σp i) i)
  simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.contDiff.comp hdet

/-- The positive-determinant locus of `signalPlusNoiseMatrix` is open in `JointDesignSpace m n`. -/
theorem isOpen_det_re_signalPlusNoiseMatrix_pos [Fintype m] [Fintype n] [DecidableEq m]
    (σ : ℝ) {H : JointDesignSpace m n → Matrix m n ℂ} (hH : ContDiff ℝ 2 H) :
    IsOpen {z : JointDesignSpace m n |
      0 < (signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2)).det.re} :=
  isOpen_Ioi.preimage (contDiff_det_re_signalPlusNoiseMatrix_of_contDiff σ hH).continuous

/-- Every design point whose matrix block `coordToMatrix z.ofLp.2` is positive semidefinite lies
in the open positive-determinant locus of `signalPlusNoiseMatrix`. -/
theorem mem_det_re_signalPlusNoiseMatrix_pos_of_posSemidef [Fintype m] [Fintype n] [DecidableEq m]
    (σ : ℝ) (H : JointDesignSpace m n → Matrix m n ℂ) {z : JointDesignSpace m n}
    (hQ : (coordToMatrix z.ofLp.2).PosSemidef) :
    z ∈ {z : JointDesignSpace m n |
      0 < (signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2)).det.re} :=
  lt_of_lt_of_le zero_lt_one (one_le_det_re_signalPlusNoiseMatrix σ (H z) hQ)

/-- For any `C²` channel map `H : JointDesignSpace m n → Matrix m n ℂ`, the instantaneous
achievable rate `z ↦ achievableRate σ (H z) (coordToMatrix z.ofLp.2)` is `C²` on the open
positive-determinant locus
`{z | 0 < (signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2)).det.re}`. -/
theorem contDiffOn_achievableRate_of_contDiff [Fintype m] [Fintype n] [DecidableEq m]
    (σ : ℝ) {H : JointDesignSpace m n → Matrix m n ℂ} (hH : ContDiff ℝ 2 H) :
    ContDiffOn ℝ 2
      (fun z : JointDesignSpace m n ↦ achievableRate σ (H z) (coordToMatrix z.ofLp.2))
      {z : JointDesignSpace m n |
        0 < (signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2)).det.re} := by
  have hlog : ContDiffOn ℝ 2 (fun z : JointDesignSpace m n ↦
      Real.log (signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2)).det.re)
      {z : JointDesignSpace m n |
        0 < (signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2)).det.re} :=
    (contDiff_det_re_signalPlusNoiseMatrix_of_contDiff σ hH).contDiffOn.log
      fun _ hz ↦ ne_of_gt hz
  have heq : (fun z : JointDesignSpace m n ↦
      achievableRate σ (H z) (coordToMatrix z.ofLp.2)) =
      fun z ↦ Real.log (signalPlusNoiseMatrix σ (H z) (coordToMatrix z.ofLp.2)).det.re /
        Real.log 2 := by
    ext z
    rw [achievableRate_def, Real.logb]
  rw [heq]
  exact hlog.div_const (Real.log 2)

/-! ### Differentiability and Lipschitz Gradient on Convex Compact Subsets -/

/-- Any function `f : E → ℝ` that is `C²` on an open neighborhood `U` of a convex compact set
`C ⊆ U` in a real Hilbert space is Fréchet differentiable at every point of `C` and has a
Lipschitz-continuous Hilbert-space gradient on `C`. -/
theorem differentiableAt_and_lipschitz_gradient_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C U : Set E} {f : E → ℝ}
    (hC_conv : Convex ℝ C) (hC_comp : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) :
    (∀ z ∈ C, DifferentiableAt ℝ f z) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖ := by
  have hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f z := fun z hz ↦
    ((hf.of_le one_le_two).differentiableOn_one).differentiableAt (hU.mem_nhds (hCU hz))
  have hgrad_cd : ContDiffOn ℝ 1 (gradient f) U := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU one_add_one_eq_two.le
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hfd
  have hgrad_diff : ∀ z ∈ C, DifferentiableAt ℝ (gradient f) z := fun z hz ↦
    (hgrad_cd.differentiableOn_one).differentiableAt (hU.mem_nhds (hCU hz))
  have hgrad_cont : ContinuousOn (fderiv ℝ (gradient f)) C :=
    (hgrad_cd.continuousOn_fderiv_of_isOpen hU le_rfl).mono hCU
  obtain ⟨C₀, hC₀⟩ := hC_comp.exists_bound_of_continuousOn hgrad_cont
  refine ⟨hf_diff, max C₀ 0, le_max_right C₀ 0, fun y hy z hz ↦ ?_⟩
  have hnn : ∀ w ∈ C, ‖fderiv ℝ (gradient f) w‖₊ ≤ (max C₀ 0).toNNReal := by
    intro w hw
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal (max C₀ 0) (le_max_right C₀ 0)]
    exact (hC₀ w hw).trans (le_max_left C₀ 0)
  have hlip := (hC_conv.lipschitzOnWith_of_nnNorm_fderiv_le hgrad_diff hnn).dist_le_mul y hy z hz
  simpa only [dist_eq_norm, Real.coe_toNNReal (max C₀ 0) (le_max_right C₀ 0)] using hlip

/-- Differentiability and Lipschitz gradient of the deterministic achievable rate objective
`z ↦ achievableRate σ (H z) (coordToMatrix z.ofLp.2)` on any convex compact subset `C` of
`JointDesignSpace m n` whose covariance blocks are positive semidefinite. -/
theorem achievableRate_diff_and_lipOn [Fintype m] [Fintype n] [DecidableEq m]
    (σ : ℝ) {H : JointDesignSpace m n → Matrix m n ℂ} (hH : ContDiff ℝ 2 H)
    {C : Set (JointDesignSpace m n)} (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    (hC_psd : ∀ z ∈ C, (coordToMatrix z.ofLp.2).PosSemidef) :
    (∀ z ∈ C, DifferentiableAt ℝ
      (fun w : JointDesignSpace m n ↦ achievableRate σ (H w) (coordToMatrix w.ofLp.2)) z) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ C, ∀ z ∈ C,
        ‖gradient (fun w : JointDesignSpace m n ↦
            achievableRate σ (H w) (coordToMatrix w.ofLp.2)) y -
          gradient (fun w : JointDesignSpace m n ↦
            achievableRate σ (H w) (coordToMatrix w.ofLp.2)) z‖ ≤ L * ‖y - z‖ :=
  differentiableAt_and_lipschitz_gradient_of_contDiffOn hC_conv hC_comp
    (isOpen_det_re_signalPlusNoiseMatrix_pos σ hH)
    (fun _ hz ↦ mem_det_re_signalPlusNoiseMatrix_pos_of_posSemidef σ H (hC_psd _ hz))
    (contDiffOn_achievableRate_of_contDiff σ hH)

/-- On a finite discrete probability space `[Finite Ω]`, the average achievable rate
`avgAchievableRate μG σ H` is `C²` on the finite intersection of the positive-determinant loci
whenever each channel realization `H · · ω` is `C²`. -/
theorem contDiffOn_avgAchievableRate_of_contDiff [Fintype m] [Fintype n] [DecidableEq m]
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μG : Measure Ω) [IsFiniteMeasure μG] (σ : ℝ)
    {H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → Ω → Matrix m n ℂ}
    (hH : ∀ ω : Ω, ContDiff ℝ 2
      (fun x : (n → EuclideanSpace ℝ (Fin 2)) × (m → EuclideanSpace ℝ (Fin 2)) ↦ H x.1 x.2 ω)) :
    ContDiffOn ℝ 2
      (fun z : JointDesignSpace m n ↦
        avgAchievableRate μG σ H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 (coordToMatrix z.ofLp.2))
      (⋂ ω : Ω, {z : JointDesignSpace m n |
        0 < (signalPlusNoiseMatrix σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ω)
          (coordToMatrix z.ofLp.2)).det.re}) := by
  have : Fintype Ω := Fintype.ofFinite Ω
  have hsum : (fun z : JointDesignSpace m n ↦
      avgAchievableRate μG σ H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 (coordToMatrix z.ofLp.2)) =
      fun z ↦ ∑ ω : Ω, μG.real {ω} *
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ω) (coordToMatrix z.ofLp.2) := by
    ext z
    rw [avgAchievableRate_def, integral_fintype (Integrable.of_finite)]
    simp_rw [smul_eq_mul]
  rw [hsum]
  refine ContDiffOn.sum fun ω _ ↦ contDiffOn_const.mul ?_
  have hHω : ContDiff ℝ 2 (fun z : JointDesignSpace m n ↦
      H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ω) :=
    (hH ω).comp (contDiff_joint_tx.prodMk contDiff_joint_rx)
  exact (contDiffOn_achievableRate_of_contDiff σ hHω).mono (Set.iInter_subset _ ω)

/-- Differentiability and Lipschitz gradient of the average achievable rate objective
`z ↦ avgAchievableRate μG σ H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 (coordToMatrix z.ofLp.2)` on any
convex compact subset `C` of `JointDesignSpace m n` whose covariance blocks are positive
semidefinite, for any finite probability (or finite) measure `μG` on `[Finite Ω]` and `C²`
channel realizations `H · · ω`. -/
theorem avgAchievableRate_diff_and_lipOn [Fintype m] [Fintype n] [DecidableEq m]
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μG : Measure Ω) [IsFiniteMeasure μG] (σ : ℝ)
    {H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → Ω → Matrix m n ℂ}
    (hH : ∀ ω : Ω, ContDiff ℝ 2
      (fun x : (n → EuclideanSpace ℝ (Fin 2)) × (m → EuclideanSpace ℝ (Fin 2)) ↦ H x.1 x.2 ω))
    {C : Set (JointDesignSpace m n)} (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    (hC_psd : ∀ z ∈ C, (coordToMatrix z.ofLp.2).PosSemidef) :
    (∀ z ∈ C, DifferentiableAt ℝ (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) z) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ C, ∀ z ∈ C,
        ‖gradient (fun w : JointDesignSpace m n ↦
            avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) y -
          gradient (fun w : JointDesignSpace m n ↦
            avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) z‖ ≤
          L * ‖y - z‖ := by
  let U := ⋂ ω : Ω, {z : JointDesignSpace m n |
    0 < (signalPlusNoiseMatrix σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ω)
      (coordToMatrix z.ofLp.2)).det.re}
  have hU : IsOpen U := isOpen_iInter_of_finite fun ω ↦
    isOpen_det_re_signalPlusNoiseMatrix_pos σ
      ((hH ω).comp (contDiff_joint_tx.prodMk contDiff_joint_rx))
  have hCU : C ⊆ U := fun z hz ↦ Set.mem_iInter.mpr fun ω ↦
    mem_det_re_signalPlusNoiseMatrix_pos_of_posSemidef σ _ (hC_psd z hz)
  exact differentiableAt_and_lipschitz_gradient_of_contDiffOn hC_conv hC_comp hU hCU
    (contDiffOn_avgAchievableRate_of_contDiff μG σ hH)

/-! ### Hermitian Matrix Gradient of Achievable Rate with Respect to Transmit Covariance -/

/-- Explicit matrix gradient `(σ² log 2)⁻¹ Hᴴ (I_M + σ⁻² H Q Hᴴ)⁻¹ H` of the instantaneous
achievable rate `Q ↦ achievableRate σ H Q` (Section II-A, eq. (9)). -/
def covGradAchievableRate [Fintype m] [Fintype n] [DecidableEq m] (σ : ℝ)
    (H : Matrix m n ℂ) (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  ((σ ^ 2 * Real.log 2)⁻¹ : ℝ) • (Hᴴ * (signalPlusNoiseMatrix σ H Q)⁻¹ * H)

lemma covGradAchievableRate_def [Fintype m] [Fintype n] [DecidableEq m] (σ : ℝ)
    (H : Matrix m n ℂ) (Q : Matrix n n ℂ) :
    covGradAchievableRate σ H Q =
      ((σ ^ 2 * Real.log 2)⁻¹ : ℝ) • (Hᴴ * (signalPlusNoiseMatrix σ H Q)⁻¹ * H) := by
  unfold covGradAchievableRate
  rfl

private lemma posDef_signalPlusNoiseMatrix [Fintype n] [DecidableEq m]
    (σ : ℝ) (H : Matrix m n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    (signalPlusNoiseMatrix σ H Q).PosDef := by
  rw [signalPlusNoiseMatrix_def]
  have hHQH : (H * Q * Hᴴ).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hQ.conjTranspose_mul_mul_same Hᴴ
  exact Matrix.PosDef.one.add_posSemidef (hHQH.smul (by positivity : (0 : ℝ) ≤ 1 / σ ^ 2))

/-- For any positive semidefinite transmit covariance matrix `Q`, the covariance gradient
`covGradAchievableRate σ H Q` is Hermitian, feeding directly into the Hermitian-preservation
invariant `isHermitian_covSurrogateLinearCoeff` of the CSSCA covariance surrogate. -/
theorem isHermitian_covGradAchievableRate [Fintype m] [Fintype n] [DecidableEq m]
    (σ : ℝ) (H : Matrix m n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    (covGradAchievableRate σ H Q).IsHermitian := by
  rw [covGradAchievableRate_def]
  have hSinv : (signalPlusNoiseMatrix σ H Q)⁻¹.IsHermitian :=
    (posDef_signalPlusNoiseMatrix σ H hQ).inv.isHermitian
  have hconj : (Hᴴ * (signalPlusNoiseMatrix σ H Q)⁻¹ * H).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul H hSinv
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hconj.eq]

/-- Cauchy–Schwarz inequality for the real Frobenius inner product:
`|Re(trace(Aᴴ * B))| ≤ ‖A‖ * ‖B‖` with respect to the Frobenius norm. -/
theorem norm_re_trace_conjTranspose_mul_le [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    ‖(Aᴴ * B).trace.re‖ ≤ ‖A‖ * ‖B‖ := by
  have htr : (Aᴴ * B).trace.re = ∑ i : m, ∑ j : n, (star (A i j) * B i j).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    exact Finset.sum_comm
  have hle : ‖(Aᴴ * B).trace.re‖ ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    rw [htr, Real.norm_eq_abs, ← Fintype.sum_prod_type (fun p : m × n ↦ (star (A p.1 p.2) *
      B p.1 p.2).re)]
    calc
      |∑ p : m × n, (star (A p.1 p.2) * B p.1 p.2).re|
        ≤ ∑ p : m × n, |(star (A p.1 p.2) * B p.1 p.2).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have hcs : (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : m × n ↦ ‖A p.1 p.2‖) (fun p : m × n ↦ ‖B p.1 p.2‖)).trans_eq ?_
    rw [Fintype.sum_prod_type (fun p : m × n ↦ ‖A p.1 p.2‖ ^ 2),
      Fintype.sum_prod_type (fun p : m × n ↦ ‖B p.1 p.2‖ ^ 2)]
    dsimp only
    rw [← frobenius_norm_sq, ← frobenius_norm_sq, mul_pow]
  exact hle.trans (le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    hcs)

/-- Explicit real Fréchet derivative of `Q ↦ achievableRate σ H Q` at any positive semidefinite
covariance matrix `Q` and nonzero noise level `σ ≠ 0`:
`D_Q achievableRate(Q)[ΔQ] = Re(trace((covGradAchievableRate σ H Q)ᴴ * ΔQ))`
(Section II-A, eq. (9)). -/
theorem hasFDerivAt_achievableRate_cov [Fintype m] [Fintype n] [DecidableEq m]
    {σ : ℝ} (hσ : σ ≠ 0) (H : Matrix m n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    HasFDerivAt (fun Q' : Matrix n n ℂ ↦ achievableRate σ H Q')
      (LinearMap.mkContinuous
        ({ toFun := fun ΔQ : Matrix n n ℂ ↦ ((covGradAchievableRate σ H Q)ᴴ * ΔQ).trace.re
           map_add' := fun X Y ↦ by rw [mul_add, Matrix.trace_add, Complex.add_re]
           map_smul' := fun c X ↦ by
             simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
               Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
               smul_eq_mul] } : Matrix n n ℂ →ₗ[ℝ] ℝ)
        ‖covGradAchievableRate σ H Q‖
        (fun ΔQ ↦ norm_re_trace_conjTranspose_mul_le (covGradAchievableRate σ H Q) ΔQ)) Q := by
  set S := signalPlusNoiseMatrix σ H Q
  have hdet_im : S.det.im = 0 := det_im_signalPlusNoiseMatrix_eq_zero σ H hQ
  have hdet_re_ge : 1 ≤ S.det.re := one_le_det_re_signalPlusNoiseMatrix σ H hQ
  have hdet_re_pos : 0 < S.det.re := lt_of_lt_of_le zero_lt_one hdet_re_ge
  have hdet_re_ne : S.det.re ≠ 0 := ne_of_gt hdet_re_pos
  have hdet_eq_ofReal : S.det = (S.det.re : ℂ) := Complex.ext rfl (by simp [hdet_im])
  have hdet_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr (by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.zero_re] at this
    exact hdet_re_ne this)
  let Lℂ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun ΔQ ↦ ((1 / σ ^ 2 : ℝ) : ℂ) • (H * ΔQ * Hᴴ)
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' := fun c X ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
        rw [smul_comm] }
  have hS_eq : ∀ Q' : Matrix n n ℂ, signalPlusNoiseMatrix σ H Q' = 1 + Lℂ Q' := by
    intro Q'
    rw [signalPlusNoiseMatrix_def]
    congr 1
  have hdet_unit' : IsUnit ((1 : Matrix m m ℂ) + Lℂ Q).det := by
    rwa [← hS_eq Q]
  have hdet_c := (hasFDerivAt_det_affine_op (1 : Matrix m m ℂ) Lℂ hdet_unit').restrictScalars ℝ
  have hdet_S : HasFDerivAt (fun Q' : Matrix n n ℂ ↦ (signalPlusNoiseMatrix σ H Q').det)
      ((detAffineLin (1 : Matrix m m ℂ) Lℂ Q).restrictScalars ℝ) Q := by
    simpa only [hS_eq] using hdet_c
  have hre := Complex.reCLM.hasFDerivAt.comp Q hdet_S
  have hlog := hre.log hdet_re_ne
  have hrate : HasFDerivAt (fun Q' : Matrix n n ℂ ↦ achievableRate σ H Q')
      ((Real.log 2)⁻¹ • ((S.det.re)⁻¹ •
        (Complex.reCLM.comp ((detAffineLin (1 : Matrix m m ℂ) Lℂ Q).restrictScalars ℝ)))) Q := by
    have heq : (fun Q' : Matrix n n ℂ ↦ achievableRate σ H Q') =
        fun Q' ↦ (Real.log 2)⁻¹ * Real.log (signalPlusNoiseMatrix σ H Q').det.re := by
      ext Q'
      rw [achievableRate_def, Real.logb, div_eq_inv_mul]
    rw [heq]
    exact hlog.const_mul (Real.log 2)⁻¹
  refine hrate.congr_fderiv ?_
  ext ΔQ
  have hHerm : (covGradAchievableRate σ H Q)ᴴ = covGradAchievableRate σ H Q :=
    (isHermitian_covGradAchievableRate σ H hQ).eq
  have htr : (S⁻¹ * (H * ΔQ * Hᴴ)).trace = (Hᴴ * S⁻¹ * H * ΔQ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (S⁻¹ * (H * ΔQ)) Hᴴ]
    simp only [Matrix.mul_assoc]
  have hL : Lℂ ΔQ = ((1 / σ ^ 2 : ℝ) : ℂ) • (H * ΔQ * Hᴴ) := rfl
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, detAffineLin,
    LinearMap.coe_toContinuousLinearMap', LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul]
  rw [← hS_eq Q, hL, Matrix.mul_smul, Matrix.trace_smul, htr, hdet_eq_ofReal, hHerm,
    covGradAchievableRate_def, Matrix.smul_mul, Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, one_div]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  field_simp [hdet_re_ne, hσ2, hlog2]
  dsimp only [S]

private def coordToMatrixCLM [Fintype n] :
    PiLp 2 (fun _ : n × n ↦ ℂ) →L[ℝ] Matrix n n ℂ :=
  LinearMap.mkContinuous
    { toFun := coordToMatrix
      map_add' := fun x y ↦ by ext i j; simp [coordToMatrix_apply, PiLp.add_apply]
      map_smul' := fun c x ↦ by ext i j; simp [coordToMatrix_apply, PiLp.smul_apply] }
    1 (fun q ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_coordToMatrix])

private lemma inner_toLp_eq_re_trace_conjTranspose_mul [Fintype n]
    (A : Matrix n n ℂ) (Δq : PiLp 2 (fun _ : n × n ↦ ℂ)) :
    ⟪WithLp.toLp 2 (fun p : n × n ↦ A p.1 p.2), Δq⟫_ℝ =
      (Aᴴ * coordToMatrix Δq).trace.re := by
  rw [PiLp.inner_apply]
  simp only [Complex.inner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, coordToMatrix_apply, Complex.re_sum, RCLike.star_def]
  rw [Fintype.sum_prod_type (fun p : n × n ↦ (Δq.ofLp p * (starRingEnd ℂ) (A p.1 p.2)).re),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Explicit Hilbert-space gradient of `q' ↦ achievableRate σ H (coordToMatrix q')` in
`PiLp 2 (fun _ : n × n ↦ ℂ)` at any `q` whose matrix `coordToMatrix q` is positive
semidefinite: its `coordToMatrix` image is `covGradAchievableRate σ H (coordToMatrix q)`. -/
theorem hasGradientAt_achievableRate_coord [Fintype m] [Fintype n] [DecidableEq m]
    (σ : ℝ) (H : Matrix m n ℂ) {q : PiLp 2 (fun _ : n × n ↦ ℂ)}
    (hq : (coordToMatrix q).PosSemidef) :
    HasGradientAt (fun q' : PiLp 2 (fun _ : n × n ↦ ℂ) ↦
        achievableRate σ H (coordToMatrix q'))
      (WithLp.toLp 2 (fun p : n × n ↦ covGradAchievableRate σ H (coordToMatrix q) p.1 p.2)) q := by
  by_cases hσ : σ = 0
  · subst hσ
    have hconst : (fun q' : PiLp 2 (fun _ : n × n ↦ ℂ) ↦
        achievableRate 0 H (coordToMatrix q')) = fun _ ↦ 0 := by
      ext q'
      simp [achievableRate_def, signalPlusNoiseMatrix_def]
    have hg0 : WithLp.toLp 2 (fun p : n × n ↦
        covGradAchievableRate 0 H (coordToMatrix q) p.1 p.2) = 0 := by
      ext p
      simp [covGradAchievableRate_def]
    rw [hconst, hg0]
    exact hasGradientAt_const q (0 : ℝ)
  · rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hasFDerivAt_achievableRate_cov hσ H hq).comp q coordToMatrixCLM.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext Δq
    simp only [ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, coordToMatrixCLM, InnerProductSpace.toDual_apply_apply]
    exact (inner_toLp_eq_re_trace_conjTranspose_mul
      (covGradAchievableRate σ H (coordToMatrix q)) Δq).symm

/-- For any positive semidefinite covariance coordinate `q`, `coordToMatrix` of the `PiLp 2`
gradient of `q' ↦ achievableRate σ H (coordToMatrix q')` equals
`covGradAchievableRate σ H (coordToMatrix q)` and is therefore Hermitian. -/
theorem isHermitian_coordToMatrix_grad_achievableRate_coord [Fintype m] [Fintype n]
    [DecidableEq m] (σ : ℝ) (H : Matrix m n ℂ) {q : PiLp 2 (fun _ : n × n ↦ ℂ)}
    (hq : (coordToMatrix q).PosSemidef) :
    (coordToMatrix (gradient (fun q' : PiLp 2 (fun _ : n × n ↦ ℂ) ↦
      achievableRate σ H (coordToMatrix q')) q)).IsHermitian := by
  rw [(hasGradientAt_achievableRate_coord σ H hq).gradient]
  exact isHermitian_covGradAchievableRate σ H hq

/-! ### General-Measure Dominated Smoothness and Lipschitz Gradient of `avgAchievableRate` -/

private lemma aestronglyMeasurable_fderiv_of_contDiffOn {E ΩG : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace ΩG] {μG : Measure ΩG}
    {U : Set E} (hU : IsOpen U) {F : E → ΩG → ℝ}
    (hF_meas : ∀ z ∈ U, AEStronglyMeasurable (F z) μG)
    (hF_diff : ∀ ωG, ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ F w ωG) z)
    {z₀ : E} (hz₀ : z₀ ∈ U) :
    AEStronglyMeasurable (fun ωG ↦ fderiv ℝ (fun w ↦ F w ωG) z₀) μG := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      AEStronglyMeasurable (fun ωG ↦ fderiv ℝ (fun w ↦ F w ωG) z₀ (b i)) μG := by
    intro i
    let step : ℕ → ℝ := fun k ↦ (δ / 2) / ((k : ℝ) + 1)
    have hstep_pos : ∀ k : ℕ, 0 < step k := fun k ↦ by
      dsimp [step]
      positivity
    have hstep_lt : ∀ k : ℕ, step k < δ := fun k ↦ by
      dsimp [step]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : (δ / 2) / ((k : ℝ) + 1) ≤ δ / 2 := div_le_self (by linarith) hk1
      linarith
    have hstep_mem : ∀ k : ℕ, z₀ + step k • b i ∈ U := fun k ↦ by
      apply hδ_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hstep_pos k).le, b.orthonormal.1 i, mul_one]
      exact hstep_lt k
    have hstep_tend : Tendsto step atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ (hstep_pos k).ne')
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [step, div_eq_mul_inv, one_mul, mul_zero] using h0.const_mul (δ / 2)
    have hq_meas : ∀ k : ℕ, AEStronglyMeasurable
        (fun ωG ↦ (step k)⁻¹ * (F (z₀ + step k • b i) ωG - F z₀ ωG)) μG := fun k ↦
      ((hF_meas _ (hstep_mem k)).sub (hF_meas _ hz₀)).const_mul (step k)⁻¹
    have hq_lim : ∀ ωG, Tendsto
        (fun k : ℕ ↦ (step k)⁻¹ * (F (z₀ + step k • b i) ωG - F z₀ ωG)) atTop
        (𝓝 (fderiv ℝ (fun w ↦ F w ωG) z₀ (b i))) := by
      intro ωG
      have hline : HasDerivAt (fun t : ℝ ↦ z₀ + t • b i) (b i) 0 := by
        simpa only [id_eq, one_smul] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add z₀
      have hcomp : HasDerivAt (fun t : ℝ ↦ F (z₀ + t • b i) ωG)
          (fderiv ℝ (fun w ↦ F w ωG) z₀ (b i)) 0 := by
        have hf0 : HasFDerivAt (fun w ↦ F w ωG) (fderiv ℝ (fun w ↦ F w ωG) z₀)
            (z₀ + (0 : ℝ) • b i) := by
          simpa only [zero_smul, add_zero] using (hF_diff ωG z₀ hz₀).hasFDerivAt
        exact hf0.comp_hasDerivAt 0 hline
      have hslope := hcomp.tendsto_slope_zero.comp hstep_tend
      simpa only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul] using hslope
    exact aestronglyMeasurable_of_tendsto_ae atTop hq_meas (Eventually.of_forall hq_lim)
  have hrepr : (fun ωG ↦ fderiv ℝ (fun w ↦ F w ωG) z₀) =
      fun ωG ↦ ∑ i : Fin (Module.finrank ℝ E),
        (fderiv ℝ (fun w ↦ F w ωG) z₀ (b i)) • (InnerProductSpace.toDual ℝ E (b i)) := by
    ext ωG x
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hrepr]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  exact (hcoord i).smul_const (InnerProductSpace.toDual ℝ E (b i))

private lemma hasFDerivAt_and_grad_eq_integral_of_dominated [Fintype m] [Fintype n] [DecidableEq m]
    {ΩG : Type*} [MeasurableSpace ΩG] {μG : Measure ΩG} (σ : ℝ)
    {H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → ΩG → Matrix m n ℂ}
    {U : Set (JointDesignSpace m n)} (hU : IsOpen U) {z : JointDesignSpace m n} (hzU : z ∈ U)
    (h_cd : ∀ ωG : ΩG, ContDiffOn ℝ 2
      (fun w : JointDesignSpace m n ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) U)
    (h_meas : ∀ w ∈ U, AEStronglyMeasurable
      (fun ωG : ΩG ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) μG)
    (h_int : Integrable
      (fun ωG : ΩG ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) μG)
    {L₀ : ΩG → ℝ} (hL₀_int : Integrable L₀ μG)
    (hL₀_bound : ∀ᵐ ωG ∂μG, ∀ w ∈ U,
      ‖fderiv ℝ (fun w' : JointDesignSpace m n ↦
        achievableRate σ (H w'.ofLp.1.ofLp.1 w'.ofLp.1.ofLp.2 ωG) (coordToMatrix w'.ofLp.2)) w‖ ≤
        L₀ ωG) :
    DifferentiableAt ℝ (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) z ∧
    Integrable (fun ωG ↦ gradient (fun w : JointDesignSpace m n ↦
      achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z) μG ∧
    gradient (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) z =
      ∫ ωG, gradient (fun w : JointDesignSpace m n ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z
        ∂μG := by
  let F : JointDesignSpace m n → ΩG → ℝ := fun w ωG ↦
    achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)
  let F' : ΩG → (JointDesignSpace m n →L[ℝ] ℝ) := fun ωG ↦ fderiv ℝ (fun w ↦ F w ωG) z
  have hF_diff_U : ∀ ωG, ∀ w ∈ U, DifferentiableAt ℝ (fun w' ↦ F w' ωG) w := fun ωG w hw ↦
    (((h_cd ωG).of_le one_le_two).differentiableOn_one).differentiableAt (hU.mem_nhds hw)
  have hF'_meas : AEStronglyMeasurable F' μG :=
    aestronglyMeasurable_fderiv_of_contDiffOn hU h_meas hF_diff_U hzU
  have hF'_int : Integrable F' μG :=
    hL₀_int.mono' hF'_meas (hL₀_bound.mono fun ωG hωG ↦ hωG z hzU)
  have havg_eq : (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) =
      fun w ↦ ∫ ωG, F w ωG ∂μG := by
    ext w
    exact avgAchievableRate_def μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU z hzU
  have hhasFDeriv : HasFDerivAt (fun w ↦ ∫ ωG, F w ωG ∂μG) (∫ ωG, F' ωG ∂μG) z :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z hδ_pos)
      (Filter.eventually_of_mem (hU.mem_nhds hzU) fun w hw ↦ h_meas w hw)
      h_int hF'_meas (hL₀_bound.mono fun ωG hωG w hw ↦ hωG w (hδ_sub hw)) hL₀_int
      (Eventually.of_forall fun ωG w hw ↦ (hF_diff_U ωG w (hδ_sub hw)).hasFDerivAt)
  let e := (InnerProductSpace.toDual ℝ (JointDesignSpace m n)).symm.toLinearIsometry
  rw [havg_eq]
  refine ⟨hhasFDeriv.differentiableAt, e.toContinuousLinearMap.integrable_comp hF'_int, ?_⟩
  rw [gradient, hhasFDeriv.fderiv]
  exact (e.integral_comp_comm F').symm

/-- Differentiability and Lipschitz-continuous Hilbert-space gradient of the average achievable
rate objective `avgAchievableRate μG σ H` on any subset `C ⊆ U` for an arbitrary
finite measure space `(ΩG, μG)` (removing the `[Finite ΩG]` restriction of
`avgAchievableRate_diff_and_lipOn`), under `C²` smoothness on an open neighborhood `U ⊇ C`,
measurability in `ωG`, integrability at points of `C`, and dominated first-derivative and
gradient-Lipschitz bounds `L₀, L₁ ∈ L¹(μG)`. -/
theorem avgAchievableRate_diff_and_lipOn_of_dominated [Fintype m] [Fintype n] [DecidableEq m]
    {ΩG : Type*} [MeasurableSpace ΩG] {μG : Measure ΩG} (σ : ℝ)
    {H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → ΩG → Matrix m n ℂ}
    {C U : Set (JointDesignSpace m n)}
    (hU : IsOpen U) (hCU : C ⊆ U)
    (h_cd : ∀ ωG : ΩG, ContDiffOn ℝ 2
      (fun z : JointDesignSpace m n ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) U)
    (h_meas : ∀ z ∈ U, AEStronglyMeasurable
      (fun ωG : ΩG ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) μG)
    (h_int : ∀ z ∈ C, Integrable
      (fun ωG : ΩG ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) μG)
    {L₀ L₁ : ΩG → ℝ} (hL₀_int : Integrable L₀ μG) (hL₁_int : Integrable L₁ μG)
    (hL₀_bound : ∀ᵐ ωG ∂μG, ∀ z ∈ U,
      ‖fderiv ℝ (fun w : JointDesignSpace m n ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z‖ ≤
        L₀ ωG)
    (hL₁_bound : ∀ᵐ ωG ∂μG, ∀ y ∈ C, ∀ z ∈ C,
      ‖gradient (fun w : JointDesignSpace m n ↦
          achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) y -
        gradient (fun w : JointDesignSpace m n ↦
          achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z‖ ≤
        L₁ ωG * ‖y - z‖) :
    (∀ z ∈ C, DifferentiableAt ℝ (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) z) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ C, ∀ z ∈ C,
        ‖gradient (fun w : JointDesignSpace m n ↦
            avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) y -
          gradient (fun w : JointDesignSpace m n ↦
            avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) z‖ ≤
          L * ‖y - z‖ := by
  have hres := fun z hz ↦ hasFDerivAt_and_grad_eq_integral_of_dominated σ hU (hCU hz) h_cd h_meas
    (h_int z hz) hL₀_int hL₀_bound
  refine ⟨fun z hz ↦ (hres z hz).1,
    max (∫ ωG, L₁ ωG ∂μG) 0, le_max_right _ _, fun y hy z hz ↦ ?_⟩
  rw [(hres y hy).2.2, (hres z hz).2.2, ← integral_sub (hres y hy).2.1 (hres z hz).2.1]
  calc
    ‖∫ ωG, (gradient (fun w : JointDesignSpace m n ↦
          achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) y -
        gradient (fun w : JointDesignSpace m n ↦
          achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z)
        ∂μG‖
      ≤ ∫ ωG, ‖gradient (fun w : JointDesignSpace m n ↦
            achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) y -
          gradient (fun w : JointDesignSpace m n ↦
            achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z‖
          ∂μG :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ωG, L₁ ωG * ‖y - z‖ ∂μG := by
        refine integral_mono_ae ((hres y hy).2.1.sub (hres z hz).2.1).norm
          (hL₁_int.mul_const ‖y - z‖) ?_
        filter_upwards [hL₁_bound] with ωG hωG
        exact hωG y hy z hz
    _ = (∫ ωG, L₁ ωG ∂μG) * ‖y - z‖ := integral_mul_const _ _
    _ ≤ max (∫ ωG, L₁ ωG ∂μG) 0 * ‖y - z‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

private lemma hasGradientAt_snd_of_differentiableAt {P Q : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    {f : WithLp 2 (P × Q) → ℝ} {z : WithLp 2 (P × Q)} (hf : DifferentiableAt ℝ f z) :
    HasGradientAt (fun q' : Q ↦ f (WithLp.toLp 2 (z.ofLp.1, q')))
      (gradient f z).ofLp.2 z.ofLp.2 := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let Lq : Q →L[ℝ] WithLp 2 (P × Q) :=
    LinearMap.mkContinuous
      { toFun := fun Δq ↦ WithLp.toLp 2 (0, Δq)
        map_add' := fun x y ↦ by rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply]
          rw [← WithLp.toLp_smul, Prod.smul_mk, smul_zero] }
      1 (fun Δq ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 ((0 : P), Δq)‖ ^ 2 = ‖Δq‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, inner_zero_left,
            zero_add, real_inner_self_eq_norm_sq]
        nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : P), Δq)), norm_nonneg Δq])
  have haff : HasFDerivAt (fun q' : Q ↦ WithLp.toLp 2 (z.ofLp.1, q')) Lq z.ofLp.2 := by
    have heq : (fun q' : Q ↦ WithLp.toLp 2 (z.ofLp.1, q')) =
        fun q' ↦ WithLp.toLp 2 (z.ofLp.1, (0 : Q)) + Lq q' := by
      ext q'
      dsimp only [Lq, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [heq]
    exact ((hasFDerivAt_const _ z.ofLp.2).add Lq.hasFDerivAt).congr_fderiv (zero_add Lq)
  have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).comp z.ofLp.2 haff
  refine hcomp.congr_fderiv ?_
  ext Δq
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    Lq, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [WithLp.prod_inner_apply, inner_zero_right, zero_add]

private lemma isHermitian_coordToMatrix_grad_single [Fintype m] [Fintype n] [DecidableEq m]
    (σ : ℝ) (H₀ : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → Matrix m n ℂ)
    {z : JointDesignSpace m n} (hz_psd : (coordToMatrix z.ofLp.2).PosSemidef)
    (hdiff : DifferentiableAt ℝ (fun w : JointDesignSpace m n ↦
      achievableRate σ (H₀ w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2) (coordToMatrix w.ofLp.2)) z) :
    (coordToMatrix (gradient (fun w : JointDesignSpace m n ↦
      achievableRate σ (H₀ w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2) (coordToMatrix w.ofLp.2))
      z).ofLp.2).IsHermitian := by
  have hgrad := hasGradientAt_snd_of_differentiableAt hdiff
  have hcoord : gradient (fun q' : PiLp 2 (fun _ : n × n ↦ ℂ) ↦
      achievableRate σ (H₀ z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2) (coordToMatrix q')) z.ofLp.2 =
      (gradient (fun w : JointDesignSpace m n ↦
        achievableRate σ (H₀ w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2) (coordToMatrix w.ofLp.2))
        z).ofLp.2 :=
    hgrad.gradient
  rw [← hcoord]
  exact isHermitian_coordToMatrix_grad_achievableRate_coord σ
    (H₀ z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2) hz_psd

/-- Under dominated differentiation conditions for `avgAchievableRate μG σ H` at a point
`z ∈ U` whose covariance block `coordToMatrix z.ofLp.2` is positive semidefinite, the
covariance-block Hilbert-space gradient `coordToMatrix (gradient ... z).ofLp.2` is Hermitian,
validating the Hermitian linear coefficient invariant of eq. (12c). -/
theorem isHermitian_coordToMatrix_grad_avgAchievableRate [Fintype m] [Fintype n] [DecidableEq m]
    {ΩG : Type*} [MeasurableSpace ΩG] {μG : Measure ΩG} (σ : ℝ)
    {H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → ΩG → Matrix m n ℂ}
    {U : Set (JointDesignSpace m n)} (hU : IsOpen U) {z : JointDesignSpace m n} (hzU : z ∈ U)
    (hz_psd : (coordToMatrix z.ofLp.2).PosSemidef)
    (h_cd : ∀ ωG : ΩG, ContDiffOn ℝ 2
      (fun w : JointDesignSpace m n ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) U)
    (h_meas : ∀ w ∈ U, AEStronglyMeasurable
      (fun ωG : ΩG ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) μG)
    (h_int : Integrable
      (fun ωG : ΩG ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) μG)
    {L₀ : ΩG → ℝ} (hL₀_int : Integrable L₀ μG)
    (hL₀_bound : ∀ᵐ ωG ∂μG, ∀ w ∈ U,
      ‖fderiv ℝ (fun w' : JointDesignSpace m n ↦
        achievableRate σ (H w'.ofLp.1.ofLp.1 w'.ofLp.1.ofLp.2 ωG) (coordToMatrix w'.ofLp.2)) w‖ ≤
        L₀ ωG) :
    (coordToMatrix (gradient (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2))
      z).ofLp.2).IsHermitian := by
  obtain ⟨_, hgrad_int, hgrad_eq⟩ := hasFDerivAt_and_grad_eq_integral_of_dominated
    σ hU hzU h_cd h_meas h_int hL₀_int hL₀_bound
  let entryCLM (i j : n) : JointDesignSpace m n →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ coordToMatrix w.ofLp.2 i j
        map_add' := fun x y ↦ by simp [coordToMatrix_apply, WithLp.ofLp_add, PiLp.add_apply]
        map_smul' := fun c x ↦ by simp [coordToMatrix_apply, WithLp.ofLp_smul, PiLp.smul_apply] }
      1 (fun w ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, coordToMatrix_apply]
        have hsq : ‖w.ofLp.2‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
          linarith [real_inner_self_nonneg (x := w.ofLp.1)]
        have h1 : ‖w.ofLp.2‖ ≤ ‖w‖ := by nlinarith [norm_nonneg w.ofLp.2, norm_nonneg w]
        exact (PiLp.norm_apply_le w.ofLp.2 (i, j)).trans h1)
  rw [Matrix.IsHermitian]
  ext i j
  rw [Matrix.conjTranspose_apply, hgrad_eq]
  change Complex.conjCLE.toContinuousLinearMap (entryCLM j i (∫ ωG,
    gradient (fun w : JointDesignSpace m n ↦
    achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z ∂μG)) =
    entryCLM i j (∫ ωG, gradient (fun w : JointDesignSpace m n ↦
      achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z ∂μG)
  rw [← (entryCLM j i).integral_comp_comm hgrad_int,
    ← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      ((entryCLM j i).integrable_comp hgrad_int),
    ← (entryCLM i j).integral_comp_comm hgrad_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ωG ↦ ?_)
  have hdiff : DifferentiableAt ℝ (fun w : JointDesignSpace m n ↦
      achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z :=
    (((h_cd ωG).of_le one_le_two).differentiableOn_one).differentiableAt (hU.mem_nhds hzU)
  exact (isHermitian_coordToMatrix_grad_single σ (fun t r ↦ H t r ωG) hz_psd hdiff).apply i j

/-- On a finite discrete probability space `[Finite Ω]`, the covariance-block Hilbert-space gradient
`coordToMatrix (gradient ... z).ofLp.2` of `avgAchievableRate μG σ H` is Hermitian at any point `z`
whose covariance block `coordToMatrix z.ofLp.2` is positive semidefinite (eq. (12c)). -/
theorem isHermitian_coordToMatrix_grad_avgAchievableRate_of_finite
    [Fintype m] [Fintype n] [DecidableEq m]
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μG : Measure Ω) [IsFiniteMeasure μG] (σ : ℝ)
    {H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → Ω → Matrix m n ℂ}
    (hH : ∀ ω : Ω, ContDiff ℝ 2
      (fun x : (n → EuclideanSpace ℝ (Fin 2)) × (m → EuclideanSpace ℝ (Fin 2)) ↦ H x.1 x.2 ω))
    {z : JointDesignSpace m n} (hz_psd : (coordToMatrix z.ofLp.2).PosSemidef) :
    (coordToMatrix (gradient (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2))
      z).ofLp.2).IsHermitian := by
  have : Fintype Ω := Fintype.ofFinite Ω
  have hsum : (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) =
      fun w ↦ ∑ ω : Ω, μG.real {ω} *
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ω) (coordToMatrix w.ofLp.2) := by
    ext w
    rw [avgAchievableRate_def, integral_fintype (Integrable.of_finite)]
    simp_rw [smul_eq_mul]
  have hdiffω : ∀ ω : Ω, DifferentiableAt ℝ (fun w : JointDesignSpace m n ↦
      achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ω) (coordToMatrix w.ofLp.2)) z := by
    intro ω
    have hHω : ContDiff ℝ 2 (fun w : JointDesignSpace m n ↦
        H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ω) :=
      (hH ω).comp (contDiff_joint_tx.prodMk contDiff_joint_rx)
    exact (((contDiffOn_achievableRate_of_contDiff σ hHω).of_le
      one_le_two).differentiableOn_one).differentiableAt
      ((isOpen_det_re_signalPlusNoiseMatrix_pos σ hHω).mem_nhds
        (mem_det_re_signalPlusNoiseMatrix_pos_of_posSemidef σ _ hz_psd))
  have hfderiv : HasFDerivAt (fun w : JointDesignSpace m n ↦ ∑ ω : Ω, μG.real {ω} *
      achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ω) (coordToMatrix w.ofLp.2))
      (∑ ω : Ω, μG.real {ω} • fderiv ℝ (fun w : JointDesignSpace m n ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ω) (coordToMatrix w.ofLp.2)) z) z := by
    rw [show (fun w : JointDesignSpace m n ↦ ∑ ω : Ω, μG.real {ω} *
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ω) (coordToMatrix w.ofLp.2)) =
        ∑ ω : Ω, μG.real {ω} • fun w : JointDesignSpace m n ↦
          achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ω) (coordToMatrix w.ofLp.2) by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
    exact HasFDerivAt.sum fun ω _ ↦ (hdiffω ω).hasFDerivAt.const_smul (μG.real {ω})
  have hgrad_sum : gradient (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) z =
      ∑ ω : Ω, μG.real {ω} • gradient (fun w : JointDesignSpace m n ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ω) (coordToMatrix w.ofLp.2)) z := by
    rw [hsum, gradient, hfderiv.fderiv, map_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [map_smul, gradient]
  let projQ : JointDesignSpace m n →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun w ↦ coordToMatrix w.ofLp.2
      map_add' := fun x y ↦ by ext i j; simp [coordToMatrix_apply, WithLp.ofLp_add, PiLp.add_apply]
      map_smul' := fun c x ↦ by
        ext i j; simp [coordToMatrix_apply, WithLp.ofLp_smul, PiLp.smul_apply] }
  change (projQ (gradient (fun w : JointDesignSpace m n ↦
    avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2))
    z)).IsHermitian
  rw [hgrad_sum, map_sum]
  refine Finset.sum_induction _ (fun A : Matrix n n ℂ ↦ A.IsHermitian)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.isHermitian_zero fun ω _ ↦ ?_
  rw [map_smul]
  exact (isHermitian_coordToMatrix_grad_single σ (fun t r ↦ H t r ω) hz_psd (hdiffω ω)).smul
    (.all (μG.real {ω}))

end

end Papers.arxiv_2308_06720

