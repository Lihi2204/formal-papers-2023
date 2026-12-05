module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charbel Bou Chaaya, Mohamad Assaad, Tijani
   Chahed, "Initial Access Optimization for RIS-assisted Millimeter Wave Wireless Networks",
   arXiv:2301.09096 (v1), https://arxiv.org/abs/2301.09096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2301_09096.SystemModel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Second Sub-Problem: RIS Phase-Shift Optimization and Residual SNR Maximization

This module formalizes the second sub-problem of the alternating optimization framework for
initial access in reconfigurable intelligent surface (RIS)-assisted millimeter-wave (mmWave)
networks under standard Lean axioms. Given the beam selection and zone coverage indicators
obtained from the first sub-problem, it establishes the quadratic-form and trace reformulations
of the cascaded RIS channel gain, the rank-one semidefinite programming (SDP) feasibility problem
and its full matrix-level equivalence with the initial access problem, its semidefinite relaxation
(SDR) with eigenvalue decomposition $\bm{T} = \bm{U}\bm{\Sigma}\bm{U}^H$ and phase extraction, and
the residual signal-to-noise ratio (SNR) maximization problem for inactive zones together with the
equivalence of their feasible sets of phase-shift covariance matrices.

## Main declarations

* `Papers.«arxiv-2301.09096».phaseConjVec`, `Papers.«arxiv-2301.09096».IsUnitModulusVec`,
  `Papers.«arxiv-2301.09096».omegaMatrix`:
  Conjugate RIS reflection vector $\bm{t} = [e^{j\theta_1}, \dots, e^{j\theta_M}]^H$, unit-modulus
  constraint $|\bm{t}_i| = 1$, and cascaded channel matrix
  $\bm{\Omega}_q = \mathrm{diag}(\bm{h}_{r,q}^H)\bm{G}$ satisfying
  $\bm{h}_{r,q}^H \bm{\Theta} \bm{G} = \bm{t}^H \bm{\Omega}_q$.
* `Papers.«arxiv-2301.09096».P3Index`, `Papers.«arxiv-2301.09096».augmentedPhaseVec`,
  `Papers.«arxiv-2301.09096».p3RankOneMatrix`, `Papers.«arxiv-2301.09096».augmentedChannelBeamVec`,
  `Papers.«arxiv-2301.09096».matrixZ`:
  $(M+1)$-dimensional index carrier `Fin M ⊕ Unit`, augmented vector
  $\overline{\bm{t}} = [\bm{t}; 1]$, rank-one Hermitian positive semidefinite matrix
  $\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$, and $(M+1) \times (M+1)$ block matrix
  $\bm{Z}_{q,n}$ satisfying
  $|(\bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H)\bm{b}_n|^2 =
  \overline{\bm{t}}^H \bm{Z}_{q,n} \overline{\bm{t}} = \mathrm{tr}(\bm{Z}_{q,n}\bm{T})$.
* `Papers.«arxiv-2301.09096».IsP3SDRFeasible`, `Papers.«arxiv-2301.09096».IsP3Feasible`,
  `Papers.«arxiv-2301.09096».eq_p3RankOneMatrix_augmented_of_isHermitian_rank_eq_one`,
  `Papers.«arxiv-2301.09096».exists_validPhaseShift_of_posSemidef_rank_eq_one_diag_one`,
  `Papers.«arxiv-2301.09096».isP3Feasible_iff_exists_isP1Feasible`,
  `Papers.«arxiv-2301.09096».exists_evd_and_sqrt_of_posSemidef`,
  `Papers.«arxiv-2301.09096».extractPhaseAngle`, `Papers.«arxiv-2301.09096».extractUnitPhaseVec`,
  `Papers.«arxiv-2301.09096».extractedPhaseShift`:
  Feasibility predicates for the second sub-problem with and without the rank-one constraint,
  exact rank-one Hermitian recovery and matrix-level equivalence with the initial access problem,
  EVD and square-root covariance factorization $\bm{T} = \bm{U}\bm{\Sigma}\bm{U}^H =
  (\bm{U}\bm{\Sigma}^{1/2})(\bm{U}\bm{\Sigma}^{1/2})^H$, and the phase extraction map
  $\bm{t}_j = \exp(j \arg(\tilde{\bm{t}}_j / \tilde{\bm{t}}_{M+1}))$.
* `Papers.«arxiv-2301.09096».p4Objective`, `Papers.«arxiv-2301.09096».IsP4SDRFeasible`,
  `Papers.«arxiv-2301.09096».IsP4Feasible`, `Papers.«arxiv-2301.09096».optimalResidualSNR`:
  Residual SNR objective $\sum_{q=1}^Q (1 - r_q) w_q \gamma_q$, feasibility predicates with and
  without the rank-one constraint, optimal residual SNR choice for inactive zones, and equivalence
  of the feasible sets of $\bm{T}$ between the feasibility formulation and the residual SNR
  maximization formulation.

## Source correspondence

* Section III-B (`\label{P3}`, `\label{P4}`, `\label{alg: P3}`, lines 215–296):
  - Line 218 ($\bm{t}$, $\bm{\Omega}_q$,
    $\bm{h}_{r,q}^H \bm{\Theta} \bm{G} = \bm{t}^H \bm{\Omega}_q$):
    `phaseConjVec`, `IsUnitModulusVec`, `star_phaseConjVec`, `isUnitModulusVec_phaseConjVec`,
    `omegaMatrix`, `reflectedChannel_eq_star_phaseConjVec_mul_omega`,
    `effectiveChannelConj_eq_omega`, `channelBeamResponse_eq_omega`.
  - Eq. (14) (lines 228–238): `norm_sq_channelBeamResponse_eq_omega`,
    `norm_sq_omega_beam_eq_four_term_sum`, `norm_sq_omega_beam_eq_quadratic_form`,
    `quadratic_form_matrixZ_eq_trace`, `channelBeamResponse_norm_sq_eq_trace_matrixZ`,
    `channelBeamResponse_norm_sq_eq_re_trace_matrixZ`.
  - Eq. (15) (lines 240–255): `P3Index`, `augmentedPhaseVec`, `p3RankOneMatrix`,
    `augmentedChannelBeamVec`, `matrixZ`, `matrixZ_eq_vecMulVec_augmentedChannelBeamVec`,
    `isHermitian_matrixZ`, `posSemidef_matrixZ`, `trace_matrixZ_mul_posSemidef_nonneg`.
  - Problem (P3) (lines 256–265): `IsP3SDRFeasible`, `IsP3Feasible`,
    `posSemidef_p3RankOneMatrix`, `p3RankOneMatrix_diag_eq_one_iff_isUnitModulusVec`,
    `rank_p3RankOneMatrix_augmented`, `isP3Feasible_p3RankOneMatrix_phaseConjVec_iff`,
    `eq_p3RankOneMatrix_augmented_of_isHermitian_rank_eq_one`,
    `exists_validPhaseShift_of_posSemidef_rank_eq_one_diag_one`,
    `isP3Feasible_iff_exists_isP1Feasible`.
  - Algorithm 2 EVD and phase extraction (`\label{alg: P3}`, lines 268–285):
    `exists_evd_and_sqrt_of_posSemidef`,
    `extractPhaseAngle`, `extractUnitPhaseVec`, `extractUnitPhaseVec_eq_div`,
    `isUnitModulusVec_extractUnitPhaseVec`, `p3RankOneMatrix_augmented_extractUnitPhaseVec`,
    `modTwoPi`, `extractedPhaseShift`, `isValidPhaseShift_extractedPhaseShift`,
    `phaseConjVec_extractedPhaseShift`, `isP1Feasible_extractedPhaseShift_of_isP3SDRFeasible`.
  - Problem (P4) and equality of feasible sets of $\bm{T}$ (lines 287–296):
    `p4Objective`, `IsP4SDRFeasible`, `IsP4Feasible`, `optimalResidualSNR`,
    `optimalResidualSNR_nonneg`, `exists_isP4SDRFeasible_iff_isP3SDRFeasible`,
    `exists_nonneg_isP4Feasible_iff_isP3Feasible`, `exists_isP4Feasible_iff_isP3Feasible`,
    `p4Objective_le_optimalResidualSNR`.
-/

public section

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2301_09096

/-! ### RIS Phase Vector $\bm{t}$ and Cascaded Channel Matrix $\bm{\Omega}_q$ -/

/-- Conjugate RIS reflection phase vector $\bm{t} = [e^{j\theta_1}, \dots, e^{j\theta_M}]^H \in
\mathbb{C}^M$, whose conjugate transpose is $\bm{t}^H = [e^{j\theta_1}, \dots, e^{j\theta_M}]$. -/
noncomputable def phaseConjVec {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) : ℂ :=
  star (risPhaseVec θ m)

theorem phaseConjVec_def {M : ℕ} (θ : Fin M → ℝ) :
    phaseConjVec θ = star (risPhaseVec θ) := by rfl

@[simp, grind =]
theorem phaseConjVec_apply {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    phaseConjVec θ m = star (risPhaseVec θ m) := by rfl

/-- Taking the complex conjugate of $\bm{t}$ recovers the RIS phase vector
$\bm{t}^H = [e^{j\theta_1}, \dots, e^{j\theta_M}]$. -/
@[simp]
theorem star_phaseConjVec {M : ℕ} (θ : Fin M → ℝ) :
    star (phaseConjVec θ) = risPhaseVec θ := by
  ext m; simp [phaseConjVec]

/-- Unit-modulus constraint $|\bm{t}_i| = 1$ for every component of a complex vector
$\bm{t} \in \mathbb{C}^k$. -/
def IsUnitModulusVec {k : ℕ} (t : Fin k → ℂ) : Prop :=
  ∀ i : Fin k, ‖t i‖ = 1

theorem isUnitModulusVec_iff {k : ℕ} (t : Fin k → ℂ) :
    IsUnitModulusVec t ↔ ∀ i : Fin k, ‖t i‖ = 1 :=
  Iff.rfl

/-- Every component of $\bm{t} = [e^{j\theta_1}, \dots, e^{j\theta_M}]^H$ has unit modulus. -/
theorem norm_phaseConjVec {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    ‖phaseConjVec θ m‖ = 1 := by
  rw [phaseConjVec_apply, norm_star, norm_risPhaseVec]

/-- The conjugate RIS phase vector $\bm{t} = [e^{j\theta_1}, \dots, e^{j\theta_M}]^H$ satisfies
the unit-modulus constraint $|\bm{t}_m| = 1$ for all $m$. -/
theorem isUnitModulusVec_phaseConjVec {M : ℕ} (θ : Fin M → ℝ) :
    IsUnitModulusVec (phaseConjVec θ) :=
  norm_phaseConjVec θ

/-- The RIS phase vector $[e^{j\theta_1}, \dots, e^{j\theta_M}]^T$ satisfies the unit-modulus
constraint. -/
theorem isUnitModulusVec_risPhaseVec {M : ℕ} (θ : Fin M → ℝ) :
    IsUnitModulusVec (risPhaseVec θ) :=
  norm_risPhaseVec θ

/-- Cascaded BS-RIS-zone-$q$ channel matrix
$\bm{\Omega}_q = \mathrm{diag}(\bm{h}_{r,q}^H) \bm{G} \in \mathbb{C}^{M \times N_a}$. -/
noncomputable def omegaMatrix {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) : Matrix (Fin M) (Fin N_a) ℂ :=
  Matrix.diagonal (star h_rq) * G

theorem omegaMatrix_def {M N_a : ℕ} (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) :
    omegaMatrix h_rq G = Matrix.diagonal (star h_rq) * G := by rfl

@[simp, grind =]
theorem omegaMatrix_apply {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (m : Fin M) (k : Fin N_a) :
    omegaMatrix h_rq G m k = star (h_rq m) * G m k := by
  rw [omegaMatrix_def, Matrix.diagonal_mul, Pi.star_apply]

/-- Diagonal-reflection commutation identity
$\bm{h}_{r,q}^H \bm{\Theta} = \bm{t}^H \mathrm{diag}(\bm{h}_{r,q}^H)$. -/
theorem star_vecMul_risMatrix_eq {M : ℕ} (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) :
    star h_rq ᵥ* risMatrix θ = star (phaseConjVec θ) ᵥ* Matrix.diagonal (star h_rq) := by
  ext m
  rw [risMatrix_def, Matrix.vecMul_diagonal, Matrix.vecMul_diagonal, star_phaseConjVec, mul_comm]

/-- Reflected channel identity $\bm{h}_{r,q}^H \bm{\Theta} \bm{G} = \bm{t}^H \bm{\Omega}_q$. -/
theorem reflectedChannel_eq_star_phaseConjVec_mul_omega {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ) :
    ((star h_rq ᵥ* risMatrix θ) ᵥ* G) = (star (phaseConjVec θ) ᵥ* omegaMatrix h_rq G) := by
  rw [star_vecMul_risMatrix_eq, Matrix.vecMul_vecMul, omegaMatrix_def]

/-- The composite downlink channel row vector $\bm{h}_q^H$ equals
$\bm{t}^H \bm{\Omega}_q + \bm{h}_{d,q}^H$. -/
theorem effectiveChannelConj_eq_omega {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq : Fin N_a → ℂ) :
    effectiveChannelConj h_rq θ G h_dq =
      (star (phaseConjVec θ) ᵥ* omegaMatrix h_rq G) + star h_dq := by
  rw [effectiveChannelConj_def, reflectedChannel_eq_star_phaseConjVec_mul_omega]

/-- The channel-beam response $(\bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H)\bm{b}_n$
equals $(\bm{t}^H \bm{\Omega}_q + \bm{h}_{d,q}^H)\bm{b}_n$. -/
theorem channelBeamResponse_eq_omega {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) :
    channelBeamResponse h_rq θ G h_dq b_n =
      ((star (phaseConjVec θ) ᵥ* omegaMatrix h_rq G) + star h_dq) ⬝ᵥ b_n := by
  rw [channelBeamResponse_def, effectiveChannelConj_eq_omega]

/-! ### Augmented Phase Vector $\overline{\bm{t}}$, Matrix $\bm{Z}_{q,n}$, and Matrix $\bm{T}$ -/

/-- Index carrier `Fin M ⊕ Unit` of cardinality $M + 1$ for the augmented phase vector
$\overline{\bm{t}} \in \mathbb{C}^{M+1}$ and matrices $\bm{Z}_{q,n}, \bm{T} \in
\mathbb{C}^{(M+1) \times (M+1)}$. -/
abbrev P3Index (M : ℕ) : Type := Fin M ⊕ Unit

/-- Augmented phase vector $\overline{\bm{t}} = [\bm{t}; 1] \in \mathbb{C}^{M+1}$ placing
$\bm{t} \in \mathbb{C}^M$ in the first $M$ components and $1$ in the $(M+1)$-st component. -/
def augmentedPhaseVec {M : ℕ} (t : Fin M → ℂ) : P3Index M → ℂ
  | Sum.inl m => t m
  | Sum.inr () => 1

theorem augmentedPhaseVec_def {M : ℕ} (t : Fin M → ℂ) :
    augmentedPhaseVec t = Sum.elim t (fun _ => 1) := by ext i; cases i <;> rfl

@[simp, grind =]
theorem augmentedPhaseVec_inl {M : ℕ} (t : Fin M → ℂ) (m : Fin M) :
    augmentedPhaseVec t (Sum.inl m) = t m := by rfl

@[simp, grind =]
theorem augmentedPhaseVec_inr {M : ℕ} (t : Fin M → ℂ) (u : Unit) :
    augmentedPhaseVec t (Sum.inr u) = 1 := by rfl

/-- The augmented phase vector $\overline{\bm{t}} = [\bm{t}; 1]$ is never the zero vector because
its $(M+1)$-st entry is $1$. -/
theorem augmentedPhaseVec_ne_zero {M : ℕ} (t : Fin M → ℂ) : augmentedPhaseVec t ≠ 0 := by
  intro h; have h1 : augmentedPhaseVec t (Sum.inr ()) = 0 := congrFun h (Sum.inr ()); simp at h1

/-- Rank-one Hermitian matrix $\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H \in
\mathbb{C}^{(M+1) \times (M+1)}$ associated with an augmented vector
$\overline{\bm{t}} \in \mathbb{C}^{M+1}$. -/
def p3RankOneMatrix {M : ℕ} (tBar : P3Index M → ℂ) : Matrix (P3Index M) (P3Index M) ℂ :=
  Matrix.vecMulVec tBar (star tBar)

theorem p3RankOneMatrix_def {M : ℕ} (tBar : P3Index M → ℂ) :
    p3RankOneMatrix tBar = Matrix.vecMulVec tBar (star tBar) := by rfl

@[simp, grind =]
theorem p3RankOneMatrix_apply {M : ℕ} (tBar : P3Index M → ℂ) (i j : P3Index M) :
    p3RankOneMatrix tBar i j = tBar i * star (tBar j) := by rfl

/-- Augmented channel-beam response vector
$\bm{u}_{q,n} = [\bm{\Omega}_q \bm{b}_n;\; \bm{h}_{d,q}^H \bm{b}_n] \in \mathbb{C}^{M+1}$. -/
noncomputable def augmentedChannelBeamVec {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) : P3Index M → ℂ
  | Sum.inl m => (omegaMatrix h_rq G *ᵥ b_n) m
  | Sum.inr () => star h_dq ⬝ᵥ b_n

theorem augmentedChannelBeamVec_def {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) :
    augmentedChannelBeamVec h_rq G h_dq b_n =
      Sum.elim (omegaMatrix h_rq G *ᵥ b_n) (fun _ => star h_dq ⬝ᵥ b_n) := by
  ext i; cases i <;> rfl

@[simp, grind =]
theorem augmentedChannelBeamVec_inl {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) (m : Fin M) :
    augmentedChannelBeamVec h_rq G h_dq b_n (Sum.inl m) = (omegaMatrix h_rq G *ᵥ b_n) m := by rfl

@[simp, grind =]
theorem augmentedChannelBeamVec_inr {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) (u : Unit) :
    augmentedChannelBeamVec h_rq G h_dq b_n (Sum.inr u) = star h_dq ⬝ᵥ b_n := by rfl

/-- Block matrix $\bm{Z}_{q,n} \in \mathbb{C}^{(M+1) \times (M+1)}$ defined by its four blocks:
$$\bm{Z}_{q,n} = \begin{bmatrix}
\bm{\Omega}_q \bm{b}_n \bm{b}_n^H \bm{\Omega}_q^H &
\bm{b}_n^H \bm{h}_{d,q} \bm{\Omega}_q \bm{b}_n \\
\bm{h}_{d,q}^H \bm{b}_n \bm{b}_n^H \bm{\Omega}_q^H &
|\bm{h}_{d,q}^H \bm{b}_n|^2
\end{bmatrix}.$$ -/
noncomputable def matrixZ {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b_n : Fin N_a → ℂ) : Matrix (P3Index M) (P3Index M) ℂ
  | Sum.inl m₁, Sum.inl m₂ =>
      (omegaMatrix h_rq G *ᵥ b_n) m₁ * star ((omegaMatrix h_rq G *ᵥ b_n) m₂)
  | Sum.inl m₁, Sum.inr () => star (star h_dq ⬝ᵥ b_n) * (omegaMatrix h_rq G *ᵥ b_n) m₁
  | Sum.inr (), Sum.inl m₂ => (star h_dq ⬝ᵥ b_n) * star ((omegaMatrix h_rq G *ᵥ b_n) m₂)
  | Sum.inr (), Sum.inr () => ((‖star h_dq ⬝ᵥ b_n‖ ^ 2 : ℝ) : ℂ)

@[simp, grind =]
theorem matrixZ_inl_inl {M N_a : ℕ} (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b_n : Fin N_a → ℂ) (m₁ m₂ : Fin M) :
    matrixZ h_rq G h_dq b_n (Sum.inl m₁) (Sum.inl m₂) =
      (omegaMatrix h_rq G *ᵥ b_n) m₁ * star ((omegaMatrix h_rq G *ᵥ b_n) m₂) := by rfl

@[simp, grind =]
theorem matrixZ_inl_inr {M N_a : ℕ} (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b_n : Fin N_a → ℂ) (m₁ : Fin M) (u : Unit) :
    matrixZ h_rq G h_dq b_n (Sum.inl m₁) (Sum.inr u) =
      star (star h_dq ⬝ᵥ b_n) * (omegaMatrix h_rq G *ᵥ b_n) m₁ := by rfl

@[simp, grind =]
theorem matrixZ_inr_inl {M N_a : ℕ} (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b_n : Fin N_a → ℂ) (u : Unit) (m₂ : Fin M) :
    matrixZ h_rq G h_dq b_n (Sum.inr u) (Sum.inl m₂) =
      (star h_dq ⬝ᵥ b_n) * star ((omegaMatrix h_rq G *ᵥ b_n) m₂) := by rfl

@[simp, grind =]
theorem matrixZ_inr_inr {M N_a : ℕ} (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq : Fin N_a → ℂ) (b_n : Fin N_a → ℂ) (u₁ u₂ : Unit) :
    matrixZ h_rq G h_dq b_n (Sum.inr u₁) (Sum.inr u₂) =
      ((‖star h_dq ⬝ᵥ b_n‖ ^ 2 : ℝ) : ℂ) := by rfl

private theorem mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_eq_ofReal_norm_sq]

/-- Outer-product factorization $\bm{Z}_{q,n} = \bm{u}_{q,n} \bm{u}_{q,n}^H$ where
$\bm{u}_{q,n} = [\bm{\Omega}_q \bm{b}_n;\; \bm{h}_{d,q}^H \bm{b}_n]$. -/
theorem matrixZ_eq_vecMulVec_augmentedChannelBeamVec {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) :
    matrixZ h_rq G h_dq b_n =
      Matrix.vecMulVec (augmentedChannelBeamVec h_rq G h_dq b_n)
        (star (augmentedChannelBeamVec h_rq G h_dq b_n)) := by
  ext i j
  rcases i with m₁ | ⟨⟩ <;> rcases j with m₂ | ⟨⟩
  · rfl
  · simp [Matrix.vecMulVec_apply, mul_comm]
  · rfl
  · rw [matrixZ_inr_inr, Matrix.vecMulVec_apply, Pi.star_apply, augmentedChannelBeamVec_inr,
      mul_star_self_eq_ofReal_norm_sq]

/-- The block matrix $\bm{Z}_{q,n}$ is positive semidefinite: $\bm{Z}_{q,n} \succeq \bm{0}$. -/
theorem posSemidef_matrixZ {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) :
    (matrixZ h_rq G h_dq b_n).PosSemidef := by
  rw [matrixZ_eq_vecMulVec_augmentedChannelBeamVec]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- The block matrix $\bm{Z}_{q,n}$ is Hermitian: $\bm{Z}_{q,n}^H = \bm{Z}_{q,n}$. -/
theorem isHermitian_matrixZ {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) :
    (matrixZ h_rq G h_dq b_n).IsHermitian :=
  (posSemidef_matrixZ h_rq G h_dq b_n).isHermitian

private theorem vecMulVec_mulVec {ι : Type*} [Fintype ι] (u v x : ι → ℂ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem trace_vecMulVec_mul {ι : Type*} [Fintype ι]
    (u v : ι → ℂ) (A : Matrix ι ι ℂ) :
    (Matrix.vecMulVec u v * A).trace = v ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem trace_mul_vecMulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    (A * Matrix.vecMulVec u v).trace = v ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- For any matrix $\bm{T} \in \mathbb{C}^{(M+1) \times (M+1)}$, the trace
$\mathrm{tr}(\bm{Z}_{q,n} \bm{T})$ equals the quadratic form
$\bm{u}_{q,n}^H \bm{T} \bm{u}_{q,n}$. -/
theorem trace_matrixZ_mul_eq_quadratic_form {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ)
    (T : Matrix (P3Index M) (P3Index M) ℂ) :
    (matrixZ h_rq G h_dq b_n * T).trace =
      star (augmentedChannelBeamVec h_rq G h_dq b_n) ⬝ᵥ
        (T *ᵥ augmentedChannelBeamVec h_rq G h_dq b_n) := by
  rw [matrixZ_eq_vecMulVec_augmentedChannelBeamVec, trace_vecMulVec_mul]

/-- For any positive semidefinite matrix $\bm{T} \succeq \bm{0}$, the trace
$\mathrm{tr}(\bm{Z}_{q,n} \bm{T})$ is nonnegative in the complex partial order
($\mathrm{Re}(\mathrm{tr}(\bm{Z}_{q,n}\bm{T})) \ge 0$ and
$\mathrm{Im}(\mathrm{tr}(\bm{Z}_{q,n}\bm{T})) = 0$). -/
theorem trace_matrixZ_mul_posSemidef_nonneg_complex {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ)
    {T : Matrix (P3Index M) (P3Index M) ℂ} (hT : T.PosSemidef) :
    0 ≤ (matrixZ h_rq G h_dq b_n * T).trace := by
  rw [trace_matrixZ_mul_eq_quadratic_form]
  exact hT.dotProduct_mulVec_nonneg _

/-- For any positive semidefinite matrix $\bm{T} \succeq \bm{0}$, the real part of
$\mathrm{tr}(\bm{Z}_{q,n} \bm{T})$ is nonnegative. -/
theorem trace_matrixZ_mul_posSemidef_nonneg {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ)
    {T : Matrix (P3Index M) (P3Index M) ℂ} (hT : T.PosSemidef) :
    0 ≤ ((matrixZ h_rq G h_dq b_n * T).trace).re :=
  (Complex.nonneg_iff.mp (trace_matrixZ_mul_posSemidef_nonneg_complex h_rq G h_dq b_n hT)).1

/-- For any positive semidefinite matrix $\bm{T} \succeq \bm{0}$, the imaginary part of
$\mathrm{tr}(\bm{Z}_{q,n} \bm{T})$ is zero. -/
theorem trace_matrixZ_mul_posSemidef_im_eq_zero {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ)
    {T : Matrix (P3Index M) (P3Index M) ℂ} (hT : T.PosSemidef) :
    ((matrixZ h_rq G h_dq b_n * T).trace).im = 0 :=
  (Complex.nonneg_iff.mp (trace_matrixZ_mul_posSemidef_nonneg_complex h_rq G h_dq b_n hT)).2.symm

/-! ### Quadratic-Form and Trace Reformulation of the Cascaded Channel Gain -/

/-- The inner product $(\bm{t}^H \bm{\Omega}_q + \bm{h}_{d,q}^H)\bm{b}_n$ equals
$\overline{\bm{t}}^H \bm{u}_{q,n}$. -/
theorem omega_beam_dotProduct_eq_star_augmentedPhaseVec_dotProduct {M N_a : ℕ}
    (t h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) :
    ((star t ᵥ* omegaMatrix h_rq G) + star h_dq) ⬝ᵥ b_n =
      star (augmentedPhaseVec t) ⬝ᵥ augmentedChannelBeamVec h_rq G h_dq b_n := by
  rw [add_dotProduct, ← Matrix.dotProduct_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

/-- First equality in the quadratic channel-gain expansion:
$$|(\bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H)\bm{b}_n|^2 =
|(\bm{t}^H \bm{\Omega}_q + \bm{h}_{d,q}^H)\bm{b}_n|^2.$$ -/
theorem norm_sq_channelBeamResponse_eq_omega {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq b_n : Fin N_a → ℂ) :
    ‖channelBeamResponse h_rq θ G h_dq b_n‖ ^ 2 =
      ‖((star (phaseConjVec θ) ᵥ* omegaMatrix h_rq G) + star h_dq) ⬝ᵥ b_n‖ ^ 2 := by
  rw [channelBeamResponse_eq_omega]

/-- Four-term expansion of the squared cascaded channel-beam magnitude:
$$\begin{aligned}
|(\bm{t}^H \bm{\Omega}_q + \bm{h}_{d,q}^H)\bm{b}_n|^2 &=
\bm{t}^H \bm{\Omega}_q \bm{b}_n \bm{b}_n^H \bm{\Omega}_q^H \bm{t} +
\bm{t}^H \bm{\Omega}_q \bm{b}_n \bm{b}_n^H \bm{h}_{d,q} \\
&\quad + \bm{b}_n^H \bm{\Omega}_q^H \bm{t} \bm{h}_{d,q}^H \bm{b}_n +
\bm{b}_n^H \bm{h}_{d,q} \bm{h}_{d,q}^H \bm{b}_n.
\end{aligned}$$ -/
theorem norm_sq_omega_beam_eq_four_term_sum {M N_a : ℕ}
    (t h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) :
    ((‖((star t ᵥ* omegaMatrix h_rq G) + star h_dq) ⬝ᵥ b_n‖ ^ 2 : ℝ) : ℂ) =
      (star t ⬝ᵥ (omegaMatrix h_rq G *ᵥ b_n)) *
          star (star t ⬝ᵥ (omegaMatrix h_rq G *ᵥ b_n)) +
        (star t ⬝ᵥ (omegaMatrix h_rq G *ᵥ b_n)) * star (star h_dq ⬝ᵥ b_n) +
        star (star t ⬝ᵥ (omegaMatrix h_rq G *ᵥ b_n)) * (star h_dq ⬝ᵥ b_n) +
        star (star h_dq ⬝ᵥ b_n) * (star h_dq ⬝ᵥ b_n) := by
  rw [← mul_star_self_eq_ofReal_norm_sq, add_dotProduct, ← Matrix.dotProduct_mulVec, star_add]
  ring

private theorem star_dotProduct_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp [dotProduct, mul_comm]

/-- Quadratic-form identity
$|(\bm{t}^H \bm{\Omega}_q + \bm{h}_{d,q}^H)\bm{b}_n|^2 =
\overline{\bm{t}}^H \bm{Z}_{q,n} \overline{\bm{t}}$. -/
theorem norm_sq_omega_beam_eq_quadratic_form {M N_a : ℕ}
    (t h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) :
    ((‖((star t ᵥ* omegaMatrix h_rq G) + star h_dq) ⬝ᵥ b_n‖ ^ 2 : ℝ) : ℂ) =
      star (augmentedPhaseVec t) ⬝ᵥ (matrixZ h_rq G h_dq b_n *ᵥ augmentedPhaseVec t) := by
  rw [omega_beam_dotProduct_eq_star_augmentedPhaseVec_dotProduct,
    ← mul_star_self_eq_ofReal_norm_sq, matrixZ_eq_vecMulVec_augmentedChannelBeamVec,
    vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, star_dotProduct_comm, mul_comm]

/-- Trace identity
$\overline{\bm{t}}^H \bm{Z}_{q,n} \overline{\bm{t}} = \mathrm{tr}(\bm{Z}_{q,n} \bm{T})$
for $\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$. -/
theorem quadratic_form_matrixZ_eq_trace {M N_a : ℕ}
    (t h_rq : Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ) (h_dq b_n : Fin N_a → ℂ) :
    star (augmentedPhaseVec t) ⬝ᵥ (matrixZ h_rq G h_dq b_n *ᵥ augmentedPhaseVec t) =
      (matrixZ h_rq G h_dq b_n * p3RankOneMatrix (augmentedPhaseVec t)).trace := by
  rw [p3RankOneMatrix_def, trace_mul_vecMulVec]

/-- Complete trace reformulation of the squared channel-beam response:
$$|(\bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H)\bm{b}_n|^2 =
\mathrm{tr}(\bm{Z}_{q,n} \bm{T})$$
in $\mathbb{C}$ for $\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$ with
$\bm{t} = [e^{j\theta_1}, \dots, e^{j\theta_M}]^H$. -/
theorem channelBeamResponse_norm_sq_eq_trace_matrixZ {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq b_n : Fin N_a → ℂ) :
    ((‖channelBeamResponse h_rq θ G h_dq b_n‖ ^ 2 : ℝ) : ℂ) =
      (matrixZ h_rq G h_dq b_n *
        p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ))).trace := by
  rw [norm_sq_channelBeamResponse_eq_omega, norm_sq_omega_beam_eq_quadratic_form,
    quadratic_form_matrixZ_eq_trace]

/-- Real-valued trace reformulation of the squared channel-beam response:
$$|(\bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H)\bm{b}_n|^2 =
\mathrm{Re}(\mathrm{tr}(\bm{Z}_{q,n} \bm{T})).$$ -/
theorem channelBeamResponse_norm_sq_eq_re_trace_matrixZ {M N_a : ℕ}
    (h_rq : Fin M → ℂ) (θ : Fin M → ℝ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_dq b_n : Fin N_a → ℂ) :
    ‖channelBeamResponse h_rq θ G h_dq b_n‖ ^ 2 =
      ((matrixZ h_rq G h_dq b_n *
        p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ))).trace).re := by
  have h := congrArg Complex.re (channelBeamResponse_norm_sq_eq_trace_matrixZ h_rq θ G h_dq b_n)
  rwa [Complex.ofReal_re] at h

/-! ### Properties of $\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$ and Feasibility -/

/-- Any rank-one outer product matrix $\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$ is
positive semidefinite. -/
theorem posSemidef_p3RankOneMatrix {M : ℕ} (tBar : P3Index M → ℂ) :
    (p3RankOneMatrix tBar).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star tBar

/-- Any rank-one outer product matrix $\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$ is
Hermitian. -/
theorem isHermitian_p3RankOneMatrix {M : ℕ} (tBar : P3Index M → ℂ) :
    (p3RankOneMatrix tBar).IsHermitian :=
  (posSemidef_p3RankOneMatrix tBar).isHermitian

/-- Diagonal entries of $\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$ satisfy
$[\bm{T}]_{i,i} = |\overline{\bm{t}}_i|^2$. -/
theorem p3RankOneMatrix_diag_eq_norm_sq {M : ℕ} (tBar : P3Index M → ℂ) (i : P3Index M) :
    p3RankOneMatrix tBar i i = ((‖tBar i‖ ^ 2 : ℝ) : ℂ) := by
  rw [p3RankOneMatrix_apply, mul_star_self_eq_ofReal_norm_sq]

/-- For an augmented vector $\overline{\bm{t}}$, a diagonal entry $[\bm{T}]_{i,i}$ equals $1$ if
and only if $|\overline{\bm{t}}_i| = 1$. -/
theorem p3RankOneMatrix_diag_eq_one_iff_norm_eq_one {M : ℕ}
    (tBar : P3Index M → ℂ) (i : P3Index M) :
    p3RankOneMatrix tBar i i = 1 ↔ ‖tBar i‖ = 1 := by
  rw [p3RankOneMatrix_diag_eq_norm_sq, ← Complex.ofReal_one, Complex.ofReal_inj]
  refine ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩
  have hnn : 0 ≤ ‖tBar i‖ := norm_nonneg _
  nlinarith

/-- For $\overline{\bm{t}} = [\bm{t}; 1]$, all $M + 1$ diagonal entries of
$\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$ equal $1$ if and only if $\bm{t}$ has unit-modulus
entries ($|\bm{t}_m| = 1$ for all $m$). -/
theorem p3RankOneMatrix_diag_eq_one_iff_isUnitModulusVec {M : ℕ} (t : Fin M → ℂ) :
    (∀ i : P3Index M, p3RankOneMatrix (augmentedPhaseVec t) i i = 1) ↔ IsUnitModulusVec t := by
  simp_rw [p3RankOneMatrix_diag_eq_one_iff_norm_eq_one, isUnitModulusVec_iff]
  refine ⟨fun h m => h (Sum.inl m), ?_⟩
  rintro h (m | ⟨⟩)
  · exact h m
  · simp

/-- For any $\bm{\theta} \in \mathbb{R}^M$, all diagonal entries of
$\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$ with $\bm{t} = \mathrm{phaseConjVec}(\bm{\theta})$
equal $1$. -/
theorem p3RankOneMatrix_phaseConjVec_diag_eq_one {M : ℕ} (θ : Fin M → ℝ) (i : P3Index M) :
    p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ)) i i = 1 :=
  (p3RankOneMatrix_diag_eq_one_iff_isUnitModulusVec (phaseConjVec θ)).mpr
    (isUnitModulusVec_phaseConjVec θ) i

/-- If $\overline{\bm{t}} \in \mathbb{C}^{M+1}$ has at least one nonzero entry, the outer-product
matrix $\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$ has rank $1$. -/
theorem rank_p3RankOneMatrix_of_ne_zero {M : ℕ} {tBar : P3Index M → ℂ}
    (ht : ∃ i : P3Index M, tBar i ≠ 0) : (p3RankOneMatrix tBar).rank = 1 := by
  have hle : (p3RankOneMatrix tBar).rank ≤ 1 := by
    rw [p3RankOneMatrix_def]; exact Matrix.rank_vecMulVec_le tBar (star tBar)
  have hne : (p3RankOneMatrix tBar).rank ≠ 0 := by
    rcases ht with ⟨i, hi⟩
    intro h0
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    have hvec : (p3RankOneMatrix tBar).mulVecLin (Pi.single i 1) = 0 := by
      rw [h0, LinearMap.zero_apply]
    have hii : p3RankOneMatrix tBar i i = 0 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congrFun hvec i
    rw [p3RankOneMatrix_apply, mul_eq_zero, star_eq_zero, or_self] at hii
    exact hi hii
  omega

/-- For any $\bm{t} \in \mathbb{C}^M$, the rank-one matrix
$\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$ formed from $\overline{\bm{t}} = [\bm{t}; 1]$ has
$\mathrm{rank}(\bm{T}) = 1$. -/
@[simp]
theorem rank_p3RankOneMatrix_augmented {M : ℕ} (t : Fin M → ℂ) :
    (p3RankOneMatrix (augmentedPhaseVec t)).rank = 1 :=
  rank_p3RankOneMatrix_of_ne_zero ⟨Sum.inr (), by simp⟩

/-- Any Hermitian matrix $\bm{T} \in \mathbb{C}^{(M+1) \times (M+1)}$ with
$\mathrm{rank}(\bm{T}) = 1$ and $[\bm{T}]_{M+1, M+1} = 1$ equals the outer product
$\overline{\bm{t}}\,\overline{\bm{t}}^H$ of the augmented vector $\overline{\bm{t}} = [\bm{t}; 1]$
extracted from its last column. -/
theorem eq_p3RankOneMatrix_augmented_of_isHermitian_rank_eq_one {M : ℕ}
    {T : Matrix (P3Index M) (P3Index M) ℂ}
    (hHerm : T.IsHermitian) (hrank : T.rank = 1) (hlast : T (Sum.inr ()) (Sum.inr ()) = 1) :
    T = p3RankOneMatrix (augmentedPhaseVec (fun m => T (Sum.inl m) (Sum.inr ()))) := by
  let v : P3Index M → ℂ := fun i => T i (Sum.inr ())
  have hv_last : v (Sum.inr ()) = 1 := hlast
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (Sum.inr ())
    simp [v, hlast] at h1
  have hv_mem : v ∈ LinearMap.range T.mulVecLin := by
    refine ⟨Pi.single (Sum.inr ()) 1, ?_⟩
    ext i
    simp [v, Matrix.mulVec_single]
  have hspan : LinearMap.range T.mulVecLin = ℂ ∙ v :=
    eq_span_singleton_of_mem_of_finrank_eq_one hrank hv_mem hv_ne
  have hT_eq : T = p3RankOneMatrix v := by
    ext i j
    have hmem : (fun r => T r j) ∈ LinearMap.range T.mulVecLin := by
      refine ⟨Pi.single j 1, ?_⟩
      ext r
      simp [Matrix.mulVec_single]
    rw [hspan, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc_eq : c = star (v j) := by
      have h1 : c * v (Sum.inr ()) = T (Sum.inr ()) j := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc (Sum.inr ())
      rw [hv_last, mul_one] at h1
      have h2 : T (Sum.inr ()) j = star (T j (Sum.inr ())) := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.symm (Sum.inr ())) j
      rw [h1, h2]
    have hij : c * v i = T i j := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc i
    rw [← hij, hc_eq, p3RankOneMatrix_apply, mul_comm]
  have hv_aug : v = augmentedPhaseVec (fun m => T (Sum.inl m) (Sum.inr ())) := by
    funext x
    rcases x with m | ⟨⟩
    · rfl
    · exact hv_last
  calc
    T = p3RankOneMatrix v := hT_eq
    _ = p3RankOneMatrix (augmentedPhaseVec (fun m => T (Sum.inl m) (Sum.inr ()))) := by
          rw [hv_aug]

/-- Semidefinite relaxation (SDR) feasibility predicate for the second sub-problem (dropping the
rank-one constraint):
- $\sum_{n=1}^N y_n \mathrm{Re}(\mathrm{tr}(\bm{Z}_{q,n}\bm{T})) \ge
  \tau \sigma^2 r_q \sum_{n=1}^N y_n$ for all $q \in \{1, \dots, Q\}$,
- $[\bm{T}]_{i,i} = 1$ for all $i \in \{1, \dots, M + 1\}$,
- $\bm{T} \succeq \bm{0}$. -/
def IsP3SDRFeasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) (T : Matrix (P3Index M) (P3Index M) ℂ) : Prop :=
  (∀ q : Fin Q,
      τ * σ ^ 2 * r q * (∑ n : Fin N, y n) ≤
        ∑ n : Fin N, y n * ((matrixZ (h_r q) G (h_d q) (b n) * T).trace).re) ∧
    (∀ i : P3Index M, T i i = 1) ∧ T.PosSemidef

theorem isP3SDRFeasible_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) (T : Matrix (P3Index M) (P3Index M) ℂ) :
    IsP3SDRFeasible h_r G h_d b σ τ y r T ↔
      (∀ q : Fin Q,
          τ * σ ^ 2 * r q * (∑ n : Fin N, y n) ≤
            ∑ n : Fin N, y n * ((matrixZ (h_r q) G (h_d q) (b n) * T).trace).re) ∧
        (∀ i : P3Index M, T i i = 1) ∧ T.PosSemidef :=
  Iff.rfl

/-- Exact rank-one feasibility predicate for the second sub-problem: $\bm{T}$ satisfies the SDR
constraints and $\mathrm{rank}(\bm{T}) = 1$. -/
def IsP3Feasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) (T : Matrix (P3Index M) (P3Index M) ℂ) : Prop :=
  IsP3SDRFeasible h_r G h_d b σ τ y r T ∧ T.rank = 1

theorem isP3Feasible_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) (T : Matrix (P3Index M) (P3Index M) ℂ) :
    IsP3Feasible h_r G h_d b σ τ y r T ↔
      IsP3SDRFeasible h_r G h_d b σ τ y r T ∧ T.rank = 1 :=
  Iff.rfl

/-- Equivalence between rank-one feasibility of
$\bm{T}(\bm{\theta}) = \overline{\bm{t}}\,\overline{\bm{t}}^H$ in the second sub-problem and
feasibility of $(\bm{y}, \bm{r}, \bm{\theta})$ in the initial access problem when
$\bm{\theta} \in [0, 2\pi]^M$, $\bm{y} \in \{0, 1\}^N$ with $\sum_{n=1}^N y_n > 0$,
$\bm{r} \in \{0, 1\}^Q$, and $\sigma \ne 0$. -/
theorem isP3Feasible_p3RankOneMatrix_phaseConjVec_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ)
    {y : Fin N → ℝ} (hy : IsBinaryVec y) (hy_pos : 0 < ∑ n : Fin N, y n)
    {r : Fin Q → ℝ} (hr : IsBinaryVec r) {θ : Fin M → ℝ} (hθ : IsValidPhaseShift θ) :
    IsP3Feasible h_r G h_d b σ τ y r (p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ))) ↔
      IsP1Feasible h_r G h_d b σ τ y r θ := by
  rw [isP3Feasible_iff, isP3SDRFeasible_iff, isP1Feasible_iff]
  have hdiag := p3RankOneMatrix_phaseConjVec_diag_eq_one θ
  have hpsd := posSemidef_p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ))
  have hrank := rank_p3RankOneMatrix_augmented (phaseConjVec θ)
  have hsnr :
      (∀ q : Fin Q,
          τ * σ ^ 2 * r q * (∑ n : Fin N, y n) ≤
            ∑ n : Fin N, y n * ((matrixZ (h_r q) G (h_d q) (b n) *
              p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ))).trace).re) ↔
        ∀ q : Fin Q, IsZoneActivated (h_r q) θ G (h_d q) b σ τ y (r q) := by
    refine forall_congr' fun q => ?_
    rw [isZoneActivated_iff_cleared_denom (h_r q) θ G (h_d q) b hσ τ hy_pos (r q)]
    have hsum :
        (∑ n : Fin N, y n * ((matrixZ (h_r q) G (h_d q) (b n) *
            p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ))).trace).re) =
          ∑ n : Fin N, ‖channelBeamResponse (h_r q) θ G (h_d q) (b n)‖ ^ 2 * y n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← channelBeamResponse_norm_sq_eq_re_trace_matrixZ, mul_comm]
    rw [hsum]
  exact ⟨fun ⟨⟨h1, _, _⟩, _⟩ => ⟨hsnr.mp h1, hθ, hr, hy, hy_pos⟩,
    fun ⟨h1, _, _, _, _⟩ => ⟨⟨hsnr.mpr h1, hdiag, hpsd⟩, hrank⟩⟩

/-! ### Phase Extraction from Candidate Vectors -/

/-- Extracted phase angle $\arg(\tilde{\bm{t}}_m / \tilde{\bm{t}}_{M+1}) \in (-\pi, \pi]$ for the
$m$-th RIS element from a candidate vector $\tilde{\bm{t}} \in \mathbb{C}^{M+1}$. -/
noncomputable def extractPhaseAngle {M : ℕ} (tTilde : P3Index M → ℂ) (m : Fin M) : ℝ :=
  Complex.arg (tTilde (Sum.inl m) / tTilde (Sum.inr ()))

theorem extractPhaseAngle_def {M : ℕ} (tTilde : P3Index M → ℂ) (m : Fin M) :
    extractPhaseAngle tTilde m = Complex.arg (tTilde (Sum.inl m) / tTilde (Sum.inr ())) := by rfl

/-- Extracted unit-modulus complex phase vector
$\bm{t}_m = \exp(j \arg(\tilde{\bm{t}}_m / \tilde{\bm{t}}_{M+1})) \in \mathbb{C}^M$. -/
noncomputable def extractUnitPhaseVec {M : ℕ} (tTilde : P3Index M → ℂ) (m : Fin M) : ℂ :=
  Complex.exp (Complex.I * (extractPhaseAngle tTilde m : ℂ))

theorem extractUnitPhaseVec_def {M : ℕ} (tTilde : P3Index M → ℂ) :
    extractUnitPhaseVec tTilde =
      fun m => Complex.exp (Complex.I * (extractPhaseAngle tTilde m : ℂ)) := by rfl

@[simp, grind =]
theorem extractUnitPhaseVec_apply {M : ℕ} (tTilde : P3Index M → ℂ) (m : Fin M) :
    extractUnitPhaseVec tTilde m =
      Complex.exp (Complex.I * (extractPhaseAngle tTilde m : ℂ)) := by rfl

/-- Every component of the extracted phase vector $\bm{t}_m =
\exp(j \arg(\tilde{\bm{t}}_m / \tilde{\bm{t}}_{M+1}))$ has unit modulus. -/
theorem norm_extractUnitPhaseVec {M : ℕ} (tTilde : P3Index M → ℂ) (m : Fin M) :
    ‖extractUnitPhaseVec tTilde m‖ = 1 := by
  rw [extractUnitPhaseVec_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The extracted phase vector always satisfies the unit-modulus constraint
$|\bm{t}_m| = 1$ for all $m \in \{1, \dots, M\}$. -/
theorem isUnitModulusVec_extractUnitPhaseVec {M : ℕ} (tTilde : P3Index M → ℂ) :
    IsUnitModulusVec (extractUnitPhaseVec tTilde) :=
  norm_extractUnitPhaseVec tTilde

/-- When the $m$-th and $(M+1)$-st components of $\tilde{\bm{t}}$ have unit modulus, the extracted
unit-modulus entry $\exp(j \arg(\tilde{\bm{t}}_m / \tilde{\bm{t}}_{M+1}))$ equals the quotient
$\tilde{\bm{t}}_m / \tilde{\bm{t}}_{M+1}$. -/
theorem extractUnitPhaseVec_eq_div {M : ℕ} {tTilde : P3Index M → ℂ} {m : Fin M}
    (hm : ‖tTilde (Sum.inl m)‖ = 1) (hlast : ‖tTilde (Sum.inr ())‖ = 1) :
    extractUnitPhaseVec tTilde m = tTilde (Sum.inl m) / tTilde (Sum.inr ()) := by
  rw [extractUnitPhaseVec_apply, extractPhaseAngle_def, mul_comm]
  set z := tTilde (Sum.inl m) / tTilde (Sum.inr ())
  have hz : ‖z‖ = 1 := by rw [norm_div, hm, hlast, div_one]
  calc
    Complex.exp ((Complex.arg z : ℂ) * Complex.I)
      = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
          rw [hz, Complex.ofReal_one, one_mul]
    _ = z := Complex.norm_mul_exp_arg_mul_I z

/-- When every component of $\tilde{\bm{t}} \in \mathbb{C}^{M+1}$ has unit modulus
($|\tilde{\bm{t}}_i| = 1$ for all $i$, equivalently $[\tilde{\bm{t}}\tilde{\bm{t}}^H]_{i,i} = 1$),
augmenting the extracted vector $\bm{t}_m = \exp(j \arg(\tilde{\bm{t}}_m / \tilde{\bm{t}}_{M+1}))$
to $\overline{\bm{t}} = [\bm{t}; 1]$ produces the exact same rank-one matrix:
$\overline{\bm{t}}\,\overline{\bm{t}}^H = \tilde{\bm{t}}\,\tilde{\bm{t}}^H$. -/
theorem p3RankOneMatrix_augmented_extractUnitPhaseVec {M : ℕ}
    {tTilde : P3Index M → ℂ} (ht : ∀ i : P3Index M, ‖tTilde i‖ = 1) :
    p3RankOneMatrix (augmentedPhaseVec (extractUnitPhaseVec tTilde)) =
      p3RankOneMatrix tTilde := by
  have hlast : ‖tTilde (Sum.inr ())‖ = 1 := ht (Sum.inr ())
  have hlast_ne : tTilde (Sum.inr ()) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlast; norm_num at hlast
  have hlast_mul : tTilde (Sum.inr ()) * star (tTilde (Sum.inr ())) = 1 := by
    rw [mul_star_self_eq_ofReal_norm_sq, hlast, one_pow, Complex.ofReal_one]
  have haug : ∀ i : P3Index M,
      augmentedPhaseVec (extractUnitPhaseVec tTilde) i = tTilde i / tTilde (Sum.inr ()) := by
    rintro (m | ⟨⟩)
    · rw [augmentedPhaseVec_inl, extractUnitPhaseVec_eq_div (ht (Sum.inl m)) hlast]
    · rw [augmentedPhaseVec_inr, div_self hlast_ne]
  ext i j
  rw [p3RankOneMatrix_apply, p3RankOneMatrix_apply, haug i, haug j, div_eq_mul_inv, div_eq_mul_inv,
    star_mul, star_inv₀]
  have hinv : (tTilde (Sum.inr ()))⁻¹ * (star (tTilde (Sum.inr ())))⁻¹ = 1 := by
    rw [← mul_inv, hlast_mul, inv_one]
  linear_combination tTilde i * star (tTilde j) * hinv

/-- Modulo-$2\pi$ phase reduction $\phi - 2\pi \lfloor \phi / (2\pi) \rfloor \in [0, 2\pi)$. -/
noncomputable def modTwoPi (φ : ℝ) : ℝ :=
  φ - 2 * Real.pi * (⌊φ / (2 * Real.pi)⌋ : ℝ)

theorem modTwoPi_def (φ : ℝ) :
    modTwoPi φ = φ - 2 * Real.pi * (⌊φ / (2 * Real.pi)⌋ : ℝ) := by rfl

/-- The modulo-$2\pi$ reduced angle lies in $[0, 2\pi)$. -/
theorem modTwoPi_nonneg (φ : ℝ) : 0 ≤ modTwoPi φ := by
  rw [modTwoPi_def, sub_nonneg]
  have hpi : 0 < 2 * Real.pi := by positivity
  exact (le_div_iff₀' hpi).mp (Int.floor_le _)

/-- The modulo-$2\pi$ reduced angle is strictly less than $2\pi$. -/
theorem modTwoPi_lt_two_pi (φ : ℝ) : modTwoPi φ < 2 * Real.pi := by
  rw [modTwoPi_def]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmul : φ < 2 * Real.pi * ((⌊φ / (2 * Real.pi)⌋ : ℝ) + 1) :=
    (div_lt_iff₀' hpi).mp (Int.lt_floor_add_one _)
  linarith

/-- Complex exponential $2\pi$-periodicity for `modTwoPi`:
$\exp(j\,\mathrm{modTwoPi}(\phi)) = \exp(j\phi)$. -/
theorem exp_I_mul_modTwoPi (φ : ℝ) :
    Complex.exp (Complex.I * (modTwoPi φ : ℂ)) = Complex.exp (Complex.I * (φ : ℂ)) := by
  have hrewrite :
      Complex.I * (modTwoPi φ : ℂ) =
        Complex.I * (φ : ℂ) +
          ((-⌊φ / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [modTwoPi_def]; push_cast; ring
  rw [hrewrite, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Extracted RIS phase-shift vector $\bm{\theta} \in [0, 2\pi]^M$ obtained from a candidate vector
$\tilde{\bm{t}} \in \mathbb{C}^{M+1}$ by reducing $-\arg(\tilde{\bm{t}}_m / \tilde{\bm{t}}_{M+1})$
modulo $2\pi$ so that $e^{-j\theta_m} = \exp(j\arg(\tilde{\bm{t}}_m / \tilde{\bm{t}}_{M+1}))$. -/
noncomputable def extractedPhaseShift {M : ℕ} (tTilde : P3Index M → ℂ) (m : Fin M) : ℝ :=
  modTwoPi (-extractPhaseAngle tTilde m)

theorem extractedPhaseShift_def {M : ℕ} (tTilde : P3Index M → ℂ) (m : Fin M) :
    extractedPhaseShift tTilde m = modTwoPi (-extractPhaseAngle tTilde m) := by rfl

/-- The extracted RIS phase-shift vector $\bm{\theta}$ always satisfies the box constraint
$\bm{\theta} \in [0, 2\pi]^M$. -/
theorem isValidPhaseShift_extractedPhaseShift {M : ℕ} (tTilde : P3Index M → ℂ) :
    IsValidPhaseShift (extractedPhaseShift tTilde) := by
  rw [isValidPhaseShift_iff]
  exact fun _ => ⟨modTwoPi_nonneg _, le_of_lt (modTwoPi_lt_two_pi _)⟩

/-- The conjugate RIS phase vector $\bm{t}(\bm{\theta}) = [e^{j\theta_1}, \dots, e^{j\theta_M}]^H$
of `extractedPhaseShift tTilde` equals `extractUnitPhaseVec tTilde`. -/
@[simp]
theorem phaseConjVec_extractedPhaseShift {M : ℕ} (tTilde : P3Index M → ℂ) :
    phaseConjVec (extractedPhaseShift tTilde) = extractUnitPhaseVec tTilde := by
  ext m
  rw [phaseConjVec_apply, star_risPhaseVec, extractedPhaseShift_def, extractUnitPhaseVec_apply]
  have hdirect :
      -Complex.I * (modTwoPi (-extractPhaseAngle tTilde m) : ℂ) =
        -(Complex.I * (modTwoPi (-extractPhaseAngle tTilde m) : ℂ)) := by ring
  rw [hdirect, Complex.exp_neg, exp_I_mul_modTwoPi, ← Complex.exp_neg]
  congr 1; push_cast; ring

/-- When every component of $\tilde{\bm{t}} \in \mathbb{C}^{M+1}$ has unit modulus, the rank-one
matrix associated with `extractedPhaseShift tTilde` equals $\tilde{\bm{t}}\,\tilde{\bm{t}}^H$. -/
theorem p3RankOneMatrix_phaseConjVec_extractedPhaseShift {M : ℕ}
    {tTilde : P3Index M → ℂ} (ht : ∀ i : P3Index M, ‖tTilde i‖ = 1) :
    p3RankOneMatrix (augmentedPhaseVec (phaseConjVec (extractedPhaseShift tTilde))) =
      p3RankOneMatrix tTilde := by
  rw [phaseConjVec_extractedPhaseShift, p3RankOneMatrix_augmented_extractUnitPhaseVec ht]

/-- If a unit-modulus candidate vector $\tilde{\bm{t}} \in \mathbb{C}^{M+1}$ produces an
SDR-feasible rank-one matrix $\tilde{\bm{t}}\,\tilde{\bm{t}}^H$, then the extracted phase-shift
vector `extractedPhaseShift tTilde` is feasible for the single-timeslot initial access problem. -/
theorem isP1Feasible_extractedPhaseShift_of_isP3SDRFeasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ)
    {y : Fin N → ℝ} (hy : IsBinaryVec y) (hy_pos : 0 < ∑ n : Fin N, y n)
    {r : Fin Q → ℝ} (hr : IsBinaryVec r)
    {tTilde : P3Index M → ℂ} (ht : ∀ i : P3Index M, ‖tTilde i‖ = 1)
    (hfeas : IsP3SDRFeasible h_r G h_d b σ τ y r (p3RankOneMatrix tTilde)) :
    IsP1Feasible h_r G h_d b σ τ y r (extractedPhaseShift tTilde) := by
  rw [← isP3Feasible_p3RankOneMatrix_phaseConjVec_iff h_r G h_d b hσ τ hy hy_pos hr
    (isValidPhaseShift_extractedPhaseShift tTilde)]
  refine ⟨?_, rank_p3RankOneMatrix_augmented _⟩
  rwa [p3RankOneMatrix_phaseConjVec_extractedPhaseShift ht]

/-- Any positive semidefinite matrix $\bm{T} \in \mathbb{C}^{(M+1) \times (M+1)}$ with
$\mathrm{rank}(\bm{T}) = 1$ and unit diagonal $[\bm{T}]_{i,i} = 1$ factors as
$\bm{T} = \overline{\bm{t}}\,\overline{\bm{t}}^H$ for a valid RIS phase-shift vector
$\bm{\theta} \in [0, 2\pi]^M$. -/
theorem exists_validPhaseShift_of_posSemidef_rank_eq_one_diag_one {M : ℕ}
    {T : Matrix (P3Index M) (P3Index M) ℂ}
    (hpsd : T.PosSemidef) (hrank : T.rank = 1) (hdiag : ∀ i : P3Index M, T i i = 1) :
    ∃ θ : Fin M → ℝ,
      IsValidPhaseShift θ ∧ T = p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ)) := by
  let tBar : P3Index M → ℂ := augmentedPhaseVec (fun m => T (Sum.inl m) (Sum.inr ()))
  have hT_eq : T = p3RankOneMatrix tBar :=
    eq_p3RankOneMatrix_augmented_of_isHermitian_rank_eq_one hpsd.isHermitian hrank
      (hdiag (Sum.inr ()))
  have ht_norm : ∀ i : P3Index M, ‖tBar i‖ = 1 := by
    intro i
    rw [← p3RankOneMatrix_diag_eq_one_iff_norm_eq_one, ← hT_eq]
    exact hdiag i
  refine ⟨extractedPhaseShift tBar, isValidPhaseShift_extractedPhaseShift tBar, ?_⟩
  rw [hT_eq, p3RankOneMatrix_phaseConjVec_extractedPhaseShift ht_norm]

/-- Full matrix-level feasibility equivalence between the rank-one second sub-problem and the
single-timeslot initial access problem: an arbitrary matrix
$\bm{T} \in \mathbb{C}^{(M+1) \times (M+1)}$ is feasible for the second sub-problem if and only if
$\bm{T} = \overline{\bm{t}}(\bm{\theta})\,\overline{\bm{t}}(\bm{\theta})^H$ for some valid RIS
phase-shift vector $\bm{\theta} \in [0, 2\pi]^M$ making $(\bm{y}, \bm{r}, \bm{\theta})$ feasible
for the initial access problem. -/
theorem isP3Feasible_iff_exists_isP1Feasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ)
    {y : Fin N → ℝ} (hy : IsBinaryVec y) (hy_pos : 0 < ∑ n : Fin N, y n)
    {r : Fin Q → ℝ} (hr : IsBinaryVec r) (T : Matrix (P3Index M) (P3Index M) ℂ) :
    IsP3Feasible h_r G h_d b σ τ y r T ↔
      ∃ θ : Fin M → ℝ,
        T = p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ)) ∧
          IsP1Feasible h_r G h_d b σ τ y r θ := by
  constructor
  · intro hT
    rcases (isP3Feasible_iff ..).mp hT with ⟨hSDR, hrank⟩
    have ⟨_, hdiag, hpsd⟩ := (isP3SDRFeasible_iff ..).mp hSDR
    rcases exists_validPhaseShift_of_posSemidef_rank_eq_one_diag_one hpsd hrank hdiag with
      ⟨θ, hθ, rfl⟩
    exact ⟨θ, rfl,
      (isP3Feasible_p3RankOneMatrix_phaseConjVec_iff h_r G h_d b hσ τ hy hy_pos hr hθ).mp hT⟩
  · rintro ⟨θ, rfl, hfeas⟩
    have hθ : IsValidPhaseShift θ := ((isP1Feasible_iff ..).mp hfeas).2.1
    exact (isP3Feasible_p3RankOneMatrix_phaseConjVec_iff h_r G h_d b hσ τ hy hy_pos hr hθ).mpr
      hfeas

/-! ### Residual SNR Maximization and Equivalence of Feasible Sets of $\bm{T}$ -/

/-- Weighted residual SNR objective function $\sum_{q=1}^Q (1 - r_q) w_q \gamma_q$ for inactive
zones in the second sub-problem. -/
def p4Objective {Q : ℕ} (r w γ : Fin Q → ℝ) : ℝ :=
  ∑ q : Fin Q, (1 - r q) * w q * γ q

theorem p4Objective_def {Q : ℕ} (r w γ : Fin Q → ℝ) :
    p4Objective r w γ = ∑ q : Fin Q, (1 - r q) * w q * γ q := by rfl

/-- Semidefinite relaxation (SDR) feasibility predicate for the residual SNR maximization problem
(without the rank-one constraint):
- $\sum_{n=1}^N y_n \mathrm{Re}(\mathrm{tr}(\bm{Z}_{q,n}\bm{T})) \ge
  \tau \sigma^2 r_q \sum_{n=1}^N y_n + (1 - r_q)\gamma_q$ for all $q \in \{1, \dots, Q\}$,
- $[\bm{T}]_{i,i} = 1$ for all $i \in \{1, \dots, M + 1\}$,
- $\bm{T} \succeq \bm{0}$. -/
def IsP4SDRFeasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) (T : Matrix (P3Index M) (P3Index M) ℂ) (γ : Fin Q → ℝ) : Prop :=
  (∀ q : Fin Q,
      τ * σ ^ 2 * r q * (∑ n : Fin N, y n) + (1 - r q) * γ q ≤
        ∑ n : Fin N, y n * ((matrixZ (h_r q) G (h_d q) (b n) * T).trace).re) ∧
    (∀ i : P3Index M, T i i = 1) ∧ T.PosSemidef

theorem isP4SDRFeasible_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ) (y : Fin N → ℝ)
    (r : Fin Q → ℝ) (T : Matrix (P3Index M) (P3Index M) ℂ) (γ : Fin Q → ℝ) :
    IsP4SDRFeasible h_r G h_d b σ τ y r T γ ↔
      (∀ q : Fin Q,
          τ * σ ^ 2 * r q * (∑ n : Fin N, y n) + (1 - r q) * γ q ≤
            ∑ n : Fin N, y n * ((matrixZ (h_r q) G (h_d q) (b n) * T).trace).re) ∧
        (∀ i : P3Index M, T i i = 1) ∧ T.PosSemidef :=
  Iff.rfl

/-- Exact rank-one feasibility predicate for the residual SNR maximization problem:
$(\bm{T}, \bm{\gamma})$ satisfies the SDR constraints and $\mathrm{rank}(\bm{T}) = 1$. -/
def IsP4Feasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    (y : Fin N → ℝ) (r : Fin Q → ℝ) (T : Matrix (P3Index M) (P3Index M) ℂ) (γ : Fin Q → ℝ) : Prop :=
  IsP4SDRFeasible h_r G h_d b σ τ y r T γ ∧ T.rank = 1

theorem isP4Feasible_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ) (y : Fin N → ℝ)
    (r : Fin Q → ℝ) (T : Matrix (P3Index M) (P3Index M) ℂ) (γ : Fin Q → ℝ) :
    IsP4Feasible h_r G h_d b σ τ y r T γ ↔
      IsP4SDRFeasible h_r G h_d b σ τ y r T γ ∧ T.rank = 1 :=
  Iff.rfl

/-- Tight residual SNR assignment
$\gamma_q^\star(\bm{T}) = \sum_{n=1}^N y_n \mathrm{Re}(\mathrm{tr}(\bm{Z}_{q,n}\bm{T}))$ for a
given matrix $\bm{T}$. -/
noncomputable def optimalResidualSNR {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ)
    (y : Fin N → ℝ) (T : Matrix (P3Index M) (P3Index M) ℂ) (q : Fin Q) : ℝ :=
  ∑ n : Fin N, y n * ((matrixZ (h_r q) G (h_d q) (b n) * T).trace).re

theorem optimalResidualSNR_def {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ)
    (y : Fin N → ℝ) (T : Matrix (P3Index M) (P3Index M) ℂ) (q : Fin Q) :
    optimalResidualSNR h_r G h_d b y T q =
      ∑ n : Fin N, y n * ((matrixZ (h_r q) G (h_d q) (b n) * T).trace).re := by rfl

/-- For nonnegative beam weights $y_n \ge 0$ and $\bm{T} \succeq \bm{0}$, the residual SNR
$\gamma_q^\star(\bm{T})$ is nonnegative for every zone $q$. -/
theorem optimalResidualSNR_nonneg {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ)
    {y : Fin N → ℝ} (hy : ∀ n : Fin N, 0 ≤ y n)
    {T : Matrix (P3Index M) (P3Index M) ℂ} (hT : T.PosSemidef) (q : Fin Q) :
    0 ≤ optimalResidualSNR h_r G h_d b y T q := by
  rw [optimalResidualSNR_def]
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg (hy n) (trace_matrixZ_mul_posSemidef_nonneg (h_r q) G (h_d q) (b n) hT)

/-- Setting $\bm{\gamma} = \bm{0}$ embeds any SDR-feasible matrix $\bm{T}$ of the feasibility
problem into the SDR-feasible set of the residual SNR maximization problem. -/
theorem isP4SDRFeasible_zero_of_isP3SDRFeasible {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ}
    {y : Fin N → ℝ} {r : Fin Q → ℝ} {T : Matrix (P3Index M) (P3Index M) ℂ}
    (hT : IsP3SDRFeasible h_r G h_d b σ τ y r T) :
    IsP4SDRFeasible h_r G h_d b σ τ y r T 0 := by
  rcases hT with ⟨hsnr, hdiag, hpsd⟩
  exact ⟨fun q => by simpa using hsnr q, hdiag, hpsd⟩

/-- For binary zone indicators $\bm{r} \in \{0, 1\}^Q$, any SDR-feasible matrix $\bm{T}$ of the
feasibility problem is SDR-feasible for the residual SNR maximization problem together with the
tight residual SNR vector $\bm{\gamma}^\star(\bm{T})$. -/
theorem isP4SDRFeasible_optimalResidualSNR_of_isP3SDRFeasible {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ}
    {y : Fin N → ℝ} {r : Fin Q → ℝ} (hr : IsBinaryVec r) {T : Matrix (P3Index M) (P3Index M) ℂ}
    (hT : IsP3SDRFeasible h_r G h_d b σ τ y r T) :
    IsP4SDRFeasible h_r G h_d b σ τ y r T (optimalResidualSNR h_r G h_d b y T) := by
  rcases hT with ⟨hsnr, hdiag, hpsd⟩
  refine ⟨fun q => ?_, hdiag, hpsd⟩
  rcases (isBinaryVec_iff r).mp hr q with hr0 | hr1
  · simp [hr0, optimalResidualSNR_def]
  · simpa [hr1] using hsnr q

/-- For binary zone indicators $\bm{r} \in \{0, 1\}^Q$ and nonnegative beam weights $y_n \ge 0$,
projecting any SDR-feasible pair $(\bm{T}, \bm{\gamma})$ of the residual SNR maximization problem
onto $\bm{T}$ yields an SDR-feasible matrix of the feasibility problem. -/
theorem isP3SDRFeasible_of_isP4SDRFeasible {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ}
    {y : Fin N → ℝ} (hy : ∀ n : Fin N, 0 ≤ y n) {r : Fin Q → ℝ} (hr : IsBinaryVec r)
    {T : Matrix (P3Index M) (P3Index M) ℂ} {γ : Fin Q → ℝ}
    (hT : IsP4SDRFeasible h_r G h_d b σ τ y r T γ) :
    IsP3SDRFeasible h_r G h_d b σ τ y r T := by
  rcases hT with ⟨hsnr, hdiag, hpsd⟩
  refine ⟨fun q => ?_, hdiag, hpsd⟩
  rcases (isBinaryVec_iff r).mp hr q with hr0 | hr1
  · rw [hr0, mul_zero, zero_mul]
    exact optimalResidualSNR_nonneg h_r G h_d b hy hpsd q
  · simpa [hr1] using hsnr q

/-- Equivalence of the SDR-feasible sets of $\bm{T}$: under $\bm{r} \in \{0, 1\}^Q$ and
$y_n \ge 0$, there exists an auxiliary residual SNR vector $\bm{\gamma} \in \mathbb{R}^Q$ making
$(\bm{T}, \bm{\gamma})$ SDR-feasible for the residual SNR maximization problem if and only if
$\bm{T}$ is SDR-feasible for the feasibility problem. -/
theorem exists_isP4SDRFeasible_iff_isP3SDRFeasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    {y : Fin N → ℝ} (hy : ∀ n : Fin N, 0 ≤ y n) {r : Fin Q → ℝ} (hr : IsBinaryVec r)
    (T : Matrix (P3Index M) (P3Index M) ℂ) :
    (∃ γ : Fin Q → ℝ, IsP4SDRFeasible h_r G h_d b σ τ y r T γ) ↔
      IsP3SDRFeasible h_r G h_d b σ τ y r T :=
  ⟨fun ⟨_, hγ⟩ => isP3SDRFeasible_of_isP4SDRFeasible hy hr hγ,
    fun hT => ⟨optimalResidualSNR h_r G h_d b y T,
      isP4SDRFeasible_optimalResidualSNR_of_isP3SDRFeasible hr hT⟩⟩

/-- Equivalence of the rank-one feasible sets of $\bm{T}$ with nonnegative residual SNR variables
$\gamma_q \ge 0$: under $\bm{r} \in \{0, 1\}^Q$ and $y_n \ge 0$, there exists $\bm{\gamma} \ge 0$
such that $(\bm{T}, \bm{\gamma})$ is feasible for the residual SNR maximization problem if and only
if $\bm{T}$ is feasible for the feasibility problem. -/
theorem exists_nonneg_isP4Feasible_iff_isP3Feasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    {y : Fin N → ℝ} (hy : ∀ n : Fin N, 0 ≤ y n) {r : Fin Q → ℝ} (hr : IsBinaryVec r)
    (T : Matrix (P3Index M) (P3Index M) ℂ) :
    (∃ γ : Fin Q → ℝ, (∀ q : Fin Q, 0 ≤ γ q) ∧ IsP4Feasible h_r G h_d b σ τ y r T γ) ↔
      IsP3Feasible h_r G h_d b σ τ y r T :=
  ⟨fun ⟨_, _, hγ, hrank⟩ => ⟨isP3SDRFeasible_of_isP4SDRFeasible hy hr hγ, hrank⟩,
    fun ⟨hT, hrank⟩ => ⟨optimalResidualSNR h_r G h_d b y T,
      optimalResidualSNR_nonneg h_r G h_d b hy hT.2.2,
      ⟨isP4SDRFeasible_optimalResidualSNR_of_isP3SDRFeasible hr hT, hrank⟩⟩⟩

/-- Equivalence of the rank-one feasible sets of $\bm{T}$: both problems have the exact same
feasible set of phase-shift matrices $\bm{T}$ under $\bm{r} \in \{0, 1\}^Q$ and $y_n \ge 0$. -/
theorem exists_isP4Feasible_iff_isP3Feasible {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ)
    {y : Fin N → ℝ} (hy : ∀ n : Fin N, 0 ≤ y n) {r : Fin Q → ℝ} (hr : IsBinaryVec r)
    (T : Matrix (P3Index M) (P3Index M) ℂ) :
    (∃ γ : Fin Q → ℝ, IsP4Feasible h_r G h_d b σ τ y r T γ) ↔
      IsP3Feasible h_r G h_d b σ τ y r T :=
  ⟨fun ⟨_, hγ, hrank⟩ => ⟨isP3SDRFeasible_of_isP4SDRFeasible hy hr hγ, hrank⟩,
    fun ⟨hT, hrank⟩ => ⟨optimalResidualSNR h_r G h_d b y T,
      isP4SDRFeasible_optimalResidualSNR_of_isP3SDRFeasible hr hT, hrank⟩⟩

/-- For any fixed matrix $\bm{T}$ and any vector $\bm{\gamma}$ such that $(\bm{T}, \bm{\gamma})$ is
SDR-feasible for the residual SNR maximization problem, the tight residual SNR vector
$\bm{\gamma}^\star(\bm{T})$ is also SDR-feasible and achieves at least as large an objective value
$\sum_{q=1}^Q (1 - r_q) w_q \gamma_q$ whenever $\bm{r} \in \{0, 1\}^Q$ and $w_q \ge 0$. -/
theorem p4Objective_le_optimalResidualSNR {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ}
    {y : Fin N → ℝ} {r : Fin Q → ℝ} (hr : IsBinaryVec r) {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q)
    {T : Matrix (P3Index M) (P3Index M) ℂ} {γ : Fin Q → ℝ}
    (hfeas : IsP4SDRFeasible h_r G h_d b σ τ y r T γ) :
    p4Objective r w γ ≤ p4Objective r w (optimalResidualSNR h_r G h_d b y T) ∧
      IsP4SDRFeasible h_r G h_d b σ τ y r T (optimalResidualSNR h_r G h_d b y T) := by
  rcases hfeas with ⟨hsnr, hdiag, hpsd⟩
  refine ⟨?_, fun q => ?_, hdiag, hpsd⟩
  · rw [p4Objective_def, p4Objective_def]
    refine Finset.sum_le_sum fun q _ => ?_
    rcases (isBinaryVec_iff r).mp hr q with hr0 | hr1
    · have hq := hsnr q
      rw [hr0] at hq ⊢
      simp only [sub_zero, one_mul, mul_zero, zero_mul, zero_add] at hq ⊢
      exact mul_le_mul_of_nonneg_left hq (hw q)
    · simp [hr1]
  · rcases (isBinaryVec_iff r).mp hr q with hr0 | hr1
    · simp [hr0, optimalResidualSNR_def]
    · simpa [hr1] using hsnr q

/-! ### Eigenvalue Decomposition for Gaussian Randomization (Algorithm 2) -/

/-- Eigenvalue decomposition and square-root covariance factorization for Algorithm 2: any positive
semidefinite matrix $\bm{T} \in \mathbb{C}^{(M+1) \times (M+1)}$ decomposes as
$\bm{T} = \bm{U}\bm{\Sigma}\bm{U}^H$ with $\bm{U}$ unitary ($\bm{U}\bm{U}^H = \bm{I}$ and
$\bm{U}^H\bm{U} = \bm{I}$) and $\bm{\Sigma} = \mathrm{diag}(\sigma_1, \dots, \sigma_{M+1})$ having
nonnegative real eigenvalues $\sigma_i \ge 0$, so that the covariance square root
$\bm{U}\bm{\Sigma}^{1/2}$ satisfies
$(\bm{U}\bm{\Sigma}^{1/2})(\bm{U}\bm{\Sigma}^{1/2})^H = \bm{T}$. -/
theorem exists_evd_and_sqrt_of_posSemidef {M : ℕ}
    {T : Matrix (P3Index M) (P3Index M) ℂ} (hT : T.PosSemidef) :
    ∃ (U : Matrix (P3Index M) (P3Index M) ℂ) (σ : P3Index M → ℝ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ i : P3Index M, 0 ≤ σ i) ∧
        T = U * Matrix.diagonal (fun i => (σ i : ℂ)) * Uᴴ ∧
        (U * Matrix.diagonal (fun i => (Real.sqrt (σ i) : ℂ))) *
          (U * Matrix.diagonal (fun i => (Real.sqrt (σ i) : ℂ)))ᴴ = T := by
  have hH : T.IsHermitian := hT.isHermitian
  let U : Matrix (P3Index M) (P3Index M) ℂ := hH.eigenvectorUnitary
  let σ : P3Index M → ℝ := hH.eigenvalues
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hσ : ∀ i : P3Index M, 0 ≤ σ i := hT.eigenvalues_nonneg
  have hspec : T = U * Matrix.diagonal (fun i => (σ i : ℂ)) * Uᴴ := by
    simpa [U, σ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hsqrt :
      (U * Matrix.diagonal (fun i => (Real.sqrt (σ i) : ℂ))) *
        (U * Matrix.diagonal (fun i => (Real.sqrt (σ i) : ℂ)))ᴴ = T := by
    set S : Matrix (P3Index M) (P3Index M) ℂ := Matrix.diagonal (fun i => (Real.sqrt (σ i) : ℂ))
    have hSH : Sᴴ = S := by
      simp [S, Matrix.diagonal_conjTranspose]
    have hSS : S * S = Matrix.diagonal (fun i => (σ i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact_mod_cast Real.mul_self_sqrt (hσ i)
    calc
      (U * S) * (U * S)ᴴ = U * S * (Sᴴ * Uᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = U * (S * S) * Uᴴ := by rw [hSH]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (σ i : ℂ)) * Uᴴ := by rw [hSS]
      _ = T := hspec.symm
  exact ⟨U, σ, hU1, hU2, hσ, hspec, hsqrt⟩

end Papers.arxiv_2301_09096
