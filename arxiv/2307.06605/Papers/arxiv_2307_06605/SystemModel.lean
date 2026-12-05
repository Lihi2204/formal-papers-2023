module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Wen Chen, Qingqing Wu,
   Zhendong Li, Xusheng Zhu, Jinhong Yuan, "Intelligent Omni Surfaces assisted Integrated Multi
   Target Sensing and Multi User MIMO Communications", arXiv:2307.06605 (v1),
   https://arxiv.org/abs/2307.06605v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_06605/README.md.
-/

public import Papers.arxiv_2307_06605.Defs
import all Papers.arxiv_2307_06605.Defs
public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.Channel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Sqrt

/-!
# System Model and Problem Formulation for IOS-Assisted ISAC Networks

Formalization of Section II ("System Model And Problem Formulation", `bare_jrnl.tex:518-646`) of
Zhang et al., *Intelligent Omni Surfaces assisted Integrated Multi Target Sensing and Multi User
MIMO Communications* (`arXiv:2307.06605v1`), building on `Papers.arxiv_2307_06605.Defs` under
standard Lean axioms.
-/

public section

namespace Matrix

open scoped ComplexOrder MatrixOrder

private lemma posDef_det_eq_ofReal_prod_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A.det = (RCLike.ofReal (∏ i, hA.isHermitian.eigenvalues i) : 𝕜) := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  push_cast
  rfl

theorem PosDef.re_det_pos {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    0 < RCLike.re A.det := by
  rw [posDef_det_eq_ofReal_prod_eigenvalues hA, RCLike.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

private lemma posDef_det_eq_ofReal_re {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A.det = (RCLike.ofReal (RCLike.re A.det) : 𝕜) := by
  rw [posDef_det_eq_ofReal_prod_eigenvalues hA, RCLike.ofReal_re]

theorem PosDef.re_det_mul_inv_eq_div {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    RCLike.re (A * B⁻¹).det = RCLike.re A.det / RCLike.re B.det := by
  conv_lhs =>
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      posDef_det_eq_ofReal_re hA, posDef_det_eq_ofReal_re hB, ← div_eq_mul_inv,
      ← RCLike.ofReal_div, RCLike.ofReal_re]

/-- Bregman log-determinant divergence `D_ld(A ‖ B) = Re tr(A B⁻¹) - log Re det(A B⁻¹) - n`. -/
@[expose] noncomputable def logDetDiv {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] (A B : Matrix n n 𝕜) : ℝ :=
  RCLike.re (A * B⁻¹).trace - Real.log (RCLike.re (A * B⁻¹).det) - (Fintype.card n : ℝ)

theorem PosDef.logDetDiv_eq_sub_log_det {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    logDetDiv A B = RCLike.re (A * B⁻¹).trace - Real.log (RCLike.re A.det) +
      Real.log (RCLike.re B.det) - (Fintype.card n : ℝ) := by
  unfold logDetDiv
  rw [hA.re_det_mul_inv_eq_div hB, Real.log_div hA.re_det_pos.ne' hB.re_det_pos.ne']
  ring

theorem PosDef.logDetDiv_eq_bregman_inner {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    logDetDiv A B = (-Real.log (RCLike.re A.det)) - (-Real.log (RCLike.re B.det)) -
      RCLike.re ((-B⁻¹)ᴴ * (A - B)).trace := by
  rw [hA.logDetDiv_eq_sub_log_det hB]
  have hinv : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)
  have hmul : (-B⁻¹)ᴴ * (A - B) = -(B⁻¹ * A) + 1 := by
    rw [Matrix.conjTranspose_neg, hB.inv.isHermitian.eq, Matrix.neg_mul, Matrix.mul_sub,
      hinv, neg_sub, sub_eq_add_neg, add_comm]
  have hcard : RCLike.re (Fintype.card n : 𝕜) = (Fintype.card n : ℝ) := by
    rw [← RCLike.ofReal_natCast, RCLike.ofReal_re]
  rw [hmul, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_one, Matrix.trace_mul_comm B⁻¹ A,
    map_add, map_neg, hcard]
  ring

theorem PosDef.logDetDiv_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ logDetDiv A B := by
  set S : Matrix n n 𝕜 := CFC.sqrt B⁻¹
  set C : Matrix n n 𝕜 := S * A * S
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B⁻¹)).isHermitian
  have hS_sq : S * S = B⁻¹ := CFC.sqrt_mul_sqrt_self B⁻¹ hB.inv.posSemidef.nonneg
  have hS_unit : IsUnit S.det := hB.inv.isUnit_det_sqrt
  have hS_inj : Function.Injective S.mulVec := by
    intro x y hxy
    have hmul := congrArg (S⁻¹ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hS_unit] using hmul
  have hC : C.PosDef := by
    have h := hA.conjTranspose_mul_mul_same hS_inj
    simpa only [C, hS_herm.eq] using h
  have htr : C.trace = (A * B⁻¹).trace := hB.inv.posSemidef.trace_sqrt_mul_mul_sqrt A
  have hdet : C.det = (A * B⁻¹).det := by
    calc
      C.det = S.det * A.det * S.det := by simp [C, Matrix.det_mul]
      _ = A.det * (S * S).det := by rw [Matrix.det_mul]; ring
      _ = (A * B⁻¹).det := by rw [hS_sq, Matrix.det_mul]
  have htr_eq : RCLike.re (A * B⁻¹).trace = ∑ i, hC.isHermitian.eigenvalues i := by
    rw [← htr, hC.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp [RCLike.ofReal_re]
  have hdet_eq : RCLike.re (A * B⁻¹).det = ∏ i, hC.isHermitian.eigenvalues i := by
    rw [← hdet, posDef_det_eq_ofReal_prod_eigenvalues hC, RCLike.ofReal_re]
  have hlog_eq : Real.log (RCLike.re (A * B⁻¹).det) =
      ∑ i, Real.log (hC.isHermitian.eigenvalues i) := by
    rw [hdet_eq, Real.log_prod fun i _ ↦ (hC.eigenvalues_pos i).ne']
  unfold logDetDiv
  rw [htr_eq, hlog_eq, show (Fintype.card n : ℝ) = ∑ _i : n, (1 : ℝ) by simp]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  linarith [Real.log_le_sub_one_of_pos (hC.eigenvalues_pos i)]

end Matrix

namespace Papers.arxiv_2307_06605

/-! ### 1. Step Function Equation Lemma -/

theorem deltaStep_def (x : ℤ) : deltaStep x = if 0 < x then 1 else 0 := by rfl

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib
open scoped ComplexOrder Matrix

/-! ### 2. IOS Amplitude/Phase Allocations and Protocol Models -/

theorem ESFeasible_def {N : ℕ} (ios : IosAllocation N) :
    ESFeasible ios = (∀ n : Fin N,
      0 ≤ ios.alphaR n ∧ ios.alphaR n ≤ 1 ∧ 0 ≤ ios.alphaT n ∧ ios.alphaT n ≤ 1 ∧
      ios.alphaR n + ios.alphaT n = 1 ∧ 0 ≤ ios.betaR n ∧ ios.betaR n < 2 * Real.pi ∧
      0 ≤ ios.betaT n ∧ ios.betaT n < 2 * Real.pi) := by rfl
@[simp, grind =] theorem ESFeasible_iff {N : ℕ} (ios : IosAllocation N) :
    ESFeasible ios ↔ ∀ n : Fin N,
      0 ≤ ios.alphaR n ∧ ios.alphaR n ≤ 1 ∧ 0 ≤ ios.alphaT n ∧ ios.alphaT n ≤ 1 ∧
      ios.alphaR n + ios.alphaT n = 1 ∧ 0 ≤ ios.betaR n ∧ ios.betaR n < 2 * Real.pi ∧
      0 ≤ ios.betaT n ∧ ios.betaT n < 2 * Real.pi := by rfl
theorem ESFeasible.alphaR_nonneg {N : ℕ} {ios : IosAllocation N} (h : ESFeasible ios)
    (n : Fin N) : 0 ≤ ios.alphaR n := ((ESFeasible_iff ios).mp h n).1
theorem ESFeasible.alphaR_le_one {N : ℕ} {ios : IosAllocation N} (h : ESFeasible ios)
    (n : Fin N) : ios.alphaR n ≤ 1 := ((ESFeasible_iff ios).mp h n).2.1
theorem ESFeasible.alphaT_nonneg {N : ℕ} {ios : IosAllocation N} (h : ESFeasible ios)
    (n : Fin N) : 0 ≤ ios.alphaT n := ((ESFeasible_iff ios).mp h n).2.2.1
theorem ESFeasible.alphaT_le_one {N : ℕ} {ios : IosAllocation N} (h : ESFeasible ios)
    (n : Fin N) : ios.alphaT n ≤ 1 := ((ESFeasible_iff ios).mp h n).2.2.2.1
theorem ESFeasible.alphaR_add_alphaT {N : ℕ} {ios : IosAllocation N} (h : ESFeasible ios)
    (n : Fin N) : ios.alphaR n + ios.alphaT n = 1 := ((ESFeasible_iff ios).mp h n).2.2.2.2.1
theorem ESFeasible.betaR_nonneg {N : ℕ} {ios : IosAllocation N} (h : ESFeasible ios)
    (n : Fin N) : 0 ≤ ios.betaR n := ((ESFeasible_iff ios).mp h n).2.2.2.2.2.1
theorem ESFeasible.betaR_lt {N : ℕ} {ios : IosAllocation N} (h : ESFeasible ios)
    (n : Fin N) : ios.betaR n < 2 * Real.pi := ((ESFeasible_iff ios).mp h n).2.2.2.2.2.2.1
theorem ESFeasible.betaT_nonneg {N : ℕ} {ios : IosAllocation N} (h : ESFeasible ios)
    (n : Fin N) : 0 ≤ ios.betaT n := ((ESFeasible_iff ios).mp h n).2.2.2.2.2.2.2.1
theorem ESFeasible.betaT_lt {N : ℕ} {ios : IosAllocation N} (h : ESFeasible ios)
    (n : Fin N) : ios.betaT n < 2 * Real.pi := ((ESFeasible_iff ios).mp h n).2.2.2.2.2.2.2.2

theorem MSFeasible_def {N : ℕ} (ios : IosAllocation N) :
    MSFeasible ios = (ESFeasible ios ∧ ∀ n : Fin N,
      (ios.alphaR n = 0 ∨ ios.alphaR n = 1) ∧ (ios.alphaT n = 0 ∨ ios.alphaT n = 1)) := by rfl
@[simp, grind =] theorem MSFeasible_iff {N : ℕ} (ios : IosAllocation N) :
    MSFeasible ios ↔ ESFeasible ios ∧ ∀ n : Fin N,
      (ios.alphaR n = 0 ∨ ios.alphaR n = 1) ∧ (ios.alphaT n = 0 ∨ ios.alphaT n = 1) := by rfl
/-- Equivalence between the binary MS constraint and `α^2 - α = 0` (Eq. 867). -/
theorem MSFeasible_iff_sq_sub_self {N : ℕ} (ios : IosAllocation N) :
    MSFeasible ios ↔ ESFeasible ios ∧ ∀ n : Fin N,
      ios.alphaR n ^ 2 - ios.alphaR n = 0 ∧ ios.alphaT n ^ 2 - ios.alphaT n = 0 := by
  simp only [MSFeasible_iff, and_congr_right_iff]
  refine fun _ ↦ forall_congr' fun n ↦ ?_
  have hbin (a : ℝ) : (a = 0 ∨ a = 1) ↔ a ^ 2 - a = 0 := by
    rw [show a ^ 2 - a = a * (a - 1) by ring, mul_eq_zero, sub_eq_zero]
  rw [hbin, hbin]

/-- Reflective complex coefficient vector `θ_R` of an IOS allocation. -/
def thetaR {N : ℕ} (ios : IosAllocation N) : Fin N → ℂ :=
  fun n ↦ (Real.sqrt (ios.alphaR n) : ℂ) * Complex.exp (Complex.I * (ios.betaR n : ℂ))
theorem thetaR_def {N : ℕ} (ios : IosAllocation N) : thetaR ios = fun n ↦
    (Real.sqrt (ios.alphaR n) : ℂ) * Complex.exp (Complex.I * (ios.betaR n : ℂ)) := by rfl
@[simp, grind =] theorem thetaR_apply {N : ℕ} (ios : IosAllocation N) (n : Fin N) : thetaR ios n =
    (Real.sqrt (ios.alphaR n) : ℂ) * Complex.exp (Complex.I * (ios.betaR n : ℂ)) := by rfl

/-- Transmissive complex coefficient vector `θ_T` of an IOS allocation. -/
def thetaT {N : ℕ} (ios : IosAllocation N) : Fin N → ℂ :=
  fun n ↦ (Real.sqrt (ios.alphaT n) : ℂ) * Complex.exp (Complex.I * (ios.betaT n : ℂ))
theorem thetaT_def {N : ℕ} (ios : IosAllocation N) : thetaT ios = fun n ↦
    (Real.sqrt (ios.alphaT n) : ℂ) * Complex.exp (Complex.I * (ios.betaT n : ℂ)) := by rfl
@[simp, grind =] theorem thetaT_apply {N : ℕ} (ios : IosAllocation N) (n : Fin N) : thetaT ios n =
    (Real.sqrt (ios.alphaT n) : ℂ) * Complex.exp (Complex.I * (ios.betaT n : ℂ)) := by rfl

/-- Reflective diagonal IOS phase-shift matrix `Θ_R = diag(θ_R)`. -/
def ThetaR {N : ℕ} (ios : IosAllocation N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (thetaR ios)
theorem ThetaR_def {N : ℕ} (ios : IosAllocation N) :
    ThetaR ios = Matrix.diagonal (thetaR ios) := by rfl
@[simp, grind =] theorem ThetaR_apply {N : ℕ} (ios : IosAllocation N) (i j : Fin N) :
    ThetaR ios i j = if i = j then thetaR ios i else 0 := by rw [ThetaR_def, Matrix.diagonal_apply]

/-- Transmissive diagonal IOS phase-shift matrix `Θ_T = diag(θ_T)`. -/
def ThetaT {N : ℕ} (ios : IosAllocation N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (thetaT ios)
theorem ThetaT_def {N : ℕ} (ios : IosAllocation N) :
    ThetaT ios = Matrix.diagonal (thetaT ios) := by rfl
@[simp, grind =] theorem ThetaT_apply {N : ℕ} (ios : IosAllocation N) (i j : Fin N) :
    ThetaT ios i j = if i = j then thetaT ios i else 0 := by rw [ThetaT_def, Matrix.diagonal_apply]

/-- Sector-indexed IOS response matrix `Θ_{S(·)}`. -/
def iosMatrix {N : ℕ} (ios : IosAllocation N) : AreaSide → Matrix (Fin N) (Fin N) ℂ
  | .reflective => ThetaR ios
  | .transmissive => ThetaT ios
theorem iosMatrix_def {N : ℕ} (ios : IosAllocation N) (s : AreaSide) : iosMatrix ios s =
    match s with | .reflective => ThetaR ios | .transmissive => ThetaT ios := by rfl
@[simp, grind =] theorem iosMatrix_reflective {N : ℕ} (ios : IosAllocation N) :
    iosMatrix ios .reflective = ThetaR ios := by rfl
@[simp, grind =] theorem iosMatrix_transmissive {N : ℕ} (ios : IosAllocation N) :
    iosMatrix ios .transmissive = ThetaT ios := by rfl

private lemma norm_exp_I_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp
private lemma normSq_sqrt_mul_exp {a b : ℝ} (ha : 0 ≤ a) :
    ‖(Real.sqrt a : ℂ) * Complex.exp (Complex.I * (b : ℂ))‖ ^ 2 = a := by
  rw [norm_mul, norm_exp_I_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ha]

/-- Squared modulus of the reflective IOS entry equals `α_{n,R}` when `0 ≤ α_{n,R}`. -/
theorem normSq_thetaR {N : ℕ} (ios : IosAllocation N) {n : Fin N} (h : 0 ≤ ios.alphaR n) :
    ‖thetaR ios n‖ ^ 2 = ios.alphaR n := normSq_sqrt_mul_exp h
/-- Squared modulus of the transmissive IOS entry equals `α_{n,T}` when `0 ≤ α_{n,T}`. -/
theorem normSq_thetaT {N : ℕ} (ios : IosAllocation N) {n : Fin N} (h : 0 ≤ ios.alphaT n) :
    ‖thetaT ios n‖ ^ 2 = ios.alphaT n := normSq_sqrt_mul_exp h
/-- Energy conservation across each ES-feasible IOS element: `‖θ_{R,n}‖^2 + ‖θ_{T,n}‖^2 = 1`. -/
theorem normSq_thetaR_add_thetaT {N : ℕ} {ios : IosAllocation N} (h : ESFeasible ios)
    (n : Fin N) : ‖thetaR ios n‖ ^ 2 + ‖thetaT ios n‖ ^ 2 = 1 := by
  rw [normSq_thetaR ios (h.alphaR_nonneg n), normSq_thetaT ios (h.alphaT_nonneg n),
    h.alphaR_add_alphaT n]

theorem TSFeasible_def {N : ℕ} (ts : TimeSwitchSchedule N) :
    TSFeasible ts = (0 ≤ ts.lambdaR ∧ ts.lambdaR ≤ 1 ∧ 0 ≤ ts.lambdaT ∧ ts.lambdaT ≤ 1 ∧
      ts.lambdaR + ts.lambdaT = 1 ∧ ∀ n : Fin N, 0 ≤ ts.betaR n ∧
        ts.betaR n < 2 * Real.pi ∧ 0 ≤ ts.betaT n ∧ ts.betaT n < 2 * Real.pi) := by rfl
@[simp, grind =] theorem TSFeasible_iff {N : ℕ} (ts : TimeSwitchSchedule N) :
    TSFeasible ts ↔ 0 ≤ ts.lambdaR ∧ ts.lambdaR ≤ 1 ∧ 0 ≤ ts.lambdaT ∧ ts.lambdaT ≤ 1 ∧
      ts.lambdaR + ts.lambdaT = 1 ∧ ∀ n : Fin N, 0 ≤ ts.betaR n ∧
        ts.betaR n < 2 * Real.pi ∧ 0 ≤ ts.betaT n ∧ ts.betaT n < 2 * Real.pi := by rfl

/-- Reflective unit-modulus diagonal IOS matrix in the TS protocol. -/
def tsThetaR {N : ℕ} (ts : TimeSwitchSchedule N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (ts.betaR n : ℂ))
theorem tsThetaR_def {N : ℕ} (ts : TimeSwitchSchedule N) : tsThetaR ts =
    Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (ts.betaR n : ℂ)) := by rfl
@[simp, grind =] theorem tsThetaR_apply {N : ℕ} (ts : TimeSwitchSchedule N) (i j : Fin N) :
    tsThetaR ts i j = if i = j then Complex.exp (Complex.I * (ts.betaR i : ℂ)) else 0 := by
  rw [tsThetaR_def, Matrix.diagonal_apply]

/-- Transmissive unit-modulus diagonal IOS matrix in the TS protocol. -/
def tsThetaT {N : ℕ} (ts : TimeSwitchSchedule N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (ts.betaT n : ℂ))
theorem tsThetaT_def {N : ℕ} (ts : TimeSwitchSchedule N) : tsThetaT ts =
    Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (ts.betaT n : ℂ)) := by rfl
@[simp, grind =] theorem tsThetaT_apply {N : ℕ} (ts : TimeSwitchSchedule N) (i j : Fin N) :
    tsThetaT ts i j = if i = j then Complex.exp (Complex.I * (ts.betaT i : ℂ)) else 0 := by
  rw [tsThetaT_def, Matrix.diagonal_apply]

private lemma conjTranspose_diagonal_exp_mul_self {N : ℕ} (β : Fin N → ℝ) :
    (Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (β n : ℂ)))ᴴ *
      (Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (β n : ℂ))) = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext n
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]

/-- The TS reflective phase-shift matrix is unitary: `(tsThetaR ts)ᴴ * tsThetaR ts = 1`. -/
theorem tsThetaR_conjTranspose_mul_self {N : ℕ} (ts : TimeSwitchSchedule N) :
    (tsThetaR ts)ᴴ * tsThetaR ts = 1 := by
  rw [tsThetaR_def]; exact conjTranspose_diagonal_exp_mul_self ts.betaR
/-- The TS transmissive phase-shift matrix is unitary: `(tsThetaT ts)ᴴ * tsThetaT ts = 1`. -/
theorem tsThetaT_conjTranspose_mul_self {N : ℕ} (ts : TimeSwitchSchedule N) :
    (tsThetaT ts)ᴴ * tsThetaT ts = 1 := by
  rw [tsThetaT_def]; exact conjTranspose_diagonal_exp_mul_self ts.betaT

/-! ### 3. Steering Vectors and Rician Channel Model -/

theorem steeringVec_def (theta : ℝ) (M : ℕ) : steeringVec theta M =
    fun m : Fin M ↦ Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * theta : ℝ)) := by
  funext m; exact steeringVec_apply theta M m
theorem steeringVec_eq_steeringVector (theta : ℝ) (M : ℕ) :
    steeringVec theta M = InformationTheory.steeringVector (-2 * theta) M := by rfl
theorem norm_steeringVec_apply (theta : ℝ) (M : ℕ) (m : Fin M) :
    ‖steeringVec theta M m‖ = 1 := InformationTheory.norm_steeringVector (-2 * theta) M m
theorem upaSteerVec_def (phiH phiV : ℝ) (Nx Nz : ℕ) : upaSteerVec phiH phiV Nx Nz =
    fun idx ↦ let p := finProdFinEquiv.symm idx
      steeringVec phiH Nx p.1 * steeringVec phiV Nz p.2 := by rfl
theorem norm_upaSteerVec_apply (phiH phiV : ℝ) (Nx Nz : ℕ) (idx : Fin (Nx * Nz)) :
    ‖upaSteerVec phiH phiV Nx Nz idx‖ = 1 := by
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective idx
  rw [upaSteerVec_finProdFinEquiv, norm_mul, norm_steeringVec_apply, norm_steeringVec_apply,
    mul_one]
theorem ricianChannel_def {m n : ℕ} (beta d d0 alpha kappa : ℝ)
    (hLos hNLos : Matrix (Fin m) (Fin n) ℂ) : ricianChannel beta d d0 alpha kappa hLos hNLos =
    ((Real.sqrt (beta * (d / d0) ^ (-alpha)) : ℝ) : ℂ) •
      (((Real.sqrt (kappa / (kappa + 1)) : ℝ) : ℂ) • hLos +
       ((Real.sqrt (1 / (kappa + 1)) : ℝ) : ℂ) • hNLos) := by rfl
theorem targetRespMatrix_def (phiRO phiH phiV : ℝ) (Nr Nx Nz : ℕ) :
    targetRespMatrix phiRO phiH phiV Nr Nx Nz =
      Matrix.vecMulVec (steeringVec phiRO Nr) (upaSteerVec phiH phiV Nx Nz) := by rfl

/-! ### 4. Network Parameters, Sectors, and Beamformers -/

theorem IsacNetwork.numIos_pos (net : IsacNetwork) : 0 < net.numIos :=
  Nat.mul_pos net.iosHoriz_pos net.iosVert_pos
theorem IsacNetwork.numUsers_pos (net : IsacNetwork) : 0 < net.numUsers := net.users_pos
theorem IsacNetwork.numTargets_pos (net : IsacNetwork) : 0 < net.numTargets := net.targets_pos
theorem IsacNetwork.rxUsers_pos (net : IsacNetwork) (k : Fin net.numUsers) :
    0 < net.rxUsers k := lt_of_lt_of_le (net.streams_pos k) (net.streams_le_rx k)
theorem IsacNetwork.userSide_def (net : IsacNetwork) (k : Fin net.numUsers) :
    net.userSide k = if (k : ℕ) < net.usersRefl then .reflective else .transmissive := by rfl
theorem IsacNetwork.targetSide_def (net : IsacNetwork) (i : Fin net.numTargets) :
    net.targetSide i = if (i : ℕ) < net.targetsRefl then .reflective else .transmissive := by rfl
theorem IsacNetwork.sameSectorTargets_def (net : IsacNetwork) (i : Fin net.numTargets) :
    net.sameSectorTargets i =
      Finset.univ.filter fun o ↦ o ≠ i ∧ net.targetSide o = net.targetSide i := by rfl

/-- Equivalence between `o ∈ net.sameSectorTargets i` and the 1-based `deltaStep` summation range
in Eqs. (611) and (625). -/
theorem IsacNetwork.sameSectorTargets_eq_deltaStep (net : IsacNetwork) (i : Fin net.numTargets) :
    net.sameSectorTargets i = Finset.univ.filter fun o : Fin net.numTargets ↦ o ≠ i ∧
      1 + deltaStep ((i : ℤ) + 1 - net.targetsRefl) * net.targetsRefl ≤ (o : ℕ) + 1 ∧
      (o : ℕ) + 1 ≤ net.targetsRefl +
        deltaStep ((i : ℤ) + 1 - net.targetsRefl) * net.targetsTrans := by
  ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    IsacNetwork.mem_sameSectorTargets, IsacNetwork.targetSide_def]
  have ho_lt := o.isLt
  by_cases hi : (i : ℕ) < net.targetsRefl
  · rw [deltaStep_nonpos (by omega)]; by_cases ho : (o : ℕ) < net.targetsRefl <;> simp [hi, ho]
  · rw [deltaStep_pos (by omega)]
    by_cases ho : (o : ℕ) < net.targetsRefl <;> simp [hi, ho] <;> omega

theorem SdrTxBeamformer.totalCov_def {net : IsacNetwork} (W : SdrTxBeamformer net) : W.totalCov =
    (∑ k : Fin net.numUsers, W.commCov k) + ∑ t : Fin net.numTx, W.sensingCov t := by rfl
/-- Total BS transmit covariance matrix is positive semidefinite. -/
theorem SdrTxBeamformer.totalCov_posSemidef {net : IsacNetwork} (W : SdrTxBeamformer net) :
    W.totalCov.PosSemidef :=
  W.totalCov_def ▸ ((Matrix.PosSemidef.addSubmonoid (Fin net.numTx) ℂ).sum_mem
    fun k _ ↦ W.commCov_psd k).add
    ((Matrix.PosSemidef.addSubmonoid (Fin net.numTx) ℂ).sum_mem fun t _ ↦ W.sensingCov_psd t)

/-- Matrix trace expression for the total BS transmit power of `W`. -/
def txPowerMat {net : IsacNetwork} (W : TxBeamformer net) : ℝ :=
  Complex.re W.toSdr.totalCov.trace
theorem txPowerMat_def {net : IsacNetwork} (W : TxBeamformer net) :
    txPowerMat W = Complex.re W.toSdr.totalCov.trace := by rfl

/-! ### 5. Random Signal Ensemble and Transmit Power Identity -/

section SignalExpectation

variable {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
  [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma integrable_mul_conj_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (i j : ι) : Integrable (fun z : ι → ℂ ↦ z i * star (z j))
      (TauCeti.Probability.properComplexGaussianMeasure 0 C) := by
  simpa only [Pi.zero_apply, sub_zero] using
    TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 C i j

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma integral_mul_conj_of_hasLaw_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Ω → ι → ℂ} {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 C) volume) (i j : ι) :
    ∫ ω, X ω i * star (X ω j) = C i j := by
  have hmap := integral_map hX.aemeasurable
    (hX.map_eq ▸ (integrable_mul_conj_std C i j).aestronglyMeasurable)
  rw [← hmap, hX.map_eq]
  simpa only [Pi.zero_apply, sub_zero] using
    TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j

/-- Pairwise coordinate products of user data vectors are integrable across all user pairs. -/
theorem SignalEnsemble.integrable_dataVec_mul_conj (k k' : Fin net.numUsers)
    (d : Fin (net.streams k)) (d' : Fin (net.streams k')) :
    Integrable (fun ω ↦ sig.dataVec k ω d * star (sig.dataVec k' ω d')) volume := by
  by_cases hkk : k = k'
  · subst hkk; exact (sig.dataVec_law k).integrable_comp (integrable_mul_conj_std 1 d d')
  · exact sig.dataVec_cross_integrable hkk d d'

/-- Second-moment identity for communication data: `E[d_{k,d} d_{k',d'}^*] = δ_{k,k'} δ_{d,d'}`. -/
theorem SignalEnsemble.integral_dataVec_mul_conj (k k' : Fin net.numUsers)
    (d : Fin (net.streams k)) (d' : Fin (net.streams k')) :
    ∫ ω, sig.dataVec k ω d * star (sig.dataVec k' ω d') =
      if k = k' ∧ (d : ℕ) = (d' : ℕ) then 1 else 0 := by
  by_cases hkk : k = k'
  · subst hkk
    rw [integral_mul_conj_of_hasLaw_gaussian Matrix.PosSemidef.one (sig.dataVec_law k) d d']
    simp [Matrix.one_apply, Fin.ext_iff]
  · simp only [hkk, false_and, ↓reduceIte]; exact sig.dataVec_cross_cov hkk d d'

/-- Pairwise coordinate products of user `k`'s noise vector are integrable. -/
theorem SignalEnsemble.integrable_commNoise_mul_conj (k : Fin net.numUsers)
    (m m' : Fin (net.rxUsers k)) :
    Integrable (fun ω ↦ sig.commNoise k ω m * star (sig.commNoise k ω m')) volume :=
  (sig.commNoise_law k).integrable_comp (integrable_mul_conj_std _ m m')

/-- Second-moment identity for user noise: `E[n_{k,m} n_{k,m'}^*] = σ_k^2 δ_{m,m'}`. -/
theorem SignalEnsemble.integral_commNoise_mul_conj (k : Fin net.numUsers)
    (m m' : Fin (net.rxUsers k)) :
    ∫ ω, sig.commNoise k ω m * star (sig.commNoise k ω m') =
      if m = m' then (net.userNoiseVar k : ℂ) else 0 := by
  rw [integral_mul_conj_of_hasLaw_gaussian
    (Matrix.PosSemidef.one.smul (net.userNoiseVar_pos k).le) (sig.commNoise_law k) m m']
  simp [Matrix.one_apply, Algebra.smul_def]

/-- BS transmitted ISAC waveform `x(ω) = ∑_k W_k d_k(ω) + ∑_t m_t s_t(ω)` (Eq. 530). -/
def txSignal (W : TxBeamformer net) (ω : Ω) : Fin net.numTx → ℂ :=
  (∑ k : Fin net.numUsers, W.comm k *ᵥ sig.dataVec k ω) +
    ∑ t : Fin net.numTx, sig.sensingSig t ω • W.sensing t
theorem txSignal_def (W : TxBeamformer net) : txSignal sig W = fun ω ↦
    (∑ k : Fin net.numUsers, W.comm k *ᵥ sig.dataVec k ω) +
      ∑ t : Fin net.numTx, sig.sensingSig t ω • W.sensing t := by rfl
@[simp, grind =] theorem txSignal_apply (W : TxBeamformer net) (ω : Ω) (a : Fin net.numTx) :
    txSignal sig W ω a =
      (∑ k : Fin net.numUsers, ∑ d : Fin (net.streams k), W.comm k a d * sig.dataVec k ω d) +
        ∑ t : Fin net.numTx, sig.sensingSig t ω * W.sensing t a := by
  dsimp [txSignal]; simp [Matrix.mulVec, dotProduct]

/-- Sample-average autocorrelation matrix `E[x xᴴ]` of the transmitted ISAC signal. -/
def txSignalCov (W : TxBeamformer net) : Matrix (Fin net.numTx) (Fin net.numTx) ℂ :=
  Matrix.of fun a b ↦ ∫ ω, txSignal sig W ω a * star (txSignal sig W ω b)
theorem txSignalCov_def (W : TxBeamformer net) : txSignalCov sig W =
    Matrix.of fun a b ↦ ∫ ω, txSignal sig W ω a * star (txSignal sig W ω b) := by rfl
@[simp, grind =] theorem txSignalCov_apply (W : TxBeamformer net) (a b : Fin net.numTx) :
    txSignalCov sig W a b = ∫ ω, txSignal sig W ω a * star (txSignal sig W ω b) := by rfl

/-- Expected squared Euclidean norm `P_t = E[‖x‖_2^2]` of the transmitted ISAC signal. -/
def txPowerExp (W : TxBeamformer net) : ℝ :=
  ∫ ω, ∑ a : Fin net.numTx, ‖txSignal sig W ω a‖ ^ 2
theorem txPowerExp_def (W : TxBeamformer net) :
    txPowerExp sig W = ∫ ω, ∑ a : Fin net.numTx, ‖txSignal sig W ω a‖ ^ 2 := by rfl

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma integral_sum_mul_conj_sum {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (a : ι₁ → ℂ) (X : ι₁ → Ω → ℂ) (b : ι₂ → ℂ) (Y : ι₂ → Ω → ℂ)
    (hInt : ∀ i ∈ s₁, ∀ j ∈ s₂, Integrable (fun ω ↦ X i ω * star (Y j ω)) volume) :
    Integrable (fun ω ↦ (∑ i ∈ s₁, a i * X i ω) * star (∑ j ∈ s₂, b j * Y j ω)) volume ∧
      ∫ ω, (∑ i ∈ s₁, a i * X i ω) * star (∑ j ∈ s₂, b j * Y j ω) =
        ∑ i ∈ s₁, ∑ j ∈ s₂, a i * star (b j) * ∫ ω, X i ω * star (Y j ω) := by
  have heq : (fun ω ↦ (∑ i ∈ s₁, a i * X i ω) * star (∑ j ∈ s₂, b j * Y j ω)) =
      fun ω ↦ ∑ i ∈ s₁, ∑ j ∈ s₂, (a i * star (b j)) * (X i ω * star (Y j ω)) := by
    ext ω; simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : ∀ i ∈ s₁,
      Integrable (fun ω ↦ ∑ j ∈ s₂, (a i * star (b j)) * (X i ω * star (Y j ω))) volume :=
    fun i hi ↦ integrable_finsetSum s₂ fun j hj ↦ (hInt i hi j hj).const_mul _
  rw [heq]; refine ⟨integrable_finsetSum s₁ h1, ?_⟩
  rw [integral_finsetSum s₁ h1]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s₂ fun j hj ↦ (hInt i hi j hj).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

private abbrev DataIdx (net : IsacNetwork) := Σ k : Fin net.numUsers, Fin (net.streams k)
private def flatData (W : TxBeamformer net) (a : Fin net.numTx) (p : DataIdx net) : ℂ :=
  W.comm p.1 a p.2

private lemma integral_sensingSig_mul_conj_dataVec (t : Fin net.numTx) (p : DataIdx net) :
    Integrable (fun ω ↦ sig.sensingSig t ω * star (sig.dataVec p.1 ω p.2)) volume ∧
      ∫ ω, sig.sensingSig t ω * star (sig.dataVec p.1 ω p.2) = 0 := by
  refine ⟨?_, ?_⟩
  · simpa [Complex.star_def, mul_comm] using
      Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (sig.dataVec_sensingSig_integrable p.1 p.2 t)
  · have h0 : ∫ ω, starRingEnd ℂ (sig.dataVec p.1 ω p.2 * star (sig.sensingSig t ω)) = 0 := by
      rw [integral_conj, sig.dataVec_sensingSig_cov, map_zero]
    rw [← h0]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [mul_comm])

private lemma txSignal_mul_conj_parts (W : TxBeamformer net) (a b : Fin net.numTx) :
    Integrable (fun ω ↦ txSignal sig W ω a * star (txSignal sig W ω b)) volume ∧
      ∫ ω, txSignal sig W ω a * star (txSignal sig W ω b) = W.toSdr.totalCov a b := by
  let dV (p : DataIdx net) (ω : Ω) := sig.dataVec p.1 ω p.2
  have hcc := integral_sum_mul_conj_sum (Ω := Ω) Finset.univ Finset.univ (flatData W a) dV
    (flatData W b) dV fun p _ q _ ↦ sig.integrable_dataVec_mul_conj p.1 q.1 p.2 q.2
  have hcs := integral_sum_mul_conj_sum (Ω := Ω) Finset.univ Finset.univ (flatData W a) dV
    (fun t ↦ W.sensing t b) sig.sensingSig
    fun p _ t _ ↦ sig.dataVec_sensingSig_integrable p.1 p.2 t
  have hsc := integral_sum_mul_conj_sum (Ω := Ω) Finset.univ Finset.univ
    (fun t ↦ W.sensing t a) sig.sensingSig (flatData W b) dV
    fun t _ p _ ↦ (integral_sensingSig_mul_conj_dataVec sig t p).1
  have hss := integral_sum_mul_conj_sum (Ω := Ω) Finset.univ Finset.univ
    (fun t ↦ W.sensing t a) sig.sensingSig (fun t ↦ W.sensing t b) sig.sensingSig
    fun t _ t' _ ↦ sig.sensingSig_integrable t t'
  have hsplit (x : Fin net.numTx) (ω : Ω) : txSignal sig W ω x =
      (∑ p, flatData W x p * dV p ω) + (∑ t, W.sensing t x * sig.sensingSig t ω) := by
    rw [txSignal_apply, Fintype.sum_sigma]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun t _ ↦ mul_comm _ _)
  have heq : (fun ω ↦ txSignal sig W ω a * star (txSignal sig W ω b)) = fun ω ↦
      ((∑ p, flatData W a p * dV p ω) * star (∑ q, flatData W b q * dV q ω) +
        (∑ p, flatData W a p * dV p ω) * star (∑ t, W.sensing t b * sig.sensingSig t ω)) +
      ((∑ t, W.sensing t a * sig.sensingSig t ω) * star (∑ q, flatData W b q * dV q ω) +
        (∑ t, W.sensing t a * sig.sensingSig t ω) *
          star (∑ t', W.sensing t' b * sig.sensingSig t' ω)) := by
    ext ω; simp only [hsplit, star_add]; ring
  rw [heq]; refine ⟨(hcc.1.add hcs.1).add (hsc.1.add hss.1), ?_⟩
  erw [integral_add (hcc.1.add hcs.1) (hsc.1.add hss.1), integral_add hcc.1 hcs.1,
    integral_add hsc.1 hss.1, hcc.2, hcs.2, hsc.2, hss.2]
  have hpq : ∀ p q : DataIdx net, (p.1 = q.1 ∧ (p.2 : ℕ) = (q.2 : ℕ)) ↔ p = q := by
    rintro ⟨k, d⟩ ⟨k', d'⟩
    exact ⟨fun ⟨hk, hd⟩ ↦ by subst hk; exact congrArg _ (Fin.ext hd),
      fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩
  simp_rw [dV, sig.integral_dataVec_mul_conj, hpq, sig.dataVec_sensingSig_cov,
    (integral_sensingSig_mul_conj_dataVec sig _ _).2, sig.sensingSig_cov]
  rw [SdrTxBeamformer.totalCov_def, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp [Fintype.sum_sigma, Matrix.mul_apply, Matrix.conjTranspose_apply, flatData,
    Matrix.vecMulVec_apply]

/-- Exact covariance identity `E[x xᴴ] = ∑_k W_k W_kᴴ + ∑_t m_t m_tᴴ`. -/
theorem txSignalCov_eq_totalCov (W : TxBeamformer net) :
    txSignalCov sig W = W.toSdr.totalCov := by
  ext a b; exact (txSignal_mul_conj_parts sig W a b).2

/-- Expected transmit power equals the trace of the total transmit covariance matrix (Eq. 535):
`E[‖x‖_2^2] = Re tr(∑_k W_k W_kᴴ + ∑_t m_t m_tᴴ)`. -/
theorem txPowerExp_eq_trace (W : TxBeamformer net) :
    txPowerExp sig W = Complex.re W.toSdr.totalCov.trace := by
  have hpart (a : Fin net.numTx) := txSignal_mul_conj_parts sig W a a
  have hnormSq (a : Fin net.numTx) (ω : Ω) : ‖txSignal sig W ω a‖ ^ 2 =
      Complex.re (txSignal sig W ω a * star (txSignal sig W ω a)) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [txPowerExp_def]; simp_rw [hnormSq]
  rw [integral_finsetSum Finset.univ fun a _ ↦ RCLike.re_eq_complex_re ▸ (hpart a).1.re]
  simp_rw [fun a ↦ show (∫ ω, Complex.re (txSignal sig W ω a * star (txSignal sig W ω a))) =
    Complex.re (W.toSdr.totalCov a a) by
    rw [← RCLike.re_eq_complex_re, integral_re (hpart a).1, RCLike.re_eq_complex_re, (hpart a).2],
    Matrix.trace, Matrix.diag, Complex.re_sum]

end SignalExpectation

/-! ### 6. Communication Rate, Sensing SINR, and Problem (P0) -/

/-- Effective BS-to-user MIMO channel `H_k = H_{k,UR} Θ_{S_K(k)} H_RB` (Eq. 585 / Eq. 603). -/
def commChannel (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (k : Fin net.numUsers) : Matrix (Fin (net.rxUsers k)) (Fin net.numTx) ℂ :=
  net.hUR k * iosMatrix ios (net.userSide k) * net.hRB
theorem commChannel_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (k : Fin net.numUsers) :
    commChannel net ios k = net.hUR k * iosMatrix ios (net.userSide k) * net.hRB := by rfl

/-- Multi-user + radar interference-plus-noise covariance matrix `J_k` at user `k` (Eq. 603). -/
def interferenceNoiseCov (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (k : Fin net.numUsers) :
    Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ :=
  let H := commChannel net ios k
  ((net.userNoiseVar k : ℝ) • (1 : Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ)) +
    (∑ l ∈ Finset.univ.erase k, H * W.commCov l * Hᴴ) +
    ∑ t : Fin net.numTx, H * W.sensingCov t * Hᴴ
theorem interferenceNoiseCov_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (k : Fin net.numUsers) : interferenceNoiseCov net ios W k =
    ((net.userNoiseVar k : ℝ) • (1 : Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ)) +
      (∑ l ∈ Finset.univ.erase k, commChannel net ios k * W.commCov l * (commChannel net ios k)ᴴ) +
      ∑ t : Fin net.numTx, commChannel net ios k * W.sensingCov t * (commChannel net ios k)ᴴ := by
        rfl

/-- Total received signal-plus-interference-plus-noise covariance `Σ_k = J_k + H_k W̃_k H_kᴴ`
at user `k` (Eq. 723). -/
def totalRxCov (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (k : Fin net.numUsers) :
    Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ :=
  interferenceNoiseCov net ios W k + commChannel net ios k * W.commCov k * (commChannel net ios k)ᴴ
theorem totalRxCov_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (k : Fin net.numUsers) :
    totalRxCov net ios W k = interferenceNoiseCov net ios W k +
      commChannel net ios k * W.commCov k * (commChannel net ios k)ᴴ := by rfl

/-- Explicit sum expansion of `totalRxCov` over all users `l` and radar streams `t` (Eq. 723). -/
theorem totalRxCov_eq_sum_all (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (k : Fin net.numUsers) :
    totalRxCov net ios W k =
      ((net.userNoiseVar k : ℝ) • (1 : Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ)) +
        (∑ l : Fin net.numUsers, commChannel net ios k * W.commCov l * (commChannel net ios k)ᴴ) +
        ∑ t : Fin net.numTx, commChannel net ios k * W.sensingCov t * (commChannel net ios k)ᴴ := by
  rw [totalRxCov_def, interferenceNoiseCov_def, ← Finset.sum_erase_add Finset.univ
    (fun l ↦ commChannel net ios k * W.commCov l * (commChannel net ios k)ᴴ) (Finset.mem_univ k)]
  abel

/-- Factoring `totalRxCov` through `W.totalCov`: `Σ_k = σ_k^2 I + H_k W.totalCov H_kᴴ`. -/
theorem totalRxCov_eq_add_totalCov (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (k : Fin net.numUsers) :
    totalRxCov net ios W k =
      ((net.userNoiseVar k : ℝ) • (1 : Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ)) +
        commChannel net ios k * W.totalCov * (commChannel net ios k)ᴴ := by
  rw [totalRxCov_eq_sum_all, SdrTxBeamformer.totalCov_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, add_assoc]

/-- The interference-plus-noise covariance `J_k` is Hermitian positive definite (`J_k ≻ 0`). -/
theorem interferenceNoiseCov_posDef (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (k : Fin net.numUsers) :
    (interferenceNoiseCov net ios W k).PosDef := by
  rw [interferenceNoiseCov_def]
  exact ((Matrix.PosDef.one.smul (net.userNoiseVar_pos k)).add_posSemidef
    ((Matrix.PosSemidef.addSubmonoid (Fin (net.rxUsers k)) ℂ).sum_mem fun l _ ↦
      (W.commCov_psd l).mul_mul_conjTranspose_same (commChannel net ios k))).add_posSemidef
    ((Matrix.PosSemidef.addSubmonoid (Fin (net.rxUsers k)) ℂ).sum_mem fun t _ ↦
      (W.sensingCov_psd t).mul_mul_conjTranspose_same (commChannel net ios k))
/-- The total received covariance `Σ_k` is Hermitian positive definite (`Σ_k ≻ 0`). -/
theorem totalRxCov_posDef (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (k : Fin net.numUsers) : (totalRxCov net ios W k).PosDef :=
  totalRxCov_def net ios W k ▸ (interferenceNoiseCov_posDef net ios W k).add_posSemidef
    ((W.commCov_psd k).mul_mul_conjTranspose_same _)

/-- Achievable MIMO communication rate `R_k` (in nats) of user `k` via `mimoInstCapacityNats`
(Eq. 601): `R_k = log det (I_{D_k} + W_kᴴ H_kᴴ J_k⁻¹ H_k W_k)`. -/
def achievableRate (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) : ℝ :=
  let H := commChannel net ios k
  let J := interferenceNoiseCov net ios W.toSdr k
  InformationTheory.mimoInstCapacityNats ((W.comm k)ᴴ * Hᴴ * J⁻¹ * H * W.comm k)
theorem achievableRate_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    achievableRate net ios W k = InformationTheory.mimoInstCapacityNats ((W.comm k)ᴴ *
      (commChannel net ios k)ᴴ * (interferenceNoiseCov net ios W.toSdr k)⁻¹ *
      commChannel net ios k * W.comm k) := by rfl

/-- SDR achievable rate expression `log det(Σ_k) - log det(J_k)` (Eq. 723). -/
def achievableRateSdr (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (k : Fin net.numUsers) : ℝ :=
  Real.log (Complex.re (totalRxCov net ios W k).det) -
    Real.log (Complex.re (interferenceNoiseCov net ios W k).det)
theorem achievableRateSdr_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (k : Fin net.numUsers) : achievableRateSdr net ios W k =
    Real.log (Complex.re (totalRxCov net ios W k).det) -
      Real.log (Complex.re (interferenceNoiseCov net ios W k).det) := by rfl

/-- Exact log-determinant difference identity (Eq. 723) via Weinstein–Aronszajn:
`R_k = log Re det(Σ_k) - log Re det(J_k)`. -/
theorem achievableRate_eq_logDet_sub (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    achievableRate net ios W k =
      Real.log (Complex.re (totalRxCov net ios W.toSdr k).det) -
        Real.log (Complex.re (interferenceNoiseCov net ios W.toSdr k).det) := by
  let H := commChannel net ios k
  let J := interferenceNoiseCov net ios W.toSdr k
  let S := totalRxCov net ios W.toSdr k
  have hJ := interferenceNoiseCov_posDef net ios W.toSdr k
  have hS := totalRxCov_posDef net ios W.toSdr k
  have hwa : (1 + (W.comm k)ᴴ * Hᴴ * J⁻¹ * H * W.comm k).det = (S * J⁻¹).det := by
    rw [Matrix.mul_assoc ((W.comm k)ᴴ * Hᴴ * J⁻¹) H (W.comm k),
      InformationTheory.det_one_add_mul_comm]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc H (W.comm k),
      ← TxBeamformer.toSdr_commCov W k,
      show S = J + H * W.toSdr.commCov k * Hᴴ from totalRxCov_def net ios W.toSdr k,
      Matrix.add_mul, Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit),
      add_comm]
  rw [achievableRate_def, InformationTheory.mimoInstCapacityNats_def, hwa,
    show Complex.re (S * J⁻¹).det = Complex.re S.det / Complex.re J.det by
      simpa only [RCLike.re_eq_complex_re] using hS.re_det_mul_inv_eq_div hJ,
    Real.log_div (by simpa only [RCLike.re_eq_complex_re] using hS.re_det_pos.ne')
      (by simpa only [RCLike.re_eq_complex_re] using hJ.re_det_pos.ne')]

/-- Equivalence between `achievableRate` and `achievableRateSdr` under `W.toSdr`. -/
theorem achievableRate_eq_achievableRateSdr (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    achievableRate net ios W k = achievableRateSdr net ios W.toSdr k :=
  achievableRate_eq_logDet_sub net ios W k

/-- Effective BS-to-target-to-radar channel `S_i = A_i Θ_{S_O(i)} H_RB` (Eq. 627). -/
def sensingChannel (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (i : Fin net.numTargets) : Matrix (Fin net.numRx) (Fin net.numTx) ℂ :=
  net.targetResp i * iosMatrix ios (net.targetSide i) * net.hRB
theorem sensingChannel_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (i : Fin net.numTargets) :
    sensingChannel net ios i =
      net.targetResp i * iosMatrix ios (net.targetSide i) * net.hRB := by rfl
/-- Explicit Eq. (627) factorization of `sensingChannel` via `targetRespMatrix`. -/
theorem sensingChannel_targetRespMatrix (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (i : Fin net.numTargets) {phiRO phiH phiV : ℝ} (h : net.targetResp i =
      targetRespMatrix phiRO phiH phiV net.numRx net.iosHoriz net.iosVert) :
    sensingChannel net ios i = targetRespMatrix phiRO phiH phiV net.numRx net.iosHoriz
      net.iosVert * iosMatrix ios (net.targetSide i) * net.hRB := by rw [sensingChannel_def, h]

/-- Radar echo SINR of target `i` for SDR transmit covariance `W` and receive filter `g_i`
(Eq. 625 / Eq. 1008). -/
def targetSINRSdr (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : ℝ :=
  let num := net.rcsCoeff i ^ 2 * Complex.re (star (g i) ⬝ᵥ
    ((sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ) *ᵥ g i))
  let interfMat := (∑ o ∈ net.sameSectorTargets i, (net.rcsCoeff o ^ 2 : ℝ) •
    (sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ)) +
    (net.targetNoiseVar i : ℝ) • (1 : Matrix (Fin net.numRx) (Fin net.numRx) ℂ)
  num / Complex.re (star (g i) ⬝ᵥ (interfMat *ᵥ g i))
theorem targetSINRSdr_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    targetSINRSdr net ios W g i =
      (net.rcsCoeff i ^ 2 * Complex.re (star (g i) ⬝ᵥ
        ((sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ) *ᵥ g i))) /
      Complex.re (star (g i) ⬝ᵥ (((∑ o ∈ net.sameSectorTargets i,
        (net.rcsCoeff o ^ 2 : ℝ) • (sensingChannel net ios o * W.totalCov *
          (sensingChannel net ios o)ᴴ)) + (net.targetNoiseVar i : ℝ) •
        (1 : Matrix (Fin net.numRx) (Fin net.numRx) ℂ)) *ᵥ g i)) := by rfl

/-- Radar echo SINR of target `i` for active beamformer `W` and receive filter `g_i` (Eq. 625). -/
def targetSINR (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : ℝ :=
  targetSINRSdr net ios W.toSdr g i
theorem targetSINR_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    targetSINR net ios W g i = targetSINRSdr net ios W.toSdr g i := by rfl

/-- Explicit real-sum denominator expansion of `targetSINRSdr`. -/
theorem targetSINRSdr_eq_sum (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    targetSINRSdr net ios W g i =
      (net.rcsCoeff i ^ 2 * Complex.re (star (g i) ⬝ᵥ
        ((sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ) *ᵥ g i))) /
      ((∑ o ∈ net.sameSectorTargets i, net.rcsCoeff o ^ 2 * Complex.re (star (g i) ⬝ᵥ
          ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ g i))) +
        net.targetNoiseVar i * ∑ r : Fin net.numRx, ‖g i r‖ ^ 2) := by
  rw [targetSINRSdr_def]; congr 1
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.sum_mulVec, dotProduct_sum,
    Complex.re_sum, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.re_ofReal_mul]
  simp_rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
  congr 2; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma sensing_quad_nonneg (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (o : Fin net.numTargets) (v : Fin net.numRx → ℂ) :
    0 ≤ Complex.re (star v ⬝ᵥ
      ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ v)) := by
  have hpsd := W.totalCov_posSemidef.mul_mul_conjTranspose_same (sensingChannel net ios o)
  simpa [RCLike.re_eq_complex_re] using hpsd.re_dotProduct_nonneg v

/-- Strict positivity of the radar SINR denominator whenever `g i ≠ 0`. -/
theorem targetSINRSdr_denom_pos (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) {g : Fin net.numTargets → (Fin net.numRx → ℂ)}
    {i : Fin net.numTargets} (hg : g i ≠ 0) :
    0 < (∑ o ∈ net.sameSectorTargets i, net.rcsCoeff o ^ 2 * Complex.re (star (g i) ⬝ᵥ
        ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ g i))) +
      net.targetNoiseVar i * ∑ r : Fin net.numRx, ‖g i r‖ ^ 2 := by
  obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hg
  exact add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun o _ ↦ mul_nonneg (sq_nonneg _) (sensing_quad_nonneg net ios W o (g i)))
    (mul_pos (net.targetNoiseVar_pos i) (Finset.sum_pos' (fun r _ ↦ sq_nonneg _)
      ⟨r0, Finset.mem_univ r0, sq_pos_of_pos (norm_pos_iff.mpr hr0)⟩))
/-- Radar SINR is always nonnegative (`0 ≤ targetSINRSdr net ios W g i`). -/
theorem targetSINRSdr_nonneg (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : 0 ≤ targetSINRSdr net ios W g i := by
  rw [targetSINRSdr_eq_sum]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sensing_quad_nonneg net ios W i (g i)))
    (add_nonneg (Finset.sum_nonneg fun o _ ↦
        mul_nonneg (sq_nonneg _) (sensing_quad_nonneg net ios W o (g i)))
      (mul_nonneg (net.targetNoiseVar_pos i).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
/-- Scale invariance of target `i`'s SINR under nonzero scalar rescaling `c • g i`. -/
theorem targetSINRSdr_smul (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) {c : ℂ} (hc : c ≠ 0) :
    targetSINRSdr net ios W (fun j ↦ if j = i then c • g j else g j) i =
      targetSINRSdr net ios W g i := by
  have hquad (M : Matrix (Fin net.numRx) (Fin net.numRx) ℂ) :
      Complex.re (star (c • g i) ⬝ᵥ (M *ᵥ (c • g i))) =
        ‖c‖ ^ 2 * Complex.re (star (g i) ⬝ᵥ (M *ᵥ g i)) := by
    rw [show star (c • g i) = star c • star (g i) by ext r; simp, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
  have hnorm : (∑ r : Fin net.numRx, ‖(c • g i) r‖ ^ 2) =
      ‖c‖ ^ 2 * ∑ r : Fin net.numRx, ‖g i r‖ ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [targetSINRSdr_eq_sum, targetSINRSdr_eq_sum]
  simp only [↓reduceIte, hquad, hnorm, mul_left_comm _ (‖c‖ ^ 2)]
  rw [← Finset.mul_sum, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

/-- Minimum radar echo SINR `min_i SINR_i` across all targets for an SDR beamformer `W`. -/
def minTargetSINRSdr (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ (targetSINRSdr net ios W g)
theorem minTargetSINRSdr_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) :
    minTargetSINRSdr net ios W g = Finset.univ.inf'
      ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ (targetSINRSdr net ios W g) := by rfl
/-- Minimum radar echo SINR `min_i SINR_i` across all targets for an active beamformer `W`. -/
def minTargetSINR (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ (targetSINR net ios W g)
theorem minTargetSINR_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) :
    minTargetSINR net ios W g = Finset.univ.inf'
      ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ (targetSINR net ios W g) := by rfl
theorem minTargetSINR_eq_sdr (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) :
    minTargetSINR net ios W g = minTargetSINRSdr net ios W.toSdr g := by rfl
theorem minTargetSINRSdr_le (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : minTargetSINRSdr net ios W g ≤ targetSINRSdr net ios W g i :=
  Finset.inf'_le _ (Finset.mem_univ i)
theorem le_minTargetSINRSdr_iff (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) {q : ℝ} :
    q ≤ minTargetSINRSdr net ios W g ↔
      ∀ i : Fin net.numTargets, q ≤ targetSINRSdr net ios W g i :=
  ⟨fun h i ↦ le_trans h (minTargetSINRSdr_le net ios W g i), fun h ↦
    Finset.le_inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ _ fun i _ ↦ h i⟩
theorem exists_argmin_targetSINRSdr (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) :
    ∃ i : Fin net.numTargets, targetSINRSdr net ios W g i = minTargetSINRSdr net ios W g :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ (targetSINRSdr net ios W g)
  ⟨i, hi.symm⟩

/-- Feasibility predicate for the primal max-min SINR Problem (P0) under the ES protocol
(Eqs. 637-640). -/
def ProblemP0Feasible (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) : Prop :=
  ESFeasible ios ∧ txPowerMat W ≤ net.maxPower ∧
    ∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRate net ios W k
theorem ProblemP0Feasible_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) : ProblemP0Feasible net ios W =
    (ESFeasible ios ∧ txPowerMat W ≤ net.maxPower ∧
      ∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRate net ios W k) := by rfl
@[simp, grind =] theorem ProblemP0Feasible_iff (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) : ProblemP0Feasible net ios W ↔
    ESFeasible ios ∧ txPowerMat W ≤ net.maxPower ∧
      ∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRate net ios W k := by rfl

end

end Papers.arxiv_2307_06605
