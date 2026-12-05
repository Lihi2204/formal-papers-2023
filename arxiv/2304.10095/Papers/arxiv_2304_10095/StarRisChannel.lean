module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhou, Bin Lyu, Youhong Feng, Dinh Thai
   Hoang, "Transmit Power Minimization for STAR-RIS Empowered Symbiotic Radio Communications",
   arXiv:2304.10095 (v1), https://arxiv.org/abs/2304.10095v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# STAR-RIS Energy-Splitting Hardware, Cascaded Channels, and BPSK Measure

This module formalizes Section II.A and the foundational channel-matrix and modulation carriers of
`arXiv:2304.10095v1` under standard Lean axioms:

* Energy-splitting (ES) STAR-RIS reflection and transmission coefficients, diagonal passive
  beamforming matrices, energy-conservation and coupled phase-shift constraints, and phase-shift
  difference characterizations;
* Cascaded BS-to-STAR-RIS-to-user channel operators and Hermitian rank-one outer-product matrices
  with spectral rank-one factorization;
* Uniform binary phase-shift keying (BPSK) secondary modulation probability measure and exact
  Bochner expectation identity.

## Main declarations

* `Papers.arxiv_2304_10095.starRisCoeffVec`, `Papers.arxiv_2304_10095.passiveMatrix`
* `Papers.arxiv_2304_10095.IsEnergySplitting`, `Papers.arxiv_2304_10095.IsPhaseCorrelated`,
  `Papers.arxiv_2304_10095.IsStarRisFeasible`, `Papers.arxiv_2304_10095.IsUnitModulusSum`
* `Papers.arxiv_2304_10095.cascadedVec`, `Papers.arxiv_2304_10095.diagChannelVec`,
  `Papers.arxiv_2304_10095.vecOuter`,
  `Papers.arxiv_2304_10095.exists_vec_of_posSemidef_rank_le_one`
* `Papers.arxiv_2304_10095.bpskMeasure`, `Papers.arxiv_2304_10095.integral_bpskMeasure`

## Source correspondence

* Section II, `arxiv.tex` lines 149–205 (`arXiv:2304.10095v1`):
  - Energy-splitting constraint : `IsEnergySplitting`
  - Coupled phase-shift constraint : `IsPhaseCorrelated`,
    `cos_sub_eq_zero_iff_exp_eq`, `cos_sub_eq_zero_iff_abs_sub_of_mem_Ico`
  - Uniform BPSK secondary modulation `c \in \{1, -1\}`: `bpskMeasure`, `integral_bpskMeasure`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_10095

open scoped InnerProductSpace ComplexOrder Matrix ENNReal
open Complex MeasureTheory Matrix

/-! ### Energy-Splitting STAR-RIS Passive Beamforming -/

/-- Complex reflection or transmission coefficient $\sqrt{\beta}\,e^{i\theta}$ of a single
STAR-RIS element with power-splitting factor $\beta$ and phase shift $\theta$. -/
noncomputable def starRisCoeff (β θ : ℝ) : ℂ :=
  (Real.sqrt β : ℂ) * Complex.exp ((θ : ℂ) * I)

theorem starRisCoeff_def (β θ : ℝ) :
    starRisCoeff β θ = (Real.sqrt β : ℂ) * Complex.exp ((θ : ℂ) * I) := by rfl

@[simp, grind =]
theorem norm_sq_starRisCoeff {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) :
    ‖starRisCoeff β θ‖ ^ 2 = β := by
  rw [starRisCoeff_def, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg β), Real.sq_sqrt hβ]

/-- Vector of $M$ STAR-RIS complex reflection or transmission coefficients parameterized by
elementwise power-splitting factors $\beta$ and phase shifts $\theta$. -/
noncomputable def starRisCoeffVec {M : ℕ} (β θ : Fin M → ℝ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m ↦ starRisCoeff (β m) (θ m)

theorem starRisCoeffVec_def {M : ℕ} (β θ : Fin M → ℝ) :
    starRisCoeffVec β θ = WithLp.toLp 2 fun m ↦ starRisCoeff (β m) (θ m) := by rfl

@[simp, grind =]
theorem starRisCoeffVec_apply {M : ℕ} (β θ : Fin M → ℝ) (m : Fin M) :
    starRisCoeffVec β θ m = starRisCoeff (β m) (θ m) := by rfl

/-- Diagonal passive reflection or transmission matrix $\mathrm{diag}(v)$ associated with a
STAR-RIS coefficient vector $v \in \mathbb{C}^M$. -/
noncomputable def passiveMatrix {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal v.ofLp

theorem passiveMatrix_def {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    passiveMatrix v = Matrix.diagonal v.ofLp := by rfl

@[simp, grind =]
theorem passiveMatrix_apply_same {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) (m : Fin M) :
    passiveMatrix v m m = v m := by
  simp [passiveMatrix_def]

@[simp, grind =]
theorem passiveMatrix_apply_ne {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) {m₁ m₂ : Fin M}
    (hne : m₁ ≠ m₂) : passiveMatrix v m₁ m₂ = 0 := by
  simp [passiveMatrix_def, hne]

/-- Elementwise amplitude-squared bounds $0 \le \beta_m^r, \beta_m^t \le 1$ for $M$ STAR-RIS
elements. -/
def IsAmplitudeBounded {M : ℕ} (βR βT : Fin M → ℝ) : Prop :=
  ∀ m : Fin M, 0 ≤ βR m ∧ βR m ≤ 1 ∧ 0 ≤ βT m ∧ βT m ≤ 1

@[simp, grind =]
theorem isAmplitudeBounded_iff {M : ℕ} (βR βT : Fin M → ℝ) :
    IsAmplitudeBounded βR βT ↔ ∀ m : Fin M, 0 ≤ βR m ∧ βR m ≤ 1 ∧ 0 ≤ βT m ∧ βT m ≤ 1 := by rfl

/-- Elementwise phase-shift period bounds $0 \le \theta_m^r, \theta_m^t < 2\pi$ for $M$ STAR-RIS
elements. -/
def IsPhaseInPeriod {M : ℕ} (θR θT : Fin M → ℝ) : Prop :=
  ∀ m : Fin M, 0 ≤ θR m ∧ θR m < 2 * Real.pi ∧ 0 ≤ θT m ∧ θT m < 2 * Real.pi

@[simp, grind =]
theorem isPhaseInPeriod_iff {M : ℕ} (θR θT : Fin M → ℝ) :
    IsPhaseInPeriod θR θT ↔
      ∀ m : Fin M, 0 ≤ θR m ∧ θR m < 2 * Real.pi ∧ 0 ≤ θT m ∧ θT m < 2 * Real.pi := by rfl

/-- Energy-splitting conservation law $\beta_m^r + \beta_m^t = 1$ for every STAR-RIS element. -/
def IsEnergySplitting {M : ℕ} (βR βT : Fin M → ℝ) : Prop :=
  ∀ m : Fin M, βR m + βT m = 1

@[simp, grind =]
theorem isEnergySplitting_iff {M : ℕ} (βR βT : Fin M → ℝ) :
    IsEnergySplitting βR βT ↔ ∀ m : Fin M, βR m + βT m = 1 := by rfl

/-- Coupled phase-shift correlation constraint $\cos(\theta_m^r - \theta_m^t) = 0$ for every
STAR-RIS element. -/
def IsPhaseCorrelated {M : ℕ} (θR θT : Fin M → ℝ) : Prop :=
  ∀ m : Fin M, Real.cos (θR m - θT m) = 0

@[simp, grind =]
theorem isPhaseCorrelated_iff {M : ℕ} (θR θT : Fin M → ℝ) :
    IsPhaseCorrelated θR θT ↔ ∀ m : Fin M, Real.cos (θR m - θT m) = 0 := by rfl

/-- Complete hardware feasibility of STAR-RIS amplitude-squared factors and phase shifts under the
coupled energy-splitting protocol. -/
def IsStarRisFeasible {M : ℕ} (βR βT θR θT : Fin M → ℝ) : Prop :=
  IsAmplitudeBounded βR βT ∧ IsPhaseInPeriod θR θT ∧
    IsEnergySplitting βR βT ∧ IsPhaseCorrelated θR θT

@[simp, grind =]
theorem isStarRisFeasible_iff {M : ℕ} (βR βT θR θT : Fin M → ℝ) :
    IsStarRisFeasible βR βT θR θT ↔
      IsAmplitudeBounded βR βT ∧ IsPhaseInPeriod θR θT ∧
        IsEnergySplitting βR βT ∧ IsPhaseCorrelated θR θT := by rfl

/-- Elementwise unit-power conservation $\lvert v_m^r\rvert^2 + \lvert v_m^t\rvert^2 = 1$ on
complex reflection and transmission vectors. -/
def IsUnitModulusSum {M : ℕ} (vR vT : EuclideanSpace ℂ (Fin M)) : Prop :=
  ∀ m : Fin M, ‖vR m‖ ^ 2 + ‖vT m‖ ^ 2 = 1

@[simp, grind =]
theorem isUnitModulusSum_iff {M : ℕ} (vR vT : EuclideanSpace ℂ (Fin M)) :
    IsUnitModulusSum vR vT ↔ ∀ m : Fin M, ‖vR m‖ ^ 2 + ‖vT m‖ ^ 2 = 1 := by rfl

/-- Nonnegative amplitude-squared factors satisfying $\beta_m^r + \beta_m^t = 1$ generate complex
STAR-RIS coefficient vectors with $\lvert v_m^r\rvert^2 + \lvert v_m^t\rvert^2 = 1$. -/
theorem isUnitModulusSum_starRisCoeffVec {M : ℕ} {βR βT : Fin M → ℝ} (θR θT : Fin M → ℝ)
    (hβR : ∀ m, 0 ≤ βR m) (hβT : ∀ m, 0 ≤ βT m) (hES : IsEnergySplitting βR βT) :
    IsUnitModulusSum (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) := by
  intro m
  rw [isEnergySplitting_iff] at hES
  rw [starRisCoeffVec_apply, starRisCoeffVec_apply, norm_sq_starRisCoeff (hβR m),
    norm_sq_starRisCoeff (hβT m), hES m]

/-- Any pair of $M$-element coefficient vectors satisfying elementwise unit-power conservation has
combined squared Euclidean norm equal to $M$. -/
theorem sum_norm_sq_of_isUnitModulusSum {M : ℕ} {vR vT : EuclideanSpace ℂ (Fin M)}
    (h : IsUnitModulusSum vR vT) :
    ‖vR‖ ^ 2 + ‖vT‖ ^ 2 = (M : ℝ) := by
  rw [isUnitModulusSum_iff] at h
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  have hsum : ∀ m : Fin M, ‖vR.ofLp m‖ ^ 2 + ‖vT.ofLp m‖ ^ 2 = (1 : ℝ) := h
  simp [hsum]

/-- Two real phase shifts satisfy $\cos(\theta_r - \theta_t) = 0$ if and only if their unit
phasors differ by a factor of $\pm i$. -/
theorem cos_sub_eq_zero_iff_exp_eq (θR θT : ℝ) :
    Real.cos (θR - θT) = 0 ↔
      Complex.exp ((θT : ℂ) * I) = I * Complex.exp ((θR : ℂ) * I) ∨
        Complex.exp ((θT : ℂ) * I) = -I * Complex.exp ((θR : ℂ) * I) := by
  have hdiff :
      Complex.exp ((θT : ℂ) * I) =
        Complex.exp (((θT - θR : ℝ) : ℂ) * I) * Complex.exp ((θR : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hunit : Complex.exp ((θR : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  rw [Real.cos_eq_zero_iff_sin_eq]
  constructor
  · intro hsin
    have hcos : Real.cos (θT - θR) = 0 := by
      rw [← Real.cos_neg, neg_sub]
      exact Real.cos_eq_zero_iff_sin_eq.mpr hsin
    rcases hsin with hs | hs
    · right
      rw [hdiff]
      congr 1
      have hs' : Real.sin (θT - θR) = -1 := by
        have : θT - θR = -(θR - θT) := by ring
        rw [this, Real.sin_neg, hs]
      rw [Complex.exp_ofReal_mul_I, hcos, hs']
      simp
    · left
      rw [hdiff]
      congr 1
      have hs' : Real.sin (θT - θR) = 1 := by
        have : θT - θR = -(θR - θT) := by ring
        rw [this, Real.sin_neg, hs, neg_neg]
      rw [Complex.exp_ofReal_mul_I, hcos, hs']
      simp
  · intro hexp
    rcases hexp with hpos | hneg
    · right
      have hfactor : Complex.exp (((θT - θR : ℝ) : ℂ) * I) = I := by
        apply mul_right_cancel₀ hunit
        rw [← hdiff, hpos]
      have him := congr_arg Complex.im hfactor
      rw [Complex.exp_ofReal_mul_I_im, Complex.I_im] at him
      have : θR - θT = -(θT - θR) := by ring
      rw [this, Real.sin_neg, him]
    · left
      have hfactor : Complex.exp (((θT - θR : ℝ) : ℂ) * I) = -I := by
        apply mul_right_cancel₀ hunit
        rw [← hdiff, hneg]
      have him := congr_arg Complex.im hfactor
      rw [Complex.exp_ofReal_mul_I_im, Complex.neg_im, Complex.I_im] at him
      have : θR - θT = -(θT - θR) := by ring
      rw [this, Real.sin_neg, him, neg_neg]

/-- For phase shifts restricted to $[0, 2\pi)$, the coupled phase-shift constraint
$\cos(\theta_r - \theta_t) = 0$ holds if and only if $\lvert\theta_r - \theta_t\rvert$ equals
$\pi/2$ or $3\pi/2$. -/
theorem cos_sub_eq_zero_iff_abs_sub_of_mem_Ico {θR θT : ℝ}
    (hR0 : 0 ≤ θR) (hR1 : θR < 2 * Real.pi) (hT0 : 0 ≤ θT) (hT1 : θT < 2 * Real.pi) :
    Real.cos (θR - θT) = 0 ↔
      |θR - θT| = Real.pi / 2 ∨ |θR - θT| = 3 * Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [Real.cos_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hlow : -(2 * Real.pi) < θR - θT := by linarith
    have hhigh : θR - θT < 2 * Real.pi := by linarith
    rw [hk] at hlow hhigh
    have hk_gt : (-5 : ℝ) < 2 * (k : ℝ) + 1 := by nlinarith
    have hk_lt : 2 * (k : ℝ) + 1 < (5 : ℝ) := by nlinarith
    have hk_int_ge : (-2 : ℤ) ≤ k := by
      have : (-3 : ℤ) < k := by exact_mod_cast (by linarith : (-3 : ℝ) < (k : ℝ))
      omega
    have hk_int_le : k ≤ (1 : ℤ) := by
      have : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (2 : ℝ))
      omega
    interval_cases k
    · right; rw [hk]; norm_num; rw [abs_of_neg (by linarith)]; ring
    · left; rw [hk]; norm_num; rw [abs_of_neg (by linarith)]; ring
    · left; rw [hk]; norm_num; positivity
    · right; rw [hk]; norm_num; positivity
  · rintro (h1 | h3)
    · rcases abs_cases (θR - θT) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [show θR - θT = Real.pi / 2 by linarith, Real.cos_pi_div_two]
      · rw [show θR - θT = -(Real.pi / 2) by linarith, Real.cos_neg, Real.cos_pi_div_two]
    · rcases abs_cases (θR - θT) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [show θR - θT = 3 * Real.pi / 2 by linarith]
        exact Real.cos_eq_zero_iff.mpr ⟨1, by ring⟩
      · rw [show θR - θT = -(3 * Real.pi / 2) by linarith, Real.cos_neg]
        exact Real.cos_eq_zero_iff.mpr ⟨1, by ring⟩

/-! ### Cascaded Channel Operators and Rank-One Outer Products -/

/-- Effective cascaded channel vector $(\mathrm{diag}(v)\,F)^H g \in \mathbb{C}^N$ through the
STAR-RIS, satisfying $\langle \mathrm{cascadedVec}(g, F, v), w\rangle_{\mathbb{C}} =
g^H \mathrm{diag}(v) F w$. -/
noncomputable def cascadedVec {M N : ℕ} (g : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin N) :=
  (passiveMatrix v * F)ᴴ.toEuclideanLin g

theorem cascadedVec_def {M N : ℕ} (g : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin M)) :
    cascadedVec g F v = (passiveMatrix v * F)ᴴ.toEuclideanLin g := by rfl

/-- Auxiliary channel vector $(\mathrm{diag}(F w))^H g \in \mathbb{C}^M$ isolating the passive
coefficient vector $v$ via $\langle \mathrm{diagChannelVec}(g, F, w), v\rangle_{\mathbb{C}} =
\langle \mathrm{cascadedVec}(g, F, v), w\rangle_{\mathbb{C}}$. -/
noncomputable def diagChannelVec {M N : ℕ} (g : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin M) :=
  (Matrix.diagonal (F.toEuclideanLin w).ofLp)ᴴ.toEuclideanLin g

theorem diagChannelVec_def {M N : ℕ} (g : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    diagChannelVec g F w = (Matrix.diagonal (F.toEuclideanLin w).ofLp)ᴴ.toEuclideanLin g := by rfl

/-- Bilinear reorganization $g^H \mathrm{diag}(v) F w = g^H \mathrm{diag}(F w) v$ exchanging the
active beamformer $w$ and the passive STAR-RIS vector $v$. -/
theorem inner_diagChannelVec_eq {M N : ℕ} (g : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (w : EuclideanSpace ℂ (Fin N))
    (v : EuclideanSpace ℂ (Fin M)) :
    ⟪diagChannelVec g F w, v⟫_ℂ = ⟪cascadedVec g F v, w⟫_ℂ := by
  rw [diagChannelVec_def, cascadedVec_def, passiveMatrix_def,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
  congr 1
  ext m
  have h1 : ((Matrix.diagonal (F.toEuclideanLin w).ofLp).toEuclideanLin v).ofLp m =
      ((Matrix.diagonal (F *ᵥ w.ofLp)) *ᵥ v.ofLp) m := rfl
  have h2 : ((Matrix.diagonal v.ofLp * F).toEuclideanLin w).ofLp m =
      ((Matrix.diagonal v.ofLp * F) *ᵥ w.ofLp) m := rfl
  change ((Matrix.diagonal (F.toEuclideanLin w).ofLp).toEuclideanLin v).ofLp m =
    ((Matrix.diagonal v.ofLp * F).toEuclideanLin w).ofLp m
  rw [h1, h2, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  exact mul_comm _ _

/-- Hermitian rank-one outer product $u u^H \in \mathbb{C}^{\iota \times \iota}$ of a complex
vector $u$. -/
def vecOuter {ι : Type*} (u : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec u (star u)

theorem vecOuter_def {ι : Type*} (u : ι → ℂ) :
    vecOuter u = Matrix.vecMulVec u (star u) := by rfl

@[simp, grind =]
theorem vecOuter_apply {ι : Type*} (u : ι → ℂ) (i j : ι) :
    vecOuter u i j = u i * star (u j) := by rfl

/-- Every rank-one outer product $u u^H$ is Hermitian. -/
theorem isHermitian_vecOuter {ι : Type*} (u : ι → ℂ) :
    (vecOuter u).IsHermitian := by
  ext i j
  simp [mul_comm]

/-- Every rank-one outer product $u u^H$ is positive semidefinite. -/
theorem posSemidef_vecOuter {ι : Type*} [Finite ι] (u : ι → ℂ) :
    (vecOuter u).PosSemidef := by
  rw [vecOuter_def]
  exact Matrix.posSemidef_vecMulVec_self_star u

/-- The trace of $w w^H$ equals the squared Euclidean norm $\lVert w\rVert^2$. -/
theorem trace_vecOuter_eq_norm_sq {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    (vecOuter w.ofLp).trace = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

@[simp, grind =]
theorem re_trace_vecOuter {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    ((vecOuter w.ofLp).trace).re = ‖w‖ ^ 2 := by
  rw [trace_vecOuter_eq_norm_sq, Complex.ofReal_re]

/-- For any two vectors $e, w \in \mathbb{C}^N$, $\mathrm{Tr}((e e^H)(w w^H)) =
\lvert \langle e, w\rangle_{\mathbb{C}}\rvert^2$. -/
theorem trace_vecOuter_mul_vecOuter {N : ℕ} (e w : EuclideanSpace ℂ (Fin N)) :
    (vecOuter e.ofLp * vecOuter w.ofLp).trace = ((‖⟪e, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have hinner : ⟪e, w⟫_ℂ = ∑ i : Fin N, star (e.ofLp i) * w.ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, vecOuter_apply, Complex.star_def, map_sum,
    map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp, grind =]
theorem re_trace_vecOuter_mul_vecOuter {N : ℕ} (e w : EuclideanSpace ℂ (Fin N)) :
    ((vecOuter e.ofLp * vecOuter w.ofLp).trace).re = ‖⟪e, w⟫_ℂ‖ ^ 2 := by
  rw [trace_vecOuter_mul_vecOuter, Complex.ofReal_re]

/-- Every outer-product matrix $u u^H$ has rank at most $1$. -/
theorem rank_vecOuter_le_one {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    (vecOuter u).rank ≤ 1 := by
  have hsub : LinearMap.range (vecOuter u).mulVecLin ≤ Submodule.span ℂ {u} := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨star u ⬝ᵥ x, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, vecOuter_apply, dotProduct, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, Complex.star_def]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Matrix.rank]
  refine (Submodule.finrank_mono hsub).trans ?_
  by_cases hu : u = 0
  · rw [hu, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
    exact Nat.zero_le 1
  · rw [finrank_span_singleton hu]

/-- Any positive semidefinite $N \times N$ complex matrix of rank at most $1$ admits a rank-one
factorization $W = w w^H$. -/
theorem exists_vec_of_posSemidef_rank_le_one {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) (hrk : W.rank ≤ 1) :
    ∃ w : EuclideanSpace ℂ (Fin N), W = vecOuter w.ofLp := by
  rcases eq_zero_or_pos N with rfl | hN
  · refine ⟨0, ?_⟩
    ext i
    exact Fin.elim0 i
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    let hH := hW.isHermitian
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
    have hspec := hH.spectral_theorem
    have hzero : ∀ k : Fin (Fintype.card (Fin N)), 1 ≤ (k : ℕ) → hH.eigenvalues₀ k = 0 :=
      hW.eigenvalues₀_eq_zero_of_rank_le hrk
    let k₀ : Fin (Fintype.card (Fin N)) := ⟨0, by simp [hN]⟩
    let i₀ : Fin N := e k₀
    have hnonneg : 0 ≤ hH.eigenvalues i₀ := hW.eigenvalues_nonneg i₀
    let u : Fin N → ℂ := fun r ↦
      (Real.sqrt (hH.eigenvalues i₀) : ℂ) * (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) r i₀
    refine ⟨WithLp.toLp 2 u, ?_⟩
    ext r s
    have hentry := congr_fun (congr_fun hspec r) s
    have hentries : (Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) hH.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues))) r s =
        ∑ i : Fin N,
          (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) r i *
            ((hH.eigenvalues i : ℂ) *
              star ((hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) s i)) := by
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hentries] at hentry
    rw [hentry, ← Equiv.sum_comp e]
    have hsingle : ∑ k : Fin (Fintype.card (Fin N)),
        (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) r (e k) *
          ((hH.eigenvalues (e k) : ℂ) *
            star ((hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) s (e k))) =
        (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) r i₀ *
          ((hH.eigenvalues i₀ : ℂ) *
            star ((hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) s i₀)) := by
      refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hk1 : 1 ≤ (k : ℕ) := by
        by_contra hlt
        apply hk
        apply Fin.ext
        change (k : ℕ) = 0
        omega
      have hev : hH.eigenvalues (e k) = 0 := by
        rw [hH.eigenvalues_apply_equivOfCardEq k]
        exact hzero k hk1
      simp [hev]
    rw [hsingle, vecOuter_apply]
    simp only [u, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (hH.eigenvalues i₀) : ℂ) *
        (Real.sqrt (hH.eigenvalues i₀) : ℂ)) = (hH.eigenvalues i₀ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
    calc
      (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) r i₀ *
          ((hH.eigenvalues i₀ : ℂ) *
            (starRingEnd ℂ) ((hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) s i₀))
        = ((Real.sqrt (hH.eigenvalues i₀) : ℂ) *
            (Real.sqrt (hH.eigenvalues i₀) : ℂ)) *
            ((hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) r i₀ *
              (starRingEnd ℂ) ((hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) s i₀)) := by
            rw [hsq]; ring
      _ = _ := by ring

/-! ### Uniform BPSK Secondary Modulation Distribution -/

/-- Uniform binary phase-shift keying (BPSK) probability measure
$\frac{1}{2}\delta_{1} + \frac{1}{2}\delta_{-1}$ on $\mathbb{C}$ governing the passive secondary
symbol $c \in \{1, -1\}$. -/
noncomputable def bpskMeasure : Measure ℂ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℂ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℂ)

theorem bpskMeasure_def :
    bpskMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℂ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℂ) := by rfl

/-- The uniform BPSK distribution `bpskMeasure` is a probability measure on $\mathbb{C}$. -/
instance instIsProbabilityMeasureBpsk : IsProbabilityMeasure bpskMeasure where
  measure_univ := by
    rw [bpskMeasure_def]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

/-- Expectation of any real-valued function under the uniform BPSK measure equals the arithmetic
mean at $c = 1$ and $c = -1$. -/
@[simp, grind =]
theorem integral_bpskMeasure (f : ℂ → ℝ) :
    ∫ c, f c ∂bpskMeasure = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  have hint1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℂ)) :=
    (integrable_dirac (a := (1 : ℂ)) (by simp)).smul_measure (by simp)
  have hint2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℂ)) :=
    (integrable_dirac (a := (-1 : ℂ)) (by simp)).smul_measure (by simp)
  rw [bpskMeasure_def, integral_add_measure hint1 hint2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

end Papers.arxiv_2304_10095
