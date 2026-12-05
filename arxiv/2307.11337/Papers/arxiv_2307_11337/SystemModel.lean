module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Yunfei Peng, Xianxin Song,
   Yuan Fang, Ling Qiu, Liang Liu, Derrick Wing Kwan Ng, Jie Xu, "Fundamental CRB-Rate Tradeoff
   in Multi-Antenna ISAC Systems with Information Multicasting and Multi-Target Sensing",
   arXiv:2307.11337 (v1), https://arxiv.org/abs/2307.11337. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.InverseTraceDet
public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Tactic.Positivity

/-!
# System Model and Problem Formulation for Multicast Multi-Target ISAC

This module formalizes Section II (`arXiv:2307.11337v1`, `MulticastISACDraftarxiv.tex`) of Ren et
al., *Fundamental CRB-Rate Tradeoff in Multi-Antenna ISAC Systems with Information Multicasting and
Multi-Target Sensing*. It defines the multicasting communication model, the two multi-target
sensing CRB models (Scenario I response-matrix estimation and Scenario II angle/coefficient
tracking), the block Fisher information matrix `F_ξ`, the achievable CRB-rate (C-R) regions, and
the multicast-rate-constrained CRB minimization problems `(P1)`, `(P1.1)`, `(P2)`, and `(P2.1)`.

## Main declarations

- `Papers.arxiv_2307_11337.multicastSNR`, `Papers.arxiv_2307_11337.multicastRate`,
  `Papers.arxiv_2307_11337.multicastCapacity`,
  `Papers.arxiv_2307_11337.bddAbove_multicastRate_powBudgetSet`,
  `Papers.arxiv_2307_11337.le_multicastCapacity`,
  `Papers.arxiv_2307_11337.multicastCapacity_eq_of_isMaxOn`: multicast SNR, achievable rate,
  capacity, and boundedness/attainment under a power budget.
- `Papers.arxiv_2307_11337.targetResponseMat`, `Papers.arxiv_2307_11337.vec_echoSignal_eq`,
  `Papers.arxiv_2307_11337.kronecker_gram_inv_noise`,
  `Papers.arxiv_2307_11337.scenarioICRBMat_eq_gram_inv`,
  `Papers.arxiv_2307_11337.scenarioICRBMat`, `Papers.arxiv_2307_11337.scenarioICRB`,
  `Papers.arxiv_2307_11337.scenarioICRBExt`: Scenario I echo vectorization, Kronecker
  Gram-inverse derivation, CRB matrix, and trace metrics.
- `Papers.arxiv_2307_11337.fimBlock11`, `Papers.arxiv_2307_11337.fimBlock12`,
  `Papers.arxiv_2307_11337.fimBlock22`, `Papers.arxiv_2307_11337.scenarioIIFIM`,
  `Papers.arxiv_2307_11337.scenarioIICRB`, `Papers.arxiv_2307_11337.scenarioIICRBExt`:
  Scenario II block FIM and CRB trace.
- `Papers.arxiv_2307_11337.crRegion`, `Papers.arxiv_2307_11337.convex_crRegion`,
  `Papers.arxiv_2307_11337.convex_crRegion₁`, `Papers.arxiv_2307_11337.convex_crRegion₂`,
  `Papers.arxiv_2307_11337.crRegion₂_posSemidef_eq`: achievable C-R regions and their convexity.
- `Papers.arxiv_2307_11337.isFeasibleP1_iff_isFeasibleP11`,
  `Papers.arxiv_2307_11337.isMinOn_P1_iff_isMinOn_P11`,
  `Papers.arxiv_2307_11337.isFeasibleP2_iff_isFeasibleP21`,
  `Papers.arxiv_2307_11337.isMinOn_P2_iff_isMinOn_P21`,
  `Papers.arxiv_2307_11337.isEfficient_crRegion_of_isMinOn_crb`,
  `Papers.arxiv_2307_11337.isWeaklyEfficient_crRegion_of_isMaxOn_rate`,
  `Papers.arxiv_2307_11337.isWeaklyEfficient_crRegion_of_isMinOn_sensing`,
  `Papers.arxiv_2307_11337.isotropicCov_optimal_scenarioI`,
  `Papers.arxiv_2307_11337.invTraceC_eq_iff_eq_isotropicCov`,
  `Papers.arxiv_2307_11337.isotropicCov_isEfficient_crRegion₁`: Pareto boundary equivalences and
  corner optimality results.

## Source correspondence

- `MulticastISACDraftarxiv.tex` (`arXiv:2307.11337v1`):
  - Eqs. `(1)`–`(5)` (`\label{eq:Average power}`, `\label{eq:SNR for com}`, `\label{eq:rate}`):
    `powBudgetSet`, `multicastSNR`, `userRate`, `multicastRate`, `multicastCapacity`,
    `bddAbove_multicastRate_powBudgetSet`, `le_multicastCapacity`,
    `multicastCapacity_eq_of_isMaxOn`.
  - Eqs. `(8)`–`(11)` (`\label{eq:Total received signal}`, `\label{eq:vector form}`,
    `\label{eq:CRB1}`, `\label{eq:CRB}`): `targetResponseMat`, `vec_echoSignal_eq`,
    `vec_targetEchoSignal_eq`, `kronecker_gram_inv_noise`, `inv_kronecker_gram_inv_noise`,
    `kronecker_gram_inv_eq_scenarioICRBMat`, `scenarioICRBMat_eq_gram_inv`, `scenarioICRBMat`,
    `scenarioICRB`, `scenarioICRBExt`.
  - Eqs. `(14)`–`(19)` (`\label{eq:FIM}`, `\label{eq:CRB2}`): `fimBlock11`, `fimBlock12`,
    `fimBlock22`, `scenarioIIFIM`, `scenarioIICRBMat`, `scenarioIICRB`, `scenarioIICRBExt`.
  - Eqs. `(20)`–`(24)` (`\label{eq:CRB minimization problem1}`,
    `\label{eq:CRB minimization scenario II}`): `crRegion`, `convex_crRegion`,
    `convex_crRegion₁`, `convex_crRegion₂`, `crRegion₂_posSemidef_eq`,
    `convex_crRegion₂_fimPosDef`, `isFeasibleP1_iff_isFeasibleP11`, `isMinOn_P1_iff_isMinOn_P11`,
    `isFeasibleP2_iff_isFeasibleP21`, `isMinOn_P2_iff_isMinOn_P21`.
  - Remark 1 (`\label{remark1}`, Eqs. `(25)`–`(26)`): `rankDeficient_crb1_eq_top`,
    `isWeaklyEfficient_crRegion_of_isMaxOn_rate`, `isWeaklyEfficient_crRegion_multicastCapacity`,
    `isEfficient_crRegion_of_isMaxOn_rate`, `isWeaklyEfficient_crRegion_of_isMinOn_sensing`,
    `isEfficient_crRegion_of_isMinOn_sensing`, `isotropicCov_optimal_scenarioI`,
    `invTraceC_eq_iff_eq_isotropicCov`, `scenarioICRB_eq_iff_eq_isotropicCov`,
    `isotropicCov_isEfficient_crRegion₁`, `isEfficient_crRegion_of_isMinOn_crb`.

## Formalization notes

None for the definitions and equivalences in Section II (for Remark 1, singular transmit
covariances are modeled via `EReal` extension `scenarioICRBExt` with value `⊤` when `¬ Sx.PosDef`,
and strict positive definiteness is made explicit in `(P1.1)`).
-/

public section

noncomputable section

open Complex Matrix
open scoped Matrix ComplexOrder Kronecker

namespace Papers.arxiv_2307_11337

/-! ### Section II-A: Multicasting Communication Model -/

section CommunicationModel

variable {Nt K : Type*} [Fintype Nt]

/-- Quadratic channel gain `h_k^H S_x h_k` for user `k`'s channel `h k : Nt → ℂ` and transmit
covariance `Sx : Matrix Nt Nt ℂ`. -/
def chanQuad (h : K → Nt → ℂ) (Sx : Matrix Nt Nt ℂ) (k : K) : ℝ :=
  (star (h k) ⬝ᵥ Sx *ᵥ h k).re

/-- Definitional expansion of `chanQuad`. -/
lemma chanQuad_def (h : K → Nt → ℂ) (Sx : Matrix Nt Nt ℂ) (k : K) :
    chanQuad h Sx k = (star (h k) ⬝ᵥ Sx *ᵥ h k).re := by rfl

/-- If `Sx` is positive semidefinite, then `chanQuad h Sx k ≥ 0`. -/
theorem chanQuad_nonneg (h : K → Nt → ℂ) {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosSemidef) (k : K) :
    0 ≤ chanQuad h Sx k := by
  simpa only [chanQuad_def, RCLike.re_eq_complex_re] using hSx.re_dotProduct_nonneg (h k)

/-- `chanQuad` is linear in convex combinations of transmit covariances. -/
theorem chanQuad_add_smul (h : K → Nt → ℂ) (S₁ S₂ : Matrix Nt Nt ℂ) (a b : ℝ) (k : K) :
    chanQuad h (a • S₁ + b • S₂) k = a * chanQuad h S₁ k + b * chanQuad h S₂ k := by
  simp only [chanQuad_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]

/-- Upper bound `h_k^H S_x h_k ≤ Re(tr(S_x)) ∑_i ‖h_{k,i}‖²` for any positive semidefinite
transmit covariance `S_x`. -/
theorem chanQuad_le_trace_mul (h : K → Nt → ℂ) {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosSemidef)
    (k : K) :
    chanQuad h Sx k ≤ Sx.trace.re * ∑ i : Nt, ‖h k i‖ ^ 2 := by
  classical
  let U : unitaryGroup Nt ℂ := hSx.isHermitian.eigenvectorUnitary
  let d : Nt → ℝ := hSx.isHermitian.eigenvalues
  have hU_mul : (U : Matrix Nt Nt ℂ) * (U : Matrix Nt Nt ℂ)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).2
  have hspec : Sx = (U : Matrix Nt Nt ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ d) * (U : Matrix Nt Nt ℂ)ᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hSx.isHermitian.spectral_theorem
  have htr : Sx.trace.re = ∑ j : Nt, d j := by
    rw [hSx.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _
  have hdiff_eq : (Sx.trace.re : ℂ) • (1 : Matrix Nt Nt ℂ) - Sx =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i : Nt ↦ ((Sx.trace.re - d i : ℝ) : ℂ)) *
        (U : Matrix Nt Nt ℂ)ᴴ := by
    have hone : (Sx.trace.re : ℂ) • (1 : Matrix Nt Nt ℂ) =
        (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun _ : Nt ↦ (Sx.trace.re : ℂ)) *
          (U : Matrix Nt Nt ℂ)ᴴ := by
      rw [show (Matrix.diagonal fun _ : Nt ↦ (Sx.trace.re : ℂ)) =
          (Sx.trace.re : ℂ) • (1 : Matrix Nt Nt ℂ) by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul],
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [hone, hspec, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Function.comp_def]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hpsd_diff : ((Sx.trace.re : ℂ) • (1 : Matrix Nt Nt ℂ) - Sx).PosSemidef := by
    rw [hdiff_eq]
    have hdiag : (Matrix.diagonal fun i : Nt ↦ ((Sx.trace.re - d i : ℝ) : ℂ)).PosSemidef := by
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      have hle : d i ≤ Sx.trace.re := by
        rw [htr]
        exact Finset.single_le_sum (fun j _ ↦ hSx.eigenvalues_nonneg j) (Finset.mem_univ i)
      exact Complex.zero_le_real.mpr (sub_nonneg.mpr hle)
    exact hdiag.mul_mul_conjTranspose_same (U : Matrix Nt Nt ℂ)
  have hnn : 0 ≤ (star (h k) ⬝ᵥ
      (((Sx.trace.re : ℂ) • (1 : Matrix Nt Nt ℂ) - Sx) *ᵥ h k)).re := by
    simpa only [RCLike.re_eq_complex_re] using hpsd_diff.re_dotProduct_nonneg (h k)
  have hdot_norm : (star (h k) ⬝ᵥ h k).re = ∑ i : Nt, ‖h k i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, hdot_norm,
    ← chanQuad_def] at hnn
  linarith

/-- Received SNR `γ_k(S_x) = h_k^H S_x h_k / σ²` at communication user `k`. -/
def multicastSNR (h : K → Nt → ℂ) (σSq : ℝ) (Sx : Matrix Nt Nt ℂ) (k : K) : ℝ :=
  chanQuad h Sx k / σSq

/-- Definitional expansion of `multicastSNR`. -/
lemma multicastSNR_def (h : K → Nt → ℂ) (σSq : ℝ) (Sx : Matrix Nt Nt ℂ) (k : K) :
    multicastSNR h σSq Sx k = chanQuad h Sx k / σSq := by rfl

@[simp]
theorem multicastSNR_nonneg (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq) {Sx : Matrix Nt Nt ℂ}
    (hSx : Sx.PosSemidef) (k : K) : 0 ≤ multicastSNR h σSq Sx k :=
  div_nonneg (chanQuad_nonneg h hSx k) hσ.le

/-- Achievable rate `log₂(1 + γ_k(S_x))` at communication user `k`. -/
def userRate (h : K → Nt → ℂ) (σSq : ℝ) (Sx : Matrix Nt Nt ℂ) (k : K) : ℝ :=
  Real.logb 2 (1 + multicastSNR h σSq Sx k)

/-- Definitional expansion of `userRate`. -/
lemma userRate_def (h : K → Nt → ℂ) (σSq : ℝ) (Sx : Matrix Nt Nt ℂ) (k : K) :
    userRate h σSq Sx k = Real.logb 2 (1 + multicastSNR h σSq Sx k) := by rfl

/-- Equivalent quadratic-gain threshold `Γ = σ² (2^{R̄} - 1)` associated with noise variance
`σ²` and minimum multicast rate `R̄`. -/
def rateToSNRThreshold (σSq Rbar : ℝ) : ℝ := σSq * (2 ^ Rbar - 1)

/-- Definitional expansion of `rateToSNRThreshold`. -/
lemma rateToSNRThreshold_def (σSq Rbar : ℝ) :
    rateToSNRThreshold σSq Rbar = σSq * (2 ^ Rbar - 1) := by rfl

/-- Equivalence `log₂(1 + h_k^H S_x h_k / σ²) ≥ R̄ ↔ h_k^H S_x h_k ≥ σ² (2^{R̄} - 1)` for
`σ² > 0` and `S_x ⪰ 0`. -/
theorem rate_ge_iff_chanQuad_ge (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosSemidef) (Rbar : ℝ) (k : K) :
    Rbar ≤ userRate h σSq Sx k ↔ rateToSNRThreshold σSq Rbar ≤ chanQuad h Sx k := by
  have hsnr : 0 < 1 + multicastSNR h σSq Sx k := by
    linarith [multicastSNR_nonneg h hσ hSx k]
  rw [userRate_def, rateToSNRThreshold_def,
    Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hsnr, multicastSNR_def]
  constructor
  · intro hle
    have h1 : 2 ^ Rbar - 1 ≤ chanQuad h Sx k / σSq := by linarith
    simpa only [mul_comm σSq _] using (le_div_iff₀ hσ).mp h1
  · intro hle
    have h1 : 2 ^ Rbar - 1 ≤ chanQuad h Sx k / σSq :=
      (le_div_iff₀ hσ).mpr (by simpa only [mul_comm σSq _] using hle)
    linarith

/-- Concavity of `userRate` in `S_x` on the positive semidefinite cone. -/
theorem concaveOn_userRate (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (k : K) :
    ConcaveOn ℝ {Sx : Matrix Nt Nt ℂ | Sx.PosSemidef} (fun Sx ↦ userRate h σSq Sx k) := by
  refine ⟨convex_posSemidef, fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ ?_⟩
  have h1 : 0 < 1 + multicastSNR h σSq S₁ k := by
    linarith [multicastSNR_nonneg h hσ hS₁ k]
  have h2 : 0 < 1 + multicastSNR h σSq S₂ k := by
    linarith [multicastSNR_nonneg h hσ hS₂ k]
  have hcomb : 1 + multicastSNR h σSq (a • S₁ + b • S₂) k =
      a * (1 + multicastSNR h σSq S₁ k) + b * (1 + multicastSNR h σSq S₂ k) := by
    simp only [multicastSNR_def, chanQuad_add_smul]
    field_simp [hσ.ne']
    nlinarith [hab]
  have hlog : a * Real.log (1 + multicastSNR h σSq S₁ k) +
        b * Real.log (1 + multicastSNR h σSq S₂ k) ≤
      Real.log (a * (1 + multicastSNR h σSq S₁ k) + b * (1 + multicastSNR h σSq S₂ k)) :=
    strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr h2) ha hb hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [userRate_def, Real.logb, smul_eq_mul, hcomb]
  calc a * (Real.log (1 + multicastSNR h σSq S₁ k) / Real.log 2) +
        b * (Real.log (1 + multicastSNR h σSq S₂ k) / Real.log 2)
      = (a * Real.log (1 + multicastSNR h σSq S₁ k) +
          b * Real.log (1 + multicastSNR h σSq S₂ k)) / Real.log 2 := by ring
    _ ≤ Real.log (a * (1 + multicastSNR h σSq S₁ k) +
          b * (1 + multicastSNR h σSq S₂ k)) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog hlog2.le
where
  convex_posSemidef : Convex ℝ {Sx : Matrix Nt Nt ℂ | Sx.PosSemidef} := by
    intro x hx y hy a b ha hb hab
    exact (hx.smul ha).add (hy.smul hb)

/-- Achievable multicast rate `R(S_x) = inf_{k ∈ K} log₂(1 + h_k^H S_x h_k / σ²)`. -/
def multicastRate (h : K → Nt → ℂ) (σSq : ℝ) (Sx : Matrix Nt Nt ℂ) : ℝ :=
  sInf (Set.range (userRate h σSq Sx))

/-- Definitional expansion of `multicastRate`. -/
lemma multicastRate_def (h : K → Nt → ℂ) (σSq : ℝ) (Sx : Matrix Nt Nt ℂ) :
    multicastRate h σSq Sx = sInf (Set.range (userRate h σSq Sx)) := by rfl

/-- `Rbar ≤ multicastRate h σSq Sx` holds iff every user `k` achieves rate at least `Rbar`. -/
theorem le_multicastRate_iff [Finite K] [Nonempty K] (h : K → Nt → ℂ) (σSq : ℝ)
    (Sx : Matrix Nt Nt ℂ) (Rbar : ℝ) :
    Rbar ≤ multicastRate h σSq Sx ↔ ∀ k : K, Rbar ≤ userRate h σSq Sx k := by
  rw [multicastRate_def, le_csInf_iff (Set.Finite.bddBelow (Set.finite_range _))
    (Set.range_nonempty _)]
  exact ⟨fun hle k ↦ hle _ ⟨k, rfl⟩, by rintro hle _ ⟨k, rfl⟩; exact hle k⟩

/-- Equivalence `R(S_x) ≥ R̄ ↔ ∀ k, h_k^H S_x h_k ≥ σ² (2^{R̄} - 1)` for `σ² > 0` and `S_x ⪰ 0`. -/
theorem multicastRate_ge_iff [Finite K] [Nonempty K] (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosSemidef) (Rbar : ℝ) :
    Rbar ≤ multicastRate h σSq Sx ↔ ∀ k : K, rateToSNRThreshold σSq Rbar ≤ chanQuad h Sx k := by
  rw [le_multicastRate_iff]
  exact forall_congr' fun k ↦ rate_ge_iff_chanQuad_ge h hσ hSx Rbar k

/-- Concavity of `multicastRate` on the positive semidefinite cone. -/
theorem concaveOn_multicastRate [Finite K] [Nonempty K] (h : K → Nt → ℂ) {σSq : ℝ}
    (hσ : 0 < σSq) :
    ConcaveOn ℝ {Sx : Matrix Nt Nt ℂ | Sx.PosSemidef} (multicastRate h σSq) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ (hx.smul ha).add (hy.smul hb),
    fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, le_multicastRate_iff]
  intro k
  have hk := (concaveOn_userRate h hσ k).2 hS₁ hS₂ ha hb hab
  simp only [smul_eq_mul] at hk
  have h1 : multicastRate h σSq S₁ ≤ userRate h σSq S₁ k :=
    csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨k, rfl⟩
  have h2 : multicastRate h σSq S₂ ≤ userRate h σSq S₂ k :=
    csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨k, rfl⟩
  nlinarith

end CommunicationModel

section PowerBudget

/-- Feasible set `{S_x ⪰ 0 | Re(tr(S_x)) ≤ P}` of transmit covariance matrices under power budget
`P`. -/
def powBudgetSet (Nt : Type*) [Fintype Nt] (P : ℝ) : Set (Matrix Nt Nt ℂ) :=
  {Sx : Matrix Nt Nt ℂ | Sx.PosSemidef ∧ Sx.trace.re ≤ P}

/-- Definitional expansion of `powBudgetSet`. -/
lemma powBudgetSet_def (Nt : Type*) [Fintype Nt] (P : ℝ) :
    powBudgetSet Nt P = {Sx : Matrix Nt Nt ℂ | Sx.PosSemidef ∧ Sx.trace.re ≤ P} := by rfl

@[simp, grind =]
theorem mem_powBudgetSet_iff {Nt : Type*} [Fintype Nt] {P : ℝ} {Sx : Matrix Nt Nt ℂ} :
    Sx ∈ powBudgetSet Nt P ↔ Sx.PosSemidef ∧ Sx.trace.re ≤ P := by rfl

/-- Convexity of the power-budget transmit covariance set `powBudgetSet Nt P`. -/
theorem convex_powBudgetSet (Nt : Type*) [Fintype Nt] (P : ℝ) : Convex ℝ (powBudgetSet Nt P) := by
  intro S₁ hS₁ S₂ hS₂ a b ha hb hab
  obtain ⟨hpd₁, htr₁⟩ := mem_powBudgetSet_iff.mp hS₁
  obtain ⟨hpd₂, htr₂⟩ := mem_powBudgetSet_iff.mp hS₂
  refine mem_powBudgetSet_iff.mpr ⟨(hpd₁.smul ha).add (hpd₂.smul hb), ?_⟩
  simp only [trace_add, trace_smul, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  calc a * S₁.trace.re + b * S₂.trace.re
      ≤ a * P + b * P :=
        add_le_add (mul_le_mul_of_nonneg_left htr₁ ha) (mul_le_mul_of_nonneg_left htr₂ hb)
    _ = P := by rw [← add_mul, hab, one_mul]

end PowerBudget

section Capacity

variable {Nt K : Type*} [Fintype Nt]

/-- Multicast channel capacity `C₀ = sup { R(S_x) | S_x ⪰ 0, Re(tr(S_x)) ≤ P }`. -/
def multicastCapacity (h : K → Nt → ℂ) (σSq P : ℝ) : ℝ :=
  sSup (multicastRate h σSq '' powBudgetSet Nt P)

/-- Definitional expansion of `multicastCapacity`. -/
lemma multicastCapacity_def (h : K → Nt → ℂ) (σSq P : ℝ) :
    multicastCapacity h σSq P = sSup (multicastRate h σSq '' powBudgetSet Nt P) := by rfl

/-- Boundedness above of the achievable multicast rate `multicastRate h σSq` over
`powBudgetSet Nt P` whenever `σ² > 0` and `K` is nonempty. -/
theorem bddAbove_multicastRate_powBudgetSet [Nonempty K] (h : K → Nt → ℂ) {σSq : ℝ}
    (hσ : 0 < σSq) (P : ℝ) :
    BddAbove (multicastRate h σSq '' powBudgetSet Nt P) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  refine ⟨Real.logb 2 (1 + max P 0 * (∑ i : Nt, ‖h k₀ i‖ ^ 2) / σSq), ?_⟩
  rintro _ ⟨Sx, hSxP, rfl⟩
  obtain ⟨hSx, htr⟩ := mem_powBudgetSet_iff.mp hSxP
  have hbdd : BddBelow (Set.range (userRate h σSq Sx)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [userRate_def]
    exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by linarith [multicastSNR_nonneg h hσ hSx k])
  have hinf_le : multicastRate h σSq Sx ≤ userRate h σSq Sx k₀ :=
    csInf_le hbdd ⟨k₀, rfl⟩
  have hquad_le : chanQuad h Sx k₀ ≤ max P 0 * ∑ i : Nt, ‖h k₀ i‖ ^ 2 :=
    (chanQuad_le_trace_mul h hSx k₀).trans
      (mul_le_mul_of_nonneg_right (htr.trans (le_max_left P 0))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hsnr_le : multicastSNR h σSq Sx k₀ ≤ max P 0 * (∑ i : Nt, ‖h k₀ i‖ ^ 2) / σSq :=
    div_le_div_of_nonneg_right hquad_le hσ.le
  have hpos : 0 < 1 + multicastSNR h σSq Sx k₀ := by
    linarith [multicastSNR_nonneg h hσ hSx k₀]
  exact hinf_le.trans (by
    rw [userRate_def]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos (by linarith))

/-- Any feasible transmit covariance `Sx ∈ powBudgetSet Nt P` achieves rate at most
`multicastCapacity h σSq P`. -/
theorem le_multicastCapacity [Nonempty K] (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq) {P : ℝ}
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx ∈ powBudgetSet Nt P) :
    multicastRate h σSq Sx ≤ multicastCapacity h σSq P :=
  le_csSup (bddAbove_multicastRate_powBudgetSet h hσ P) (Set.mem_image_of_mem _ hSx)

/-- If `Sx ∈ powBudgetSet Nt P` maximizes `multicastRate h σSq` on `powBudgetSet Nt P`, then
`multicastCapacity h σSq P = multicastRate h σSq Sx`. -/
theorem multicastCapacity_eq_of_isMaxOn (h : K → Nt → ℂ) (σSq P : ℝ) {Sx : Matrix Nt Nt ℂ}
    (hSx : Sx ∈ powBudgetSet Nt P)
    (hmax : IsMaxOn (multicastRate h σSq) (powBudgetSet Nt P) Sx) :
    multicastCapacity h σSq P = multicastRate h σSq Sx := by
  have hub : ∀ r ∈ multicastRate h σSq '' powBudgetSet Nt P, r ≤ multicastRate h σSq Sx := by
    rintro _ ⟨S', hS', rfl⟩
    exact hmax hS'
  rw [multicastCapacity_def]
  exact le_antisymm (csSup_le ⟨_, Sx, hSx, rfl⟩ hub) (le_csSup ⟨_, hub⟩ ⟨Sx, hSx, rfl⟩)

end Capacity

/-! ### Section II-B: Multi-Target Sensing Models (Scenarios I and II) -/

section SensingModel

/-- Entrywise complex conjugate `A.map star` of a complex matrix `A`. -/
abbrev matConj {α β : Type*} (A : Matrix α β ℂ) : Matrix α β ℂ := A.map star

@[simp, grind =]
theorem matConj_apply {α β : Type*} (A : Matrix α β ℂ) (i : α) (j : β) :
    matConj A i j = star (A i j) := rfl

section

variable {Nt Nr M : Type*}

/-- Multi-target response matrix `G = A_r^c diag(β) A_t^H`. -/
def targetResponseMat [Fintype M] [DecidableEq M] (Ar : Matrix Nr M ℂ) (β : M → ℂ)
    (At : Matrix Nt M ℂ) : Matrix Nr Nt ℂ :=
  Ar.map star * Matrix.diagonal β * Atᴴ

/-- Definitional expansion of `targetResponseMat`. -/
lemma targetResponseMat_def [Fintype M] [DecidableEq M] (Ar : Matrix Nr M ℂ) (β : M → ℂ)
    (At : Matrix Nt M ℂ) :
    targetResponseMat Ar β At = Ar.map star * Matrix.diagonal β * Atᴴ := by rfl

/-- Vectorization identity for a linear matrix observation `G * X + Z`:
`vec(G X + Z) = (Xᵀ ⊗ I) vec(G) + vec(Z)`. -/
theorem vec_echoSignal_eq {LL : Type*} [Fintype Nt] [Fintype Nr] [DecidableEq Nr]
    (G : Matrix Nr Nt ℂ) (X : Matrix Nt LL ℂ) (Z : Matrix Nr LL ℂ) :
    Matrix.vec (G * X + Z) = (Xᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ)) *ᵥ Matrix.vec G + Matrix.vec Z := by
  rw [Matrix.vec_add, Matrix.kronecker_mulVec_vec (1 : Matrix Nr Nr ℂ) G Xᵀ,
    Matrix.one_mul, Matrix.transpose_transpose]

/-- Vectorization identity specialized to the multi-target echo matrix
`targetResponseMat Ar β At * X + Z`. -/
theorem vec_targetEchoSignal_eq {LL : Type*} [Fintype Nt] [Fintype Nr] [DecidableEq Nr]
    [Fintype M] [DecidableEq M] (Ar : Matrix Nr M ℂ) (β : M → ℂ) (At : Matrix Nt M ℂ)
    (X : Matrix Nt LL ℂ) (Z : Matrix Nr LL ℂ) :
    Matrix.vec (targetResponseMat Ar β At * X + Z) =
      (Xᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ)) *ᵥ Matrix.vec (targetResponseMat Ar β At) + Matrix.vec Z :=
  vec_echoSignal_eq (targetResponseMat Ar β At) X Z

/-- Scenario I CRB matrix `C₁ = (σ_r² / L) (S_x^T ⊗ I_{N_r})⁻¹`. -/
def scenarioICRBMat [Fintype Nt] [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr]
    (σrSq : ℝ) (L : ℕ) (Sx : Matrix Nt Nt ℂ) : Matrix (Nt × Nr) (Nt × Nr) ℂ :=
  ((σrSq / (L : ℝ) : ℝ) : ℂ) • (Sxᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ))⁻¹

/-- Definitional expansion of `scenarioICRBMat`. -/
lemma scenarioICRBMat_def [Fintype Nt] [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr]
    (σrSq : ℝ) (L : ℕ) (Sx : Matrix Nt Nt ℂ) :
    scenarioICRBMat (Nr := Nr) σrSq L Sx =
      ((σrSq / (L : ℝ) : ℝ) : ℂ) • (Sxᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ))⁻¹ := by rfl

private lemma matrix_inv_smul_complex {n : Type*} [Fintype n] [DecidableEq n] {c : ℂ}
    (hc : c ≠ 0) (A : Matrix n n ℂ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul A hA]
  · have hAdet : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hA
    have hcAdet : ¬ IsUnit (c • A).det := by simp [hAdet]
    rw [Matrix.nonsing_inv_apply_not_isUnit (c • A) hcAdet,
      Matrix.nonsing_inv_apply_not_isUnit A hA, smul_zero]

/-- Weighted Gram matrix of the vectorized sensing observation operator `Xᵀ ⊗ I_{N_r}` under
isotropic noise covariance `σ_r² I`:
`(Xᵀ ⊗ I)ᴴ ((σ_r² I)⁻¹ (Xᵀ ⊗ I)) = (σ_r²)⁻¹ ((X^c Xᵀ) ⊗ I)`. -/
theorem kronecker_gram_inv_noise {LL : Type*} [Fintype Nr] [DecidableEq Nr]
    [Fintype LL] [DecidableEq LL] {σrSq : ℝ} (hσr : σrSq ≠ 0) (X : Matrix Nt LL ℂ) :
    (Xᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ))ᴴ *
        (((σrSq : ℂ) • (1 : Matrix (LL × Nr) (LL × Nr) ℂ))⁻¹ *
          (Xᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ))) =
      ((σrSq : ℂ)⁻¹) • ((matConj X * Xᵀ) ⊗ₖ (1 : Matrix Nr Nr ℂ)) := by
  have hσc : (σrSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσr
  have hXT_conj : (Xᵀ)ᴴ = matConj X := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [matrix_inv_smul_complex hσc, inv_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.conjTranspose_kronecker, hXT_conj, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Inverse of the noise-weighted Kronecker Gram matrix:
`((Xᵀ ⊗ I)ᴴ ((σ_r² I)⁻¹ (Xᵀ ⊗ I)))⁻¹ = σ_r² ((X^c Xᵀ) ⊗ I)⁻¹`. -/
theorem inv_kronecker_gram_inv_noise {LL : Type*} [Fintype Nt] [DecidableEq Nt]
    [Fintype Nr] [DecidableEq Nr] [Fintype LL] [DecidableEq LL] {σrSq : ℝ} (hσr : σrSq ≠ 0)
    (X : Matrix Nt LL ℂ) :
    ((Xᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ))ᴴ *
        (((σrSq : ℂ) • (1 : Matrix (LL × Nr) (LL × Nr) ℂ))⁻¹ *
          (Xᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ))))⁻¹ =
      (σrSq : ℂ) • ((matConj X * Xᵀ) ⊗ₖ (1 : Matrix Nr Nr ℂ))⁻¹ := by
  have hσinv : ((σrSq : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hσr)
  rw [kronecker_gram_inv_noise hσr X, matrix_inv_smul_complex hσinv, inv_inv]

/-- Under the sample covariance relation `X * Xᴴ = L • S_x` with `L ≠ 0`,
`σ_r² ((X^c Xᵀ) ⊗ I)⁻¹` equals `scenarioICRBMat σrSq L Sx`. -/
theorem kronecker_gram_inv_eq_scenarioICRBMat {LL : Type*} [Fintype Nt] [DecidableEq Nt]
    [Fintype Nr] [DecidableEq Nr] [Fintype LL] (σrSq : ℝ) {L : ℕ} (hL : L ≠ 0)
    (X : Matrix Nt LL ℂ) {Sx : Matrix Nt Nt ℂ} (hX : X * Xᴴ = (L : ℂ) • Sx) :
    (σrSq : ℂ) • ((matConj X * Xᵀ) ⊗ₖ (1 : Matrix Nr Nr ℂ))⁻¹ =
      scenarioICRBMat (Nr := Nr) σrSq L Sx := by
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  have hgram : matConj X * Xᵀ = (L : ℂ) • Sxᵀ := by
    have htr : (X * Xᴴ)ᵀ = matConj X * Xᵀ := by
      ext i j
      simp [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [← htr, hX, Matrix.transpose_smul]
  rw [hgram, Matrix.smul_kronecker, matrix_inv_smul_complex hLc, smul_smul,
    scenarioICRBMat_def]
  congr 1
  push_cast
  rw [div_eq_mul_inv]

/-- Complete Kronecker Gram-inverse derivation of `scenarioICRBMat` under `σ_r² ≠ 0`, `L ≠ 0`,
and `X * Xᴴ = L • S_x`. -/
theorem scenarioICRBMat_eq_gram_inv {LL : Type*} [Fintype Nt] [DecidableEq Nt]
    [Fintype Nr] [DecidableEq Nr] [Fintype LL] [DecidableEq LL] {σrSq : ℝ} (hσr : σrSq ≠ 0)
    {L : ℕ} (hL : L ≠ 0) (X : Matrix Nt LL ℂ) {Sx : Matrix Nt Nt ℂ}
    (hX : X * Xᴴ = (L : ℂ) • Sx) :
    ((Xᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ))ᴴ *
        (((σrSq : ℂ) • (1 : Matrix (LL × Nr) (LL × Nr) ℂ))⁻¹ *
          (Xᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ))))⁻¹ =
      scenarioICRBMat (Nr := Nr) σrSq L Sx := by
  rw [inv_kronecker_gram_inv_noise hσr X, kronecker_gram_inv_eq_scenarioICRBMat σrSq hL X hX]

/-- Trace of the inverse transmit covariance `Re(tr(S_x⁻¹))`. -/
def invTraceC [Fintype Nt] [DecidableEq Nt] (Sx : Matrix Nt Nt ℂ) : ℝ := Sx⁻¹.trace.re

/-- Definitional expansion of `invTraceC`. -/
lemma invTraceC_def [Fintype Nt] [DecidableEq Nt] (Sx : Matrix Nt Nt ℂ) :
    invTraceC Sx = Sx⁻¹.trace.re := by rfl

/-- Bridge `invTraceC` to `Matrix.invTrace` on `Fin (Fintype.card Nt)`. -/
theorem invTraceC_eq_invTrace [Fintype Nt] [DecidableEq Nt] (Sx : Matrix Nt Nt ℂ) :
    invTraceC Sx =
      Matrix.invTrace (Matrix.reindex (Fintype.equivFin Nt) (Fintype.equivFin Nt) Sx) := by
  let e := Fintype.equivFin Nt
  rw [invTraceC_def, Matrix.invTrace_def, Matrix.inv_reindex e e Sx, Matrix.reindex_apply]
  have htr : (Sx⁻¹.submatrix e.symm e.symm).trace = Sx⁻¹.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [htr]

/-- `invTraceC` is invariant under unitary conjugation `Uᴴ * Sx * U`. -/
theorem invTraceC_conj_unitary [Fintype Nt] [DecidableEq Nt]
    (U : unitaryGroup Nt ℂ) (Sx : Matrix Nt Nt ℂ) :
    invTraceC ((U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ)) = invTraceC Sx := by
  let e := Fintype.equivFin Nt
  let Ue : Matrix (Fin (Fintype.card Nt)) (Fin (Fintype.card Nt)) ℂ :=
    Matrix.reindex e e (U : Matrix Nt Nt ℂ)
  have hUe : Ue ∈ unitary (Matrix (Fin (Fintype.card Nt)) (Fin (Fintype.card Nt)) ℂ) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]
    have hU1 : (U : Matrix Nt Nt ℂ)ᴴ * (U : Matrix Nt Nt ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).1
    have hU2 : (U : Matrix Nt Nt ℂ) * (U : Matrix Nt Nt ℂ)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).2
    refine ⟨?_, ?_⟩
    · dsimp only [Ue]
      rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv _ _ _ e.symm, hU1, Matrix.submatrix_one_equiv]
    · dsimp only [Ue]
      rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv _ _ _ e.symm, hU2, Matrix.submatrix_one_equiv]
  rw [invTraceC_eq_invTrace, invTraceC_eq_invTrace]
  have hconj : Matrix.reindex e e ((U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ)) =
      Ueᴴ * Matrix.reindex e e Sx * Ue := by
    dsimp only [Ue]
    rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.reindex_apply, Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv (U : Matrix Nt Nt ℂ)ᴴ Sx _ e.symm]
    rw [Matrix.submatrix_mul_equiv ((U : Matrix Nt Nt ℂ)ᴴ * Sx) (U : Matrix Nt Nt ℂ) _ e.symm]
  rw [hconj]
  exact Matrix.invTrace_conj_unitary hUe (Matrix.reindex e e Sx)

/-- `invTraceC` of a positive diagonal matrix equals the sum of reciprocals. -/
theorem invTraceC_diagonal [Fintype Nt] [DecidableEq Nt] {d : Nt → ℝ} (hd : ∀ i, 0 < d i) :
    invTraceC (Matrix.diagonal fun i ↦ (d i : ℂ)) = ∑ i : Nt, (d i)⁻¹ := by
  let e := Fintype.equivFin Nt
  rw [invTraceC_eq_invTrace]
  have hdiag : Matrix.reindex e e (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      Matrix.diagonal fun k ↦ (d (e.symm k) : ℂ) := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.diagonal_apply, e.symm.apply_eq_iff_eq]
  rw [hdiag, Matrix.invTrace_diagonal (fun k ↦ hd (e.symm k)), TauCeti.invTrace_def]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Convexity of `invTraceC` on the positive-definite cone. -/
theorem convexOn_invTraceC [Fintype Nt] [DecidableEq Nt] :
    ConvexOn ℝ {Sx : Matrix Nt Nt ℂ | Sx.PosDef} invTraceC := by
  let e := Fintype.equivFin Nt
  refine ⟨TauCeti.convex_setOfPred_posDef, fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ ?_⟩
  have hR₁ : (Matrix.reindex e e S₁).PosDef := by
    simpa only [Matrix.reindex_apply] using hS₁.submatrix e.symm.injective
  have hR₂ : (Matrix.reindex e e S₂).PosDef := by
    simpa only [Matrix.reindex_apply] using hS₂.submatrix e.symm.injective
  have hconv := Matrix.convexOn_invTrace.2 hR₁ hR₂ ha hb hab
  have hR : Matrix.reindex e e (a • S₁ + b • S₂) =
      a • Matrix.reindex e e S₁ + b • Matrix.reindex e e S₂ := by
    ext i j; simp [Matrix.reindex_apply]
  rw [invTraceC_eq_invTrace, invTraceC_eq_invTrace, invTraceC_eq_invTrace]
  change (Matrix.reindex e e (a • S₁ + b • S₂)).invTrace ≤ _
  rw [hR]
  simpa only [smul_eq_mul] using hconv

/-- Scenario I scalar CRB `CRB₁(S_x) = (N_r σ_r² / L) Re(tr(S_x⁻¹))`. -/
def scenarioICRB [Fintype Nt] [DecidableEq Nt]
    (Nr : ℕ) (σrSq : ℝ) (L : ℕ) (Sx : Matrix Nt Nt ℂ) : ℝ :=
  ((Nr : ℝ) * σrSq / (L : ℝ)) * invTraceC Sx

/-- Definitional expansion of `scenarioICRB`. -/
lemma scenarioICRB_def [Fintype Nt] [DecidableEq Nt]
    (Nr : ℕ) (σrSq : ℝ) (L : ℕ) (Sx : Matrix Nt Nt ℂ) :
    scenarioICRB Nr σrSq L Sx = ((Nr : ℝ) * σrSq / (L : ℝ)) * invTraceC Sx := by rfl

/-- Exact trace equality between `(scenarioICRBMat σrSq L Sx).trace.re` and
`scenarioICRB (Fintype.card Nr) σrSq L Sx` when `Sx.PosDef`. -/
theorem scenarioICRBMat_trace_re_eq [Fintype Nt] [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr]
    (σrSq : ℝ) (L : ℕ) {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) :
    (scenarioICRBMat (Nr := Nr) σrSq L Sx).trace.re =
      scenarioICRB (Fintype.card Nr) σrSq L Sx := by
  let _ : Invertible Sx := hSx.isUnit.invertible
  let _ : Invertible Sxᵀ := hSx.transpose.isUnit.invertible
  have hSxT_inv : Sxᵀ⁻¹ = Sx⁻¹ᵀ := (Matrix.transpose_nonsing_inv Sx).symm
  have hkr : (Sxᵀ ⊗ₖ (1 : Matrix Nr Nr ℂ))⁻¹ = Sxᵀ⁻¹ ⊗ₖ (1 : Matrix Nr Nr ℂ) := by
    rw [Matrix.inv_kronecker, inv_one]
  rw [scenarioICRBMat_def, scenarioICRB_def, invTraceC_def, hkr, trace_smul, trace_kronecker,
    hSxT_inv, trace_transpose, trace_one, smul_eq_mul]
  have him_tr : Sx⁻¹.trace.im = 0 := by
    have hconj : star Sx⁻¹.trace = Sx⁻¹.trace := by
      rw [← Matrix.trace_conjTranspose, hSx.inv.isHermitian.eq]
    simpa [Complex.star_def, Complex.conj_eq_iff_im] using hconj
  rw [show ((σrSq / (L : ℝ) : ℝ) : ℂ) * (Sx⁻¹.trace * (Fintype.card Nr : ℂ)) =
      (((Fintype.card Nr : ℝ) * σrSq / (L : ℝ) * Sx⁻¹.trace.re : ℝ) : ℂ) by
    apply Complex.ext
    · simp [Complex.mul_re, him_tr]; ring
    · simp [Complex.mul_im, him_tr]]
  rw [Complex.ofReal_re]

/-- Convexity of `scenarioICRB` on `{S_x | S_x.PosDef}`. -/
theorem convexOn_scenarioICRB [Fintype Nt] [DecidableEq Nt]
    (Nr : ℕ) {σrSq : ℝ} (hσr : 0 ≤ σrSq) (L : ℕ) :
    ConvexOn ℝ {Sx : Matrix Nt Nt ℂ | Sx.PosDef} (scenarioICRB (Nt := Nt) Nr σrSq L) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ ?_⟩
  have hc : 0 ≤ (Nr : ℝ) * σrSq / (L : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (convexOn_invTraceC.2 hS₁ hS₂ ha hb hab) hc
  simp only [scenarioICRB_def, smul_eq_mul] at hmul ⊢
  linarith

/-- Extended `EReal`-valued Scenario I CRB returning `⊤` when `S_x` is not positive definite. -/
def scenarioICRBExt [Fintype Nt] [DecidableEq Nt]
    (Nr : ℕ) (σrSq : ℝ) (L : ℕ) (Sx : Matrix Nt Nt ℂ) : EReal :=
  by
    classical
    exact if Sx.PosDef then (scenarioICRB Nr σrSq L Sx : EReal) else ⊤

/-- When `Sx` is positive definite, `scenarioICRBExt` equals `scenarioICRB`. -/
@[simp, grind =]
theorem scenarioICRBExt_of_posDef [Fintype Nt] [DecidableEq Nt]
    (Nr : ℕ) (σrSq : ℝ) (L : ℕ) {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) :
    scenarioICRBExt Nr σrSq L Sx = (scenarioICRB Nr σrSq L Sx : EReal) := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h hSx).elim

/-- When `Sx` is not positive definite, `scenarioICRBExt` equals `⊤`. -/
@[simp, grind =]
theorem scenarioICRBExt_of_not_posDef [Fintype Nt] [DecidableEq Nt]
    (Nr : ℕ) (σrSq : ℝ) (L : ℕ) {Sx : Matrix Nt Nt ℂ} (hSx : ¬ Sx.PosDef) :
    scenarioICRBExt Nr σrSq L Sx = ⊤ := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ (hSx h).elim

/-- Any positive-semidefinite rank-deficient covariance (`rank Sx < card Nt`) has
`scenarioICRBExt Nr σrSq L Sx = ⊤`. -/
theorem rankDeficient_crb1_eq_top [Fintype Nt] [DecidableEq Nt]
    (Nr : ℕ) (σrSq : ℝ) (L : ℕ) {Sx : Matrix Nt Nt ℂ}
    (hSx : Sx.PosSemidef) (hrank : Sx.rank < Fintype.card Nt) :
    scenarioICRBExt Nr σrSq L Sx = ⊤ := by
  refine scenarioICRBExt_of_not_posDef Nr σrSq L fun hpd ↦ ?_
  have hfull : Sx.rank = Fintype.card Nt := by
    rw [hSx.isHermitian.rank_eq_card_non_zero_eigs]
    rw [Fintype.card_subtype]
    exact Finset.card_filter_eq_iff.mpr fun i _ ↦ (hpd.eigenvalues_pos i).ne'
  omega

/-- Scenario II angle-angle block `F_{11}` of the complex Fisher information components. -/
def fimBlock11 [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) : Matrix M M ℂ :=
  let B := Matrix.diagonal β
  ((L : ℂ)) •
    (((dArᵀ * matConj dAr) ⊙ (matConj B * Atᵀ * Sxᵀ * matConj At * Bᵀ)) +
     ((dArᵀ * matConj Ar) ⊙ (matConj B * Atᵀ * Sxᵀ * matConj dAt * Bᵀ)) +
     ((Arᵀ * matConj dAr) ⊙ (matConj B * dAtᵀ * Sxᵀ * matConj At * Bᵀ)) +
     ((Arᵀ * matConj Ar) ⊙ (matConj B * dAtᵀ * Sxᵀ * matConj dAt * Bᵀ)))

/-- Definitional expansion of `fimBlock11`. -/
lemma fimBlock11_def [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) :
    fimBlock11 L Ar dAr At dAt β Sx =
      let B := Matrix.diagonal β
      ((L : ℂ)) •
        (((dArᵀ * matConj dAr) ⊙ (matConj B * Atᵀ * Sxᵀ * matConj At * Bᵀ)) +
         ((dArᵀ * matConj Ar) ⊙ (matConj B * Atᵀ * Sxᵀ * matConj dAt * Bᵀ)) +
         ((Arᵀ * matConj dAr) ⊙ (matConj B * dAtᵀ * Sxᵀ * matConj At * Bᵀ)) +
         ((Arᵀ * matConj Ar) ⊙ (matConj B * dAtᵀ * Sxᵀ * matConj dAt * Bᵀ))) := by rfl

/-- Scenario II angle-coefficient cross block `F_{12}` of the complex Fisher information
components. -/
def fimBlock12 [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) : Matrix M M ℂ :=
  let B := Matrix.diagonal β
  ((L : ℂ)) •
    (((dArᵀ * matConj Ar) ⊙ (matConj B * Atᵀ * Sxᵀ * matConj At)) +
     ((Arᵀ * matConj Ar) ⊙ (matConj B * dAtᵀ * Sxᵀ * matConj At)))

/-- Definitional expansion of `fimBlock12`. -/
lemma fimBlock12_def [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) :
    fimBlock12 L Ar dAr At dAt β Sx =
      let B := Matrix.diagonal β
      ((L : ℂ)) •
        (((dArᵀ * matConj Ar) ⊙ (matConj B * Atᵀ * Sxᵀ * matConj At)) +
         ((Arᵀ * matConj Ar) ⊙ (matConj B * dAtᵀ * Sxᵀ * matConj At))) := by rfl

/-- Scenario II coefficient-coefficient block `F_{22}` of the complex Fisher information
components. -/
def fimBlock22 [Fintype Nt] [Fintype Nr] (L : ℕ)
    (Ar : Matrix Nr M ℂ) (At : Matrix Nt M ℂ) (Sx : Matrix Nt Nt ℂ) : Matrix M M ℂ :=
  ((L : ℂ)) • ((Arᵀ * matConj Ar) ⊙ (Atᵀ * Sxᵀ * matConj At))

/-- Definitional expansion of `fimBlock22`. -/
lemma fimBlock22_def [Fintype Nt] [Fintype Nr] (L : ℕ)
    (Ar : Matrix Nr M ℂ) (At : Matrix Nt M ℂ) (Sx : Matrix Nt Nt ℂ) :
    fimBlock22 L Ar At Sx = ((L : ℂ)) • ((Arᵀ * matConj Ar) ⊙ (Atᵀ * Sxᵀ * matConj At)) := by rfl

/-- Real `3M × 3M` block Fisher information matrix `F_ξ` for Scenario II sensing indexed by
`M ⊕ M ⊕ M`. -/
def scenarioIIFIM [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) : Matrix (M ⊕ M ⊕ M) (M ⊕ M ⊕ M) ℝ :=
  let F11 := fimBlock11 L Ar dAr At dAt β Sx
  let F12 := fimBlock12 L Ar dAr At dAt β Sx
  let F22 := fimBlock22 L Ar At Sx
  (2 / σrSq) •
    Matrix.fromBlocks (F11.map Complex.re)
      (Matrix.fromCols (F12.map Complex.re) (-(F12.map Complex.im)))
      (Matrix.fromRows (F12.map Complex.re)ᵀ (-(F12.map Complex.im)ᵀ))
      (Matrix.fromBlocks (F22.map Complex.re) (-(F22.map Complex.im))
        (-(F22.map Complex.im)ᵀ) (F22.map Complex.re))

/-- Definitional expansion of `scenarioIIFIM`. -/
lemma scenarioIIFIM_def [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) :
    scenarioIIFIM σrSq L Ar dAr At dAt β Sx =
      let F11 := fimBlock11 L Ar dAr At dAt β Sx
      let F12 := fimBlock12 L Ar dAr At dAt β Sx
      let F22 := fimBlock22 L Ar At Sx
      (2 / σrSq) •
        Matrix.fromBlocks (F11.map Complex.re)
          (Matrix.fromCols (F12.map Complex.re) (-(F12.map Complex.im)))
          (Matrix.fromRows (F12.map Complex.re)ᵀ (-(F12.map Complex.im)ᵀ))
          (Matrix.fromBlocks (F22.map Complex.re) (-(F22.map Complex.im))
            (-(F22.map Complex.im)ᵀ) (F22.map Complex.re)) := by rfl

private lemma sandwich_add_smul [Fintype Nt] {m₁ m₂ : Type*}
    (P : Matrix m₁ Nt ℂ) (Q : Matrix Nt m₂ ℂ) (S₁ S₂ : Matrix Nt Nt ℂ) (a b : ℝ) :
    P * (a • S₁ + b • S₂)ᵀ * Q = a • (P * S₁ᵀ * Q) + b • (P * S₂ᵀ * Q) := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]

private lemma sandwich_add_smul_right [Fintype Nt] {m₁ m₂ m₃ : Type*} [Fintype m₂]
    (P : Matrix m₁ Nt ℂ) (Q : Matrix Nt m₂ ℂ) (R : Matrix m₂ m₃ ℂ)
    (S₁ S₂ : Matrix Nt Nt ℂ) (a b : ℝ) :
    P * (a • S₁ + b • S₂)ᵀ * Q * R =
      a • (P * S₁ᵀ * Q * R) + b • (P * S₂ᵀ * Q * R) := by
  rw [sandwich_add_smul P Q S₁ S₂ a b, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]

/-- Linearity of `fimBlock11` in real linear combinations of `Sx`. -/
theorem fimBlock11_add_smul [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (S₁ S₂ : Matrix Nt Nt ℂ) (a b : ℝ) :
    fimBlock11 L Ar dAr At dAt β (a • S₁ + b • S₂) =
      a • fimBlock11 L Ar dAr At dAt β S₁ + b • fimBlock11 L Ar dAr At dAt β S₂ := by
  let B := Matrix.diagonal β
  have h1 := sandwich_add_smul_right (matConj B * Atᵀ) (matConj At) Bᵀ S₁ S₂ a b
  have h2 := sandwich_add_smul_right (matConj B * Atᵀ) (matConj dAt) Bᵀ S₁ S₂ a b
  have h3 := sandwich_add_smul_right (matConj B * dAtᵀ) (matConj At) Bᵀ S₁ S₂ a b
  have h4 := sandwich_add_smul_right (matConj B * dAtᵀ) (matConj dAt) Bᵀ S₁ S₂ a b
  simp only [fimBlock11]
  rw [h1, h2, h3, h4]
  simp only [Matrix.hadamard_add, Matrix.hadamard_smul, smul_add]
  rw [smul_comm (L : ℂ) a, smul_comm (L : ℂ) a, smul_comm (L : ℂ) a, smul_comm (L : ℂ) a,
    smul_comm (L : ℂ) b, smul_comm (L : ℂ) b, smul_comm (L : ℂ) b, smul_comm (L : ℂ) b]
  abel

/-- Linearity of `fimBlock12` in real linear combinations of `Sx`. -/
theorem fimBlock12_add_smul [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (S₁ S₂ : Matrix Nt Nt ℂ) (a b : ℝ) :
    fimBlock12 L Ar dAr At dAt β (a • S₁ + b • S₂) =
      a • fimBlock12 L Ar dAr At dAt β S₁ + b • fimBlock12 L Ar dAr At dAt β S₂ := by
  let B := Matrix.diagonal β
  have h1 := sandwich_add_smul (matConj B * Atᵀ) (matConj At) S₁ S₂ a b
  have h2 := sandwich_add_smul (matConj B * dAtᵀ) (matConj At) S₁ S₂ a b
  simp only [fimBlock12]
  rw [h1, h2]
  simp only [Matrix.hadamard_add, Matrix.hadamard_smul, smul_add]
  rw [smul_comm (L : ℂ) a, smul_comm (L : ℂ) a, smul_comm (L : ℂ) b, smul_comm (L : ℂ) b]
  abel

/-- Linearity of `fimBlock22` in real linear combinations of `Sx`. -/
theorem fimBlock22_add_smul [Fintype Nt] [Fintype Nr] (L : ℕ)
    (Ar : Matrix Nr M ℂ) (At : Matrix Nt M ℂ) (S₁ S₂ : Matrix Nt Nt ℂ) (a b : ℝ) :
    fimBlock22 L Ar At (a • S₁ + b • S₂) =
      a • fimBlock22 L Ar At S₁ + b • fimBlock22 L Ar At S₂ := by
  have h1 := sandwich_add_smul Atᵀ (matConj At) S₁ S₂ a b
  simp only [fimBlock22]
  rw [h1]
  simp only [Matrix.hadamard_add, Matrix.hadamard_smul, smul_add]
  rw [smul_comm a (L : ℂ), smul_comm b (L : ℂ)]

/-- Linearity of `scenarioIIFIM` in real linear combinations of `Sx`. -/
theorem scenarioIIFIM_add_smul [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M]
    (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (S₁ S₂ : Matrix Nt Nt ℂ) (a b : ℝ) :
    scenarioIIFIM σrSq L Ar dAr At dAt β (a • S₁ + b • S₂) =
      a • scenarioIIFIM σrSq L Ar dAr At dAt β S₁ +
        b • scenarioIIFIM σrSq L Ar dAr At dAt β S₂ := by
  ext i j
  rcases i with i₁ | (i₂ | i₃) <;> rcases j with j₁ | (j₂ | j₃) <;>
    simp only [scenarioIIFIM, fimBlock11_add_smul, fimBlock12_add_smul, fimBlock22_add_smul,
      Matrix.smul_apply, Matrix.add_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.map_apply, Matrix.neg_apply, Matrix.transpose_apply, Complex.add_re,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul,
      smul_eq_mul] <;>
    ring

/-- Scenario II CRB matrix `C₂ = F_ξ⁻¹`. -/
def scenarioIICRBMat [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) : Matrix (M ⊕ M ⊕ M) (M ⊕ M ⊕ M) ℝ :=
  (scenarioIIFIM σrSq L Ar dAr At dAt β Sx)⁻¹

/-- Definitional expansion of `scenarioIICRBMat`. -/
lemma scenarioIICRBMat_def [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) :
    scenarioIICRBMat σrSq L Ar dAr At dAt β Sx =
      (scenarioIIFIM σrSq L Ar dAr At dAt β Sx)⁻¹ := by rfl

/-- Scenario II scalar CRB `CRB₂(S_x) = tr(F_ξ⁻¹)`. -/
def scenarioIICRB [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) : ℝ :=
  (scenarioIICRBMat σrSq L Ar dAr At dAt β Sx).trace

/-- Definitional expansion of `scenarioIICRB`. -/
lemma scenarioIICRB_def [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) :
    scenarioIICRB σrSq L Ar dAr At dAt β Sx =
      (scenarioIIFIM σrSq L Ar dAr At dAt β Sx)⁻¹.trace := by rfl

/-- Extended `EReal`-valued Scenario II CRB returning `⊤` when `F_ξ` is not positive definite. -/
def scenarioIICRBExt [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M] (σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) : EReal :=
  by
    classical
    exact if (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef then
      (scenarioIICRB σrSq L Ar dAr At dAt β Sx : EReal) else ⊤

/-- When `scenarioIIFIM` is positive definite, `scenarioIICRBExt` equals `scenarioIICRB`. -/
@[simp, grind =]
theorem scenarioIICRBExt_of_posDef [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M]
    (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    {Sx : Matrix Nt Nt ℂ} (hF : (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef) :
    scenarioIICRBExt σrSq L Ar dAr At dAt β Sx =
      (scenarioIICRB σrSq L Ar dAr At dAt β Sx : EReal) := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h hF).elim

/-- When `scenarioIIFIM` is not positive definite, `scenarioIICRBExt` equals `⊤`. -/
@[simp, grind =]
theorem scenarioIICRBExt_of_not_posDef [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M]
    (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    {Sx : Matrix Nt Nt ℂ} (hF : ¬ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef) :
    scenarioIICRBExt σrSq L Ar dAr At dAt β Sx = ⊤ := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ (hF h).elim

/-- Convexity of `S_x ↦ tr(F_ξ(S_x)⁻¹)` on `{S_x | F_ξ(S_x) ≻ 0}`. -/
theorem convexOn_scenarioIICRB [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M]
    (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    ConvexOn ℝ {Sx : Matrix Nt Nt ℂ | (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef}
      (scenarioIICRB σrSq L Ar dAr At dAt β) := by
  let F := scenarioIIFIM σrSq L Ar dAr At dAt β
  have hconv : Convex ℝ {Sx : Matrix Nt Nt ℂ | (F Sx).PosDef} := by
    intro S₁ hS₁ S₂ hS₂ a b ha hb hab
    change (F (a • S₁ + b • S₂)).PosDef
    rw [show F (a • S₁ + b • S₂) = a • F S₁ + b • F S₂ from
      scenarioIIFIM_add_smul σrSq L Ar dAr At dAt β S₁ S₂ a b]
    exact TauCeti.convex_setOfPred_posDef hS₁ hS₂ ha hb hab
  refine ⟨hconv, fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ ?_⟩
  rw [scenarioIICRB_def, scenarioIICRB_def, scenarioIICRB_def]
  change (F (a • S₁ + b • S₂))⁻¹.trace ≤ a • (F S₁)⁻¹.trace + b • (F S₂)⁻¹.trace
  rw [show F (a • S₁ + b • S₂) = a • F S₁ + b • F S₂ from
    scenarioIIFIM_add_smul σrSq L Ar dAr At dAt β S₁ S₂ a b]
  have hinv := (Matrix.convexOn_posDef_inv (𝕜 := ℝ) (n := M ⊕ M ⊕ M)).2 hS₁ hS₂ ha hb hab
  have htr : (0 : ℝ) ≤ (a • (F S₁)⁻¹ + b • (F S₂)⁻¹ - (a • F S₁ + b • F S₂)⁻¹).trace := by
    have hpsd := Matrix.le_iff.mp hinv
    rw [hpsd.isHermitian.trace_eq_sum_eigenvalues]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Finset.sum_nonneg fun i _ ↦ hpsd.eigenvalues_nonneg i
  simp only [trace_sub, trace_add, trace_smul, smul_eq_mul, sub_nonneg] at htr
  exact htr

end

end SensingModel

/-! ### Section II-C: Achievable C-R Regions, Convexity, and Formulations `(P1)`–`(P2.1)` -/

section ProblemFormulation

variable {Nt K : Type*} [Fintype Nt]

/-- Achievable C-R region `C(D, crb)` of pairs `(R̂, Ψ̂)` such that `∃ S_x ∈ D`,
`R̂ ≤ R(S_x)`, `crb S_x ≤ Ψ̂`, `S_x ⪰ 0`, and `Re(tr(S_x)) ≤ P`. -/
def crRegion (h : K → Nt → ℂ) (σSq P : ℝ) (D : Set (Matrix Nt Nt ℂ))
    (crb : Matrix Nt Nt ℂ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ Sx ∈ D, Sx ∈ powBudgetSet Nt P ∧
    p.1 ≤ multicastRate h σSq Sx ∧ crb Sx ≤ p.2}

/-- Definitional expansion of `crRegion`. -/
lemma crRegion_def (h : K → Nt → ℂ) (σSq P : ℝ) (D : Set (Matrix Nt Nt ℂ))
    (crb : Matrix Nt Nt ℂ → ℝ) :
    crRegion h σSq P D crb =
      {p : ℝ × ℝ | ∃ Sx ∈ D, Sx ∈ powBudgetSet Nt P ∧
        p.1 ≤ multicastRate h σSq Sx ∧ crb Sx ≤ p.2} := by rfl

@[simp, grind =]
theorem mem_crRegion_iff {h : K → Nt → ℂ} {σSq P : ℝ} {D : Set (Matrix Nt Nt ℂ)}
    {crb : Matrix Nt Nt ℂ → ℝ} {p : ℝ × ℝ} :
    p ∈ crRegion h σSq P D crb ↔
      ∃ Sx ∈ D, Sx ∈ powBudgetSet Nt P ∧ p.1 ≤ multicastRate h σSq Sx ∧ crb Sx ≤ p.2 := by rfl

/-- Convexity of the C-R region `crRegion` whenever `D` is convex inside `PosSemidef` and `crb` is
convex on `D`. -/
theorem convex_crRegion [Finite K] [Nonempty K] (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (P : ℝ) {D : Set (Matrix Nt Nt ℂ)} (hD_sub : ∀ Sx ∈ D, Sx.PosSemidef)
    {crb : Matrix Nt Nt ℂ → ℝ} (hcrb : ConvexOn ℝ D crb) :
    Convex ℝ (crRegion h σSq P D crb) := by
  rintro ⟨r₁, ψ₁⟩ hp₁ ⟨r₂, ψ₂⟩ hp₂ a b ha hb hab
  obtain ⟨S₁, hS₁D, hS₁P, hr₁, hψ₁⟩ := mem_crRegion_iff.mp hp₁
  obtain ⟨S₂, hS₂D, hS₂P, hr₂, hψ₂⟩ := mem_crRegion_iff.mp hp₂
  refine mem_crRegion_iff.mpr ⟨a • S₁ + b • S₂, hcrb.1 hS₁D hS₂D ha hb hab,
    convex_powBudgetSet Nt P hS₁P hS₂P ha hb hab, ?_, ?_⟩
  · have hrate := (concaveOn_multicastRate h hσ).2 (hD_sub S₁ hS₁D) (hD_sub S₂ hS₂D) ha hb hab
    simp only [smul_eq_mul] at hrate
    change a * r₁ + b * r₂ ≤ multicastRate h σSq (a • S₁ + b • S₂)
    dsimp only at hr₁ hr₂
    nlinarith
  · have hc := hcrb.2 hS₁D hS₂D ha hb hab
    simp only [smul_eq_mul] at hc
    change crb (a • S₁ + b • S₂) ≤ a * ψ₁ + b * ψ₂
    dsimp only at hψ₁ hψ₂
    nlinarith

/-- Convexity of Scenario I C-R region `C₁` on `{S_x | S_x.PosDef}`. -/
theorem convex_crRegion₁ [DecidableEq Nt] [Finite K] [Nonempty K] (h : K → Nt → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (P : ℝ) (Nr : ℕ) {σrSq : ℝ} (hσr : 0 ≤ σrSq) (L : ℕ) :
    Convex ℝ (crRegion h σSq P {Sx | Sx.PosDef} (scenarioICRB Nr σrSq L)) :=
  convex_crRegion h hσ P (fun _ hpd ↦ Matrix.PosDef.posSemidef hpd)
    (convexOn_scenarioICRB Nr hσr L)

/-- Equality between the Scenario II C-R region on `{S_x | S_x.PosSemidef ∧ F_ξ(S_x).PosDef}` and
on `{S_x | F_ξ(S_x).PosDef}`, since `powBudgetSet` enforces positive semidefiniteness. -/
theorem crRegion₂_posSemidef_eq {M Nr : Type*} [Fintype M] [DecidableEq M] [Fintype Nr]
    (h : K → Nt → ℂ) (σSq P σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ)
    (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    crRegion h σSq P
      {Sx | Sx.PosSemidef ∧ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef}
      (scenarioIICRB σrSq L Ar dAr At dAt β) =
    crRegion h σSq P
      {Sx | (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef}
      (scenarioIICRB σrSq L Ar dAr At dAt β) := by
  ext p
  simp only [mem_crRegion_iff, Set.mem_ofPred_eq, mem_powBudgetSet_iff]
  exact ⟨fun ⟨Sx, ⟨_, hF⟩, hpow, hr, hψ⟩ ↦ ⟨Sx, hF, hpow, hr, hψ⟩,
    fun ⟨Sx, hF, ⟨hpsd, htr⟩, hr, hψ⟩ ↦ ⟨Sx, ⟨hpsd, hF⟩, ⟨hpsd, htr⟩, hr, hψ⟩⟩

/-- Convexity of Scenario II C-R region `C₂` on `{S_x | S_x.PosSemidef ∧ F_ξ(S_x).PosDef}`. -/
theorem convex_crRegion₂ {M Nr : Type*} [Fintype M] [DecidableEq M] [Fintype Nr]
    [Finite K] [Nonempty K] (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (P : ℝ) (σrSq : ℝ)
    (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    Convex ℝ (crRegion h σSq P
      {Sx | Sx.PosSemidef ∧ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef}
      (scenarioIICRB σrSq L Ar dAr At dAt β)) := by
  have hconv_pd := convexOn_scenarioIICRB (Nt := Nt) (Nr := Nr) σrSq L Ar dAr At dAt β
  have hpsd_conv : Convex ℝ {Sx : Matrix Nt Nt ℂ | Sx.PosSemidef} :=
    fun _ hx _ hy _ _ ha hb _ ↦ (hx.smul ha).add (hy.smul hb)
  have hD : Convex ℝ {Sx : Matrix Nt Nt ℂ |
      Sx.PosSemidef ∧ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef} :=
    hpsd_conv.inter hconv_pd.1
  have hcrb : ConvexOn ℝ {Sx : Matrix Nt Nt ℂ |
      Sx.PosSemidef ∧ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef}
      (scenarioIICRB σrSq L Ar dAr At dAt β) :=
    ⟨hD, fun _ hx _ hy _ _ ha hb hab ↦ hconv_pd.2 hx.2 hy.2 ha hb hab⟩
  exact convex_crRegion h hσ P (fun _ (hx : _ ∧ _) ↦ hx.1) hcrb

/-- Convexity of Scenario II C-R region `C₂` written directly over `{S_x | F_ξ(S_x).PosDef}`. -/
theorem convex_crRegion₂_fimPosDef {M Nr : Type*} [Fintype M] [DecidableEq M] [Fintype Nr]
    [Finite K] [Nonempty K] (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (P : ℝ) (σrSq : ℝ)
    (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    Convex ℝ (crRegion h σSq P
      {Sx | (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef}
      (scenarioIICRB σrSq L Ar dAr At dAt β)) := by
  rw [← crRegion₂_posSemidef_eq]
  exact convex_crRegion₂ h hσ P σrSq L Ar dAr At dAt β

/-- Feasible set of multicast-rate-constrained CRB minimization inside domain `D`:
positive-semidefinite transmit covariances with `R(S_x) ≥ R̄` and `Re(tr(S_x)) ≤ P`. -/
def crbMinFeasible (h : K → Nt → ℂ) (σSq P Rbar : ℝ) (D : Set (Matrix Nt Nt ℂ)) :
    Set (Matrix Nt Nt ℂ) :=
  {Sx ∈ D | Sx ∈ powBudgetSet Nt P ∧ Rbar ≤ multicastRate h σSq Sx}

/-- Definitional expansion of `crbMinFeasible`. -/
lemma crbMinFeasible_def (h : K → Nt → ℂ) (σSq P Rbar : ℝ) (D : Set (Matrix Nt Nt ℂ)) :
    crbMinFeasible h σSq P Rbar D =
      {Sx ∈ D | Sx ∈ powBudgetSet Nt P ∧ Rbar ≤ multicastRate h σSq Sx} := by rfl

@[simp, grind =]
theorem mem_crbMinFeasible_iff {h : K → Nt → ℂ} {σSq P Rbar : ℝ} {D : Set (Matrix Nt Nt ℂ)}
    {Sx : Matrix Nt Nt ℂ} :
    Sx ∈ crbMinFeasible h σSq P Rbar D ↔
      Sx ∈ D ∧ Sx ∈ powBudgetSet Nt P ∧ Rbar ≤ multicastRate h σSq Sx := by rfl

/-- Feasible set of quadratic-gain-constrained CRB minimization inside domain `D`:
positive-semidefinite transmit covariances with `h_k^H S_x h_k ≥ Γ` for all `k` and
`Re(tr(S_x)) ≤ P`. -/
def crbMinRefFeasible (h : K → Nt → ℂ) (P Γ : ℝ) (D : Set (Matrix Nt Nt ℂ)) :
    Set (Matrix Nt Nt ℂ) :=
  {Sx ∈ D | Sx ∈ powBudgetSet Nt P ∧ ∀ k : K, Γ ≤ chanQuad h Sx k}

/-- Definitional expansion of `crbMinRefFeasible`. -/
lemma crbMinRefFeasible_def (h : K → Nt → ℂ) (P Γ : ℝ) (D : Set (Matrix Nt Nt ℂ)) :
    crbMinRefFeasible h P Γ D =
      {Sx ∈ D | Sx ∈ powBudgetSet Nt P ∧ ∀ k : K, Γ ≤ chanQuad h Sx k} := by rfl

@[simp, grind =]
theorem mem_crbMinRefFeasible_iff {h : K → Nt → ℂ} {P Γ : ℝ} {D : Set (Matrix Nt Nt ℂ)}
    {Sx : Matrix Nt Nt ℂ} :
    Sx ∈ crbMinRefFeasible h P Γ D ↔
      Sx ∈ D ∧ Sx ∈ powBudgetSet Nt P ∧ ∀ k : K, Γ ≤ chanQuad h Sx k := by rfl

/-- Exact equality between rate-constrained and quadratic-gain-constrained feasible sets on any
domain `D` when `σ² > 0`. -/
theorem crbMinFeasible_eq_crbMinRefFeasible [Finite K] [Nonempty K] (h : K → Nt → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (P Rbar : ℝ) (D : Set (Matrix Nt Nt ℂ)) :
    crbMinFeasible h σSq P Rbar D = crbMinRefFeasible h P (rateToSNRThreshold σSq Rbar) D := by
  ext Sx
  simp only [crbMinFeasible, crbMinRefFeasible, Set.mem_ofPred_eq, mem_powBudgetSet_iff]
  constructor
  · rintro ⟨hD, ⟨hpsd, htr⟩, hrate⟩
    exact ⟨hD, ⟨hpsd, htr⟩, (multicastRate_ge_iff h hσ hpsd Rbar).mp hrate⟩
  · rintro ⟨hD, ⟨hpsd, htr⟩, hsnr⟩
    exact ⟨hD, ⟨hpsd, htr⟩, (multicastRate_ge_iff h hσ hpsd Rbar).mpr hsnr⟩

/-- Feasibility equivalence between rate-constrained and quadratic-gain-constrained Scenario I CRB
minimization on `{S_x | S_x.PosDef}`. -/
theorem isFeasibleP1_iff_isFeasibleP11 [Finite K] [Nonempty K] (h : K → Nt → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (P Rbar : ℝ) (Sx : Matrix Nt Nt ℂ) :
    Sx ∈ crbMinFeasible h σSq P Rbar {S | S.PosDef} ↔
      Sx ∈ crbMinRefFeasible h P (rateToSNRThreshold σSq Rbar) {S | S.PosDef} := by
  rw [crbMinFeasible_eq_crbMinRefFeasible h hσ P Rbar]

/-- Global optimality equivalence between rate-constrained `scenarioICRB` minimization and
quadratic-gain-constrained `invTraceC` minimization when `(Nr * σ_r² / L) > 0`. -/
theorem isMinOn_P1_iff_isMinOn_P11 [DecidableEq Nt] [Finite K] [Nonempty K] (h : K → Nt → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (P Rbar : ℝ) (Nr : ℕ) (σrSq : ℝ) (L : ℕ)
    (hcoeff : 0 < (Nr : ℝ) * σrSq / (L : ℝ)) (Sx : Matrix Nt Nt ℂ) :
    IsMinOn (scenarioICRB Nr σrSq L) (crbMinFeasible h σSq P Rbar {S | S.PosDef}) Sx ↔
      IsMinOn invTraceC
        (crbMinRefFeasible h P (rateToSNRThreshold σSq Rbar) {S | S.PosDef}) Sx := by
  rw [crbMinFeasible_eq_crbMinRefFeasible h hσ P Rbar]
  simp only [isMinOn_iff, scenarioICRB_def]
  constructor
  · intro hmin S hS
    exact (mul_le_mul_iff_right₀ hcoeff).mp (hmin S hS)
  · intro hmin S hS
    exact mul_le_mul_of_nonneg_left (hmin S hS) hcoeff.le

/-- Feasibility equivalence between rate-constrained and quadratic-gain-constrained Scenario II CRB
minimization on `{S_x | F_ξ(S_x).PosDef}`. -/
theorem isFeasibleP2_iff_isFeasibleP21 {M Nr : Type*} [Fintype M] [DecidableEq M]
    [Fintype Nr] [Finite K] [Nonempty K] (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (P Rbar : ℝ) (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ)
    (β : M → ℂ) (Sx : Matrix Nt Nt ℂ) :
    Sx ∈ crbMinFeasible h σSq P Rbar
        {S | (scenarioIIFIM σrSq L Ar dAr At dAt β S).PosDef} ↔
      Sx ∈ crbMinRefFeasible h P (rateToSNRThreshold σSq Rbar)
        {S | (scenarioIIFIM σrSq L Ar dAr At dAt β S).PosDef} := by
  rw [crbMinFeasible_eq_crbMinRefFeasible h hσ P Rbar]

/-- Global optimality equivalence between rate-constrained and quadratic-gain-constrained
Scenario II CRB minimization on `{S_x | F_ξ(S_x).PosDef}`. -/
theorem isMinOn_P2_iff_isMinOn_P21 {M Nr : Type*} [Fintype M] [DecidableEq M]
    [Fintype Nr] [Finite K] [Nonempty K] (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (P Rbar : ℝ) (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ)
    (β : M → ℂ) (Sx : Matrix Nt Nt ℂ) :
    IsMinOn (scenarioIICRB σrSq L Ar dAr At dAt β)
      (crbMinFeasible h σSq P Rbar
        {S | (scenarioIIFIM σrSq L Ar dAr At dAt β S).PosDef}) Sx ↔
      IsMinOn (scenarioIICRB σrSq L Ar dAr At dAt β)
        (crbMinRefFeasible h P (rateToSNRThreshold σSq Rbar)
          {S | (scenarioIIFIM σrSq L Ar dAr At dAt β S).PosDef}) Sx := by
  rw [crbMinFeasible_eq_crbMinRefFeasible h hσ P Rbar]

/-- Any optimal solution `S_x` of rate-constrained CRB minimization yields a weakly Pareto-efficient
point `(R̄, crb S_x)` (in minimization sense on `(-R, crb)`) of `crRegion`. -/
theorem isWeaklyEfficient_crRegion_of_isMinOn_crb (h : K → Nt → ℂ) (σSq P Rbar : ℝ)
    (D : Set (Matrix Nt Nt ℂ)) (crb : Matrix Nt Nt ℂ → ℝ) {Sx : Matrix Nt Nt ℂ}
    (hfeas : Sx ∈ crbMinFeasible h σSq P Rbar D)
    (hmin : IsMinOn crb (crbMinFeasible h σSq P Rbar D) Sx) :
    Multiobjective.IsWeaklyEfficient (crRegion h σSq P D crb)
      (fun p : ℝ × ℝ ↦ ![ -p.1, p.2 ]) (Rbar, crb Sx) := by
  refine Multiobjective.isWeaklyEfficient_iff.mpr
    ⟨mem_crRegion_iff.mpr ⟨Sx, hfeas.1, hfeas.2.1, hfeas.2.2, le_rfl⟩, ?_⟩
  rintro ⟨r', ψ'⟩ hp' hdom
  obtain ⟨S', hS'D, hS'P, hr', hψ'⟩ := mem_crRegion_iff.mp hp'
  rw [Multiobjective.stronglyDominates_fin_two] at hdom
  have h1 : Rbar < r' := by simpa using hdom.1
  have h2 : ψ' < crb Sx := by simpa using hdom.2
  have hS'feas : S' ∈ crbMinFeasible h σSq P Rbar D := ⟨hS'D, hS'P, h1.le.trans hr'⟩
  have hle : crb Sx ≤ crb S' := hmin hS'feas
  dsimp only at hψ'
  linarith

/-- If no feasible covariance with `crb S' ≤ crb S_x` exceeds `R̄`, any minimizing CRB solution
`S_x` yields a strongly Pareto-efficient point `(R̄, crb S_x)` on `crRegion`. -/
theorem isEfficient_crRegion_of_isMinOn_crb (h : K → Nt → ℂ) (σSq P Rbar : ℝ)
    (D : Set (Matrix Nt Nt ℂ)) (crb : Matrix Nt Nt ℂ → ℝ) {Sx : Matrix Nt Nt ℂ}
    (hfeas : Sx ∈ crbMinFeasible h σSq P Rbar D)
    (hmaxRate : ∀ S' ∈ D, S' ∈ powBudgetSet Nt P → crb S' ≤ crb Sx →
      multicastRate h σSq S' ≤ Rbar)
    (hmin : IsMinOn crb (crbMinFeasible h σSq P Rbar D) Sx) :
    Multiobjective.IsEfficient (crRegion h σSq P D crb)
      (fun p : ℝ × ℝ ↦ ![ -p.1, p.2 ]) (Rbar, crb Sx) := by
  refine Multiobjective.isEfficient_iff.mpr
    ⟨mem_crRegion_iff.mpr ⟨Sx, hfeas.1, hfeas.2.1, hfeas.2.2, le_rfl⟩, ?_⟩
  rintro ⟨r', ψ'⟩ hp' hlt
  obtain ⟨S', hS'D, hS'P, hr', hψ'⟩ := mem_crRegion_iff.mp hp'
  rcases hlt with ⟨hle, hne⟩
  have hr_ge : Rbar ≤ r' := by simpa using hle (0 : Fin 2)
  have hψ_le : ψ' ≤ crb Sx := by simpa using hle (1 : Fin 2)
  dsimp only at hr' hψ'
  rcases lt_or_eq_of_le hr_ge with hr_lt | hr_eq
  · have hS'feas : S' ∈ crbMinFeasible h σSq P Rbar D := ⟨hS'D, hS'P, hr_lt.le.trans hr'⟩
    have hmin' : crb Sx ≤ crb S' := hmin hS'feas
    have hrate' := hmaxRate S' hS'D hS'P (hψ'.trans hψ_le)
    linarith
  · have hS'feas : S' ∈ crbMinFeasible h σSq P Rbar D := ⟨hS'D, hS'P, hr_eq ▸ hr'⟩
    have hmin' : crb Sx ≤ crb S' := hmin hS'feas
    have hcrb_eq : ψ' = crb Sx := le_antisymm hψ_le (hmin'.trans hψ')
    apply hne
    intro i; fin_cases i
    · simp [hr_eq]
    · simp [hcrb_eq]

/-- Any rate-maximizing feasible covariance `S_x` on `D ∩ powBudgetSet Nt P` yields a weakly
Pareto-efficient communication-corner point `(R(S_x), crb S_x)` of `crRegion`. -/
theorem isWeaklyEfficient_crRegion_of_isMaxOn_rate (h : K → Nt → ℂ) (σSq P : ℝ)
    (D : Set (Matrix Nt Nt ℂ)) (crb : Matrix Nt Nt ℂ → ℝ) {Sx : Matrix Nt Nt ℂ}
    (hD : Sx ∈ D) (hP : Sx ∈ powBudgetSet Nt P)
    (hmax : ∀ S' ∈ D, S' ∈ powBudgetSet Nt P → multicastRate h σSq S' ≤ multicastRate h σSq Sx) :
    Multiobjective.IsWeaklyEfficient (crRegion h σSq P D crb)
      (fun p : ℝ × ℝ ↦ ![ -p.1, p.2 ]) (multicastRate h σSq Sx, crb Sx) := by
  refine Multiobjective.isWeaklyEfficient_iff.mpr
    ⟨mem_crRegion_iff.mpr ⟨Sx, hD, hP, le_rfl, le_rfl⟩, ?_⟩
  rintro ⟨r', ψ'⟩ hp' hdom
  obtain ⟨S', hS'D, hS'P, hr', _⟩ := mem_crRegion_iff.mp hp'
  rw [Multiobjective.stronglyDominates_fin_two] at hdom
  have hlt : multicastRate h σSq Sx < r' := by simpa using hdom.1
  have hle := hmax S' hS'D hS'P
  dsimp only at hr'
  linarith

/-- If `S_x ∈ D ∩ powBudgetSet Nt P` attains `multicastCapacity` on `powBudgetSet Nt P`, then
`(multicastCapacity h σSq P, crb S_x)` is a weakly Pareto-efficient corner point of `crRegion`. -/
theorem isWeaklyEfficient_crRegion_multicastCapacity (h : K → Nt → ℂ) (σSq P : ℝ)
    (D : Set (Matrix Nt Nt ℂ)) (crb : Matrix Nt Nt ℂ → ℝ) {Sx : Matrix Nt Nt ℂ}
    (hD : Sx ∈ D) (hP : Sx ∈ powBudgetSet Nt P)
    (hmax : IsMaxOn (multicastRate h σSq) (powBudgetSet Nt P) Sx) :
    Multiobjective.IsWeaklyEfficient (crRegion h σSq P D crb)
      (fun p : ℝ × ℝ ↦ ![ -p.1, p.2 ]) (multicastCapacity h σSq P, crb Sx) := by
  rw [multicastCapacity_eq_of_isMaxOn h σSq P hP hmax]
  exact isWeaklyEfficient_crRegion_of_isMaxOn_rate h σSq P D crb hD hP fun _ _ hS'P ↦ hmax hS'P

/-- If `S_x` maximizes `multicastRate` on `D ∩ powBudgetSet Nt P` and minimizes `crb` among all
rate-maximizing feasible covariances, `(R(S_x), crb S_x)` is strongly Pareto-efficient on
`crRegion`. -/
theorem isEfficient_crRegion_of_isMaxOn_rate (h : K → Nt → ℂ) (σSq P : ℝ)
    (D : Set (Matrix Nt Nt ℂ)) (crb : Matrix Nt Nt ℂ → ℝ) {Sx : Matrix Nt Nt ℂ}
    (hD : Sx ∈ D) (hP : Sx ∈ powBudgetSet Nt P)
    (hmax : ∀ S' ∈ D, S' ∈ powBudgetSet Nt P → multicastRate h σSq S' ≤ multicastRate h σSq Sx)
    (hmin_crb : ∀ S' ∈ D, S' ∈ powBudgetSet Nt P →
      multicastRate h σSq Sx ≤ multicastRate h σSq S' → crb Sx ≤ crb S') :
    Multiobjective.IsEfficient (crRegion h σSq P D crb)
      (fun p : ℝ × ℝ ↦ ![ -p.1, p.2 ]) (multicastRate h σSq Sx, crb Sx) :=
  isEfficient_crRegion_of_isMinOn_crb h σSq P (multicastRate h σSq Sx) D crb
    ⟨hD, hP, le_rfl⟩ (fun S' hS'D hS'P _ ↦ hmax S' hS'D hS'P)
    (fun S' ⟨hS'D, hS'P, hr'⟩ ↦ hmin_crb S' hS'D hS'P hr')

/-- Any unconstrained CRB-minimizing covariance `S_x` on `D ∩ powBudgetSet Nt P` yields a weakly
Pareto-efficient sensing-corner point `(R(S_x), crb S_x)` of `crRegion`. -/
theorem isWeaklyEfficient_crRegion_of_isMinOn_sensing (h : K → Nt → ℂ) (σSq P : ℝ)
    (D : Set (Matrix Nt Nt ℂ)) (crb : Matrix Nt Nt ℂ → ℝ) {Sx : Matrix Nt Nt ℂ}
    (hD : Sx ∈ D) (hP : Sx ∈ powBudgetSet Nt P)
    (hmin : IsMinOn crb (D ∩ powBudgetSet Nt P) Sx) :
    Multiobjective.IsWeaklyEfficient (crRegion h σSq P D crb)
      (fun p : ℝ × ℝ ↦ ![ -p.1, p.2 ]) (multicastRate h σSq Sx, crb Sx) := by
  refine Multiobjective.isWeaklyEfficient_iff.mpr
    ⟨mem_crRegion_iff.mpr ⟨Sx, hD, hP, le_rfl, le_rfl⟩, ?_⟩
  rintro ⟨r', ψ'⟩ hp' hdom
  obtain ⟨S', hS'D, hS'P, _, hψ'⟩ := mem_crRegion_iff.mp hp'
  rw [Multiobjective.stronglyDominates_fin_two] at hdom
  have hlt : ψ' < crb Sx := by simpa using hdom.2
  have hle : crb Sx ≤ crb S' := hmin ⟨hS'D, hS'P⟩
  dsimp only at hψ'
  linarith

/-- If `S_x` minimizes `crb` on `D ∩ powBudgetSet Nt P` and maximizes `multicastRate` among all
CRB-minimizing feasible covariances, `(R(S_x), crb S_x)` is strongly Pareto-efficient on
`crRegion`. -/
theorem isEfficient_crRegion_of_isMinOn_sensing (h : K → Nt → ℂ) (σSq P : ℝ)
    (D : Set (Matrix Nt Nt ℂ)) (crb : Matrix Nt Nt ℂ → ℝ) {Sx : Matrix Nt Nt ℂ}
    (hD : Sx ∈ D) (hP : Sx ∈ powBudgetSet Nt P)
    (hmin : IsMinOn crb (D ∩ powBudgetSet Nt P) Sx)
    (hmax_rate : ∀ S' ∈ D, S' ∈ powBudgetSet Nt P → crb S' ≤ crb Sx →
      multicastRate h σSq S' ≤ multicastRate h σSq Sx) :
    Multiobjective.IsEfficient (crRegion h σSq P D crb)
      (fun p : ℝ × ℝ ↦ ![ -p.1, p.2 ]) (multicastRate h σSq Sx, crb Sx) :=
  isEfficient_crRegion_of_isMinOn_crb h σSq P (multicastRate h σSq Sx) D crb
    ⟨hD, hP, le_rfl⟩ hmax_rate (fun _ ⟨hS'D, hS'P, _⟩ ↦ hmin ⟨hS'D, hS'P⟩)

end ProblemFormulation

section Isotropic

/-- Isotropic transmit covariance `S_x^{sen,1} = (P / N_t) I_{N_t}`. -/
def isotropicCov (Nt : Type*) [Fintype Nt] [DecidableEq Nt] (P : ℝ) : Matrix Nt Nt ℂ :=
  ((P / (Fintype.card Nt : ℝ) : ℝ) : ℂ) • (1 : Matrix Nt Nt ℂ)

/-- Definitional expansion of `isotropicCov`. -/
lemma isotropicCov_def (Nt : Type*) [Fintype Nt] [DecidableEq Nt] (P : ℝ) :
    isotropicCov Nt P = ((P / (Fintype.card Nt : ℝ) : ℝ) : ℂ) • (1 : Matrix Nt Nt ℂ) := by rfl

section
variable {Nt : Type*} [Fintype Nt] [DecidableEq Nt]

/-- When `P > 0` and `Nt` is nonempty, `isotropicCov Nt P` is positive definite. -/
theorem isotropicCov_posDef [Nonempty Nt] {P : ℝ} (hP : 0 < P) :
    (isotropicCov Nt P).PosDef := by
  have hN : (0 : ℝ) < (Fintype.card Nt : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [isotropicCov_def, Complex.coe_smul]
  exact Matrix.PosDef.one.smul (div_pos hP hN)

/-- Trace of `isotropicCov Nt P` equals `P` when `Nt` is nonempty. -/
theorem isotropicCov_trace_re [Nonempty Nt] (P : ℝ) :
    (isotropicCov Nt P).trace.re = P := by
  have hN : (Fintype.card Nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isotropicCov_def, trace_smul, trace_one, smul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp [hN]

/-- Inverse trace of `isotropicCov Nt P` equals `|N_t|² / P` when `P > 0` and `Nt` is nonempty. -/
theorem invTraceC_isotropicCov [Nonempty Nt] {P : ℝ} (hP : 0 < P) :
    invTraceC (isotropicCov Nt P) = (Fintype.card Nt : ℝ) ^ 2 / P := by
  have hcard : (0 : ℝ) < (Fintype.card Nt : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have heq : isotropicCov Nt P =
      Matrix.diagonal fun _ : Nt ↦ ((P / (Fintype.card Nt : ℝ) : ℝ) : ℂ) := by
    ext i j; simp [isotropicCov_def, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  rw [heq, invTraceC_diagonal fun _ ↦ div_pos hP hcard, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, inv_div]
  field_simp [hP.ne', hcard.ne']

private lemma posDef_invTraceC_eq_sum_inv_eigenvalues {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) :
    invTraceC Sx = ∑ i : Nt, (hSx.isHermitian.eigenvalues i)⁻¹ := by
  let U : unitaryGroup Nt ℂ := hSx.isHermitian.eigenvectorUnitary
  have hdiag : (U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ) =
      Matrix.diagonal fun i ↦ (hSx.isHermitian.eigenvalues i : ℂ) := by
    have hU1 : (U : Matrix Nt Nt ℂ)ᴴ * (U : Matrix Nt Nt ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).1
    conv_lhs =>
      rw [show Sx = (U : Matrix Nt Nt ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hSx.isHermitian.eigenvalues) *
          (U : Matrix Nt Nt ℂ)ᴴ by
        simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
          hSx.isHermitian.spectral_theorem]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix Nt Nt ℂ)ᴴ (U : Matrix Nt Nt ℂ),
      hU1, Matrix.one_mul, Matrix.mul_one, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
  rw [← invTraceC_conj_unitary U Sx, hdiag, invTraceC_diagonal hSx.eigenvalues_pos]

private lemma invTraceC_isotropicCov_le [Nonempty Nt] {P : ℝ} (hP : 0 < P)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) (hPow : Sx.trace.re ≤ P) :
    invTraceC (isotropicCov Nt P) ≤ invTraceC Sx := by
  have hlam_pos : ∀ i : Nt, 0 < hSx.isHermitian.eigenvalues i := hSx.eigenvalues_pos
  have htr_eq : Sx.trace.re = ∑ i : Nt, hSx.isHermitian.eigenvalues i := by
    rw [hSx.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hcs : ((Fintype.card Nt : ℝ)) ^ 2 ≤
      (∑ i : Nt, hSx.isHermitian.eigenvalues i) *
        (∑ i : Nt, (hSx.isHermitian.eigenvalues i)⁻¹) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Nt)
      (fun i ↦ Real.sqrt (hSx.isHermitian.eigenvalues i))
      (fun i ↦ Real.sqrt (hSx.isHermitian.eigenvalues i)⁻¹)
    have h1 : ∑ i : Nt, Real.sqrt (hSx.isHermitian.eigenvalues i) *
          Real.sqrt (hSx.isHermitian.eigenvalues i)⁻¹ = (Fintype.card Nt : ℝ) := by
      calc ∑ i : Nt, Real.sqrt (hSx.isHermitian.eigenvalues i) *
              Real.sqrt (hSx.isHermitian.eigenvalues i)⁻¹
          = ∑ _ : Nt, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [← Real.sqrt_mul (hlam_pos i).le, mul_inv_cancel₀ (hlam_pos i).ne', Real.sqrt_one]
        _ = (Fintype.card Nt : ℝ) := by simp
    have h2 : ∑ i : Nt, Real.sqrt (hSx.isHermitian.eigenvalues i) ^ 2 =
        ∑ i : Nt, hSx.isHermitian.eigenvalues i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hlam_pos i).le
    have h3 : ∑ i : Nt, Real.sqrt (hSx.isHermitian.eigenvalues i)⁻¹ ^ 2 =
        ∑ i : Nt, (hSx.isHermitian.eigenvalues i)⁻¹ :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (inv_nonneg.mpr (hlam_pos i).le)
    rwa [h1, h2, h3] at hsq
  rw [invTraceC_isotropicCov hP, posDef_invTraceC_eq_sum_inv_eigenvalues hSx, div_le_iff₀ hP]
  calc (Fintype.card Nt : ℝ) ^ 2
      ≤ (∑ i : Nt, hSx.isHermitian.eigenvalues i) *
          (∑ i : Nt, (hSx.isHermitian.eigenvalues i)⁻¹) := hcs
    _ ≤ P * (∑ i : Nt, (hSx.isHermitian.eigenvalues i)⁻¹) :=
        mul_le_mul_of_nonneg_right (htr_eq ▸ hPow)
          (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hlam_pos i).le)
    _ = (∑ i : Nt, (hSx.isHermitian.eigenvalues i)⁻¹) * P := mul_comm _ _

/-- Without a rate constraint, isotropic transmission `(P / N_t) I` minimizes `scenarioICRB` over
all positive-definite matrices satisfying `Re(tr(S_x)) ≤ P`. -/
theorem isotropicCov_optimal_scenarioI [Nonempty Nt] {P : ℝ} (hP : 0 < P)
    (Nr : ℕ) {σrSq : ℝ} (hσr : 0 ≤ σrSq) (L : ℕ)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) (hPow : Sx.trace.re ≤ P) :
    scenarioICRB Nr σrSq L (isotropicCov Nt P) ≤ scenarioICRB Nr σrSq L Sx := by
  have hc : 0 ≤ (Nr : ℝ) * σrSq / (L : ℝ) := by positivity
  rw [scenarioICRB_def, scenarioICRB_def]
  exact mul_le_mul_of_nonneg_left (invTraceC_isotropicCov_le hP hSx hPow) hc

/-- Uniqueness characterization of isotropic covariance: for `P > 0` and any positive-definite
`S_x` with `Re(tr(S_x)) ≤ P`, `invTraceC S_x = |N_t|² / P` holds iff `S_x = isotropicCov Nt P`. -/
theorem invTraceC_eq_iff_eq_isotropicCov [Nonempty Nt] {P : ℝ} (hP : 0 < P)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) (hPow : Sx.trace.re ≤ P) :
    invTraceC Sx = (Fintype.card Nt : ℝ) ^ 2 / P ↔ Sx = isotropicCov Nt P := by
  refine ⟨fun hinv ↦ ?_, fun h ↦ h ▸ invTraceC_isotropicCov hP⟩
  let N : ℝ := Fintype.card Nt
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := P / N
  let d : Nt → ℝ := hSx.isHermitian.eigenvalues
  have hd_pos : ∀ i : Nt, 0 < d i := hSx.eigenvalues_pos
  have htr_eq : Sx.trace.re = ∑ i : Nt, d i := by
    rw [hSx.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hinv_eq : invTraceC Sx = ∑ i : Nt, (d i)⁻¹ := posDef_invTraceC_eq_sum_inv_eigenvalues hSx
  have hsum_sq : ∑ i : Nt, (d i - c) ^ 2 / d i =
      Sx.trace.re - 2 * P + c ^ 2 * invTraceC Sx := by
    have hterm : ∀ i : Nt, (d i - c) ^ 2 / d i = d i - 2 * c + c ^ 2 * (d i)⁻¹ := fun i ↦ by
      field_simp [(hd_pos i).ne']
      ring
    have h1 : ∑ i : Nt, (d i - c) ^ 2 / d i =
        (∑ i : Nt, d i) - N * (2 * c) + c ^ 2 * ∑ i : Nt, (d i)⁻¹ := by
      simp_rw [hterm, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
      dsimp [N]
      ring
    have hNc : N * (2 * c) = 2 * P := by dsimp [c]; field_simp [hN.ne']
    rw [h1, ← htr_eq, ← hinv_eq, hNc]
  have hc_inv : c ^ 2 * invTraceC Sx = P := by
    rw [hinv]; dsimp [c, N]; field_simp [hP.ne', hN.ne']
  have hsum_nonpos : ∑ i : Nt, (d i - c) ^ 2 / d i ≤ 0 := by
    linarith [hsum_sq, hc_inv, hPow]
  have hsum_zero : ∑ i : Nt, (d i - c) ^ 2 / d i = 0 :=
    le_antisymm hsum_nonpos
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hd_pos i).le)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ div_nonneg (sq_nonneg (d i - c)) (hd_pos i).le)).mp hsum_zero
  have hd_eq : ∀ i : Nt, d i = c := fun i ↦ by
    have hi := hall i (Finset.mem_univ i)
    rw [div_eq_zero_iff] at hi
    rcases hi with hsq | hd0
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact absurd hd0 (hd_pos i).ne'
  let U : unitaryGroup Nt ℂ := hSx.isHermitian.eigenvectorUnitary
  have hU_mul : (U : Matrix Nt Nt ℂ) * (U : Matrix Nt Nt ℂ)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).2
  have hspec : Sx = (U : Matrix Nt Nt ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ d) * (U : Matrix Nt Nt ℂ)ᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hSx.isHermitian.spectral_theorem
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ d) = (c : ℂ) • (1 : Matrix Nt Nt ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Function.comp_def, hd_eq i]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hspec, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul, isotropicCov_def]

/-- Equality characterization of `isotropicCov Nt P` for `scenarioICRB` when
`0 < (Nr * σ_r² / L)`. -/
theorem scenarioICRB_eq_iff_eq_isotropicCov [Nonempty Nt] {P : ℝ} (hP : 0 < P)
    {Nr : ℕ} {σrSq : ℝ} {L : ℕ} (hcoeff : 0 < (Nr : ℝ) * σrSq / (L : ℝ))
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) (hPow : Sx.trace.re ≤ P) :
    scenarioICRB Nr σrSq L Sx = scenarioICRB Nr σrSq L (isotropicCov Nt P) ↔
      Sx = isotropicCov Nt P := by
  rw [scenarioICRB_def, scenarioICRB_def, mul_eq_mul_left_iff, invTraceC_isotropicCov hP,
    or_iff_left hcoeff.ne']
  exact invTraceC_eq_iff_eq_isotropicCov hP hSx hPow

/-- Strict Pareto efficiency of the isotropic sensing-corner point
`(R(isotropicCov Nt P), CRB₁(isotropicCov Nt P))` on the Scenario I C-R region when `P > 0` and
`(Nr * σ_r² / L) > 0`. -/
theorem isotropicCov_isEfficient_crRegion₁ {K : Type*} [Nonempty Nt]
    (h : K → Nt → ℂ) (σSq : ℝ) {P : ℝ} (hP : 0 < P)
    {Nr : ℕ} {σrSq : ℝ} {L : ℕ} (hcoeff : 0 < (Nr : ℝ) * σrSq / (L : ℝ)) :
    Multiobjective.IsEfficient
      (crRegion h σSq P {Sx | Sx.PosDef} (scenarioICRB Nr σrSq L))
      (fun p : ℝ × ℝ ↦ ![ -p.1, p.2 ])
      (multicastRate h σSq (isotropicCov Nt P),
        scenarioICRB Nr σrSq L (isotropicCov Nt P)) := by
  have hiso_pd : (isotropicCov Nt P).PosDef := isotropicCov_posDef hP
  have hiso_pow : isotropicCov Nt P ∈ powBudgetSet Nt P :=
    ⟨hiso_pd.posSemidef, (isotropicCov_trace_re P).le⟩
  have hmin : IsMinOn (scenarioICRB Nr σrSq L)
      ({Sx | Sx.PosDef} ∩ powBudgetSet Nt P) (isotropicCov Nt P) := by
    rw [isMinOn_iff]
    rintro S' ⟨hS'pd, _, hS'tr⟩
    rw [scenarioICRB_def, scenarioICRB_def]
    exact mul_le_mul_of_nonneg_left (invTraceC_isotropicCov_le hP hS'pd hS'tr) hcoeff.le
  refine isEfficient_crRegion_of_isMinOn_sensing h σSq P {Sx | Sx.PosDef}
    (scenarioICRB Nr σrSq L) hiso_pd hiso_pow hmin fun S' hS'pd hS'pow hcrb_le ↦ ?_
  have hcrb_eq : scenarioICRB Nr σrSq L S' = scenarioICRB Nr σrSq L (isotropicCov Nt P) :=
    le_antisymm hcrb_le (hmin ⟨hS'pd, hS'pow⟩)
  rw [(scenarioICRB_eq_iff_eq_isotropicCov hP hcoeff hS'pd hS'pow.2).mp hcrb_eq]

end
end Isotropic

end Papers.arxiv_2307_11337
