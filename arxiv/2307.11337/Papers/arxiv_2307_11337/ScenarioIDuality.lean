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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2307_11337.SystemModel

import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.Optimization.Conic.HermitianSemidefinite
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.PosDef

/-!
# Lagrangian Duality and Spectral Lemmas for Scenario I Multicast ISAC

Formalization of the Lagrangian formulation `(55)–(57)` and Lemmas 2–5 with Appendices A–B
(`arXiv:2307.11337v1`, `MulticastISACDraftarxiv.tex`) of Ren et al., *Fundamental CRB-Rate
Tradeoff in Multi-Antenna ISAC Systems with Information Multicasting and Multi-Target Sensing*,
under standard Lean axioms.

## Main declarations

- `weightedChannelMat`, `dualChannelMat`, `p11Lagrangian`, `p11Dual`, `dualFeasibleSet`,
  `p11Lagrangian_eq`, `p11Dual_le_invTraceC`: Lagrangian, dual function, and weak duality.
- `dualChannelMat_posSemidef_of_bddBelow`, `bddBelow_p11Lagrangian_iff_posSemidef`: dual
  boundedness characterization.
- `ohnoGiannakis_ineq`, `ohnoGiannakis_eq_iff_isDiag`, `lemma5_singular_psd_counterexample`:
  positive-definite Ohno–Giannakis inequality, diagonal equality characterization, and singular
  positive-semidefinite counterexample.
- `p11Dual_eq_of_posSemidef`, `p11Lagrangian_minimizer_of_posDef`,
  `p11Lagrangian_eq_p11Dual_iff`, `not_attained_p11Dual_of_not_posDef`,
  `appB_conjTranspose_order_counterexample`: spectral evaluation of the dual function, unique
  positive-definite Lagrangian minimizer, singular non-attainment, and conjugation counterexample.
- `convex_dualFeasibleSet`, `concaveOn_p11Dual`, `convexOn_neg_p11Dual`,
  `p11Dual_supergradient`, `neg_p11Dual_subgradient`, `p11Dual_supergradient_of_posDef`,
  `neg_p11Dual_subgradient_of_posDef`: dual feasible convexity, dual objective concavity, and
  explicit objective supergradient and subgradient formulas.
- `minEigChannelMat`, `concaveOn_minEigChannelMat`, `neg_minEigChannelMat_subgradient`:
  minimum-eigenvalue concavity and PSD constraint subgradient.

## Source correspondence

- `MulticastISACDraftarxiv.tex` (`arXiv:2307.11337v1`):
  - Appendix A, Eq. `(55)`–`(56)` (`\label{eq:dual function}`): `p11Lagrangian`, `p11Dual`,
    `p11Lagrangian_eq`, `p11Dual_le_invTraceC`.
  - Appendix A, Lemma 2 and `(D1.1)` Eq. `(57a)`–`(57b)` (`\label{eq:Amatrix}`,
    `\label{eq:nonnegative}`): `dualChannelMat_posSemidef_of_bddBelow`,
    `bddBelow_p11Lagrangian_iff_posSemidef`, `dualFeasibleSet`.
  - Appendix A, Lemma 3 Eq. `(58)` (`\label{lemma1}`, `\label{eq:opt:Sx}`) and Appendix B
    Eq. `(61)`–`(63)`: `p11Dual_eq_of_unitary_evd`, `p11Dual_eq_of_posSemidef`,
    `p11MinimizerMat`, `p11Lagrangian_minimizer_of_posDef`, `p11Lagrangian_eq_p11Dual_iff`,
    `not_attained_p11Dual_of_not_posDef`.
  - Appendix A (`MulticastISACDraftarxiv.tex:1925–1942`): `convex_dualFeasibleSet`,
    `concaveOn_p11Dual`, `convexOn_neg_p11Dual`, `p11Dual_supergradient`,
    `neg_p11Dual_subgradient`, `p11Dual_supergradient_of_posDef`,
    `neg_p11Dual_subgradient_of_posDef`.
  - Appendix A, Lemma 4 Eq. `(59)`: `minEigChannelMat`, `concaveOn_minEigChannelMat`,
    `convexOn_neg_minEigChannelMat`, `exists_unit_minEigenvector_dualChannelMat`,
    `minEigChannelMat_supergradient`, `neg_minEigChannelMat_subgradient`.
  - Appendix B, Lemma 5 Eq. `(60)`: `ohnoGiannakis_ineq`, `ohnoGiannakis_eq_iff_isDiag`.

## Formalization notes

- Lemma 5 (Eq. `(60)`) states the inverse-trace diagonal inequality on positive-semidefinite
  matrices without assuming strict positive definiteness; `lemma5_singular_psd_counterexample`
  shows that singular PSD matrices with positive diagonal violate the inequality even under the
  Moore–Penrose pseudoinverse, and `ohnoGiannakis_ineq` proves the sharp statement on `PosDef`.
- Lemma 3 (Eq. `(58)`) writes `τ_i → +∞` as an attained solution when `rank(A) < N_t`;
  `p11Dual_eq_of_posSemidef` evaluates the infimum rigorously and
  `not_attained_p11Dual_of_not_posDef` shows no positive-definite matrix attains it when `A` is
  singular.
- Appendix B (`MulticastISACDraftarxiv.tex:2022`, after Eq. `(63)`) writes `Uᴴ Σ U` in place of
  `U Σ Uᴴ`; `appB_conjTranspose_order_counterexample` exhibits a `Fin 2` instance where `Uᴴ Σ U`
  strictly fails to minimize the Lagrangian.
-/

public section

noncomputable section

open Complex Matrix
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

namespace Papers.arxiv_2307_11337

/-! ### Section 1: Lagrangian, Dual Channel Matrix, and Dual Function -/

section LagrangianDefs

variable {Nt K : Type*}

/-- Weighted sum of rank-one communication channel matrices `∑ k, μ k • (h_k h_k^H)`. -/
def weightedChannelMat [Fintype K] (h : K → Nt → ℂ) (μ : K → ℝ) : Matrix Nt Nt ℂ :=
  ∑ k : K, (μ k : ℂ) • Matrix.vecMulVec (h k) (star (h k))

/-- Dual channel matrix `A(λ, μ) = λ I - ∑ k, μ_k h_k h_k^H`. -/
def dualChannelMat [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ) (lam : ℝ) (μ : K → ℝ) :
    Matrix Nt Nt ℂ :=
  (lam : ℂ) • (1 : Matrix Nt Nt ℂ) - weightedChannelMat h μ

/-- Lagrangian function `L(S_x, λ, μ)` for the multicast-rate-constrained CRB problem. -/
def p11Lagrangian [Fintype Nt] [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ) (P Γ : ℝ)
    (Sx : Matrix Nt Nt ℂ) (lam : ℝ) (μ : K → ℝ) : ℝ :=
  invTraceC Sx + Γ * ∑ k : K, μ k + ((dualChannelMat h lam μ * Sx).trace).re - lam * P

/-- Dual function `g(λ, μ) = inf_{S_x ≻ 0} L(S_x, λ, μ)` over positive-definite covariances. -/
def p11Dual [Fintype Nt] [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ) (P Γ : ℝ)
    (lam : ℝ) (μ : K → ℝ) : ℝ :=
  sInf ((fun Sx ↦ p11Lagrangian h P Γ Sx lam μ) '' {Sx : Matrix Nt Nt ℂ | Sx.PosDef})

/-- Dual feasible region `{(λ, μ) | λ ≥ 0, μ ≥ 0, A(λ, μ) ⪰ 0}`. -/
def dualFeasibleSet [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ) : Set (ℝ × (K → ℝ)) :=
  {p | 0 ≤ p.1 ∧ (∀ k, 0 ≤ p.2 k) ∧ (dualChannelMat h p.1 p.2).PosSemidef}

lemma weightedChannelMat_def [Fintype K] (h : K → Nt → ℂ) (μ : K → ℝ) :
    weightedChannelMat h μ = ∑ k : K, (μ k : ℂ) • Matrix.vecMulVec (h k) (star (h k)) := by rfl

lemma dualChannelMat_def [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ) (lam : ℝ) (μ : K → ℝ) :
    dualChannelMat h lam μ =
      (lam : ℂ) • (1 : Matrix Nt Nt ℂ) -
        ∑ k : K, (μ k : ℂ) • Matrix.vecMulVec (h k) (star (h k)) := by rfl

lemma p11Lagrangian_def [Fintype Nt] [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ) (P Γ : ℝ)
    (Sx : Matrix Nt Nt ℂ) (lam : ℝ) (μ : K → ℝ) :
    p11Lagrangian h P Γ Sx lam μ =
      invTraceC Sx + Γ * ∑ k : K, μ k + ((dualChannelMat h lam μ * Sx).trace).re - lam * P := by
  rfl

lemma p11Dual_def [Fintype Nt] [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ) (P Γ : ℝ)
    (lam : ℝ) (μ : K → ℝ) :
    p11Dual h P Γ lam μ =
      sInf ((fun Sx ↦ p11Lagrangian h P Γ Sx lam μ) '' {Sx : Matrix Nt Nt ℂ | Sx.PosDef}) := by
  rfl

lemma dualFeasibleSet_def [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ) :
    dualFeasibleSet h =
      {p | 0 ≤ p.1 ∧ (∀ k, 0 ≤ p.2 k) ∧ (dualChannelMat h p.1 p.2).PosSemidef} := by rfl

@[simp, grind =]
theorem mem_dualFeasibleSet_iff [DecidableEq Nt] [Fintype K] {h : K → Nt → ℂ} {p : ℝ × (K → ℝ)} :
    p ∈ dualFeasibleSet h ↔
      0 ≤ p.1 ∧ (∀ k, 0 ≤ p.2 k) ∧ (dualChannelMat h p.1 p.2).PosSemidef := (Iff.rfl)

private lemma isHermitian_real_smul {r : ℝ} {M : Matrix Nt Nt ℂ} (hM : M.IsHermitian) :
    ((r : ℂ) • M).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, hM.apply i j]

/-- `weightedChannelMat h μ` is Hermitian for any real weights `μ`. -/
theorem weightedChannelMat_isHermitian [Fintype K] (h : K → Nt → ℂ) (μ : K → ℝ) :
    (weightedChannelMat h μ).IsHermitian := by
  rw [weightedChannelMat_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

/-- `weightedChannelMat h μ` is positive semidefinite whenever `∀ k, 0 ≤ μ k`. -/
theorem weightedChannelMat_posSemidef [Finite Nt] [Fintype K] (h : K → Nt → ℂ) {μ : K → ℝ}
    (hμ : ∀ k, 0 ≤ μ k) : (weightedChannelMat h μ).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  rw [show (μ k : ℂ) • Matrix.vecMulVec (h k) (star (h k)) =
      (μ k : ℝ) • Matrix.vecMulVec (h k) (star (h k)) by ext i j; simp [Complex.real_smul]]
  exact (Matrix.posSemidef_vecMulVec_self_star (h k)).smul (hμ k)

/-- `dualChannelMat h lam μ` is Hermitian for any real dual variables `(lam, μ)`. -/
theorem dualChannelMat_isHermitian [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ)
    (lam : ℝ) (μ : K → ℝ) : (dualChannelMat h lam μ).IsHermitian :=
  (isHermitian_real_smul Matrix.isHermitian_one).sub (weightedChannelMat_isHermitian h μ)

private lemma re_trace_vecMulVec_star_mul [Fintype Nt] (v : Nt → ℂ) (Sx : Matrix Nt Nt ℂ) :
    ((Matrix.vecMulVec v (star v) * Sx).trace).re = (star v ⬝ᵥ Sx *ᵥ v).re := by
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact equivalence between the collected Lagrangian and constraint-multiplier expansion. -/
theorem p11Lagrangian_eq [Fintype Nt] [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ) (P Γ : ℝ)
    (Sx : Matrix Nt Nt ℂ) (lam : ℝ) (μ : K → ℝ) :
    p11Lagrangian h P Γ Sx lam μ =
      invTraceC Sx + lam * (Sx.trace.re - P) +
        ∑ k : K, μ k * (Γ - chanQuad h Sx k) := by
  have htrA : ((dualChannelMat h lam μ * Sx).trace).re =
      lam * Sx.trace.re - ∑ k : K, μ k * chanQuad h Sx k := by
    rw [dualChannelMat_def, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      re_trace_vecMulVec_star_mul, chanQuad_def]
  have hΓ : Γ * ∑ k : K, μ k = ∑ k : K, μ k * Γ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [p11Lagrangian_def, htrA, hΓ]
  simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

private lemma invTraceC_nonneg_of_posDef [Fintype Nt] [DecidableEq Nt] {Sx : Matrix Nt Nt ℂ}
    (hSx : Sx.PosDef) : 0 ≤ invTraceC Sx := by
  rw [invTraceC_def]; exact (RCLike.nonneg_iff.mp hSx.inv.posSemidef.trace_nonneg).1

/-- Any PSD dual channel matrix makes `p11Lagrangian` bounded below on `{Sx | Sx.PosDef}`. -/
theorem bddBelow_p11Lagrangian_of_posSemidef [Fintype Nt] [DecidableEq Nt] [Fintype K]
    (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ) (hA : (dualChannelMat h lam μ).PosSemidef) :
    BddBelow ((fun Sx ↦ p11Lagrangian h P Γ Sx lam μ) '' {Sx : Matrix Nt Nt ℂ | Sx.PosDef}) := by
  refine ⟨Γ * ∑ k : K, μ k - lam * P, ?_⟩
  rintro _ ⟨Sx, hSx, rfl⟩; dsimp only; rw [p11Lagrangian_def]
  have htr := hA.hermTraceInner_nonneg hSx.posSemidef
  rw [Matrix.hermTraceInner_def] at htr
  linarith [invTraceC_nonneg_of_posDef hSx]

/-- Pointwise Lagrangian upper bound at any primal feasible covariance. -/
theorem p11Lagrangian_le_invTraceC [Fintype Nt] [DecidableEq Nt] [Fintype K]
    {h : K → Nt → ℂ} {P Γ : ℝ} {Sx : Matrix Nt Nt ℂ}
    (hfeas : Sx ∈ crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef})
    {lam : ℝ} {μ : K → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ k, 0 ≤ μ k) :
    p11Lagrangian h P Γ Sx lam μ ≤ invTraceC Sx := by
  obtain ⟨_, hPow, hRate⟩ := mem_crbMinRefFeasible_iff.mp hfeas
  rw [mem_powBudgetSet_iff] at hPow; rw [p11Lagrangian_eq]
  have hp : lam * (Sx.trace.re - P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam (by linarith [hPow.2])
  have hr : ∑ k : K, μ k * (Γ - chanQuad h Sx k) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ k) (by linarith [hRate k])
  linarith

/-- Weak duality pointwise bound: `p11Dual ≤ invTraceC Sx` for feasible `Sx` and
`(lam, μ) ∈ dualFeasibleSet h`. -/
theorem p11Dual_le_invTraceC [Fintype Nt] [DecidableEq Nt] [Fintype K]
    {h : K → Nt → ℂ} {P Γ : ℝ} {Sx : Matrix Nt Nt ℂ}
    (hfeas : Sx ∈ crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef})
    {lam : ℝ} {μ : K → ℝ} (hd : (lam, μ) ∈ dualFeasibleSet h) :
    p11Dual h P Γ lam μ ≤ invTraceC Sx := by
  obtain ⟨hlam, hμ, hA⟩ := mem_dualFeasibleSet_iff.mp hd
  have hpd := (mem_crbMinRefFeasible_iff.mp hfeas).1
  exact (csInf_le (bddBelow_p11Lagrangian_of_posSemidef h P Γ lam μ hA) ⟨Sx, hpd, rfl⟩).trans
    (p11Lagrangian_le_invTraceC hfeas hlam hμ)

end LagrangianDefs

section SpectralHelpers

variable {Nt : Type*}

private lemma unitary_h_mul [Fintype Nt] [DecidableEq Nt] (U : unitaryGroup Nt ℂ) :
    (U : Matrix Nt Nt ℂ)ᴴ * (U : Matrix Nt Nt ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).1

private lemma unitary_mul_h [Fintype Nt] [DecidableEq Nt] (U : unitaryGroup Nt ℂ) :
    (U : Matrix Nt Nt ℂ) * (U : Matrix Nt Nt ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).2

private lemma spectral_evd [Fintype Nt] [DecidableEq Nt] {A : Matrix Nt Nt ℂ}
    (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix Nt Nt ℂ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix Nt Nt ℂ)ᴴ := by
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem

private lemma posDef_unitary_conj [Fintype Nt] [DecidableEq Nt] (U : unitaryGroup Nt ℂ)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) :
    ((U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ)).PosDef := by
  simpa only [star_eq_conjTranspose] using
    (Unitary.isUnit_coe (U := U)).posDef_star_left_conjugate_iff.mpr hSx

private lemma isHermitian_diag_im_zero {A : Matrix Nt Nt ℂ} (hA : A.IsHermitian) (i : Nt) :
    (A i i).im = 0 := by
  have hstar : star (A i i) = A i i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) i
  exact Complex.conj_eq_iff_im.mp hstar

private lemma sqrt_two_inv_sq_complex :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [inv_pow, h2]; norm_num

private noncomputable def fin2Hadamard : unitaryGroup (Fin 2) ℂ := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  refine ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then r else -r) else r, ?_⟩
  rw [mem_unitaryGroup_iff']; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, r, Complex.conj_ofReal] <;>
    ring_nf <;> rw [sqrt_two_inv_sq_complex] <;> norm_num

private lemma fin2Hadamard_conj_diag (d₀ d₁ : ℝ) :
    (fin2Hadamard : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (d₀ : ℂ) else (d₁ : ℂ)) *
      (fin2Hadamard : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
    Matrix.of fun i j : Fin 2 ↦
      if i = j then (((d₀ + d₁) / 2 : ℝ) : ℂ) else (((d₀ - d₁) / 2 : ℝ) : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fin2Hadamard, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Complex.conj_ofReal] <;>
    ring_nf <;> rw [sqrt_two_inv_sq_complex] <;> ring

end SpectralHelpers

/-! ### Section 2: Lemma 2 — Dual Boundedness Below Implies `A(λ, μ) ⪰ 0` -/

section Lemma2

variable {Nt K : Type*} [Fintype Nt] [DecidableEq Nt] [Fintype K]

private lemma invTraceC_le_of_le {A B : Matrix Nt Nt ℂ} (hA : A.PosDef) (hAB : A ≤ B) :
    invTraceC B ≤ invTraceC A := by
  let e := Fintype.equivFin Nt
  rw [invTraceC_eq_invTrace, invTraceC_eq_invTrace]
  have hAe : (Matrix.reindex e e A).PosDef := by
    simpa only [Matrix.reindex_apply] using hA.submatrix e.symm.injective
  have hABe : Matrix.reindex e e A ≤ Matrix.reindex e e B := by
    rw [Matrix.le_iff] at hAB ⊢
    have hsub := hAB.submatrix e.symm
    rwa [Matrix.submatrix_sub] at hsub
  exact hAe.invTrace_anti hABe

/-- Dual boundedness below on `{Sx | Sx.PosDef}` implies `(dualChannelMat h lam μ).PosSemidef`. -/
theorem dualChannelMat_posSemidef_of_bddBelow (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ)
    (hbdd : BddBelow
      ((fun Sx ↦ p11Lagrangian h P Γ Sx lam μ) '' {Sx : Matrix Nt Nt ℂ | Sx.PosDef})) :
    (dualChannelMat h lam μ).PosSemidef := by
  set A := dualChannelMat h lam μ
  have hA : A.IsHermitian := dualChannelMat_isHermitian h lam μ
  rw [hA.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  intro i₀; by_contra hlt; push Not at hlt; rw [Pi.zero_apply] at hlt
  obtain ⟨M₀, hM₀⟩ := hbdd
  let u : Nt → ℂ := ⇑(hA.eigenvectorBasis i₀)
  have hu_norm : star u ⬝ᵥ u = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hA.eigenvectorBasis.orthonormal.1 i₀]; norm_num
  have hAu : A *ᵥ u = (hA.eigenvalues i₀ : ℂ) • u := by
    have hmul := hA.mulVec_eigenvectorBasis i₀
    rwa [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hmul
  have hquad : ((A * Matrix.vecMulVec u (star u)).trace).re = hA.eigenvalues i₀ := by
    rw [Matrix.trace_mul_comm, re_trace_vecMulVec_star_mul, hAu, dotProduct_smul, smul_eq_mul,
      hu_norm, mul_one, Complex.ofReal_re]
  let c₀ : ℝ := invTraceC (1 : Matrix Nt Nt ℂ) + Γ * ∑ k : K, μ k + (A.trace).re - lam * P
  let ρ : ℝ := max 0 ((c₀ - M₀ + 1) / (-hA.eigenvalues i₀))
  have hρ_ineq : c₀ + ρ * hA.eigenvalues i₀ < M₀ := by
    have h1 : c₀ - M₀ + 1 ≤ ρ * (-hA.eigenvalues i₀) :=
      (div_le_iff₀ (neg_pos.mpr hlt)).mp (le_max_right _ _)
    calc c₀ + ρ * hA.eigenvalues i₀
        = c₀ - ρ * (-hA.eigenvalues i₀) := by ring
      _ ≤ c₀ - (c₀ - M₀ + 1) := sub_le_sub_left h1 c₀
      _ < M₀ := by linarith
  let Sρ : Matrix Nt Nt ℂ := (ρ : ℂ) • Matrix.vecMulVec u (star u) + (1 : Matrix Nt Nt ℂ)
  have hSρ_psd : ((ρ : ℂ) • Matrix.vecMulVec u (star u)).PosSemidef := by
    rw [show (ρ : ℂ) • Matrix.vecMulVec u (star u) = ρ • Matrix.vecMulVec u (star u) by
      ext a b; simp [Complex.real_smul]]
    exact (Matrix.posSemidef_vecMulVec_self_star u).smul (le_max_left _ _)
  have hSρ_pd : Sρ.PosDef := Matrix.PosDef.posSemidef_add hSρ_psd Matrix.PosDef.one
  have h1_le : (1 : Matrix Nt Nt ℂ) ≤ Sρ := by
    rw [Matrix.le_iff, add_sub_cancel_right]
    exact hSρ_psd
  have hinv_le : invTraceC Sρ ≤ invTraceC (1 : Matrix Nt Nt ℂ) :=
    invTraceC_le_of_le Matrix.PosDef.one h1_le
  have htr_eq : ((A * Sρ).trace).re = ρ * hA.eigenvalues i₀ + (A.trace).re := by
    simp only [Sρ, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, hquad]
  have hL_le : p11Lagrangian h P Γ Sρ lam μ ≤ c₀ + ρ * hA.eigenvalues i₀ := by
    rw [p11Lagrangian_def]
    change invTraceC Sρ + Γ * ∑ k : K, μ k + ((A * Sρ).trace).re - lam * P ≤ _
    rw [htr_eq]; dsimp only [c₀]; linarith
  linarith [hM₀ ⟨Sρ, hSρ_pd, rfl⟩]

/-- Characterization of dual boundedness below on `{Sx | Sx.PosDef}`. -/
theorem bddBelow_p11Lagrangian_iff_posSemidef (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ) :
    BddBelow ((fun Sx ↦ p11Lagrangian h P Γ Sx lam μ) '' {Sx : Matrix Nt Nt ℂ | Sx.PosDef}) ↔
      (dualChannelMat h lam μ).PosSemidef :=
  ⟨dualChannelMat_posSemidef_of_bddBelow h P Γ lam μ,
    bddBelow_p11Lagrangian_of_posSemidef h P Γ lam μ⟩

end Lemma2

/-! ### Section 3: Lemma 5 — Ohno–Giannakis Inequality and Diagonal Equality -/

section Lemma5

variable {Nt : Type*} [Fintype Nt] [DecidableEq Nt]

private lemma invTraceC_eq_sum_eigenvalues {B₀ : Matrix Nt Nt ℂ} (hB : B₀.PosDef) :
    invTraceC B₀ = ∑ j : Nt, (hB.isHermitian.eigenvalues j)⁻¹ := by
  let U : unitaryGroup Nt ℂ := hB.isHermitian.eigenvectorUnitary
  have hdiag : (U : Matrix Nt Nt ℂ)ᴴ * B₀ * (U : Matrix Nt Nt ℂ) =
      Matrix.diagonal fun j ↦ (hB.isHermitian.eigenvalues j : ℂ) := by
    conv_lhs => rw [spectral_evd hB.isHermitian]
    simp only [U, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix Nt Nt ℂ)ᴴ (U : Matrix Nt Nt ℂ),
      unitary_h_mul U, Matrix.one_mul, Matrix.mul_one]
  rw [← invTraceC_conj_unitary U B₀, hdiag, invTraceC_diagonal hB.eigenvalues_pos]

/-- Ohno–Giannakis inequality for positive-definite Hermitian matrices:
`∑ i, (B₀ i i).re⁻¹ ≤ tr(B₀⁻¹)`. -/
theorem ohnoGiannakis_ineq {B₀ : Matrix Nt Nt ℂ} (hB : B₀.PosDef) :
    ∑ i : Nt, (B₀ i i).re⁻¹ ≤ invTraceC B₀ := by
  let e := Fintype.equivFin Nt
  let B : Matrix (Fin (Fintype.card Nt)) (Fin (Fintype.card Nt)) ℂ := Matrix.reindex e e B₀
  have hBpd : B.PosDef := by
    simpa only [B, Matrix.reindex_apply] using hB.submatrix e.symm.injective
  have hsh := hBpd.sum_inv_re_inner_le_invTrace
    (EuclideanSpace.basisFun (Fin (Fintype.card Nt)) ℂ)
  have hdiag : ∀ k : Fin (Fintype.card Nt),
      Complex.re ⟪B.toEuclideanLin (EuclideanSpace.basisFun (Fin (Fintype.card Nt)) ℂ k),
        EuclideanSpace.basisFun (Fin (Fintype.card Nt)) ℂ k⟫_ℂ = (B₀ (e.symm k) (e.symm k)).re :=
    fun k ↦ by
      have hinner : ⟪B.toEuclideanLin (EuclideanSpace.basisFun (Fin (Fintype.card Nt)) ℂ k),
          EuclideanSpace.basisFun (Fin (Fintype.card Nt)) ℂ k⟫_ℂ = star (B k k) := by
        simp [PiLp.inner_apply, toLpLin_apply, EuclideanSpace.basisFun_apply]
      rw [hinner, RCLike.star_def, Complex.conj_re]; rfl
  rw [← invTraceC_eq_invTrace B₀] at hsh
  calc ∑ i : Nt, (B₀ i i).re⁻¹
      = ∑ k : Fin (Fintype.card Nt), (B₀ (e.symm k) (e.symm k)).re⁻¹ :=
          (Equiv.sum_comp e.symm fun i ↦ (B₀ i i).re⁻¹).symm
    _ = ∑ k : Fin (Fintype.card Nt),
          (Complex.re ⟪B.toEuclideanLin (EuclideanSpace.basisFun (Fin (Fintype.card Nt)) ℂ k),
            EuclideanSpace.basisFun (Fin (Fintype.card Nt)) ℂ k⟫_ℂ)⁻¹ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hdiag k]
    _ ≤ invTraceC B₀ := hsh

/-- Equality in the Ohno–Giannakis inequality holds iff `B₀` is diagonal. -/
theorem ohnoGiannakis_eq_iff_isDiag {B₀ : Matrix Nt Nt ℂ} (hB : B₀.PosDef) :
    ∑ i : Nt, (B₀ i i).re⁻¹ = invTraceC B₀ ↔ B₀.IsDiag := by
  let v := hB.isHermitian.eigenvectorBasis
  let lam := hB.isHermitian.eigenvalues
  let e := EuclideanSpace.basisFun Nt ℂ
  let w : Nt → Nt → ℝ := fun i j ↦ ‖⟪v j, e i⟫_ℂ‖ ^ 2
  have hw_row : ∀ i, ∑ j : Nt, w i j = 1 := fun i ↦ by
    simpa [w, e.orthonormal.1 i] using v.sum_sq_norm_inner_right (e i)
  have hw_col : ∀ j, ∑ i : Nt, w i j = 1 := fun j ↦ by
    have he := e.sum_sq_norm_inner_right (v j); rw [v.orthonormal.1 j, one_pow] at he
    exact (Finset.sum_congr rfl fun i _ ↦ by simp only [w, norm_inner_symm]).trans he
  have hBv : ∀ j, B₀.toEuclideanLin (v j) = (lam j : ℂ) • v j := fun j ↦ by
    ext a
    have hmul := congrFun (hB.isHermitian.mulVec_eigenvectorBasis j) a
    simp only [v, lam, toLpLin_apply, PiLp.smul_apply, Pi.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ)] at hmul ⊢
    exact hmul
  have hBe : ∀ i, B₀.toEuclideanLin (e i) =
      ∑ j : Nt, (⟪v j, e i⟫_ℂ * (lam j : ℂ)) • v j := fun i ↦ by
    conv_lhs => rw [← v.sum_repr' (e i)]; rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hBv j, smul_smul, mul_comm]
  have hdiag_re : ∀ i, (B₀ i i).re = ∑ j : Nt, w i j * lam j := fun i ↦ by
    have hBii : (B₀ i i : ℂ) = ⟪e i, B₀.toEuclideanLin (e i)⟫_ℂ := by
      simp [e, PiLp.inner_apply, toLpLin_apply]
    rw [hBii, hBe i, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm (e i) (v j),
      show ⟪v j, e i⟫_ℂ * (lam j : ℂ) * (starRingEnd ℂ) ⟪v j, e i⟫_ℂ =
          ((w i j * lam j : ℝ) : ℂ) by
        rw [Complex.ofReal_mul, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow], Complex.ofReal_re]
  have hdiag_pos : ∀ i, 0 < (B₀ i i).re := fun i ↦ (RCLike.pos_iff.mp (hB.diag_pos (i := i))).1
  have hlam_pos : ∀ j, 0 < lam j := hB.eigenvalues_pos
  have hexact : invTraceC B₀ - ∑ i : Nt, (B₀ i i).re⁻¹ =
      ∑ i : Nt, ∑ j : Nt, w i j * (lam j - (B₀ i i).re) ^ 2 / (lam j * (B₀ i i).re ^ 2) := by
    have h1 : invTraceC B₀ = ∑ i : Nt, ∑ j : Nt, w i j * (lam j)⁻¹ := by
      rw [invTraceC_eq_sum_eigenvalues hB, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hw_col j, one_mul]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : (B₀ i i).re⁻¹ = ∑ j : Nt, w i j * (B₀ i i).re⁻¹ := by
      rw [← Finset.sum_mul, hw_row i, one_mul]
    have h3 : ∑ j : Nt, w i j * ((B₀ i i).re ^ 2)⁻¹ * (lam j - (B₀ i i).re) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have ha : ∑ j : Nt, w i j * ((B₀ i i).re ^ 2)⁻¹ * lam j =
          ((B₀ i i).re ^ 2)⁻¹ * (B₀ i i).re := by
        rw [hdiag_re i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hb : ∑ j : Nt, w i j * ((B₀ i i).re ^ 2)⁻¹ * (B₀ i i).re =
          ((B₀ i i).re ^ 2)⁻¹ * (B₀ i i).re := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hw_row i, one_mul]
      linarith
    rw [h2, ← Finset.sum_sub_distrib, ← add_zero (∑ j, _), ← h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [(hlam_pos j).ne', (hdiag_pos i).ne']; ring
  constructor
  · intro heq
    have hsum0 : ∑ i : Nt, ∑ j : Nt,
        w i j * (lam j - (B₀ i i).re) ^ 2 / (lam j * (B₀ i i).re ^ 2) = 0 := by linarith [hexact]
    have hterm_nn : ∀ i j,
        0 ≤ w i j * (lam j - (B₀ i i).re) ^ 2 / (lam j * (B₀ i i).re ^ 2) := fun i j ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (hlam_pos j).le (sq_nonneg _))
    have hBei : ∀ i, B₀.toEuclideanLin (e i) = ((B₀ i i).re : ℂ) • e i := fun i ↦ by
      rw [hBe i]; conv_rhs => rw [← v.sum_repr' (e i)]
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hterm_nn a b).mp hsum0 i (Finset.mem_univ i)
      have hdiv0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm_nn i b).mp
        hi0 j (Finset.mem_univ j)
      have hmul0 : w i j * (lam j - (B₀ i i).re) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right
          (mul_ne_zero (hlam_pos j).ne' (pow_ne_zero 2 (hdiag_pos i).ne'))
      rcases mul_eq_zero.mp hmul0 with hw0 | hsq0
      · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)]
      · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0), smul_smul, mul_comm]
    intro k i hki
    have hki_eq : B₀ k i = ⟪e k, B₀.toEuclideanLin (e i)⟫_ℂ := by
      simp [e, PiLp.inner_apply, toLpLin_apply]
    rw [hki_eq, hBei i, inner_smul_right, e.orthonormal.2 hki, mul_zero]
  · intro hdiag
    have hB_diag : B₀ = Matrix.diagonal fun i ↦ ((B₀ i i).re : ℂ) := by
      ext i j; rcases eq_or_ne i j with rfl | hij
      · simp [Complex.ext_iff, isHermitian_diag_im_zero hB.isHermitian i]
      · simp [Matrix.diagonal_apply_ne _ hij, hdiag hij]
    rw [hB_diag, invTraceC_diagonal hdiag_pos]
    exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Counterexample on singular positive-semidefinite `Fin 2` matrices showing the Ohno–Giannakis
inequality fails without strict positive definiteness: `B₀ = [[1, 1], [1, 1]]` has positive
diagonal entries `1` and `∑ (B₀ i i).re⁻¹ = 2`, while `B₀` is singular (`invTraceC B₀ = 0 < 2`,
and any Moore–Penrose pseudoinverse `P` of `B₀` has `P.trace.re = 1 / 2 < 2`). -/
theorem lemma5_singular_psd_counterexample :
    let B₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
    B₀.PosSemidef ∧ ¬ B₀.PosDef ∧ (∀ i : Fin 2, 0 < (B₀ i i).re) ∧
      invTraceC B₀ < ∑ i : Fin 2, (B₀ i i).re⁻¹ ∧
      ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
        B₀ * P * B₀ = B₀ → P * B₀ * P = P →
          (B₀ * P).IsHermitian → (P * B₀).IsHermitian →
          P.trace.re = 1 / 2 ∧ P.trace.re < ∑ i : Fin 2, (B₀ i i).re⁻¹ := by
  dsimp only
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  have hB₀_psd : B₀.PosSemidef := by
    rw [show B₀ = Matrix.vecMulVec (fun _ ↦ (1 : ℂ)) (star (fun _ ↦ (1 : ℂ))) by
      ext i j; simp [B₀, Matrix.vecMulVec_apply]]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hB₀_not_pd : ¬ B₀.PosDef := fun hpd ↦ by
    have hpos := hpd.re_dotProduct_pos (x := ![1, -1]) (fun h0 ↦ one_ne_zero (congrFun h0 0))
    rw [RCLike.re_eq_complex_re] at hpos
    have hzero : (star (![1, -1] : Fin 2 → ℂ) ⬝ᵥ B₀ *ᵥ ![1, -1]).re = 0 := by
      simp [B₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    linarith
  have hinv0 : invTraceC B₀ = 0 := by
    rw [invTraceC_def, Matrix.nonsing_inv_apply_not_isUnit _
      (by simp [B₀, Matrix.det_fin_two])]; simp
  have hrhs : ∑ i : Fin 2, (B₀ i i).re⁻¹ = 2 := by simp [B₀]
  refine ⟨hB₀_psd, hB₀_not_pd, fun i ↦ by simp, by linarith, fun P h1 h2 _ h4 ↦ ?_⟩
  let v : Fin 2 → ℂ := ![1, 1]; let w : Fin 2 → ℂ := ![1, -1]
  have hBv : B₀ *ᵥ v = (2 : ℂ) • v := by
    ext i; fin_cases i <;> simp [B₀, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hBw : B₀ *ᵥ w = 0 := by
    ext i; fin_cases i <;> simp [B₀, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBPv : B₀ *ᵥ (P *ᵥ v) = v := by
    have hmul := congrArg (· *ᵥ v) h1
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hmul
    rw [hBv, Matrix.mulVec_smul, Matrix.mulVec_smul] at hmul
    exact smul_right_injective (Fin 2 → ℂ) (by norm_num : (2 : ℂ) ≠ 0) hmul
  have hvPv : star v ⬝ᵥ P *ᵥ v = 1 := by
    have hstar : star v ⬝ᵥ B₀ *ᵥ (P *ᵥ v) = 2 * (star v ⬝ᵥ P *ᵥ v) := by
      simp [B₀, v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hvv : star v ⬝ᵥ v = 2 := by simp [v, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hBPv, hvv] at hstar; linear_combination -hstar / 2
  have hwPw : star w ⬝ᵥ P *ᵥ w = 0 := by
    have hPeq : P *ᵥ w = (P * B₀) *ᵥ (P *ᵥ w) := by
      simpa only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using (congrArg (· *ᵥ w) h2).symm
    have h0 : (P * B₀) *ᵥ w = 0 := by rw [← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_zero]
    have h0' : (P * B₀)ᴴ *ᵥ w = 0 := by rwa [h4.eq]
    have h0_0 := congrFun h0' 0
    have h0_1 := congrFun h0' 1
    simp only [Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, Fin.sum_univ_two, w,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0_0 h0_1
    have hentry : star ((P * B₀) 0 0) - star ((P * B₀) 1 0) = 0 ∧
        star ((P * B₀) 0 1) - star ((P * B₀) 1 1) = 0 :=
      ⟨by linear_combination h0_0, by linear_combination h0_1⟩
    have hentry' : (P * B₀) 0 0 = (P * B₀) 1 0 ∧ (P * B₀) 0 1 = (P * B₀) 1 1 :=
      ⟨star_injective (sub_eq_zero.mp hentry.1), star_injective (sub_eq_zero.mp hentry.2)⟩
    rw [hPeq]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, star_one, star_neg, hentry'.1, hentry'.2]
    ring
  have htr : P.trace = (star v ⬝ᵥ P *ᵥ v + star w ⬝ᵥ P *ᵥ w) / 2 := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, v, w, dotProduct, Matrix.mulVec]
    ring
  rw [hvPv, hwPw, add_zero, show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num] at htr
  have htr_re : P.trace.re = 1 / 2 := by simpa using congrArg Complex.re htr
  exact ⟨htr_re, by linarith⟩

end Lemma5

/-! ### Section 4: Lemma 3 & Appendix B — Spectral Solution and Asymptotic Non-Attainment -/

section Lemma3

variable {Nt K : Type*} [Fintype Nt] [DecidableEq Nt]

private lemma unitary_conj_eq_diagonal {A : Matrix Nt Nt ℂ} {U : unitaryGroup Nt ℂ}
    {α : Nt → ℝ}
    (hEVD : A = (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
      (U : Matrix Nt Nt ℂ)ᴴ) :
    (U : Matrix Nt Nt ℂ)ᴴ * A * (U : Matrix Nt Nt ℂ) = Matrix.diagonal fun i ↦ (α i : ℂ) := by
  rw [hEVD]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix Nt Nt ℂ)ᴴ (U : Matrix Nt Nt ℂ),
    unitary_h_mul U, Matrix.one_mul, Matrix.mul_one]

private lemma re_trace_mul_eq_sum_diag {A Sx : Matrix Nt Nt ℂ} {U : unitaryGroup Nt ℂ}
    {α : Nt → ℝ}
    (hEVD : A = (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
      (U : Matrix Nt Nt ℂ)ᴴ) :
    ((A * Sx).trace).re =
      ∑ i : Nt, α i * (((U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ)) i i).re := by
  let Umat : Matrix Nt Nt ℂ := U
  have htr : (A * Sx).trace =
      (Matrix.diagonal (fun i ↦ (α i : ℂ)) * (Umatᴴ * Sx * Umat)).trace := by
    rw [hEVD]
    calc (Umat * Matrix.diagonal (fun i ↦ (α i : ℂ)) * Umatᴴ * Sx).trace
        = ((Umat * Matrix.diagonal (fun i ↦ (α i : ℂ))) * (Umatᴴ * Sx)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Umatᴴ * Sx) * (Umat * Matrix.diagonal (fun i ↦ (α i : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((Umatᴴ * Sx * Umat) * Matrix.diagonal (fun i ↦ (α i : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i ↦ (α i : ℂ)) * (Umatᴴ * Sx * Umat)).trace :=
            Matrix.trace_mul_comm _ _
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Umat, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]

private lemma scalar_amgm_sq_diff {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    a * t + t⁻¹ - 2 * Real.sqrt a = (Real.sqrt a * t - 1) ^ 2 / t := by
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
  field_simp [ht.ne']; nlinarith [hsq]

private lemma posDef_unitary_diag {U : unitaryGroup Nt ℂ} {d : Nt → ℝ} (hd : ∀ i, 0 < d i) :
    ((U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      (U : Matrix Nt Nt ℂ)ᴴ).PosDef :=
  (Matrix.posDef_unitary_mul_diagonal_mul_conjTranspose_iff U d).mpr hd

private lemma invTraceC_unitary_diag {U : unitaryGroup Nt ℂ} {d : Nt → ℝ} (hd : ∀ i, 0 < d i) :
    invTraceC ((U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      (U : Matrix Nt Nt ℂ)ᴴ) = ∑ i : Nt, (d i)⁻¹ := by
  rw [← invTraceC_conj_unitary U, unitary_conj_eq_diagonal rfl, invTraceC_diagonal hd]

private lemma p11Lagrangian_unitary_diag [Fintype K] (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ)
    {U : unitaryGroup Nt ℂ} {α d : Nt → ℝ} (hd : ∀ i, 0 < d i)
    (hEVD : dualChannelMat h lam μ =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ) :
    p11Lagrangian h P Γ
        ((U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ)
        lam μ =
      Γ * ∑ k : K, μ k - lam * P + ∑ i : Nt, (α i * d i + (d i)⁻¹) := by
  have htr : ((dualChannelMat h lam μ *
      ((U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
        (U : Matrix Nt Nt ℂ)ᴴ)).trace).re = ∑ i : Nt, α i * d i := by
    rw [re_trace_mul_eq_sum_diag hEVD]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unitary_conj_eq_diagonal rfl, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  rw [p11Lagrangian_def, invTraceC_unitary_diag hd, htr, Finset.sum_add_distrib]; ring

private lemma p11Lagrangian_sub_target_eq [Fintype K] (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ)
    {U : unitaryGroup Nt ℂ} {α : Nt → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hEVD : dualChannelMat h lam μ =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) :
    let Stilde := (U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ)
    p11Lagrangian h P Γ Sx lam μ -
        (Γ * ∑ k : K, μ k - lam * P + 2 * ∑ i : Nt, Real.sqrt (α i)) =
      (invTraceC Stilde - ∑ i : Nt, (Stilde i i).re⁻¹) +
        ∑ i : Nt, (Real.sqrt (α i) * (Stilde i i).re - 1) ^ 2 / (Stilde i i).re := by
  dsimp only
  let Stilde := (U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ)
  have hτ_pos : ∀ i, 0 < (Stilde i i).re := fun i ↦
    (RCLike.pos_iff.mp (posDef_unitary_conj U hSx).diag_pos).1
  have hsum : ∑ i : Nt, (Real.sqrt (α i) * (Stilde i i).re - 1) ^ 2 / (Stilde i i).re =
      (∑ i : Nt, α i * (Stilde i i).re + ∑ i : Nt, (Stilde i i).re⁻¹) -
        2 * ∑ i : Nt, Real.sqrt (α i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (scalar_amgm_sq_diff (hα i) (hτ_pos i)).symm
  rw [p11Lagrangian_def, ← invTraceC_conj_unitary U Sx, re_trace_mul_eq_sum_diag hEVD, hsum]; ring

/-- Closed-form dual function value whenever `(dualChannelMat h lam μ).PosSemidef`, for any
unitary diagonalization `A = U * diag(α) * Uᴴ`. -/
theorem p11Dual_eq_of_unitary_evd [Fintype K] (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ)
    {U : unitaryGroup Nt ℂ} {α : Nt → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hEVD : dualChannelMat h lam μ =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ) :
    p11Dual h P Γ lam μ =
      Γ * ∑ k : K, μ k - lam * P + 2 * ∑ i : Nt, Real.sqrt (α i) := by
  let target : ℝ := Γ * ∑ k : K, μ k - lam * P + 2 * ∑ i : Nt, Real.sqrt (α i)
  have hA_psd : (dualChannelMat h lam μ).PosSemidef :=
    hEVD ▸ (Matrix.posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff U α).mpr hα
  have hlb : ∀ Sx : Matrix Nt Nt ℂ, Sx.PosDef → target ≤ p11Lagrangian h P Γ Sx lam μ := by
    intro Sx hSx
    have hdiff := p11Lagrangian_sub_target_eq h P Γ lam μ hα hEVD hSx
    let Stilde := (U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ)
    have hStilde : Stilde.PosDef := posDef_unitary_conj U hSx
    have hog := ohnoGiannakis_ineq hStilde
    have hsq : 0 ≤ ∑ i : Nt, (Real.sqrt (α i) * (Stilde i i).re - 1) ^ 2 / (Stilde i i).re :=
      Finset.sum_nonneg fun i _ ↦
        div_nonneg (sq_nonneg _) (RCLike.pos_iff.mp hStilde.diag_pos).1.le
    dsimp only [target]; linarith
  have hub : ∀ ε : ℝ, 0 < ε → p11Dual h P Γ lam μ ≤ target + ε := by
    intro ε hε
    let M : ℝ := ((Fintype.card Nt : ℝ) + 1) / ε
    have hM_pos : 0 < M := div_pos (by positivity) hε
    let d : Nt → ℝ := fun i ↦ if α i = 0 then M else (Real.sqrt (α i))⁻¹
    have hd_pos : ∀ i, 0 < d i := fun i ↦ by
      by_cases hi : α i = 0
      · simp [d, hi, hM_pos]
      · simp only [d, hi, ite_false]
        exact inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne (hα i) (Ne.symm hi)))
    have hsum_le : ∑ i : Nt, (α i * d i + (d i)⁻¹) ≤
        2 * ∑ i : Nt, Real.sqrt (α i) + ε := by
      have hterm_le : ∀ i : Nt,
          α i * d i + (d i)⁻¹ ≤ 2 * Real.sqrt (α i) + ε / ((Fintype.card Nt : ℝ) + 1) := by
        intro i; by_cases hi : α i = 0
        · simp [d, hi, M, inv_div]
        · have hai : 0 < α i := lt_of_le_of_ne (hα i) (Ne.symm hi)
          simp only [d, hi, ite_false, inv_inv]
          have hsq : Real.sqrt (α i) * Real.sqrt (α i) = α i := Real.mul_self_sqrt (hα i)
          have hid : α i * (Real.sqrt (α i))⁻¹ + Real.sqrt (α i) = 2 * Real.sqrt (α i) := by
            calc α i * (Real.sqrt (α i))⁻¹ + Real.sqrt (α i)
                = Real.sqrt (α i) * Real.sqrt (α i) * (Real.sqrt (α i))⁻¹ + Real.sqrt (α i) := by
                    rw [hsq]
              _ = 2 * Real.sqrt (α i) := by
                    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hai).ne', mul_one]; ring
          have hnn : 0 ≤ ε / ((Fintype.card Nt : ℝ) + 1) := by positivity
          linarith
      calc ∑ i : Nt, (α i * d i + (d i)⁻¹)
          ≤ ∑ _ : Nt, (2 * Real.sqrt (α _) + ε / ((Fintype.card Nt : ℝ) + 1)) :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = 2 * ∑ i : Nt, Real.sqrt (α i) +
              (Fintype.card Nt : ℝ) * (ε / ((Fintype.card Nt : ℝ) + 1)) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ 2 * ∑ i : Nt, Real.sqrt (α i) + ε := by
              have hc : (Fintype.card Nt : ℝ) * (ε / ((Fintype.card Nt : ℝ) + 1)) ≤ ε := by
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hε]
              linarith
    have hL_le := p11Lagrangian_unitary_diag h P Γ lam μ hd_pos hEVD
    exact (csInf_le (bddBelow_p11Lagrangian_of_posSemidef h P Γ lam μ hA_psd)
      ⟨_, posDef_unitary_diag hd_pos, rfl⟩).trans (by dsimp only [target]; linarith)
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨1, Matrix.PosDef.one, rfl⟩⟩ ?_)
  · by_contra hgt; push Not at hgt
    linarith [hub ((p11Dual h P Γ lam μ - target) / 2) (half_pos (sub_pos.mpr hgt))]
  · rintro _ ⟨Sx, hSx, rfl⟩; exact hlb Sx hSx

/-- Closed-form dual function value in terms of the canonical eigenvalues of `A(λ, μ)`. -/
theorem p11Dual_eq_of_posSemidef [Fintype K] (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ)
    (hA : (dualChannelMat h lam μ).PosSemidef) :
    p11Dual h P Γ lam μ =
      Γ * ∑ k : K, μ k - lam * P + 2 * ∑ i : Nt, Real.sqrt (hA.isHermitian.eigenvalues i) :=
  p11Dual_eq_of_unitary_evd h P Γ lam μ hA.eigenvalues_nonneg (spectral_evd hA.isHermitian)

private lemma eq_diagonal_of_ohnoGiannakis_and_sq_zero {Stilde : Matrix Nt Nt ℂ}
    (hStilde : Stilde.PosDef) {α : Nt → ℝ}
    (hzero : (invTraceC Stilde - ∑ i : Nt, (Stilde i i).re⁻¹) +
      ∑ i : Nt, (Real.sqrt (α i) * (Stilde i i).re - 1) ^ 2 / (Stilde i i).re = 0) :
    Stilde = Matrix.diagonal fun i ↦ (((Real.sqrt (α i))⁻¹ : ℝ) : ℂ) := by
  have hτ_pos : ∀ i, 0 < (Stilde i i).re := fun i ↦ (RCLike.pos_iff.mp hStilde.diag_pos).1
  have hog_nn : 0 ≤ invTraceC Stilde - ∑ i : Nt, (Stilde i i).re⁻¹ :=
    sub_nonneg.mpr (ohnoGiannakis_ineq hStilde)
  have hsq_nn : 0 ≤ ∑ i : Nt, (Real.sqrt (α i) * (Stilde i i).re - 1) ^ 2 / (Stilde i i).re :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hτ_pos i).le
  have hdiag : Stilde.IsDiag := (ohnoGiannakis_eq_iff_isDiag hStilde).mp (by linarith)
  have hsum_sq0 : ∑ i : Nt, (Real.sqrt (α i) * (Stilde i i).re - 1) ^ 2 / (Stilde i i).re = 0 := by
    linarith
  have hterm0 : ∀ i : Nt, (Stilde i i).re = (Real.sqrt (α i))⁻¹ := fun i ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      div_nonneg (sq_nonneg _) (hτ_pos j).le).mp hsum_sq0 i (Finset.mem_univ i)
    have hnum0 : (Real.sqrt (α i) * (Stilde i i).re - 1) ^ 2 = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (hτ_pos i).ne'
    have h1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hnum0)
    exact eq_inv_of_mul_eq_one_right (by linarith [mul_comm (Real.sqrt (α i)) (Stilde i i).re])
  ext i j; rcases eq_or_ne i j with rfl | hij
  · exact Complex.ext (by simp [hterm0 i])
      (by simp [isHermitian_diag_im_zero hStilde.isHermitian i])
  · simp [Matrix.diagonal_apply_ne _ hij, hdiag hij]

/-- Positive-definite minimizer formula `U * diag(α_i^{-1/2}) * Uᴴ` for `p11Lagrangian`. -/
noncomputable def p11MinimizerMat (U : unitaryGroup Nt ℂ) (α : Nt → ℝ) : Matrix Nt Nt ℂ :=
  (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (((Real.sqrt (α i))⁻¹ : ℝ) : ℂ)) *
    (U : Matrix Nt Nt ℂ)ᴴ

lemma p11MinimizerMat_def (U : unitaryGroup Nt ℂ) (α : Nt → ℝ) :
    p11MinimizerMat U α =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (((Real.sqrt (α i))⁻¹ : ℝ) : ℂ)) *
        (U : Matrix Nt Nt ℂ)ᴴ := by rfl

/-- When `A(λ, μ)` is positive definite and diagonalized as `A = U * diag(α) * Uᴴ`,
`S_x^* = U * diag(α_i^{-1/2}) * Uᴴ` is positive definite and uniquely minimizes `L(·, λ, μ)`. -/
theorem p11Lagrangian_minimizer_of_posDef [Fintype K] (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ)
    {U : unitaryGroup Nt ℂ} {α : Nt → ℝ} (hα : ∀ i, 0 < α i)
    (hEVD : dualChannelMat h lam μ =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ) :
    (p11MinimizerMat U α).PosDef ∧
      p11Lagrangian h P Γ (p11MinimizerMat U α) lam μ = p11Dual h P Γ lam μ ∧
      ∀ Sx : Matrix Nt Nt ℂ, Sx.PosDef →
        (p11Lagrangian h P Γ Sx lam μ = p11Dual h P Γ lam μ ↔ Sx = p11MinimizerMat U α) := by
  let d : Nt → ℝ := fun i ↦ (Real.sqrt (α i))⁻¹
  have hd_pos : ∀ i, 0 < d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hα i))
  have hdual := p11Dual_eq_of_unitary_evd h P Γ lam μ (fun i ↦ (hα i).le) hEVD
  have hstar_val : p11Lagrangian h P Γ (p11MinimizerMat U α) lam μ = p11Dual h P Γ lam μ := by
    have hsum : ∑ i : Nt, (α i * d i + (d i)⁻¹) = 2 * ∑ i : Nt, Real.sqrt (α i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [d, inv_inv]
      have hsq : Real.sqrt (α i) * Real.sqrt (α i) = α i := Real.mul_self_sqrt (hα i).le
      calc α i * (Real.sqrt (α i))⁻¹ + Real.sqrt (α i)
          = Real.sqrt (α i) * Real.sqrt (α i) * (Real.sqrt (α i))⁻¹ + Real.sqrt (α i) := by
              rw [hsq]
        _ = 2 * Real.sqrt (α i) := by
              rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hα i)).ne', mul_one]; ring
    have hlag_d := p11Lagrangian_unitary_diag h P Γ lam μ hd_pos hEVD
    rw [p11MinimizerMat_def]
    exact hlag_d.trans (by rw [hsum, hdual])
  refine ⟨p11MinimizerMat_def U α ▸ posDef_unitary_diag hd_pos, hstar_val,
    fun Sx hSx ↦ ⟨fun heq ↦ ?_, fun hEq ↦ hEq.symm ▸ hstar_val⟩⟩
  have hdiff := p11Lagrangian_sub_target_eq h P Γ lam μ (fun i ↦ (hα i).le) hEVD hSx
  have hlhs0 : p11Lagrangian h P Γ Sx lam μ -
      (Γ * ∑ k : K, μ k - lam * P + 2 * ∑ i : Nt, Real.sqrt (α i)) = 0 := by
    rw [heq, hdual, sub_self]
  have hStilde_eq : (U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ) =
      Matrix.diagonal fun i ↦ (((Real.sqrt (α i))⁻¹ : ℝ) : ℂ) :=
    eq_diagonal_of_ohnoGiannakis_and_sq_zero (posDef_unitary_conj U hSx) (hdiff.symm.trans hlhs0)
  rw [p11MinimizerMat_def]
  calc Sx = ((U : Matrix Nt Nt ℂ) * (U : Matrix Nt Nt ℂ)ᴴ) * Sx *
        ((U : Matrix Nt Nt ℂ) * (U : Matrix Nt Nt ℂ)ᴴ) := by
        rw [unitary_mul_h U, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Matrix Nt Nt ℂ) * ((U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ)) *
        (U : Matrix Nt Nt ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (((Real.sqrt (α i))⁻¹ : ℝ) : ℂ)) *
        (U : Matrix Nt Nt ℂ)ᴴ := by rw [hStilde_eq]

/-- Equivalence `L(Sx, λ, μ) = g(λ, μ) ↔ Sx = U diag(α_i^{-1/2}) Uᴴ` when `A(λ, μ) ≻ 0`. -/
theorem p11Lagrangian_eq_p11Dual_iff [Fintype K] (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ)
    {U : unitaryGroup Nt ℂ} {α : Nt → ℝ} (hα : ∀ i, 0 < α i)
    (hEVD : dualChannelMat h lam μ =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) :
    p11Lagrangian h P Γ Sx lam μ = p11Dual h P Γ lam μ ↔
      Sx = (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ ((Real.sqrt (α i) : ℂ))⁻¹) *
        (U : Matrix Nt Nt ℂ)ᴴ := by
  have hcast : (Matrix.diagonal fun i ↦ ((Real.sqrt (α i) : ℂ))⁻¹) =
      Matrix.diagonal fun i ↦ (((Real.sqrt (α i))⁻¹ : ℝ) : ℂ) := by
    ext i j; simp [Complex.ofReal_inv]
  rw [hcast, ← p11MinimizerMat_def]
  exact (p11Lagrangian_minimizer_of_posDef h P Γ lam μ hα hEVD).2.2 Sx hSx

/-- When `A(λ, μ)` is singular positive-semidefinite (`¬ A.PosDef`), no positive-definite
covariance `Sx` attains the dual infimum `p11Dual`. -/
theorem not_attained_p11Dual_of_not_posDef [Fintype K] (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ)
    (hA : (dualChannelMat h lam μ).PosSemidef) (hnot : ¬ (dualChannelMat h lam μ).PosDef) :
    ∀ Sx : Matrix Nt Nt ℂ, Sx.PosDef → p11Dual h P Γ lam μ < p11Lagrangian h P Γ Sx lam μ := by
  have hex_zero : ∃ i₀ : Nt, hA.isHermitian.eigenvalues i₀ = 0 := by
    by_contra! hne
    exact hnot ((hA.isHermitian.posDef_iff_eigenvalues_pos).mpr fun i ↦
      lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm (hne i)))
  obtain ⟨i₀, hi₀⟩ := hex_zero
  let U : unitaryGroup Nt ℂ := hA.isHermitian.eigenvectorUnitary
  let α := hA.isHermitian.eigenvalues
  have hEVD : dualChannelMat h lam μ =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ :=
    spectral_evd hA.isHermitian
  have hdual := p11Dual_eq_of_posSemidef h P Γ lam μ hA
  intro Sx hSx
  have hdiff := p11Lagrangian_sub_target_eq h P Γ lam μ hA.eigenvalues_nonneg hEVD hSx
  dsimp only at hdiff
  let Stilde := (U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ)
  have hStilde : Stilde.PosDef := posDef_unitary_conj U hSx
  have hτ_pos : ∀ i, 0 < (Stilde i i).re := fun i ↦ (RCLike.pos_iff.mp hStilde.diag_pos).1
  have hog_nn : 0 ≤ invTraceC Stilde - ∑ i : Nt, (Stilde i i).re⁻¹ :=
    sub_nonneg.mpr (ohnoGiannakis_ineq hStilde)
  have hαi₀ : α i₀ = 0 := hi₀
  have hsq_pos : 0 < ∑ i : Nt, (Real.sqrt (α i) * (Stilde i i).re - 1) ^ 2 / (Stilde i i).re :=
    Finset.sum_pos' (fun i _ ↦ div_nonneg (sq_nonneg _) (hτ_pos i).le)
      ⟨i₀, Finset.mem_univ i₀, by
        rw [hαi₀, Real.sqrt_zero, zero_mul, zero_sub, neg_sq, one_pow]
        exact one_div_pos.mpr (hτ_pos i₀)⟩
  linarith

/-- Concrete `Fin 2` witness with `A(lam, μ) = U Λ Uᴴ ≻ 0` for which the reversed conjugation
`Uᴴ Σ U` strictly differs from `U Σ Uᴴ` and strictly fails to minimize `p11Lagrangian`. -/
theorem appB_conjTranspose_order_counterexample :
    ∃ (h : Fin 1 → Fin 2 → ℂ) (P Γ lam : ℝ) (μ : Fin 1 → ℝ)
      (U : unitaryGroup (Fin 2) ℂ) (α : Fin 2 → ℝ),
      (∀ i, 0 < α i) ∧
      dualChannelMat h lam μ =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
          (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      let SigmaMat : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.diagonal fun i ↦ ((Real.sqrt (α i))⁻¹ : ℂ)
      let Sgood : Matrix (Fin 2) (Fin 2) ℂ :=
        (U : Matrix (Fin 2) (Fin 2) ℂ) * SigmaMat * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
      let Sbad : Matrix (Fin 2) (Fin 2) ℂ :=
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * SigmaMat * (U : Matrix (Fin 2) (Fin 2) ℂ)
      Sbad.PosDef ∧ Sbad ≠ Sgood ∧
        p11Dual h P Γ lam μ = p11Lagrangian h P Γ Sgood lam μ ∧
        p11Lagrangian h P Γ Sgood lam μ < p11Lagrangian h P Γ Sbad lam μ := by
  let U : unitaryGroup (Fin 2) ℂ := fin2Hadamard
  let c : ℝ := Real.sqrt (3 / 2)
  have hc2 : (c : ℂ) * c = 3 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  let h : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ (c : ℂ)
  let α : Fin 2 → ℝ := ![1, 4]
  let μ : Fin 1 → ℝ := ![1]
  have hEVD : dualChannelMat h 4 μ =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    have h1 := fin2Hadamard_conj_diag 1 4
    have h2 : Matrix.diagonal (fun i : Fin 2 ↦ (α i : ℂ)) =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ((1 : ℝ) : ℂ) else ((4 : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [α]
    change dualChannelMat h 4 μ =
      (fin2Hadamard : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
        (fin2Hadamard : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
    rw [h2, h1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [dualChannelMat_def, h, μ, Matrix.vecMulVec_apply, hc2] <;> norm_num
  have hα : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  refine ⟨h, 4, 1, 4, μ, U, α, hα, hEVD, ?_⟩
  dsimp only
  let SigmaMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (α i))⁻¹ : ℂ)
  let Sgood : Matrix (Fin 2) (Fin 2) ℂ :=
    (U : Matrix (Fin 2) (Fin 2) ℂ) * SigmaMat * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
  let Sbad : Matrix (Fin 2) (Fin 2) ℂ :=
    (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * SigmaMat * (U : Matrix (Fin 2) (Fin 2) ℂ)
  have hSbad_pd : Sbad.PosDef := by
    have hUstar : (star U : unitaryGroup (Fin 2) ℂ) = ⟨(U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, by
      rw [mem_unitaryGroup_iff]
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.prop⟩ := rfl
    simpa [Sbad, SigmaMat, hUstar, Matrix.conjTranspose_conjTranspose] using
      posDef_unitary_diag (U := star U) fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hα i))
  have hmin := p11Lagrangian_minimizer_of_posDef h 4 1 4 μ hα hEVD
  have hSigma : (Matrix.diagonal fun i ↦ (((Real.sqrt (α i))⁻¹ : ℝ) : ℂ)) = SigmaMat := by
    ext i j; simp [SigmaMat, Complex.ofReal_inv]
  rw [p11MinimizerMat_def, hSigma] at hmin
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : Sbad ≠ Sgood := fun heq ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
    simp [Sbad, Sgood, SigmaMat, U, fin2Hadamard, α, hsqrt4, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Complex.conj_ofReal] at h01
    ring_nf at h01; rw [sqrt_two_inv_sq_complex] at h01; norm_num at h01
  have hle : p11Dual h 4 1 4 μ ≤ p11Lagrangian h 4 1 Sbad 4 μ :=
    csInf_le (bddBelow_p11Lagrangian_of_posSemidef h 4 1 4 μ
      (hEVD ▸ (Matrix.posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff U α).mpr
        (fun i ↦ (hα i).le))) ⟨Sbad, hSbad_pd, rfl⟩
  have hneq_lag : p11Dual h 4 1 4 μ ≠ p11Lagrangian h 4 1 Sbad 4 μ :=
    Ne.symm (mt (hmin.2.2 Sbad hSbad_pd).mp hne)
  exact ⟨hSbad_pd, hne, hmin.2.1.symm, hmin.2.1.symm ▸ lt_of_le_of_ne hle hneq_lag⟩

end Lemma3

/-! ### Section 5: Appendix A — Dual Convexity, Concavity, and Objective Subgradient -/

section DualConvexityAndSubgradient

private lemma dualChannelMat_add_smul {Nt' K' : Type*} [DecidableEq Nt'] [Fintype K']
    (h : K' → Nt' → ℂ) (lam₁ lam₂ : ℝ) (μ₁ μ₂ : K' → ℝ) (a b : ℝ) :
    dualChannelMat h (a * lam₁ + b * lam₂) (a • μ₁ + b • μ₂) =
      a • dualChannelMat h lam₁ μ₁ + b • dualChannelMat h lam₂ μ₂ := by
  ext i j
  simp only [dualChannelMat_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Complex.real_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Complex.ofReal_add, Complex.ofReal_mul]
  have hsum : ∑ c : K', ((a : ℂ) * μ₁ c + b * μ₂ c) * (h c i * star (h c) j) =
      (a : ℂ) * (∑ c : K', (μ₁ c : ℂ) * (h c i * star (h c) j)) +
        b * (∑ c : K', (μ₂ c : ℂ) * (h c i * star (h c) j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hsum]; ring

/-- Convexity of the dual feasible set `dualFeasibleSet h`. -/
theorem convex_dualFeasibleSet {Nt K : Type*} [DecidableEq Nt] [Fintype K] (h : K → Nt → ℂ) :
    Convex ℝ (dualFeasibleSet h) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb _
  obtain ⟨hlam₁, hμ₁, hA₁⟩ := mem_dualFeasibleSet_iff.mp hp₁
  obtain ⟨hlam₂, hμ₂, hA₂⟩ := mem_dualFeasibleSet_iff.mp hp₂
  refine mem_dualFeasibleSet_iff.mpr ⟨add_nonneg (mul_nonneg ha hlam₁) (mul_nonneg hb hlam₂),
    fun k ↦ add_nonneg (mul_nonneg ha (hμ₁ k)) (mul_nonneg hb (hμ₂ k)), ?_⟩
  change (dualChannelMat h (a * p₁.1 + b * p₂.1) (a • p₁.2 + b • p₂.2)).PosSemidef
  rw [dualChannelMat_add_smul]
  exact (hA₁.smul ha).add (hA₂.smul hb)

section
variable {Nt K : Type*} [Fintype Nt] [DecidableEq Nt] [Fintype K]

/-- Concavity of the dual function `p11Dual` on `dualFeasibleSet h`. -/
theorem concaveOn_p11Dual (h : K → Nt → ℂ) (P Γ : ℝ) :
    ConcaveOn ℝ (dualFeasibleSet h) (fun p : ℝ × (K → ℝ) ↦ p11Dual h P Γ p.1 p.2) := by
  refine ⟨convex_dualFeasibleSet h, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨-, -, hA₁⟩ := mem_dualFeasibleSet_iff.mp hp₁
  obtain ⟨-, -, hA₂⟩ := mem_dualFeasibleSet_iff.mp hp₂
  change a * p11Dual h P Γ p₁.1 p₁.2 + b * p11Dual h P Γ p₂.1 p₂.2 ≤
    p11Dual h P Γ (a * p₁.1 + b * p₂.1) (a • p₁.2 + b • p₂.2)
  conv_rhs => rw [p11Dual_def]
  refine le_csInf ⟨_, ⟨1, Matrix.PosDef.one, rfl⟩⟩ ?_
  rintro _ ⟨Sx, hSx, rfl⟩
  have hL₁ : p11Dual h P Γ p₁.1 p₁.2 ≤ p11Lagrangian h P Γ Sx p₁.1 p₁.2 :=
    csInf_le (bddBelow_p11Lagrangian_of_posSemidef h P Γ p₁.1 p₁.2 hA₁) ⟨Sx, hSx, rfl⟩
  have hL₂ : p11Dual h P Γ p₂.1 p₂.2 ≤ p11Lagrangian h P Γ Sx p₂.1 p₂.2 :=
    csInf_le (bddBelow_p11Lagrangian_of_posSemidef h P Γ p₂.1 p₂.2 hA₂) ⟨Sx, hSx, rfl⟩
  have haff : p11Lagrangian h P Γ Sx (a * p₁.1 + b * p₂.1) (a • p₁.2 + b • p₂.2) =
      a * p11Lagrangian h P Γ Sx p₁.1 p₁.2 + b * p11Lagrangian h P Γ Sx p₂.1 p₂.2 := by
    simp only [p11Lagrangian_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ k : K, (a * p₁.2 k + b * p₂.2 k) * (Γ - chanQuad h Sx k) =
        a * ∑ k : K, p₁.2 k * (Γ - chanQuad h Sx k) +
          b * ∑ k : K, p₂.2 k * (Γ - chanQuad h Sx k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    have hinv : invTraceC Sx = (a + b) * invTraceC Sx := by rw [hab, one_mul]
    linarith
  dsimp only
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left hL₁ ha) (mul_le_mul_of_nonneg_left hL₂ hb)

/-- Convexity of the negated dual function `-p11Dual` on `dualFeasibleSet h`. -/
theorem convexOn_neg_p11Dual (h : K → Nt → ℂ) (P Γ : ℝ) :
    ConvexOn ℝ (dualFeasibleSet h) (fun p : ℝ × (K → ℝ) ↦ -p11Dual h P Γ p.1 p.2) :=
  (concaveOn_p11Dual h P Γ).neg

/-- Supergradient inequality for `p11Dual` on `dualFeasibleSet h` at any positive-definite
minimizer `SxStar` attaining `p11Lagrangian h P Γ SxStar lam μ = p11Dual h P Γ lam μ`. -/
theorem p11Dual_supergradient (h : K → Nt → ℂ) (P Γ : ℝ) {SxStar : Matrix Nt Nt ℂ}
    (hSx : SxStar.PosDef) {lam : ℝ} {μ : K → ℝ}
    (hopt : p11Lagrangian h P Γ SxStar lam μ = p11Dual h P Γ lam μ)
    {lam' : ℝ} {μ' : K → ℝ} (hd' : (lam', μ') ∈ dualFeasibleSet h) :
    p11Dual h P Γ lam' μ' ≤ p11Dual h P Γ lam μ +
      (∑ k : K, (Γ - chanQuad h SxStar k) * (μ' k - μ k) +
        (SxStar.trace.re - P) * (lam' - lam)) := by
  obtain ⟨-, -, hA'⟩ := mem_dualFeasibleSet_iff.mp hd'
  have hle : p11Dual h P Γ lam' μ' ≤ p11Lagrangian h P Γ SxStar lam' μ' :=
    csInf_le (bddBelow_p11Lagrangian_of_posSemidef h P Γ lam' μ' hA') ⟨SxStar, hSx, rfl⟩
  have hdiff : p11Lagrangian h P Γ SxStar lam' μ' - p11Lagrangian h P Γ SxStar lam μ =
      ∑ k : K, (Γ - chanQuad h SxStar k) * (μ' k - μ k) +
        (SxStar.trace.re - P) * (lam' - lam) := by
    rw [p11Lagrangian_eq, p11Lagrangian_eq]
    have hsum : ∑ k : K, μ' k * (Γ - chanQuad h SxStar k) -
          ∑ k : K, μ k * (Γ - chanQuad h SxStar k) =
        ∑ k : K, (Γ - chanQuad h SxStar k) * (μ' k - μ k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  linarith

/-- Subgradient inequality for `-p11Dual` on `dualFeasibleSet h` with subgradient vector
`[chanQuad h SxStar k - Γ, ..., P - SxStar.trace.re]` at any positive-definite Lagrangian
minimizer `SxStar`. -/
theorem neg_p11Dual_subgradient (h : K → Nt → ℂ) (P Γ : ℝ) {SxStar : Matrix Nt Nt ℂ}
    (hSx : SxStar.PosDef) {lam : ℝ} {μ : K → ℝ}
    (hopt : p11Lagrangian h P Γ SxStar lam μ = p11Dual h P Γ lam μ)
    {lam' : ℝ} {μ' : K → ℝ} (hd' : (lam', μ') ∈ dualFeasibleSet h) :
    -p11Dual h P Γ lam μ +
      (∑ k : K, (chanQuad h SxStar k - Γ) * (μ' k - μ k) +
        (P - SxStar.trace.re) * (lam' - lam)) ≤
      -p11Dual h P Γ lam' μ' := by
  have hsup := p11Dual_supergradient h P Γ hSx hopt hd'
  have hsum : ∑ k : K, (chanQuad h SxStar k - Γ) * (μ' k - μ k) =
      -∑ k : K, (Γ - chanQuad h SxStar k) * (μ' k - μ k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Supergradient inequality for `p11Dual` specialized to `p11MinimizerMat U α` when
`dualChannelMat h lam μ = U * diag(α) * Uᴴ` has strictly positive eigenvalues `α`. -/
theorem p11Dual_supergradient_of_posDef (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ)
    {U : unitaryGroup Nt ℂ} {α : Nt → ℝ} (hα : ∀ i, 0 < α i)
    (hEVD : dualChannelMat h lam μ =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ)
    {lam' : ℝ} {μ' : K → ℝ} (hd' : (lam', μ') ∈ dualFeasibleSet h) :
    p11Dual h P Γ lam' μ' ≤ p11Dual h P Γ lam μ +
      (∑ k : K, (Γ - chanQuad h (p11MinimizerMat U α) k) * (μ' k - μ k) +
        ((p11MinimizerMat U α).trace.re - P) * (lam' - lam)) := by
  obtain ⟨hpd, hopt, -⟩ := p11Lagrangian_minimizer_of_posDef h P Γ lam μ hα hEVD
  exact p11Dual_supergradient h P Γ hpd hopt hd'

/-- Subgradient inequality for `-p11Dual` specialized to `p11MinimizerMat U α` when
`dualChannelMat h lam μ = U * diag(α) * Uᴴ` has strictly positive eigenvalues `α`. -/
theorem neg_p11Dual_subgradient_of_posDef (h : K → Nt → ℂ) (P Γ lam : ℝ) (μ : K → ℝ)
    {U : unitaryGroup Nt ℂ} {α : Nt → ℝ} (hα : ∀ i, 0 < α i)
    (hEVD : dualChannelMat h lam μ =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ)
    {lam' : ℝ} {μ' : K → ℝ} (hd' : (lam', μ') ∈ dualFeasibleSet h) :
    -p11Dual h P Γ lam μ +
      (∑ k : K, (chanQuad h (p11MinimizerMat U α) k - Γ) * (μ' k - μ k) +
        (P - (p11MinimizerMat U α).trace.re) * (lam' - lam)) ≤
      -p11Dual h P Γ lam' μ' := by
  obtain ⟨hpd, hopt, -⟩ := p11Lagrangian_minimizer_of_posDef h P Γ lam μ hα hEVD
  exact neg_p11Dual_subgradient h P Γ hpd hopt hd'

end
end DualConvexityAndSubgradient

/-! ### Section 6: Lemma 4 — Minimum Eigenvalue Concavity and Subgradient -/

section Lemma4

variable {Nt K : Type*} [Fintype Nt] [DecidableEq Nt] [Nonempty Nt] [Fintype K]

/-- Minimum eigenvalue `λ_min(A(λ, μ))` of the dual channel matrix. -/
def minEigChannelMat (h : K → Nt → ℂ) (lam : ℝ) (μ : K → ℝ) : ℝ :=
  (dualChannelMat_isHermitian h lam μ).minEigenvalue

lemma minEigChannelMat_def (h : K → Nt → ℂ) (lam : ℝ) (μ : K → ℝ) :
    minEigChannelMat h lam μ = (dualChannelMat_isHermitian h lam μ).minEigenvalue := by rfl

/-- `dualChannelMat h lam μ` is positive semidefinite iff `0 ≤ minEigChannelMat h lam μ`. -/
theorem dualChannelMat_posSemidef_iff_minEig_nonneg (h : K → Nt → ℂ) (lam : ℝ) (μ : K → ℝ) :
    (dualChannelMat h lam μ).PosSemidef ↔ 0 ≤ minEigChannelMat h lam μ :=
  (dualChannelMat_isHermitian h lam μ).posSemidef_iff_minEigenvalue_nonneg

/-- `dualChannelMat h lam μ` is positive semidefinite iff `-minEigChannelMat h lam μ ≤ 0`. -/
theorem dualChannelMat_posSemidef_iff_neg_minEig_nonpos (h : K → Nt → ℂ) (lam : ℝ) (μ : K → ℝ) :
    (dualChannelMat h lam μ).PosSemidef ↔ -minEigChannelMat h lam μ ≤ 0 := by
  rw [dualChannelMat_posSemidef_iff_minEig_nonneg, neg_nonpos]

/-- Concavity of `minEigChannelMat` in `(λ, μ)`. -/
theorem concaveOn_minEigChannelMat (h : K → Nt → ℂ) :
    ConcaveOn ℝ Set.univ (fun p : ℝ × (K → ℝ) ↦ minEigChannelMat h p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  have h1 := dualChannelMat_isHermitian h p₁.1 p₁.2
  have h2 := dualChannelMat_isHermitian h p₂.1 p₂.2
  have h1a : (a • dualChannelMat h p₁.1 p₁.2).IsHermitian := isHermitian_real_smul h1
  have h2b : (b • dualChannelMat h p₂.1 p₂.2).IsHermitian := isHermitian_real_smul h2
  have hsmul_eig : ∀ (c : ℝ) {M : Matrix Nt Nt ℂ} (hc : 0 ≤ c) (hM : M.IsHermitian)
      (hcM : (c • M).IsHermitian), c * hM.minEigenvalue ≤ hcM.minEigenvalue := by
    intro c M hc hM hcM
    obtain ⟨i, hi⟩ := hcM.isLeast_range_eigenvalues_minEigenvalue.1
    let v : EuclideanSpace ℂ Nt := hcM.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hcM.eigenvectorBasis.orthonormal.1 i
    have hinner_eq : RCLike.re ⟪v, (c • M).toEuclideanLin v⟫_ℂ = hcM.minEigenvalue := by
      have heig : (c • M).toEuclideanLin v = (hcM.minEigenvalue : ℂ) • v := by
        ext x
        have hmul := congrFun (hcM.mulVec_eigenvectorBasis i) x
        simp only [v, hi, toLpLin_apply, PiLp.smul_apply, Pi.smul_apply,
          RCLike.real_smul_eq_coe_smul (K := ℂ)] at hmul ⊢
        exact hmul
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
    have hlin : (c • M).toEuclideanLin v = (c : ℂ) • M.toEuclideanLin v := by
      ext x; simp [toLpLin_apply, Matrix.smul_mulVec, Complex.real_smul]
    have hmin_le := hM.minEigenvalue_mul_norm_sq_le_re_inner v
    rw [hv, one_pow, mul_one] at hmin_le
    rw [← hinner_eq, hlin, inner_smul_right, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left hmin_le hc
  have hcongr : (h1a.add h2b).minEigenvalue =
      (dualChannelMat_isHermitian h (a * p₁.1 + b * p₂.1) (a • p₁.2 + b • p₂.2)).minEigenvalue :=
    (h1a.add h2b).minEigenvalue_congr
      (dualChannelMat_add_smul h p₁.1 p₂.1 p₁.2 p₂.2 a b).symm _
  change a * minEigChannelMat h p₁.1 p₁.2 + b * minEigChannelMat h p₂.1 p₂.2 ≤
    minEigChannelMat h (a * p₁.1 + b * p₂.1) (a • p₁.2 + b • p₂.2)
  rw [minEigChannelMat_def, minEigChannelMat_def, minEigChannelMat_def, ← hcongr]
  linarith [h1a.le_minEigenvalue_add h2b, hsmul_eig a ha h1 h1a, hsmul_eig b hb h2 h2b]

/-- Convexity of `-minEigChannelMat` in `(λ, μ)`. -/
theorem convexOn_neg_minEigChannelMat (h : K → Nt → ℂ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × (K → ℝ) ↦ -minEigChannelMat h p.1 p.2) :=
  (concaveOn_minEigChannelMat h).neg

/-- Existence of a unit eigenvector attaining `minEigChannelMat h lam μ`. -/
theorem exists_unit_minEigenvector_dualChannelMat (h : K → Nt → ℂ)
    (lam : ℝ) (μ : K → ℝ) :
    ∃ v : EuclideanSpace ℂ Nt, ‖v‖ = 1 ∧
      dualChannelMat h lam μ *ᵥ v.ofLp = (minEigChannelMat h lam μ : ℂ) • v.ofLp := by
  have hA := dualChannelMat_isHermitian h lam μ
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  refine ⟨hA.eigenvectorBasis i, hA.eigenvectorBasis.orthonormal.1 i, ?_⟩
  rw [minEigChannelMat_def, ← hi]
  have hmul := hA.mulVec_eigenvectorBasis i
  rwa [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hmul

private lemma star_dotProduct_self_eq_norm_sq {Nt' : Type*} [Fintype Nt']
    (v : EuclideanSpace ℂ Nt') :
    star v.ofLp ⬝ᵥ v.ofLp = ((‖v‖ : ℂ) ^ 2) := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal]

private lemma re_dotProduct_dualChannelMat {Nt' K' : Type*} [Fintype Nt'] [DecidableEq Nt']
    [Fintype K'] (h : K' → Nt' → ℂ) (lam : ℝ) (μ : K' → ℝ) (v : EuclideanSpace ℂ Nt') :
    (star v.ofLp ⬝ᵥ dualChannelMat h lam μ *ᵥ v.ofLp).re =
      lam * ‖v‖ ^ 2 -
        ∑ k : K', μ k * (star v.ofLp ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ v.ofLp).re := by
  have hvv : (star v.ofLp ⬝ᵥ v.ofLp).re = ‖v‖ ^ 2 := by
    rw [star_dotProduct_self_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [dualChannelMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, hvv, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Supergradient inequality for `minEigChannelMat` at any unit eigenvector `v` attaining
`minEigChannelMat h lam μ`. -/
theorem minEigChannelMat_supergradient (h : K → Nt → ℂ) (lam : ℝ) (μ : K → ℝ)
    {v : EuclideanSpace ℂ Nt} (hv_norm : ‖v‖ = 1)
    (hv_eig : dualChannelMat h lam μ *ᵥ v.ofLp = (minEigChannelMat h lam μ : ℂ) • v.ofLp)
    (lam' : ℝ) (μ' : K → ℝ) :
    minEigChannelMat h lam' μ' ≤ minEigChannelMat h lam μ +
      ((lam' - lam) -
        ∑ k : K, (μ' k - μ k) *
          (star v.ofLp ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ v.ofLp).re) := by
  have hquad_at : (star v.ofLp ⬝ᵥ dualChannelMat h lam μ *ᵥ v.ofLp).re =
      minEigChannelMat h lam μ := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_norm_sq, hv_norm,
      Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
  have hle' : minEigChannelMat h lam' μ' ≤
      (star v.ofLp ⬝ᵥ dualChannelMat h lam' μ' *ᵥ v.ofLp).re := by
    have hmin := (dualChannelMat_isHermitian h lam' μ').minEigenvalue_mul_norm_sq_le_re_inner v
    rw [hv_norm, one_pow, mul_one, RCLike.re_eq_complex_re,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply] at hmin
    exact hmin
  have h1 := re_dotProduct_dualChannelMat h lam μ v
  have h2 := re_dotProduct_dualChannelMat h lam' μ' v
  rw [hv_norm, one_pow, mul_one] at h1 h2; rw [hquad_at] at h1
  simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith

/-- Subgradient of `-minEigChannelMat h lam μ ≤ 0` at a unit minimizing eigenvector `v`
is `[v^H H_1 v, ..., v^H H_K v, -1]`. -/
theorem neg_minEigChannelMat_subgradient (h : K → Nt → ℂ) (lam : ℝ) (μ : K → ℝ)
    {v : EuclideanSpace ℂ Nt} (hv_norm : ‖v‖ = 1)
    (hv_eig : dualChannelMat h lam μ *ᵥ v.ofLp = (minEigChannelMat h lam μ : ℂ) • v.ofLp)
    (lam' : ℝ) (μ' : K → ℝ) :
    -minEigChannelMat h lam μ +
        (∑ k : K, (star v.ofLp ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ v.ofLp).re *
          (μ' k - μ k) + (-1) * (lam' - lam)) ≤
      -minEigChannelMat h lam' μ' := by
  have hsup := minEigChannelMat_supergradient h lam μ hv_norm hv_eig lam' μ'
  have hcomm : ∑ k : K, (star v.ofLp ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ v.ofLp).re *
      (μ' k - μ k) =
      ∑ k : K, (μ' k - μ k) *
        (star v.ofLp ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ v.ofLp).re :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  linarith

end Lemma4

end Papers.arxiv_2307_11337
