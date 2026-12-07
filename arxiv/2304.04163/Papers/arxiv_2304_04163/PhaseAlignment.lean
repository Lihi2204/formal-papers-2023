module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Puguang An, Peng Yang, Xianbin Cao, Kun Guo,
Yue Gao, and Tony Q. S. Quek, "Energy-Efficient URLLC Service Provision via a Near-Space
Information Network", arXiv:2304.04163 (v6), https://arxiv.org/abs/2304.04163. Original paper
copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.Hermitian
public import Papers.arxiv_2304_04163.SystemModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Channel Enhancement via RIS Phase Alignment and MRT Precoding

This module formalizes Section III.E and Appendix C of *Energy-Efficient URLLC Service Provision
via a Near-Space Information Network* (`arXiv:2304.04163v6`), covering:

1. **Maximum-ratio transmission (MRT) precoding** (Lemma 1 and Appendix C): the row channel matrix
   $\bm{\Lambda} = \bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}$, Hermitian Gram matrix
   $\bm{\Lambda}^{\mathrm{H}}\bm{\Lambda} =
   D\,\bm{a}_{\mathrm{BS}}\bm{a}_{\mathrm{BS}}^{\mathrm{H}}$,
   exact eigenvector verification (`Module.End.HasEigenvector`) and Rayleigh-Ritz quotient
   optimality (`ContinuousLinearMap.rayleighQuotient`) for the MRT precoding vector $\bm{v}$,
   and Cauchy-Schwarz maximization of $\mathrm{SNR}_u$.
2. **Multipath double-sum SNR expansion** (Eqs. (23)–(24)): independence of $\mathrm{SNR}_u$
   from $\upsilon_{\mathrm{AoD}}$, plus explicit counterexamples documenting the missing modulus
   square / BS array gain / conjugate and misplaced squared path factor in Eqs. (23)–(24).
3. **Coherent RIS phase alignment & Dirichlet kernel gain** (Eqs. (25)–(28)): $[0, 2\pi)$-wrapped
   feasible phase shifts satisfying `IsFeasibleRisPhase` with identical RIS reflection matrix and
   array gain, coherent peak $N^2$, closed-form Dirichlet kernel power gain, and first-order
   Taylor derivative of $\Delta\psi_l(l_0) = \sin \omega_l - \sin \omega_{l_0}$.
4. **Linear programming reformulation** (Eq. (29)): equivalence of slack epigraph constraints to
   weighted-$L^1$ alignment and existence of a global minimizer over $(\omega_{l_0}, \bm{\zeta})$.

## Main declarations

* `Papers.arxiv_2304_04163.mrtPrecoder`,
  `Papers.arxiv_2304_04163.sum_norm_sq_mrtPrecoder`: Unit-norm MRT precoding vector $\bm{v}$.
* `Papers.arxiv_2304_04163.cascadedChannelMat`,
  `Papers.arxiv_2304_04163.conjTranspose_mul_cascadedChannelMat_bsHapChannel`,
  `Papers.arxiv_2304_04163.hasEigenvector_conjTranspose_mul_cascadedChannelMat_mrtPrecoder`,
  `Papers.arxiv_2304_04163.rayleighQuotient_cascadedChannelMat_bsHapChannel_le_mrtPrecoder`,
  `Papers.arxiv_2304_04163.uavSnr_le_uavSnr_mrtPrecoder`: Appendix C Gram decomposition,
  eigenvector and Rayleigh-Ritz optimality, and Lemma 1 SNR maximization.
* `Papers.arxiv_2304_04163.uavSnr_mrtPrecoder_eq_double_sum`,
  `Papers.arxiv_2304_04163.uavSnr_mrtPrecoder_eq_sum_pathArraySum`,
  `Papers.arxiv_2304_04163.eq23_verbatim_rhs_ne_uavSnr`,
  `Papers.arxiv_2304_04163.eq24_verbatim_rhs_ne_uavSnr`: Exact multipath SNR expansions and
  source formula counterexamples.
* `Papers.arxiv_2304_04163.alignedPhaseShift`, `Papers.arxiv_2304_04163.wrapPhaseTwoPi`,
  `Papers.arxiv_2304_04163.feasibleAlignedPhaseShift`,
  `Papers.arxiv_2304_04163.isFeasibleRisPhase_feasibleAlignedPhaseShift`,
  `Papers.arxiv_2304_04163.risPhaseMatrix_feasibleAlignedPhaseShift`,
  `Papers.arxiv_2304_04163.dirichletGain`,
  `Papers.arxiv_2304_04163.norm_sq_pathArraySum_eq_dirichletGain`,
  `Papers.arxiv_2304_04163.uavSnr_le_coherent_bound`,
  `Papers.arxiv_2304_04163.uavSnr_le_uavSnr_mrtPrecoder_feasibleAlignedPhaseShift_finOne`: Wrapped
  feasible RIS phases in $[0, 2\pi)$, Dirichlet kernel identity, and coherent SNR optimality.
* `Papers.arxiv_2304_04163.hasDerivAt_deltaPsi`,
  `Papers.arxiv_2304_04163.abs_deltaPsi_le_abs_sub`,
  `Papers.arxiv_2304_04163.risLpObjective`, `Papers.arxiv_2304_04163.IsRisLpFeasible`,
  `Papers.arxiv_2304_04163.risWeightedL1Obj`,
  `Papers.arxiv_2304_04163.risWeightedL1Obj_le_risLpObjective`,
  `Papers.arxiv_2304_04163.exists_isMinOn_risLpObjective`: LP reformulation and global optimum.

## Source correspondence

* Section III.E, Lemma 1, Eq. (22), and
  Appendix C, Eqs. (55)–(58) (lines 787–795, 1497–1520):
  `Papers.arxiv_2304_04163.mrtPrecoder`, `Papers.arxiv_2304_04163.cascadedChannelMat`,
  `Papers.arxiv_2304_04163.conjTranspose_mul_cascadedChannelMat_bsHapChannel`,
  `Papers.arxiv_2304_04163.hasEigenvector_conjTranspose_mul_cascadedChannelMat_mrtPrecoder`,
  `Papers.arxiv_2304_04163.rayleighQuotient_cascadedChannelMat_bsHapChannel_le_mrtPrecoder`,
  `Papers.arxiv_2304_04163.uavSnr_le_uavSnr_mrtPrecoder`.
* Section III.E, Eqs. (23)–(24) (lines 797–830):
  `Papers.arxiv_2304_04163.uavSnr_mrtPrecoder_eq_double_sum`,
  `Papers.arxiv_2304_04163.uavSnr_mrtPrecoder_eq_sum_pathArraySum`,
  `Papers.arxiv_2304_04163.uavSnr_le_coherent_bound`,
  `Papers.arxiv_2304_04163.eq23_verbatim_rhs_ne_uavSnr`,
  `Papers.arxiv_2304_04163.eq24_verbatim_rhs_ne_uavSnr`.
* Section III.E, Eqs. (25)–(28) (lines 832–850) and Eq. (11d)
  (`\phi_n \in [0, 2\pi)`, line 551):
  `Papers.arxiv_2304_04163.alignedPhaseShift`,
  `Papers.arxiv_2304_04163.feasibleAlignedPhaseShift`,
  `Papers.arxiv_2304_04163.isFeasibleRisPhase_feasibleAlignedPhaseShift`,
  `Papers.arxiv_2304_04163.dirichletGain`,
  `Papers.arxiv_2304_04163.norm_sq_pathArraySum_eq_dirichletGain`,
  `Papers.arxiv_2304_04163.uavSnr_mrtPrecoder_feasibleAlignedPhaseShift_finOne_eq`,
  `Papers.arxiv_2304_04163.uavSnr_le_uavSnr_mrtPrecoder_feasibleAlignedPhaseShift_finOne`,
  `Papers.arxiv_2304_04163.uavSnr_mrtPrecoder_feasibleAligned_le`,
  `Papers.arxiv_2304_04163.hasDerivAt_deltaPsi`,
  `Papers.arxiv_2304_04163.abs_deltaPsi_le_abs_sub`.
* Section III.E, Eq. (29) (lines 851–862):
  `Papers.arxiv_2304_04163.risLpObjective`, `Papers.arxiv_2304_04163.IsRisLpFeasible`,
  `Papers.arxiv_2304_04163.risWeightedL1Obj`,
  `Papers.arxiv_2304_04163.risWeightedL1Obj_le_risLpObjective`,
  `Papers.arxiv_2304_04163.exists_isMinOn_risLpObjective`.

## Formalization Notes

* In Section III.E, Eq. (23) (lines 800–801), the middle term omits the
  exponent $2$ on $|\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}|$, and the right-hand side writes
  $\frac{\alpha P_b G}{\sigma_0^2}$ and $\beta_l$ instead of $\frac{M |\alpha|^2 P_b G}{\sigma_0^2}$
  and $\beta_l^*$.
* In Section III.E, Eq. (24) (lines 828–830), the outer sum
  $\left|\sum_{l=1}^L \beta_l r_l\right|^2$ places the squared-modulus array gain $r_l$ inside the
  modulus squared and retains the same $\alpha$ / $\beta_l$ factors from Eq. (23).
* In Section III.E, Eq. (24) (line 830) and Eq. (27) (line 843), the normalized RIS inter-element
  spacing is printed as $d_{\mathrm{RIS}}$ without bar, whereas Eq. (25) (line 835) and Section
  II.B print $\bar{d}_{\mathrm{RIS}}$ (ratio to wavelength); our definitions take `dBarRis`
  uniformly.
* In Section III.E, Eq. (25) (line 835), $\psi_n^*(l_0)$ is not
  explicitly reduced modulo $2\pi$ into the constraint interval $[0, 2\pi)$ of Eq. (11d);
  wrapping via `wrapPhaseTwoPi` preserves the RIS matrix `risPhaseMatrix` identically while
  satisfying `IsFeasibleRisPhase`.
-/

public section

open Matrix
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2304_04163

/-! ### Section III.E & Appendix C: MRT Precoding, Gram Matrix, and Rayleigh Quotient -/

/-- Maximum-ratio transmission (MRT) precoding vector at the `M`-antenna base station:
$\bm{v} = \bm{a}_{\mathrm{BS}}(\upsilon_{\mathrm{BS}}) /
\|\bm{a}_{\mathrm{BS}}(\upsilon_{\mathrm{BS}})\|_2 =
M^{-1/2} \bm{a}_{\mathrm{BS}}(\upsilon_{\mathrm{BS}})$. -/
@[nolint defsWithUnderscore]
noncomputable def mrtPrecoder (M : ℕ) (dBarBs υBs : ℝ) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt (M : ℝ) : ℂ)⁻¹ * ulaSteeringVec M dBarBs υBs m

/-- Definitional unfolding of `mrtPrecoder`. -/
theorem mrtPrecoder_def (M : ℕ) (dBarBs υBs : ℝ) :
    mrtPrecoder M dBarBs υBs =
      fun m ↦ (Real.sqrt (M : ℝ) : ℂ)⁻¹ * ulaSteeringVec M dBarBs υBs m := by
  rfl

/-- Componentwise evaluation of `mrtPrecoder`. -/
@[simp, grind =]
lemma mrtPrecoder_apply (M : ℕ) (dBarBs υBs : ℝ) (m : Fin M) :
    mrtPrecoder M dBarBs υBs m =
      (Real.sqrt (M : ℝ) : ℂ)⁻¹ * ulaSteeringVec M dBarBs υBs m := by
  rfl

/-- Each entry of `mrtPrecoder M dBarBs υBs` has complex norm $(\sqrt{M})^{-1}$. -/
lemma norm_mrtPrecoder_apply (M : ℕ) (dBarBs υBs : ℝ) (m : Fin M) :
    ‖mrtPrecoder M dBarBs υBs m‖ = (Real.sqrt (M : ℝ))⁻¹ := by
  rw [mrtPrecoder_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_ulaSteeringVec_apply, mul_one]

/-- For `0 < M`, the MRT precoding vector has unit Euclidean norm $\sum_{m=1}^M |v_m|^2 = 1$. -/
theorem sum_norm_sq_mrtPrecoder {M : ℕ} (hM : 0 < M) (dBarBs υBs : ℝ) :
    (∑ m : Fin M, ‖mrtPrecoder M dBarBs υBs m‖ ^ 2) = 1 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  simp_rw [norm_mrtPrecoder_apply, inv_pow, Real.sq_sqrt hM_pos.le]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hM_pos.ne'

/-- Action of the rank-one BS-HAP channel matrix `bsHapChannel` on a BS precoding vector `v`. -/
theorem mulVec_bsHapChannel {N M : ℕ} (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ) (v : Fin M → ℂ) :
    (bsHapChannel α dBarRis dBarBs υRis υBs).mulVec v =
      (α * dotProduct (star (ulaSteeringVec M dBarBs υBs)) v) •
        ulaSteeringVec N dBarRis υRis := by
  ext i
  simp only [Matrix.mulVec, dotProduct, bsHapChannel_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul]
  rw [Finset.mul_sum (s := Finset.univ), Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  ring

/-- Factorization of $\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}$ for the rank-one LoS
BS-HAP channel matrix `bsHapChannel`. -/
theorem cascadedGain_bsHapChannel {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ) (v : Fin M → ℂ) :
    cascadedGain h Θ (bsHapChannel α dBarRis dBarBs υRis υBs) v =
      α * dotProduct (star h) (Θ.mulVec (ulaSteeringVec N dBarRis υRis)) *
        dotProduct (star (ulaSteeringVec M dBarBs υBs)) v := by
  rw [cascadedGain_def, mulVec_bsHapChannel, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

/-- Nonnegative scalar factor
$D = |\alpha|^2 |\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{a}_{\mathrm{RIS}}(\upsilon_{\mathrm{RIS}})|^2$
in the Appendix C rank-one Gram decomposition
$\bm{\Lambda}^{\mathrm{H}}\bm{\Lambda} =
D \bm{a}_{\mathrm{BS}}(\upsilon_{\mathrm{BS}})
\bm{a}_{\mathrm{BS}}^{\mathrm{H}}(\upsilon_{\mathrm{BS}})$. -/
@[nolint defsWithUnderscore]
noncomputable def cascadedRankOneScale {N : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (α : ℂ) (dBarRis υRis : ℝ) : ℝ :=
  ‖α‖ ^ 2 * ‖dotProduct (star h) (Θ.mulVec (ulaSteeringVec N dBarRis υRis))‖ ^ 2

/-- Definitional unfolding of `cascadedRankOneScale`. -/
theorem cascadedRankOneScale_def {N : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (α : ℂ) (dBarRis υRis : ℝ) :
    cascadedRankOneScale h Θ α dBarRis υRis =
      ‖α‖ ^ 2 * ‖dotProduct (star h) (Θ.mulVec (ulaSteeringVec N dBarRis υRis))‖ ^ 2 := by
  rfl

/-- The rank-one scale factor $D$ is always nonnegative. -/
theorem cascadedRankOneScale_nonneg {N : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (α : ℂ) (dBarRis υRis : ℝ) :
    0 ≤ cascadedRankOneScale h Θ α dBarRis υRis := by
  rw [cascadedRankOneScale_def]
  positivity

/-- Effective cascaded channel row matrix $\bm{\Lambda} = \bm{h}^{\mathrm{H}} \bm{\Theta} \bm{H} \in
\mathbb{C}^{1 \times M}$ of Appendix C. -/
@[nolint defsWithUnderscore]
def cascadedChannelMat {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin 1) (Fin M) ℂ :=
  Matrix.of fun _ m ↦ dotProduct (star h) (Θ.mulVec (H.col m))

/-- Definitional unfolding of `cascadedChannelMat`. -/
theorem cascadedChannelMat_def {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) :
    cascadedChannelMat h Θ H = Matrix.of fun _ m ↦ dotProduct (star h) (Θ.mulVec (H.col m)) := by
  rfl

/-- Entrywise evaluation of `cascadedChannelMat`. -/
@[simp, grind =]
lemma cascadedChannelMat_apply {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) (i : Fin 1) (m : Fin M) :
    cascadedChannelMat h Θ H i m = dotProduct (star h) (Θ.mulVec (H.col m)) := by
  rfl

/-- Applying $\bm{\Lambda}$ to any precoding vector $\bm{v}$ yields `cascadedGain h Θ H v`. -/
theorem cascadedChannelMat_mulVec_zero {N M : ℕ} (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) :
    (cascadedChannelMat h Θ H).mulVec v 0 = cascadedGain h Θ H v := by
  simp only [Matrix.mulVec, cascadedChannelMat_apply, cascadedGain_def, dotProduct,
    Matrix.col_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  ring

/-- Quadratic form identity $\bm{v}^{\mathrm{H}} (\bm{\Lambda}^{\mathrm{H}}\bm{\Lambda}) \bm{v}
= |\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}|^2$. -/
theorem dotProduct_star_mulVec_conjTranspose_mul_cascadedChannelMat {N M : ℕ} (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) :
    dotProduct (star v)
      (((cascadedChannelMat h Θ H).conjTranspose * cascadedChannelMat h Θ H).mulVec v) =
      (‖cascadedGain h Θ H v‖ ^ 2 : ℂ) := by
  let Λ := cascadedChannelMat h Θ H
  calc
    dotProduct (star v) ((Λ.conjTranspose * Λ).mulVec v)
      = dotProduct (star v) (Λ.conjTranspose.mulVec (Λ.mulVec v)) := by
        rw [Matrix.mulVec_mulVec]
    _ = dotProduct (Λ.conjTranspose.vecMul (star v)) (Λ.mulVec v) := by
        rw [dotProduct_mulVec]
    _ = dotProduct (star (Λ.mulVec v)) (Λ.mulVec v) := by
        have h0 : Λ.conjTranspose.vecMul (star v) = star (Λ.mulVec v) := by
          ext i
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [h0]
    _ = star (Λ.mulVec v 0) * (Λ.mulVec v 0) := by
        simp [dotProduct]
    _ = (‖cascadedGain h Θ H v‖ ^ 2 : ℂ) := by
        rw [cascadedChannelMat_mulVec_zero, Complex.star_def, Complex.conj_mul']

/-- The Gram matrix $\bm{\Lambda}^{\mathrm{H}}\bm{\Lambda}$ is Hermitian. -/
theorem isHermitian_conjTranspose_mul_cascadedChannelMat {N M : ℕ} (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) :
    ((cascadedChannelMat h Θ H).conjTranspose * cascadedChannelMat h Θ H).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self (cascadedChannelMat h Θ H)

/-- Appendix C rank-one Gram decomposition
$\bm{\Lambda}^{\mathrm{H}}\bm{\Lambda} =
D\,\bm{a}_{\mathrm{BS}}(\upsilon_{\mathrm{BS}})
\bm{a}_{\mathrm{BS}}^{\mathrm{H}}(\upsilon_{\mathrm{BS}})$
for the LoS BS-HAP channel `bsHapChannel`. -/
theorem conjTranspose_mul_cascadedChannelMat_bsHapChannel {N M : ℕ} (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ) :
    (cascadedChannelMat h Θ (bsHapChannel α dBarRis dBarBs υRis υBs)).conjTranspose *
        cascadedChannelMat h Θ (bsHapChannel α dBarRis dBarBs υRis υBs) =
      (cascadedRankOneScale h Θ α dBarRis υRis : ℂ) •
        Matrix.vecMulVec (ulaSteeringVec M dBarBs υBs) (star (ulaSteeringVec M dBarBs υBs)) := by
  ext i j
  let c : ℂ := dotProduct (star h) (Θ.mulVec (ulaSteeringVec N dBarRis υRis))
  have hentry : ∀ k : Fin M,
      cascadedChannelMat h Θ (bsHapChannel α dBarRis dBarBs υRis υBs) 0 k =
        (α * c) * star (ulaSteeringVec M dBarBs υBs k) := by
    intro k
    rw [cascadedChannelMat_apply]
    have hcol : (bsHapChannel α dBarRis dBarBs υRis υBs).col k =
        (α * star (ulaSteeringVec M dBarBs υBs k)) • ulaSteeringVec N dBarRis υRis := by
      ext r
      simp only [Matrix.col_apply, bsHapChannel_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcol, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Fin.sum_univ_one, Pi.star_apply, smul_eq_mul,
    cascadedRankOneScale_def]
  rw [hentry i, hentry j]
  have hstar_mul : star (α * c) * (α * c) = ((‖α‖ ^ 2 * ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', norm_mul]
    push_cast
    ring
  calc
    star (α * c * star (ulaSteeringVec M dBarBs υBs i)) *
        (α * c * star (ulaSteeringVec M dBarBs υBs j))
      = (star (α * c) * (α * c)) *
          (ulaSteeringVec M dBarBs υBs i * star (ulaSteeringVec M dBarBs υBs j)) := by
        simp only [star_mul, star_star]
        ring
    _ = ((‖α‖ ^ 2 * ‖c‖ ^ 2 : ℝ) : ℂ) *
          (ulaSteeringVec M dBarBs υBs i * star (ulaSteeringVec M dBarBs υBs j)) := by
        rw [hstar_mul]

/-- The MRT precoding vector `mrtPrecoder M dBarBs υBs` is an eigenvector of the Hermitian Gram
matrix $\bm{\Lambda}^{\mathrm{H}}\bm{\Lambda}$ with eigenvalue
$M D = M |\alpha|^2 |\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{a}_{\mathrm{RIS}}|^2$ when `0 < M`. -/
theorem hasEigenvector_conjTranspose_mul_cascadedChannelMat_mrtPrecoder {N M : ℕ}
    (hM : 0 < M) (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (α : ℂ)
    (dBarRis dBarBs υRis υBs : ℝ) :
    Module.End.HasEigenvector
      (Matrix.toEuclideanLin
        ((cascadedChannelMat h Θ (bsHapChannel α dBarRis dBarBs υRis υBs)).conjTranspose *
          cascadedChannelMat h Θ (bsHapChannel α dBarRis dBarBs υRis υBs)))
      (((M : ℝ) * cascadedRankOneScale h Θ α dBarRis υRis : ℝ) : ℂ)
      (WithLp.toLp 2 (mrtPrecoder M dBarBs υBs)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsqrt_ne : (Real.sqrt (M : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hM_pos).ne'
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, ?_⟩
  · ext i
    simp only [Matrix.toLpLin_apply, conjTranspose_mul_cascadedChannelMat_bsHapChannel,
      Matrix.smul_mulVec, WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
    have hdot : dotProduct (star (ulaSteeringVec M dBarBs υBs)) (mrtPrecoder M dBarBs υBs) =
        (Real.sqrt (M : ℝ) : ℂ) := by
      have hfactor : dotProduct (star (ulaSteeringVec M dBarBs υBs)) (mrtPrecoder M dBarBs υBs) =
          (Real.sqrt (M : ℝ) : ℂ)⁻¹ *
            dotProduct (star (ulaSteeringVec M dBarBs υBs)) (ulaSteeringVec M dBarBs υBs) := by
        simp only [dotProduct, mrtPrecoder_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ ↦ ?_)
        ring
      have hsq : (M : ℂ) = (Real.sqrt (M : ℝ) : ℂ) * (Real.sqrt (M : ℝ) : ℂ) := by
        exact_mod_cast (Real.mul_self_sqrt hM_pos.le).symm
      rw [hfactor, dotProduct_star_ulaSteeringVec_self, hsq, inv_mul_cancel_left₀ hsqrt_ne]
    have hmul : (Matrix.vecMulVec (ulaSteeringVec M dBarBs υBs)
        (star (ulaSteeringVec M dBarBs υBs))).mulVec (mrtPrecoder M dBarBs υBs) i =
        (M : ℂ) * mrtPrecoder M dBarBs υBs i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
      have hsum : (∑ j : Fin M,
          ulaSteeringVec M dBarBs υBs i * star (ulaSteeringVec M dBarBs υBs j) *
            mrtPrecoder M dBarBs υBs j) =
          ulaSteeringVec M dBarBs υBs i *
            dotProduct (star (ulaSteeringVec M dBarBs υBs)) (mrtPrecoder M dBarBs υBs) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        simp [mul_assoc]
      have hMsqrt : (M : ℂ) * (Real.sqrt (M : ℝ) : ℂ)⁻¹ = (Real.sqrt (M : ℝ) : ℂ) := by
        have hsq : (M : ℂ) = (Real.sqrt (M : ℝ) : ℂ) * (Real.sqrt (M : ℝ) : ℂ) := by
          exact_mod_cast (Real.mul_self_sqrt hM_pos.le).symm
        rw [hsq, mul_inv_cancel_right₀ hsqrt_ne]
      rw [hsum, hdot, mrtPrecoder_apply]
      calc
        ulaSteeringVec M dBarBs υBs i * (Real.sqrt (M : ℝ) : ℂ)
          = (Real.sqrt (M : ℝ) : ℂ) * ulaSteeringVec M dBarBs υBs i := mul_comm _ _
        _ = (M : ℂ) * (Real.sqrt (M : ℝ) : ℂ)⁻¹ * ulaSteeringVec M dBarBs υBs i := by
            rw [hMsqrt]
        _ = (M : ℂ) * ((Real.sqrt (M : ℝ) : ℂ)⁻¹ * ulaSteeringVec M dBarBs υBs i) := by ring
    rw [hmul, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  · intro hzero
    have hnorm : (∑ m : Fin M, ‖mrtPrecoder M dBarBs υBs m‖ ^ 2) = 1 :=
      sum_norm_sq_mrtPrecoder hM dBarBs υBs
    have hentry : ∀ m : Fin M, mrtPrecoder M dBarBs υBs m = 0 := fun m ↦ by
      have hm := congrArg (fun u : EuclideanSpace ℂ (Fin M) ↦ u.ofLp m) hzero
      simpa using hm
    have hzero_sum : (∑ m : Fin M, ‖mrtPrecoder M dBarBs υBs m‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero (fun m _ ↦ ?_)
      rw [hentry m, norm_zero, zero_pow (by norm_num)]
    linarith

/-- The squared magnitude of the cascaded channel gain factors as
$|\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}|^2 =
D |\bm{a}_{\mathrm{BS}}^{\mathrm{H}}(\upsilon_{\mathrm{BS}})\bm{v}|^2$. -/
theorem norm_sq_cascadedGain_bsHapChannel {N M : ℕ} (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ) (v : Fin M → ℂ) :
    ‖cascadedGain h Θ (bsHapChannel α dBarRis dBarBs υRis υBs) v‖ ^ 2 =
      cascadedRankOneScale h Θ α dBarRis υRis *
        ‖dotProduct (star (ulaSteeringVec M dBarBs υBs)) v‖ ^ 2 := by
  rw [cascadedGain_bsHapChannel, cascadedRankOneScale_def, norm_mul, norm_mul]
  ring

/-- Cauchy-Schwarz inequality for a finite sum of real numbers:
$(\sum_{m=1}^M x_m)^2 \le M \sum_{m=1}^M x_m^2$. -/
lemma sq_sum_le_card_mul_sum_sq {M : ℕ} (x : Fin M → ℝ) :
    (∑ m : Fin M, x m) ^ 2 ≤ (M : ℝ) * ∑ m : Fin M, x m ^ 2 := by
  have h_nonneg : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, (x i - x j) ^ 2 :=
    Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ sq_nonneg _))
  have h_expand :
      (∑ i : Fin M, ∑ j : Fin M, (x i - x j) ^ 2) =
        2 * ((M : ℝ) * ∑ m : Fin M, x m ^ 2 - (∑ m : Fin M, x m) ^ 2) := by
    have h_inner : ∀ i : Fin M,
        (∑ j : Fin M, (x i - x j) ^ 2) =
          (M : ℝ) * x i ^ 2 - 2 * x i * (∑ j : Fin M, x j) + ∑ j : Fin M, x j ^ 2 := by
      intro i
      have h_sub : ∀ j : Fin M, (x i - x j) ^ 2 = (x i ^ 2 - 2 * x i * x j) + x j ^ 2 := by
        intro j
        ring
      simp_rw [h_sub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h_inner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_mul :
        (∑ x_1 : Fin M, 2 * x x_1) * ∑ j : Fin M, x j = 2 * (∑ m : Fin M, x m) ^ 2 := by
      rw [← Finset.mul_sum]
      ring
    rw [h_mul]
    ring
  linarith

/-- Cauchy-Schwarz inequality for the ULA steering vector inner product:
$|\bm{a}_{\mathrm{BS}}^{\mathrm{H}}(\upsilon_{\mathrm{BS}})\bm{v}|^2 \le
M \sum_{m=1}^M |v_m|^2$. -/
theorem norm_sq_dotProduct_star_ulaSteeringVec_le {M : ℕ} (dBarBs υBs : ℝ) (v : Fin M → ℂ) :
    ‖dotProduct (star (ulaSteeringVec M dBarBs υBs)) v‖ ^ 2 ≤
      (M : ℝ) * ∑ m : Fin M, ‖v m‖ ^ 2 := by
  have h_norm : ‖dotProduct (star (ulaSteeringVec M dBarBs υBs)) v‖ ≤ ∑ m : Fin M, ‖v m‖ := by
    calc
      ‖dotProduct (star (ulaSteeringVec M dBarBs υBs)) v‖
        = ‖∑ m : Fin M, star (ulaSteeringVec M dBarBs υBs m) * v m‖ := rfl
      _ ≤ ∑ m : Fin M, ‖star (ulaSteeringVec M dBarBs υBs m) * v m‖ := norm_sum_le _ _
      _ = ∑ m : Fin M, ‖v m‖ := by
        refine Finset.sum_congr rfl (fun m _ ↦ ?_)
        rw [norm_mul, norm_star, norm_ulaSteeringVec_apply, one_mul]
  calc
    ‖dotProduct (star (ulaSteeringVec M dBarBs υBs)) v‖ ^ 2
      ≤ (∑ m : Fin M, ‖v m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h_norm 2
    _ ≤ (M : ℝ) * ∑ m : Fin M, ‖v m‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq (fun m ↦ ‖v m‖)

/-- The inner product $\bm{a}_{\mathrm{BS}}^{\mathrm{H}}(\upsilon_{\mathrm{BS}})\bm{v}$ evaluated
at the MRT precoder equals $\sqrt{M}$ when `0 < M`. -/
theorem dotProduct_star_ulaSteeringVec_mrtPrecoder {M : ℕ} (hM : 0 < M) (dBarBs υBs : ℝ) :
    dotProduct (star (ulaSteeringVec M dBarBs υBs)) (mrtPrecoder M dBarBs υBs) =
      (Real.sqrt (M : ℝ) : ℂ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsqrt_ne : (Real.sqrt (M : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hM_pos).ne'
  calc
    dotProduct (star (ulaSteeringVec M dBarBs υBs)) (mrtPrecoder M dBarBs υBs)
      = (Real.sqrt (M : ℝ) : ℂ)⁻¹ *
          dotProduct (star (ulaSteeringVec M dBarBs υBs)) (ulaSteeringVec M dBarBs υBs) := by
        simp only [dotProduct, mrtPrecoder_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ ↦ ?_)
        ring
    _ = (Real.sqrt (M : ℝ) : ℂ)⁻¹ * (M : ℂ) := by
        rw [dotProduct_star_ulaSteeringVec_self]
    _ = (Real.sqrt (M : ℝ) : ℂ)⁻¹ * ((Real.sqrt (M : ℝ) : ℂ) * (Real.sqrt (M : ℝ) : ℂ)) := by
        congr 1
        exact_mod_cast (Real.mul_self_sqrt hM_pos.le).symm
    _ = (Real.sqrt (M : ℝ) : ℂ) := inv_mul_cancel_left₀ hsqrt_ne _

/-- Under MRT precoding with `0 < M`, $|\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}|^2 = M D$. -/
theorem norm_sq_cascadedGain_bsHapChannel_mrtPrecoder {N M : ℕ} (hM : 0 < M)
    (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ) :
    ‖cascadedGain h Θ (bsHapChannel α dBarRis dBarBs υRis υBs) (mrtPrecoder M dBarBs υBs)‖ ^ 2 =
      (M : ℝ) * cascadedRankOneScale h Θ α dBarRis υRis := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [norm_sq_cascadedGain_bsHapChannel, dotProduct_star_ulaSteeringVec_mrtPrecoder hM,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hM_pos.le, mul_comm]

/-- Canonical Rayleigh quotient of $\bm{\Lambda}^{\mathrm{H}}\bm{\Lambda}$ on
`EuclideanSpace ℂ (Fin M)` equals $|\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}|^2 / \|\bm{v}\|_2^2$
for $\bm{v} \neq \bm{0}$. -/
theorem rayleighQuotient_cascadedChannelMat {N M : ℕ} (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) :
    let T := (Matrix.toEuclideanLin
      ((cascadedChannelMat h Θ H).conjTranspose * cascadedChannelMat h Θ H)).toContinuousLinearMap
    T.rayleighQuotient (WithLp.toLp 2 v) =
      ‖cascadedGain h Θ H v‖ ^ 2 / ∑ m : Fin M, ‖v m‖ ^ 2 := by
  intro T
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
  have hinner :
      inner ℂ (T (WithLp.toLp 2 v)) (WithLp.toLp 2 v) =
        ((‖cascadedGain h Θ H v‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hstar :
        (WithLp.toLp 2 v).ofLp ⬝ᵥ star (T (WithLp.toLp 2 v)).ofLp =
          star (dotProduct (star v)
            (((cascadedChannelMat h Θ H).conjTranspose *
              cascadedChannelMat h Θ H).mulVec v)) := by
      change v ⬝ᵥ star (((cascadedChannelMat h Θ H).conjTranspose *
          cascadedChannelMat h Θ H).mulVec v) = _
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    rw [hstar, dotProduct_star_mulVec_conjTranspose_mul_cascadedChannelMat]
    norm_cast
    simp
  rw [hinner, RCLike.re_eq_complex_re, Complex.ofReal_re, PiLp.norm_sq_eq_of_L2]

/-- Rayleigh-Ritz optimality of MRT precoding via `ContinuousLinearMap.rayleighQuotient`: for any
nonzero BS precoder $\bm{v} \in \mathbb{C}^M$ and `0 < M`, the Rayleigh quotient of
$\bm{\Lambda}^{\mathrm{H}}\bm{\Lambda}$ is maximized at `mrtPrecoder M dBarBs υBs`, attaining the
eigenvalue $M D$. -/
theorem rayleighQuotient_cascadedChannelMat_bsHapChannel_le_mrtPrecoder {N M : ℕ} (hM : 0 < M)
    (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ)
    {v : Fin M → ℂ} (hv : v ≠ 0) :
    let Λ := cascadedChannelMat h Θ (bsHapChannel α dBarRis dBarBs υRis υBs)
    let T := (Matrix.toEuclideanLin (Λ.conjTranspose * Λ)).toContinuousLinearMap
    T.rayleighQuotient (WithLp.toLp 2 v) ≤
        T.rayleighQuotient (WithLp.toLp 2 (mrtPrecoder M dBarBs υBs)) ∧
      T.rayleighQuotient (WithLp.toLp 2 (mrtPrecoder M dBarBs υBs)) =
        (M : ℝ) * cascadedRankOneScale h Θ α dBarRis υRis := by
  intro Λ T
  have hnorm_pos : 0 < ∑ m : Fin M, ‖v m‖ ^ 2 := by
    obtain ⟨m0, hm0⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun m _ ↦ sq_nonneg ‖v m‖)
      ⟨m0, Finset.mem_univ m0, sq_pos_of_pos (norm_pos_iff.mpr hm0)⟩
  have hT_mrt :
      T.rayleighQuotient (WithLp.toLp 2 (mrtPrecoder M dBarBs υBs)) =
        (M : ℝ) * cascadedRankOneScale h Θ α dBarRis υRis := by
    rw [rayleighQuotient_cascadedChannelMat, sum_norm_sq_mrtPrecoder hM, div_one,
      norm_sq_cascadedGain_bsHapChannel_mrtPrecoder hM]
  refine ⟨?_, hT_mrt⟩
  rw [hT_mrt, rayleighQuotient_cascadedChannelMat, div_le_iff₀ hnorm_pos,
    norm_sq_cascadedGain_bsHapChannel]
  have hcs := norm_sq_dotProduct_star_ulaSteeringVec_le dBarBs υBs v
  calc
    cascadedRankOneScale h Θ α dBarRis υRis *
        ‖dotProduct (star (ulaSteeringVec M dBarBs υBs)) v‖ ^ 2 ≤
      cascadedRankOneScale h Θ α dBarRis υRis * ((M : ℝ) * ∑ m : Fin M, ‖v m‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (cascadedRankOneScale_nonneg h Θ α dBarRis υRis)
    _ = (M : ℝ) * cascadedRankOneScale h Θ α dBarRis υRis * ∑ m : Fin M, ‖v m‖ ^ 2 := by
        ring

/-- For any BS-HAP-UAV channel and RIS phase matrix $\bm{\Theta}$, MRT precoding maximizes
$\mathrm{SNR}_u$ over all unit-norm BS precoding vectors $\bm{v} \in \mathbb{C}^M$. -/
theorem uavSnr_le_uavSnr_mrtPrecoder {N M : ℕ} {Pb G σ0Sq : ℝ}
    (hPb : 0 ≤ Pb) (hG : 0 ≤ G) (hσ : 0 < σ0Sq) (hM : 0 < M)
    (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (α : ℂ)
    (dBarRis dBarBs υRis υBs : ℝ) (v : Fin M → ℂ)
    (hv : (∑ m : Fin M, ‖v m‖ ^ 2) = 1) :
    uavSnr Pb G σ0Sq h Θ (bsHapChannel α dBarRis dBarBs υRis υBs) v ≤
      uavSnr Pb G σ0Sq h Θ (bsHapChannel α dBarRis dBarBs υRis υBs)
        (mrtPrecoder M dBarBs υBs) := by
  rw [uavSnr_def, uavSnr_def]
  refine div_le_div_of_nonneg_right ?_ hσ.le
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hPb hG)
  rw [norm_sq_cascadedGain_bsHapChannel, norm_sq_cascadedGain_bsHapChannel_mrtPrecoder hM,
    mul_comm (M : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (cascadedRankOneScale_nonneg h Θ α dBarRis υRis)
  calc
    ‖dotProduct (star (ulaSteeringVec M dBarBs υBs)) v‖ ^ 2
      ≤ (M : ℝ) * ∑ m : Fin M, ‖v m‖ ^ 2 := norm_sq_dotProduct_star_ulaSteeringVec_le dBarBs υBs v
    _ = (M : ℝ) := by rw [hv, mul_one]

/-! ### Section III.E: Double-Sum SNR Expansion and Source Formula Notes -/

/-- Componentwise action of `risPhaseMatrix θ` on a vector `w : Fin N → ℂ`. -/
@[simp, grind =]
lemma mulVec_risPhaseMatrix_apply {N : ℕ} (θ : Fin N → ℝ) (w : Fin N → ℂ) (n : Fin N) :
    (risPhaseMatrix θ).mulVec w n = Complex.exp (Complex.I * (θ n : ℂ)) * w n := by
  rw [risPhaseMatrix_def, Matrix.mulVec_diagonal]

/-- Explicit double-sum expansion of
$\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{a}_{\mathrm{RIS}}(\upsilon_{\mathrm{RIS}})$. -/
theorem dotProduct_star_hapUavChannel_risPhaseMatrix_ulaSteeringVec {N L : ℕ}
    (β : Fin L → ℂ) (θ : Fin N → ℝ) (dBarRis υRis : ℝ) (ω : Fin L → ℝ) :
    dotProduct (star (hapUavChannel β dBarRis ω))
      ((risPhaseMatrix θ).mulVec (ulaSteeringVec N dBarRis υRis)) =
      ∑ n : Fin N, ∑ l : Fin L, star (β l) *
        Complex.exp (Complex.I * ((θ n : ℂ) +
          2 * Real.pi * (n : ℝ) * dBarRis * (Real.sin (ω l) - Real.sin υRis))) := by
  simp only [dotProduct, Pi.star_apply, hapUavChannel_apply, mulVec_risPhaseMatrix_apply,
    ulaSteeringVec_apply, star_sum, star_mul', Finset.sum_mul]
  refine Finset.sum_congr rfl (fun n _ ↦ Finset.sum_congr rfl (fun l _ ↦ ?_))
  rw [mul_assoc, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Double-sum expansion of $\mathrm{SNR}_u$ under MRT precoding, showing independence from
$\upsilon_{\mathrm{BS}}$ and $\bar{d}_{\mathrm{BS}}$. -/
theorem uavSnr_mrtPrecoder_eq_double_sum {N M L : ℕ} (hM : 0 < M)
    (Pb G σ0Sq : ℝ) (β : Fin L → ℂ) (θ : Fin N → ℝ) (α : ℂ)
    (dBarRis dBarBs υRis υBs : ℝ) (ω : Fin L → ℝ) :
    uavSnr Pb G σ0Sq (hapUavChannel β dBarRis ω) (risPhaseMatrix θ)
      (bsHapChannel α dBarRis dBarBs υRis υBs) (mrtPrecoder M dBarBs υBs) =
      (Pb * G * (M : ℝ) * ‖α‖ ^ 2 / σ0Sq) *
        ‖∑ n : Fin N, ∑ l : Fin L, star (β l) *
          Complex.exp (Complex.I * ((θ n : ℂ) +
            2 * Real.pi * (n : ℝ) * dBarRis * (Real.sin (ω l) - Real.sin υRis)))‖ ^ 2 := by
  rw [uavSnr_def, norm_sq_cascadedGain_bsHapChannel_mrtPrecoder hM, cascadedRankOneScale_def,
    dotProduct_star_hapUavChannel_risPhaseMatrix_ulaSteeringVec]
  ring

/-- Counterexample for Eq. (23): with $N = 1$, $M = 2$, $L = 1$,
$P_b = G = \sigma_0^2 = 1$, $\alpha = 2$, $\beta_0 = 1 + i$, $\theta_0 = 0$, the exact
$\mathrm{SNR}_u$ is $16$, whereas the printed RHS $\alpha \frac{P_b G}{\sigma_0^2} |\dots|^2$
evaluates to $4 \ne 16$, and the unsquared middle term evaluates to $4 \ne 16$. -/
theorem eq23_verbatim_rhs_ne_uavSnr :
    let h := hapUavChannel (N := 1) (L := 1) (fun _ ↦ 1 + Complex.I) 0 (fun _ ↦ 0)
    let Θ := risPhaseMatrix (N := 1) (fun _ ↦ 0)
    let H := bsHapChannel (N := 1) (M := 2) 2 0 0 0 0
    let v := mrtPrecoder 2 0 0
    let verbatimMiddle : ℝ := 1 * 1 * ‖cascadedGain h Θ H v‖ / 1
    let verbatimRhs : ℂ :=
      (2 * 1 * 1 / 1 : ℂ) *
        (‖∑ n : Fin 1, ∑ _l : Fin 1, (1 + Complex.I) *
          Complex.exp (Complex.I * ((0 : ℂ) + 2 * Real.pi * (n : ℝ) * 0 *
            (Real.sin 0 - Real.sin 0)))‖ ^ 2 : ℂ)
    uavSnr 1 1 1 h Θ H v = 16 ∧
      verbatimMiddle = 4 ∧ verbatimRhs = (4 : ℂ) ∧
      verbatimMiddle ≠ uavSnr 1 1 1 h Θ H v ∧
      verbatimRhs ≠ (uavSnr 1 1 1 h Θ H v : ℂ) := by
  intro h Θ H v verbatimMiddle verbatimRhs
  have hv_sq : (∑ m : Fin 2, ‖v m‖ ^ 2) = 1 := sum_norm_sq_mrtPrecoder (by norm_num) 0 0
  have hgain : ‖cascadedGain h Θ H v‖ = 4 := by
    have hsq := norm_sq_cascadedGain_bsHapChannel_mrtPrecoder (N := 1) (M := 2) (by norm_num)
      h Θ 2 0 0 0 0
    have hc : cascadedRankOneScale h Θ 2 0 0 = 8 := by
      rw [cascadedRankOneScale_def]
      have hdot : dotProduct (star h) (Θ.mulVec (ulaSteeringVec 1 0 0)) = 1 - Complex.I := by
        simp [h, Θ, dotProduct]
        ring
      have h1I : ‖1 - Complex.I‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        norm_num
      rw [hdot, h1I]
      norm_num
    rw [hc] at hsq
    have hnorm : ‖cascadedGain h Θ H v‖ ^ 2 = 4 ^ 2 := by
      dsimp [H, v]
      rw [hsq]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm
  have hsnr : uavSnr 1 1 1 h Θ H v = 16 := by
    rw [uavSnr_def, hgain]
    norm_num
  have hmid : verbatimMiddle = 4 := by
    dsimp [verbatimMiddle]
    rw [hgain]
    norm_num
  have hrhs : verbatimRhs = 4 := by
    simp only [verbatimRhs, Fin.sum_univ_one, mul_one, div_one, sub_self, mul_zero, add_zero,
      Complex.exp_zero, Real.sin_zero]
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  exact ⟨hsnr, hmid, hrhs, by linarith, by rw [hsnr, hrhs]; norm_num⟩

/-! ### Section III.E: Wrapped Coherent RIS Phase Shifts and Dirichlet Kernel -/

/-- Wrap any real phase angle into the half-open interval $[0, 2\pi)$ while preserving
`Complex.exp (Complex.I * ·)`. -/
@[nolint defsWithUnderscore]
noncomputable def wrapPhaseTwoPi (x : ℝ) : ℝ :=
  Int.fract (x / (2 * Real.pi)) * (2 * Real.pi)

/-- Definitional unfolding of `wrapPhaseTwoPi`. -/
theorem wrapPhaseTwoPi_def (x : ℝ) :
    wrapPhaseTwoPi x = Int.fract (x / (2 * Real.pi)) * (2 * Real.pi) := by
  rfl

/-- `wrapPhaseTwoPi x` always lies in $[0, 2\pi)$. -/
theorem wrapPhaseTwoPi_mem_Ico (x : ℝ) : wrapPhaseTwoPi x ∈ Set.Ico 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [wrapPhaseTwoPi_def]
  exact ⟨mul_nonneg (Int.fract_nonneg _) h2pi.le,
    (mul_lt_iff_lt_one_left h2pi).mpr (Int.fract_lt_one _)⟩

/-- Wrapping a real angle into $[0, 2\pi)$ preserves $e^{j \phi}$. -/
@[simp, grind =]
theorem exp_I_wrapPhaseTwoPi (x : ℝ) :
    Complex.exp (Complex.I * (wrapPhaseTwoPi x : ℂ)) = Complex.exp (Complex.I * (x : ℂ)) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdecomp : x = (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + wrapPhaseTwoPi x := by
    rw [wrapPhaseTwoPi_def]
    have hfl : (⌊x / (2 * Real.pi)⌋ : ℝ) + Int.fract (x / (2 * Real.pi)) = x / (2 * Real.pi) :=
      Int.floor_add_fract _
    calc
      x = (x / (2 * Real.pi)) * (2 * Real.pi) := (div_mul_cancel₀ x h2pi).symm
      _ = ((⌊x / (2 * Real.pi)⌋ : ℝ) + Int.fract (x / (2 * Real.pi))) * (2 * Real.pi) := by
          rw [hfl]
      _ = (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) +
            Int.fract (x / (2 * Real.pi)) * (2 * Real.pi) := by ring
  have hcexp : Complex.exp (Complex.I * (x : ℂ)) =
      Complex.exp ((⌊x / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi * Complex.I)) *
        Complex.exp (Complex.I * (wrapPhaseTwoPi x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hdecomp
    push_cast at hc
    calc
      Complex.I * (x : ℂ) =
          Complex.I * ((⌊x / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi) + (wrapPhaseTwoPi x : ℂ)) := by
        rw [← hc]
      _ = (⌊x / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi * Complex.I) +
            Complex.I * (wrapPhaseTwoPi x : ℂ) := by ring
  rw [hcexp, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Coherent phase-alignment shift
$\psi_n^*(l_0) =
\theta_0 - 2\pi n \bar{d}_{\mathrm{RIS}}(\sin \omega_{l_0} - \sin \upsilon_{\mathrm{AoA}})$
for the `n`-th RIS element aligned with path $l_0$. -/
@[nolint defsWithUnderscore]
noncomputable def alignedPhaseShift (θ0 dBarRis ωl0 υAoA : ℝ) (n : ℕ) : ℝ :=
  θ0 - 2 * Real.pi * (n : ℝ) * dBarRis * (Real.sin ωl0 - Real.sin υAoA)

/-- Definitional unfolding of `alignedPhaseShift`. -/
theorem alignedPhaseShift_def (θ0 dBarRis ωl0 υAoA : ℝ) (n : ℕ) :
    alignedPhaseShift θ0 dBarRis ωl0 υAoA n =
      θ0 - 2 * Real.pi * (n : ℝ) * dBarRis * (Real.sin ωl0 - Real.sin υAoA) := by
  rfl

/-- Wrapped coherent RIS phase shift $\psi_n^*(l_0) \bmod 2\pi \in [0, 2\pi)$, satisfying the
feasible phase shift constraint of Eq. (11d). -/
@[nolint defsWithUnderscore]
noncomputable def feasibleAlignedPhaseShift (θ0 dBarRis ωl0 υAoA : ℝ) (n : ℕ) : ℝ :=
  wrapPhaseTwoPi (alignedPhaseShift θ0 dBarRis ωl0 υAoA n)

/-- Definitional unfolding of `feasibleAlignedPhaseShift`. -/
theorem feasibleAlignedPhaseShift_def (θ0 dBarRis ωl0 υAoA : ℝ) (n : ℕ) :
    feasibleAlignedPhaseShift θ0 dBarRis ωl0 υAoA n =
      wrapPhaseTwoPi (alignedPhaseShift θ0 dBarRis ωl0 υAoA n) := by
  rfl

/-- The wrapped coherent RIS phase shift profile satisfies `IsFeasibleRisPhase` ($\phi_n \in
[0, 2\pi)$ for all $n$). -/
theorem isFeasibleRisPhase_feasibleAlignedPhaseShift (N : ℕ) (θ0 dBarRis ωl0 υAoA : ℝ) :
    IsFeasibleRisPhase (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υAoA n) := by
  rw [isFeasibleRisPhase_iff]
  intro n
  exact wrapPhaseTwoPi_mem_Ico _

/-- Wrapping `alignedPhaseShift` into $[0, 2\pi)$ produces the exact same diagonal RIS reflection
matrix `risPhaseMatrix`. -/
theorem risPhaseMatrix_feasibleAlignedPhaseShift (N : ℕ) (θ0 dBarRis ωl0 υAoA : ℝ) :
    risPhaseMatrix (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υAoA n) =
      risPhaseMatrix (fun n : Fin N ↦ alignedPhaseShift θ0 dBarRis ωl0 υAoA n) := by
  rw [risPhaseMatrix_def, risPhaseMatrix_def]
  congr 1
  ext n
  exact exp_I_wrapPhaseTwoPi _

/-- Angular sine difference $\Delta\psi_l(l_0) = \sin \omega_l - \sin \omega_{l_0}$. -/
@[nolint defsWithUnderscore]
noncomputable def deltaPsi (ωl ωl0 : ℝ) : ℝ :=
  Real.sin ωl - Real.sin ωl0

/-- Definitional unfolding of `deltaPsi`. -/
theorem deltaPsi_def (ωl ωl0 : ℝ) :
    deltaPsi ωl ωl0 = Real.sin ωl - Real.sin ωl0 := by
  rfl

/-- Along the aligned reference path ($\omega_l = \omega_{l_0}$), `deltaPsi` vanishes. -/
@[simp, grind =]
lemma deltaPsi_self (ωl : ℝ) : deltaPsi ωl ωl = 0 :=
  sub_self (Real.sin ωl)

/-- Per-path complex RIS array factor
$\sum_{n=0}^{N-1}
\exp(j(\theta_n + 2\pi n \bar{d}_{\mathrm{RIS}}(\sin \omega_l - \sin \upsilon_{\mathrm{AoA}})))$. -/
@[nolint defsWithUnderscore]
noncomputable def pathArraySum {N : ℕ} (θ : Fin N → ℝ) (dBarRis ωl υAoA : ℝ) : ℂ :=
  ∑ n : Fin N, Complex.exp (Complex.I * ((θ n : ℂ) +
    2 * Real.pi * (n : ℝ) * dBarRis * (Real.sin ωl - Real.sin υAoA)))

/-- Definitional unfolding of `pathArraySum`. -/
theorem pathArraySum_def {N : ℕ} (θ : Fin N → ℝ) (dBarRis ωl υAoA : ℝ) :
    pathArraySum θ dBarRis ωl υAoA =
      ∑ n : Fin N, Complex.exp (Complex.I * ((θ n : ℂ) +
        2 * Real.pi * (n : ℝ) * dBarRis * (Real.sin ωl - Real.sin υAoA))) := by
  rfl

/-- Wrapping RIS phases into $[0, 2\pi)$ preserves `pathArraySum`. -/
theorem pathArraySum_feasibleAlignedPhaseShift (N : ℕ) (θ0 dBarRis ωl ωl0 υAoA : ℝ) :
    pathArraySum (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υAoA n)
        dBarRis ωl υAoA =
      pathArraySum (fun n : Fin N ↦ alignedPhaseShift θ0 dBarRis ωl0 υAoA n)
        dBarRis ωl υAoA := by
  rw [pathArraySum_def, pathArraySum_def]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [mul_add, Complex.exp_add, mul_add, Complex.exp_add, feasibleAlignedPhaseShift_def,
    exp_I_wrapPhaseTwoPi]

/-- Path-wise rearrangement of $\mathrm{SNR}_u$ under MRT precoding in terms of `pathArraySum`. -/
theorem uavSnr_mrtPrecoder_eq_sum_pathArraySum {N M L : ℕ} (hM : 0 < M)
    (Pb G σ0Sq : ℝ) (β : Fin L → ℂ) (θ : Fin N → ℝ) (α : ℂ)
    (dBarRis dBarBs υRis υBs : ℝ) (ω : Fin L → ℝ) :
    uavSnr Pb G σ0Sq (hapUavChannel β dBarRis ω) (risPhaseMatrix θ)
      (bsHapChannel α dBarRis dBarBs υRis υBs) (mrtPrecoder M dBarBs υBs) =
      (Pb * G * (M : ℝ) * ‖α‖ ^ 2 / σ0Sq) *
        ‖∑ l : Fin L, star (β l) * pathArraySum θ dBarRis (ω l) υRis‖ ^ 2 := by
  rw [uavSnr_mrtPrecoder_eq_double_sum hM, Finset.sum_comm]
  simp only [pathArraySum_def, Finset.mul_sum]

/-- Counterexample for Eq. (24): with $N = 2$, $M = 1$, $L = 2$,
$\alpha = 1$, $\beta = [1, 1]$, $\theta = [0, 0]$, $\bar{d}_{\mathrm{RIS}} = 1/2$,
$\omega = [0, \pi/2]$, $\upsilon_{\mathrm{AoA}} = 0$, and $P_b = G = \sigma_0^2 = 1$, the array
sums are $s_0 = 2$ ($r_0 = 4$) and $s_1 = 0$ ($r_1 = 0$), so `uavSnr` equals
$|\beta_0^* s_0 + \beta_1^* s_1|^2 = 4$, whereas the verbatim Eq. (24) right-hand side evaluates
to $|\beta_0 r_0 + \beta_1 r_1|^2 = |4 + 0|^2 = 16 \ne 4$. -/
theorem eq24_verbatim_rhs_ne_uavSnr :
    let β : Fin 2 → ℂ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := fun _ ↦ 0
    let ω : Fin 2 → ℝ := ![0, Real.pi / 2]
    let h := hapUavChannel β (1 / 2) ω
    let Θ := risPhaseMatrix θ
    let H := bsHapChannel (N := 2) (M := 1) 1 (1 / 2) 0 0 0
    let v := mrtPrecoder 1 0 0
    let verbatimEq24 : ℂ :=
      1 * (‖∑ l : Fin 2, β l * ((‖pathArraySum θ (1 / 2) (ω l) 0‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 : ℂ)
    uavSnr 1 1 1 h Θ H v = 4 ∧ verbatimEq24 = 16 ∧
      verbatimEq24 ≠ (uavSnr 1 1 1 h Θ H v : ℂ) := by
  intro β θ ω h Θ H v verbatimEq24
  have hsum0 : pathArraySum θ (1 / 2) (ω 0) 0 = 2 := by
    simp [pathArraySum_def, θ, ω]
  have hsum1 : pathArraySum θ (1 / 2) (ω 1) 0 = 0 := by
    rw [pathArraySum_def, Fin.sum_univ_two]
    simp only [θ, ω, Matrix.cons_val_one, Matrix.cons_val_zero, Real.sin_pi_div_two, Real.sin_zero]
    norm_num
    rw [show Complex.I * (2 * (Real.pi : ℂ) * (1 / 2)) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
    norm_num
  have hsnr : uavSnr 1 1 1 h Θ H v = 4 := by
    rw [uavSnr_mrtPrecoder_eq_sum_pathArraySum (M := 1) (by norm_num), Fin.sum_univ_two, hsum0,
      hsum1]
    simp [β]
    norm_num
  have hverb : verbatimEq24 = 16 := by
    simp only [verbatimEq24, Fin.sum_univ_two, hsum0, hsum1, β]
    norm_num
  refine ⟨hsnr, hverb, ?_⟩
  rw [hsnr, hverb]
  norm_num

/-- For any RIS phase vector $\bm{\theta}$, the squared magnitude of `pathArraySum` is at most
$N^2$. -/
theorem norm_sq_pathArraySum_le {N : ℕ} (θ : Fin N → ℝ) (dBarRis ωl υAoA : ℝ) :
    ‖pathArraySum θ dBarRis ωl υAoA‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
  have h_norm : ‖pathArraySum θ dBarRis ωl υAoA‖ ≤ (N : ℝ) := by
    rw [pathArraySum_def]
    calc
      ‖∑ n : Fin N, Complex.exp (Complex.I * ((θ n : ℂ) +
          2 * Real.pi * (n : ℝ) * dBarRis * (Real.sin ωl - Real.sin υAoA)))‖
        ≤ ∑ n : Fin N, ‖Complex.exp (Complex.I * ((θ n : ℂ) +
            2 * Real.pi * (n : ℝ) * dBarRis * (Real.sin ωl - Real.sin υAoA)))‖ :=
          norm_sum_le _ _
      _ = ∑ _n : Fin N, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun n _ ↦ ?_)
          have h_arg :
              Complex.I * ((θ n : ℂ) +
                2 * Real.pi * (n : ℝ) * dBarRis * (Real.sin ωl - Real.sin υAoA)) =
              ((θ n + 2 * Real.pi * (n : ℝ) * dBarRis * (Real.sin ωl - Real.sin υAoA) : ℝ) : ℂ) *
                Complex.I := by
            push_cast
            ring
          rw [h_arg, Complex.norm_exp_ofReal_mul_I]
      _ = (N : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) h_norm 2

/-- Aligned RIS array factor simplification in terms of $\Delta\psi_l(l_0)$. -/
theorem pathArraySum_alignedPhaseShift (N : ℕ) (θ0 dBarRis ωl ωl0 υAoA : ℝ) :
    pathArraySum (fun n : Fin N ↦ alignedPhaseShift θ0 dBarRis ωl0 υAoA n) dBarRis ωl υAoA =
      ∑ n : Fin N, Complex.exp (Complex.I * ((θ0 : ℂ) +
        2 * Real.pi * (n : ℝ) * dBarRis * (deltaPsi ωl ωl0 : ℂ))) := by
  rw [pathArraySum_def]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  congr 2
  rw [alignedPhaseShift_def, deltaPsi_def]
  push_cast
  ring

/-- Along the aligned path ($\omega_l = \omega_{l_0}$), the squared array factor (under both
`alignedPhaseShift` and its wrapped $[0, 2\pi)$ version `feasibleAlignedPhaseShift`) attains
$N^2$. -/
theorem norm_sq_pathArraySum_aligned_self (N : ℕ) (θ0 dBarRis ωl0 υAoA : ℝ) :
    ‖pathArraySum (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υAoA n)
        dBarRis ωl0 υAoA‖ ^ 2 = (N : ℝ) ^ 2 := by
  rw [pathArraySum_feasibleAlignedPhaseShift, pathArraySum_alignedPhaseShift, deltaPsi_self]
  have h_sum :
      (∑ n : Fin N, Complex.exp (Complex.I * ((θ0 : ℂ) +
        2 * Real.pi * (n : ℝ) * dBarRis * ((0 : ℝ) : ℂ)))) =
      (N : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_zero, mul_zero, add_zero, mul_comm Complex.I (θ0 : ℂ),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h_sum, norm_mul, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Closed-form Dirichlet kernel power gain
$g(\Delta\psi) = \left(\frac{\sin(\pi N \bar{d}_{\mathrm{RIS}} \Delta\psi)}
{\sin(\pi \bar{d}_{\mathrm{RIS}} \Delta\psi)}\right)^2$ of an `N`-element RIS. -/
@[nolint defsWithUnderscore]
noncomputable def dirichletGain (N : ℕ) (dBarRis Δψ : ℝ) : ℝ :=
  (Real.sin (Real.pi * (N : ℝ) * dBarRis * Δψ) / Real.sin (Real.pi * dBarRis * Δψ)) ^ 2

/-- Definitional unfolding of `dirichletGain`. -/
theorem dirichletGain_def (N : ℕ) (dBarRis Δψ : ℝ) :
    dirichletGain N dBarRis Δψ =
      (Real.sin (Real.pi * (N : ℝ) * dBarRis * Δψ) / Real.sin (Real.pi * dBarRis * Δψ)) ^ 2 := by
  rfl

/-- The Dirichlet kernel power gain is always nonnegative. -/
theorem dirichletGain_nonneg (N : ℕ) (dBarRis Δψ : ℝ) :
    0 ≤ dirichletGain N dBarRis Δψ :=
  sq_nonneg _

private lemma geom_sum_exp_I_two_mul (N : ℕ) (γ : ℝ) :
    (∑ k ∈ Finset.range N, Complex.exp (Complex.I * (2 * (γ : ℂ) * (k : ℂ)))) *
      (Complex.exp (Complex.I * (2 * (γ : ℂ))) - 1) =
      Complex.exp (Complex.I * (2 * (N : ℂ) * (γ : ℂ))) - 1 := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h_exp :
        Complex.exp (Complex.I * (2 * (γ : ℂ) * (N : ℂ))) *
          Complex.exp (Complex.I * (2 * (γ : ℂ))) =
        Complex.exp (Complex.I * (2 * ((N + 1 : ℕ) : ℂ) * (γ : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h_comm :
        Complex.I * (2 * (γ : ℂ) * (N : ℂ)) = Complex.I * (2 * (N : ℂ) * (γ : ℂ)) := by
      ring
    calc
      Complex.exp (Complex.I * (2 * (N : ℂ) * (γ : ℂ))) - 1 +
          Complex.exp (Complex.I * (2 * (γ : ℂ) * (N : ℂ))) *
            (Complex.exp (Complex.I * (2 * (γ : ℂ))) - 1)
        = Complex.exp (Complex.I * (2 * (N : ℂ) * (γ : ℂ))) - 1 +
            (Complex.exp (Complex.I * (2 * (γ : ℂ) * (N : ℂ))) *
              Complex.exp (Complex.I * (2 * (γ : ℂ))) -
              Complex.exp (Complex.I * (2 * (γ : ℂ) * (N : ℂ)))) := by
          ring
      _ = Complex.exp (Complex.I * (2 * ((N + 1 : ℕ) : ℂ) * (γ : ℂ))) - 1 := by
          rw [h_exp, h_comm]
          ring

private lemma norm_sq_exp_I_two_mul_sub_one (φ : ℝ) :
    ‖Complex.exp (Complex.I * (2 * (φ : ℂ))) - 1‖ ^ 2 = 4 * Real.sin φ ^ 2 := by
  have h_factor :
      Complex.exp (Complex.I * (2 * (φ : ℂ))) - 1 =
        Complex.exp ((φ : ℂ) * Complex.I) * (((2 * Real.sin φ : ℝ) : ℂ) * Complex.I) := by
    have h1 : Complex.exp (Complex.I * (2 * (φ : ℂ))) =
        Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have h2 : (1 : ℂ) =
        Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-(φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      have h_zero : (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I = 0 := by ring
      rw [h_zero, Complex.exp_zero]
    rw [h1, h2, ← mul_sub]
    congr 1
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [h_factor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Closed-form Dirichlet kernel identity for the per-path RIS array power gain under phase
alignment (holding identically for the $[0, 2\pi)$-wrapped feasible phases): whenever
$\sin(\pi \bar{d}_{\mathrm{RIS}} \Delta\psi_l(l_0)) \neq 0$,
$r_l = \left(\frac{\sin(\pi N \bar{d}_{\mathrm{RIS}} \Delta\psi_l(l_0))}
{\sin(\pi \bar{d}_{\mathrm{RIS}} \Delta\psi_l(l_0))}\right)^2$. -/
theorem norm_sq_pathArraySum_eq_dirichletGain (N : ℕ) (θ0 dBarRis ωl ωl0 υAoA : ℝ)
    (hsin : Real.sin (Real.pi * dBarRis * deltaPsi ωl ωl0) ≠ 0) :
    ‖pathArraySum (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υAoA n)
        dBarRis ωl υAoA‖ ^ 2 =
      dirichletGain N dBarRis (deltaPsi ωl ωl0) := by
  rw [pathArraySum_feasibleAlignedPhaseShift, pathArraySum_alignedPhaseShift, dirichletGain_def]
  set γ : ℝ := Real.pi * dBarRis * deltaPsi ωl ωl0
  have h_factor :
      (∑ n : Fin N, Complex.exp (Complex.I * ((θ0 : ℂ) +
        2 * Real.pi * (n : ℝ) * dBarRis * (deltaPsi ωl ωl0 : ℂ)))) =
      Complex.exp ((θ0 : ℂ) * Complex.I) *
        ∑ k ∈ Finset.range N, Complex.exp (Complex.I * (2 * (γ : ℂ) * (k : ℂ))) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      Complex.exp (Complex.I * ((θ0 : ℂ) +
        2 * Real.pi * (k : ℝ) * dBarRis * (deltaPsi ωl ωl0 : ℂ)))), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [← Complex.exp_add]
    congr 1
    simp only [γ]
    push_cast
    ring
  rw [h_factor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h_geom := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (geom_sum_exp_I_two_mul N γ)
  simp only [norm_mul, mul_pow] at h_geom
  have h_Nγ :
      Complex.I * (2 * (N : ℂ) * (γ : ℂ)) =
        Complex.I * (2 * ((Real.pi * (N : ℝ) * dBarRis * deltaPsi ωl ωl0 : ℝ) : ℂ)) := by
    simp only [γ]
    push_cast
    ring
  rw [h_Nγ, norm_sq_exp_I_two_mul_sub_one γ,
    norm_sq_exp_I_two_mul_sub_one (Real.pi * (N : ℝ) * dBarRis * deltaPsi ωl ωl0)] at h_geom
  have h_denom : 4 * Real.sin γ ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin)
  rw [div_pow]
  apply mul_right_cancel₀ h_denom
  rw [h_geom]
  symm
  calc
    Real.sin (Real.pi * (N : ℝ) * dBarRis * deltaPsi ωl ωl0) ^ 2 / Real.sin γ ^ 2 *
        (4 * Real.sin γ ^ 2)
      = 4 * (Real.sin (Real.pi * (N : ℝ) * dBarRis * deltaPsi ωl ωl0) ^ 2 /
          Real.sin γ ^ 2 * Real.sin γ ^ 2) := by ring
    _ = 4 * Real.sin (Real.pi * (N : ℝ) * dBarRis * deltaPsi ωl ωl0) ^ 2 := by
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hsin)]

/-- Derivative of $\omega_{l_0} \mapsto \Delta\psi_l(l_0) = \sin \omega_l - \sin \omega_{l_0}$. -/
theorem hasDerivAt_deltaPsi_at (ωl ωl0 : ℝ) :
    HasDerivAt (fun x ↦ deltaPsi ωl x) (-Real.cos ωl0) ωl0 := by
  unfold deltaPsi
  simpa using (Real.hasDerivAt_sin ωl0).const_sub (Real.sin ωl)

/-- First-order Taylor expansion derivative of $\omega_{l_0} \mapsto \Delta\psi_l(l_0)$ at
$\omega_{l_0} = \omega_l$, yielding slope $-\cos(\omega_l)$. -/
theorem hasDerivAt_deltaPsi (ωl : ℝ) :
    HasDerivAt (fun ωl0 ↦ deltaPsi ωl ωl0) (-Real.cos ωl) ωl :=
  hasDerivAt_deltaPsi_at ωl ωl

/-- Global 1-Lipschitz upper bound $|\Delta\psi_l(l_0)| \le |\omega_l - \omega_{l_0}|$. -/
theorem abs_deltaPsi_le_abs_sub (ωl ωl0 : ℝ) :
    |deltaPsi ωl ωl0| ≤ |ωl - ωl0| := by
  rw [deltaPsi_def, Real.sin_sub_sin, abs_mul, abs_mul, Nat.abs_ofNat]
  have h_sin : |Real.sin ((ωl - ωl0) / 2)| ≤ |(ωl - ωl0) / 2| := Real.abs_sin_le_abs
  have h_cos : |Real.cos ((ωl + ωl0) / 2)| ≤ 1 := Real.abs_cos_le_one _
  calc
    2 * |Real.sin ((ωl - ωl0) / 2)| * |Real.cos ((ωl + ωl0) / 2)|
      ≤ 2 * |(ωl - ωl0) / 2| * 1 := by
        gcongr
    _ = |ωl - ωl0| := by
        rw [abs_div, Nat.abs_ofNat]
        ring

/-! ### Section III.E: Linear Programming Reformulation of RIS Phase Shift Optimization -/

/-- Linear programming objective $\sum_{l=1}^L |\beta_l \cos(\omega_l)| \zeta_l$ for the
linearized RIS phase alignment problem (Eq. (29a)). -/
@[nolint defsWithUnderscore]
noncomputable def risLpObjective {L : ℕ} (β : Fin L → ℂ) (ω : Fin L → ℝ) (ζ : Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, ‖β l * (Real.cos (ω l) : ℂ)‖ * ζ l

/-- Definitional unfolding of `risLpObjective`. -/
theorem risLpObjective_def {L : ℕ} (β : Fin L → ℂ) (ω : Fin L → ℝ) (ζ : Fin L → ℝ) :
    risLpObjective β ω ζ = ∑ l : Fin L, ‖β l * (Real.cos (ω l) : ℂ)‖ * ζ l := by
  rfl

/-- Feasibility predicate for the auxiliary slack vector $\bm{\zeta}$ and alignment angle
$\omega_{l_0}$ in Eq. (29b)–(29c):
$\omega_{l_0} - \zeta_l \le \omega_l \le \omega_{l_0} + \zeta_l$ for all $l \in \mathcal{L}$. -/
@[nolint defsWithUnderscore]
def IsRisLpFeasible {L : ℕ} (ω : Fin L → ℝ) (ωl0 : ℝ) (ζ : Fin L → ℝ) : Prop :=
  ∀ l : Fin L, ωl0 - ζ l ≤ ω l ∧ ω l ≤ ωl0 + ζ l

/-- Definitional unfolding of `IsRisLpFeasible`. -/
theorem IsRisLpFeasible_def {L : ℕ} (ω : Fin L → ℝ) (ωl0 : ℝ) (ζ : Fin L → ℝ) :
    IsRisLpFeasible ω ωl0 ζ = (∀ l : Fin L, ωl0 - ζ l ≤ ω l ∧ ω l ≤ ωl0 + ζ l) := by
  rfl

/-- Equivalence of the linear constraints with $|\omega_l - \omega_{l_0}| \le \zeta_l$. -/
@[simp, grind =]
theorem isRisLpFeasible_iff {L : ℕ} (ω : Fin L → ℝ) (ωl0 : ℝ) (ζ : Fin L → ℝ) :
    IsRisLpFeasible ω ωl0 ζ ↔ ∀ l : Fin L, |ω l - ωl0| ≤ ζ l := by
  rw [IsRisLpFeasible_def]
  refine forall_congr' (fun l ↦ ?_)
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Exact weighted-$L^1$ RIS alignment objective
$\sum_{l=1}^L |\beta_l|\,|\cos(\omega_l)|\,|\omega_l - \omega_{l_0}|$ resulting from eliminating the
tight slack variables $\zeta_l = |\omega_l - \omega_{l_0}|$. -/
@[nolint defsWithUnderscore]
noncomputable def risWeightedL1Obj {L : ℕ} (β : Fin L → ℂ) (ω : Fin L → ℝ) (ωl0 : ℝ) : ℝ :=
  ∑ l : Fin L, ‖β l‖ * |Real.cos (ω l)| * |ω l - ωl0|

/-- Definitional unfolding of `risWeightedL1Obj`. -/
theorem risWeightedL1Obj_def {L : ℕ} (β : Fin L → ℂ) (ω : Fin L → ℝ) (ωl0 : ℝ) :
    risWeightedL1Obj β ω ωl0 = ∑ l : Fin L, ‖β l‖ * |Real.cos (ω l)| * |ω l - ωl0| := by
  rfl

/-- The weighted-$L^1$ RIS alignment objective is always nonnegative. -/
theorem risWeightedL1Obj_nonneg {L : ℕ} (β : Fin L → ℂ) (ω : Fin L → ℝ) (ωl0 : ℝ) :
    0 ≤ risWeightedL1Obj β ω ωl0 := by
  rw [risWeightedL1Obj_def]
  exact Finset.sum_nonneg (fun _ _ ↦ by positivity)

/-- For any alignment angle $\omega_{l_0}$, the tight slack $\zeta_l = |\omega_l - \omega_{l_0}|$
is feasible. -/
theorem isRisLpFeasible_abs_sub {L : ℕ} (ω : Fin L → ℝ) (ωl0 : ℝ) :
    IsRisLpFeasible ω ωl0 (fun l ↦ |ω l - ωl0|) := by
  rw [isRisLpFeasible_iff]
  intro l
  exact le_rfl

/-- Evaluating `risLpObjective` at $\zeta_l = |\omega_l - \omega_{l_0}|$ gives
`risWeightedL1Obj β ω ωl0`. -/
theorem risLpObjective_abs_sub {L : ℕ} (β : Fin L → ℂ) (ω : Fin L → ℝ) (ωl0 : ℝ) :
    risLpObjective β ω (fun l ↦ |ω l - ωl0|) = risWeightedL1Obj β ω ωl0 := by
  rw [risLpObjective_def, risWeightedL1Obj_def]
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- For any fixed candidate alignment angle $\omega_{l_0}$ and any feasible slack vector
$\bm{\zeta}$, `risWeightedL1Obj β ω ωl0 ≤ risLpObjective β ω ζ`. -/
theorem risWeightedL1Obj_le_risLpObjective {L : ℕ} (β : Fin L → ℂ) (ω : Fin L → ℝ) (ωl0 : ℝ)
    {ζ : Fin L → ℝ} (hζ : IsRisLpFeasible ω ωl0 ζ) :
    risWeightedL1Obj β ω ωl0 ≤ risLpObjective β ω ζ := by
  rw [← risLpObjective_abs_sub, risLpObjective_def, risLpObjective_def]
  rw [isRisLpFeasible_iff] at hζ
  refine Finset.sum_le_sum (fun l _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (hζ l) (norm_nonneg _)

/-- Global LP optimum existence (Eq. (29)): for any nonempty multipath set `0 < L`, there exists a
globally optimal alignment angle $\omega_{l_0}^\star$ (with slack
$\zeta_l^\star = |\omega_l - \omega_{l_0}^\star|$) minimizing `risLpObjective` jointly over all
$\omega_{l_0} \in \mathbb{R}$ and all feasible slack vectors $\bm{\zeta}$. -/
theorem exists_isMinOn_risLpObjective {L : ℕ} (hL : 0 < L) (β : Fin L → ℂ) (ω : Fin L → ℝ) :
    ∃ ωl0Star : ℝ,
      IsRisLpFeasible ω ωl0Star (fun l ↦ |ω l - ωl0Star|) ∧
      ∀ (ωl0 : ℝ) (ζ : Fin L → ℝ), IsRisLpFeasible ω ωl0 ζ →
        risLpObjective β ω (fun l ↦ |ω l - ωl0Star|) ≤ risLpObjective β ω ζ := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty ω
  let b : ℝ := Finset.univ.sup' Finset.univ_nonempty ω
  have hab : a ≤ b :=
    le_trans (Finset.inf'_le ω (Finset.mem_univ ⟨0, hL⟩))
      (Finset.le_sup' ω (Finset.mem_univ ⟨0, hL⟩))
  have hcont : Continuous (risWeightedL1Obj β ω) := by
    rw [show risWeightedL1Obj β ω = fun x ↦ ∑ l : Fin L, ‖β l‖ * |Real.cos (ω l)| * |ω l - x|
      from funext (risWeightedL1Obj_def β ω)]
    fun_prop
  obtain ⟨ωl0Star, _, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont.continuousOn
  refine ⟨ωl0Star, isRisLpFeasible_abs_sub ω ωl0Star, fun ωl0 ζ hζ ↦ ?_⟩
  refine le_trans ?_ (risWeightedL1Obj_le_risLpObjective β ω ωl0 hζ)
  rw [risLpObjective_abs_sub]
  by_cases hmem : ωl0 ∈ Set.Icc a b
  · exact hmin hmem
  · let ωclamp : ℝ := max a (min b ωl0)
    have hclamp : ωclamp ∈ Set.Icc a b :=
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    refine le_trans (hmin hclamp) ?_
    rw [risWeightedL1Obj_def, risWeightedL1Obj_def]
    refine Finset.sum_le_sum (fun l _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hwl_a : a ≤ ω l := Finset.inf'_le ω (Finset.mem_univ l)
    have hwl_b : ω l ≤ b := Finset.le_sup' ω (Finset.mem_univ l)
    rcases le_total ωl0 a with hle_a | hge_a
    · have hc : ωclamp = a := by
        dsimp [ωclamp]
        rw [min_eq_right (le_trans hle_a hab), max_eq_left hle_a]
      rw [hc, abs_of_nonneg (sub_nonneg.mpr hwl_a), abs_of_nonneg (by linarith)]
      linarith
    · have hgt_b : b < ωl0 := by
        by_contra hle_b
        exact hmem ⟨hge_a, not_lt.mp hle_b⟩
      have hc : ωclamp = b := by
        dsimp [ωclamp]
        rw [min_eq_left hgt_b.le, max_eq_right hab]
      rw [hc, abs_of_nonpos (sub_nonpos.mpr hwl_b), abs_of_nonpos (by linarith)]
      linarith

/-- For any RIS phase vector $\bm{\theta}$ and unit-norm BS precoder $\bm{v}$, $\mathrm{SNR}_u$
never exceeds the coherent-array upper bound $\frac{P_b G M |\alpha|^2}{\sigma_0^2}
\left(\sum_{l=1}^L |\beta_l|\right)^2 N^2$. -/
theorem uavSnr_le_coherent_bound {N M L : ℕ} (hM : 0 < M)
    {Pb G σ0Sq : ℝ} (hPb : 0 ≤ Pb) (hG : 0 ≤ G) (hσ : 0 < σ0Sq)
    (β : Fin L → ℂ) (θ : Fin N → ℝ) (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ)
    (ω : Fin L → ℝ) {v : Fin M → ℂ} (hv : (∑ m : Fin M, ‖v m‖ ^ 2) = 1) :
    uavSnr Pb G σ0Sq (hapUavChannel β dBarRis ω) (risPhaseMatrix θ)
        (bsHapChannel α dBarRis dBarBs υRis υBs) v ≤
      (Pb * G * (M : ℝ) * ‖α‖ ^ 2 / σ0Sq) * ((∑ l : Fin L, ‖β l‖) ^ 2 * (N : ℝ) ^ 2) := by
  refine le_trans (uavSnr_le_uavSnr_mrtPrecoder hPb hG hσ hM _ _ α dBarRis dBarBs υRis υBs v hv) ?_
  rw [uavSnr_mrtPrecoder_eq_sum_pathArraySum hM]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnorm : ‖∑ l : Fin L, star (β l) * pathArraySum θ dBarRis (ω l) υRis‖ ≤
      (∑ l : Fin L, ‖β l‖) * (N : ℝ) := by
    calc
      ‖∑ l : Fin L, star (β l) * pathArraySum θ dBarRis (ω l) υRis‖
        ≤ ∑ l : Fin L, ‖star (β l) * pathArraySum θ dBarRis (ω l) υRis‖ := norm_sum_le _ _
      _ = ∑ l : Fin L, ‖β l‖ * ‖pathArraySum θ dBarRis (ω l) υRis‖ := by
          refine Finset.sum_congr rfl (fun l _ ↦ ?_)
          rw [norm_mul, norm_star]
      _ ≤ ∑ l : Fin L, ‖β l‖ * (N : ℝ) := by
          refine Finset.sum_le_sum (fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg N)).mp
            (norm_sq_pathArraySum_le θ dBarRis (ω l) υRis)
      _ = (∑ l : Fin L, ‖β l‖) * (N : ℝ) := (Finset.sum_mul _ _ _).symm
  calc
    ‖∑ l : Fin L, star (β l) * pathArraySum θ dBarRis (ω l) υRis‖ ^ 2
      ≤ ((∑ l : Fin L, ‖β l‖) * (N : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (∑ l : Fin L, ‖β l‖) ^ 2 * (N : ℝ) ^ 2 := mul_pow _ _ _

/-- Closed-form $\mathrm{SNR}_u$ in the single-path ($L = 1$) case under MRT precoding and wrapped
coherent RIS phase alignment, attaining exact coherent gain $N^2$. -/
theorem uavSnr_mrtPrecoder_feasibleAlignedPhaseShift_finOne_eq {N M : ℕ} (hM : 0 < M)
    (Pb G σ0Sq : ℝ) (β : Fin 1 → ℂ) (θ0 : ℝ) (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ)
    (ω : Fin 1 → ℝ) :
    uavSnr Pb G σ0Sq (hapUavChannel β dBarRis ω)
        (risPhaseMatrix (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis (ω 0) υRis n))
        (bsHapChannel α dBarRis dBarBs υRis υBs) (mrtPrecoder M dBarBs υBs) =
      (Pb * G * (M : ℝ) * ‖α‖ ^ 2 / σ0Sq) * (‖β 0‖ ^ 2 * (N : ℝ) ^ 2) := by
  rw [uavSnr_mrtPrecoder_eq_sum_pathArraySum hM, Fin.sum_univ_one, norm_mul, norm_star,
    mul_pow, norm_sq_pathArraySum_aligned_self]

/-- Joint BS-precoder and RIS-phase global optimality of `mrtPrecoder` +
`feasibleAlignedPhaseShift` (satisfying `IsFeasibleRisPhase`) in the single-path ($L = 1$)
channel over all RIS phase shifts $\bm{\theta}$ and all unit-norm precoders $\bm{v}$. -/
theorem uavSnr_le_uavSnr_mrtPrecoder_feasibleAlignedPhaseShift_finOne {N M : ℕ} (hM : 0 < M)
    {Pb G σ0Sq : ℝ} (hPb : 0 ≤ Pb) (hG : 0 ≤ G) (hσ : 0 < σ0Sq)
    (β : Fin 1 → ℂ) (θ : Fin N → ℝ) (θ0 : ℝ) (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ)
    (ω : Fin 1 → ℝ) {v : Fin M → ℂ} (hv : (∑ m : Fin M, ‖v m‖ ^ 2) = 1) :
    uavSnr Pb G σ0Sq (hapUavChannel β dBarRis ω) (risPhaseMatrix θ)
        (bsHapChannel α dBarRis dBarBs υRis υBs) v ≤
      uavSnr Pb G σ0Sq (hapUavChannel β dBarRis ω)
        (risPhaseMatrix (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis (ω 0) υRis n))
        (bsHapChannel α dBarRis dBarBs υRis υBs) (mrtPrecoder M dBarBs υBs) := by
  rw [uavSnr_mrtPrecoder_feasibleAlignedPhaseShift_finOne_eq hM]
  simpa only [Fin.sum_univ_one] using
    uavSnr_le_coherent_bound hM hPb hG hσ β θ α dBarRis dBarBs υRis υBs ω hv

/-- Under wrapped coherent phase alignment toward $\omega_{l_0}$ and MRT precoding, `uavSnr` is
independent of both the RIS reference phase $\theta_0$ and the BS-HAP arrival angle
$\upsilon_{\mathrm{AoA}}$, depending only on the path angle offsets $\Delta\psi_l(l_0)$. -/
theorem uavSnr_mrtPrecoder_feasibleAligned_eq {N M L : ℕ} (hM : 0 < M)
    (Pb G σ0Sq : ℝ) (β : Fin L → ℂ) (θ0 : ℝ) (α : ℂ) (dBarRis dBarBs υRis υBs ωl0 : ℝ)
    (ω : Fin L → ℝ) :
    uavSnr Pb G σ0Sq (hapUavChannel β dBarRis ω)
        (risPhaseMatrix (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υRis n))
        (bsHapChannel α dBarRis dBarBs υRis υBs) (mrtPrecoder M dBarBs υBs) =
      (Pb * G * (M : ℝ) * ‖α‖ ^ 2 / σ0Sq) *
        ‖∑ l : Fin L, star (β l) * ∑ n : Fin N, Complex.exp (Complex.I *
          (2 * Real.pi * (n : ℝ) * dBarRis * (deltaPsi (ω l) ωl0 : ℂ)))‖ ^ 2 := by
  rw [uavSnr_mrtPrecoder_eq_sum_pathArraySum hM]
  congr 1
  have hfactor :
      (∑ l : Fin L, star (β l) *
        pathArraySum (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υRis n)
          dBarRis (ω l) υRis) =
      Complex.exp ((θ0 : ℂ) * Complex.I) *
        (∑ l : Fin L, star (β l) * ∑ n : Fin N, Complex.exp (Complex.I *
          (2 * Real.pi * (n : ℝ) * dBarRis * (deltaPsi (ω l) ωl0 : ℂ)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ ↦ ?_)
    rw [pathArraySum_feasibleAlignedPhaseShift, pathArraySum_alignedPhaseShift]
    have hinner :
        (∑ n : Fin N, Complex.exp (Complex.I * ((θ0 : ℂ) +
          2 * Real.pi * (n : ℝ) * dBarRis * (deltaPsi (ω l) ωl0 : ℂ)))) =
        Complex.exp ((θ0 : ℂ) * Complex.I) *
          ∑ n : Fin N, Complex.exp (Complex.I *
            (2 * Real.pi * (n : ℝ) * dBarRis * (deltaPsi (ω l) ωl0 : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hinner]
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Under wrapped coherent RIS phase alignment toward angle $\omega_{l_0}$ and MRT precoding,
the multipath `uavSnr` is bounded by the weighted coherent + Dirichlet kernel array gain sum. -/
theorem uavSnr_mrtPrecoder_feasibleAligned_le {N M L : ℕ} (hM : 0 < M)
    {Pb G σ0Sq : ℝ} (hPb : 0 ≤ Pb) (hG : 0 ≤ G) (hσ : 0 < σ0Sq)
    (β : Fin L → ℂ) (θ0 : ℝ) (α : ℂ) (dBarRis dBarBs υRis υBs ωl0 : ℝ) (ω : Fin L → ℝ)
    (hsin : ∀ l : Fin L, ω l = ωl0 ∨ Real.sin (Real.pi * dBarRis * deltaPsi (ω l) ωl0) ≠ 0) :
    uavSnr Pb G σ0Sq (hapUavChannel β dBarRis ω)
        (risPhaseMatrix (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υRis n))
        (bsHapChannel α dBarRis dBarBs υRis υBs) (mrtPrecoder M dBarBs υBs) ≤
      (Pb * G * (M : ℝ) * ‖α‖ ^ 2 / σ0Sq) *
        (∑ l : Fin L, ‖β l‖ *
          if ω l = ωl0 then (N : ℝ) else
            Real.sqrt (dirichletGain N dBarRis (deltaPsi (ω l) ωl0))) ^ 2 := by
  rw [uavSnr_mrtPrecoder_eq_sum_pathArraySum hM]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc
    ‖∑ l : Fin L, star (β l) *
        pathArraySum (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υRis n)
          dBarRis (ω l) υRis‖
      ≤ ∑ l : Fin L, ‖star (β l) *
          pathArraySum (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υRis n)
            dBarRis (ω l) υRis‖ := norm_sum_le _ _
    _ = ∑ l : Fin L, ‖β l‖ *
          (if ω l = ωl0 then (N : ℝ) else
            Real.sqrt (dirichletGain N dBarRis (deltaPsi (ω l) ωl0))) := by
        refine Finset.sum_congr rfl (fun l _ ↦ ?_)
        rw [norm_mul, norm_star]
        congr 1
        split_ifs with heq
        · subst heq
          calc
            ‖pathArraySum (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis (ω l) υRis n)
                dBarRis (ω l) υRis‖
              = Real.sqrt (‖pathArraySum
                  (fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis (ω l) υRis n)
                  dBarRis (ω l) υRis‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ = Real.sqrt ((N : ℝ) ^ 2) := by rw [norm_sq_pathArraySum_aligned_self]
            _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
        · have hs := (hsin l).resolve_left heq
          rw [← norm_sq_pathArraySum_eq_dirichletGain N θ0 dBarRis (ω l) ωl0 υRis hs,
            Real.sqrt_sq (norm_nonneg _)]

end Papers.arxiv_2304_04163

end

