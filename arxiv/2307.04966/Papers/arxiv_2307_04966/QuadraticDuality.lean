module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joudi Hajar, Taylan Kargin, Babak Hassibi,
   "Wasserstein Distributionally Robust Regret-Optimal Control under Partial Observability",
   arXiv:2307.04966 (v1), https://arxiv.org/abs/2307.04966. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2307_04966.QuadraticDualityWeak
public import Papers.arxiv_2307_04966.YoulaRegret

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.MinimalCholesky
import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Semidefinite Quadratic Duality over Type-2 Wasserstein Balls (`thm::SDQO`)

Formalizes the spectral expansion, unique positive optimal multiplier, and strong duality of
Theorem IV.1 (`thm::SDQO`, `sec::cvx`, `main.tex:234–262`) in `arXiv:2307.04966v1`:
- Characterization `γ I - C ≻ 0 ↔ λ_max(C) < γ` and spectral decompositions of the transport gap
  and dual objective.
- Algebraic global optimality identity and intermediate-value existence/uniqueness of
  `γ* > λ_max(C)`.
- Strong duality (`sdqo_duality_of_maxEigenvalue_pos`, `drRoMfWorstCase_eq_sdqoDualVal`).

## Main declarations

- `posDef_gamma_smul_one_sub_iff`, `sdqoTransportGap_spectral`, `sdqoDualObj_spectral`,
  `sdqoDualObj_sub_eq_of_transportGap_eq`, `existsUnique_sdqo_multiplier`, `sdqoOptimalGamma`,
  `sdqoOptimalGamma_spec`, `sdqoOptimalGamma_eq_of`
- `sdqo_duality_of_maxEigenvalue_pos`, `drRoMfWorstCase_eq_sdqoDualVal`

## Source correspondence

- `main.tex:234–262` (Theorem IV.1, `thm::SDQO`, `eq:opgamma`, `(257)`):
  `existsUnique_sdqo_multiplier`, `sdqoOptimalGamma`, `sdqo_duality_of_maxEigenvalue_pos`,
  `drRoMfWorstCase_eq_sdqoDualVal`.

## Formalization notes

- `main.tex:236` writes *"Lebesgue measure on $\mathbb{R}^N$"* instead of $\mathbb{R}^{N(n+p)}$ and
  omits `HasFiniteMoment 2 P₀`; `main.tex:245` states $\lambda_{\max}(\mathcal{C}_K) \neq 0$,
  whereas `(257)` requires $0 < \lambda_{\max}$ in general (see `QuadraticDualityExtensions.lean`
  and `QuadraticDualityRemarks.lean`).
-/

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2307_04966

@[expose] public section

/-! ### Spectral Expansion and Unique Dual Multiplier -/

section SpectralAndMultiplier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_eigenvector_gamma_sub {C : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (γ : ℝ) (i : ι) :
    (γ • (1 : Matrix ι ι ℝ) - C).toEuclideanLin (hC.eigenvectorBasis i) =
      (γ - hC.eigenvalues i) • hC.eigenvectorBasis i := by
  ext j
  have hj := congrFun (hC.mulVec_eigenvectorBasis i) j
  simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec,
    PiLp.smul_apply, smul_eq_mul] at hj ⊢
  change γ * (hC.eigenvectorBasis i).ofLp j - (C *ᵥ (hC.eigenvectorBasis i).ofLp) j = _
  rw [hj, Pi.smul_apply, smul_eq_mul]
  ring

/-- `γ I - C ≻ 0` holds if and only if `λ_max(C) < γ` (on a nonempty finite index type). -/
theorem posDef_gamma_smul_one_sub_iff [Nonempty ι] {C : Matrix ι ι ℝ} (hC : C.IsHermitian)
    {γ : ℝ} : (γ • (1 : Matrix ι ι ℝ) - C).PosDef ↔ hC.maxEigenvalue < γ := by
  have hCsym : Cᴴ = C := hC.eq
  have hherm : (γ • (1 : Matrix ι ι ℝ) - C).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hCsym]
  have hspec : ∀ i : ι, ⟪hC.eigenvectorBasis i,
      (γ • (1 : Matrix ι ι ℝ) - C).toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ =
      γ - hC.eigenvalues i := by
    intro i
    rw [toEuclideanLin_eigenvector_gamma_sub hC γ i, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hC.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
  constructor
  · intro hpos
    obtain ⟨i₀, hi₀⟩ := hC.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hpos_i : 0 < ⟪hC.eigenvectorBasis i₀,
        (γ • (1 : Matrix ι ι ℝ) - C).toEuclideanLin (hC.eigenvectorBasis i₀)⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      exact hpos.dotProduct_mulVec_pos fun h ↦
        hC.eigenvectorBasis.orthonormal.ne_zero i₀ (by ext j; exact congrFun h j)
    rw [hspec i₀, hi₀] at hpos_i
    linarith
  · intro hlt
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
    have h1 : x ⬝ᵥ (γ • (1 : Matrix ι ι ℝ) - C) *ᵥ x =
        γ * (x ⬝ᵥ x) - x ⬝ᵥ C *ᵥ x := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
    have h2 : x ⬝ᵥ C *ᵥ x ≤ hC.maxEigenvalue * (x ⬝ᵥ x) := hC.dotProduct_le_maxEigenvalue_mul x
    have hxx : 0 < x ⬝ᵥ x := by
      have : x ⬝ᵥ x = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [v, sq]
      rw [this]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv)
    simpa only [star_trivial] using (show 0 < x ⬝ᵥ (γ • (1 : Matrix ι ι ℝ) - C) *ᵥ x by nlinarith)

private lemma eigvec_inv_gamma_sub {C : Matrix ι ι ℝ} (hC : C.IsHermitian)
    {γ : ℝ} (hA : IsUnit (γ • (1 : Matrix ι ι ℝ) - C)) (i : ι) (hni : γ - hC.eigenvalues i ≠ 0) :
    ((γ • (1 : Matrix ι ι ℝ) - C)⁻¹).toEuclideanLin (hC.eigenvectorBasis i) =
      (γ - hC.eigenvalues i)⁻¹ • hC.eigenvectorBasis i := by
  set A := γ • (1 : Matrix ι ι ℝ) - C
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAeig : A.toEuclideanLin (hC.eigenvectorBasis i) =
      (γ - hC.eigenvalues i) • hC.eigenvectorBasis i :=
    toEuclideanLin_eigenvector_gamma_sub hC γ i
  calc A⁻¹.toEuclideanLin (hC.eigenvectorBasis i)
      = A⁻¹.toEuclideanLin (((γ - hC.eigenvalues i)⁻¹ * (γ - hC.eigenvalues i)) •
          hC.eigenvectorBasis i) := by rw [inv_mul_cancel₀ hni, one_smul]
    _ = (γ - hC.eigenvalues i)⁻¹ • A⁻¹.toEuclideanLin
          (A.toEuclideanLin (hC.eigenvectorBasis i)) := by
          rw [← smul_smul, map_smul, hAeig]
    _ = (γ - hC.eigenvalues i)⁻¹ • ((A⁻¹ * A).toEuclideanLin (hC.eigenvectorBasis i)) := by
          rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = (γ - hC.eigenvalues i)⁻¹ • hC.eigenvectorBasis i := by
          rw [Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma trace_eig_mul_secondMoment {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian)
    {A : Matrix ι ι ℝ} {f : ι → ℝ}
    (hf : ∀ i : ι, A.toEuclideanLin (hC.eigenvectorBasis i) = f i • hC.eigenvectorBasis i) :
    (M₀ * A).trace =
      ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ * f i := by
  have htr : (M₀ * A).trace = LinearMap.trace ℝ (EuclideanSpace ℝ ι) (M₀ * A).toEuclideanLin := by
    simp [Matrix.toLpLin_eq_toLin]
  rw [htr, LinearMap.trace_eq_sum_inner _ hC.eigenvectorBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hf i, map_smul, real_inner_smul_right,
    mul_comm]

/-- Spectral expansion of `sdqoTransportGap C M₀ γ`. -/
theorem sdqoTransportGap_spectral {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian)
    {γ : ℝ} (hA : IsUnit (γ • (1 : Matrix ι ι ℝ) - C))
    (hne : ∀ i : ι, γ - hC.eigenvalues i ≠ 0) :
    sdqoTransportGap C M₀ γ =
      ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
        hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) ^ 2 := by
  set B : Matrix ι ι ℝ := γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹ - 1
  have hBeig : ∀ i : ι, B.toEuclideanLin (hC.eigenvectorBasis i) =
      (hC.eigenvalues i / (γ - hC.eigenvalues i)) • hC.eigenvectorBasis i := by
    intro i
    change ((γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹ - 1).toLpLin 2 2) (hC.eigenvectorBasis i) = _
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply, eigvec_inv_gamma_sub hC hA i (hne i), smul_smul]
    conv_lhs => rhs; rw [← one_smul ℝ (hC.eigenvectorBasis i)]
    rw [← sub_smul]
    congr 1
    have hni := hne i
    change γ * (γ - hC.eigenvalues i)⁻¹ - 1 = _
    field_simp
    ring
  have hB2eig : ∀ i : ι, (B ^ 2).toEuclideanLin (hC.eigenvectorBasis i) =
      (hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) ^ 2) • hC.eigenvectorBasis i := by
    intro i
    rw [sq, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hBeig i, map_smul, hBeig i, smul_smul]
    congr 1
    have hni := hne i
    field_simp
  rw [sdqoTransportGap_def, Matrix.trace_mul_comm, trace_eig_mul_secondMoment hC hB2eig]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Spectral expansion of `sdqoDualObj C M₀ r γ`. -/
theorem sdqoDualObj_spectral {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian)
    {γ : ℝ} (hA : IsUnit (γ • (1 : Matrix ι ι ℝ) - C))
    (hne : ∀ i : ι, γ - hC.eigenvalues i ≠ 0) (r : ℝ) :
    sdqoDualObj C M₀ r γ =
      γ * r ^ 2 + (C * M₀).trace +
        ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
          hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) := by
  have hinv_eig : ∀ i : ι, ((γ • (1 : Matrix ι ι ℝ) - C)⁻¹).toEuclideanLin (hC.eigenvectorBasis i) =
      (γ - hC.eigenvalues i)⁻¹ • hC.eigenvectorBasis i := fun i ↦
    eigvec_inv_gamma_sub hC hA i (hne i)
  have h1_eig : ∀ i : ι, (1 : Matrix ι ι ℝ).toEuclideanLin (hC.eigenvectorBasis i) =
      (1 : ℝ) • hC.eigenvectorBasis i := fun i ↦ by
    rw [Matrix.toLpLin_one, LinearMap.id_apply, one_smul]
  have hC_eig : ∀ i : ι, C.toEuclideanLin (hC.eigenvectorBasis i) =
      hC.eigenvalues i • hC.eigenvectorBasis i := fun i ↦ by
    ext j
    have hj := congrFun (hC.mulVec_eigenvectorBasis i) j
    simpa [Matrix.toLpLin_apply] using hj
  have hM0tr : M₀.trace =
      ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ * 1 := by
    conv_lhs => rw [← Matrix.mul_one M₀]
    exact trace_eig_mul_secondMoment hC h1_eig
  have hCM0tr : (C * M₀).trace =
      ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
        hC.eigenvalues i := by
    rw [Matrix.trace_mul_comm]
    exact trace_eig_mul_secondMoment hC hC_eig
  have hInvtr : (M₀ * (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).trace =
      ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
        (γ - hC.eigenvalues i)⁻¹ :=
    trace_eig_mul_secondMoment hC hinv_eig
  rw [sdqoDualObj_def, hInvtr, hM0tr, hCM0tr, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have hcombine : γ * r ^ 2 - (∑ i : ι, γ *
      (⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ * 1)) +
      ∑ i : ι, γ ^ 2 * (⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
        (γ - hC.eigenvalues i)⁻¹) =
      γ * r ^ 2 + ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
        (γ ^ 2 * (γ - hC.eigenvalues i)⁻¹ - γ) := by
    have hterm : ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
          (γ ^ 2 * (γ - hC.eigenvalues i)⁻¹ - γ) =
        (∑ i : ι, γ ^ 2 * (⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
          (γ - hC.eigenvalues i)⁻¹)) -
        ∑ i : ι, γ * (⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
          1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hrhs : γ * r ^ 2 +
      (∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
        hC.eigenvalues i) +
      ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
        hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) =
      γ * r ^ 2 + ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
        (hC.eigenvalues i + hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i)) := by
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcombine, hrhs]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hni := hne i
  congr 1
  field_simp
  ring

/-- Algebraic global optimality identity for `sdqoDualObj`: whenever `γ*` solves
`sdqoTransportGap C M₀ γ* = r²`, every feasible `γ` satisfies
`sdqoDualObj C M₀ r γ ≥ sdqoDualObj C M₀ r γ*`. -/
theorem sdqoDualObj_sub_eq_of_transportGap_eq {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (hM₀ : M₀.PosSemidef) {r γ γStar : ℝ}
    (hA : IsUnit (γ • (1 : Matrix ι ι ℝ) - C)) (hAS : IsUnit (γStar • (1 : Matrix ι ι ℝ) - C))
    (hgt : ∀ i : ι, 0 < γ - hC.eigenvalues i) (hgtS : ∀ i : ι, 0 < γStar - hC.eigenvalues i)
    (hgap : sdqoTransportGap C M₀ γStar = r ^ 2) :
    0 ≤ sdqoDualObj C M₀ r γ - sdqoDualObj C M₀ r γStar ∧
      sdqoDualObj C M₀ r γ - sdqoDualObj C M₀ r γStar =
        (γ - γStar) ^ 2 * ∑ i : ι,
          ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
            hC.eigenvalues i ^ 2 / ((γ - hC.eigenvalues i) * (γStar - hC.eigenvalues i) ^ 2) := by
  have hne : ∀ i : ι, γ - hC.eigenvalues i ≠ 0 := fun i ↦ (hgt i).ne'
  have hneS : ∀ i : ι, γStar - hC.eigenvalues i ≠ 0 := fun i ↦ (hgtS i).ne'
  have hm : ∀ i : ι, 0 ≤ ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ :=
    fun i ↦ by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      exact hM₀.dotProduct_mulVec_nonneg _
  rw [sdqoDualObj_spectral hC hA hne r, sdqoDualObj_spectral hC hAS hneS r]
  have hr2 : r ^ 2 = ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
      hC.eigenvalues i ^ 2 / (γStar - hC.eigenvalues i) ^ 2 := by
    rw [← hgap, sdqoTransportGap_spectral hC hAS hneS]
  have heq :
      (γ * r ^ 2 + (C * M₀).trace + ∑ i : ι,
          ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
            hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i)) -
        (γStar * r ^ 2 + (C * M₀).trace + ∑ i : ι,
          ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
            hC.eigenvalues i ^ 2 / (γStar - hC.eigenvalues i)) =
      (γ - γStar) ^ 2 * ∑ i : ι,
        ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
          hC.eigenvalues i ^ 2 / ((γ - hC.eigenvalues i) * (γStar - hC.eigenvalues i) ^ 2) := by
    have hdiff_sum :
        (∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
            hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i)) -
          (∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
            hC.eigenvalues i ^ 2 / (γStar - hC.eigenvalues i)) =
          ∑ i : ι, ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
            hC.eigenvalues i ^ 2 *
            (1 / (γ - hC.eigenvalues i) - 1 / (γStar - hC.eigenvalues i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 :
        (γ * r ^ 2 + (C * M₀).trace + ∑ i : ι,
            ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
              hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i)) -
          (γStar * r ^ 2 + (C * M₀).trace + ∑ i : ι,
            ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
              hC.eigenvalues i ^ 2 / (γStar - hC.eigenvalues i)) =
        (γ - γStar) * r ^ 2 + ∑ i : ι,
          ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
            hC.eigenvalues i ^ 2 *
            (1 / (γ - hC.eigenvalues i) - 1 / (γStar - hC.eigenvalues i)) := by
      rw [← hdiff_sum]; ring
    rw [h1, hr2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hni := hne i
    have hniS := hneS i
    field_simp
    ring
  refine ⟨?_, heq⟩
  rw [heq]
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact div_nonneg (mul_nonneg (hm i) (sq_nonneg _))
    (mul_nonneg (hgt i).le (sq_nonneg _))

/-- Existence and uniqueness of the positive optimal multiplier `γ* > λ_max(C)` solving `(257)` when
`0 < λ_max(C)`, `M₀.PosDef`, and `0 < r`. -/
theorem existsUnique_sdqo_multiplier [Nonempty ι] {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (hCpos : 0 < hC.maxEigenvalue) (hM₀ : M₀.PosDef) {r : ℝ} (hr : 0 < r) :
    ∃! γ : ℝ, hC.maxEigenvalue < γ ∧ sdqoTransportGap C M₀ γ = r ^ 2 := by
  let m : ι → ℝ := fun i ↦ ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ
  have hm_pos : ∀ i : ι, 0 < m i := fun i ↦ by
    simp only [m, Matrix.inner_toEuclideanLin_eq_dotProduct]
    exact hM₀.dotProduct_mulVec_pos fun h ↦
      hC.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h j)
  obtain ⟨i₀, hi₀⟩ := hC.isGreatest_range_eigenvalues_maxEigenvalue.1
  let c : ℝ := m i₀ * hC.eigenvalues i₀ ^ 2
  have hc_pos : 0 < c := mul_pos (hm_pos i₀) (sq_pos_of_pos (hi₀ ▸ hCpos))
  let φ : ℝ → ℝ := fun γ ↦ ∑ i : ι, m i * hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) ^ 2
  have hφ_eq : ∀ {γ : ℝ}, hC.maxEigenvalue < γ → sdqoTransportGap C M₀ γ = φ γ := by
    intro γ hγ
    have hpos : (γ • (1 : Matrix ι ι ℝ) - C).PosDef := (posDef_gamma_smul_one_sub_iff hC).mpr hγ
    have hne : ∀ i : ι, γ - hC.eigenvalues i ≠ 0 := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    exact sdqoTransportGap_spectral hC hpos.isUnit hne
  have hφ_anti : StrictAntiOn φ (Set.Ioi hC.maxEigenvalue) := by
    intro x hx y hy hxy
    have hlt_i0 : m i₀ * hC.eigenvalues i₀ ^ 2 / (y - hC.eigenvalues i₀) ^ 2 <
        m i₀ * hC.eigenvalues i₀ ^ 2 / (x - hC.eigenvalues i₀) ^ 2 := by
      have hx0 : 0 < x - hC.eigenvalues i₀ := by linarith [hx.out, hi₀]
      have hy0 : 0 < y - hC.eigenvalues i₀ := by linarith [hy.out, hi₀]
      exact div_lt_div_of_pos_left hc_pos (sq_pos_of_pos hx0) (by nlinarith)
    have hle_all : ∀ i ∈ Finset.univ,
        m i * hC.eigenvalues i ^ 2 / (y - hC.eigenvalues i) ^ 2 ≤
          m i * hC.eigenvalues i ^ 2 / (x - hC.eigenvalues i) ^ 2 := by
      intro i _
      have hx0 : 0 < x - hC.eigenvalues i := by linarith [hx.out, hC.eigenvalues_le_maxEigenvalue i]
      have hy0 : 0 < y - hC.eigenvalues i := by linarith [hy.out, hC.eigenvalues_le_maxEigenvalue i]
      exact div_le_div_of_nonneg_left (mul_nonneg (hm_pos i).le (sq_nonneg _))
        (sq_pos_of_pos hx0) (by nlinarith)
    exact Finset.sum_lt_sum hle_all ⟨i₀, Finset.mem_univ _, hlt_i0⟩
  let a : ℝ := hC.maxEigenvalue + Real.sqrt (c / (2 * r ^ 2))
  let Ssum : ℝ := ∑ i : ι, m i * hC.eigenvalues i ^ 2
  have hS_pos : 0 < Ssum := by
    calc 0 < c := hc_pos
      _ ≤ Ssum := Finset.single_le_sum (f := fun i ↦ m i * hC.eigenvalues i ^ 2)
          (fun i _ ↦ mul_nonneg (hm_pos i).le (sq_nonneg _)) (Finset.mem_univ i₀)
  let b : ℝ := hC.maxEigenvalue + 1 + Real.sqrt (Ssum / r ^ 2) + Real.sqrt (c / (2 * r ^ 2))
  have ha_gt : hC.maxEigenvalue < a := by
    have : 0 < Real.sqrt (c / (2 * r ^ 2)) := Real.sqrt_pos.mpr (div_pos hc_pos (by positivity))
    linarith
  have hab : a ≤ b := by
    have h1 : 0 ≤ Real.sqrt (Ssum / r ^ 2) := Real.sqrt_nonneg _
    linarith
  have hφa : r ^ 2 < φ a := by
    have hsingle : c / (a - hC.eigenvalues i₀) ^ 2 ≤ φ a :=
      Finset.single_le_sum (f := fun i ↦ m i * hC.eigenvalues i ^ 2 / (a - hC.eigenvalues i) ^ 2)
        (fun i _ ↦ div_nonneg (mul_nonneg (hm_pos i).le (sq_nonneg _)) (sq_nonneg _))
        (Finset.mem_univ i₀)
    have hsq : (a - hC.eigenvalues i₀) ^ 2 = c / (2 * r ^ 2) := by
      rw [show a - hC.eigenvalues i₀ = Real.sqrt (c / (2 * r ^ 2)) by simp [a, hi₀]]
      exact Real.sq_sqrt (div_nonneg hc_pos.le (by positivity))
    rw [hsq] at hsingle
    have heq : c / (c / (2 * r ^ 2)) = 2 * r ^ 2 := by
      have hc0 := hc_pos.ne'
      have hr0 := hr.ne'
      field_simp
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
    linarith
  have hφb : φ b < r ^ 2 := by
    have hdenom : ∀ i : ι, Ssum / r ^ 2 < (b - hC.eigenvalues i) ^ 2 := by
      intro i
      have h1 : Real.sqrt (Ssum / r ^ 2) < b - hC.eigenvalues i := by
        have := hC.eigenvalues_le_maxEigenvalue i
        have := Real.sqrt_nonneg (c / (2 * r ^ 2))
        linarith
      calc Ssum / r ^ 2 = (Real.sqrt (Ssum / r ^ 2)) ^ 2 :=
            (Real.sq_sqrt (div_nonneg hS_pos.le (sq_nonneg _))).symm
        _ < (b - hC.eigenvalues i) ^ 2 := by nlinarith [Real.sqrt_nonneg (Ssum / r ^ 2)]
    have hterm : ∀ i : ι,
        m i * hC.eigenvalues i ^ 2 / (b - hC.eigenvalues i) ^ 2 ≤
          (m i * hC.eigenvalues i ^ 2) / (Ssum / r ^ 2) := fun i ↦
      div_le_div_of_nonneg_left (mul_nonneg (hm_pos i).le (sq_nonneg _))
        (div_pos hS_pos (sq_pos_of_pos hr)) (hdenom i).le
    have hi0_lt : m i₀ * hC.eigenvalues i₀ ^ 2 / (b - hC.eigenvalues i₀) ^ 2 <
        (m i₀ * hC.eigenvalues i₀ ^ 2) / (Ssum / r ^ 2) :=
      div_lt_div_of_pos_left hc_pos (div_pos hS_pos (sq_pos_of_pos hr)) (hdenom i₀)
    have hsum_lt : φ b < ∑ i : ι, (m i * hC.eigenvalues i ^ 2) / (Ssum / r ^ 2) :=
      Finset.sum_lt_sum (fun i _ ↦ hterm i) ⟨i₀, Finset.mem_univ _, hi0_lt⟩
    rw [← Finset.sum_div] at hsum_lt
    have heq : Ssum / (Ssum / r ^ 2) = r ^ 2 := by
      have hS0 := hS_pos.ne'
      have hr0 := hr.ne'
      field_simp
    rwa [heq] at hsum_lt
  have hcont : ContinuousOn φ (Set.Icc a b) := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_id.sub continuousOn_const).pow 2) fun x hx ↦ ?_
    have hxi : x - hC.eigenvalues i ≠ 0 := by
      have := hx.1
      have := hC.eigenvalues_le_maxEigenvalue i
      linarith
    exact pow_ne_zero 2 hxi
  obtain ⟨γStar, hγab, hφγ⟩ := intermediate_value_Icc' hab hcont ⟨hφb.le, hφa.le⟩
  have hγgt : hC.maxEigenvalue < γStar := lt_of_lt_of_le ha_gt hγab.1
  refine ⟨γStar, ⟨hγgt, (hφ_eq hγgt).trans hφγ⟩, ?_⟩
  rintro γ' ⟨hγ'gt, hγ'gap⟩
  have hφγ' : φ γ' = r ^ 2 := (hφ_eq hγ'gt).symm.trans hγ'gap
  exact hφ_anti.injOn hγ'gt hγgt (hφγ'.trans hφγ.symm)

/-- The canonical optimal Lagrange multiplier `γ* > λ_max(C)` solving `(257)` for `0 < λ_max(C)`,
`M₀.PosDef`, and `0 < r`. -/
def sdqoOptimalGamma [Nonempty ι] {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (hCpos : 0 < hC.maxEigenvalue) (hM₀ : M₀.PosDef) {r : ℝ} (hr : 0 < r) : ℝ :=
  (existsUnique_sdqo_multiplier hC hCpos hM₀ hr).choose

/-- Defining specification of `sdqoOptimalGamma`: `λ_max(C) < γ*` and
`sdqoTransportGap C M₀ γ* = r²`. -/
theorem sdqoOptimalGamma_spec [Nonempty ι] {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (hCpos : 0 < hC.maxEigenvalue) (hM₀ : M₀.PosDef) {r : ℝ} (hr : 0 < r) :
    hC.maxEigenvalue < sdqoOptimalGamma hC hCpos hM₀ hr ∧
      sdqoTransportGap C M₀ (sdqoOptimalGamma hC hCpos hM₀ hr) = r ^ 2 :=
  (existsUnique_sdqo_multiplier hC hCpos hM₀ hr).choose_spec.1

/-- Uniqueness of `sdqoOptimalGamma`: any `γ > λ_max(C)` solving `sdqoTransportGap C M₀ γ = r²`
equals `sdqoOptimalGamma`. -/
theorem sdqoOptimalGamma_eq_of [Nonempty ι] {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (hCpos : 0 < hC.maxEigenvalue) (hM₀ : M₀.PosDef) {r γ : ℝ} (hr : 0 < r)
    (hγ : hC.maxEigenvalue < γ) (hgap : sdqoTransportGap C M₀ γ = r ^ 2) :
    γ = sdqoOptimalGamma hC hCpos hM₀ hr :=
  (existsUnique_sdqo_multiplier hC hCpos hM₀ hr).choose_spec.2 γ ⟨hγ, hgap⟩

end SpectralAndMultiplier

/-! ### Strong Duality (`thm::SDQO`) -/

section SdqoMain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sdqoPushforward_transport_sq {P₀ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P₀] (hfin : TauCeti.HasFiniteMoment 2 P₀)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) {γ : ℝ} :
    let Lmap := γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹
    ∫ z : EuclideanSpace ℝ ι, ‖(Lmap - 1).toEuclideanLin z‖ ^ 2 ∂P₀ =
      sdqoTransportGap C (secondMomentMatrix P₀ id) γ := by
  intro Lmap
  have hCsym : Cᵀ = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.eq
  have hAsym : (γ • (1 : Matrix ι ι ℝ) - C)ᵀ = γ • (1 : Matrix ι ι ℝ) - C := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hCsym]
  have hsym : (Lmap - 1)ᵀ = Lmap - 1 := by
    simp only [Lmap, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_nonsing_inv, hAsym]
  have h1 := integral_norm_mulVec_sq hfin.memLp_id (Lmap - 1)
  change ∫ z : EuclideanSpace ℝ ι, ‖(Lmap - 1).toEuclideanLin (id z)‖ ^ 2 ∂P₀ = _
  rw [h1, hsym, ← sq, ← sdqoTransportGap_def]

/-- When `sdqoTransportGap C M₀ γ = r ^ 2` (`0 ≤ r`), the pushforward distribution
`sdqoPushforward C γ P₀` lies in the type-2 Wasserstein ball of radius `r` around `P₀`. -/
theorem sdqoPushforward_mem_ball {P₀ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P₀] (hfin : TauCeti.HasFiniteMoment 2 P₀)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) {γ r : ℝ} (hr : 0 ≤ r)
    (hgap : sdqoTransportGap C (secondMomentMatrix P₀ id) γ = r ^ 2) :
    sdqoPushforward C γ P₀ ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r := by
  let Lmap := γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹
  let f : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) Lmap
  have hf_eq : (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = Lmap.toEuclideanLin := rfl
  have hprob : IsProbabilityMeasure (sdqoPushforward C γ P₀) := by
    rw [sdqoPushforward_def, ← hf_eq]
    exact (Measure.isProbabilityMeasure_map_iff f.continuous.aemeasurable).mpr inferInstance
  rw [ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
  refine ⟨hprob, by simp, ?_⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  have hw_le : TauCeti.wassersteinEDist 2 P₀ (sdqoPushforward C γ P₀) ≤
      eLpNorm (fun z : EuclideanSpace ℝ ι ↦ edist z (Lmap.toEuclideanLin z)) 2 P₀ := by
    rw [sdqoPushforward_def, ← hf_eq]
    exact TauCeti.wassersteinEDist_map_le measurable_edist f.continuous.aemeasurable 2
  let g : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) (Lmap - 1)
  have hg_mem : MemLp (fun z : EuclideanSpace ℝ ι ↦ (Lmap - 1).toEuclideanLin z) 2 P₀ := by
    have hm : MemLp (fun z ↦ g z) 2 P₀ := g.comp_memLp' hfin.memLp_id
    simpa [g, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using hm
  have hdiff : (fun z : EuclideanSpace ℝ ι ↦ edist z (Lmap.toEuclideanLin z)) =
      fun z ↦ ‖(Lmap - 1).toEuclideanLin z‖ₑ := by
    funext z
    rw [eDist_eq_eNorm_sub, eNorm_sub_rev]
    have hsub : Lmap.toEuclideanLin z - z = (Lmap - 1).toEuclideanLin z := by
      change (Lmap.toLpLin 2 2) z - z = ((Lmap - 1).toLpLin 2 2) z
      rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hsub]
  have hel : eLpNorm (fun z : EuclideanSpace ℝ ι ↦ edist z (Lmap.toEuclideanLin z)) 2 P₀ ≤
      ENNReal.ofReal r := by
    rw [hdiff]
    exact eLpNorm_edist_le_of_integral_norm_sq_le hg_mem hr
      (by rw [sdqoPushforward_transport_sq hfin hC, hgap])
  exact hw_le.trans hel

/-- When `γ I - C` is invertible and `sdqoTransportGap C M₀ γ = r ^ 2`, the expected quadratic form
under `sdqoPushforward C γ P₀` equals `sdqoDualObj C M₀ r γ`. -/
theorem sdqoPushforward_integral_quadForm {P₀ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P₀] (hfin : TauCeti.HasFiniteMoment 2 P₀)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) {γ r : ℝ} (hr : 0 ≤ r)
    (hA : IsUnit (γ • (1 : Matrix ι ι ℝ) - C))
    (hgap : sdqoTransportGap C (secondMomentMatrix P₀ id) γ = r ^ 2) :
    ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂sdqoPushforward C γ P₀ =
      sdqoDualObj C (secondMomentMatrix P₀ id) r γ := by
  let Lmap := γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹
  let f : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) Lmap
  have hf_eq : (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = Lmap.toEuclideanLin := rfl
  have hPStar_mem : sdqoPushforward C γ P₀ ∈
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r :=
    sdqoPushforward_mem_ball hfin hC hr hgap
  have hPStar_fin : TauCeti.HasFiniteMoment 2 (sdqoPushforward C γ P₀) :=
    hasFiniteMoment_of_mem_wassersteinBall hfin hPStar_mem
  have hPStar_prob : IsProbabilityMeasure (sdqoPushforward C γ P₀) :=
    (ChanceConstrained.mem_wassersteinAmbiguityBall_iff.mp hPStar_mem).1
  rw [sdqoPushforward_def, ← hf_eq,
    integral_map f.continuous.aemeasurable
      ((integrable_quadForm_of_memLp hPStar_fin.memLp_id C).aestronglyMeasurable)]
  set D : Matrix ι ι ℝ := γ ^ 2 • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹ - γ • (1 : Matrix ι ι ℝ)
  have hpt : (fun z : EuclideanSpace ℝ ι ↦ (f z).ofLp ⬝ᵥ C *ᵥ (f z).ofLp) =
      fun z ↦ γ * ‖(Lmap - 1).toEuclideanLin z‖ ^ 2 + z.ofLp ⬝ᵥ D *ᵥ z.ofLp := by
    funext z
    have hsq := quadForm_sub_gamma_dist_sq_eq hC hA z (f z)
    have hz0 : f z - (γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).toEuclideanLin z = 0 := by
      rw [hf_eq, sub_self]
    rw [hz0, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, sub_zero] at hsq
    have hsub : f z - z = (Lmap - 1).toEuclideanLin z := by
      rw [hf_eq]
      change (Lmap.toLpLin 2 2) z - z = ((Lmap - 1).toLpLin 2 2) z
      rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hsub] at hsq
    linarith
  let g : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) (Lmap - 1)
  have hg_mem : MemLp (fun z : EuclideanSpace ℝ ι ↦ (Lmap - 1).toEuclideanLin z) 2 P₀ := by
    have hm : MemLp (fun z ↦ g z) 2 P₀ := g.comp_memLp' hfin.memLp_id
    simpa [g, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using hm
  have hint1 : Integrable (fun z : EuclideanSpace ℝ ι ↦ γ * ‖(Lmap - 1).toEuclideanLin z‖ ^ 2) P₀ :=
    (hg_mem.norm).integrable_sq.const_mul γ
  have hint2 : Integrable (fun z : EuclideanSpace ℝ ι ↦ z.ofLp ⬝ᵥ D *ᵥ z.ofLp) P₀ :=
    integrable_quadForm_of_memLp hfin.memLp_id D
  rw [hpt, integral_add hint1 hint2, integral_const_mul,
    sdqoPushforward_transport_sq hfin hC, hgap,
    integral_quadForm_eq_trace_secondMoment hfin.memLp_id D]
  have htr : (D * secondMomentMatrix P₀ id).trace =
      γ ^ 2 * (secondMomentMatrix P₀ id * (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).trace -
        γ * (secondMomentMatrix P₀ id).trace := by
    simp only [D, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm]
  rw [htr, sdqoDualObj_def]
  ring

/-- **Strong semidefinite quadratic duality over a 2-Wasserstein ball (positive maximum
eigenvalue)**: for any nonempty finite-dimensional Euclidean space, absolutely continuous
probability distribution `P₀` with finite second moment (`HasFiniteMoment`), symmetric matrix `C`
with `0 < λ_max(C)`, and radius `r > 0`, the worst-case expected quadratic form over the
2-Wasserstein ball is finite and equal to the convex dual infimum `sdqoDualVal C M₀ r`, attained at
`γ* = sdqoOptimalGamma` and `P* = sdqoPushforward C γ* P₀`. -/
theorem sdqo_duality_of_maxEigenvalue_pos [Nonempty ι]
    {P₀ : Measure (EuclideanSpace ℝ ι)} (hac : P₀ ≪ volume) [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (hCpos : 0 < hC.maxEigenvalue)
    {r : ℝ} (hr : 0 < r) :
    let M₀ := secondMomentMatrix P₀ id
    let hM₀ : M₀.PosDef := secondMomentMatrix_posDef_of_ac_volume hac hfin
    let γStar := sdqoOptimalGamma hC hCpos hM₀ hr
    let PStar := sdqoPushforward C γStar P₀
    0 < γStar ∧
    (γStar • (1 : Matrix ι ι ℝ) - C).PosDef ∧
    sdqoTransportGap C M₀ γStar = r ^ 2 ∧
    PStar ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r ∧
    IsLeast { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧
      v = sdqoDualObj C M₀ r γ } (sdqoDualObj C M₀ r γStar) ∧
    IsGreatest { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } (sdqoDualObj C M₀ r γStar) ∧
    sSup { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } = sdqoDualVal C M₀ r := by
  dsimp only
  set M₀ := secondMomentMatrix P₀ id
  have hM₀ : M₀.PosDef := secondMomentMatrix_posDef_of_ac_volume hac hfin
  set γStar := sdqoOptimalGamma hC hCpos hM₀ hr
  obtain ⟨hγ_gt, hgap⟩ := sdqoOptimalGamma_spec hC hCpos hM₀ hr
  have hγ_pos : 0 < γStar := lt_trans hCpos hγ_gt
  have hA_pos : (γStar • (1 : Matrix ι ι ℝ) - C).PosDef :=
    (posDef_gamma_smul_one_sub_iff hC).mpr hγ_gt
  have hPStar_mem : sdqoPushforward C γStar P₀ ∈
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r :=
    sdqoPushforward_mem_ball hfin hC hr.le hgap
  have hPStar_int : ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂sdqoPushforward C γStar P₀ =
      sdqoDualObj C M₀ r γStar :=
    sdqoPushforward_integral_quadForm hfin hC hr.le hA_pos.isUnit hgap
  have hisLeast : IsLeast { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧
      v = sdqoDualObj C M₀ r γ } (sdqoDualObj C M₀ r γStar) := by
    refine ⟨⟨γStar, hγ_pos.le, hA_pos, rfl⟩, ?_⟩
    rintro v ⟨γ, _, hγA, rfl⟩
    have hγ_eig : hC.maxEigenvalue < γ := (posDef_gamma_smul_one_sub_iff hC).mp hγA
    have hgt : ∀ i : ι, 0 < γ - hC.eigenvalues i := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    have hgtS : ∀ i : ι, 0 < γStar - hC.eigenvalues i := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    have hdiff := (sdqoDualObj_sub_eq_of_transportGap_eq hC hM₀.posSemidef hγA.isUnit hA_pos.isUnit
      hgt hgtS hgap).1
    linarith
  have hisGreatest : IsGreatest { val : ℝ | ∃ P ∈
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } (sdqoDualObj C M₀ r γStar) := by
    refine ⟨⟨sdqoPushforward C γStar P₀, hPStar_mem, hPStar_int.symm⟩, ?_⟩
    rintro val ⟨P, hP, rfl⟩
    exact quadForm_integral_le_sdqoDualObj hr.le hfin hP hC hγ_pos.le hA_pos
  refine ⟨hγ_pos, hA_pos, hgap, hPStar_mem, hisLeast, hisGreatest, ?_⟩
  rw [hisGreatest.csSup_eq, sdqoDualVal_def, hisLeast.csInf_eq]

/-- Specialization of Wasserstein-2 strong quadratic duality to `drRoMfWorstCase` and `regretMat`:
under `0 < λ_max(regretMat ...)` and `0 < r`, `drRoMfWorstCase` equals the dual infimum
`sdqoDualVal (regretMat ...) (secondMomentMatrix P₀ id) r`. -/
theorem drRoMfWorstCase_eq_sdqoDualVal {N n m p : ℕ} [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    {P₀ : Measure (DistSpace N n p)} (hac : P₀ ≪ volume) [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    (hCpos : 0 < (isHermitian_regretMat F G J L K).maxEigenvalue) {r : ℝ} (hr : 0 < r) :
    drRoMfWorstCase F G J L P₀ r K =
      sdqoDualVal (regretMat F G J L K) (secondMomentMatrix P₀ id) r := by
  rw [drRoMfWorstCase_eq_quadForm]
  have h := sdqo_duality_of_maxEigenvalue_pos hac hfin (isHermitian_regretMat F G J L K) hCpos hr
  exact h.2.2.2.2.2.2

end SdqoMain

end

end Papers.arxiv_2307_04966
