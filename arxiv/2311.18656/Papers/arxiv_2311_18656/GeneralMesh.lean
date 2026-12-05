module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bialas-Ciez, D. J. Kenne, A. Sommariva,
   M. Vianello, "Evaluating Lebesgue constants by Chebyshev polynomial meshes on cube, simplex
   and ball", arXiv:2311.18656, https://arxiv.org/abs/2311.18656v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolynomialMesh.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2311_18656.Cube

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# General Polynomial Meshes, Matrix Lebesgue Norms, and Measure Compression

Formalization of Sections 2.4, 3.1, and 3.6 of Bialas-Ciez, Kenne, Sommariva, and Vianello,
"Evaluating Lebesgue constants by Chebyshev polynomial meshes on cube, simplex and ball"
(`arXiv:2311.18656v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General polynomial meshes (Section 2.4)**: Proposition 4 power-degree norming sharpening and
   two-sided Lebesgue constant bounds (`isPolyNormingSet_pow_root_general`,
   `lebesgueConstant_bounds_general*`, `weightedLeastSquares_bounds_general`,
   `hyperinterpolation_bounds_general`), plus Remark 6 convergence and $O(1/m)$ error estimates
   (`tendsto_c_pow_one_div`, `tendsto_lebesgueMeshNorm_general`, `rpow_one_div_sub_one_le`,
   `relError_lebesgue_general`, `absError_lebesgue_general`, `midpointApprox_general`,
   `midpointRelError_lebesgue_general`).
2. **Matrix Lebesgue norm and error checks (Section 3.1)**: QR-orthonormalized polynomial basis
   (`weightedOrthonormalVandermonde`, `discreteWeightedOrthonormal_of_qr`), matrix infinity-norm
   identity `‖λ_n‖_{X} = ‖V_X R⁻¹ Qᵀ diag(√w)‖_∞` (`matrixInftyNorm`,
   `lebesgueMeshNorm_weightedLeastSquares_eq_matrix_infty`,
   `weightedLeastSquares_bounds_general_of_qr`), and Table 1 midpoint relative-error bounds below
   `10%` (`chebyshevConstant_three_midpointRelError_bounds`,
   `chebyshevConstant_four_sq_midpointRelError_bounds`,
   `chebyshevConstant_five_cube_midpointRelError_bounds`).
3. **Standard and compressed weighted least-squares (Section 3.6)**: Calvi–Levenberg norm bound
   (`norm_standardLeastSquares_le_mul_sqrt`), Vandermonde transpose moment-matching equivalence
   (`momentMatching_iff_vandermonde_transpose`), preservation of orthonormality, projection,
   active-support restriction, and hyperinterpolation under compression
   (`discreteWeightedOrthonormal_of_momentMatching`, `compressedWeightedLeastSquares_proj_eq`,
   `compressedWeightedLeastSquares_eq_support`,
   `compressedWeightedLeastSquares_eq_hyperinterpolation`), Carathéodory sparse nonnegative
   compression (`exists_compressed_weights_of_momentMatching`), and concrete witnesses
   (`exists_generalMesh_cube2_witness`, `exists_compressed_leastSquares_witness`).

## Main declarations

* `Papers.arxiv_2311_18656.isPolyNormingSet_pow_root_general`,
  `Papers.arxiv_2311_18656.lebesgueConstant_bounds_general`,
  `Papers.arxiv_2311_18656.weightedLeastSquares_bounds_general`,
  `Papers.arxiv_2311_18656.hyperinterpolation_bounds_general`,
  `Papers.arxiv_2311_18656.tendsto_lebesgueMeshNorm_general`,
  `Papers.arxiv_2311_18656.relError_lebesgue_general`,
  `Papers.arxiv_2311_18656.absError_lebesgue_general`,
  `Papers.arxiv_2311_18656.midpointApprox_general`,
  `Papers.arxiv_2311_18656.midpointRelError_lebesgue_general`.
* `Papers.arxiv_2311_18656.weightedOrthonormalVandermonde`,
  `Papers.arxiv_2311_18656.matrixInftyNorm`,
  `Papers.arxiv_2311_18656.discreteWeightedOrthonormal_of_qr`,
  `Papers.arxiv_2311_18656.lebesgueMeshNorm_weightedLeastSquares_eq_matrix_infty`,
  `Papers.arxiv_2311_18656.weightedLeastSquares_bounds_general_of_qr`,
  `Papers.arxiv_2311_18656.chebyshevConstant_three_midpointRelError_bounds`,
  `Papers.arxiv_2311_18656.chebyshevConstant_four_sq_midpointRelError_bounds`,
  `Papers.arxiv_2311_18656.chebyshevConstant_five_cube_midpointRelError_bounds`.
* `Papers.arxiv_2311_18656.norm_standardLeastSquares_le_mul_sqrt`,
  `Papers.arxiv_2311_18656.momentMatching_iff_vandermonde_transpose`,
  `Papers.arxiv_2311_18656.discreteWeightedOrthonormal_of_momentMatching`,
  `Papers.arxiv_2311_18656.compressedWeightedLeastSquares_proj_eq`,
  `Papers.arxiv_2311_18656.compressedWeightedLeastSquares_eq_support`,
  `Papers.arxiv_2311_18656.compressedWeightedLeastSquares_eq_hyperinterpolation`,
  `Papers.arxiv_2311_18656.exists_compressed_weights_of_momentMatching`.

## Source correspondence

* `main.tex` (Section 2.4): Proposition 4
  (`isPolyNormingSet_pow_root_general`, `lebesgueConstant_bounds_general*`,
  `weightedLeastSquares_bounds_general`, `hyperinterpolation_bounds_general`) and Remark 6
  (`tendsto_c_pow_one_div`, `tendsto_lebesgueMeshNorm_general`, `rpow_one_div_sub_one_le`,
  `relError_lebesgue_general`, `absError_lebesgue_general`, `midpointApprox_general`,
  `midpointRelError_lebesgue_general`).
* `main.tex` (Section 3.1): Eqs. `vand` / `matrixleb` / `qr` /
  `orth` (`weightedOrthonormalVandermonde`, `matrixInftyNorm`,
  `discreteWeightedOrthonormal_of_qr`, `lebesgueMeshNorm_weightedLeastSquares_eq_matrix_infty`,
  `lebesgueMeshNorm_weightedLeastSquares_eq_sup'_reproducingKernel`,
  `weightedLeastSquares_bounds_general_of_qr`) and Table 1 midpoint relative-error bounds
  (`chebyshevConstant_three_midpointRelError_bounds`,
  `chebyshevConstant_four_sq_midpointRelError_bounds`,
  `chebyshevConstant_five_cube_midpointRelError_bounds`).
* `main.tex` (Section 3.6): Calvi–Levenberg standard least-squares
  bound (`norm_standardLeastSquares_le_mul_sqrt`) and Carathéodory discrete measure compression
  (`momentMatching_iff_vandermonde_transpose`, `discreteWeightedOrthonormal_of_momentMatching`,
  `compressedWeightedLeastSquares_proj_eq`, `compressedWeightedLeastSquares_eq_support`,
  `compressedWeightedLeastSquares_eq_hyperinterpolation`,
  `exists_compressed_weights_of_momentMatching`).

## Formalization Notes

None.
-/

public section

open Filter Metric MvPolynomial NumericalAnalysis Set Topology
open scoped BigOperators Finset Matrix NNReal

namespace Papers.arxiv_2311_18656

/-! ### 1. General Polynomial Meshes and Power-Degree Sharpening -/

section GeneralMeshes

private lemma polynomialEval_continuous {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ |TauCeti.polynomialEvalₗ (Fin d) p x| := by
  classical
  have heval : ∀ x : EuclideanSpace ℝ (Fin d), TauCeti.polynomialEvalₗ (Fin d) p x =
      ∑ s ∈ p.support, p.coeff s * ∏ i : Fin d, (x i) ^ (s i) := fun x ↦ by
    rw [TauCeti.polynomialEvalₗ_apply, p.as_sum, map_sum]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  have hcoord : ∀ i : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    fun i ↦ PiLp.continuous_apply 2 _ i
  simp_rw [heval]; fun_prop

private lemma lebesgueConstant_bounds_of_norming_no_inj {d M n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (φ : Fin M → C(K, ℝ)) (X : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule K n)
    (hX : IsPolyNormingSet d n K X c) (hc : 0 ≤ c) :
    lebesgueMeshNorm K φ X ≤ lebesgueConstant K φ ∧
      lebesgueConstant K φ ≤ c * lebesgueMeshNorm K φ X := by
  refine ⟨lebesgueMeshNorm_le_lebesgueConstant K φ X, ?_⟩
  rcases isEmpty_or_nonempty K with hK_empty | _
  · have hleb0 : lebesgueFunction K φ = 0 := by ext x; exact IsEmpty.elim hK_empty x
    rw [lebesgueConstant_def, hleb0, norm_zero]
    exact mul_nonneg hc (lebesgueMeshNorm_nonneg K φ X)
  · obtain ⟨xStar, -, hxStar_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (lebesgueFunction K φ).continuous.continuousOn
    have hleb_eq : lebesgueConstant K φ = lebesgueFunction K φ xStar := by
      refine le_antisymm ?_ ((le_abs_self _).trans ?_)
      · rw [lebesgueConstant_def]
        refine (ContinuousMap.norm_le _ (lebesgueFunction_nonneg K φ xStar)).mpr fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (lebesgueFunction_nonneg K φ x)]
        exact hxStar_max trivial
      · simpa [Real.norm_eq_abs, lebesgueConstant_def] using
          ContinuousMap.norm_coe_le_norm (lebesgueFunction K φ) xStar
    let σ : Fin M → ℝ := fun i ↦ if 0 ≤ φ i xStar then 1 else -1
    let ψ : C(K, ℝ) := ∑ i : Fin M, σ i • φ i
    obtain ⟨p, hp_deg, hp_eval⟩ := mem_polyRestrictionSubmodule_iff.mp
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (σ i) (hφ i) :
        ψ ∈ polyRestrictionSubmodule K n)
    have hp_coe : ∀ x : K, TauCeti.polynomialEvalₗ (Fin d) p x.1 = ψ x := fun x ↦ by
      simpa [ψ, evalOnSet_apply, TauCeti.polynomialEvalₗ_apply] using DFunLike.congr_fun hp_eval x
    have hbdd_K : BddAbove ((fun x ↦ |TauCeti.polynomialEvalₗ (Fin d) p x|) '' K) :=
      ((isCompact_iff_compactSpace.mpr inferInstance).image
        (polynomialEval_continuous p)).bddAbove
    have hleb_le_K : lebesgueConstant K φ ≤
        FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p) := by
      calc lebesgueConstant K φ = lebesgueFunction K φ xStar := hleb_eq
        _ = ∑ i : Fin M, |φ i xStar| := lebesgueFunction_apply K φ xStar
        _ = ∑ i : Fin M, σ i * φ i xStar := Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [σ]; split_ifs with h
              exacts [by rw [one_mul, abs_of_nonneg h],
                by rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]]
        _ = ψ xStar := by simp [ψ]
        _ = TauCeti.polynomialEvalₗ (Fin d) p xStar.1 := (hp_coe xStar).symm
        _ ≤ |TauCeti.polynomialEvalₗ (Fin d) p xStar.1| := le_abs_self _
        _ ≤ FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p) :=
            FiniteElement.abs_apply_le_supNormOn hbdd_K xStar.2
    have hX_le_mesh : FiniteElement.supNormOn X (TauCeti.polynomialEvalₗ (Fin d) p) ≤
        lebesgueMeshNorm K φ X := by
      rcases X.eq_empty_or_nonempty with rfl | hX_ne
      · simp [FiniteElement.supNormOn_def, lebesgueMeshNorm_nonneg]
      · refine FiniteElement.supNormOn_le_of_forall hX_ne fun x hx ↦ ?_
        have hxK : x ∈ K := hX.1 hx
        have hbdd_mesh : BddAbove
            ((fun y ↦ |extendByZero K (lebesgueFunction K φ) y|) '' X) := by
          refine ⟨lebesgueConstant K φ, Set.forall_mem_image.mpr fun y hy ↦ ?_⟩
          rw [extendByZero_coe K _ ⟨y, hX.1 hy⟩]
          simpa [Real.norm_eq_abs, lebesgueConstant_def] using
            ContinuousMap.norm_coe_le_norm (lebesgueFunction K φ) ⟨y, hX.1 hy⟩
        calc |TauCeti.polynomialEvalₗ (Fin d) p x|
            = |∑ i : Fin M, σ i * φ i ⟨x, hxK⟩| := by simp [ψ, hp_coe ⟨x, hxK⟩]
          _ ≤ ∑ i : Fin M, |σ i * φ i ⟨x, hxK⟩| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin M, |φ i ⟨x, hxK⟩| := Finset.sum_congr rfl fun i _ ↦ by
                dsimp only [σ]; split_ifs <;> simp
          _ = |extendByZero K (lebesgueFunction K φ) x| := by
                rw [← lebesgueFunction_apply, extendByZero_coe K _ ⟨x, hxK⟩,
                  abs_of_nonneg (lebesgueFunction_nonneg K φ _)]
          _ ≤ lebesgueMeshNorm K φ X := FiniteElement.abs_apply_le_supNormOn hbdd_mesh hx
    exact hleb_le_K.trans ((hX.2 p hp_deg).trans (mul_le_mul_of_nonneg_left hX_le_mesh hc))

/-- Power-degree norming sharpening on a general admissible polynomial mesh: if `K` is nonempty
and `X` is an admissible polynomial mesh on `K` with constant `c`, then `1 ≤ c` and for every
`m ≥ 1` and `n ≥ 1`, `X (m * n)` is `c ^ (1 / m)`-norming on `K` for degree `n`. -/
theorem isPolyNormingSet_pow_root_general {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {c α : ℝ}
    (hK : K.Nonempty) (hX : IsAdmissiblePolyMesh d K X c α) :
    1 ≤ c ∧ ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      IsPolyNormingSet d n K (X (m * n)) (c ^ (1 / (m : ℝ))) := by
  have hc : 1 ≤ c := one_le_of_isPolyNormingSet hK (hX.isPolyNormingSet le_rfl)
  exact ⟨hc, fun {m n} hm hn ↦
    (hX.isPolyNormingSet (Nat.mul_pos hm hn)).pow_root hm (by linarith)⟩

/-- Two-sided Lebesgue constant estimate for any sampling projection onto
`polyRestrictionSubmodule K n` using a general admissible polynomial mesh `X` on compact `K`. -/
theorem lebesgueConstant_bounds_general {d M m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {c α : ℝ}
    (hX : IsAdmissiblePolyMesh d K X c α) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → K) (hξ : Function.Injective ξ) (φ : Fin M → C(K, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule K n) :
    lebesgueMeshNorm K φ (X (m * n)) ≤ ‖samplingOperator K ξ φ‖ ∧
      ‖samplingOperator K ξ φ‖ ≤
        c ^ (1 / (m : ℝ)) * lebesgueMeshNorm K φ (X (m * n)) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · have hsub : ((X (m * n) : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) = ∅ := Set.subset_empty_iff.mp (hX.1 _ (Nat.mul_pos hm hn))
    have hop0 : samplingOperator (∅ : Set (EuclideanSpace ℝ (Fin d))) ξ φ = 0 := by
      ext f x; exact IsEmpty.elim inferInstance x
    rw [hsub, hop0, ContinuousLinearMap.opNorm_zero]
    simp [lebesgueMeshNorm_def, FiniteElement.supNormOn_def]
  · obtain ⟨hc, hnorm⟩ := isPolyNormingSet_pow_root_general hK hX
    exact lebesgueConstant_bounds_of_isPolyNormingSet K ξ φ (X (m * n)) (c ^ (1 / (m : ℝ)))
      hξ hφ (hnorm hm hn) (Real.rpow_nonneg (by linarith) _)

/-- Two-sided Lebesgue constant estimate on a general admissible polynomial mesh when `φ` spans
`polyRestrictionSubmodule K n`. -/
theorem lebesgueConstant_bounds_general_of_span {d M m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {c α : ℝ}
    (hX : IsAdmissiblePolyMesh d K X c α) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → K) (hξ : Function.Injective ξ) (φ : Fin M → C(K, ℝ))
    (hφ : Submodule.span ℝ (Set.range φ) = polyRestrictionSubmodule K n) :
    lebesgueMeshNorm K φ (X (m * n)) ≤ ‖samplingOperator K ξ φ‖ ∧
      ‖samplingOperator K ξ φ‖ ≤
        c ^ (1 / (m : ℝ)) * lebesgueMeshNorm K φ (X (m * n)) :=
  lebesgueConstant_bounds_general K X hX hm hn ξ hξ φ
    fun i ↦ hφ ▸ Submodule.subset_span (Set.mem_range_self i)

/-- Discrete weighted least-squares on compact `K` is a projection onto
`polyRestrictionSubmodule K n` and satisfies the two-sided Lebesgue constant bounds on a general
admissible polynomial mesh `X`. -/
theorem weightedLeastSquares_bounds_general {d M N m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {c α : ℝ}
    (hX : IsAdmissiblePolyMesh d K X c α) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → K) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j) (π : Fin N → C(K, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule K n, weightedLeastSquaresCLM K ξ w π f = f) ∧
      lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w π) (X (m * n)) ≤
        ‖weightedLeastSquaresCLM K ξ w π‖ ∧
      ‖weightedLeastSquaresCLM K ξ w π‖ ≤ c ^ (1 / (m : ℝ)) *
        lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w π) (X (m * n)) := by
  have hWLS := weightedLeastSquares_eq_reproducingKernel K ξ w hw π hπ_span hπ_orth
  refine ⟨hWLS.2.2.1, ?_⟩
  rw [hWLS.2.2.2.2.2.2]
  rcases K.eq_empty_or_nonempty with rfl | hK
  · have hsub : ((X (m * n) : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) = ∅ := Set.subset_empty_iff.mp (hX.1 _ (Nat.mul_pos hm hn))
    have hleb0 : lebesgueFunction (∅ : Set (EuclideanSpace ℝ (Fin d)))
        (weightedLeastSquaresWeights ∅ ξ w π) = 0 := by ext x; exact IsEmpty.elim inferInstance x
    rw [hsub, lebesgueConstant_def, hleb0, norm_zero]
    simp [lebesgueMeshNorm_def, FiniteElement.supNormOn_def]
  · obtain ⟨hc, hnorm⟩ := isPolyNormingSet_pow_root_general hK hX
    exact lebesgueConstant_bounds_of_norming_no_inj K (weightedLeastSquaresWeights K ξ w π)
      (X (m * n)) (c ^ (1 / (m : ℝ))) hWLS.2.2.2.1 (hnorm hm hn)
      (Real.rpow_nonneg (by linarith) _)

/-- Sloan's hyperinterpolation on compact `K` is a projection onto `polyRestrictionSubmodule K n`
and satisfies the two-sided Lebesgue constant bounds on a general admissible polynomial mesh `X`.
-/
theorem hyperinterpolation_bounds_general {d M N m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {c α : ℝ}
    (hX : IsAdmissiblePolyMesh d K X c α) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (μ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure μ]
    (ξ : Fin M → K) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j)
    (hquad : ∀ q ∈ polyRestrictionSubmodule K (2 * n),
      ∫ x : K, q x ∂μ = ∑ j : Fin M, w j * q (ξ j))
    (π : Fin N → C(K, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K n)
    (hL2 : ∀ k l : Fin N, ∫ x : K, π k x * π l x ∂μ = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule K n, hyperinterpolationCLM K ξ w π f = f) ∧
      lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w π) (X (m * n)) ≤
        ‖hyperinterpolationCLM K ξ w π‖ ∧
      ‖hyperinterpolationCLM K ξ w π‖ ≤ c ^ (1 / (m : ℝ)) *
        lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w π) (X (m * n)) := by
  have hhyp := hyperinterpolation_eq_weightedLeastSquares K μ ξ w hw hquad π hπ_span
  rw [hhyp.2.1]
  exact weightedLeastSquares_bounds_general K X hX hm hn ξ w hw π hπ_span (hhyp.1.mp hL2)

end GeneralMeshes

/-! ### 2. Convergence, Asymptotic Relative Error, and Midpoint Approximation -/

section GeneralErrorEstimates

/-- For every `c > 0`, `c ^ (1 / m) → 1` as `m → ∞`. -/
theorem tendsto_c_pow_one_div {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun m : ℕ ↦ c ^ (1 / (m : ℝ))) Filter.atTop (nhds 1) := by
  have harg : Filter.Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcont : ContinuousAt (fun t : ℝ ↦ c ^ t) 0 := Real.continuousAt_const_rpow hc.ne'
  simpa [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp harg

/-- Convergence of the discrete mesh Lebesgue norm `‖λ_n‖_{X_{mn}}` to `‖L_n‖` as `m → ∞` on a
general admissible polynomial mesh when `ξ` and `φ` are independent of `m`. -/
theorem tendsto_lebesgueMeshNorm_general {d M n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {c α : ℝ}
    (hX : IsAdmissiblePolyMesh d K X c α) (hn : 1 ≤ n)
    (ξ : Fin M → K) (hξ : Function.Injective ξ) (φ : Fin M → C(K, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule K n) :
    Filter.Tendsto (fun m : ℕ ↦ lebesgueMeshNorm K φ (X (m * n)))
      Filter.atTop (nhds ‖samplingOperator K ξ φ‖) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · have hop0 : samplingOperator (∅ : Set (EuclideanSpace ℝ (Fin d))) ξ φ = 0 := by
      ext f x; exact IsEmpty.elim inferInstance x
    rw [hop0, ContinuousLinearMap.opNorm_zero]
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hsub : ((X (m * n) : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) = ∅ := Set.subset_empty_iff.mp (hX.1 _ (Nat.mul_pos hm hn))
    simp [lebesgueMeshNorm_def, hsub, FiniteElement.supNormOn_def]
  · obtain ⟨hc, _⟩ := isPolyNormingSet_pow_root_general hK hX
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ᶠ m : ℕ in Filter.atTop,
        ‖lebesgueMeshNorm K φ (X (m * n)) - ‖samplingOperator K ξ φ‖‖ ≤
          (c ^ (1 / (m : ℝ)) - 1) * ‖samplingOperator K ξ φ‖ := by
      refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
      obtain ⟨hAL, hLA⟩ := lebesgueConstant_bounds_general K X hX hm hn ξ hξ φ hφ
      have hc_pow : 1 ≤ c ^ (1 / (m : ℝ)) := Real.one_le_rpow hc (by positivity)
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hAL)]
      calc ‖samplingOperator K ξ φ‖ - lebesgueMeshNorm K φ (X (m * n))
          ≤ (c ^ (1 / (m : ℝ)) - 1) * lebesgueMeshNorm K φ (X (m * n)) := by linarith
        _ ≤ (c ^ (1 / (m : ℝ)) - 1) * ‖samplingOperator K ξ φ‖ :=
            mul_le_mul_of_nonneg_left hAL (sub_nonneg.mpr hc_pow)
    let L := ‖samplingOperator K ξ φ‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_c_pow_one_div (by linarith)).sub_const 1).mul_const L)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hle

/-- Elementary exponential mean-value bound `c ^ (1 / m) - 1 ≤ c ^ (1 / m) * (log c / m)` for
every `c > 0` and `m : ℕ`. -/
theorem rpow_one_div_sub_one_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    c ^ (1 / (m : ℝ)) - 1 ≤ c ^ (1 / (m : ℝ)) * (Real.log c / (m : ℝ)) := by
  set t : ℝ := Real.log c / (m : ℝ)
  rw [show c ^ (1 / (m : ℝ)) = Real.exp t by
    rw [Real.rpow_def_of_pos hc (1 / (m : ℝ)), mul_one_div]]
  have hmul := mul_le_mul_of_nonneg_left
    (show 1 - Real.exp (-t) ≤ t by linarith [Real.one_sub_le_exp_neg t]) (Real.exp_pos t).le
  have hexp_id : Real.exp t * (1 - Real.exp (-t)) = Real.exp t - 1 := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

/-- Relative error estimate on a general admissible polynomial mesh:
`0 ≤ (‖L_n‖ - ‖λ_n‖_{X_{mn}}) / ‖L_n‖ ≤ c ^ (1 / m) - 1 ≤ c ^ (1 / m) * (log c / m)`. -/
theorem relError_lebesgue_general {d M m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K] (hK : K.Nonempty)
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {c α : ℝ}
    (hX : IsAdmissiblePolyMesh d K X c α) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → K) (hξ : Function.Injective ξ) (φ : Fin M → C(K, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule K n) :
    let L := ‖samplingOperator K ξ φ‖
    let A := lebesgueMeshNorm K φ (X (m * n))
    0 ≤ (L - A) / L ∧ (L - A) / L ≤ c ^ (1 / (m : ℝ)) - 1 ∧
      (L - A) / L ≤ c ^ (1 / (m : ℝ)) * (Real.log c / (m : ℝ)) := by
  obtain ⟨hc, _⟩ := isPolyNormingSet_pow_root_general hK hX
  have hc_pow : 1 ≤ c ^ (1 / (m : ℝ)) := Real.one_le_rpow hc (by positivity)
  obtain ⟨hAL, hLA⟩ := lebesgueConstant_bounds_general K X hX hm hn ξ hξ φ hφ
  have hrel2 : (‖samplingOperator K ξ φ‖ - lebesgueMeshNorm K φ (X (m * n))) /
      ‖samplingOperator K ξ φ‖ ≤ c ^ (1 / (m : ℝ)) - 1 := by
    rcases eq_or_lt_of_le (norm_nonneg (samplingOperator K ξ φ)) with hL0 | _
    · rw [← hL0, div_zero]; linarith
    · have hrel := lebesgue_relError_le hc_pow hAL hLA
      rw [abs_of_nonneg (sub_nonneg.mpr hAL)] at hrel
      exact hrel.trans (div_le_self (sub_nonneg.mpr hc_pow) hc_pow)
  exact ⟨div_nonneg (sub_nonneg.mpr hAL) (norm_nonneg (samplingOperator K ξ φ)), hrel2,
    hrel2.trans (rpow_one_div_sub_one_le (by linarith) m)⟩

/-- Computable absolute error estimate `0 ≤ ‖L_n‖ - ‖λ_n‖_{X_{mn}} ≤ (c ^ (1 / m) - 1) * ‖λ_n‖`
on a general admissible polynomial mesh. -/
theorem absError_lebesgue_general {d M m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {c α : ℝ}
    (hX : IsAdmissiblePolyMesh d K X c α) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → K) (hξ : Function.Injective ξ) (φ : Fin M → C(K, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule K n) :
    0 ≤ ‖samplingOperator K ξ φ‖ - lebesgueMeshNorm K φ (X (m * n)) ∧
      ‖samplingOperator K ξ φ‖ - lebesgueMeshNorm K φ (X (m * n)) ≤
        (c ^ (1 / (m : ℝ)) - 1) * lebesgueMeshNorm K φ (X (m * n)) := by
  obtain ⟨hAL, hLA⟩ := lebesgueConstant_bounds_general K X hX hm hn ξ hξ φ hφ
  exact ⟨sub_nonneg.mpr hAL, by linarith⟩

/-- Midpoint approximation `(1 + c ^ (1 / m)) / 2 * ‖λ_n‖_{X_{mn}}` for the Lebesgue
constant on a general admissible polynomial mesh. -/
@[expose] noncomputable def midpointApprox_general {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (c : ℝ) (m n : ℕ)
    (φ : Fin M → C(K, ℝ)) : ℝ :=
  (1 + c ^ (1 / (m : ℝ))) / 2 * lebesgueMeshNorm K φ (X (m * n))

/-- Definitional equation for `midpointApprox_general`. -/
theorem midpointApprox_general_def {d M : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (c : ℝ) (m n : ℕ)
    (φ : Fin M → C(K, ℝ)) :
    midpointApprox_general K X c m n φ =
      (1 + c ^ (1 / (m : ℝ))) / 2 * lebesgueMeshNorm K φ (X (m * n)) := rfl

/-- Midpoint relative error estimate `|‖L_n‖ - Λ_{X_{mn}}| / ‖L_n‖ ≤ (c ^ (1 / m) - 1) / 2` on a
general admissible polynomial mesh. -/
theorem midpointRelError_lebesgue_general {d M m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K] (hK : K.Nonempty)
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {c α : ℝ}
    (hX : IsAdmissiblePolyMesh d K X c α) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → K) (hξ : Function.Injective ξ) (φ : Fin M → C(K, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule K n) :
    |‖samplingOperator K ξ φ‖ - midpointApprox_general K X c m n φ| /
        ‖samplingOperator K ξ φ‖ ≤ (c ^ (1 / (m : ℝ)) - 1) / 2 := by
  obtain ⟨hc, _⟩ := isPolyNormingSet_pow_root_general hK hX
  obtain ⟨hAL, hLA⟩ := lebesgueConstant_bounds_general K X hX hm hn ξ hξ φ hφ
  exact lebesgue_midpoint_relError_true_le (Real.one_le_rpow hc (by positivity)) hAL hLA

end GeneralErrorEstimates

/-! ### 3. Matrix Form of the Mesh Lebesgue Norm via QR Factorization -/

section MatrixForm

/-- Orthonormal polynomial family `[π_0, ..., π_{N-1}] = [p_0, ..., p_{N-1}] * R⁻¹` constructed
from a polynomial family `p` and the upper-triangular factor `R` of a weighted Vandermonde QR
factorization. -/
@[expose] noncomputable def weightedOrthonormalVandermonde {d N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (R : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) : C(K, ℝ) :=
  ∑ r : Fin N, R⁻¹ r k • evalOnSet K (p r)

/-- Definitional equation for `weightedOrthonormalVandermonde`. -/
theorem weightedOrthonormalVandermonde_def {d N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (R : Matrix (Fin N) (Fin N) ℝ) :
    weightedOrthonormalVandermonde K p R =
      fun k ↦ ∑ r : Fin N, R⁻¹ r k • evalOnSet K (p r) := rfl

/-- Pointwise evaluation of `weightedOrthonormalVandermonde`. -/
@[simp, grind =]
theorem weightedOrthonormalVandermonde_apply {d N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (R : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) (x : K) :
    weightedOrthonormalVandermonde K p R k x =
      ∑ r : Fin N, evalOnSet K (p r) x * R⁻¹ r k := by
  simp only [weightedOrthonormalVandermonde, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Each `weightedOrthonormalVandermonde K p R k` lies in the span of `{evalOnSet K (p r)}`. -/
theorem weightedOrthonormalVandermonde_mem_span {d N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (R : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) :
    weightedOrthonormalVandermonde K p R k ∈
      Submodule.span ℝ (Set.range fun r ↦ evalOnSet K (p r)) :=
  Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))

/-- When `R` is invertible, `weightedOrthonormalVandermonde K p R` spans the exact same subspace
as `{evalOnSet K (p r)}`. -/
theorem weightedOrthonormalVandermonde_span_eq {d N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (R : Matrix (Fin N) (Fin N) ℝ) (hR : IsUnit R.det) :
    Submodule.span ℝ (Set.range (weightedOrthonormalVandermonde K p R)) =
      Submodule.span ℝ (Set.range fun r ↦ evalOnSet K (p r)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩; exact weightedOrthonormalVandermonde_mem_span K p R k
  · rintro _ ⟨j, rfl⟩
    have heq : evalOnSet K (p j) =
        ∑ k : Fin N, R k j • weightedOrthonormalVandermonde K p R k := by
      ext x
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, weightedOrthonormalVandermonde_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc evalOnSet K (p j) x
          = ∑ r : Fin N, evalOnSet K (p r) x * (1 : Matrix (Fin N) (Fin N) ℝ) r j := by
              simp [Matrix.one_apply]
        _ = ∑ r : Fin N, evalOnSet K (p r) x * (R⁻¹ * R) r j := by
              rw [Matrix.nonsing_inv_mul R hR]
        _ = ∑ r : Fin N, ∑ k : Fin N, R k j * (evalOnSet K (p r) x * R⁻¹ r k) :=
              Finset.sum_congr rfl fun r _ ↦ by
                simp only [Matrix.mul_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by ring
    change evalOnSet K (p j) ∈ _
    rw [heq]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- Each `weightedOrthonormalVandermonde K p R k` belongs to `polyRestrictionSubmodule K n`
whenever every `p r` has total degree at most `n`. -/
theorem weightedOrthonormalVandermonde_mem_polyRestrictionSubmodule {d N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp : ∀ r, (p r).totalDegree ≤ n) (R : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) :
    weightedOrthonormalVandermonde K p R k ∈ polyRestrictionSubmodule K n :=
  (Submodule.span_le.mpr (by
    rintro _ ⟨r, rfl⟩; exact mem_polyRestrictionSubmodule_iff.mpr ⟨p r, hp r, rfl⟩))
    (weightedOrthonormalVandermonde_mem_span K p R k)

/-- Matrix infinity norm `‖A‖_∞ = max_i ∑_j |A i j|` (evaluating to `0` on empty row sets). -/
@[expose] noncomputable def matrixInftyNorm {L M : ℕ} (A : Matrix (Fin L) (Fin M) ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin L)).sup fun i ↦ ∑ j : Fin M, ‖A i j‖₊ : ℝ≥0) : ℝ)

/-- Definitional equation for `matrixInftyNorm`. -/
theorem matrixInftyNorm_def {L M : ℕ} (A : Matrix (Fin L) (Fin M) ℝ) :
    matrixInftyNorm A =
      (((Finset.univ : Finset (Fin L)).sup fun i ↦ ∑ j : Fin M, ‖A i j‖₊ : ℝ≥0) : ℝ) := rfl

/-- Nonnegativity of `matrixInftyNorm`. -/
theorem matrixInftyNorm_nonneg {L M : ℕ} (A : Matrix (Fin L) (Fin M) ℝ) :
    0 ≤ matrixInftyNorm A := NNReal.coe_nonneg _

/-- On nonempty row indices `0 < L`, `matrixInftyNorm A` equals `max_i ∑_j |A i j|`. -/
theorem matrixInftyNorm_eq_sup' {L M : ℕ} (hL : 0 < L) (A : Matrix (Fin L) (Fin M) ℝ) :
    matrixInftyNorm A =
      (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun i ↦ ∑ j : Fin M, |A i j|) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [matrixInftyNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcoe : ((Finset.univ.sup' Finset.univ_nonempty (fun i : Fin L ↦ ∑ j : Fin M, ‖A i j‖₊) :
        ℝ≥0) : ℝ) = Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin L ↦ ((∑ j : Fin M, ‖A i j‖₊ : ℝ≥0) : ℝ)) := by
    simpa only [Function.comp_def] using
      Finset.apply_sup'_eq_sup'_comp (f := fun i : Fin L ↦ ∑ j : Fin M, ‖A i j‖₊)
        (g := ((↑) : ℝ≥0 → ℝ)) Finset.univ_nonempty (fun _ _ ↦ rfl)
  rw [hcoe]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  simp [NNReal.coe_sum, Real.norm_eq_abs]

private lemma sqrt_mul_weightedOrthonormal_eq_Q {d M N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (w : Fin M → ℝ)
    (p : Fin N → MvPolynomial (Fin d) ℝ)
    (Q : Matrix (Fin M) (Fin N) ℝ) (R : Matrix (Fin N) (Fin N) ℝ)
    (hQR : Matrix.diagonal (fun j ↦ Real.sqrt (w j)) *
      vandermondeMatrix (fun i ↦ (ξ i).1) p = Q * R)
    (hR : IsUnit R.det) (j : Fin M) (k : Fin N) :
    Real.sqrt (w j) * weightedOrthonormalVandermonde K p R k (ξ j) = Q j k := by
  have hmul : Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
      (vandermondeMatrix (fun i ↦ (ξ i).1) p * R⁻¹) = Q := by
    rw [← Matrix.mul_assoc, hQR, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR, Matrix.mul_one]
  have hentry := congr_arg (fun A : Matrix (Fin M) (Fin N) ℝ ↦ A j k) hmul
  rw [Matrix.diagonal_mul] at hentry
  simp only [Matrix.mul_apply, vandermondeMatrix_apply] at hentry
  simpa only [weightedOrthonormalVandermonde_apply, evalOnSet_apply, Finset.mul_sum, mul_assoc]
    using hentry

/-- Discrete weighted `ℓ^2_W(Ξ)`-orthonormality of `weightedOrthonormalVandermonde K p R`
from the weighted Vandermonde QR factorization `diag(√w) * V_n(Ξ) = Q * R` with `Qᵀ * Q = 1`
and invertible `R`. -/
theorem discreteWeightedOrthonormal_of_qr {d M N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (w : Fin M → ℝ)
    (hw : ∀ j, 0 ≤ w j) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (Q : Matrix (Fin M) (Fin N) ℝ) (R : Matrix (Fin N) (Fin N) ℝ)
    (hQR : Matrix.diagonal (fun j ↦ Real.sqrt (w j)) *
      vandermondeMatrix (fun i ↦ (ξ i).1) p = Q * R)
    (hQ : Qᵀ * Q = 1) (hR : IsUnit R.det) (k l : Fin N) :
    discreteWeightedInner ξ w (weightedOrthonormalVandermonde K p R k)
      (weightedOrthonormalVandermonde K p R l) = if k = l then 1 else 0 := by
  calc discreteWeightedInner ξ w (weightedOrthonormalVandermonde K p R k)
        (weightedOrthonormalVandermonde K p R l)
      = ∑ j : Fin M, (Real.sqrt (w j) * weightedOrthonormalVandermonde K p R k (ξ j)) *
          (Real.sqrt (w j) * weightedOrthonormalVandermonde K p R l (ξ j)) := by
          rw [discreteWeightedInner_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by
            conv_lhs => rw [← Real.mul_self_sqrt (hw j)]
            ring
    _ = ∑ j : Fin M, Qᵀ k j * Q j l := Finset.sum_congr rfl fun j _ ↦ by
          rw [sqrt_mul_weightedOrthonormal_eq_Q K ξ w p Q R hQR hR j k,
            sqrt_mul_weightedOrthonormal_eq_Q K ξ w p Q R hQR hR j l, Matrix.transpose_apply]
    _ = (Qᵀ * Q) k l := by rw [Matrix.mul_apply]
    _ = if k = l then 1 else 0 := by rw [hQ, Matrix.one_apply]

private lemma lebesgueMeshNorm_image_eq_sup' {d L M : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (φ : Fin M → C(K, ℝ)) (hL : 0 < L) (x : Fin L → K) :
    lebesgueMeshNorm K φ (Finset.univ.image fun i ↦ (x i).1) =
      (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun i ↦ lebesgueFunction K φ (x i)) := by
  set s := Finset.univ.image fun i ↦ (x i).1
  have hX_ne : s.Nonempty := ⟨(x ⟨0, hL⟩).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hXK : (s : Set (EuclideanSpace ℝ (Fin d))) ⊆ K := by
    rintro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy); exact (x i).2
  rw [lebesgueMeshNorm_eq_sup'_of_subset K _ _ hX_ne hXK]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hX_ne.attach _ fun y _ ↦ ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.2
    rw [show (⟨y.1, hXK y.2⟩ : K) = x i from Subtype.ext hi.symm]
    exact Finset.le_sup' (fun r ↦ lebesgueFunction K φ (x r)) (Finset.mem_univ i)
  · refine Finset.sup'_le ⟨⟨0, hL⟩, Finset.mem_univ _⟩ _ fun i _ ↦ ?_
    exact Finset.le_sup' (fun y : s ↦ lebesgueFunction K φ ⟨y.1, hXK y.2⟩)
      (Finset.mem_attach s ⟨(x i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- Matrix infinity-norm formula for the discrete mesh Lebesgue norm of weighted least-squares:
`lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w π) X = ‖V_X * R⁻¹ * Qᵀ * diag(√w)‖_∞`.
-/
theorem lebesgueMeshNorm_weightedLeastSquares_eq_matrix_infty {d L M N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (w : Fin M → ℝ)
    (hw : ∀ j, 0 ≤ w j) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (Q : Matrix (Fin M) (Fin N) ℝ) (R : Matrix (Fin N) (Fin N) ℝ)
    (hQR : Matrix.diagonal (fun j ↦ Real.sqrt (w j)) *
      vandermondeMatrix (fun i ↦ (ξ i).1) p = Q * R)
    (hR : IsUnit R.det) (x : Fin L → K) :
    let π := weightedOrthonormalVandermonde K p R
    let A : Matrix (Fin L) (Fin M) ℝ :=
      vandermondeMatrix (fun i ↦ (x i).1) p * R⁻¹ * Qᵀ *
        Matrix.diagonal (fun j ↦ Real.sqrt (w j))
    lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w π)
        (Finset.univ.image fun i ↦ (x i).1) = matrixInftyNorm A := by
  intro π A
  have hentry : ∀ i : Fin L, ∀ j : Fin M,
      A i j = weightedLeastSquaresWeights K ξ w π j (x i) := by
    intro i j
    have hVR : (vandermondeMatrix (fun r ↦ (x r).1) p * R⁻¹) i = fun k ↦ π k (x i) := by
      ext k; simp [Matrix.mul_apply, vandermondeMatrix_apply, π,
        weightedOrthonormalVandermonde_apply, evalOnSet_apply]
    have hAij : A i j = (∑ k : Fin N, π k (x i) * Q j k) * Real.sqrt (w j) := by
      dsimp only [A]; rw [Matrix.mul_diagonal]
      change ((vandermondeMatrix (fun r ↦ (x r).1) p * R⁻¹ * Qᵀ) i j) * Real.sqrt (w j) = _
      rw [Matrix.mul_apply]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hVR, Matrix.transpose_apply]
    rw [hAij, weightedLeastSquaresWeights_apply, reproducingKernel_apply, Finset.mul_sum]
    calc (∑ k : Fin N, π k (x i) * Q j k) * Real.sqrt (w j)
        = ∑ k : Fin N, π k (x i) * (Real.sqrt (w j) * π k (ξ j)) * Real.sqrt (w j) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by
              rw [sqrt_mul_weightedOrthonormal_eq_Q K ξ w p Q R hQR hR j k]
      _ = ∑ k : Fin N, w j * (π k (x i) * π k (ξ j)) := Finset.sum_congr rfl fun k _ ↦ by
            conv_rhs => rw [← Real.mul_self_sqrt (hw j)]
            ring
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hsub : (Finset.univ.image (fun i : Fin 0 ↦ (x i).1)) = ∅ := by simp
    rw [hsub]; simp [lebesgueMeshNorm_def, matrixInftyNorm_def, FiniteElement.supNormOn_def]
  · rw [lebesgueMeshNorm_image_eq_sup' K _ hL x, matrixInftyNorm_eq_sup' hL]
    refine Finset.sup'_congr ⟨⟨0, hL⟩, Finset.mem_univ _⟩ rfl fun i _ ↦ ?_
    rw [lebesgueFunction_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hentry i j]

/-- Explicit row-sum form of `lebesgueMeshNorm` for weighted least-squares over mesh nodes
`x : Fin L → K` when `0 < L`. -/
theorem lebesgueMeshNorm_weightedLeastSquares_eq_sup'_reproducingKernel {d L M N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (w : Fin M → ℝ)
    (hw : ∀ j, 0 ≤ w j) (π : Fin N → C(K, ℝ)) (hL : 0 < L) (x : Fin L → K) :
    lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w π)
        (Finset.univ.image fun i ↦ (x i).1) =
      (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun i ↦ ∑ j : Fin M, w j * |∑ k : Fin N, π k (x i) * π k (ξ j)|) := by
  rw [lebesgueMeshNorm_image_eq_sup' K _ hL x]
  refine Finset.sup'_congr ⟨⟨0, hL⟩, Finset.mem_univ _⟩ rfl fun i _ ↦ ?_
  rw [lebesgueFunction_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [weightedLeastSquaresWeights_apply, abs_mul, abs_of_nonneg (hw j), reproducingKernel_apply]

/-- Combined two-sided Lebesgue constant and matrix-infinity-norm estimate for QR-computed
weighted least-squares on an admissible polynomial mesh `X` whose `m * n` mesh is parametrized
by `x : Fin L → K`. -/
theorem weightedLeastSquares_bounds_general_of_qr {d L M N m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {c α : ℝ}
    (hX : IsAdmissiblePolyMesh d K X c α) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → K) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j)
    (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp_span : Submodule.span ℝ (Set.range fun r ↦ evalOnSet K (p r)) =
      polyRestrictionSubmodule K n)
    (Q : Matrix (Fin M) (Fin N) ℝ) (R : Matrix (Fin N) (Fin N) ℝ)
    (hQR : Matrix.diagonal (fun j ↦ Real.sqrt (w j)) *
      vandermondeMatrix (fun i ↦ (ξ i).1) p = Q * R)
    (hQ : Qᵀ * Q = 1) (hR : IsUnit R.det)
    (x : Fin L → K) (hx : Finset.univ.image (fun i ↦ (x i).1) = X (m * n)) :
    let π := weightedOrthonormalVandermonde K p R
    let A : Matrix (Fin L) (Fin M) ℝ :=
      vandermondeMatrix (fun i ↦ (x i).1) p * R⁻¹ * Qᵀ *
        Matrix.diagonal (fun j ↦ Real.sqrt (w j))
    (∀ f ∈ polyRestrictionSubmodule K n, weightedLeastSquaresCLM K ξ w π f = f) ∧
      matrixInftyNorm A ≤ ‖weightedLeastSquaresCLM K ξ w π‖ ∧
      ‖weightedLeastSquaresCLM K ξ w π‖ ≤ c ^ (1 / (m : ℝ)) * matrixInftyNorm A := by
  intro π A
  have hmat := lebesgueMeshNorm_weightedLeastSquares_eq_matrix_infty K ξ w (fun j ↦ (hw j).le)
    p Q R hQR hR x
  rw [hx] at hmat; rw [← hmat]
  exact weightedLeastSquares_bounds_general K X hX hm hn ξ w hw π
    ((weightedOrthonormalVandermonde_span_eq K p R hR).trans hp_span)
    (discreteWeightedOrthonormal_of_qr K ξ w (fun j ↦ (hw j).le) p Q R hQR hQ hR)

end MatrixForm

/-! ### 4. Explicit Midpoint Relative-Error Bounds for Small Oversampling Factors -/

section ChebyshevErrorChecks

/-- Midpoint relative-error bound for the $d$-cube at $m = 3$:
`7/100 < (chebyshevConstant 3 - 1) / 2 < 8/100 < 1/10` (approx. `7.7%`). -/
theorem chebyshevConstant_three_midpointRelError_bounds :
    7 / 100 < (chebyshevConstant 3 - 1) / 2 ∧
      (chebyshevConstant 3 - 1) / 2 < 8 / 100 ∧
      (chebyshevConstant 3 - 1) / 2 < 1 / 10 := by
  have hc3 : chebyshevConstant 3 = 2 / Real.sqrt 3 := by
    rw [chebyshevConstant_def, show Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 by norm_num,
      Real.cos_pi_div_six, inv_div]
  have hlo : (173 / 100 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 3 < 174 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by positivity
  have h1 : 57 / 50 < 2 / Real.sqrt 3 := (lt_div_iff₀ hpos).mpr (by linarith)
  have h2 : 2 / Real.sqrt 3 < 29 / 25 := (div_lt_iff₀ hpos).mpr (by linarith)
  rw [hc3]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Midpoint relative-error bound for the 2-simplex and disk at $m = 4$:
`8/100 < ((chebyshevConstant 4) ^ 2 - 1) / 2 < 9/100 < 1/10` (approx. `8.6%`). -/
theorem chebyshevConstant_four_sq_midpointRelError_bounds :
    8 / 100 < ((chebyshevConstant 4) ^ 2 - 1) / 2 ∧
      ((chebyshevConstant 4) ^ 2 - 1) / 2 < 9 / 100 ∧
      ((chebyshevConstant 4) ^ 2 - 1) / 2 < 1 / 10 := by
  have hpos : 0 < 2 + Real.sqrt 2 := by positivity
  have hc4_sq : (chebyshevConstant 4) ^ 2 = 4 / (2 + Real.sqrt 2) := by
    rw [chebyshevConstant_def, show Real.pi / (2 * ((4 : ℕ) : ℝ)) = Real.pi / 8 by norm_num,
      Real.cos_pi_div_eight, inv_div, div_pow, Real.sq_sqrt hpos.le]; norm_num
  have hlo : (141 / 100 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 2 < 142 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h1 : 29 / 25 < 4 / (2 + Real.sqrt 2) := (lt_div_iff₀ hpos).mpr (by linarith)
  have h2 : 4 / (2 + Real.sqrt 2) < 59 / 50 := (div_lt_iff₀ hpos).mpr (by linarith)
  rw [hc4_sq]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Midpoint relative-error bound for the 3-simplex and ball at $m = 5$:
`8/100 < ((chebyshevConstant 5) ^ 3 - 1) / 2 < 9/100 < 1/10` (approx. `8.1%`). -/
theorem chebyshevConstant_five_cube_midpointRelError_bounds :
    8 / 100 < ((chebyshevConstant 5) ^ 3 - 1) / 2 ∧
      ((chebyshevConstant 5) ^ 3 - 1) / 2 < 9 / 100 ∧
      ((chebyshevConstant 5) ^ 3 - 1) / 2 < 1 / 10 := by
  have hcos_sq : (Real.cos (Real.pi / 10)) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have h2 : Real.cos (Real.pi / 5) = 2 * (Real.cos (Real.pi / 10)) ^ 2 - 1 := by
      simpa [show 2 * (Real.pi / 10) = Real.pi / 5 by ring] using Real.cos_two_mul (Real.pi / 10)
    rw [Real.cos_pi_div_five] at h2; linarith
  have hc5_six : (chebyshevConstant 5) ^ 6 = (8 / (5 + Real.sqrt 5)) ^ 3 := by
    have hsq : (chebyshevConstant 5) ^ 2 = 8 / (5 + Real.sqrt 5) := by
      rw [chebyshevConstant_def, show Real.pi / (2 * ((5 : ℕ) : ℝ)) = Real.pi / 10 by norm_num,
        inv_pow, hcos_sq, inv_div]
    calc (chebyshevConstant 5) ^ 6 = ((chebyshevConstant 5) ^ 2) ^ 3 := by ring
      _ = (8 / (5 + Real.sqrt 5)) ^ 3 := by rw [hsq]
  have hlo : (11 / 5 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 5 < 56 / 25 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_pos : 0 < 5 + Real.sqrt 5 := by positivity
  have hpow_gt : (29 / 25 : ℝ) ^ 2 < (chebyshevConstant 5) ^ 6 := by
    rw [hc5_six, div_pow, div_pow, div_lt_div_iff₀ (by norm_num) (pow_pos hden_pos 3)]
    have hcube : (5 + Real.sqrt 5) ^ 3 < (181 / 25 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) hden_pos.le (by decide)
    norm_num at hcube ⊢; linarith
  have hpow_lt : (chebyshevConstant 5) ^ 6 < (59 / 50 : ℝ) ^ 2 := by
    rw [hc5_six, div_pow, div_pow, div_lt_div_iff₀ (pow_pos hden_pos 3) (by norm_num)]
    have hcube : (36 / 5 : ℝ) ^ 3 < (5 + Real.sqrt 5) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    norm_num at hcube ⊢; linarith
  have hsq_eq : ((chebyshevConstant 5) ^ 3) ^ 2 = (chebyshevConstant 5) ^ 6 := by ring
  have hc5_cube_pos : 0 < (chebyshevConstant 5) ^ 3 :=
    pow_pos (chebyshevConstant_pos (by omega)) 3
  have h1 : (29 / 25 : ℝ) < (chebyshevConstant 5) ^ 3 :=
    lt_of_pow_lt_pow_left₀ 2 hc5_cube_pos.le (by linarith [hpow_gt, hsq_eq])
  have h2 : (chebyshevConstant 5) ^ 3 < 59 / 50 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith [hpow_lt, hsq_eq])
  exact ⟨by linarith, by linarith, by linarith⟩

end ChebyshevErrorChecks

/-! ### 5. Standard Least-Squares Bound and Discrete Measure Compression -/

section MeasureCompression

/-- Rough Calvi–Levenberg norm bound for standard (equally weighted) discrete least-squares on a
`c`-norming sampling set: `‖L_n‖ ≤ c * √M`. -/
theorem norm_standardLeastSquares_le_mul_sqrt {d M N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (ξ : Fin M → K) (π : Fin N → C(K, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K n)
    (hπ_orth : ∀ k l : Fin N,
      discreteWeightedInner ξ (fun _ ↦ 1) (π k) (π l) = if k = l then 1 else 0)
    {c : ℝ} (hX : IsPolyNormingSet d n K (Set.range fun j ↦ (ξ j).1) c) :
    ‖weightedLeastSquaresCLM K ξ (fun _ ↦ 1) π‖ ≤ c * Real.sqrt M := by
  rcases isEmpty_or_nonempty K with hK_empty | hK_ne
  · have hM0 : M = 0 := by
      by_contra hM; exact hK_empty.false (ξ ⟨0, Nat.pos_of_ne_zero hM⟩)
    have hop0 : weightedLeastSquaresCLM K ξ (fun _ ↦ 1) π = 0 := by
      ext f x; exact IsEmpty.elim hK_empty x
    rw [hop0, ContinuousLinearMap.opNorm_zero, hM0, Nat.cast_zero, Real.sqrt_zero, mul_zero]
  · have hc0 : 0 ≤ c := by
      linarith [one_le_of_isPolyNormingSet ⟨hK_ne.some, hK_ne.some.2⟩ hX]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hc0 (Real.sqrt_nonneg M)) fun f ↦ ?_
    let Lf := weightedLeastSquaresCLM K ξ (fun _ ↦ 1) π f
    let a : Fin N → ℝ := fun k ↦ discreteWeightedInner ξ (fun _ ↦ 1) f (π k)
    have hLf_eq : Lf = ∑ k : Fin N, a k • π k := weightedLeastSquaresCLM_def K ξ (fun _ ↦ 1) π f
    have hLf_mem : Lf ∈ polyRestrictionSubmodule K n := by
      rw [hLf_eq, ← hπ_span]; exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
    obtain ⟨p, hp_deg, hp_eval⟩ := mem_polyRestrictionSubmodule_iff.mp hLf_mem
    have hp_coe : ∀ x : K, TauCeti.polynomialEvalₗ (Fin d) p x.1 = Lf x := fun x ↦ by
      simpa [evalOnSet_apply, TauCeti.polynomialEvalₗ_apply] using DFunLike.congr_fun hp_eval x
    have hLf_norm_sq : discreteWeightedInner ξ (fun _ ↦ 1) Lf Lf = ∑ k : Fin N, (a k) ^ 2 := by
      rw [hLf_eq]
      simp only [discreteWeightedInner_apply, one_mul, ContinuousMap.coe_sum,
        ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ j : Fin M, (∑ k : Fin N, a k * π k (ξ j)) * (∑ l : Fin N, a l * π l (ξ j))
          = ∑ k : Fin N, ∑ l : Fin N, a k * a l *
              ∑ j : Fin M, 1 * π k (ξ j) * π l (ξ j) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ k : Fin N, ∑ l : Fin N, a k * a l * (if k = l then 1 else 0) :=
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
                simpa [discreteWeightedInner_apply] using
                  congrArg (a k * a l * ·) (hπ_orth k l)
        _ = ∑ k : Fin N, (a k) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by simp [sq]
    have hf_Lf : discreteWeightedInner ξ (fun _ ↦ 1) f Lf = ∑ k : Fin N, (a k) ^ 2 := by
      rw [hLf_eq]
      simp only [discreteWeightedInner_apply, one_mul, ContinuousMap.coe_sum,
        ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc ∑ j : Fin M, f (ξ j) * (a k * π k (ξ j))
          = a k * discreteWeightedInner ξ (fun _ ↦ 1) f (π k) := by
              rw [discreteWeightedInner_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (a k) ^ 2 := by simp [a, sq]
    have hpyth : discreteWeightedInner ξ (fun _ ↦ 1) Lf Lf ≤
        discreteWeightedInner ξ (fun _ ↦ 1) f f := by
      have hsq : 0 ≤ ∑ j : Fin M, (f (ξ j) - Lf (ξ j)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hid : ∑ j : Fin M, (f (ξ j) - Lf (ξ j)) ^ 2 =
          discreteWeightedInner ξ (fun _ ↦ 1) f f -
            2 * discreteWeightedInner ξ (fun _ ↦ 1) f Lf +
            discreteWeightedInner ξ (fun _ ↦ 1) Lf Lf := by
        simp only [discreteWeightedInner_apply, one_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hLf_le_f : ∑ j : Fin M, (Lf (ξ j)) ^ 2 ≤ (M : ℝ) * ‖f‖ ^ 2 := by
      have hle2 : discreteWeightedInner ξ (fun _ ↦ 1) f f ≤ (M : ℝ) * ‖f‖ ^ 2 := by
        rw [discreteWeightedInner_apply]
        calc ∑ j : Fin M, 1 * f (ξ j) * f (ξ j)
            = ∑ j : Fin M, (f (ξ j)) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ ∑ _j : Fin M, ‖f‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              simpa [Real.norm_eq_abs, sq_abs] using
                pow_le_pow_left₀ (abs_nonneg _) (ContinuousMap.norm_coe_le_norm f (ξ j)) 2
          _ = (M : ℝ) * ‖f‖ ^ 2 := by simp
      simpa [discreteWeightedInner_apply, sq] using hpyth.trans hle2
    have hpt_ξ : ∀ j : Fin M, |Lf (ξ j)| ≤ Real.sqrt M * ‖f‖ := fun j ↦ by
      have h1 : (Lf (ξ j)) ^ 2 ≤ (M : ℝ) * ‖f‖ ^ 2 :=
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (Lf (ξ i))) (Finset.mem_univ j)).trans hLf_le_f
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg M),
        Real.sqrt_sq (norm_nonneg f)] using Real.sqrt_le_sqrt h1
    have hmesh_bound : FiniteElement.supNormOn (Set.range fun j ↦ (ξ j).1)
        (TauCeti.polynomialEvalₗ (Fin d) p) ≤ Real.sqrt M * ‖f‖ := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · have hrange : (Set.range fun j : Fin 0 ↦ (ξ j).1) = ∅ := by simp
        simp [hrange, FiniteElement.supNormOn_def]
      · have hne : (Set.range fun j : Fin M ↦ (ξ j).1).Nonempty :=
          ⟨(ξ ⟨0, hM⟩).1, ⟨0, hM⟩, rfl⟩
        refine FiniteElement.supNormOn_le_of_forall hne ?_
        rintro _ ⟨j, rfl⟩; rw [hp_coe (ξ j)]; exact hpt_ξ j
    have hbdd_K : BddAbove ((fun x ↦ |TauCeti.polynomialEvalₗ (Fin d) p x|) '' K) :=
      ((isCompact_iff_compactSpace.mpr inferInstance).image
        (polynomialEval_continuous p)).bddAbove
    have hK_bound : FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p) ≤
        c * Real.sqrt M * ‖f‖ := by
      calc FiniteElement.supNormOn K (TauCeti.polynomialEvalₗ (Fin d) p)
          ≤ c * FiniteElement.supNormOn (Set.range fun j ↦ (ξ j).1)
              (TauCeti.polynomialEvalₗ (Fin d) p) := hX.2 p hp_deg
        _ ≤ c * (Real.sqrt M * ‖f‖) := mul_le_mul_of_nonneg_left hmesh_bound hc0
        _ = c * Real.sqrt M * ‖f‖ := by ring
    refine (ContinuousMap.norm_le Lf (mul_nonneg (mul_nonneg hc0 (Real.sqrt_nonneg M))
      (norm_nonneg f))).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, ← hp_coe x]
    exact (FiniteElement.abs_apply_le_supNormOn hbdd_K x.2).trans hK_bound

/-- Equivalence between polynomial moment matching on `polyRestrictionSubmodule K (2 * n)` and
the Vandermonde transpose system `V_{2n}(Ξ)ᵀ *ᵥ w' = V_{2n}(Ξ)ᵀ *ᵥ w`. -/
theorem momentMatching_iff_vandermonde_transpose {d M N₂ n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (w w' : Fin M → ℝ)
    (q : Fin N₂ → MvPolynomial (Fin d) ℝ)
    (hq_span : Submodule.span ℝ (Set.range fun r ↦ evalOnSet K (q r)) =
      polyRestrictionSubmodule K (2 * n)) :
    (vandermondeMatrix (fun j ↦ (ξ j).1) q)ᵀ *ᵥ w' =
        (vandermondeMatrix (fun j ↦ (ξ j).1) q)ᵀ *ᵥ w ↔
      ∀ f ∈ polyRestrictionSubmodule K (2 * n),
        ∑ j : Fin M, w' j * f (ξ j) = ∑ j : Fin M, w j * f (ξ j) := by
  have hcol : ∀ (u : Fin M → ℝ) (r : Fin N₂),
      ((vandermondeMatrix (fun j ↦ (ξ j).1) q)ᵀ *ᵥ u) r =
        ∑ j : Fin M, u j * evalOnSet K (q r) (ξ j) := fun u r ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, vandermondeMatrix_apply,
      evalOnSet_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · intro hmat f hf
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hq_span ▸ hf)
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := congr_fun hmat r; rw [hcol w' r, hcol w r] at hr
    have hpull : ∀ u : Fin M → ℝ, ∑ j : Fin M, u j * (c r * evalOnSet K (q r) (ξ j)) =
        c r * ∑ j : Fin M, u j * evalOnSet K (q r) (ξ j) := fun u ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull w', hr, ← hpull w]
  · intro hpoly; ext r; rw [hcol w' r, hcol w r]
    exact hpoly (evalOnSet K (q r)) (hq_span ▸ Submodule.subset_span (Set.mem_range_self r))

/-- Moment matching up to degree `2 * n` preserves the discrete inner product on
`polyRestrictionSubmodule K n`. -/
theorem discreteWeightedInner_eq_of_momentMatching {d M n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (w w' : Fin M → ℝ)
    (hmom : ∀ q ∈ polyRestrictionSubmodule K (2 * n),
      ∑ j : Fin M, w' j * q (ξ j) = ∑ j : Fin M, w j * q (ξ j))
    {f g : C(K, ℝ)} (hf : f ∈ polyRestrictionSubmodule K n)
    (hg : g ∈ polyRestrictionSubmodule K n) :
    discreteWeightedInner ξ w' f g = discreteWeightedInner ξ w f g := by
  have hfg : f * g ∈ polyRestrictionSubmodule K (2 * n) := by
    rw [two_mul]; exact mul_mem_polyRestrictionSubmodule hf hg
  simpa [discreteWeightedInner_apply, mul_assoc] using hmom (f * g) hfg

/-- Moment matching up to degree `2 * n` preserves `ℓ^2`-orthonormality of any basis `π` of
`polyRestrictionSubmodule K n`. -/
theorem discreteWeightedOrthonormal_of_momentMatching {d M N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (w w' : Fin M → ℝ)
    (hmom : ∀ q ∈ polyRestrictionSubmodule K (2 * n),
      ∑ j : Fin M, w' j * q (ξ j) = ∑ j : Fin M, w j * q (ξ j))
    (π : Fin N → C(K, ℝ)) (hπ_mem : ∀ k, π k ∈ polyRestrictionSubmodule K n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0)
    (k l : Fin N) :
    discreteWeightedInner ξ w' (π k) (π l) = if k = l then 1 else 0 := by
  rw [discreteWeightedInner_eq_of_momentMatching K ξ w w' hmom (hπ_mem k) (hπ_mem l), hπ_orth k l]

/-- Both the full and moment-matched weighted least-squares operators have the same orthonormal
basis `π` and reproducing kernel `reproducingKernel π`, hence both act as projections onto
`polyRestrictionSubmodule K n` and agree on `polyRestrictionSubmodule K n`. -/
theorem compressedWeightedLeastSquares_proj_eq {d M N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (ξ : Fin M → K) (w w' : Fin M → ℝ)
    (hmom : ∀ q ∈ polyRestrictionSubmodule K (2 * n),
      ∑ j : Fin M, w' j * q (ξ j) = ∑ j : Fin M, w j * q (ξ j))
    (π : Fin N → C(K, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    (∀ k l : Fin N, discreteWeightedInner ξ w' (π k) (π l) = if k = l then 1 else 0) ∧
      (∀ f : C(K, ℝ), weightedLeastSquaresCLM K ξ w' π f ∈ polyRestrictionSubmodule K n) ∧
      (∀ f ∈ polyRestrictionSubmodule K n,
        weightedLeastSquaresCLM K ξ w' π f = f ∧
        weightedLeastSquaresCLM K ξ w π f = f) := by
  have hπ_mem : ∀ k, π k ∈ polyRestrictionSubmodule K n :=
    fun k ↦ hπ_span ▸ Submodule.subset_span (Set.mem_range_self k)
  have hπ_orth' := discreteWeightedOrthonormal_of_momentMatching K ξ w w' hmom π hπ_mem hπ_orth
  refine ⟨hπ_orth', fun f ↦ ?_, fun f hf ↦ ?_⟩
  · rw [weightedLeastSquaresCLM_def, ← hπ_span]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hπ_span ▸ hf)
    have hproj : ∀ u : Fin M → ℝ,
        (∀ k l : Fin N, discreteWeightedInner ξ u (π k) (π l) = if k = l then 1 else 0) →
        weightedLeastSquaresCLM K ξ u π (∑ l : Fin N, c l • π l) = ∑ l : Fin N, c l • π l := by
      intro u hu
      rw [weightedLeastSquaresCLM_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
      simp only [discreteWeightedInner_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ l : Fin N, ∑ j : Fin M, u j * (c l * π l (ξ j)) * π k (ξ j)
          = ∑ l : Fin N, c l * discreteWeightedInner ξ u (π l) (π k) :=
              Finset.sum_congr rfl fun l _ ↦ by
                rw [discreteWeightedInner_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = c k := by simp_rw [hu]; simp
    exact ⟨hproj w' hπ_orth', hproj w hπ_orth⟩

private lemma sum_filter_support_eq {M : ℕ} (w' : Fin M → ℝ) (g : Fin M → ℝ) :
    let S : Finset (Fin M) := Finset.univ.filter fun j ↦ w' j ≠ 0
    ∑ r : Fin S.card, g (S.equivFin.symm r).1 = ∑ j : Fin M, (if w' j = 0 then 0 else g j) := by
  classical
  intro S
  rw [Equiv.sum_comp S.equivFin.symm (fun j : S ↦ g j.1), Finset.sum_coe_sort S g]
  rw [show ∑ j ∈ S, g j = ∑ j ∈ S, (if w' j = 0 then 0 else g j) from
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjS ↦ by
    simp [show w' j = 0 by simpa [S] using hjS]

private lemma discreteWeightedInner_support_eq {d M : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (ξ : Fin M → K) (w' : Fin M → ℝ) (f g : C(K, ℝ)) :
    let S : Finset (Fin M) := Finset.univ.filter fun j ↦ w' j ≠ 0
    let ξc : Fin S.card → K := fun r ↦ ξ (S.equivFin.symm r).1
    let wc : Fin S.card → ℝ := fun r ↦ w' (S.equivFin.symm r).1
    discreteWeightedInner ξc wc f g = discreteWeightedInner ξ w' f g := by
  intro S ξc wc; simp only [discreteWeightedInner_apply, ξc, wc]
  rw [sum_filter_support_eq w' (fun j ↦ w' j * f (ξ j) * g (ξ j))]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> simp [h]

/-- Restricting a sparse weight vector `w'` to its nonzero active support `S = {j | w' j ≠ 0}`
preserves the discrete inner product, the weighted least-squares operator, its Lebesgue function,
and its operator norm. -/
theorem compressedWeightedLeastSquares_eq_support {d M N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (ξ : Fin M → K) (w' : Fin M → ℝ) (hw' : ∀ j, 0 ≤ w' j) (π : Fin N → C(K, ℝ)) :
    let S : Finset (Fin M) := Finset.univ.filter fun j ↦ w' j ≠ 0
    let e : Fin S.card ≃ S := S.equivFin.symm
    let ξc : Fin S.card → K := fun r ↦ ξ (e r).1
    let wc : Fin S.card → ℝ := fun r ↦ w' (e r).1
    (∀ r, 0 < wc r) ∧
      (∀ f g : C(K, ℝ), discreteWeightedInner ξc wc f g = discreteWeightedInner ξ w' f g) ∧
      weightedLeastSquaresCLM K ξc wc π = weightedLeastSquaresCLM K ξ w' π ∧
      lebesgueFunction K (weightedLeastSquaresWeights K ξc wc π) =
        lebesgueFunction K (weightedLeastSquaresWeights K ξ w' π) ∧
      ‖weightedLeastSquaresCLM K ξc wc π‖ = ‖weightedLeastSquaresCLM K ξ w' π‖ := by
  classical
  intro S e ξc wc
  have hwc_pos : ∀ r, 0 < wc r := fun r ↦
    lt_of_le_of_ne (hw' _) (Finset.mem_filter.mp (e r).2).2.symm
  have hinner : ∀ f g : C(K, ℝ),
      discreteWeightedInner ξc wc f g = discreteWeightedInner ξ w' f g :=
    discreteWeightedInner_support_eq ξ w'
  have hop : weightedLeastSquaresCLM K ξc wc π = weightedLeastSquaresCLM K ξ w' π := by
    ext f x; rw [weightedLeastSquaresCLM_def, weightedLeastSquaresCLM_def]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hinner f (π k)]
  have hleb : lebesgueFunction K (weightedLeastSquaresWeights K ξc wc π) =
      lebesgueFunction K (weightedLeastSquaresWeights K ξ w' π) := by
    ext x; simp only [lebesgueFunction_apply, weightedLeastSquaresWeights_apply, ξc, wc]
    rw [sum_filter_support_eq w' (fun j ↦ |w' j * reproducingKernel π x (ξ j)|)]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> simp [h]
  exact ⟨hwc_pos, hinner, hop, hleb, by rw [hop]⟩

/-- When `(ξ, w)` is an exact positive quadrature formula for `μ` on
`polyRestrictionSubmodule K (2 * n)`, any nonnegative moment-matching compression `w'` induces a
positive compressed quadrature `(ξc, wc)` exact on `polyRestrictionSubmodule K (2 * n)` whose
weighted least-squares operator coincides with Sloan's hyperinterpolation operator, agrees with
`fourierProjectionCLM K μ π` on `polyRestrictionSubmodule K n`, and satisfies the two-sided mesh
Lebesgue constant bounds on any general admissible polynomial mesh `X`. -/
theorem compressedWeightedLeastSquares_eq_hyperinterpolation {d M N m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {c α : ℝ}
    (hX : IsAdmissiblePolyMesh d K X c α) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (μ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure μ]
    (ξ : Fin M → K) (w w' : Fin M → ℝ) (hw' : ∀ j, 0 ≤ w' j)
    (hquad : ∀ q ∈ polyRestrictionSubmodule K (2 * n),
      ∫ x : K, q x ∂μ = ∑ j : Fin M, w j * q (ξ j))
    (hmom : ∀ q ∈ polyRestrictionSubmodule K (2 * n),
      ∑ j : Fin M, w' j * q (ξ j) = ∑ j : Fin M, w j * q (ξ j))
    (π : Fin N → C(K, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K n)
    (hL2 : ∀ k l : Fin N, ∫ x : K, π k x * π l x ∂μ = if k = l then 1 else 0) :
    let S : Finset (Fin M) := Finset.univ.filter fun j ↦ w' j ≠ 0
    let e : Fin S.card ≃ S := S.equivFin.symm
    let ξc : Fin S.card → K := fun r ↦ ξ (e r).1
    let wc : Fin S.card → ℝ := fun r ↦ w' (e r).1
    (∀ q ∈ polyRestrictionSubmodule K (2 * n),
        ∫ x : K, q x ∂μ = ∑ r : Fin S.card, wc r * q (ξc r)) ∧
      weightedLeastSquaresCLM K ξ w' π = hyperinterpolationCLM K ξc wc π ∧
      (∀ f ∈ polyRestrictionSubmodule K n,
        weightedLeastSquaresCLM K ξ w' π f = fourierProjectionCLM K μ π f) ∧
      lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w' π) (X (m * n)) ≤
        ‖weightedLeastSquaresCLM K ξ w' π‖ ∧
      ‖weightedLeastSquaresCLM K ξ w' π‖ ≤ c ^ (1 / (m : ℝ)) *
        lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w' π) (X (m * n)) := by
  classical
  intro S e ξc wc
  have hsup := compressedWeightedLeastSquares_eq_support K ξ w' hw' π
  have hquad_c : ∀ q ∈ polyRestrictionSubmodule K (2 * n),
      ∫ x : K, q x ∂μ = ∑ r : Fin S.card, wc r * q (ξc r) := fun q hq ↦ by
    rw [hquad q hq, ← hmom q hq]; simp only [ξc, wc]
    rw [sum_filter_support_eq w' (fun j ↦ w' j * q (ξ j))]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> simp [h]
  have hhyp := hyperinterpolation_eq_weightedLeastSquares K μ ξc wc hsup.1 hquad_c π hπ_span
  have hbounds := hyperinterpolation_bounds_general K X hX hm hn μ ξc wc hsup.1 hquad_c π
    hπ_span hL2
  have hop_eq := hsup.2.2.1.symm.trans hhyp.2.1.symm
  have hmesh_eq : lebesgueMeshNorm K (weightedLeastSquaresWeights K ξc wc π) (X (m * n)) =
      lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w' π) (X (m * n)) := by
    rw [lebesgueMeshNorm_def, lebesgueMeshNorm_def, hsup.2.2.2.1]
  refine ⟨hquad_c, hop_eq, fun f hf ↦ ?_, ?_, ?_⟩
  · rw [hop_eq]; exact ((hhyp.2.2 hL2).2.1 f hf).1
  · rw [hop_eq, ← hmesh_eq]; exact hbounds.2.1
  · rw [hop_eq, ← hmesh_eq]; exact hbounds.2.2

private lemma exists_sparse_nonneg_solution {M D : ℕ} (A : Matrix (Fin D) (Fin M) ℝ)
    (u : Fin M → ℝ) (hu : ∀ j, 0 ≤ u j) :
    ∃ w : Fin M → ℝ, (∀ j, 0 ≤ w j) ∧ A *ᵥ w = A *ᵥ u ∧
      (Finset.univ.filter fun j : Fin M ↦ w j ≠ 0).card ≤ D := by
  classical
  have hP : ∀ k : ℕ, ∀ w : Fin M → ℝ, (∀ j, 0 ≤ w j) → A *ᵥ w = A *ᵥ u →
      (Finset.univ.filter fun j : Fin M ↦ w j ≠ 0).card = k →
      ∃ w' : Fin M → ℝ, (∀ j, 0 ≤ w' j) ∧ A *ᵥ w' = A *ᵥ u ∧
        (Finset.univ.filter fun j : Fin M ↦ w' j ≠ 0).card ≤ D := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hw_nn hw_eq hcard
      by_cases hkD : k ≤ D
      · exact ⟨w, hw_nn, hw_eq, hcard ▸ hkD⟩
      · have hDk : D < k := Nat.lt_of_not_ge hkD
        let S : Finset (Fin M) := Finset.univ.filter fun j ↦ w j ≠ 0
        have hScard : Fintype.card S = k := (Fintype.card_coe S).trans hcard
        let col : S → (Fin D → ℝ) := fun j r ↦ A r j.1
        have hnot_lin : ¬ LinearIndependent ℝ col := fun hlin ↦ by
          have hle := hlin.fintype_card_le_finrank
          rw [Module.finrank_fin_fun, hScard] at hle; omega
        rw [Fintype.linearIndependent_iff] at hnot_lin; push Not at hnot_lin
        obtain ⟨c₀, hc₀_sum, j₀, hc₀_ne⟩ := hnot_lin
        obtain ⟨c, hc_sum, j₁, hc_pos⟩ :
            ∃ c : S → ℝ, ∑ j : S, c j • col j = 0 ∧ ∃ j₁ : S, 0 < c j₁ := by
          rcases lt_or_gt_of_ne hc₀_ne with hneg | hpos
          · refine ⟨-c₀, ?_, j₀, neg_pos.mpr hneg⟩
            simpa [neg_smul, Finset.sum_neg_distrib] using congrArg Neg.neg hc₀_sum
          · exact ⟨c₀, hc₀_sum, j₀, hpos⟩
        let posIdx : Finset S := Finset.univ.filter fun j ↦ 0 < c j
        obtain ⟨jMin, hjMin_mem, hjMin_min⟩ := Finset.exists_min_image posIdx
          (fun j : S ↦ w j.1 / c j) ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hc_pos⟩⟩
        have hcMin_pos : 0 < c jMin := (Finset.mem_filter.mp hjMin_mem).2
        have hwMin_pos : 0 < w jMin.1 :=
          lt_of_le_of_ne (hw_nn _) (Finset.mem_filter.mp jMin.2).2.symm
        let α : ℝ := w jMin.1 / c jMin
        have hα_pos : 0 < α := div_pos hwMin_pos hcMin_pos
        let cExt : Fin M → ℝ := fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0
        let w₁ : Fin M → ℝ := fun j ↦ w j - α * cExt j
        have hw₁_nn : ∀ j : Fin M, 0 ≤ w₁ j := fun j ↦ by
          dsimp only [w₁, cExt]; split_ifs with hj
          · by_cases hcpos : 0 < c ⟨j, hj⟩
            · have hle := hjMin_min ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcpos⟩)
              linarith [(le_div_iff₀ hcpos).mp hle]
            · linarith [hw_nn j, mul_nonpos_of_nonneg_of_nonpos hα_pos.le (le_of_not_gt hcpos)]
          · simpa using hw_nn j
        have hcExt_eq : A *ᵥ cExt = 0 := by
          ext r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          have hsum_r := congr_fun hc_sum r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col] at hsum_r
          have hsplit : ∑ j : Fin M, A r j * cExt j = ∑ j ∈ S, A r j * cExt j := by
            symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjS ↦ by
              simp [cExt, hjS]
          rw [hsplit, ← Finset.sum_coe_sort S (fun j ↦ A r j * cExt j)]
          calc ∑ j : S, A r j.1 * cExt j.1
              = ∑ j : S, c j * A r j.1 :=
                  Finset.sum_congr rfl fun j _ ↦ by simp [cExt, j.2, mul_comm]
            _ = 0 := hsum_r
        have hw₁_eq : A *ᵥ w₁ = A *ᵥ u := by
          have hw₁_vec : w₁ = w - α • cExt := by ext j; simp [w₁]
          rw [hw₁_vec, Matrix.mulVec_sub, Matrix.mulVec_smul, hcExt_eq, smul_zero, sub_zero, hw_eq]
        let S₁ : Finset (Fin M) := Finset.univ.filter fun j ↦ w₁ j ≠ 0
        have hS₁_sub : S₁ ⊆ S := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hw0 ↦
          (Finset.mem_filter.mp hj).2 (by simp [w₁, cExt,
            show j ∉ S from fun hmem ↦ (Finset.mem_filter.mp hmem).2 hw0, hw0])⟩
        have hjMin_not_mem : jMin.1 ∉ S₁ := fun h ↦ (Finset.mem_filter.mp h).2 <| by
          dsimp only [w₁, cExt]; split_ifs with hmem
          · dsimp only [α]; rw [div_mul_cancel₀ _ hcMin_pos.ne', sub_self]
          · exact absurd jMin.2 hmem
        exact ih S₁.card (by rw [← hcard]; exact
          Finset.card_lt_card ⟨hS₁_sub, fun hsub ↦ hjMin_not_mem (hsub jMin.2)⟩)
          w₁ hw₁_nn hw₁_eq rfl
  exact hP _ u hu rfl rfl

/-- Carathéodory discrete measure compression: given nodes `ξ : Fin M → K`, nonnegative weights
`u : Fin M → ℝ`, and a spanning family `q : Fin N₂ → MvPolynomial (Fin d) ℝ` of
`polyRestrictionSubmodule K (2 * n)`, there exists a sparse nonnegative weight vector `w` matching
all degree-`≤ 2 * n` moments with at most `N₂` nonzero components (and at least `N` nonzero
components if `polyRestrictionSubmodule K n` admits an `ℓ^2`-orthonormal basis of size `N`). -/
theorem exists_compressed_weights_of_momentMatching {d M N N₂ n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (u : Fin M → ℝ) (hu : ∀ j, 0 ≤ u j)
    (q : Fin N₂ → MvPolynomial (Fin d) ℝ)
    (hq_span : Submodule.span ℝ (Set.range fun r ↦ evalOnSet K (q r)) =
      polyRestrictionSubmodule K (2 * n)) :
    ∃ w : Fin M → ℝ, (∀ j, 0 ≤ w j) ∧
      (vandermondeMatrix (fun j ↦ (ξ j).1) q)ᵀ *ᵥ w =
        (vandermondeMatrix (fun j ↦ (ξ j).1) q)ᵀ *ᵥ u ∧
      (∀ f ∈ polyRestrictionSubmodule K (2 * n),
        ∑ j : Fin M, w j * f (ξ j) = ∑ j : Fin M, u j * f (ξ j)) ∧
      (Finset.univ.filter fun j : Fin M ↦ w j ≠ 0).card ≤ N₂ ∧
      (∀ π : Fin N → C(K, ℝ),
        (∀ k, π k ∈ polyRestrictionSubmodule K n) →
        (∀ k l : Fin N, discreteWeightedInner ξ u (π k) (π l) = if k = l then 1 else 0) →
        N ≤ (Finset.univ.filter fun j : Fin M ↦ w j ≠ 0).card) := by
  classical
  obtain ⟨w, hw_nn, hw_mat, hw_card⟩ :=
    exists_sparse_nonneg_solution (vandermondeMatrix (fun j ↦ (ξ j).1) q)ᵀ u hu
  have hmom := (momentMatching_iff_vandermonde_transpose K ξ u w q hq_span).mp hw_mat
  refine ⟨w, hw_nn, hw_mat, hmom, hw_card, fun π hπ_mem hπ_orth ↦ ?_⟩
  let S : Finset (Fin M) := Finset.univ.filter fun j ↦ w j ≠ 0
  let ξc : Fin S.card → K := fun r ↦ ξ (S.equivFin.symm r).1
  let wc : Fin S.card → ℝ := fun r ↦ w (S.equivFin.symm r).1
  have hπ_orth_w := discreteWeightedOrthonormal_of_momentMatching K ξ u w hmom π hπ_mem hπ_orth
  exact card_le_of_discreteWeightedOrthonormal ξc wc π fun k l ↦ by
    rw [discreteWeightedInner_support_eq ξ w (π k) (π l), hπ_orth_w k l]

end MeasureCompression

/-! ### 6. Non-Vacuity Witnesses on the Unit Cube -/

section Witnesses

private lemma eval_mvPoly_deg_le_one_gen {d : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (fun r ↦ x r) p =
      p.coeff 0 + ∑ i : Fin d, p.coeff (Finsupp.single i 1) * x i := by
  classical
  have hsub : p.support ⊆ insert 0 (Finset.univ.image fun i : Fin d ↦ Finsupp.single i 1) := by
    intro s hs
    have hdeg : ∑ i : Fin d, s i ≤ 1 := by
      have hle := (le_totalDegree hs).trans hp
      rwa [Finsupp.sum_fintype s _ (fun _ ↦ rfl)] at hle
    by_cases hs0 : s = 0
    · simp [hs0]
    · obtain ⟨i, hi_pos⟩ : ∃ i : Fin d, 0 < s i := by
        by_contra! h; exact hs0 (Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (h i))
      have hi1 : s i = 1 := le_antisymm
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hdeg) hi_pos
      have hj0 : ∀ j ≠ i, s j = 0 := fun j hji ↦ by
        have hsum2 : s i + s j ≤ ∑ k : Fin d, s k := Finset.add_le_sum
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hji.symm
        omega
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      exact Finsupp.ext fun j ↦ by
        rcases eq_or_ne j i with rfl | hji
        · simp [hi1]
        · simp [hji, hj0 j hji]
  rw [p.as_sum, map_sum, Finset.sum_subset hsub
    (fun s _ hns ↦ by simp [notMem_support_iff.mp hns]), Finset.sum_insert (by simp),
    Finset.sum_image (fun i _ j _ h ↦ (Finsupp.single_left_inj Nat.one_ne_zero).mp h)]
  simp [eval_monomial, Finsupp.prod_fintype, Finsupp.single_apply]

/-- Non-degenerate 2D witness instantiating the general-mesh Lebesgue constant bounds and the
matrix Lebesgue infinity-norm identity on `unitCube 2` with `chebyshevLobattoMesh2D`. -/
theorem exists_generalMesh_cube2_witness :
    ∃ (ξ : Fin 4 → unitCube 2) (w : Fin 4 → ℝ) (p : Fin 3 → MvPolynomial (Fin 2) ℝ)
      (Q : Matrix (Fin 4) (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
      (x : Fin 25 → unitCube 2),
      (∀ j, 0 < w j) ∧
      Submodule.span ℝ (Set.range fun r ↦ evalOnSet (unitCube 2) (p r)) =
        polyRestrictionSubmodule (unitCube 2) 1 ∧
      Matrix.diagonal (fun j ↦ Real.sqrt (w j)) * vandermondeMatrix (fun i ↦ (ξ i).1) p = Q * R ∧
      Qᵀ * Q = 1 ∧ IsUnit R.det ∧
      Finset.univ.image (fun i ↦ (x i).1) = chebyshevLobattoMesh2D (2 * 1) ∧
      let π := weightedOrthonormalVandermonde (unitCube 2) p R
      let A := vandermondeMatrix (fun i ↦ (x i).1) p * R⁻¹ * Qᵀ *
        Matrix.diagonal (fun j ↦ Real.sqrt (w j))
      lebesgueMeshNorm (unitCube 2) (weightedLeastSquaresWeights (unitCube 2) ξ w π)
        (chebyshevLobattoMesh2D (2 * 1)) = matrixInftyNorm A ∧
      matrixInftyNorm A ≤ ‖weightedLeastSquaresCLM (unitCube 2) ξ w π‖ ∧
      ‖weightedLeastSquaresCLM (unitCube 2) ξ w π‖ ≤
        ((4 / (4 - Real.pi)) ^ 2) ^ (1 / (2 : ℝ)) * matrixInftyNorm A := by
  classical
  let K := unitCube 2
  let ξ : Fin 4 → K :=
    ![⟨vec2 (-1) (-1), fun i ↦ by fin_cases i <;> simp⟩,
      ⟨vec2 1 (-1), fun i ↦ by fin_cases i <;> simp⟩,
      ⟨vec2 (-1) 1, fun i ↦ by fin_cases i <;> simp⟩,
      ⟨vec2 1 1, fun i ↦ by fin_cases i <;> simp⟩]
  let w : Fin 4 → ℝ := fun _ ↦ 1 / 4
  let p : Fin 3 → MvPolynomial (Fin 2) ℝ := ![1, X 0, X 1]
  let Q : Matrix (Fin 4) (Fin 3) ℝ :=
    ![![1 / 2, -1 / 2, -1 / 2], ![1 / 2, 1 / 2, -1 / 2],
      ![1 / 2, -1 / 2, 1 / 2], ![1 / 2, 1 / 2, 1 / 2]]
  let R : Matrix (Fin 3) (Fin 3) ℝ := 1
  let xPt : Fin 5 → Fin 5 → K := fun j k ↦
    ⟨vec2 (Real.cos ((j : ℝ) * Real.pi / 4)) (Real.cos ((k : ℝ) * Real.pi / 4)),
      fun i ↦ by fin_cases i <;> exact Real.cos_mem_Icc _⟩
  let x : Fin 25 → K := fun r ↦
    let jk := (finProdFinEquiv (m := 5) (n := 5)).symm r
    xPt jk.1 jk.2
  have hw_pos : ∀ j : Fin 4, 0 < w j := fun _ ↦ by norm_num
  have hp_span : Submodule.span ℝ (Set.range fun r ↦ evalOnSet K (p r)) =
      polyRestrictionSubmodule K 1 := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
    · rintro _ ⟨k, rfl⟩
      fin_cases k <;> exact mem_polyRestrictionSubmodule_iff.mpr ⟨p _, by simp [p], rfl⟩
    · obtain ⟨q, hq_deg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hf
      have hq_eq : evalOnSet K q = q.coeff 0 • evalOnSet K (p 0) +
          q.coeff (Finsupp.single 0 1) • evalOnSet K (p 1) +
          q.coeff (Finsupp.single 1 1) • evalOnSet K (p 2) := by
        ext y
        simp only [evalOnSet_apply, ContinuousMap.coe_add, ContinuousMap.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, map_one, ContinuousMap.one_apply, eval_X]
        rw [eval_mvPoly_deg_le_one_gen hq_deg y.1, Fin.sum_univ_two]; ring
      rw [hq_eq]; exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
  have hw_sqrt : (fun j : Fin 4 ↦ Real.sqrt (w j)) = fun _ ↦ (1 / 2 : ℝ) := funext fun _ ↦ by
    dsimp only [w]; rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hQR : Matrix.diagonal (fun j ↦ Real.sqrt (w j)) *
      vandermondeMatrix (fun i ↦ (ξ i).1) p = Q * R := by
    dsimp only [R]; rw [hw_sqrt, Matrix.mul_one]
    ext i j; rw [Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [vandermondeMatrix_apply, ξ, p, Q] <;> norm_num
  have hQ : Qᵀ * Q = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [Q] <;> norm_num
  have hR : IsUnit R.det := by simp [R]
  have hx_img : Finset.univ.image (fun i ↦ (x i).1) = chebyshevLobattoMesh2D (2 * 1) := by
    rw [chebyshevLobattoMesh2D_def, show 2 * (2 * 1) + 1 = 5 by norm_num,
      show (2 * ((2 * 1 : ℕ) : ℝ)) = 4 by norm_num]
    ext y; rw [Finset.mem_image, Finset.mem_image]; constructor
    · rintro ⟨r, -, rfl⟩
      let jk := (finProdFinEquiv (m := 5) (n := 5)).symm r
      exact ⟨(jk.1, jk.2), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr jk.1.isLt, Finset.mem_range.mpr jk.2.isLt⟩,
        by simp only [x, xPt, jk]⟩
    · rintro ⟨⟨j, k⟩, hjk, rfl⟩
      rcases Finset.mem_product.mp hjk with ⟨hj, hk⟩; rw [Finset.mem_range] at hj hk
      exact ⟨finProdFinEquiv (m := 5) (n := 5) (⟨j, hj⟩, ⟨k, hk⟩), Finset.mem_univ _,
        by simp only [x, xPt, Equiv.symm_apply_apply]⟩
  have hmat := lebesgueMeshNorm_weightedLeastSquares_eq_matrix_infty K ξ w
    (fun j ↦ (hw_pos j).le) p Q R hQR hR x
  rw [hx_img] at hmat
  have hbounds := weightedLeastSquares_bounds_general_of_qr K chebyshevLobattoMesh2D
    isAdmissiblePolyMesh_unitCube2 (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) ξ w hw_pos p hp_span
    Q R hQR hQ hR x hx_img
  exact ⟨ξ, w, p, Q, R, x, hw_pos, hp_span, hQR, hQ, hR, hx_img, hmat, hbounds.2.1, hbounds.2.2⟩

/-- Non-degenerate 1D discrete measure compression witness at degree `n = 1` (`2n = 2`):
`M = 4` equally weighted nodes `{-1, -1/2, 1/2, 1}` compress to `3` active nodes with weights
`(1/2, 2, 0, 3/2)` matching degree-`≤ 2` moments, preserving `ℓ^2`-orthonormality and polynomial
reproduction on `ℙ_1`, while having distinct Lebesgue functions (`13/10` vs `23/20` at `x = 1`)
and distinct operators on `C([-1, 1], ℝ)`. -/
theorem exists_compressed_leastSquares_witness :
    ∃ (ξ : Fin 4 → unitCube 1) (w w' : Fin 4 → ℝ) (π : Fin 2 → C(unitCube 1, ℝ)),
      (∀ j, 0 < w j) ∧ (∀ j, 0 ≤ w' j) ∧
      (Finset.univ.filter fun j : Fin 4 ↦ w' j ≠ 0).card = 3 ∧
      (∀ q ∈ polyRestrictionSubmodule (unitCube 1) 2,
        ∑ j : Fin 4, w' j * q (ξ j) = ∑ j : Fin 4, w j * q (ξ j)) ∧
      Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitCube 1) 1 ∧
      (∀ k l : Fin 2, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) ∧
      (∀ k l : Fin 2, discreteWeightedInner ξ w' (π k) (π l) = if k = l then 1 else 0) ∧
      (∀ f ∈ polyRestrictionSubmodule (unitCube 1) 1,
        weightedLeastSquaresCLM (unitCube 1) ξ w' π f = f) ∧
      lebesgueFunction (unitCube 1) (weightedLeastSquaresWeights (unitCube 1) ξ w π) ≠
        lebesgueFunction (unitCube 1) (weightedLeastSquaresWeights (unitCube 1) ξ w' π) ∧
      weightedLeastSquaresCLM (unitCube 1) ξ w π ≠
        weightedLeastSquaresCLM (unitCube 1) ξ w' π := by
  let K := unitCube 1
  let pt : ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 → K :=
    fun t ht ↦ ⟨WithLp.toLp 2 ![t], fun i ↦ by fin_cases i; exact ht⟩
  let ξ : Fin 4 → K :=
    ![pt (-1) ⟨by norm_num, by norm_num⟩, pt (-1 / 2) ⟨by norm_num, by norm_num⟩,
      pt (1 / 2) ⟨by norm_num, by norm_num⟩, pt 1 ⟨by norm_num, by norm_num⟩]
  let w : Fin 4 → ℝ := ![1, 1, 1, 1]
  let w' : Fin 4 → ℝ := ![1 / 2, 2, 0, 3 / 2]
  let π : Fin 2 → C(K, ℝ) :=
    ![evalOnSet K (C (1 / 2)), evalOnSet K (C (Real.sqrt (2 / 5)) * X 0)]
  have hπ0 : ∀ x : K, π 0 x = 1 / 2 := fun x ↦ by simp [π]
  have hπ1 : ∀ x : K, π 1 x = Real.sqrt (2 / 5) * x.1 0 := fun x ↦ by simp [π]
  have hw_pos : ∀ j : Fin 4, 0 < w j := fun j ↦ by fin_cases j <;> simp [w]
  have hw'_nn : ∀ j : Fin 4, 0 ≤ w' j := fun j ↦ by fin_cases j <;> norm_num [w']
  have hcard : (Finset.univ.filter fun j : Fin 4 ↦ w' j ≠ 0).card = 3 := by
    have hset : (Finset.univ.filter fun j : Fin 4 ↦ w' j ≠ 0) = {0, 1, 3} := by
      ext j; fin_cases j <;> norm_num [w']
    rw [hset]; decide
  have hmom : ∀ q ∈ polyRestrictionSubmodule K 2,
      ∑ j : Fin 4, w' j * q (ξ j) = ∑ j : Fin 4, w j * q (ξ j) := by
    intro q hq; obtain ⟨P, hP_deg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hq
    classical
    have hsub : P.support ⊆ {0, Finsupp.single 0 1, Finsupp.single 0 2} := by
      intro s hs
      have hs_deg : s 0 ≤ 2 := by
        have hle := (le_totalDegree hs).trans hP_deg
        rwa [Finsupp.sum_fintype s _ (fun _ ↦ rfl), Fin.sum_univ_one] at hle
      have hcases : s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with h0 | h1 | h2 <;> [left; (right; left); (right; right)] <;>
        exact Finsupp.ext fun i ↦ by fin_cases i; simp [*]
    have hPeval : ∀ t : ℝ, MvPolynomial.eval (fun _ : Fin 1 ↦ t) P =
        P.coeff 0 + P.coeff (Finsupp.single 0 1) * t +
          P.coeff (Finsupp.single 0 2) * t ^ 2 := fun t ↦ by
      rw [P.as_sum, map_sum, Finset.sum_subset hsub
        (fun s _ hns ↦ by simp [notMem_support_iff.mp hns])]
      have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 :=
        fun h ↦ by simpa using DFunLike.congr_fun h 0
      have h02 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 :=
        fun h ↦ by simpa using DFunLike.congr_fun h 0
      have h12 : (Finsupp.single 0 1 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 :=
        fun h ↦ by simpa using DFunLike.congr_fun h 0
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp [eval_monomial, Finsupp.prod_fintype, Finsupp.single_apply]; ring
    have hξx : ∀ j : Fin 4, evalOnSet K P (ξ j) =
        P.coeff 0 + P.coeff (Finsupp.single 0 1) * (ξ j).1 0 +
          P.coeff (Finsupp.single 0 2) * ((ξ j).1 0) ^ 2 := fun j ↦ by
      have hfun : (fun r : Fin 1 ↦ (ξ j).1 r) = fun _ ↦ (ξ j).1 0 := by
        ext r; fin_cases r; rfl
      rw [evalOnSet_apply, hfun, hPeval]
    simp_rw [hξx, Fin.sum_univ_four]
    simp only [ξ, w, w', pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K 1 := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
    · rintro _ ⟨k, rfl⟩; fin_cases k
      · exact mem_polyRestrictionSubmodule_iff.mpr ⟨C (1 / 2), by simp, rfl⟩
      · exact mem_polyRestrictionSubmodule_iff.mpr
          ⟨C (Real.sqrt (2 / 5)) * X 0, (totalDegree_mul _ _).trans (by simp), rfl⟩
    · obtain ⟨q, hq_deg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hf
      have hsq : Real.sqrt (2 / 5) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hq_eq : evalOnSet K q = (2 * q.coeff 0) • π 0 +
          (q.coeff (Finsupp.single 0 1) / Real.sqrt (2 / 5)) • π 1 := by
        ext x
        simp only [evalOnSet_apply, ContinuousMap.coe_add, ContinuousMap.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hπ0, hπ1]
        rw [eval_mvPoly_deg_le_one_gen hq_deg x.1, Fin.sum_univ_one]
        field_simp [hsq]
      rw [hq_eq]; exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))
  have hsq2 : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have hπ_orth : ∀ k l : Fin 2,
      discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0 := by
    intro k l; fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, discreteWeightedInner_apply,
        Fin.sum_univ_four, hπ0, hπ1, ξ, w, pt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte] <;>
      first | (norm_num; done) | (ring; done) | (ring_nf; rw [hsq2]; norm_num)
  have hproj := compressedWeightedLeastSquares_proj_eq K ξ w w' hmom π hπ_span hπ_orth
  let x1 : K := pt 1 ⟨by norm_num, by norm_num⟩
  have hker : ∀ j : Fin 4,
      reproducingKernel π x1 (ξ j) = 1 / 4 + 2 / 5 * (ξ j).1 0 := fun j ↦ by
    rw [reproducingKernel_apply, Fin.sum_univ_two, hπ0, hπ0, hπ1, hπ1]
    simp only [x1, pt, Matrix.cons_val_zero]; ring_nf; rw [hsq2]; ring
  have hleb_ne : lebesgueFunction K (weightedLeastSquaresWeights K ξ w π) ≠
      lebesgueFunction K (weightedLeastSquaresWeights K ξ w' π) := by
    intro heq; have hx := DFunLike.congr_fun heq x1
    simp only [lebesgueFunction_apply, weightedLeastSquaresWeights_apply, hker, Fin.sum_univ_four,
      ξ, w, w', pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx
    norm_num at hx
  have hop_ne : weightedLeastSquaresCLM K ξ w π ≠ weightedLeastSquaresCLM K ξ w' π := by
    intro heq
    let fTest : C(K, ℝ) := ⟨fun y ↦ y.1 0 ^ 3, by fun_prop⟩
    have hf := DFunLike.congr_fun (congr_fun (congrArg DFunLike.coe heq) fTest) x1
    simp only [weightedLeastSquaresCLM_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      hπ0, hπ1, x1, ξ, w, w', pt, fTest, ContinuousMap.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hf
    ring_nf at hf; rw [hsq2] at hf; norm_num at hf
  exact ⟨ξ, w, w', π, hw_pos, hw'_nn, hcard, hmom, hπ_span, hπ_orth, hproj.1,
    fun f hf ↦ (hproj.2.2 f hf).1, hleb_ne, hop_ne⟩

end Witnesses

end Papers.arxiv_2311_18656

end
