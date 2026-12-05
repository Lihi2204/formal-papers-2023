module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application of MUSIC-type
   imaging for anomaly detection without background information", arXiv:2307.05331 (v1),
   https://arxiv.org/abs/2307.05331v1, DOI: https://doi.org/10.1016/j.camwa.2024.08.015. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05331.Defs
public import Papers.arxiv_2307_05331.Scattering
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Section 3 Structure Theorem, Far-Field Convergence, Peak Shift, and Source Discrepancies

Formalizes Theorem 3.1 and its
consequences (`MUSIC.tex:226-376`, `arXiv:2307.05331v1`) under
standard Lean axioms.

## Main declarations

- Polar decomposition & Jacobi–Anger series: `exists_polar_planeVec`, `hasSum_jacobiAnger_cos`,
  `summable_jacobiAnger_cos_nonzero`, `cexp_I_mul_cos_eq_besselJ_zero_add_tsum`,
  `sum_cexp_sub_eq_besselSeries`, `inner_unitPhaseVector_asympTestVector`.
- Exact imaging identities: `norm_besselSeries_le_one`,
  `norm_svdNoiseProjector_asympTestVector`, `imagingFunctionSVD_eq_besselImagingExprSVD`,
  `imagingFunction_leftSingularVector_eq_besselImagingExprSVD`,
  `norm_gramNoiseOperator_asympTestVector`, `imagingFunctionGram_eq_besselImagingExprGram`,
  `imagingFunctionGram_eq_besselImagingExprGram_exists`,
  `imagingFunctionGram_eq_mul_imagingFunctionSVD`.
- Far-field `O(R⁻¹)` convergence: `exists_norm_svdNoiseProjector_unitTestVector_sub_le`,
  `exists_norm_gramNoiseOperator_unitTestVector_sub_le`,
  `exists_imagingFunctionSVD_unitTestVector_sub_le`,
  `exists_imagingFunctionGram_unitTestVector_sub_le`,
  `exists_norm_bornGram_unitTestVector_sub_le`,
  `exists_imagingFunction_bornGram_unitTestVector_sub_le`.
- Shifted peak blow-up: `besselJ_zero_zero`, `besselJ_int_zero_of_ne`,
  `besselSeriesRemainder_zero`, `svdNoiseProjector_asympTestVector_at_shiftedPeak`,
  `gramNoiseOperator_asympTestVector_at_shiftedPeak`, `circularAngles`,
  `circularAngles_unitDir_injective`, `span_unitDir_sub_eq_top`,
  `tendsto_imagingFunctionSVD_atTop`, `tendsto_imagingFunctionGram_atTop`,
  `tendsto_imagingFunctionGram_circular_atTop`, `shiftedPeakLocation_eq_zero_iff`.
- Source discrepancy witnesses: `gramNoiseOperator_ne_svdNoiseProjector`,
  `imagingFunctionSVD_ne_besselImagingExprGram`, `svd_vs_gram_counterexample_N3`,
  `abs_one_sub_inv_sq_sq_ne_gramFactor`, `asympTestVector_mem_range_phaseScatteringMatrix`.

## Source correspondence

- `MUSIC.tex`: Section 2 (, L240) and Section 3
  (, Theorem , equations –
  , L255–376), plus circular array angles (, L379).

## Formalization Notes

See `README.md#formalization-notes`:
- `gramNoiseOperator_ne_svdNoiseProjector`, `imagingFunctionSVD_ne_besselImagingExprGram`, and
  `svd_vs_gram_counterexample_N3` document the distinction between `I - U_1 U_1^*` (`L234`) and
  `I - |τ_1|^{-2} K K^*` (`L307`) in  (`L257-259`).
- `abs_one_sub_inv_sq_sq_ne_gramFactor` records `|1 - C|^2 ≠ (N^2 - 2N)/(N^2 - 2N + 1)` (`L369`).
- `asympTestVector_mem_range_phaseScatteringMatrix` records full rank of `M` (`L240`).
-/

public section

namespace Papers.arxiv_2307_05331

open Complex Real Filter Matrix
open scoped BigOperators Topology

/-! ### 1. Polar decomposition of `PlaneVec` -/

/-- Every vector `v : PlaneVec` admits a polar angle `φ : ℝ` with `v = ‖v‖ • unitDir φ`. -/
theorem exists_polar_planeVec (v : PlaneVec) : ∃ φ : ℝ, v = ‖v‖ • unitDir φ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  · let z : ℂ := ⟨v 0, v 1⟩
    have hz : z ≠ 0 := fun h ↦ hv <| by
      ext i; fin_cases i <;> [exact congrArg Complex.re h; exact congrArg Complex.im h]
    have hzn : ‖z‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg v)).mp <| by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [z, sq]
    refine ⟨z.arg, ?_⟩; ext i; fin_cases i <;> simp [z, unitDir_zero, unitDir_one,
      Complex.cos_arg hz, Complex.sin_arg, hzn, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hv)]

/-! ### 2. Jacobi–Anger cosine identity -/

/-- Cosine-form Jacobi–Anger series: `∑_{q ∈ ℤ} i^q J_q(x) e^{i q θ} = e^{i x cos θ}`. -/
theorem hasSum_jacobiAnger_cos (x : ℂ) (θ : ℝ) :
    HasSum (fun q : ℤ ↦ I ^ q * Complex.besselJ q x * Complex.exp (I * (q : ℂ) * (θ : ℂ)))
      (Complex.exp (I * x * (Real.cos θ : ℂ))) := by
  have h := Complex.hasSum_jacobiAnger x (θ + Real.pi / 2)
  rw [Real.sin_add_pi_div_two] at h; refine h.congr_fun fun q ↦ ?_
  rw [show I * (q : ℂ) * ((θ + Real.pi / 2 : ℝ) : ℂ) =
      (q : ℂ) * ((Real.pi / 2 : ℂ) * I) + I * (q : ℂ) * (θ : ℂ) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]; ring

/-- Summability of the nonzero-order terms in the cosine Jacobi–Anger series. -/
theorem summable_jacobiAnger_cos_nonzero (x : ℂ) (θ : ℝ) :
    Summable (fun q : {q : ℤ // q ≠ 0} ↦
      I ^ q.1 * Complex.besselJ q.1 x * Complex.exp (I * (q.1 : ℂ) * (θ : ℂ))) :=
  (hasSum_jacobiAnger_cos x θ).summable.comp_injective Subtype.coe_injective

/-- Splitting the cosine Jacobi–Anger series into order `0` and `{q : ℤ // q ≠ 0}`. -/
theorem cexp_I_mul_cos_eq_besselJ_zero_add_tsum (x : ℂ) (θ : ℝ) :
    Complex.exp (I * x * (Real.cos θ : ℂ)) =
      Complex.besselJ 0 x + ∑' q : {q : ℤ // q ≠ 0},
        I ^ q.1 * Complex.besselJ q.1 x * Complex.exp (I * (q.1 : ℂ) * (θ : ℂ)) := by
  let f : ℤ → ℂ := fun q ↦ I ^ q * Complex.besselJ q x * Complex.exp (I * (q : ℂ) * (θ : ℂ))
  have hnz : HasSum (fun q : ℤ ↦ if q = 0 then 0 else f q) (∑' q : {q : ℤ // q ≠ 0}, f q.1) :=
    (Subtype.coe_injective.hasSum_iff fun q hq ↦ by
      simp [show q = 0 from by_contra fun h ↦ hq ⟨⟨q, h⟩, rfl⟩]).mp
      ((summable_jacobiAnger_cos_nonzero x θ).hasSum.congr_fun fun q ↦ by simp [f, q.2])
  simpa [f] using (hasSum_jacobiAnger_cos x θ).unique (((hasSum_ite_eq (0 : ℤ) (f 0)).add
    hnz).congr_fun fun q ↦ by by_cases hq : q = 0 <;> simp [hq, f])

/-! ### 3. Bessel-series array sum -/

/-- Exact Bessel-series evaluation of
`∑_n e^{i ⟨θ_n, k_a r - k_b r_star⟩}`. -/
theorem sum_cexp_sub_eq_besselSeries {N : ℕ} (k_b k_a : ℝ) (θ : Fin N → ℝ)
    (r_star r : PlaneVec) {ρ φ : ℝ} (hpol : k_a • r - k_b • r_star = ρ • unitDir φ) :
    ∑ n : Fin N, Complex.exp (I * (inner ℝ (unitDir (θ n)) (k_a • r - k_b • r_star) : ℂ)) =
      (N : ℂ) * (Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hterm : ∀ n : Fin N,
        Complex.exp (I * (inner ℝ (unitDir (θ n)) (k_a • r - k_b • r_star) : ℂ)) =
          Complex.besselJ 0 (ρ : ℂ) + ∑' q : {q : ℤ // q ≠ 0}, I ^ q.1 *
            Complex.besselJ q.1 (ρ : ℂ) * Complex.exp (I * (q.1 : ℂ) * ((θ n - φ : ℝ) : ℂ)) :=
      fun n ↦ by
        rw [hpol, real_inner_smul_right, inner_unitDir,
          show I * ((ρ * Real.cos (θ n - φ) : ℝ) : ℂ) =
            I * (ρ : ℂ) * (Real.cos (θ n - φ) : ℂ) by push_cast; ring]
        exact cexp_I_mul_cos_eq_besselJ_zero_add_tsum (ρ : ℂ) (θ n - φ)
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, besselSeriesRemainder_def, mul_add]
    congr 1; rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Exact inner product between the normalized signal phase vector and `asympTestVector`. -/
theorem inner_unitPhaseVector_asympTestVector {N : ℕ} (hN : 1 ≤ N) (k_b k_a : ℝ)
    (θ : Fin N → ℝ) (r_star r : PlaneVec) {ρ φ : ℝ}
    (hpol : k_a • r - k_b • r_star = ρ • unitDir φ) :
    inner ℂ (((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ)
        (fun n ↦ unitDir (θ n)) r_star) (asympTestVector (k_a : ℂ) (fun n ↦ unitDir (θ n)) r) =
      Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ := by
  have hsq : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hterm : ∀ n : Fin N, inner ℂ ((((Real.sqrt (N : ℝ) : ℂ))⁻¹ •
        signalPhaseVector (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star) n)
      (asympTestVector (k_a : ℂ) (fun n ↦ unitDir (θ n)) r n) = (N : ℂ)⁻¹ *
        Complex.exp (I * (inner ℝ (unitDir (θ n)) (k_a • r - k_b • r_star) : ℂ)) := fun n ↦ by
    simp only [RCLike.inner_apply, PiLp.smul_apply, smul_eq_mul, signalPhaseVector_apply,
      asympTestVector_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I]
    rw [mul_mul_mul_comm, ← mul_inv, hsq, ← Complex.exp_add, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right]; congr 2; push_cast; ring
  rw [PiLp.inner_apply]; simp_rw [hterm, ← Finset.mul_sum,
    sum_cexp_sub_eq_besselSeries k_b k_a θ r_star r hpol, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (N : ℂ) ≠ 0), one_mul]

/-! ### 4. Norm bounds and Theorem 3.1 exact identities -/

/-- The Bessel-series term `J₀(ρ) + E` has complex norm at most `1` when `1 ≤ N`. -/
theorem norm_besselSeries_le_one {N : ℕ} (hN : 1 ≤ N) (ρ φ : ℝ) (θ : Fin N → ℝ) :
    ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ≤ 1 := by
  have hpol : (1 : ℝ) • (ρ • unitDir φ) - (0 : ℝ) • (0 : PlaneVec) = ρ • unitDir φ := by simp
  rw [← inner_unitPhaseVector_asympTestVector hN 0 1 θ 0 (ρ • unitDir φ) hpol]
  exact (norm_inner_le_norm _ _).trans_eq
    (by rw [norm_unitPhaseVector hN, norm_asympTestVector hN, mul_one])

private lemma norm_svdNoiseProjector_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u₁ w : E} (hu : ‖u₁‖ = 1) :
    ‖w - (inner ℂ u₁ w) • u₁‖ ^ 2 = ‖w‖ ^ 2 - ‖inner ℂ u₁ w‖ ^ 2 := by
  let c : ℂ := inner ℂ u₁ w
  have hre : RCLike.re (inner ℂ w (c • u₁)) = ‖c‖ ^ 2 := by
    rw [inner_smul_right]; change (c * inner ℂ w u₁).re = ‖c‖ ^ 2
    rw [show inner ℂ w u₁ = star c by simp [c, inner_conj_symm], Complex.star_def,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [norm_sub_sq (𝕜 := ℂ) w (c • u₁), norm_smul, hu, mul_one]
  change ‖w‖ ^ 2 - 2 * RCLike.re (inner ℂ w (c • u₁)) + ‖c‖ ^ 2 = ‖w‖ ^ 2 - ‖c‖ ^ 2
  rw [hre]; ring

private lemma gramFactor_eq (N : ℕ) : (((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) - 1) ^ 2) =
    (((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1)) := by congr 1; ring

private lemma gramFactor_nonneg {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1) :=
  div_nonneg (by nlinarith [show (2 : ℝ) ≤ N by exact_mod_cast hN])
    (by nlinarith [show (2 : ℝ) ≤ N by exact_mod_cast hN])

private lemma gramFactor_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1) :=
  div_pos (by nlinarith [show (3 : ℝ) ≤ N by exact_mod_cast hN])
    (by nlinarith [show (3 : ℝ) ≤ N by exact_mod_cast hN])

/-- Norm of the rank-1 SVD noise projection of `asympTestVector`. -/
theorem norm_svdNoiseProjector_asympTestVector {N : ℕ} (hN : 1 ≤ N) (k_b k_a : ℝ)
    (θ : Fin N → ℝ) (r_star r : PlaneVec) {ρ φ : ℝ}
    (hpol : k_a • r - k_b • r_star = ρ • unitDir φ) :
    ‖svdNoiseProjector (((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ)
        (fun n ↦ unitDir (θ n)) r_star) (asympTestVector (k_a : ℂ) (fun n ↦ unitDir (θ n)) r)‖ =
      Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2) := by
  rw [svdNoiseProjector_def, ← Real.sqrt_sq (norm_nonneg _),
    norm_svdNoiseProjector_sq (norm_unitPhaseVector hN k_b _ r_star), norm_asympTestVector hN,
    one_pow, inner_unitPhaseVector_asympTestVector hN k_b k_a θ r_star r hpol]

/-- Exact Bessel-series identity for the rank-1 SVD imaging function. -/
theorem imagingFunctionSVD_eq_besselImagingExprSVD {N : ℕ} (hN : 1 ≤ N) (k_b k_a : ℝ)
    (θ : Fin N → ℝ) (r_star r : PlaneVec) {ρ φ : ℝ}
    (hpol : k_a • r - k_b • r_star = ρ • unitDir φ) :
    imagingFunctionSVD k_b k_a (fun n ↦ unitDir (θ n)) r_star r = besselImagingExprSVD ρ φ θ := by
  rw [imagingFunctionSVD_def, imagingFunction_def, besselImagingExprSVD_def,
    norm_svdNoiseProjector_asympTestVector hN k_b k_a θ r_star r hpol]

/-- Exact Bessel-series identity expressed directly via `leftSingularVector 0`. -/
theorem imagingFunction_leftSingularVector_eq_besselImagingExprSVD {N : ℕ} (hN : 3 ≤ N)
    (k_b k_a : ℝ) (θ : Fin N → ℝ) (r_star r : PlaneVec) {ρ φ : ℝ}
    (hpol : k_a • r - k_b • r_star = ρ • unitDir φ) :
    let M := phaseScatteringMatrix (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star
    imagingFunction
        (svdNoiseProjector (M.toEuclideanLin.leftSingularVector
          ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩))
        (asympTestVector (k_a : ℂ) (fun n ↦ unitDir (θ n)) r) = besselImagingExprSVD ρ φ θ := by
  intro M; rw [svdNoiseProjector_leftSingularVector_phaseScatteringMatrix hN k_b _ r_star,
    ← imagingFunctionSVD_def]
  exact imagingFunctionSVD_eq_besselImagingExprSVD (by omega) k_b k_a θ r_star r hpol

/-- Norm of the Gram noise operator applied to `asympTestVector`. -/
theorem norm_gramNoiseOperator_asympTestVector {N : ℕ} (hN : 2 ≤ N) (k_b k_a : ℝ)
    (θ : Fin N → ℝ) (r_star r : PlaneVec) {ρ φ : ℝ}
    (hpol : k_a • r - k_b • r_star = ρ • unitDir φ) :
    ‖gramNoiseOperator
        (phaseScatteringMatrix (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star)
        (asympTestVector (k_a : ℂ) (fun n ↦ unitDir (θ n)) r)‖ =
      (((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1)) *
        Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2) := by
  rw [gramNoiseOperator_phaseScatteringMatrix_eq hN, norm_smul, Complex.norm_real,
    gramFactor_eq, Real.norm_of_nonneg (gramFactor_nonneg hN),
    norm_svdNoiseProjector_asympTestVector (by omega) k_b k_a θ r_star r hpol]

/-- Exact Bessel-series identity for the Gram-normalized imaging function
`imagingFunctionGram`. -/
theorem imagingFunctionGram_eq_besselImagingExprGram {N : ℕ} (hN : 3 ≤ N) (k_b k_a : ℝ)
    (θ : Fin N → ℝ) (r_star r : PlaneVec) {ρ φ : ℝ}
    (hpol : k_a • r - k_b • r_star = ρ • unitDir φ) :
    imagingFunctionGram k_b k_a (fun n ↦ unitDir (θ n)) r_star r =
      besselImagingExprGram ρ φ θ := by
  rw [imagingFunctionGram_def, imagingFunction_def,
    norm_gramNoiseOperator_asympTestVector (by omega) k_b k_a θ r_star r hpol,
    mul_inv, inv_div, besselImagingExprGram_def]

/-- Existential polar-angle Bessel-series identity for arbitrary `r_star` and `r`. -/
theorem imagingFunctionGram_eq_besselImagingExprGram_exists {N : ℕ} (hN : 3 ≤ N)
    (k_b k_a : ℝ) (θ : Fin N → ℝ) (r_star r : PlaneVec) :
    ∃ φ : ℝ, k_a • r - k_b • r_star = ‖k_a • r - k_b • r_star‖ • unitDir φ ∧
      imagingFunctionGram k_b k_a (fun n ↦ unitDir (θ n)) r_star r =
        besselImagingExprGram ‖k_a • r - k_b • r_star‖ φ θ := by
  obtain ⟨φ, hpol⟩ := exists_polar_planeVec (k_a • r - k_b • r_star)
  exact ⟨φ, hpol, imagingFunctionGram_eq_besselImagingExprGram hN k_b k_a θ r_star r hpol⟩

/-- Exact constant ratio `(N^2 - 2N + 1) / (N^2 - 2N)` between `imagingFunctionGram` and
`imagingFunctionSVD` for `3 ≤ N`. -/
theorem imagingFunctionGram_eq_mul_imagingFunctionSVD {N : ℕ} (hN : 3 ≤ N)
    (k_b k_a : ℝ) (θ : Fin N → PlaneVec) (r_star r : PlaneVec) :
    imagingFunctionGram k_b k_a θ r_star r =
      (((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 - 2 * (N : ℝ))) *
        imagingFunctionSVD k_b k_a θ r_star r := by
  rw [imagingFunctionGram_def, imagingFunctionSVD_def, imagingFunction_def, imagingFunction_def,
    gramNoiseOperator_phaseScatteringMatrix_eq (by omega), norm_smul, Complex.norm_real,
    gramFactor_eq, Real.norm_of_nonneg (gramFactor_nonneg (by omega)), mul_inv, inv_div]

/-! ### 5. Full far-field asymptotic bridge (`≈` in ) -/

private lemma abs_norm_svdNoiseProjector_sub_le {N : ℕ} {u₁ : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u₁‖ = 1) (x y : EuclideanSpace ℂ (Fin N)) :
    |‖svdNoiseProjector u₁ x‖ - ‖svdNoiseProjector u₁ y‖| ≤ ‖x - y‖ := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show svdNoiseProjector u₁ x - svdNoiseProjector u₁ y = svdNoiseProjector u₁ (x - y) by
    simp only [svdNoiseProjector_def, inner_sub_right, sub_smul]; abel, svdNoiseProjector_def]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_svdNoiseProjector_sq hu]; linarith [sq_nonneg ‖inner ℂ u₁ (x - y)‖]

private lemma norm_farFieldPhase (k_a R : ℝ) :
    ‖((-1 + I) / (Real.sqrt 2 : ℂ)) * Complex.exp (-I * ((k_a * R : ℝ) : ℂ))‖ = 1 := by
  rw [norm_mul, norm_div, show ‖(-1 + I : ℂ)‖ = Real.sqrt 2 by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_self (Real.sqrt_pos.mpr two_pos).ne', show -I * ((k_a * R : ℝ) : ℂ) =
      I * ((-(k_a * R) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Far-field `O(R⁻¹)` convergence of the rank-1 SVD noise projection on the Hankel
`unitTestVector`. -/
theorem exists_norm_svdNoiseProjector_unitTestVector_sub_le {N : ℕ} (hN : 1 ≤ N)
    (k_b : ℝ) {k_a rMax : ℝ} (hk : 0 < k_a) (θ : Fin N → ℝ) (r_star r : PlaneVec)
    (hr : ‖r‖ ≤ rMax) {ρ φ : ℝ} (hpol : k_a • r - k_b • r_star = ρ • unitDir φ) :
    let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ •
      signalPhaseVector (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R ≥ R₀,
      |‖svdNoiseProjector u₁ (unitTestVector (k_a : ℂ) (fun n ↦ R • unitDir (θ n)) r)‖ -
          Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2)| ≤
        C * R ^ (-1 : ℝ) := by
  intro u₁; obtain ⟨R₀, hR₀, C, hC, hbd⟩ :=
    exists_norm_unitTestVector_sub_asymp_le hN hk ((norm_nonneg r).trans hr)
  refine ⟨R₀, hR₀, C, hC, fun R hR ↦ ?_⟩
  let ph : ℂ := ((-1 + I) / (Real.sqrt 2 : ℂ)) * Complex.exp (-I * ((k_a * R : ℝ) : ℂ))
  rw [show Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2) =
      ‖svdNoiseProjector u₁ (ph • asympTestVector (k_a : ℂ) (fun n ↦ unitDir (θ n)) r)‖ by
    rw [svdNoiseProjector_smul, norm_smul, norm_farFieldPhase, one_mul]
    exact (norm_svdNoiseProjector_asympTestVector hN k_b k_a θ r_star r hpol).symm]
  exact (abs_norm_svdNoiseProjector_sub_le (norm_unitPhaseVector hN k_b _ r_star) _ _).trans
    (hbd R hR (fun n ↦ unitDir (θ n)) r (fun n ↦ norm_unitDir (θ n)) hr)

/-- Far-field `O(R⁻¹)` convergence of the Gram noise operator on `unitTestVector`. -/
theorem exists_norm_gramNoiseOperator_unitTestVector_sub_le {N : ℕ} (hN : 2 ≤ N)
    (k_b : ℝ) {k_a rMax : ℝ} (hk : 0 < k_a) (θ : Fin N → ℝ) (r_star r : PlaneVec)
    (hr : ‖r‖ ≤ rMax) {ρ φ : ℝ} (hpol : k_a • r - k_b • r_star = ρ • unitDir φ) :
    let M := phaseScatteringMatrix (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R ≥ R₀,
      |‖gramNoiseOperator M (unitTestVector (k_a : ℂ) (fun n ↦ R • unitDir (θ n)) r)‖ -
          (((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1)) *
            Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2)| ≤
        C * R ^ (-1 : ℝ) := by
  let cN : ℝ := ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1)
  have hcN : 0 ≤ cN := gramFactor_nonneg hN
  obtain ⟨R₀, hR₀, C, hC, hbd⟩ :=
    exists_norm_svdNoiseProjector_unitTestVector_sub_le (by omega) k_b hk θ r_star r hr hpol
  refine ⟨R₀, hR₀, cN * C, mul_nonneg hcN hC, fun R hR ↦ ?_⟩
  rw [gramNoiseOperator_phaseScatteringMatrix_eq hN, norm_smul, Complex.norm_real, gramFactor_eq,
    Real.norm_of_nonneg hcN, ← mul_sub, abs_mul, abs_of_nonneg hcN, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd R hR) hcN

private lemma exists_abs_inv_sub_inv_le {f : ℝ → ℝ} {L R₁ C₁ : ℝ} (hL : 0 < L)
    (hR₁ : 1 ≤ R₁) (hC₁ : 0 ≤ C₁) (hf : ∀ R ≥ R₁, |f R - L| ≤ C₁ * R ^ (-1 : ℝ)) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R ≥ R₀, |(f R)⁻¹ - L⁻¹| ≤ C * R ^ (-1 : ℝ) := by
  refine ⟨max R₁ (2 * C₁ / L + 1), le_max_of_le_left hR₁, 2 * C₁ / L ^ 2, by positivity, ?_⟩
  intro R hR
  have hR_pos : 0 < R := by linarith [hR₁.trans ((le_max_left _ _).trans hR)]
  have hRL : 2 * C₁ < L * R := by
    simpa [mul_comm] using (div_lt_iff₀ hL).mp
      (show 2 * C₁ / L < R by linarith [(le_max_right R₁ _).trans hR])
  have hstep : C₁ * R ^ (-1 : ℝ) ≤ L / 2 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ hR_pos zero_lt_two]; linarith
  have hdiff := hf R ((le_max_left _ _).trans hR)
  have hf_ge : L / 2 ≤ f R := by linarith [(abs_sub_le_iff.mp hdiff).2, hstep]
  rw [inv_sub_inv (by linarith : 0 < f R).ne' hL.ne', abs_div,
    abs_of_pos (mul_pos (by linarith : 0 < f R) hL), abs_sub_comm]
  exact (div_le_div₀ (by positivity) hdiff (by positivity)
    (mul_le_mul_of_nonneg_right hf_ge hL.le)).trans_eq (by ring)

private lemma sqrt_one_sub_bessel_pos {N : ℕ} (ρ φ : ℝ) (θ : Fin N → ℝ)
    (hden : ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ < 1) :
    0 < Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2) :=
  Real.sqrt_pos.mpr (by
    nlinarith [norm_nonneg (Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ)])

private lemma exists_imaging_gram_sub_le_aux {N : ℕ} (hN : 3 ≤ N) (ρ φ : ℝ) (θ : Fin N → ℝ)
    (hden : ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ < 1)
    {g : ℝ → ℝ} {R₁ C₁ : ℝ} (hR₁ : 1 ≤ R₁) (hC₁ : 0 ≤ C₁)
    (hg : ∀ R ≥ R₁, |g R - (((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1)) *
      Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2)| ≤
        C₁ * R ^ (-1 : ℝ)) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R ≥ R₀, |(g R)⁻¹ - besselImagingExprGram ρ φ θ| ≤ C * R ^ (-1 : ℝ) := by
  have hinv_eq : ((((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1)) *
      Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2))⁻¹ =
      besselImagingExprGram ρ φ θ := by rw [besselImagingExprGram_def, mul_inv, inv_div]
  simpa only [hinv_eq] using exists_abs_inv_sub_inv_le
    (mul_pos (gramFactor_pos hN) (sqrt_one_sub_bessel_pos ρ φ θ hden)) hR₁ hC₁ hg

/-- Far-field `O(R⁻¹)` convergence of the SVD imaging function evaluated on `unitTestVector`
away from zeros of the denominator (`‖J₀(ρ) + E‖ < 1`). -/
theorem exists_imagingFunctionSVD_unitTestVector_sub_le {N : ℕ} (hN : 1 ≤ N)
    (k_b : ℝ) {k_a rMax : ℝ} (hk : 0 < k_a) (θ : Fin N → ℝ) (r_star r : PlaneVec)
    (hr : ‖r‖ ≤ rMax) {ρ φ : ℝ} (hpol : k_a • r - k_b • r_star = ρ • unitDir φ)
    (hden : ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ < 1) :
    let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ •
      signalPhaseVector (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R ≥ R₀, |imagingFunction (svdNoiseProjector u₁)
      (unitTestVector (k_a : ℂ) (fun n ↦ R • unitDir (θ n)) r) - besselImagingExprSVD ρ φ θ| ≤
        C * R ^ (-1 : ℝ) := by
  obtain ⟨R₁, hR₁, C₁, hC₁, hbd⟩ :=
    exists_norm_svdNoiseProjector_unitTestVector_sub_le hN k_b hk θ r_star r hr hpol
  simpa only [imagingFunction_def, besselImagingExprSVD_def] using
    exists_abs_inv_sub_inv_le (sqrt_one_sub_bessel_pos ρ φ θ hden) hR₁ hC₁ hbd

/-- Far-field `O(R⁻¹)` convergence of the Gram imaging function evaluated on `unitTestVector`
away from zeros of the denominator (`‖J₀(ρ) + E‖ < 1`). -/
theorem exists_imagingFunctionGram_unitTestVector_sub_le {N : ℕ} (hN : 3 ≤ N)
    (k_b : ℝ) {k_a rMax : ℝ} (hk : 0 < k_a) (θ : Fin N → ℝ) (r_star r : PlaneVec)
    (hr : ‖r‖ ≤ rMax) {ρ φ : ℝ} (hpol : k_a • r - k_b • r_star = ρ • unitDir φ)
    (hden : ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ < 1) :
    let M := phaseScatteringMatrix (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R ≥ R₀, |imagingFunction (gramNoiseOperator M)
      (unitTestVector (k_a : ℂ) (fun n ↦ R • unitDir (θ n)) r) - besselImagingExprGram ρ φ θ| ≤
        C * R ^ (-1 : ℝ) := by
  obtain ⟨R₁, hR₁, C₁, hC₁, hbd⟩ :=
    exists_norm_gramNoiseOperator_unitTestVector_sub_le (by omega) k_b hk θ r_star r hr hpol
  simpa only [imagingFunction_def] using exists_imaging_gram_sub_le_aux hN ρ φ θ hden hR₁ hC₁ hbd

private lemma norm_unitTestVector_le_one {N : ℕ} (k : ℂ) (a : Fin N → PlaneVec)
    (r : PlaneVec) : ‖unitTestVector k a r‖ ≤ 1 := by
  rw [unitTestVector_def, norm_smul, norm_inv, norm_norm]
  by_cases h : ‖rawTestVector k a r‖ = 0 <;> simp [h, inv_mul_cancel₀]

private lemma norm_phaseScatteringMatrix_entry_le_one {N : ℕ} (k_b : ℝ) (θ : Fin N → PlaneVec)
    (r_star : PlaneVec) (i j : Fin N) :
    ‖phaseScatteringMatrix (k_b : ℂ) θ r_star i j‖ ≤ 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [phaseScatteringMatrix_of_ne _ _ _ hij,
      show I * (k_b : ℂ) * (inner ℝ (θ i + θ j) r_star : ℂ) =
        I * ((k_b * inner ℝ (θ i + θ j) r_star : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]

private lemma norm_applyMatrix_le_of_entry_le {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ i j, ‖A i j‖ ≤ δ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ≤ 1) : ‖applyMatrix A w‖ ≤ (N : ℝ) ^ 2 * δ := by
  have hw_c : ∀ j : Fin N, ‖w j‖ ≤ 1 := fun j ↦ (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <|
    (Finset.single_le_sum (f := fun k ↦ ‖w k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans <| by rw [← EuclideanSpace.norm_sq_eq]; nlinarith [norm_nonneg w]
  have hrow : ∀ i : Fin N, ‖applyMatrix A w i‖ ≤ (N : ℝ) * δ := fun i ↦ by
    rw [applyMatrix_apply]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum (f := fun j ↦ ‖A i j * w j‖)
      (g := fun _ ↦ δ) fun j _ ↦ by rw [norm_mul]; exact
        (mul_le_mul (hA i j) (hw_c j) (norm_nonneg _) hδ).trans_eq (mul_one _)).trans_eq (by simp)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]; have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine (Finset.sum_le_sum (f := fun i ↦ ‖applyMatrix A w i‖ ^ 2)
    (g := fun _ ↦ ((N : ℝ) * δ) ^ 2) fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2).trans ?_
  simp; nlinarith [sq_nonneg δ, sq_nonneg (N : ℝ)]

private lemma entry_mul_conj_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) {a b : ℝ} (ha : 0 ≤ a)
    (hX : ∀ i j, ‖X i j‖ ≤ a) (hY : ∀ i j, ‖Y i j‖ ≤ b) (i j : Fin N) :
    ‖(X * Yᴴ) i j‖ ≤ (N : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum (f := fun k ↦ ‖X i k * Yᴴ k j‖)
    (g := fun _ ↦ a * b) fun k _ ↦ by
      rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
      exact mul_le_mul (hX i k) (hY j k) (norm_nonneg _) ha).trans_eq (by simp)

private lemma norm_bornCoeff_inv {α k_b R ω μ_b : ℝ} {O : ℂ} (hα : α ≠ 0) (hkb : 0 < k_b)
    (hR : 0 < R) (hω : ω ≠ 0) (hμ : μ_b ≠ 0) (hO : O ≠ 0) :
    let γ : ℂ := ((α : ℂ) ^ 2 * (k_b : ℂ) * Complex.exp (-2 * I * (k_b : ℂ) * (R : ℂ)) /
      (32 * (R : ℂ) * (ω : ℂ) * (μ_b : ℂ))) * O
    γ ≠ 0 ∧ ‖γ⁻¹‖ = (32 * |ω| * |μ_b| / (α ^ 2 * k_b * ‖O‖)) * R := by
  intro γ
  have hexp : ‖Complex.exp (-2 * I * (k_b : ℂ) * (R : ℂ))‖ = 1 := by
    rw [show -2 * I * (k_b : ℂ) * (R : ℂ) = I * ((-(2 * k_b * R) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  refine ⟨by simp [γ, hα, hkb.ne', hR.ne', hω, hμ, hO, Complex.exp_ne_zero], ?_⟩
  simp only [γ, norm_inv, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.norm_of_nonneg hkb.le, hexp, mul_one, Complex.norm_ofNat,
    Complex.norm_of_nonneg hR.le]
  field_simp [hα, hkb.ne', hR.ne', hω, hμ, norm_ne_zero_iff.mpr hO]

/-- Full finite-`R` Born matrix Gram convergence theorem connecting `scatteringMatrix` and
Hankel `unitTestVector` to `((N^2 - 2N)/(N^2 - 2N + 1)) * √(1 - ‖J₀(ρ) + E‖²)` with `O(R⁻¹)`
error (`MUSIC.tex:276–281`, ). -/
theorem exists_norm_bornGram_unitTestVector_sub_le {N : ℕ} (hN : 2 ≤ N)
    {k_b k_a rMax : ℝ} (hkb : 0 < k_b) (hka : 0 < k_a) {ω μ_b : ℝ} (hω : ω ≠ 0) (hμ : μ_b ≠ 0)
    (ε_b σ_b ε_star σ_star : ℝ) (hc : anomalyContrast ω ε_b σ_b ε_star σ_star ≠ 0)
    {α : ℝ} (hα : α ≠ 0) (θ : Fin N → ℝ) (r_star r : PlaneVec)
    (hrs : ‖r_star‖ ≤ rMax) (hr : ‖r‖ ≤ rMax) {ρ φ : ℝ}
    (hpol : k_a • r - k_b • r_star = ρ • unitDir φ) :
    ∃ R₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ R : ℝ, R₀ ≤ R →
      let c : ℂ := (((α : ℂ) ^ 2 * (k_b : ℂ) * Complex.exp (-2 * I * (k_b : ℂ) * (R : ℂ)) /
          (32 * (R : ℂ) * (ω : ℂ) * (μ_b : ℂ))) * anomalyContrast ω ε_b σ_b ε_star σ_star)⁻¹
      let K := scatteringMatrix (fun i j ↦ scatteringParameterBorn (k_b : ℂ) ω μ_b ε_b σ_b
        ε_star σ_star α (R • unitDir (θ j)) (R • unitDir (θ i)) r_star)
      |‖gramNoiseOperator (c • K) (unitTestVector (k_a : ℂ) (fun n ↦ R • unitDir (θ n)) r)‖ -
          (((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1)) *
            Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2)| ≤
        C * R ^ (-1 : ℝ) := by
  obtain ⟨R_K, hRK, C_K, _, hbdK⟩ := exists_entry_norm_scatteringMatrix_sub_phase_le hkb
    ((norm_nonneg r_star).trans hrs) hω hμ ε_b σ_b ε_star σ_star α
  obtain ⟨R_g, hRg, C_g, _, hbdg⟩ :=
    exists_norm_gramNoiseOperator_unitTestVector_sub_le hN k_b hka θ r_star r hr hpol
  let c₀ : ℝ := 32 * |ω| * |μ_b| / (α ^ 2 * k_b * ‖anomalyContrast ω ε_b σ_b ε_star σ_star‖)
  let C_mat : ℝ := c₀ * C_K
  have hdN_pos : 0 < ((N : ℝ) - 1) ^ 2 := by nlinarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  let C_gram : ℝ := (((N : ℝ) - 1) ^ 2)⁻¹ * ((N : ℝ) ^ 2 * (3 * (N : ℝ) * C_mat))
  refine ⟨max (max R_K R_g) (C_mat + 1), le_max_of_le_left (le_max_of_le_left hRK),
    C_gram + C_g, by positivity, fun R hR ↦ ?_⟩
  have hR_RK : R_K ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR_pos : 0 < R := by linarith [hRK.trans hR_RK]
  let γ : ℂ := ((α : ℂ) ^ 2 * (k_b : ℂ) * Complex.exp (-2 * I * (k_b : ℂ) * (R : ℂ)) /
    (32 * (R : ℂ) * (ω : ℂ) * (μ_b : ℂ))) * anomalyContrast ω ε_b σ_b ε_star σ_star
  let c : ℂ := γ⁻¹; let M := phaseScatteringMatrix (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star
  let K := scatteringMatrix (fun i j ↦ scatteringParameterBorn (k_b : ℂ) ω μ_b ε_b σ_b ε_star
    σ_star α (R • unitDir (θ j)) (R • unitDir (θ i)) r_star)
  obtain ⟨hγ_ne, hc_norm⟩ := norm_bornCoeff_inv hα hkb hR_pos hω hμ hc
  have hdiff_entry : ∀ i j : Fin N, ‖(c • K - M) i j‖ ≤ C_mat * R ^ (-1 : ℝ) := fun i j ↦ by
    rw [show (c • K - M) i j = c * (K i j - (γ • M) i j) by
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_sub, ← mul_assoc, inv_mul_cancel₀ hγ_ne, one_mul], norm_mul, hc_norm]
    have hK := hbdK R hR_RK (fun n ↦ unitDir (θ n)) r_star (fun n ↦ norm_unitDir (θ n)) hrs i j
    exact (mul_le_mul_of_nonneg_left hK (mul_nonneg (by positivity) hR_pos.le)).trans_eq
      (by rw [show (c₀ * R) * (C_K * R ^ (-2 : ℝ)) = C_mat * (R * R ^ (-2 : ℝ)) by
          dsimp [C_mat]; ring, mul_comm R, ← Real.rpow_add_one hR_pos.ne']; norm_num)
  have hcK_entry : ∀ i j : Fin N, ‖(c • K) i j‖ ≤ 2 := fun i j ↦ by
    have hbd1 : C_mat * R ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hR_pos]
      linarith [(le_max_right _ _).trans hR]
    linarith [show ‖(c • K) i j‖ ≤ ‖(c • K - M) i j‖ + ‖M i j‖ by
      simpa using norm_add_le ((c • K - M) i j) (M i j), hdiff_entry i j,
      norm_phaseScatteringMatrix_entry_le_one k_b (fun n ↦ unitDir (θ n)) r_star i j]
  let D : Matrix (Fin N) (Fin N) ℂ := (c • K) * (c • K)ᴴ - M * Mᴴ
  have hD_entry : ∀ i j : Fin N, ‖D i j‖ ≤ (3 * (N : ℝ) * C_mat) * R ^ (-1 : ℝ) := fun i j ↦ by
    rw [show D = (c • K - M) * (c • K)ᴴ + M * (c • K - M)ᴴ by
      dsimp [D]; rw [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]; abel,
      Matrix.add_apply]
    have h1 := entry_mul_conj_le (c • K - M) (c • K) (by positivity) hdiff_entry hcK_entry i j
    have h2 := entry_mul_conj_le M (c • K - M) zero_le_one
      (norm_phaseScatteringMatrix_entry_le_one k_b _ r_star) hdiff_entry i j
    exact (norm_add_le _ _).trans (by linarith)
  let wR := unitTestVector (k_a : ℂ) (fun n ↦ R • unitDir (θ n)) r
  have hgram_diff : ‖gramNoiseOperator (c • K) wR - gramNoiseOperator M wR‖ ≤
      C_gram * R ^ (-1 : ℝ) := by
    rw [show gramNoiseOperator (c • K) wR - gramNoiseOperator M wR =
          -(((N - 1 : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) • applyMatrix D wR by
      rw [gramNoiseOperator_def, gramNoiseOperator_def, sub_sub_sub_comm, sub_self, zero_sub,
        ← smul_sub, neg_smul]; congr 2; ext i
      simp [D, applyMatrix_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib],
      norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hdN_pos.le]
    exact (mul_le_mul_of_nonneg_left (norm_applyMatrix_le_of_entry_le (by omega) D (by positivity)
      hD_entry (norm_unitTestVector_le_one _ _ _)) (inv_nonneg.mpr hdN_pos.le)).trans_eq
      (by dsimp [C_gram]; ring)
  exact ((abs_sub_le ‖gramNoiseOperator (c • K) wR‖ ‖gramNoiseOperator M wR‖ _).trans
    (add_le_add ((abs_norm_sub_norm_le _ _).trans hgram_diff)
      (hbdg R ((le_max_right _ _).trans ((le_max_left _ _).trans hR))))).trans_eq (by ring)

/-- Far-field `O(R⁻¹)` convergence of the full finite-`R` Born Gram imaging function evaluated on
the Hankel `unitTestVector` away from zeros of `1 - |J₀(ρ) + E|²`. -/
theorem exists_imagingFunction_bornGram_unitTestVector_sub_le {N : ℕ} (hN : 3 ≤ N)
    {k_b k_a rMax : ℝ} (hkb : 0 < k_b) (hka : 0 < k_a) {ω μ_b : ℝ} (hω : ω ≠ 0) (hμ : μ_b ≠ 0)
    (ε_b σ_b ε_star σ_star : ℝ) (hc : anomalyContrast ω ε_b σ_b ε_star σ_star ≠ 0)
    {α : ℝ} (hα : α ≠ 0) (θ : Fin N → ℝ) (r_star r : PlaneVec)
    (hrs : ‖r_star‖ ≤ rMax) (hr : ‖r‖ ≤ rMax) {ρ φ : ℝ}
    (hpol : k_a • r - k_b • r_star = ρ • unitDir φ)
    (hden : ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ < 1) :
    ∃ R₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ R : ℝ, R₀ ≤ R →
      let c : ℂ := (((α : ℂ) ^ 2 * (k_b : ℂ) * Complex.exp (-2 * I * (k_b : ℂ) * (R : ℂ)) /
          (32 * (R : ℂ) * (ω : ℂ) * (μ_b : ℂ))) * anomalyContrast ω ε_b σ_b ε_star σ_star)⁻¹
      let K := scatteringMatrix (fun i j ↦ scatteringParameterBorn (k_b : ℂ) ω μ_b ε_b σ_b
        ε_star σ_star α (R • unitDir (θ j)) (R • unitDir (θ i)) r_star)
      |imagingFunction (gramNoiseOperator (c • K)) (unitTestVector (k_a : ℂ)
        (fun n ↦ R • unitDir (θ n)) r) - besselImagingExprGram ρ φ θ| ≤ C * R ^ (-1 : ℝ) := by
  obtain ⟨R₁, hR₁, C₁, hC₁, hbd⟩ := exists_norm_bornGram_unitTestVector_sub_le (by omega)
    hkb hka hω hμ ε_b σ_b ε_star σ_star hc hα θ r_star r hrs hr hpol
  simpa only [imagingFunction_def] using exists_imaging_gram_sub_le_aux hN ρ φ θ hden hR₁ hC₁ hbd

/-! ### 6. Peak shift and blow-up (`MUSIC.tex:375`) -/

/-- Zeroth Bessel function evaluated at `0` equals `1`. -/
theorem besselJ_zero_zero : Complex.besselJ 0 0 = 1 := by simp [Complex.besselJ_zero]

/-- Integer-order Bessel functions of nonzero order vanish at `0`. -/
theorem besselJ_int_zero_of_ne {q : ℤ} (hq : q ≠ 0) : Complex.besselJ q 0 = 0 := by
  rw [Complex.besselJ_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h (Int.cast_ne_zero.mpr hq))]

/-- The nonzero-order Bessel remainder vanishes at `ρ = 0`. -/
@[simp] theorem besselSeriesRemainder_zero {N : ℕ} (φ : ℝ) (θ : Fin N → ℝ) :
    besselSeriesRemainder 0 φ θ = 0 := by
  simp [besselSeriesRemainder_def, fun q : {q : ℤ // q ≠ 0} ↦ besselJ_int_zero_of_ne q.2]

private lemma asympTestVector_at_shiftedPeak {N : ℕ} (k_b : ℝ) {k_a : ℝ} (hk : k_a ≠ 0)
    (θ : Fin N → PlaneVec) (r_star : PlaneVec) :
    asympTestVector (k_a : ℂ) θ (shiftedPeakLocation k_b k_a r_star) =
      ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star := by
  rw [asympTestVector_eq_smul_signalPhaseVector]; congr 1; ext n
  simp only [signalPhaseVector_apply, shiftedPeakLocation_def, real_inner_smul_right]
  congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk]

/-- At the shifted peak `r = (k_b / k_a) r_star`, the rank-1 SVD noise projection vanishes. -/
theorem svdNoiseProjector_asympTestVector_at_shiftedPeak {N : ℕ} (hN : 1 ≤ N) (k_b : ℝ)
    {k_a : ℝ} (hk : k_a ≠ 0) (θ : Fin N → PlaneVec) (r_star : PlaneVec) :
    let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star
    svdNoiseProjector u₁ (asympTestVector (k_a : ℂ) θ (shiftedPeakLocation k_b k_a r_star)) =
      0 := by
  intro u₁; rw [asympTestVector_at_shiftedPeak k_b hk θ r_star, svdNoiseProjector_def,
    show inner ℂ u₁ u₁ = 1 by rw [inner_self_eq_norm_sq_to_K, norm_unitPhaseVector hN]; norm_num,
    one_smul, sub_self]

/-- At the shifted peak `r = (k_b / k_a) r_star`, the Gram noise operator vanishes for `2 ≤ N`. -/
theorem gramNoiseOperator_asympTestVector_at_shiftedPeak {N : ℕ} (hN : 2 ≤ N) (k_b : ℝ)
    {k_a : ℝ} (hk : k_a ≠ 0) (θ : Fin N → PlaneVec) (r_star : PlaneVec) :
    let M := phaseScatteringMatrix (k_b : ℂ) θ r_star
    gramNoiseOperator M (asympTestVector (k_a : ℂ) θ (shiftedPeakLocation k_b k_a r_star)) =
      0 := by
  intro M; rw [gramNoiseOperator_phaseScatteringMatrix_eq hN,
    svdNoiseProjector_asympTestVector_at_shiftedPeak (by omega) k_b hk θ r_star, smul_zero]

/-- Uniform circular antenna angles `2 π (n + 1) / N` (`MUSIC.tex:379`). -/
noncomputable def circularAngles (N : ℕ) (n : Fin N) : ℝ :=
  2 * Real.pi * ((n.1 + 1 : ℕ) : ℝ) / (N : ℝ)

/-- Unfolding formula for `circularAngles`. -/
theorem circularAngles_def (N : ℕ) (n : Fin N) :
    circularAngles N n = 2 * Real.pi * ((n.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by rfl

private lemma circularAngles_unitDir_ne_of_lt {N : ℕ} {i j : Fin N} (hlt : i.1 < j.1) :
    unitDir (circularAngles N i) ≠ unitDir (circularAngles N j) := by
  intro hij
  have hcos : Real.cos (circularAngles N j - circularAngles N i) = 1 := by
    rw [← inner_unitDir, ← hij, real_inner_self_eq_norm_sq, norm_unitDir, one_pow]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsp : (0 : ℝ) < (j.1 : ℝ) - i.1 := by exact_mod_cast (by omega : (0 : ℤ) < j.1 - i.1)
  have hsl : (j.1 : ℝ) - i.1 < N := by exact_mod_cast (by omega : (j.1 : ℤ) - i.1 < N)
  have hΔ : circularAngles N j - circularAngles N i =
      2 * Real.pi * (((j.1 : ℝ) - i.1) / N) := by dsimp [circularAngles]; push_cast; ring
  rw [Real.cos_eq_one_iff_of_lt_of_lt (by rw [hΔ]; nlinarith [Real.pi_pos, div_pos hsp hN0])
    (by rw [hΔ]; have := (div_lt_one hN0).mpr hsl; nlinarith [Real.pi_pos]), hΔ] at hcos
  linarith [mul_pos (mul_pos two_pos Real.pi_pos) (div_pos hsp hN0)]

/-- Uniform circular array unit directions `n ↦ unitDir (circularAngles N n)` are injective. -/
theorem circularAngles_unitDir_injective (N : ℕ) :
    Function.Injective (fun n : Fin N ↦ unitDir (circularAngles N n)) := fun i j hij ↦ by
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact absurd hij (circularAngles_unitDir_ne_of_lt hlt)
  · exact Fin.ext heq
  · exact absurd hij.symm (circularAngles_unitDir_ne_of_lt hgt)

private lemma planeVec_inner_sq_add_perp_sq (x y : PlaneVec) :
    inner ℝ x y ^ 2 + inner ℝ x (WithLp.toLp 2 ![-y 1, y 0]) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Three distinct unit vectors on the circle span `PlaneVec` via differences from index `0`:
any `z` orthogonal to all `unitDir (θ n) - unitDir (θ 0)` must vanish. -/
theorem eq_zero_of_forall_inner_unitDir_sub_eq_zero {N : ℕ} (hN : 3 ≤ N) (θ : Fin N → ℝ)
    (hinj : Function.Injective (fun n ↦ unitDir (θ n))) {z : PlaneVec}
    (hz : ∀ n : Fin N, inner ℝ (unitDir (θ n) - unitDir (θ ⟨0, by omega⟩)) z = 0) :
    z = 0 := by
  by_contra hzn; let z' : PlaneVec := WithLp.toLp 2 ![-z 1, z 0]
  have hconst : ∀ n : Fin N, inner ℝ (unitDir (θ n)) z =
      inner ℝ (unitDir (θ ⟨0, by omega⟩)) z := fun n ↦
    sub_eq_zero.mp <| by rw [← inner_sub_left]; exact hz n
  have hsq : ∀ n : Fin N,
      inner ℝ (unitDir (θ n)) z' ^ 2 = inner ℝ (unitDir (θ ⟨0, by omega⟩)) z' ^ 2 := fun n ↦ by
    have h1 := planeVec_inner_sq_add_perp_sq (unitDir (θ n)) z
    have h2 := planeVec_inner_sq_add_perp_sq (unitDir (θ ⟨0, by omega⟩)) z
    rw [norm_unitDir, one_pow, one_mul, hconst n] at h1
    rw [norm_unitDir, one_pow, one_mul] at h2; linarith
  have hsame : ∀ a b : Fin N,
      inner ℝ (unitDir (θ a)) z' = inner ℝ (unitDir (θ b)) z' → a = b := fun a b hab ↦
    hinj <| sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      have hn := planeVec_inner_sq_add_perp_sq (unitDir (θ a) - unitDir (θ b)) z
      rw [inner_sub_left, hconst a, hconst b, sub_self, inner_sub_left, hab, sub_self] at hn
      exact (mul_eq_zero.mp (by linarith)).resolve_right
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzn))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq ⟨1, by omega⟩) with h1 | h1
  · exact absurd (hsame ⟨1, by omega⟩ ⟨0, by omega⟩ h1) (by simp)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq ⟨2, by omega⟩) with h2 | h2
    · exact absurd (hsame ⟨2, by omega⟩ ⟨0, by omega⟩ h2) (by simp)
    · exact absurd (hsame ⟨1, by omega⟩ ⟨2, by omega⟩ (by linarith)) (by simp)

/-- Spanning property of `{unitDir (θ n) - unitDir (θ 0)}` when `3 ≤ N` and `unitDir ∘ θ` is
injective. -/
theorem span_unitDir_sub_eq_top {N : ℕ} (hN : 3 ≤ N) (θ : Fin N → ℝ)
    (hinj : Function.Injective (fun n ↦ unitDir (θ n))) :
    Submodule.span ℝ (Set.range fun n : Fin N ↦ unitDir (θ n) - unitDir (θ ⟨0, by omega⟩)) =
      ⊤ := by
  let S := Submodule.span ℝ (Set.range fun n : Fin N ↦ unitDir (θ n) - unitDir (θ ⟨0, by omega⟩))
  change S = ⊤; rw [← Submodule.orthogonal_orthogonal S, Submodule.eq_top_iff']
  intro x y hy; simp [eq_zero_of_forall_inner_unitDir_sub_eq_zero hN θ hinj fun n ↦
    hy _ (Submodule.subset_span ⟨n, rfl⟩)]

private lemma svdNoiseProjector_asympTestVector_ne_zero_near {N : ℕ} (hN : 1 ≤ N)
    (k_b : ℝ) {k_a : ℝ} (hk : k_a ≠ 0) (θ : Fin N → ℝ) (r_star : PlaneVec)
    (hspan : Submodule.span ℝ
      (Set.range fun n : Fin N ↦ unitDir (θ n) - unitDir (θ ⟨0, by omega⟩)) = ⊤)
    {r : PlaneVec} (hne : r ≠ shiftedPeakLocation k_b k_a r_star)
    (hdist : ‖r - shiftedPeakLocation k_b k_a r_star‖ < Real.pi / |k_a|) :
    svdNoiseProjector (((Real.sqrt (N : ℝ) : ℂ))⁻¹ •
        signalPhaseVector (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star)
      (asympTestVector (k_a : ℂ) (fun n ↦ unitDir (θ n)) r) ≠ 0 := by
  let r₀ := shiftedPeakLocation k_b k_a r_star
  let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ •
    signalPhaseVector (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star
  let w := asympTestVector (k_a : ℂ) (fun n ↦ unitDir (θ n)) r
  intro hzero; rw [svdNoiseProjector_def, sub_eq_zero] at hzero
  have hw_eq : ∀ n : Fin N, Complex.exp (I * (k_a : ℂ) *
      (inner ℝ (unitDir (θ n)) (r - r₀) : ℂ)) = inner ℂ u₁ w := fun n ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v n) hzero
    rw [PiLp.smul_apply, smul_eq_mul, show u₁ n = asympTestVector (k_a : ℂ)
      (fun n ↦ unitDir (θ n)) r₀ n from congrArg (fun v ↦ v n)
      (asympTestVector_at_shiftedPeak k_b hk _ r_star).symm] at hc
    simp only [asympTestVector_apply] at hc
    rw [mul_left_comm _ _ (Complex.exp _)] at hc
    rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, mul_left_cancel₀
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'))
      hc, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have horth : ∀ n : Fin N,
      inner ℝ (unitDir (θ n) - unitDir (θ ⟨0, by omega⟩)) (r - r₀) = 0 := fun n ↦ by
    let d := unitDir (θ n) - unitDir (θ ⟨0, by omega⟩)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp
        (I * (k_a : ℂ) * (inner ℝ d (r - r₀) : ℂ)) = 1 by
      rw [inner_sub_left, Complex.ofReal_sub, mul_sub, Complex.exp_sub, hw_eq n,
        hw_eq ⟨0, by omega⟩, div_self (hw_eq ⟨0, by omega⟩ ▸ Complex.exp_ne_zero _)])
    have him : k_a * inner ℝ d (r - r₀) = (m : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, Complex.mul_im] using congrArg Complex.im hm
    have h2 : ‖d‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [norm_unitDir, norm_unitDir]; norm_num)
    have hlt : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← him, abs_mul]
      calc |k_a| * |inner ℝ d (r - r₀)| ≤ |k_a| * (2 * ‖r - r₀‖) := by
            gcongr; exact (abs_real_inner_le_norm _ _).trans (by gcongr)
        _ < |k_a| * (2 * (Real.pi / |k_a|)) := by gcongr
        _ = 2 * Real.pi := by field_simp [(abs_pos.mpr hk).ne']
    have hm0 : m = 0 := by
      rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at hlt
      rcases abs_lt.mp (by nlinarith [Real.pi_pos] : |(m : ℝ)| < 1) with ⟨ha, hb⟩
      have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩; omega
    rw [hm0, Int.cast_zero, zero_mul, mul_eq_zero] at him; exact him.resolve_left hk
  have hmem : r - r₀ ∈ Submodule.span ℝ
      (Set.range fun n : Fin N ↦ unitDir (θ n) - unitDir (θ ⟨0, by omega⟩)) := by
    rw [hspan]; trivial
  exact hne (sub_eq_zero.mp (inner_self_eq_zero.mp (Submodule.span_induction
    (p := fun x _ ↦ inner ℝ x (r - r₀) = 0)
    (fun _ hx ↦ by rcases hx with ⟨n, rfl⟩; exact horth n) (inner_zero_left _)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hmem)))

/-- Blow-up of `imagingFunctionSVD` at the shifted peak `shiftedPeakLocation k_b k_a r_star`. -/
theorem tendsto_imagingFunctionSVD_atTop {N : ℕ} (hN : 1 ≤ N) (k_b : ℝ) {k_a : ℝ}
    (hk : k_a ≠ 0) (θ : Fin N → ℝ) (r_star : PlaneVec)
    (hspan : Submodule.span ℝ
      (Set.range fun n : Fin N ↦ unitDir (θ n) - unitDir (θ ⟨0, by omega⟩)) = ⊤) :
    Tendsto (fun r ↦ imagingFunctionSVD k_b k_a (fun n ↦ unitDir (θ n)) r_star r)
      (𝓝[≠] (shiftedPeakLocation k_b k_a r_star)) atTop := by
  let r₀ := shiftedPeakLocation k_b k_a r_star
  let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ •
    signalPhaseVector (k_b : ℂ) (fun n ↦ unitDir (θ n)) r_star
  let g : PlaneVec → ℝ := fun r ↦
    ‖svdNoiseProjector u₁ (asympTestVector (k_a : ℂ) (fun n ↦ unitDir (θ n)) r)‖
  have hcont : Continuous g := by
    have : Continuous (fun r : PlaneVec ↦ asympTestVector (k_a : ℂ) (fun n ↦ unitDir (θ n)) r) :=
      by simp_rw [asympTestVector_def]; exact (PiLp.continuous_toLp (p := 2)
        (β := fun _ : Fin N ↦ ℂ)).comp (continuous_pi fun n ↦ by fun_prop)
    simp_rw [g, svdNoiseProjector_def]; fun_prop
  have hg0 : g r₀ = 0 := by
    dsimp [g, u₁, r₀]; rw [svdNoiseProjector_asympTestVector_at_shiftedPeak hN k_b hk _ r_star,
      norm_zero]
  have hgt : ∀ᶠ r in 𝓝[≠] r₀, 0 < g r := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r₀
      (div_pos Real.pi_pos (abs_pos.mpr hk))), self_mem_nhdsWithin] with r hr_ball hr_ne
    exact norm_pos_iff.mpr (svdNoiseProjector_asympTestVector_ne_zero_near hN k_b hk θ r_star
      hspan hr_ne (by simpa [Metric.mem_ball, dist_eq_norm] using hr_ball))
  have hten : Tendsto (fun r ↦ (g r)⁻¹) (𝓝[≠] r₀) atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(hg0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      hgt⟩)
  simpa only [imagingFunctionSVD_def, imagingFunction_def, g, u₁, r₀] using hten

/-- Blow-up of `imagingFunctionGram` at `shiftedPeakLocation k_b k_a r_star` for `3 ≤ N`
when `{unitDir (θ n) - unitDir (θ 0)}` spans `PlaneVec` (e.g. `unitDir ∘ θ` injective). -/
theorem tendsto_imagingFunctionGram_atTop {N : ℕ} (hN : 3 ≤ N) (k_b : ℝ) {k_a : ℝ}
    (hk : k_a ≠ 0) (θ : Fin N → ℝ) (r_star : PlaneVec)
    (hspan : Submodule.span ℝ
      (Set.range fun n : Fin N ↦ unitDir (θ n) - unitDir (θ ⟨0, by omega⟩)) = ⊤) :
    Tendsto (fun r ↦ imagingFunctionGram k_b k_a (fun n ↦ unitDir (θ n)) r_star r)
      (𝓝[≠] (shiftedPeakLocation k_b k_a r_star)) atTop := by
  have : (3 : ℝ) ≤ N := by exact_mod_cast hN
  simpa only [imagingFunctionGram_eq_mul_imagingFunctionSVD hN] using
    (tendsto_imagingFunctionSVD_atTop (by omega) k_b hk θ r_star hspan).const_mul_atTop
      (div_pos (by nlinarith) (by nlinarith))

/-- Blow-up of `imagingFunctionGram` at `shiftedPeakLocation k_b k_a r_star` for the uniform
circular antenna array `circularAngles N` when `3 ≤ N`. -/
theorem tendsto_imagingFunctionGram_circular_atTop {N : ℕ} (hN : 3 ≤ N) (k_b : ℝ) {k_a : ℝ}
    (hk : k_a ≠ 0) (r_star : PlaneVec) :
    Tendsto (fun r ↦ imagingFunctionGram k_b k_a (fun n ↦ unitDir (circularAngles N n)) r_star r)
      (𝓝[≠] (shiftedPeakLocation k_b k_a r_star)) atTop :=
  tendsto_imagingFunctionGram_atTop hN k_b hk (circularAngles N) r_star
    (span_unitDir_sub_eq_top hN (circularAngles N) (circularAngles_unitDir_injective N))

/-- For nonzero wavenumbers, the shifted peak lies at the origin iff `r_star = 0`. -/
theorem shiftedPeakLocation_eq_zero_iff {k_b k_a : ℝ} (hkb : k_b ≠ 0) (hka : k_a ≠ 0)
    (r_star : PlaneVec) :
    shiftedPeakLocation k_b k_a r_star = 0 ↔ r_star = 0 := by
  rw [shiftedPeakLocation_def, smul_eq_zero, div_eq_zero_iff]; simp [hkb, hka]

/-! ### 7. Source discrepancy counterexample and disproof theorems -/

/-- The Gram noise operator `I - (N - 1)^{-2} M M^*` is strictly distinct from the rank-1 SVD
noise projector `I - u_1 u_1^*` for `3 ≤ N`. -/
theorem gramNoiseOperator_ne_svdNoiseProjector {N : ℕ} (hN : 3 ≤ N) (k_b : ℝ)
    (θ : Fin N → PlaneVec) (r_star : PlaneVec) :
    let M := phaseScatteringMatrix (k_b : ℂ) θ r_star
    let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star
    ∃ w : EuclideanSpace ℂ (Fin N), gramNoiseOperator M w ≠ svdNoiseProjector u₁ w := by
  intro M u₁
  let e₀ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℂ))
  let w : EuclideanSpace ℂ (Fin N) := svdNoiseProjector u₁ e₀
  have hu : inner ℂ u₁ u₁ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_unitPhaseVector (by omega)]; norm_num
  have hproj : svdNoiseProjector u₁ w = w := by
    rw [svdNoiseProjector_def, show inner ℂ u₁ w = 0 by dsimp [w]; rw [svdNoiseProjector_def,
      inner_sub_right, inner_smul_right, hu, mul_one, sub_self], zero_smul, sub_zero]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have he₀ : e₀ = (inner ℂ u₁ e₀) • u₁ := sub_eq_zero.mp <| by
      simpa [w, svdNoiseProjector_def] using hw0
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v ⟨0, by omega⟩) he₀
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v ⟨1, by omega⟩) he₀
    rw [show e₀ ⟨0, by omega⟩ = 1 by simp [e₀], PiLp.smul_apply, smul_eq_mul] at h0
    rw [show e₀ ⟨1, by omega⟩ = 0 by simp [e₀,
      show (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ by simp], PiLp.smul_apply, smul_eq_mul] at h1
    have hu1 : u₁ ⟨1, by omega⟩ ≠ 0 := by
      simp only [u₁, PiLp.smul_apply, smul_eq_mul, signalPhaseVector_apply]
      exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (by exact_mod_cast (by omega : 0 < N))).ne')) (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp h1.symm).elim (fun hc ↦ by simp [hc] at h0) hu1
  refine ⟨w, fun heq ↦ ?_⟩
  rw [gramNoiseOperator_phaseScatteringMatrix_eq (by omega), hproj] at heq
  have hn := congrArg norm heq
  rw [norm_smul, Complex.norm_real, gramFactor_eq,
    Real.norm_of_nonneg (gramFactor_nonneg (by omega))] at hn
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlt : ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1) < 1 :=
    (div_lt_one (by nlinarith)).mpr (by nlinarith)
  nlinarith [norm_pos_iff.mpr hw_ne]

/-- For `3 ≤ N` and `‖J₀(ρ) + E‖ < 1`, the true SVD imaging function `imagingFunctionSVD`
strictly differs from the paper's prefactored formula `besselImagingExprGram`. -/
theorem imagingFunctionSVD_ne_besselImagingExprGram {N : ℕ} (hN : 3 ≤ N) (k_b k_a : ℝ)
    (θ : Fin N → ℝ) (r_star r : PlaneVec) {ρ φ : ℝ}
    (hpol : k_a • r - k_b • r_star = ρ • unitDir φ)
    (hden : ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ < 1) :
    imagingFunctionSVD k_b k_a (fun n ↦ unitDir (θ n)) r_star r ≠
      besselImagingExprGram ρ φ θ := by
  rw [imagingFunctionSVD_eq_besselImagingExprSVD (by omega) k_b k_a θ r_star r hpol,
    besselImagingExprSVD_def, besselImagingExprGram_def]
  have hs_pos : 0 < (Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) +
      besselSeriesRemainder ρ φ θ‖ ^ 2))⁻¹ := inv_pos.mpr (sqrt_one_sub_bessel_pos ρ φ θ hden)
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hgt1 : 1 < ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 - 2 * (N : ℝ)) :=
    (one_lt_div (by nlinarith)).mpr (by nlinarith)
  nlinarith

/-- Concrete `N = 3` counterexample showing
`imagingFunctionSVD = 3 / 2 ≠ 2 = besselImagingExprGram`. -/
theorem svd_vs_gram_counterexample_N3 :
    let θ : Fin 3 → ℝ := ![2 * Real.pi / 3, 4 * Real.pi / 3, 2 * Real.pi]
    let r_star : PlaneVec := unitDir 0
    let r : PlaneVec := (Real.pi + 1) • unitDir 0
    r_star ≠ 0 ∧ Function.Injective (fun n ↦ unitDir (θ n)) ∧
      imagingFunctionSVD 1 1 (fun n ↦ unitDir (θ n)) r_star r = 3 / 2 ∧
      besselImagingExprGram Real.pi 0 θ = 2 ∧
      imagingFunctionSVD 1 1 (fun n ↦ unitDir (θ n)) r_star r ≠
        besselImagingExprGram Real.pi 0 θ := by
  intro θ r_star r
  have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 ∧ Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 :=
    ⟨by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub]; norm_num,
     by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
       Real.sin_pi_div_three]⟩
  have h43 : Real.cos (4 * Real.pi / 3) = -1 / 2 ∧
      Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 :=
    ⟨by rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add]; norm_num,
     by rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add]; norm_num; ring⟩
  have hinj : Function.Injective (fun n ↦ unitDir (θ n)) := fun i j hij ↦ by
    have hx := congrArg (fun v : PlaneVec ↦ v 0) hij
    have hy := congrArg (fun v : PlaneVec ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [θ, h23.1, h23.2, h43.1, h43.2] at hx hy ⊢
    all_goals linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hpol : (1 : ℝ) • r - (1 : ℝ) • r_star = Real.pi • unitDir 0 := by
    simp [r, r_star, add_smul]
  have hsum : Complex.besselJ 0 (Real.pi : ℂ) + besselSeriesRemainder Real.pi 0 θ =
      (-1 - 2 * I) / 3 := by
    have hc := sum_cexp_sub_eq_besselSeries 1 1 θ r_star r hpol
    rw [Fin.sum_univ_three] at hc; simp only [hpol, real_inner_smul_right, inner_unitDir,
      sub_zero, show θ 0 = 2 * Real.pi / 3 from rfl, show θ 1 = 4 * Real.pi / 3 from rfl,
      show θ 2 = 2 * Real.pi from rfl, h23.1, h43.1, Real.cos_two_pi, mul_one, Nat.cast_ofNat]
      at hc
    rw [show I * ((Real.pi * (-1 / 2) : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 * I by push_cast; ring,
      Complex.exp_neg_pi_div_two_mul_I, show I * (Real.pi : ℂ) = (Real.pi : ℂ) * I by ring,
      Complex.exp_pi_mul_I] at hc
    exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm, ← hc]; ring)
  have hsqrt : Real.sqrt (1 - ‖Complex.besselJ 0 (Real.pi : ℂ) +
      besselSeriesRemainder Real.pi 0 θ‖ ^ 2) = 2 / 3 := by
    rw [show ‖Complex.besselJ 0 (Real.pi : ℂ) + besselSeriesRemainder Real.pi 0 θ‖ ^ 2 = 5 / 9 by
        rw [hsum, norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm,
          show (-1 - 2 * I : ℂ) = ((-1 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.normSq_add_mul_I]; norm_num,
      show (1 : ℝ) - 5 / 9 = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun h ↦ by simpa [r_star] using congrArg (fun v : PlaneVec ↦ v 0) h, hinj, ?_, ?_, ?_⟩
  · rw [imagingFunctionSVD_eq_besselImagingExprSVD (by decide) 1 1 θ r_star r hpol,
      besselImagingExprSVD_def, hsqrt]; norm_num
  · rw [besselImagingExprGram_def, hsqrt]; norm_num
  · rw [imagingFunctionSVD_eq_besselImagingExprSVD (by decide) 1 1 θ r_star r hpol,
      besselImagingExprSVD_def, besselImagingExprGram_def, hsqrt]; norm_num

/-- Refutation of the algebraic misprint `|1 - C|^2 = (N^2 - 2N) / (N^2 - 2N + 1)` at
`MUSIC.tex:369-370` (whereas `|1 - C|` itself equals that ratio). -/
theorem abs_one_sub_inv_sq_sq_ne_gramFactor {N : ℕ} (hN : 3 ≤ N) :
    let C : ℝ := (((N : ℝ) - 1) ^ 2)⁻¹
    |1 - C| = ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1) ∧
      |1 - C| ^ 2 ≠ ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1) := by
  intro C; have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hden : (N : ℝ) ^ 2 - 2 * (N : ℝ) + 1 ≠ 0 := by nlinarith
  have hsub : 1 - C = ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1) := by
    rw [show C = ((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1)⁻¹ by dsimp [C]; congr 1; ring,
      eq_div_iff hden, sub_mul, one_mul, inv_mul_cancel₀ hden]; ring
  have hpos : 0 < 1 - C := by rw [hsub]; exact gramFactor_pos hN
  have hlt : 1 - C < 1 := by rw [hsub, div_lt_one (by nlinarith)]; nlinarith
  exact ⟨(abs_of_pos hpos).trans hsub, by rw [← hsub]; nlinarith [abs_of_pos hpos]⟩

/-- For `3 ≤ N`, the phase scattering matrix `M` is surjective (all `N` singular values are
strictly positive), refuting the claim `W ∈ Range(K) ↔ r = r_star` (`MUSIC.tex:240`) for the
zero-diagonal matrix. -/
theorem asympTestVector_mem_range_phaseScatteringMatrix {N : ℕ} (hN : 3 ≤ N) (k_b k_a : ℝ)
    (θ : Fin N → PlaneVec) (r_star r : PlaneVec) :
    asympTestVector (k_a : ℂ) θ r ∈
      LinearMap.range (phaseScatteringMatrix (k_b : ℂ) θ r_star).toEuclideanLin := by
  let M := phaseScatteringMatrix (k_b : ℂ) θ r_star; let w := asympTestVector (k_a : ℂ) θ r
  let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star
  have hN1 : (N : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  let c : ℂ := ((N : ℂ) * ((N : ℂ) - 2)) / ((N : ℂ) - 1) ^ 2
  let y : EuclideanSpace ℂ (Fin N) := w - (c * inner ℂ u₁ w) • u₁
  refine ⟨applyMatrix Mᴴ y, ?_⟩
  have hu : inner ℂ u₁ u₁ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_unitPhaseVector (by omega)]; norm_num
  rw [show M.toEuclideanLin (applyMatrix Mᴴ y) = applyMatrix (M * Mᴴ) y by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, applyMatrix_def, Matrix.mulVec_mulVec],
    applyMatrix_phaseGram (by omega), show inner ℂ u₁ y = (((N : ℂ) - 1) ^ 2)⁻¹ * inner ℂ u₁ w
      by dsimp [y]; rw [inner_sub_right, inner_smul_right, hu, mul_one]; dsimp [c]; field_simp
          [hN1]; ring]
  change y + ((N : ℂ) * ((N : ℂ) - 2)) • (((((N : ℂ) - 1) ^ 2)⁻¹ * inner ℂ u₁ w) • u₁) = w
  rw [smul_smul, show ((N : ℂ) * ((N : ℂ) - 2)) * ((((N : ℂ) - 1) ^ 2)⁻¹ * inner ℂ u₁ w) =
      c * inner ℂ u₁ w by dsimp [c]; ring]; dsimp [y]; abel

end Papers.arxiv_2307_05331
