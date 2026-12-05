module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.Defs

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Quadratic Forms, Rescale–Shift, and Fisher–Bingham Identities (`Eqs. (1), (4)–(6)`)

Formalizes the structural representations from Section 1 of `arXiv:2305.07434v1`
(`Univariate_integral_reduced.tex`):

* Equation `(1)` (`eqn:gen:rep`): independent multivariate Gaussian block representation of
  `chiSquaredLinCombMeasure`.
* Equation `(4)` (`eqn:property:rescale`): rescale-and-shift identity for
  `chiSquaredLinCombPDFReal`.
* Equations `(5)–(6)` (`eqn:dens:FBnc`, `eqn:dens:sph_nc`): Fisher–Bingham and Bingham normalizing
  constant expressions on `S^{∑ n_i - 1}`, plus the counterexample to the literal `S^{p-1}` print
  in Equation `(5)`.

## Main declarations

* `Papers.«arxiv-2305.07434».gaussianBlockMean`,
  `Papers.«arxiv-2305.07434».norm_gaussianBlockMean`,
  `Papers.«arxiv-2305.07434».gaussianBlockCov_eq`
* `Papers.«arxiv-2305.07434».chiSquaredLinCombMeasure_eq_sum_norm_sq_indep_gaussian`,
  `Papers.«arxiv-2305.07434».chiSquaredLinCombMeasure_eq_gaussian_quadratic_form`
* `Papers.«arxiv-2305.07434».chiSquaredLinCombPDFReal_rescale_shift`,
  `Papers.«arxiv-2305.07434».chiSquaredLinCombPDFReal_rescale`
* `Papers.«arxiv-2305.07434».chiSquaredLinCombPDFReal_eq_fisherBingham_sph_nc`,
  `Papers.«arxiv-2305.07434».fisherBinghamConst_eq_chiSquaredLinCombPDFReal_one`,
  `Papers.«arxiv-2305.07434».binghamConst_eq_chiSquaredLinCombPDFReal_one`,
  `Papers.«arxiv-2305.07434».fisherBinghamConst_shift_eq_chiSquaredLinCombPDFReal_one`,
  `Papers.«arxiv-2305.07434».fisherBingham_eq_five_literal_sphere_counterexample`

## Source correspondence

* `Univariate_integral_reduced.tex:274-280` (`eqn:gen:rep`)
* `Univariate_integral_reduced.tex:366-396` (`eqn:property:rescale`, `eqn:dens:FBnc`,
  `eqn:dens:sph_nc`)

## Formalization notes

* Equation `(5)` (`Univariate_integral_reduced.tex:381`) writes `d_{\mathcal{S}^{p-1}}(x)` on an
  integral over `\mathcal{S}^{\sum n_i - 1}` (corrected in line 384 and in the proved theorem;
  refuted at `p = 1, n = ![2], θ = ![1], γ = 0`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2305_07434

/-! ### 1. Gaussian Quadratic-Form Representation (`eqn:gen:rep`) -/

section GaussianQuadraticForm

private lemma diag_inv {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (hf : ∀ a, f a ≠ 0) :
    (Matrix.diagonal f)⁻¹ = Matrix.diagonal fun a ↦ (f a)⁻¹ :=
  Matrix.inv_eq_right_inv (by ext p q; by_cases h : p = q <;> simp [Matrix.one_apply, h, hf])

private lemma diag_add_smul_one {α : Type*} [DecidableEq α] (f : α → ℝ) (c : ℝ) :
    Matrix.diagonal (fun p ↦ f p + c) = Matrix.diagonal f + c • (1 : Matrix α α ℝ) := by
  ext p q; by_cases h : p = q <;> simp [h]

/-- Mean vector `γ / (2 * θ * √n) • 1` in `EuclideanSpace ℝ (Fin n)` for a Gaussian block
of dimension `n` (`Univariate_integral_reduced.tex:279`). -/
def gaussianBlockMean {n : ℕ} (θ γ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ : Fin n ↦ γ / (2 * θ * Real.sqrt n)

/-- Unfolding lemma for `gaussianBlockMean`. -/
theorem gaussianBlockMean_def {n : ℕ} (θ γ : ℝ) :
    gaussianBlockMean (n := n) θ γ =
      WithLp.toLp 2 fun _ : Fin n ↦ γ / (2 * θ * Real.sqrt n) := by
  rw [gaussianBlockMean]

/-- Euclidean norm of the block mean `gaussianBlockMean θ γ` equals `|γ| / (2 * θ)` for `n > 0`
and `θ > 0`. -/
theorem norm_gaussianBlockMean {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : 0 < θ) (γ : ℝ) :
    ‖gaussianBlockMean (n := n) θ γ‖ = |γ| / (2 * θ) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (div_nonneg (abs_nonneg γ) (by positivity)),
    gaussianBlockMean_def, EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), sq_abs]
  field_simp [hθ.ne', (Nat.cast_pos.mpr hn).ne']

/-- Diagonal block covariance `(2⁻¹) • (diag θ)⁻¹` equals `(2 * θ)⁻¹ • I`. -/
theorem gaussianBlockCov_eq (n : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    (2 : ℝ)⁻¹ • (Matrix.diagonal fun _ : Fin n ↦ θ)⁻¹ =
      (2 * θ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [diag_inv _ (fun _ ↦ hθ)]
  ext i j; by_cases hij : i = j <;> simp [hij]; ring

private lemma scaledNoncentralChiSqMeasure_eq_map_norm_sq_gaussian {θ : ℝ} (hθ : 0 < θ)
    {n : ℕ} (hn : 0 < n) (γ : ℝ) :
    scaledNoncentralChiSqMeasure (2 * θ)⁻¹ (n : ℝ)
        ⟨γ ^ 2 / (2 * θ), div_nonneg (sq_nonneg γ) (mul_pos two_pos hθ).le⟩ =
      (multivariateGaussian (gaussianBlockMean (n := n) θ γ)
        ((2 * θ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))).map fun y ↦ ‖y‖ ^ 2 := by
  let l₀ : ℝ≥0 := ⟨γ ^ 2 / (2 * θ), div_nonneg (sq_nonneg γ) (mul_pos two_pos hθ).le⟩
  change scaledNoncentralChiSqMeasure (2 * θ)⁻¹ (n : ℝ) l₀ = _
  have h1 :
      chiSquaredLinCombMeasure (fun _ : Fin 1 ↦ θ) (fun _ ↦ (n : ℝ)) (fun _ ↦ l₀) = _ :=
    chiSquaredLinCombMeasure_eq_map_norm_sq_gaussian
      (ι := Fin 1) (fun _ ↦ hθ) (fun _ ↦ hn) (fun _ ↦ γ)
  have : IsProbabilityMeasure (scaledNoncentralChiSqMeasure (2 * θ)⁻¹ (n : ℝ) l₀) :=
    isProbabilityMeasure_scaledNoncentralChiSqMeasure _ (Nat.cast_nonneg n) _
  rw [chiSquaredLinCombMeasure_def,
    show (fun x : Fin 1 → ℝ ↦ ∑ i, x i) = Function.eval 0 from funext fun x ↦ by simp,
    (MeasureTheory.measurePreserving_eval _ 0).map_eq] at h1
  let m₀ : EuclideanSpace ℝ (Σ _ : Fin 1, Fin n) :=
    WithLp.toLp 2 fun _ ↦ γ / (2 * θ * Real.sqrt n)
  let S₀ : Matrix (Σ _ : Fin 1, Fin n) (Σ _ : Fin 1, Fin n) ℝ :=
    (2 : ℝ)⁻¹ • (Matrix.diagonal fun _ : Σ _ : Fin 1, Fin n ↦ θ)⁻¹
  have hS₀ : S₀.PosSemidef :=
    ((Matrix.PosDef.diagonal fun _ ↦ hθ).inv.smul (by norm_num : (0 : ℝ) < 2⁻¹)).posSemidef
  let f : Fin n → (Σ _ : Fin 1, Fin n) := fun k ↦ ⟨0, k⟩
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian m₀ hS₀ f
  have hS_eq : S₀.submatrix f f = (2 * θ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hinv := diag_inv (fun _ : Σ _ : Fin 1, Fin n ↦ θ) (fun _ ↦ hθ.ne')
    ext i j; by_cases hij : i = j
    · subst hij; simp [S₀, f, hinv]; ring
    · simp [S₀, f, hinv, hij, show f i ≠ f j from fun h ↦ hij (by simpa [f] using h)]
  rw [show (WithLp.toLp 2 fun k : Fin n ↦ m₀ (f k)) = gaussianBlockMean (n := n) θ γ from
    (gaussianBlockMean_def θ γ).symm, hS_eq] at hmap
  rw [h1, ← hmap, Measure.map_map (by fun_prop) (by fun_prop)]
  exact congrArg (Measure.map · (multivariateGaussian m₀ S₀)) (funext fun x ↦ by
    simp [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma, f])

/-- **Equation (1) (`eqn:gen:rep`)**: representation of `chiSquaredLinCombMeasure` with integer
degrees `n` and noncentralities `γ^2 / (2θ)` as the sum of squared Euclidean norms of `p`
independent multivariate normal blocks `Y_i ~ N_{n_i}(m_i, (2θ_i)⁻¹ I_{n_i})` with mean-block
norm `‖m_i‖ = |γ_i| / (2θ_i)` (`Univariate_integral_reduced.tex:275-279`). -/
theorem chiSquaredLinCombMeasure_eq_sum_norm_sq_indep_gaussian {ι : Type*} [Fintype ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ) :
    chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
        (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩) =
      (Measure.pi fun i : ι ↦
        multivariateGaussian (gaussianBlockMean (n := n i) (θ i) (γ i))
          ((2 * θ i)⁻¹ • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ))).map
        fun Y ↦ ∑ i : ι, ‖Y i‖ ^ 2 := by
  classical
  let l : ι → ℝ≥0 :=
    fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩
  let P := fun i : ι ↦ multivariateGaussian (gaussianBlockMean (n := n i) (θ i) (γ i))
    ((2 * θ i)⁻¹ • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ))
  change chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ)) l =
    (Measure.pi P).map fun Y ↦ ∑ i : ι, ‖Y i‖ ^ 2
  have : ∀ i : ι, SigmaFinite ((P i).map fun y ↦ ‖y‖ ^ 2) := fun i ↦ by
    have : IsProbabilityMeasure ((P i).map fun y ↦ ‖y‖ ^ 2) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    infer_instance
  rw [chiSquaredLinCombMeasure_def,
    show (fun Y : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) ↦ ∑ i, ‖Y i‖ ^ 2) =
      (fun x : ι → ℝ ↦ ∑ i, x i) ∘ fun Y i ↦ ‖Y i‖ ^ 2 from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.pi_map_pi fun i ↦
      (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin (n i)) ↦ ‖y‖ ^ 2).aemeasurable]
  exact congrArg (Measure.map _) (congrArg Measure.pi (funext fun i ↦ by
    simpa [l, P] using scaledNoncentralChiSqMeasure_eq_map_norm_sq_gaussian (hθ i) (hn i) (γ i)))

/-- Joint multivariate Gaussian representation of `chiSquaredLinCombMeasure` matching
`chiSquaredLinCombMeasure_eq_map_norm_sq_gaussian` together with the block covariance identity
`(2⁻¹) • A⁻¹` on `Σ i : ι, Fin (n i)` (`Univariate_integral_reduced.tex:275-279`). -/
theorem chiSquaredLinCombMeasure_eq_gaussian_quadratic_form {ι : Type*} [Fintype ι]
    [DecidableEq ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    (γ : ι → ℝ) :
    chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
        (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩) =
      (multivariateGaussian
        (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦ γ p.1 / (2 * θ p.1 * Real.sqrt (n p.1)))
        ((2 : ℝ)⁻¹ • (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ θ p.1)⁻¹)).map
        fun y ↦ ‖y‖ ^ 2 :=
  chiSquaredLinCombMeasure_eq_map_norm_sq_gaussian hθ hn γ

end GaussianQuadraticForm

/-! ### 2. Rescale and Shift Property (`eqn:property:rescale`) -/

section RescaleAndShift

/-- **Equation (4) (`eqn:property:rescale`)**: exact rescale-and-shift identity relating
`chiSquaredLinCombPDFReal θ n γ s` at `s > 0` to `f_{s(θ - c), sγ^2, n}(1)` for any real shift `c`
satisfying `∀ i, c < θ i` (`Univariate_integral_reduced.tex:369`). -/
theorem chiSquaredLinCombPDFReal_rescale_shift {ι : Type*} [Fintype ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {s : ℝ} (hs : 0 < s) {c : ℝ} (hc : ∀ i, c < θ i) :
    chiSquaredLinCombPDFReal θ n γ s =
      (Real.exp (-s * c) / s) *
        chiSquaredLinCombPDFReal (fun i ↦ s * (θ i - c)) n (fun i ↦ Real.sqrt s * γ i) 1 *
        (∏ i : ι, (θ i / (θ i - c)) ^ ((n i : ℝ) / 2)) *
        Real.exp (∑ i : ι, (γ i ^ 2 / (4 * (θ i - c)) - γ i ^ 2 / (4 * θ i))) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [chiSquaredLinCombPDFReal_def, not_nonempty_iff.mpr hι]
  · have hθc_pos : ∀ i : ι, 0 < θ i - c := fun i ↦ sub_pos.mpr (hc i)
    have hθc : ∀ i : ι, 0 < s * (θ i - c) := fun i ↦ mul_pos hs (hθc_pos i)
    rw [chiSquaredLinCombPDFReal_eq_fisherBinghamConst hθ hn γ hs,
      chiSquaredLinCombPDFReal_eq_fisherBinghamConst hθc hn _ one_pos]
    let κ := Σ i : ι, Fin (n i)
    have hmat : (Matrix.diagonal fun p : κ ↦ s * θ p.1) =
        (Matrix.diagonal fun p : κ ↦ s * (θ p.1 - c)) + (s * c) • (1 : Matrix κ κ ℝ) := by
      rw [← diag_add_smul_one]; congr 1; funext p; ring
    have hmat1 : (Matrix.diagonal fun p : κ ↦ 1 * (s * (θ p.1 - c))) =
        Matrix.diagonal fun p : κ ↦ s * (θ p.1 - c) := by simp only [one_mul]
    have hvec1 : (WithLp.toLp 2 fun p : κ ↦
        Real.sqrt 1 * (Real.sqrt s * γ p.1) / Real.sqrt (n p.1)) =
        WithLp.toLp 2 fun p : κ ↦ Real.sqrt s * γ p.1 / Real.sqrt (n p.1) := by ext p; simp
    rw [hmat, fisherBinghamConst_add_smul_one, hmat1, hvec1]
    have hprod_split : (∏ i : ι, (s * (θ i - c)) ^ ((n i : ℝ) / 2)) =
        s ^ ((∑ i : ι, (n i : ℝ)) / 2) * ∏ i : ι, (θ i - c) ^ ((n i : ℝ) / 2) := by
      rw [Finset.sum_div, Real.rpow_sum_of_pos hs, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ Real.mul_rpow hs.le (hθc_pos i).le
    have hprod_theta : (∏ i : ι, (θ i - c) ^ ((n i : ℝ) / 2)) *
        (∏ i : ι, (θ i / (θ i - c)) ^ ((n i : ℝ) / 2)) = ∏ i : ι, θ i ^ ((n i : ℝ) / 2) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Real.div_rpow (hθ i).le (hθc_pos i).le]
        field_simp [(Real.rpow_pos_of_pos (hθc_pos i) _).ne']
    have hexp_shift :
        Real.exp (-∑ i : ι, (Real.sqrt s * γ i) ^ 2 / (4 * (s * (θ i - c)))) *
          Real.exp (∑ i : ι, (γ i ^ 2 / (4 * (θ i - c)) - γ i ^ 2 / (4 * θ i))) =
        Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i)) := by
      rw [← Real.exp_add]; congr 1
      have hsq : ∀ i : ι, (Real.sqrt s * γ i) ^ 2 / (4 * (s * (θ i - c))) =
          γ i ^ 2 / (4 * (θ i - c)) := fun i ↦ by
        rw [mul_pow, Real.sq_sqrt hs.le]; field_simp [hs.ne']
      simp_rw [hsq, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hs_pow : s⁻¹ * s ^ ((∑ i : ι, (n i : ℝ)) / 2) =
        s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_neg_one, mul_comm]
    rw [hprod_split, Real.one_rpow, ← hs_pow, ← hprod_theta, ← hexp_shift,
      show -s * c = -(s * c) by ring]; ring

/-- Pure rescaling specialization (`c = 0`) of Equation (4) (`eqn:property:rescale`). -/
theorem chiSquaredLinCombPDFReal_rescale {ι : Type*} [Fintype ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal θ n γ s =
      s⁻¹ * chiSquaredLinCombPDFReal (fun i ↦ s * θ i) n (fun i ↦ Real.sqrt s * γ i) 1 := by
  simpa [div_self (hθ _).ne'] using chiSquaredLinCombPDFReal_rescale_shift hθ hn γ hs (c := 0) hθ

end RescaleAndShift

/-! ### 3. Fisher–Bingham Spherical Representations (`eqn:dens:FBnc`, `eqn:dens:sph_nc`) -/

section FisherBinghamSpherical

/-- **Equation (6) (`eqn:dens:sph_nc`)**: Fisher–Bingham normalizing-constant representation of
`chiSquaredLinCombPDFReal θ n γ s` on `S^{∑ n_i - 1}` for `s > 0`
(`Univariate_integral_reduced.tex:393`). -/
theorem chiSquaredLinCombPDFReal_eq_fisherBingham_sph_nc {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    (γ : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal θ n γ s =
      ((∏ i : ι, θ i ^ ((n i : ℝ) / 2)) * Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i)) /
        (2 * Real.pi ^ ((∑ i : ι, (n i : ℝ)) / 2))) *
        s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) *
        fisherBinghamConst
          (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ s * θ p.1)
          (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
            Real.sqrt s * γ p.1 / Real.sqrt (n p.1)) := by
  rw [chiSquaredLinCombPDFReal_eq_fisherBinghamConst hθ hn γ hs, Real.rpow_neg Real.pi_pos.le]; ring

/-- **Equation (5) (`eqn:dens:FBnc`)**: Fisher–Bingham normalizing constant on `S^{∑ n_i - 1}`
expressed in terms of the density at `s = 1` (`Univariate_integral_reduced.tex:380-384`). -/
theorem fisherBinghamConst_eq_chiSquaredLinCombPDFReal_one {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    (γ : ι → ℝ) :
    fisherBinghamConst
        (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ θ p.1)
        (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦ γ p.1 / Real.sqrt (n p.1)) =
      2 * Real.pi ^ ((∑ i : ι, (n i : ℝ)) / 2) *
        (Real.exp (∑ i : ι, γ i ^ 2 / (4 * θ i)) / ∏ i : ι, θ i ^ ((n i : ℝ) / 2)) *
        chiSquaredLinCombPDFReal θ n γ 1 := by
  have h := chiSquaredLinCombPDFReal_eq_fisherBingham_sph_nc hθ hn γ one_pos
  rw [show (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ 1 * θ p.1) =
      Matrix.diagonal fun p ↦ θ p.1 by simp only [one_mul],
    show (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
      Real.sqrt 1 * γ p.1 / Real.sqrt (n p.1)) =
      WithLp.toLp 2 fun p ↦ γ p.1 / Real.sqrt (n p.1) by ext p; simp,
    Real.one_rpow, mul_one] at h
  have hpi : 2 * Real.pi ^ ((∑ i : ι, (n i : ℝ)) / 2) ≠ 0 := by positivity
  have hprod : (∏ i : ι, θ i ^ ((n i : ℝ) / 2)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hθ i) _).ne'
  rw [h, Real.exp_neg]; field_simp [hpi, hprod]

/-- Centered Bingham specialization (`γ = 0`) of Equation (5) (`eqn:dens:FBnc`). -/
theorem binghamConst_eq_chiSquaredLinCombPDFReal_one {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) :
    binghamConst (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ θ p.1) =
      2 * Real.pi ^ ((∑ i : ι, (n i : ℝ)) / 2) *
        (1 / ∏ i : ι, θ i ^ ((n i : ℝ) / 2)) *
        chiSquaredLinCombPDFReal θ n 0 1 := by
  have h := fisherBinghamConst_eq_chiSquaredLinCombPDFReal_one hθ hn 0
  rw [show (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦ (0 : ι → ℝ) p.1 / Real.sqrt (n p.1)) = 0
    from by ext p; simp, ← binghamConst_def] at h
  simpa using h

/-- Shifted Equation (5) (`Univariate_integral_reduced.tex:396`): allowing non-positive `θ` by
shifting by `c` with `∀ i, 0 < θ i + c`. -/
theorem fisherBinghamConst_shift_eq_chiSquaredLinCombPDFReal_one {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (θ : ι → ℝ) {c : ℝ} (hc : ∀ i, 0 < θ i + c)
    {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ) :
    fisherBinghamConst
        (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ θ p.1)
        (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦ γ p.1 / Real.sqrt (n p.1)) =
      Real.exp c * (2 * Real.pi ^ ((∑ i : ι, (n i : ℝ)) / 2) *
        (Real.exp (∑ i : ι, γ i ^ 2 / (4 * (θ i + c))) /
          ∏ i : ι, (θ i + c) ^ ((n i : ℝ) / 2)) *
        chiSquaredLinCombPDFReal (fun i ↦ θ i + c) n γ 1) := by
  have hfb := fisherBinghamConst_add_smul_one
    (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ θ p.1)
    (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦ γ p.1 / Real.sqrt (n p.1)) c
  rw [← diag_add_smul_one, fisherBinghamConst_eq_chiSquaredLinCombPDFReal_one hc hn γ] at hfb
  have hmul := congrArg (Real.exp c * ·) hfb
  dsimp only at hmul
  rw [← mul_assoc (Real.exp c) (Real.exp (-c)), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_mul] at hmul
  exact hmul.symm

/-- Concrete disproof showing the literal `d_{\mathcal{S}^{p-1}}` sphere measure printed in
Equation (5) (`Univariate_integral_reduced.tex:381`) disagrees with the right-hand side at
`p = 1, n = ![2], θ = ![1], γ = 0` (`2 * exp (-1) ≠ 2 * π * exp (-1)`). -/
theorem fisherBingham_eq_five_literal_sphere_counterexample :
    binghamConst (Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℝ)) ≠
      2 * Real.pi ^ (((![2] : Fin 1 → ℕ) 0 : ℝ) / 2) *
        (1 / (1 : ℝ) ^ (((![2] : Fin 1 → ℕ) 0 : ℝ) / 2)) *
        chiSquaredLinCombPDFReal (fun _ : Fin 1 ↦ (1 : ℝ)) ![2] 0 1 := by
  have hL : binghamConst (Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℝ)) = 2 * Real.exp (-1) := by
    have hdiag : (Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℝ)) =
        (0 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • 1 := by ext i j; fin_cases i; fin_cases j; simp
    rw [hdiag, binghamConst_add_smul_one, binghamConst_zero,
      TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    norm_num [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    rw [ENNReal.toReal_ofReal (by positivity)]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hR : 2 * Real.pi ^ (((![2] : Fin 1 → ℕ) 0 : ℝ) / 2) *
        (1 / (1 : ℝ) ^ (((![2] : Fin 1 → ℕ) 0 : ℝ) / 2)) *
        chiSquaredLinCombPDFReal (fun _ : Fin 1 ↦ (1 : ℝ)) ![2] 0 1 =
      2 * Real.pi * Real.exp (-1) := by
    rw [chiSquaredLinCombPDFReal_fin_one_two_zero one_pos one_pos]; norm_num
  rw [hL, hR]; intro hEq
  linarith [Real.two_le_pi, mul_right_cancel₀ (Real.exp_pos (-1)).ne' hEq]

end FisherBinghamSpherical

end Papers.arxiv_2305_07434
