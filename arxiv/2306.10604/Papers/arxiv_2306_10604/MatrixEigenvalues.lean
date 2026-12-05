module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivana Pultarova, "Generalized spectrum of
   second order differential operators: 3D problems", arXiv:2306.10604,
   https://arxiv.org/abs/2306.10604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2306_10604.MatrixOperatorSetup
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Pointwise Eigenvalues and Uniform Ellipticity for 3 × 3 Matrix Conductivities

This module bridges pointwise symmetric and positive-definite `3 × 3` matrix conductivities
`K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ` with `TauCeti.PDE.UniformlyEllipticOn` and
`IsEssBoundedMatrixCoeff` for `Papers.«arxiv-2306.10604».MatrixOperatorSetup`.

## Main declarations

* `Papers.«arxiv-2306.10604».matrixEigenvalue`: the `i`-th real eigenvalue of the symmetric part
  `(K x + (K x)ᵀ) / 2` of `K x`.
* `Papers.«arxiv-2306.10604».matrixEigenvalue_eq_isHermitian_eigenvalues`,
  `Papers.«arxiv-2306.10604».matrixEigenvalue_mem_spectrum_real`,
  `Papers.«arxiv-2306.10604».exists_matrixEigenvalue_eq_of_mem_spectrum_real`,
  `Papers.«arxiv-2306.10604».iUnion_matrixEigenvalue_image_eq_spectrum`,
  `Papers.«arxiv-2306.10604».iUnion_matrixEigenvalue_diagMatrix_eq`: spectral characterization of
  symmetric and diagonal conductivities.
* `Papers.«arxiv-2306.10604».continuousOn_matrixEigenvalue`,
  `Papers.«arxiv-2306.10604».continuousAt_matrixEigenvalue`,
  `Papers.«arxiv-2306.10604».isSymm_closure_of_isSymm_open`: continuity of pointwise eigenvalues and
  propagation of symmetry to `closure Ω`.
* `Papers.«arxiv-2306.10604».dotProduct_symm_mulVec_bounds`,
  `Papers.«arxiv-2306.10604».isEssBoundedMatrixCoeff_of_uniformlyEllipticOn`,
  `Papers.«arxiv-2306.10604».matrixEigenvalue_bounds_of_uniformlyEllipticOn`,
  `Papers.«arxiv-2306.10604».uniformlyEllipticOn_closure_of_posDef_continuousOn`: Rayleigh-quotient
  bounds and uniform ellipticity on `closure Ω` for continuous positive-definite conductivities.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal

/-- Pointwise `i`-th real eigenvalue of the symmetric part `(K x + (K x)ᵀ) / 2` of a `3 × 3`
real matrix conductivity `K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ`. When `K x` is symmetric, this
equals the `i`-th eigenvalue of `K x`. -/
def matrixEigenvalue (K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) (x : Euclid3) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr
    (TauCeti.PDE.coefficientSymmetricPart_isSymm (K x))).eigenvalues i

/-- For a symmetric matrix `K x`, `matrixEigenvalue K i x` agrees with the `i`-th Hermitian
eigenvalue of `K x`. -/
theorem matrixEigenvalue_eq_isHermitian_eigenvalues
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {x : Euclid3} (hKx : (K x).IsSymm) (i : Fin 3) :
    matrixEigenvalue K i x = (Matrix.isHermitian_iff_isSymm.mpr hKx).eigenvalues i := by
  have h1 := Matrix.isHermitian_iff_isSymm.mpr (TauCeti.PDE.coefficientSymmetricPart_isSymm (K x))
  have h2 := Matrix.isHermitian_iff_isSymm.mpr hKx
  exact congrFun ((Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff (hA := h1) (hB := h2)).mpr
    (congrArg Matrix.charpoly (TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hKx))) i

/-- Each pointwise eigenvalue of a symmetric matrix `K x` belongs to `spectrum ℝ (K x)`. -/
theorem matrixEigenvalue_mem_spectrum_real
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {x : Euclid3} (hKx : (K x).IsSymm) (i : Fin 3) :
    matrixEigenvalue K i x ∈ spectrum ℝ (K x) := by
  rw [matrixEigenvalue_eq_isHermitian_eigenvalues hKx i]
  exact (Matrix.isHermitian_iff_isSymm.mpr hKx).eigenvalues_mem_spectrum_real i

/-- Every element of `spectrum ℝ (K x)` for symmetric `K x` is realized as
`matrixEigenvalue K i x` for some `i : Fin 3`. -/
theorem exists_matrixEigenvalue_eq_of_mem_spectrum_real
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {x : Euclid3} (hKx : (K x).IsSymm)
    {r : ℝ} (hr : r ∈ spectrum ℝ (K x)) :
    ∃ i : Fin 3, matrixEigenvalue K i x = r := by
  rw [(Matrix.isHermitian_iff_isSymm.mpr hKx).spectrum_real_eq_range_eigenvalues] at hr
  obtain ⟨i, rfl⟩ := hr
  exact ⟨i, matrixEigenvalue_eq_isHermitian_eigenvalues hKx i⟩

/-- For a field `K` that is pointwise symmetric on `s`, the union of the eigenvalue images over `s`
equals the union of the real spectra `{r | ∃ x ∈ s, r ∈ spectrum ℝ (K x)}`. -/
theorem iUnion_matrixEigenvalue_image_eq_spectrum
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {s : Set Euclid3}
    (hK_symm : ∀ x ∈ s, (K x).IsSymm) :
    (⋃ i : Fin 3, matrixEigenvalue K i '' s) =
      {r : ℝ | ∃ x ∈ s, r ∈ spectrum ℝ (K x)} := by
  ext r
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨x, hx, matrixEigenvalue_mem_spectrum_real (hK_symm x hx) i⟩
  · rintro ⟨x, hx, hr⟩
    obtain ⟨i, hi⟩ := exists_matrixEigenvalue_eq_of_mem_spectrum_real (hK_symm x hx) hr
    exact ⟨i, x, hx, hi⟩

private theorem spectrum_real_diagMatrix (κ : Fin 3 → Euclid3 → ℝ) (x : Euclid3) :
    spectrum ℝ (diagMatrix κ x) = Set.range (fun i ↦ κ i x) := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr (diagMatrix_isSymm κ x)
  ext r
  rw [hH.spectrum_real_eq_range_eigenvalues]
  have hmem : r ∈ Set.range hH.eigenvalues ↔
      (r : ℝ) ∈ Multiset.map (RCLike.ofReal ∘ hH.eigenvalues) Finset.univ.val := by
    simp only [Set.mem_range, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, true_and, eq_comm]
  rw [hmem, ← hH.roots_charpoly_eq_eigenvalues]
  have hdiag : diagMatrix κ x = Matrix.diagonal (fun i ↦ κ i x) := by
    ext i j; simp [Matrix.diagonal_apply]
  have hcp : (diagMatrix κ x).charpoly = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (κ i x)) := by
    rw [hdiag]; exact Matrix.charpoly_diagonal (fun i ↦ κ i x)
  rw [hcp, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (κ i x))]
  simp only [Polynomial.roots_X_sub_C, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ,
    Multiset.mem_singleton, true_and, Set.mem_range, eq_comm]

/-- For a diagonal conductivity `diagMatrix κ`, the union of the pointwise eigenvalue images over
`s` coincides with `⋃ i : Fin 3, κ i '' s`. -/
theorem iUnion_matrixEigenvalue_diagMatrix_eq
    (κ : Fin 3 → Euclid3 → ℝ) (s : Set Euclid3) :
    (⋃ i : Fin 3, matrixEigenvalue (diagMatrix κ) i '' s) = ⋃ i : Fin 3, κ i '' s := by
  rw [iUnion_matrixEigenvalue_image_eq_spectrum (fun x _ ↦ diagMatrix_isSymm κ x)]
  ext r
  simp only [Set.mem_ofPred_eq, spectrum_real_diagMatrix, Set.mem_range, Set.mem_iUnion,
    Set.mem_image]
  exact ⟨fun ⟨x, hx, i, h⟩ ↦ ⟨i, x, hx, h⟩, fun ⟨i, x, hx, h⟩ ↦ ⟨x, hx, i, h⟩⟩

private theorem continuous_symmPartEigenvalue (i : Fin 3) :
    Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      (Matrix.isHermitian_iff_isSymm.mpr
        (TauCeti.PDE.coefficientSymmetricPart_isSymm A)).eigenvalues i) := by
  have hsymm : Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      TauCeti.PDE.coefficientSymmetricPart A) := by
    refine continuous_matrix fun r c ↦ ?_
    simp_rw [TauCeti.PDE.coefficientSymmetricPart_apply]
    exact ((continuous_apply_apply r c).add (continuous_apply_apply c r)).div_const 2
  have hsub : Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      (⟨TauCeti.PDE.coefficientSymmetricPart A,
        Matrix.isHermitian_iff_isSymm.mpr (TauCeti.PDE.coefficientSymmetricPart_isSymm A)⟩ :
        {M : Matrix (Fin 3) (Fin 3) ℝ // M.IsHermitian})) :=
    hsymm.subtype_mk _
  exact ((continuous_apply i).comp Matrix.continuous_eigenvalues).comp hsub

/-- Pointwise eigenvalues of `K` vary continuously on `s` whenever `K` is continuous on `s`. -/
theorem continuousOn_matrixEigenvalue
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {s : Set Euclid3}
    (hcont : ContinuousOn K s) (i : Fin 3) :
    ContinuousOn (matrixEigenvalue K i) s :=
  (continuous_symmPartEigenvalue i).comp_continuousOn hcont

/-- Pointwise eigenvalues of `K` are continuous at `x₀` whenever `K` is continuous at `x₀`. -/
theorem continuousAt_matrixEigenvalue
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {x₀ : Euclid3}
    (hcont : ContinuousAt K x₀) (i : Fin 3) :
    ContinuousAt (matrixEigenvalue K i) x₀ :=
  (continuous_symmPartEigenvalue i).continuousAt.comp hcont

/-- If `K` is pointwise symmetric on `Ω` and continuous on `closure Ω`, then `K` is pointwise
symmetric on `closure Ω`. -/
theorem isSymm_closure_of_isSymm_open
    {Ω : Opens Euclid3} {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm)
    (hcont : ContinuousOn K (closure (Ω : Set Euclid3))) :
    ∀ x ∈ closure (Ω : Set Euclid3), (K x).IsSymm := by
  intro x hx
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  have hK_lim : Filter.Tendsto (fun n ↦ K (u n)) Filter.atTop (nhds (K x)) :=
    (hcont x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hlim
      (Filter.Eventually.of_forall fun n ↦ subset_closure (hu n)))
  have hT_cont : Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Aᵀ) :=
    continuous_matrix fun i j ↦ continuous_apply_apply j i
  have hKT_lim : Filter.Tendsto (fun n ↦ (K (u n))ᵀ) Filter.atTop (nhds (K x)ᵀ) :=
    hT_cont.continuousAt.tendsto.comp hK_lim
  have hKT_lim' : Filter.Tendsto (fun n ↦ (K (u n))ᵀ) Filter.atTop (nhds (K x)) := by
    have heq : (fun n ↦ (K (u n))ᵀ) = fun n ↦ K (u n) := funext fun n ↦ hK_symm (u n) (hu n)
    rwa [heq]
  exact tendsto_nhds_unique hKT_lim hKT_lim'

private theorem spectral_dotProduct_mulVec
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (η ξ : Euclid3) :
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
    η ⬝ᵥ (A *ᵥ ξ) =
      ∑ i : Fin 3, hH.eigenvalues i * ((orthMap Uᵀ η) i * (orthMap Uᵀ ξ) i) := by
  intro hH U
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, hstar, Function.comp_def] using hs
  have hmul : A *ᵥ ξ.ofLp = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ (orthMap Uᵀ ξ).ofLp) := by
    have hmul0 : A *ᵥ ξ.ofLp = (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ ξ.ofLp :=
      congrArg (· *ᵥ ξ.ofLp) hspec
    rw [hmul0, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hdot : η.ofLp ⬝ᵥ (U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ (orthMap Uᵀ ξ).ofLp)) =
      (orthMap Uᵀ η).ofLp ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ (orthMap Uᵀ ξ).ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  change η.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp) = _
  rw [hmul, hdot]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem norm_orthMap_eigenvectorUnitary_transpose
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (ξ : Euclid3) :
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
    ‖orthMap Uᵀ ξ‖ = ‖ξ‖ := by
  intro hH U
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU : Uᵀ * U = 1 := by
    simpa [U, hstar] using Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary
  exact (orthEquiv U hU).symm.norm_map ξ

/-- Rayleigh-quotient bounds for a real symmetric `3 × 3` matrix `A`: if every eigenvalue of `A`
lies in `[m, M]`, then `m * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A *ᵥ ξ) ≤ M * ‖ξ‖ ^ 2` for all `ξ : Euclid3`. -/
theorem dotProduct_symm_mulVec_bounds
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) {m M : ℝ}
    (hm : ∀ i : Fin 3, m ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i)
    (hM : ∀ i : Fin 3, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ≤ M)
    (ξ : Euclid3) :
    m * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A *ᵥ ξ) ∧ ξ ⬝ᵥ (A *ᵥ ξ) ≤ M * ‖ξ‖ ^ 2 := by
  set hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  set v : Euclid3 := orthMap Uᵀ ξ
  have hnorm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
    rw [← norm_orthMap_eigenvectorUnitary_transpose hA ξ, EuclideanSpace.norm_sq_eq v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hquad : ξ ⬝ᵥ (A *ᵥ ξ) = ∑ i : Fin 3, hH.eigenvalues i * v i ^ 2 := by
    rw [spectral_dotProduct_mulVec hA ξ ξ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hnorm_sq, hquad, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm i) (sq_nonneg (v i)),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i) (sq_nonneg (v i))⟩

private theorem abs_dotProduct_symm_mulVec_le
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hnonneg : ∀ i : Fin 3, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i)
    (hM : ∀ i : Fin 3, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ≤ Lam)
    (η ξ : Euclid3) :
    |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  set hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  set u : Euclid3 := orthMap Uᵀ η
  set v : Euclid3 := orthMap Uᵀ ξ
  let w : Euclid3 := WithLp.toLp 2 (fun i ↦ hH.eigenvalues i * v i)
  have hdot : η ⬝ᵥ (A *ᵥ ξ) = ⟪u, w⟫_ℝ := by
    rw [spectral_dotProduct_mulVec hA η ξ, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hv_norm : ‖v‖ = ‖ξ‖ := norm_orthMap_eigenvectorUnitary_transpose hA ξ
  have hw_norm : ‖w‖ ≤ Lam * ‖ξ‖ := by
    have hw_sq : ‖w‖ ^ 2 ≤ (Lam * ‖ξ‖) ^ 2 := by
      rw [← hv_norm, mul_pow, EuclideanSpace.norm_sq_eq w, EuclideanSpace.norm_sq_eq v,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [w, Real.norm_eq_abs, sq_abs]
      have hsq_le : hH.eigenvalues i ^ 2 ≤ Lam ^ 2 := by nlinarith [hnonneg i, hM i]
      calc
        (hH.eigenvalues i * v.ofLp i) ^ 2 = hH.eigenvalues i ^ 2 * v.ofLp i ^ 2 := by ring
        _ ≤ Lam ^ 2 * v.ofLp i ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (v.ofLp i))
    nlinarith [norm_nonneg w, mul_nonneg hLam (norm_nonneg ξ)]
  calc
    |η ⬝ᵥ (A *ᵥ ξ)| = |⟪u, w⟫_ℝ| := by rw [hdot]
    _ ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
    _ = ‖η‖ * ‖w‖ := by rw [norm_orthMap_eigenvectorUnitary_transpose hA η]
    _ ≤ ‖η‖ * (Lam * ‖ξ‖) := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg η)
    _ = Lam * ‖η‖ * ‖ξ‖ := by ring

/-- A uniformly elliptic measurable matrix conductivity on a bounded open set `Ω ⊆ ℝ³` is
essentially bounded (`IsEssBoundedMatrixCoeff Ω K`). -/
theorem isEssBoundedMatrixCoeff_of_uniformlyEllipticOn
    {Ω : Opens Euclid3} (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn (Ω : Set Euclid3) K lam Lam)
    (hmeas : ∀ i j : Fin 3,
      AEStronglyMeasurable (fun x ↦ K x i j) (volume.restrict (Ω : Set Euclid3))) :
    IsEssBoundedMatrixCoeff Ω K := by
  rw [isEssBoundedMatrixCoeff_iff]
  intro i j
  have hfin : Fact (volume (Ω : Set Euclid3) < ⊤) :=
    ⟨lt_of_le_of_lt (measure_mono subset_closure) hΩ.isCompact_closure.measure_lt_top⟩
  refine MemLp.of_bound (hmeas i j) Lam ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simpa [Real.norm_eq_abs] using hEll.abs_apply_le hx i j

/-- Every pointwise eigenvalue of a symmetric matrix conductivity `K` on `Ω` that is uniformly
elliptic with constants `(lam, Lam)` lies in `[lam, Lam]`. -/
theorem matrixEigenvalue_bounds_of_uniformlyEllipticOn
    {Ω : Opens Euclid3} {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn (Ω : Set Euclid3) K lam Lam)
    {x : Euclid3} (hx : x ∈ (Ω : Set Euclid3)) (hKx : (K x).IsSymm) (i : Fin 3) :
    lam ≤ matrixEigenvalue K i x ∧ matrixEigenvalue K i x ≤ Lam := by
  rw [matrixEigenvalue_eq_isHermitian_eigenvalues hKx i]
  set hH : (K x).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hKx
  set v : Euclid3 := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one i
  have hquad : (K x).toQuadraticForm' v = hH.eigenvalues i := by
    rw [← TauCeti.PDE.matrixBilinearForm_self, TauCeti.PDE.matrixBilinearForm_apply,
      hH.eigenvalues_eq i]
    simp [v]
  have hlow := hEll.lower_bound hx v
  have hupp := hEll.toQuadraticForm'_le hx v
  rw [hv_norm, one_pow, mul_one, hquad] at hlow hupp
  exact ⟨hlow, hupp⟩

/-- A continuous, pointwise symmetric and positive-definite `3 × 3` matrix conductivity on the
closure of a bounded nonempty open set `Ω ⊆ ℝ³` is uniformly elliptic on `closure Ω`. -/
theorem uniformlyEllipticOn_closure_of_posDef_continuousOn
    {Ω : Opens Euclid3} (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3))
    (hΩ_ne : (Ω : Set Euclid3).Nonempty)
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_symm : ∀ x ∈ closure (Ω : Set Euclid3), (K x).IsSymm)
    (hK_posDef : ∀ x ∈ closure (Ω : Set Euclid3), (K x).PosDef)
    (hcont : ContinuousOn K (closure (Ω : Set Euclid3))) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      TauCeti.PDE.UniformlyEllipticOn (closure (Ω : Set Euclid3)) K lam Lam := by
  let S : Set ℝ := ⋃ i : Fin 3, matrixEigenvalue K i '' closure (Ω : Set Euclid3)
  have hS_comp : IsCompact S :=
    isCompact_iUnion fun i ↦
      hΩ_bdd.isCompact_closure.image_of_continuousOn (continuousOn_matrixEigenvalue hcont i)
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hS_ne : S.Nonempty :=
    ⟨matrixEigenvalue K 0 x₀, Set.mem_iUnion.mpr ⟨0, x₀, subset_closure hx₀, rfl⟩⟩
  let lam : ℝ := sInf S
  let Lam : ℝ := sSup S
  have hlam_mem : lam ∈ S := hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow
  have hlam_le_Lam : lam ≤ Lam := csInf_le_csSup hS_ne hS_comp.bddBelow hS_comp.bddAbove
  obtain ⟨i₁, x₁, hx₁, hlam_eq⟩ := Set.mem_iUnion.mp hlam_mem
  have hlam_pos : 0 < lam := by
    rw [← hlam_eq, matrixEigenvalue_eq_isHermitian_eigenvalues (hK_symm x₁ hx₁) i₁]
    exact (hK_posDef x₁ hx₁).eigenvalues_pos i₁
  have heig : ∀ x (hx : x ∈ closure (Ω : Set Euclid3)) (i : Fin 3),
      (Matrix.isHermitian_iff_isSymm.mpr (hK_symm x hx)).eigenvalues i ∈ S :=
    fun x hx i ↦ matrixEigenvalue_eq_isHermitian_eigenvalues (hK_symm x hx) i ▸
      Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  refine ⟨lam, Lam, hlam_pos, hlam_le_Lam,
    TauCeti.PDE.UniformlyEllipticOn.of_bounds hlam_pos hlam_le_Lam ?_ ?_⟩
  · intro x hx ξ
    rw [← TauCeti.PDE.matrixBilinearForm_self, TauCeti.PDE.matrixBilinearForm_apply]
    exact (dotProduct_symm_mulVec_bounds (hK_symm x hx)
      (fun i ↦ csInf_le hS_comp.bddBelow (heig x hx i))
      (fun i ↦ le_csSup hS_comp.bddAbove (heig x hx i)) ξ).1
  · intro x hx η ξ
    exact abs_dotProduct_symm_mulVec_le (hK_symm x hx) (hlam_pos.le.trans hlam_le_Lam)
      (fun i ↦ hlam_pos.le.trans (csInf_le hS_comp.bddBelow (heig x hx i)))
      (fun i ↦ le_csSup hS_comp.bddAbove (heig x hx i)) η ξ

end Papers.arxiv_2306_10604

end
