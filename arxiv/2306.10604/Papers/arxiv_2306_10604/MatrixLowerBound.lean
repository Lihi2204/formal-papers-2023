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

public import Papers.arxiv_2306_10604.BoxGapSpectrum
public import Papers.arxiv_2306_10604.MatrixEigenvalues
public import Papers.arxiv_2306_10604.MatrixOperatorSetup
public import Papers.arxiv_2306_10604.ToroidalPointSpectrum

import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Spectral Lower Bounds for Symmetric Matrix Conductivities

This module extends Lemmas 2.2, 2.3, and 2.4 (`\label{lem22}`, `\label{lem23}`, `\label{lem24}`)
of Ivana Pultarova, *Generalized spectrum of second order differential operators: 3D problems*
(`arXiv:2306.10604`), from diagonal conductivities to general essentially bounded `3 × 3`
real matrix conductivities `K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ` under standard Lean axioms.

By pointwise orthogonal diagonalization `K(x₀) = U diag(k₁, k₂, k₃) Uᵀ` at a continuity point
`x₀ ∈ Ω` where `K(x₀)` is symmetric and unitary spectral invariance
`spectrum_preconditionedMatrixOpC_orthConj`, we reduce to the case where `K'(y₀) = diag(k)`:
* `matrixEigenvalue_mem_spectrum_of_continuousAt`: Lemma 2.2 for general matrix conductivities
  (`matrixEigenvalue K i x₀ ∈ sp(ℒ⁻¹ 𝒜)`).
* `mem_spectrum_real_mem_spectrum_preconditionedMatrixOpC_of_continuousAt`: every real eigenvalue
  `r ∈ spectrum ℝ (K x₀)` lies in `sp(ℒ⁻¹ 𝒜)`.
* `Icc_sup_inf_matrixEigenvalue_subset_spectrum_of_continuousAt`: Lemma 2.4 for general matrix
  conductivities (`[sup_Ω λ_j, inf_Ω λ_m] ⊆ sp(ℒ⁻¹ 𝒜)`).
* `Icc_sup_inf_matrixEigenvalue_subset_spectrum_of_constOn`: Lemma 2.3 for matrix conductivities
  constant on a nonempty open subdomain `S ⊆ Ω`.

## Source correspondence

* `main.tex` lines 219–445 (`\label{lem22}`, `\label{lem23}`,
  `\label{lem24}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### Orthogonal Diagonalization and Shared `L²` / Bilinear Helpers -/

private theorem pointwise_orthDiag_exists
    (Ω : Opens Euclid3) {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    {x₀ : Euclid3} (hx₀ : x₀ ∈ (Ω : Set Euclid3)) (hKx₀ : (K x₀).IsSymm)
    (hcont : ContinuousAt K x₀) :
    ∃ (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᵀ * U = 1),
      let y₀ := orthMap Uᵀ x₀
      y₀ ∈ (orthPreimageOpens U hU Ω : Set Euclid3) ∧
      ContinuousAt (orthConjMatrix U K) y₀ ∧
      orthConjMatrix U K y₀ =
        diagMatrix (fun i _ ↦ matrixEigenvalue K i x₀) y₀ := by
  let hH : (K x₀).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hKx₀
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU : Uᵀ * U = 1 := by
    simpa [U, hstar] using Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary
  refine ⟨U, hU, ?_⟩
  dsimp only
  set y₀ := orthMap Uᵀ x₀
  have hy₀_map : orthMap U y₀ = x₀ := (orthEquiv U hU).apply_symm_apply x₀
  have hy₀_mem : y₀ ∈ (orthPreimageOpens U hU Ω : Set Euclid3) := by
    change orthEquiv U hU y₀ ∈ (Ω : Set Euclid3)
    rw [orthEquiv_apply, hy₀_map]
    exact hx₀
  have hcont_map : ContinuousAt (fun y ↦ K (orthMap U y)) y₀ := by
    change ContinuousAt (K ∘ orthEquiv U hU) y₀
    refine ContinuousAt.comp ?_ (orthEquiv U hU).continuous.continuousAt
    simpa [orthEquiv_apply, hy₀_map] using hcont
  have hcont' : ContinuousAt (orthConjMatrix U K) y₀ :=
    (continuousAt_const.mul hcont_map).mul continuousAt_const
  have hspec : K x₀ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, hstar, Function.comp_def] using hs
  have hdiag : orthConjMatrix U K y₀ =
      diagMatrix (fun i _ ↦ matrixEigenvalue K i x₀) y₀ := by
    ext a b
    rw [diagMatrix_apply]
    change (Uᵀ * K (orthMap U y₀) * U) a b = if a = b then matrixEigenvalue K a x₀ else 0
    rw [hy₀_map, hspec]
    have hmul : Uᵀ * (U * Matrix.diagonal hH.eigenvalues * Uᵀ) * U =
        (Uᵀ * U) * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) := by
      simp only [Matrix.mul_assoc]
    rw [hmul, hU, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply]
    simp [matrixEigenvalue_eq_isHermitian_eigenvalues hKx₀]
  exact ⟨hy₀_mem, hcont', hdiag⟩

private theorem isEssBoundedMatrixCoeff_memLp {Ω : Opens Euclid3}
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (a b : Fin 3) :
    MemLp (fun x ↦ K x a b) ∞ (volume.restrict (Ω : Set Euclid3)) :=
  (isEssBoundedMatrixCoeff_iff Ω K).mp hK a b

private theorem integrable_fin3_sum {μ : Measure Euclid3} {f : Fin 3 → Euclid3 → ℝ}
    (hf : ∀ i : Fin 3, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : Fin 3, f i x) μ := by
  simp_rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private theorem integral_fin3_sum {μ : Measure Euclid3} {f : Fin 3 → Euclid3 → ℝ}
    (hf : ∀ i : Fin 3, Integrable (f i) μ) :
    ∫ x, (∑ i : Fin 3, f i x) ∂μ = ∑ i : Fin 3, ∫ x, f i x ∂μ := by
  simp_rw [Fin.sum_univ_three]
  exact (integral_add ((hf 0).add (hf 1)) (hf 2)).trans
    (congrArg (· + ∫ x, f 2 x ∂μ) (integral_add (hf 0) (hf 1)))

private theorem tendsto_fin3_sum {f : Fin 3 → ℕ → ℝ}
    (hf : ∀ i : Fin 3, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i : Fin 3, f i n) Filter.atTop (nhds 0) := by
  simp_rw [Fin.sum_univ_three]
  simpa using ((hf 0).add (hf 1)).add (hf 2)

private theorem memLp_h01_grad_coord (Ω : Opens Euclid3) (u : H01 Ω) (k : Fin 3) :
    MemLp (fun x ↦ TauCeti.W1p.gradient u.toW1p x k) 2 (volume.restrict (Ω : Set Euclid3)) := by
  have hgu := Lp.memLp (TauCeti.W1p.gradient u.toW1p)
  have hmeas : AEStronglyMeasurable (fun x ↦ TauCeti.W1p.gradient u.toW1p x k)
      (volume.restrict (Ω : Set Euclid3)) :=
    (EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable hgu.aestronglyMeasurable
  exact hgu.norm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient u.toW1p x) k)

private theorem memLp_top_mul_two {μ : Measure Euclid3} {g h : Euclid3 → ℝ}
    (hg : MemLp g ∞ μ) (hh : MemLp h 2 μ) :
    MemLp (fun x ↦ g x * h x) 2 μ := by
  have hae : ∀ᵐ x ∂μ, |g x| ≤ (eLpNorm g ∞ μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
    have hx' : ENNReal.ofReal |g x| ≤ eLpNorm g ∞ μ := by
      rw [eLpNorm_exponent_top hg.aestronglyMeasurable, ← Real.eNorm_eq_ofReal_abs]
      exact hx
    exact (ENNReal.ofReal_le_iff_le_toReal hg.eLpNorm_ne_top).mp hx'
  have hmeas : AEStronglyMeasurable (fun x ↦ g x * h x) μ :=
    hg.aestronglyMeasurable.mul hh.aestronglyMeasurable
  refine (hh.const_mul (eLpNorm g ∞ μ).toReal).mono hmeas ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private theorem integral_abs_mul_le_sqrt_mul_sqrt {μ : Measure Euclid3} {f g : Euclid3 → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x * g x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have hf2 : MemLp f (ENNReal.ofReal 2) μ := by convert hf; norm_num
  have hg2 : MemLp g (ENNReal.ofReal 2) μ := by convert hg; norm_num
  have hmul := integral_mul_norm_le_Lp_mul_Lq hconj hf2 hg2
  have hL : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = ∫ x, |f x * g x| ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, abs_mul]
  have hf_eq : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
    simp_rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]
  have hg_eq : (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
    simp_rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]
  rwa [hL, hf_eq, hg_eq] at hmul

private theorem sqrt_integral_grad_coord_sq_le (Ω : Opens Euclid3) (v : H01 Ω) (k : Fin 3) :
    Real.sqrt (∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient v.toW1p x k) ^ 2) ≤
      dirichletNorm Ω v := by
  have hgv := Lp.memLp (TauCeti.W1p.gradient v.toW1p)
  have hk := memLp_h01_grad_coord Ω v k
  have hpt : ∀ x, (TauCeti.W1p.gradient v.toW1p x k) ^ 2 ≤
      ‖TauCeti.W1p.gradient v.toW1p x‖ ^ 2 := fun x ↦ by
    have h1 : |TauCeti.W1p.gradient v.toW1p x k| ≤ ‖TauCeti.W1p.gradient v.toW1p x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient v.toW1p x) k
    have hsq := mul_self_le_mul_self (abs_nonneg _) h1
    simp_rw [← sq, sq_abs] at hsq
    exact hsq
  have hint : ∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient v.toW1p x k) ^ 2 ≤
      dirichletNorm Ω v ^ 2 := by
    calc
      ∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient v.toW1p x k) ^ 2
        ≤ ∫ x in (Ω : Set Euclid3), ‖TauCeti.W1p.gradient v.toW1p x‖ ^ 2 :=
          integral_mono hk.integrable_sq hgv.norm.integrable_sq hpt
      _ = ‖TauCeti.W1p.gradient v.toW1p‖ ^ 2 :=
          TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v.toW1p
      _ = dirichletNorm Ω v ^ 2 := by rw [dirichletNorm_eq_norm_gradient]
  calc
    Real.sqrt (∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient v.toW1p x k) ^ 2)
      ≤ Real.sqrt (dirichletNorm Ω v ^ 2) := Real.sqrt_le_sqrt hint
    _ = dirichletNorm Ω v := Real.sqrt_sq (dirichletNorm_nonneg Ω v)

private theorem integrable_weightedMatrix_sum' {Ω : Opens Euclid3}
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (u v : H01 Ω) :
    Integrable
      (fun x ↦ ∑ a : Fin 3, ∑ b : Fin 3,
        K x a b * (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a))
      (volume.restrict (Ω : Set Euclid3)) := by
  refine integrable_fin3_sum fun a ↦ integrable_fin3_sum fun b ↦ ?_
  have huv := (memLp_h01_grad_coord Ω u b).integrable_mul (memLp_h01_grad_coord Ω v a)
  exact (isEssBoundedMatrixCoeff_memLp hK a b).integrable_mul (memLp_one_iff_integrable.mpr huv)

private theorem smul_dirichletInner_sub_weightedMatrixOp {Ω : Opens Euclid3}
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (r : ℝ) (u v : H01 Ω) :
    r * dirichletInner Ω u v - weightedMatrixOp Ω hK u v =
      ∑ a : Fin 3, ∑ b : Fin 3, ∫ x in (Ω : Set Euclid3),
        ((if a = b then r else 0) - K x a b) *
          (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a) := by
  rw [dirichletInner_eq_inner_gradient, L2.inner_def, weightedMatrixOp_apply, ← integral_const_mul]
  have hint_l : Integrable
      (fun x ↦ r * ⟪TauCeti.W1p.gradient u.toW1p x, TauCeti.W1p.gradient v.toW1p x⟫_ℝ)
      (volume.restrict (Ω : Set Euclid3)) := by
    have hinner : Integrable
        (fun x ↦ ⟪TauCeti.W1p.gradient u.toW1p x, TauCeti.W1p.gradient v.toW1p x⟫_ℝ)
        (volume.restrict (Ω : Set Euclid3)) := by
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
      exact integrable_fin3_sum fun a ↦
        (memLp_h01_grad_coord Ω v a).integrable_mul (memLp_h01_grad_coord Ω u a)
    exact hinner.const_mul r
  rw [← integral_sub hint_l (integrable_weightedMatrix_sum' hK u v)]
  have hcongr : (fun x ↦
      r * ⟪TauCeti.W1p.gradient u.toW1p x, TauCeti.W1p.gradient v.toW1p x⟫_ℝ -
      ∑ a : Fin 3, ∑ b : Fin 3,
        K x a b * (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a)) =
      fun x ↦ ∑ a : Fin 3, ∑ b : Fin 3,
        ((if a = b then r else 0) - K x a b) *
          (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a) := by
    ext x
    have hinner_sum : r * ⟪TauCeti.W1p.gradient u.toW1p x, TauCeti.W1p.gradient v.toW1p x⟫_ℝ =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (if a = b then r else 0) *
            (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro b _ hba
        simp [Ne.symm hba]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [hinner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hcongr]
  have hint_ab : ∀ a b : Fin 3, Integrable
      (fun x ↦ ((if a = b then r else 0) - K x a b) *
        (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a))
      (volume.restrict (Ω : Set Euclid3)) := fun a b ↦ by
    have hmem : MemLp
        (fun x ↦ ((if a = b then r else 0) - K x a b) * TauCeti.W1p.gradient u.toW1p x b) 2
        (volume.restrict (Ω : Set Euclid3)) :=
      memLp_top_mul_two ((memLp_top_const _).sub (isEssBoundedMatrixCoeff_memLp hK a b))
        (memLp_h01_grad_coord Ω u b)
    have hrew : (fun x ↦ ((if a = b then r else 0) - K x a b) *
        (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a)) =
        fun x ↦ (((if a = b then r else 0) - K x a b) * TauCeti.W1p.gradient u.toW1p x b) *
          TauCeti.W1p.gradient v.toW1p x a := by
      ext x; ring
    rw [hrew]
    exact hmem.integrable_mul (memLp_h01_grad_coord Ω v a)
  rw [integral_fin3_sum fun a ↦ integrable_fin3_sum fun b ↦ hint_ab a b]
  exact Finset.sum_congr rfl fun a _ ↦ integral_fin3_sum fun b ↦ hint_ab a b

/-! ### Lemma 2.2 for Symmetric Matrix Conductivities -/

private theorem residual_dirichletNorm_matrix_toroidalH01_le (Ω : Opens Euclid3)
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    (hballΩ : Metric.closedBall x₀ (r + r ^ 2) ⊆ (Ω : Set Euclid3))
    (hcol : ∀ a : Fin 3, K x₀ a i = if a = i then K x₀ i i else 0)
    (hosc_ball : ∀ a : Fin 3, ∀ x ∈ Metric.closedBall x₀ (r + r ^ 2),
      |K x₀ a i - K x a i| ≤ 1) :
    let lam0 := K x₀ i i
    let osc : Fin 3 → ℝ := fun a ↦
      sSup ((fun x ↦ |K x₀ a i - K x a i|) '' Metric.closedBall x₀ (r + r ^ 2))
    let B : Fin 3 → Fin 3 → ℝ := fun a b ↦
      |lam0| + (eLpNorm (fun x ↦ K x a b) ∞ (volume.restrict (Ω : Set Euclid3))).toReal
    let D_diag := Real.sqrt (2 * Real.pi + 2 * Real.pi * r * (2 + r))
    let D_other := Real.sqrt (2 * Real.pi * r * (2 + r))
    dirichletNorm Ω
      ((lam0 • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedMatrixOp Ω hΩ hK)
        (toroidalH01 Ω i x₀ hr hballΩ)) ≤
      ∑ a : Fin 3, ∑ b : Fin 3,
        if b = i then osc a * D_diag else B a b * D_other := by
  intro lam0 osc B D_diag D_other
  set u := toroidalH01 Ω i x₀ hr hballΩ
  set μ := volume.restrict (Ω : Set Euclid3)
  have hterm_nonneg : ∀ a b : Fin 3,
      0 ≤ (if b = i then osc a * D_diag else B a b * D_other) := fun a b ↦ by
    split_ifs
    · have hx0 : x₀ ∈ Metric.closedBall x₀ (r + r ^ 2) :=
        Metric.mem_closedBall.mpr (by rw [dist_self]; positivity)
      have hbdd : BddAbove
          ((fun x ↦ |K x₀ a i - K x a i|) '' Metric.closedBall x₀ (r + r ^ 2)) :=
        ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hosc_ball a x hx⟩
      have h0 : 0 ≤ osc a := by
        simpa using le_csSup hbdd ⟨x₀, hx0, rfl⟩
      exact mul_nonneg h0 (Real.sqrt_nonneg _)
    · exact mul_nonneg (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) (Real.sqrt_nonneg _)
  refine dirichletNorm_sub_smul_preconditionedMatrixOp_le hΩ hK lam0 u
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hterm_nonneg a b) fun v ↦ ?_
  rw [smul_dirichletInner_sub_weightedMatrixOp hK lam0 u v, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  let f : Euclid3 → ℝ := fun x ↦
    ((if a = b then lam0 else 0) - K x a b) * TauCeti.W1p.gradient u.toW1p x b
  have hf_mem : MemLp f 2 μ :=
    memLp_top_mul_two ((memLp_top_const _).sub (isEssBoundedMatrixCoeff_memLp hK a b))
      (memLp_h01_grad_coord Ω u b)
  have hrew : (fun x ↦ ((if a = b then lam0 else 0) - K x a b) *
      (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a)) =
      fun x ↦ f x * TauCeti.W1p.gradient v.toW1p x a := by
    ext x; dsimp only [f]; ring
  rw [hrew]
  have hcs : |∫ x in (Ω : Set Euclid3), f x * TauCeti.W1p.gradient v.toW1p x a| ≤
      Real.sqrt (∫ x in (Ω : Set Euclid3), f x ^ 2) * dirichletNorm Ω v := by
    calc
      |∫ x in (Ω : Set Euclid3), f x * TauCeti.W1p.gradient v.toW1p x a|
        ≤ ∫ x in (Ω : Set Euclid3), |f x * TauCeti.W1p.gradient v.toW1p x a| :=
          abs_integral_le_integral_abs
      _ ≤ Real.sqrt (∫ x in (Ω : Set Euclid3), f x ^ 2) *
            Real.sqrt (∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient v.toW1p x a) ^ 2) :=
          integral_abs_mul_le_sqrt_mul_sqrt hf_mem (memLp_h01_grad_coord Ω v a)
      _ ≤ Real.sqrt (∫ x in (Ω : Set Euclid3), f x ^ 2) * dirichletNorm Ω v :=
          mul_le_mul_of_nonneg_left (sqrt_integral_grad_coord_sq_le Ω v a) (Real.sqrt_nonneg _)
  refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (dirichletNorm_nonneg Ω v))
  by_cases hbi : b = i
  · subst hbi
    simp only [↓reduceIte]
    have hbdd : BddAbove
        ((fun x ↦ |K x₀ a b - K x a b|) '' Metric.closedBall x₀ (r + r ^ 2)) :=
      ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hosc_ball a x hx⟩
    have hx0 : x₀ ∈ Metric.closedBall x₀ (r + r ^ 2) :=
      Metric.mem_closedBall.mpr (by rw [dist_self]; positivity)
    have hosc_nn : 0 ≤ osc a := by simpa using le_csSup hbdd ⟨x₀, hx0, rfl⟩
    have hae_sq : ∀ᵐ x ∂μ, f x ^ 2 ≤ osc a ^ 2 * (TauCeti.W1p.gradient u.toW1p x b) ^ 2 := by
      filter_upwards [toroidalH01_gradient_ae Ω b x₀ hr hballΩ] with x hx
      dsimp only [f]
      rw [← hcol a]
      by_cases hxt : x ∈ torusSet b x₀ r
      · have hxball : x ∈ Metric.closedBall x₀ (r + r ^ 2) :=
          torusSet_subset_closedBall b x₀ hr.le hxt
        have hle : |K x₀ a b - K x a b| ≤ osc a := le_csSup hbdd ⟨x, hxball, rfl⟩
        have hsq : (K x₀ a b - K x a b) ^ 2 ≤ osc a ^ 2 := by
          have hmul := mul_self_le_mul_self (abs_nonneg _) hle
          simp_rw [← sq, sq_abs] at hmul
          exact hmul
        calc
          ((K x₀ a b - K x a b) * TauCeti.W1p.gradient u.toW1p x b) ^ 2
            = (K x₀ a b - K x a b) ^ 2 * (TauCeti.W1p.gradient u.toW1p x b) ^ 2 := by ring
          _ ≤ osc a ^ 2 * (TauCeti.W1p.gradient u.toW1p x b) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · have hz : TauCeti.W1p.gradient u.toW1p x b = 0 := by
          rw [hx, gradient_toroidalTestFun_eq_zero_of_notMem_torusSet b x₀ hr hxt]
          simp
        simp [hz]
    have hint_sq : ∫ x in (Ω : Set Euclid3), f x ^ 2 ≤
        (osc a * D_diag) ^ 2 := by
      calc
        ∫ x in (Ω : Set Euclid3), f x ^ 2
          ≤ ∫ x in (Ω : Set Euclid3), osc a ^ 2 * (TauCeti.W1p.gradient u.toW1p x b) ^ 2 :=
            integral_mono_ae hf_mem.integrable_sq
              ((memLp_h01_grad_coord Ω u b).integrable_sq.const_mul _) hae_sq
        _ = osc a ^ 2 * ∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient u.toW1p x b) ^ 2 :=
            integral_const_mul _ _
        _ ≤ osc a ^ 2 * (2 * Real.pi + 2 * Real.pi * r * (2 + r)) :=
            mul_le_mul_of_nonneg_left
              (integral_toroidalH01_grad_sq_diag_le Ω b x₀ hr hballΩ) (sq_nonneg _)
        _ = (osc a * D_diag) ^ 2 := by
            dsimp only [D_diag]
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      Real.sqrt (∫ x in (Ω : Set Euclid3), f x ^ 2)
        ≤ Real.sqrt ((osc a * D_diag) ^ 2) := Real.sqrt_le_sqrt hint_sq
      _ = osc a * D_diag := Real.sqrt_sq (mul_nonneg hosc_nn (Real.sqrt_nonneg _))
  · simp only [hbi, ↓reduceIte]
    have hB_nn : 0 ≤ B a b := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
    have hae_b : ∀ᵐ x ∂μ, |K x a b| ≤
        (eLpNorm (fun y ↦ K y a b) ∞ μ).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := fun y ↦ K y a b) (μ := μ)] with x hx
      have hx' : ENNReal.ofReal |K x a b| ≤ eLpNorm (fun y ↦ K y a b) ∞ μ := by
        rw [eLpNorm_exponent_top (isEssBoundedMatrixCoeff_memLp hK a b).aestronglyMeasurable,
          ← Real.eNorm_eq_ofReal_abs]
        exact hx
      exact (ENNReal.ofReal_le_iff_le_toReal
        (isEssBoundedMatrixCoeff_memLp hK a b).eLpNorm_ne_top).mp hx'
    have hae_sq : ∀ᵐ x ∂μ, f x ^ 2 ≤ B a b ^ 2 * (TauCeti.W1p.gradient u.toW1p x b) ^ 2 := by
      filter_upwards [hae_b] with x hx
      dsimp only [f]
      have habs : |(if a = b then lam0 else 0) - K x a b| ≤ B a b := by
        have h1 : |(if a = b then lam0 else 0)| ≤ |lam0| := by
          split_ifs <;> simp
        exact (abs_sub _ _).trans (add_le_add h1 hx)
      have hsq : ((if a = b then lam0 else 0) - K x a b) ^ 2 ≤ B a b ^ 2 := by
        have hmul := mul_self_le_mul_self (abs_nonneg _) habs
        simp_rw [← sq, sq_abs] at hmul
        exact hmul
      calc
        (((if a = b then lam0 else 0) - K x a b) * TauCeti.W1p.gradient u.toW1p x b) ^ 2
          = ((if a = b then lam0 else 0) - K x a b) ^ 2 *
              (TauCeti.W1p.gradient u.toW1p x b) ^ 2 := by ring
        _ ≤ B a b ^ 2 * (TauCeti.W1p.gradient u.toW1p x b) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hint_sq : ∫ x in (Ω : Set Euclid3), f x ^ 2 ≤ (B a b * D_other) ^ 2 := by
      calc
        ∫ x in (Ω : Set Euclid3), f x ^ 2
          ≤ ∫ x in (Ω : Set Euclid3), B a b ^ 2 * (TauCeti.W1p.gradient u.toW1p x b) ^ 2 :=
            integral_mono_ae hf_mem.integrable_sq
              ((memLp_h01_grad_coord Ω u b).integrable_sq.const_mul _) hae_sq
        _ = B a b ^ 2 * ∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient u.toW1p x b) ^ 2 :=
            integral_const_mul _ _
        _ ≤ B a b ^ 2 * (2 * Real.pi * r * (2 + r)) :=
            mul_le_mul_of_nonneg_left
              (integral_toroidalH01_grad_sq_other_le Ω i x₀ hr hballΩ hbi) (sq_nonneg _)
        _ = (B a b * D_other) ^ 2 := by
            dsimp only [D_other]
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      Real.sqrt (∫ x in (Ω : Set Euclid3), f x ^ 2)
        ≤ Real.sqrt ((B a b * D_other) ^ 2) := Real.sqrt_le_sqrt hint_sq
      _ = B a b * D_other := Real.sqrt_sq (mul_nonneg hB_nn (Real.sqrt_nonneg _))

private theorem diag_entry_mem_spectrum_of_continuousAt
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    {x₀ : Euclid3} (hx₀ : x₀ ∈ (Ω : Set Euclid3))
    (hcont : ContinuousAt K x₀) (i : Fin 3)
    (hcol : ∀ a : Fin 3, K x₀ a i = if a = i then K x₀ i i else 0) :
    algebraMap ℝ ℂ (K x₀ i i) ∈
      spectrum ℂ (preconditionedMatrixOpC Ω hΩ hK) := by
  obtain ⟨ε₁, hε₁_pos, hball₁⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  have hcont_col : ∀ a : Fin 3, ContinuousAt (fun x ↦ K x a i) x₀ := fun a ↦
    (continuous_apply_apply a i).continuousAt.comp hcont
  have hball_one : ∀ᶠ x in nhds x₀, ∀ a : Fin 3, |K x₀ a i - K x a i| ≤ 1 := by
    refine Filter.eventually_all.mpr fun a ↦ ?_
    filter_upwards [(hcont_col a).eventually
      (Metric.closedBall_mem_nhds (K x₀ a i) zero_lt_one)] with x hx
    simpa [Real.dist_eq, abs_sub_comm] using hx
  rw [Metric.eventually_nhds_iff] at hball_one
  obtain ⟨ε₂, hε₂_pos, hball₂⟩ := hball_one
  let r₀ : ℝ := min (1 / 2) (min (ε₁ / 3) (ε₂ / 3))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_le_eps1 : r₀ ≤ ε₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_le_eps2 : r₀ ≤ ε₂ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  let rSeq : ℕ → ℝ := fun n ↦ r₀ / ((n : ℝ) + 1)
  have hrSeq_pos : ∀ n : ℕ, 0 < rSeq n := fun n ↦ div_pos hr₀_pos (by positivity)
  have hrSeq_le : ∀ n : ℕ, rSeq n ≤ r₀ := fun n ↦
    div_le_self hr₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hballSeq : ∀ n : ℕ,
      Metric.closedBall x₀ (rSeq n + rSeq n ^ 2) ⊆ (Ω : Set Euclid3) := by
    intro n x hx
    apply hball₁
    rw [Metric.mem_ball]
    have h1 : dist x x₀ ≤ rSeq n + rSeq n ^ 2 := Metric.mem_closedBall.mp hx
    have h2 : rSeq n + rSeq n ^ 2 ≤ r₀ + r₀ ^ 2 := by nlinarith [hrSeq_pos n, hrSeq_le n]
    have h3 : r₀ ^ 2 ≤ r₀ := by nlinarith
    linarith
  have hoscSeq_ball : ∀ n : ℕ, ∀ a : Fin 3,
      ∀ x ∈ Metric.closedBall x₀ (rSeq n + rSeq n ^ 2), |K x₀ a i - K x a i| ≤ 1 := by
    intro n a x hx
    have h1 : dist x x₀ ≤ rSeq n + rSeq n ^ 2 := Metric.mem_closedBall.mp hx
    have h2 : rSeq n + rSeq n ^ 2 ≤ r₀ + r₀ ^ 2 := by nlinarith [hrSeq_pos n, hrSeq_le n]
    have h3 : r₀ ^ 2 ≤ r₀ := by nlinarith
    exact hball₂ (by linarith) a
  let uSeq : ℕ → H01 Ω := fun n ↦ toroidalH01 Ω i x₀ (hrSeq_pos n) (hballSeq n)
  let oscSeq : Fin 3 → ℕ → ℝ := fun a n ↦
    sSup ((fun x ↦ |K x₀ a i - K x a i|) '' Metric.closedBall x₀ (rSeq n + rSeq n ^ 2))
  let B : Fin 3 → Fin 3 → ℝ := fun a b ↦
    |K x₀ i i| + (eLpNorm (fun x ↦ K x a b) ∞ (volume.restrict (Ω : Set Euclid3))).toReal
  have hrSeq_tendsto : Filter.Tendsto rSeq Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hradSeq_tendsto : Filter.Tendsto (fun n ↦ rSeq n + rSeq n ^ 2) Filter.atTop (nhds 0) := by
    simpa using hrSeq_tendsto.add (hrSeq_tendsto.pow 2)
  have hoscSeq_tendsto : ∀ a : Fin 3, Filter.Tendsto (oscSeq a) Filter.atTop (nhds 0) := by
    intro a
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_col a) (ε / 2) (half_pos hε)
    rw [Metric.tendsto_atTop] at hradSeq_tendsto
    obtain ⟨N, hN⟩ := hradSeq_tendsto δ hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hrad_n : rSeq n + rSeq n ^ 2 < δ := by
      have hdist_r := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist_r
      exact hdist_r
    have hbdd : BddAbove
        ((fun x ↦ |K x₀ a i - K x a i|) '' Metric.closedBall x₀ (rSeq n + rSeq n ^ 2)) :=
      ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hoscSeq_ball n a x hx⟩
    have hx0 : x₀ ∈ Metric.closedBall x₀ (rSeq n + rSeq n ^ 2) :=
      Metric.mem_closedBall.mpr (by rw [dist_self]; positivity)
    have hnonneg : 0 ≤ oscSeq a n := by simpa using le_csSup hbdd ⟨x₀, hx0, rfl⟩
    have hle_half : oscSeq a n ≤ ε / 2 := by
      refine csSup_le ⟨|K x₀ a i - K x₀ a i|, x₀, hx0, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hd := hδ ((Metric.mem_closedBall.mp hx).trans_lt hrad_n)
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact hd.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  have hshell_tendsto :
      Filter.Tendsto (fun n ↦ 2 * Real.pi * rSeq n * (2 + rSeq n)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n ↦ 2 * Real.pi * rSeq n) Filter.atTop (nhds 0) := by
      simpa using hrSeq_tendsto.const_mul (2 * Real.pi)
    have h2 : Filter.Tendsto (fun n ↦ 2 + rSeq n) Filter.atTop (nhds 2) := by
      simpa using tendsto_const_nhds.add hrSeq_tendsto
    simpa using h1.mul h2
  have hDdiag_tendsto : Filter.Tendsto
      (fun n ↦ Real.sqrt (2 * Real.pi + 2 * Real.pi * rSeq n * (2 + rSeq n)))
      Filter.atTop (nhds (Real.sqrt (2 * Real.pi))) :=
    (Real.continuous_sqrt.tendsto _).comp (by simpa using tendsto_const_nhds.add hshell_tendsto)
  have hDother_tendsto : Filter.Tendsto
      (fun n ↦ Real.sqrt (2 * Real.pi * rSeq n * (2 + rSeq n)))
      Filter.atTop (nhds 0) := by
    have hsqrt0 : Filter.Tendsto Real.sqrt (nhds 0) (nhds 0) := by
      simpa using Real.continuous_sqrt.tendsto 0
    exact hsqrt0.comp hshell_tendsto
  let MSeq : ℕ → ℝ := fun n ↦
    ∑ a : Fin 3, ∑ b : Fin 3,
      if b = i then
        oscSeq a n * Real.sqrt (2 * Real.pi + 2 * Real.pi * rSeq n * (2 + rSeq n))
      else
        B a b * Real.sqrt (2 * Real.pi * rSeq n * (2 + rSeq n))
  have hMSeq_tendsto : Filter.Tendsto MSeq Filter.atTop (nhds 0) := by
    have hterm : ∀ a b : Fin 3, Filter.Tendsto (fun n ↦
        if b = i then
          oscSeq a n * Real.sqrt (2 * Real.pi + 2 * Real.pi * rSeq n * (2 + rSeq n))
        else
          B a b * Real.sqrt (2 * Real.pi * rSeq n * (2 + rSeq n)))
        Filter.atTop (nhds 0) := fun a b ↦ by
      by_cases hbi : b = i
      · simp only [hbi, ↓reduceIte]
        simpa using (hoscSeq_tendsto a).mul hDdiag_tendsto
      · simp only [hbi, ↓reduceIte]
        simpa using hDother_tendsto.const_mul (B a b)
    exact tendsto_fin3_sum fun a ↦ tendsto_fin3_sum fun b ↦ hterm a b
  have hres_tendsto :
      Filter.Tendsto
        (fun n ↦ dirichletNorm Ω
          ((K x₀ i i • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedMatrixOp Ω hΩ hK) (uSeq n)))
        Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMSeq_tendsto
      (fun _ ↦ dirichletNorm_nonneg Ω _)
      (fun n ↦ residual_dirichletNorm_matrix_toroidalH01_le Ω hΩ hK i x₀
        (hrSeq_pos n) (hballSeq n) hcol (hoscSeq_ball n))
  exact mem_spectrum_preconditionedMatrixOpC_of_approx_eigenseq hΩ hK (K x₀ i i) uSeq
    (Real.sqrt_pos.mpr (by positivity))
    (fun n ↦ sqrt_two_pi_le_dirichletNorm_toroidalH01 Ω i x₀ (hrSeq_pos n) (hballSeq n))
    hres_tendsto

/-- **Lemma 2.2 for symmetric matrix conductivities**: if `K` is continuous at an interior
point `x₀ ∈ Ω` and `K x₀` is symmetric, then every pointwise eigenvalue `matrixEigenvalue K i x₀`
belongs to the complex spectrum `sp(ℒ⁻¹ 𝒜)`. -/
theorem matrixEigenvalue_mem_spectrum_of_continuousAt
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    {x₀ : Euclid3} (hx₀ : x₀ ∈ (Ω : Set Euclid3)) (hKx₀ : (K x₀).IsSymm)
    (hcont : ContinuousAt K x₀) (i : Fin 3) :
    algebraMap ℝ ℂ (matrixEigenvalue K i x₀) ∈
      spectrum ℂ (preconditionedMatrixOpC Ω hΩ hK) := by
  obtain ⟨U, hU, hy₀, hcont', hdiag⟩ := pointwise_orthDiag_exists Ω hx₀ hKx₀ hcont
  set Ω' := orthPreimageOpens U hU Ω
  set hΩ' := orthPreimageOpens_isBounded hU hΩ
  set K' := orthConjMatrix U K
  set hK' := isEssBoundedMatrixCoeff_orthConjMatrix hU hK
  set y₀ := orthMap Uᵀ x₀
  have hcol : ∀ a : Fin 3, K' y₀ a i = if a = i then K' y₀ i i else 0 := fun a ↦ by
    rw [hdiag]
    by_cases hai : a = i
    · subst hai; simp
    · simp [hai]
  have hmem' := diag_entry_mem_spectrum_of_continuousAt Ω' hΩ' hK' hy₀ hcont' i hcol
  have hlam : K' y₀ i i = matrixEigenvalue K i x₀ := by
    rw [hdiag, diagMatrix_apply]
    simp
  change algebraMap ℝ ℂ (K' y₀ i i) ∈ spectrum ℂ (preconditionedMatrixOpC Ω' hΩ' hK') at hmem'
  rw [hlam, spectrum_preconditionedMatrixOpC_orthConj hΩ hU hK] at hmem'
  exact hmem'

/-- Every real eigenvalue `r ∈ spectrum ℝ (K x₀)` at a continuity point `x₀ ∈ Ω` where `K x₀`
is symmetric belongs to `sp(ℒ⁻¹ 𝒜)`. -/
theorem mem_spectrum_real_mem_spectrum_preconditionedMatrixOpC_of_continuousAt
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    {x₀ : Euclid3} (hx₀ : x₀ ∈ (Ω : Set Euclid3)) (hKx₀ : (K x₀).IsSymm)
    (hcont : ContinuousAt K x₀) {r : ℝ} (hr : r ∈ spectrum ℝ (K x₀)) :
    algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedMatrixOpC Ω hΩ hK) := by
  obtain ⟨i, rfl⟩ := exists_matrixEigenvalue_eq_of_mem_spectrum_real hKx₀ hr
  exact matrixEigenvalue_mem_spectrum_of_continuousAt Ω hΩ hK hx₀ hKx₀ hcont i

/-! ### Lemma 2.4 and Lemma 2.3 for Symmetric Matrix Conductivities -/

private theorem sum_abs_fin3_mul_le (ξ η : Euclid3) :
    (∑ b : Fin 3, |ξ b|) * (∑ a : Fin 3, |η a|) ≤ 3 * ‖ξ‖ * ‖η‖ := by
  have habs : ∀ t : ℝ, t ^ 2 = |t| ^ 2 := fun t ↦ (sq_abs t).symm
  have hsq1 : (∑ b : Fin 3, |ξ b|) ^ 2 ≤ 3 * ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [habs (ξ 0), habs (ξ 1), habs (ξ 2)]
    have h1 : 0 ≤ (|ξ 0| - |ξ 1|) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (|ξ 1| - |ξ 2|) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (|ξ 2| - |ξ 0|) ^ 2 := sq_nonneg _
    linarith
  have hsq2 : (∑ a : Fin 3, |η a|) ^ 2 ≤ 3 * ‖η‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [habs (η 0), habs (η 1), habs (η 2)]
    have h1 : 0 ≤ (|η 0| - |η 1|) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (|η 1| - |η 2|) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (|η 2| - |η 0|) ^ 2 := sq_nonneg _
    linarith
  have hprod_sq : ((∑ b : Fin 3, |ξ b|) * (∑ a : Fin 3, |η a|)) ^ 2 ≤
      (3 * ‖ξ‖ * ‖η‖) ^ 2 := by
    calc
      ((∑ b : Fin 3, |ξ b|) * (∑ a : Fin 3, |η a|)) ^ 2
        = (∑ b : Fin 3, |ξ b|) ^ 2 * (∑ a : Fin 3, |η a|) ^ 2 := by ring
      _ ≤ (3 * ‖ξ‖ ^ 2) * (3 * ‖η‖ ^ 2) :=
          mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
      _ = (3 * ‖ξ‖ * ‖η‖) ^ 2 := by ring
  have hnn1 : 0 ≤ (∑ b : Fin 3, |ξ b|) * (∑ a : Fin 3, |η a|) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hnn2 : 0 ≤ 3 * ‖ξ‖ * ‖η‖ := by positivity
  nlinarith

private theorem abs_weightedMatrixOp_sub_diagMatrix_le {Ω : Opens Euclid3}
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (k : Fin 3 → ℝ) (x₀ : Euclid3) {j m l : Fin 3}
    (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m)
    {a_j a_m h : ℝ} (ha_j : 0 < a_j) (ha_m : 0 < a_m) (hh : 0 < h)
    (hBoxΩ : coordBox3D x₀ j m l a_j a_m h ⊆ (Ω : Set Euclid3))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x ∈ coordBox3D x₀ j m l a_j a_m h,
      ∀ a b : Fin 3, |K x a b - diagMatrix (fun i _ ↦ k i) x a b| ≤ ε)
    (n : ℕ) (v : H01 Ω) :
    let u := boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ h n
    let hDiag := isEssBoundedMatrixCoeff_diagMatrix (isEssBoundedDiagCoeff_const Ω k)
    |weightedMatrixOp Ω hK u v - weightedMatrixOp Ω hDiag u v| ≤
      3 * ε * dirichletNorm Ω u * dirichletNorm Ω v := by
  intro u hDiag
  rw [weightedMatrixOp_apply, weightedMatrixOp_apply,
    ← integral_sub (integrable_weightedMatrix_sum' hK u v)
      (integrable_weightedMatrix_sum' hDiag u v)]
  have hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3),
      ‖(∑ a : Fin 3, ∑ b : Fin 3,
          K x a b * (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a)) -
        (∑ a : Fin 3, ∑ b : Fin 3,
          diagMatrix (fun i _ ↦ k i) x a b *
            (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a))‖ ≤
      (3 * ε) * (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) := by
    filter_upwards [gradient_boxWaveH01_ae Ω x₀ hjm hlj hlm ha_j ha_m hh hBoxΩ h n] with x hxu
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    by_cases hxB : x ∈ coordBox3D x₀ j m l a_j a_m h
    · calc
        |∑ a : Fin 3,
            (∑ b : Fin 3,
                K x a b * (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a) -
              ∑ b : Fin 3,
                diagMatrix (fun i _ ↦ k i) x a b *
                  (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a))|
          ≤ ∑ a : Fin 3, ∑ b : Fin 3,
              |(K x a b - diagMatrix (fun i _ ↦ k i) x a b) *
                (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
              rw [← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              exact Finset.sum_congr rfl fun b _ ↦ by ring_nf
        _ ≤ ∑ a : Fin 3, ∑ b : Fin 3,
              ε * (|TauCeti.W1p.gradient u.toW1p x b| * |TauCeti.W1p.gradient v.toW1p x a|) := by
              refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
              rw [abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right (hclose x hxB a b) (by positivity)
        _ = ε * ((∑ b : Fin 3, |TauCeti.W1p.gradient u.toW1p x b|) *
              (∑ a : Fin 3, |TauCeti.W1p.gradient v.toW1p x a|)) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        _ ≤ ε * (3 * ‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) :=
              mul_le_mul_of_nonneg_left
                (sum_abs_fin3_mul_le (TauCeti.W1p.gradient u.toW1p x)
                  (TauCeti.W1p.gradient v.toW1p x)) hε
        _ = (3 * ε) * (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) := by
              ring
    · have hu0 : TauCeti.W1p.gradient u.toW1p x = 0 := by
        ext i; rw [hxu i, boxWaveGrad_eq_zero_of_not_mem x₀ n hxB i]; simp
      simp [hu0]
  have hgu_lp := Lp.memLp (TauCeti.W1p.gradient u.toW1p)
  have hgv_lp := Lp.memLp (TauCeti.W1p.gradient v.toW1p)
  have hprod_int := hgu_lp.norm.integrable_mul hgv_lp.norm
  have hcs := integral_mul_norm_le_Lp_mul_Lq
    (by constructor <;> norm_num : Real.HolderConjugate 2 2)
    (by convert hgu_lp; norm_num : MemLp (TauCeti.W1p.gradient u.toW1p) (ENNReal.ofReal 2) _)
    (by convert hgv_lp; norm_num : MemLp (TauCeti.W1p.gradient v.toW1p) (ENNReal.ofReal 2) _)
  have hnorm_eq : ∀ w : H01 Ω,
      (∫ x in (Ω : Set Euclid3), ‖TauCeti.W1p.gradient w.toW1p x‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) = dirichletNorm Ω w := fun w ↦ by
    simp_rw [Real.rpow_two]
    rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← dirichletNorm_eq_norm_gradient]
    norm_num
  rw [hnorm_eq u, hnorm_eq v] at hcs
  calc
    ‖∫ x in (Ω : Set Euclid3),
        (∑ a : Fin 3, ∑ b : Fin 3,
            K x a b * (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a) -
          ∑ a : Fin 3, ∑ b : Fin 3,
            diagMatrix (fun i _ ↦ k i) x a b *
              (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a))‖
      ≤ ∫ x in (Ω : Set Euclid3),
          ‖∑ a : Fin 3, ∑ b : Fin 3,
              K x a b * (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a) -
            ∑ a : Fin 3, ∑ b : Fin 3,
              diagMatrix (fun i _ ↦ k i) x a b *
                (TauCeti.W1p.gradient u.toW1p x b * TauCeti.W1p.gradient v.toW1p x a)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set Euclid3),
          (3 * ε) * (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) :=
          integral_mono_ae
            ((integrable_weightedMatrix_sum' hK u v).sub
              (integrable_weightedMatrix_sum' hDiag u v)).norm
            (hprod_int.const_mul (3 * ε)) hpoint
    _ = (3 * ε) * ∫ x in (Ω : Set Euclid3),
          ‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖ :=
          integral_const_mul _ _
    _ ≤ (3 * ε) * (dirichletNorm Ω u * dirichletNorm Ω v) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 3 * ε * dirichletNorm Ω u * dirichletNorm Ω v := by ring

private theorem exists_matrix_continuousAt_approx_step
    {Ω : Opens Euclid3} (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    {x₀ : Euclid3} (hx₀ : x₀ ∈ (Ω : Set Euclid3))
    (hcont : ContinuousAt K x₀)
    {k : Fin 3 → ℝ} (hdiag : K x₀ = diagMatrix (fun i _ ↦ k i) x₀)
    {j m : Fin 3} (hjm : j ≠ m)
    {r : ℝ} (hkj : k j < r) (hkm : r < k m) (p : ℕ) :
    let c₀ := Real.sqrt (Real.pi ^ 2 / 128 *
      (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
       Real.sqrt (r - k j) / Real.sqrt (k m - r)))
    ∃ u_p : H01 Ω,
      c₀ ≤ dirichletNorm Ω u_p ∧
      dirichletNorm Ω
        ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedMatrixOp Ω hΩ hK) u_p) ≤
        2 / (p + 1 : ℝ) := by
  intro c₀
  let l := thirdCoord j m
  have hlj : l ≠ j := thirdCoord_ne_left hjm
  have hlm : l ≠ m := thirdCoord_ne_right hjm
  let C_up := Real.sqrt ((Real.pi ^ 2 / 2) *
    (Real.sqrt (k m - r) / Real.sqrt (r - k j) + Real.sqrt (r - k j) / Real.sqrt (k m - r)) +
    Real.pi ^ 2 * Real.sqrt (r - k j) * Real.sqrt (k m - r) / 32)
  let ε_p : ℝ := 1 / (3 * (p + 1 : ℝ) * (C_up + 1))
  have hε_pos : 0 < ε_p := by dsimp only [ε_p]; positivity
  have hnhds_all : ∀ idx : Fin 3 × Fin 3,
      ∀ᶠ x in nhds x₀, |K x idx.1 idx.2 - K x₀ idx.1 idx.2| ≤ ε_p := fun ⟨a, b⟩ ↦
    ((continuous_apply_apply a b).continuousAt.comp hcont).eventually
      (Metric.closedBall_mem_nhds (K x₀ a b) hε_pos)
  have hopen_int : ∀ᶠ x in nhds x₀,
      x ∈ (Ω : Set Euclid3) ∧
        (∀ a b : Fin 3, |K x a b - K x₀ a b| ≤ ε_p) := by
    refine Filter.Eventually.and (IsOpen.mem_nhds (Opens.isOpen Ω) hx₀) ?_
    simpa [Prod.forall] using Filter.eventually_all.mpr hnhds_all
  rw [Metric.eventually_nhds_iff] at hopen_int
  obtain ⟨δ, hδ, hball⟩ := hopen_int
  let U : Opens Euclid3 := ⟨Metric.ball x₀ δ, Metric.isOpen_ball⟩
  obtain ⟨h_p, hh_p, hBoxU'⟩ := exists_box_subset_of_mem_open (U := U) (Metric.mem_ball_self hδ)
    hjm hlj hlm (Real.sqrt_pos.mpr (sub_pos.mpr hkj)) (Real.sqrt_pos.mpr (sub_pos.mpr hkm))
    zero_lt_one
  let a_j := h_p * Real.sqrt (r - k j)
  let a_m := h_p * Real.sqrt (k m - r)
  have ha_j : 0 < a_j := mul_pos hh_p (Real.sqrt_pos.mpr (sub_pos.mpr hkj))
  have ha_m : 0 < a_m := mul_pos hh_p (Real.sqrt_pos.mpr (sub_pos.mpr hkm))
  have hBoxU : coordBox3D x₀ j m l a_j a_m h_p ⊆ Metric.ball x₀ δ := by
    change coordBox3D x₀ j m l (h_p * Real.sqrt (r - k j))
      (h_p * Real.sqrt (k m - r)) (h_p * 1) ⊆ Metric.ball x₀ δ at hBoxU'
    simpa only [mul_one, a_j, a_m] using hBoxU'
  have hBoxΩ : coordBox3D x₀ j m l a_j a_m h_p ⊆ (Ω : Set Euclid3) :=
    fun x hx ↦ (hball (hBoxU hx)).1
  let C_box : ℝ := Real.sqrt (a_j * a_m * h_p) *
    (3 * (r - k j) * Real.pi / (a_j * Real.sqrt h_p) +
     3 * |r - k m| * Real.pi / (a_m * Real.sqrt h_p) +
     |r - k l| * Real.pi / (Real.sqrt h_p * h_p))
  obtain ⟨N, hN⟩ := exists_nat_gt (C_box * (p + 1 : ℝ))
  let n_p := max N 3
  have hn_p : 3 ≤ n_p := le_max_right N 3
  let u_p := boxWaveH01 Ω x₀ hjm hlj hlm ha_j ha_m hh_p hBoxΩ h_p n_p
  refine ⟨u_p, dirichletNorm_boxWaveH01_lower Ω x₀ hjm hlj hlm hkj hkm hh_p hBoxΩ hn_p, ?_⟩
  have hC_box_nn : 0 ≤ C_box := by dsimp only [C_box]; positivity
  have hterm1 : C_box / (n_p : ℝ) ≤ 1 / (p + 1 : ℝ) := by
    have hgt : C_box * (p + 1 : ℝ) < (n_p : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 3))
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
    linarith
  have hterm2 : 3 * ε_p * C_up ≤ 1 / (p + 1 : ℝ) := by
    dsimp only [ε_p]
    have hCup_nn : 0 ≤ C_up := Real.sqrt_nonneg _
    calc
      3 * (1 / (3 * (p + 1 : ℝ) * (C_up + 1))) * C_up
        = C_up / ((p + 1 : ℝ) * (C_up + 1)) := by field_simp
      _ ≤ (C_up + 1) / ((p + 1 : ℝ) * (C_up + 1)) := by gcongr; linarith
      _ = 1 / (p + 1 : ℝ) := by
          field_simp [(by positivity : (p + 1 : ℝ) ≠ 0), (by linarith : C_up + 1 ≠ 0)]
  refine dirichletNorm_sub_smul_preconditionedMatrixOp_le hΩ hK r u_p (by positivity) fun v ↦ ?_
  have hclose : ∀ x ∈ coordBox3D x₀ j m l a_j a_m h_p,
      ∀ a b : Fin 3, |K x a b - diagMatrix (fun i _ ↦ k i) x a b| ≤ ε_p := by
    intro x hx a b
    have hdiag_ab : diagMatrix (fun i _ ↦ k i) x a b = K x₀ a b := by
      rw [hdiag, diagMatrix_apply, diagMatrix_apply]
    rw [hdiag_ab]
    exact (hball (hBoxU hx)).2 a b
  have hdiff := abs_weightedMatrixOp_sub_diagMatrix_le hK k x₀ hjm hlj hlm
    ha_j ha_m hh_p hBoxΩ hε_pos.le hclose n_p v
  have hup_n : dirichletNorm Ω u_p ≤ C_up :=
    dirichletNorm_boxWaveH01_upper Ω x₀ hjm hlj hlm hkj hkm hh_p hBoxΩ (by omega)
  let hDiagK := isEssBoundedMatrixCoeff_diagMatrix (isEssBoundedDiagCoeff_const Ω k)
  let w := (r • (1 : H01 Ω →L[ℝ] H01 Ω) -
    preconditionedOp Ω hΩ (isEssBoundedDiagCoeff_const Ω k)) u_p
  have hw_pair : dirichletInner Ω w v =
      r * dirichletInner Ω u_p v - weightedMatrixOp Ω hDiagK u_p v := by
    change dirichletInner Ω
      (r • u_p - preconditionedOp Ω hΩ (isEssBoundedDiagCoeff_const Ω k) u_p) v = _
    rw [dirichletInner_sub_left, dirichletInner_smul_left, dirichletInner_preconditionedOp_eq,
      weightedMatrixOp_diagMatrix]
  have hw_norm : dirichletNorm Ω w ≤ C_box / (n_p : ℝ) :=
    dirichletNorm_sub_smul_preconditionedOp_const_boxWaveH01_le hΩ x₀ hjm hlj hlm
      hkj hkm hh_p hBoxΩ (by omega)
  have hw_cs : |dirichletInner Ω w v| ≤ (C_box / (n_p : ℝ)) * dirichletNorm Ω v :=
    (abs_dirichletInner_le Ω w v).trans
      (mul_le_mul_of_nonneg_right hw_norm (dirichletNorm_nonneg Ω v))
  calc
    |r * dirichletInner Ω u_p v - weightedMatrixOp Ω hK u_p v|
      = |dirichletInner Ω w v -
          (weightedMatrixOp Ω hK u_p v - weightedMatrixOp Ω hDiagK u_p v)| := by
          rw [hw_pair]; ring_nf
    _ ≤ |dirichletInner Ω w v| +
          |weightedMatrixOp Ω hK u_p v - weightedMatrixOp Ω hDiagK u_p v| := abs_sub _ _
    _ ≤ (C_box / (n_p : ℝ)) * dirichletNorm Ω v +
          3 * ε_p * dirichletNorm Ω u_p * dirichletNorm Ω v := add_le_add hw_cs hdiff
    _ ≤ (C_box / (n_p : ℝ) + 3 * ε_p * C_up) * dirichletNorm Ω v := by
          have hmul : 3 * ε_p * dirichletNorm Ω u_p ≤ 3 * ε_p * C_up :=
            mul_le_mul_of_nonneg_left hup_n (by positivity)
          nlinarith [dirichletNorm_nonneg Ω v]
    _ ≤ (2 / (p + 1 : ℝ)) * dirichletNorm Ω v := by
          have hsum : C_box / (n_p : ℝ) + 3 * ε_p * C_up ≤ 2 / (p + 1 : ℝ) := by
            linarith [add_le_add hterm1 hterm2,
              show (1 : ℝ) / ((p : ℝ) + 1) + 1 / ((p : ℝ) + 1) = 2 / ((p : ℝ) + 1) by ring]
          exact mul_le_mul_of_nonneg_right hsum (dirichletNorm_nonneg Ω v)

private theorem Icc_subset_realSpectrum_of_Ioo
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : A)
    {a b : ℝ} (hab : a < b)
    (hIoo : Set.Ioo a b ⊆ {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ T}) :
    ∀ r ∈ Set.Icc a b, algebraMap ℝ ℂ r ∈ spectrum ℂ T := by
  have hclosed : IsClosed {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ T} :=
    IsClosed.preimage Complex.continuous_ofReal (spectrum.isClosed T)
  change Set.Icc a b ⊆ {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ T}
  rw [← closure_Ioo hab.ne]
  exact closure_minimal hIoo hclosed

/-- **Spectral gap inclusion at a point of continuity for symmetric matrix conductivities**
(Lemma 2.4, `\label{lem24}`): if `K` is continuous at a single interior point `x₀ ∈ Ω` where
`K x₀` is symmetric and `sup_Ω λ_j < inf_Ω λ_m` (`j ≠ m`), then the entire closed interval
`[sup_Ω λ_j, inf_Ω λ_m]` lies in `sp(ℒ⁻¹ 𝒜)`. -/
theorem Icc_sup_inf_matrixEigenvalue_subset_spectrum_of_continuousAt
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    {x₀ : Euclid3} (hx₀ : x₀ ∈ (Ω : Set Euclid3)) (hKx₀ : (K x₀).IsSymm)
    (hcont : ContinuousAt K x₀)
    {j m : Fin 3} (hjm : j ≠ m)
    (hj_bdd : BddAbove (matrixEigenvalue K j '' (Ω : Set Euclid3)))
    (hm_bdd : BddBelow (matrixEigenvalue K m '' (Ω : Set Euclid3)))
    (hgap : sSup (matrixEigenvalue K j '' (Ω : Set Euclid3)) <
      sInf (matrixEigenvalue K m '' (Ω : Set Euclid3))) :
    ∀ r ∈ Set.Icc (sSup (matrixEigenvalue K j '' (Ω : Set Euclid3)))
        (sInf (matrixEigenvalue K m '' (Ω : Set Euclid3))),
      algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedMatrixOpC Ω hΩ hK) := by
  refine Icc_subset_realSpectrum_of_Ioo (preconditionedMatrixOpC Ω hΩ hK) hgap fun r hr ↦ ?_
  let k : Fin 3 → ℝ := fun i ↦ matrixEigenvalue K i x₀
  have hkj : k j < r := lt_of_le_of_lt (le_csSup hj_bdd ⟨x₀, hx₀, rfl⟩) hr.1
  have hkm : r < k m := lt_of_lt_of_le hr.2 (csInf_le hm_bdd ⟨x₀, hx₀, rfl⟩)
  obtain ⟨U, hU, hy₀, hcont', hdiag⟩ := pointwise_orthDiag_exists Ω hx₀ hKx₀ hcont
  set Ω' := orthPreimageOpens U hU Ω
  set hΩ' := orthPreimageOpens_isBounded hU hΩ
  set K' := orthConjMatrix U K
  set hK' := isEssBoundedMatrixCoeff_orthConjMatrix hU hK
  let c₀ := Real.sqrt (Real.pi ^ 2 / 128 *
    (Real.sqrt (k m - r) / Real.sqrt (r - k j) +
     Real.sqrt (r - k j) / Real.sqrt (k m - r)))
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by
    have := Real.sqrt_pos.mpr (sub_pos.mpr hkj)
    have := Real.sqrt_pos.mpr (sub_pos.mpr hkm)
    positivity)
  choose u_seq hlow_seq hres_seq using
    exists_matrix_continuousAt_approx_step hΩ' hK' hy₀ hcont' hdiag hjm hkj hkm
  have hres_tendsto :
      Filter.Tendsto
        (fun p ↦ dirichletNorm Ω'
          ((r • (1 : H01 Ω' →L[ℝ] H01 Ω') - preconditionedMatrixOp Ω' hΩ' hK') (u_seq p)))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
      (fun p ↦ dirichletNorm_nonneg Ω' _) (fun p ↦ ?_)
    have hres := hres_seq p
    dsimp only [Function.comp_apply]
    push_cast at hres ⊢
    exact hres
  have hmem' := mem_spectrum_preconditionedMatrixOpC_of_approx_eigenseq
    hΩ' hK' r u_seq hc₀ hlow_seq hres_tendsto
  rwa [spectrum_preconditionedMatrixOpC_orthConj hΩ hU hK] at hmem'

/-- **Spectral gap inclusion on a subdomain of constant symmetric matrix conductivity**
(Lemma 2.3, `\label{lem23}`): if `K` is symmetric and constant on some nonempty open subdomain
`S ⊆ Ω` and `sup_Ω λ_j < inf_Ω λ_m` (`j ≠ m`), then the entire closed interval
`[sup_Ω λ_j, inf_Ω λ_m]` lies in `sp(ℒ⁻¹ 𝒜)`. -/
theorem Icc_sup_inf_matrixEigenvalue_subset_spectrum_of_constOn
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    {S : Opens Euclid3} (hSΩ : (S : Set Euclid3) ⊆ (Ω : Set Euclid3))
    (hSne : (S : Set Euclid3).Nonempty)
    (hK_symm : ∀ x ∈ (S : Set Euclid3), (K x).IsSymm)
    (hconst : ∃ K₀ : Matrix (Fin 3) (Fin 3) ℝ, ∀ x ∈ (S : Set Euclid3), K x = K₀)
    {j m : Fin 3} (hjm : j ≠ m)
    (hj_bdd : BddAbove (matrixEigenvalue K j '' (Ω : Set Euclid3)))
    (hm_bdd : BddBelow (matrixEigenvalue K m '' (Ω : Set Euclid3)))
    (hgap : sSup (matrixEigenvalue K j '' (Ω : Set Euclid3)) <
      sInf (matrixEigenvalue K m '' (Ω : Set Euclid3))) :
    ∀ r ∈ Set.Icc (sSup (matrixEigenvalue K j '' (Ω : Set Euclid3)))
        (sInf (matrixEigenvalue K m '' (Ω : Set Euclid3))),
      algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedMatrixOpC Ω hΩ hK) := by
  obtain ⟨x₀, hx₀S⟩ := hSne
  obtain ⟨K₀, hK₀⟩ := hconst
  have hx₀Ω : x₀ ∈ (Ω : Set Euclid3) := hSΩ hx₀S
  have hKx₀ : (K x₀).IsSymm := hK_symm x₀ hx₀S
  have hcont : ContinuousAt K x₀ := by
    refine (continuousAt_const (y := K₀)).congr ?_
    filter_upwards [S.isOpen.mem_nhds hx₀S] with x hx
    exact (hK₀ x hx).symm
  exact Icc_sup_inf_matrixEigenvalue_subset_spectrum_of_continuousAt
    Ω hΩ hK hx₀Ω hKx₀ hcont hjm hj_bdd hm_bdd hgap

end Papers.arxiv_2306_10604

end
