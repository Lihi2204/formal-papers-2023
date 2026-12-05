module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André L. Marchildon and David W. Zingg, "A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes", arXiv:2307.05855 (v1),
https://arxiv.org/abs/2307.05855v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_05855.KernelPositivity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# General Radial Gradient-Enhanced Kernels and Gaussian Scale-Mixture Positivity

This module provides the shared radial gradient-enhanced kernel matrix constructor
(`radialGradMatrix`), preconditioning congruence identity, Gaussian scale-mixture positive
semidefiniteness theorem (`posSemidef_radialGradMatrix_of_mixture`), and `O(n_x d)`
correlation-matrix condition-number helper used in Section 6.2 of André L. Marchildon and David
W. Zingg, *A Solution to the Ill-Conditioning of Gradient-Enhanced Covariance Matrices for Gaussian
Processes* (`arXiv:2307.05855v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_05855.radialGradMatrix`,
  `Papers.arxiv_2307_05855.radialGradMatrix_def`.
- `Papers.arxiv_2307_05855.isSymm_radialGradMatrix`,
  `Papers.arxiv_2307_05855.precond_conj_radialGradMatrix`,
  `Papers.arxiv_2307_05855.precondMatrix_eq_sqrt_diag_of`.
- `Papers.arxiv_2307_05855.posSemidef_radialGradMatrix_of_mixture`,
  `Papers.arxiv_2307_05855.l2CondNumber_gradIdx_correlationMatrix_le`.

## Source correspondence

- `Sections/paper_core.tex` (`arXiv:2307.05855v1`), Section 6.2 (l. 581–595):
  generalized preconditioner `Eq_Pmat_gen`, preconditioning `P⁻¹ K_∇ P⁻¹`, scale-mixture positive
  semidefiniteness, and trace `O(n_x d)` conditioning bound via `Eq_etaKg_w_trace`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology
open MeasureTheory

namespace Papers.arxiv_2307_05855

private lemma scaledSqSum_symm {d : ℕ} (γ x y : Fin d → ℝ) :
    (∑ i : Fin d, (γ i * (x i - y i)) ^ 2) = ∑ i : Fin d, (γ i * (y i - x i)) ^ 2 :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma scaledSqSum_scaledPoints {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (a b : Fin n_x) :
    (∑ l : Fin d, (scaledPoints X γ a l - scaledPoints X γ b l) ^ 2) =
      ∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2 :=
  Finset.sum_congr rfl fun _ _ ↦ by simp only [scaledPoints_apply]; ring

/-- Gradient-enhanced kernel matrix built from radial profile functions `ϕ₀`, `ϕ₁`, `ϕ₂` of the
squared scaled distance `q = ∑ l, (γ l * (x l - y l))²`:
- `(inl a, inl b)`: `ϕ₀ q`,
- `(inl a, inr (j, b))`: `γ_j² (x_j - y_j) ϕ₁ q`,
- `(inr (i, a), inl b)`: `-γ_i² (x_i - y_i) ϕ₁ q`,
- `(inr (i, a), inr (j, b))`: `δ_{ij} γ_i² ϕ₁ q - γ_i² γ_j² (x_i - y_i) (x_j - y_j) ϕ₂ q`. -/
noncomputable def radialGradMatrix {n_x d : ℕ} (ϕ₀ ϕ₁ ϕ₂ : ℝ → ℝ)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | Sum.inl a, Sum.inl b => ϕ₀ (∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2)
    | Sum.inl a, Sum.inr (j, b) =>
        (γ j) ^ 2 * (X a j - X b j) * ϕ₁ (∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2)
    | Sum.inr (i, a), Sum.inl b =>
        -(γ i) ^ 2 * (X a i - X b i) * ϕ₁ (∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2)
    | Sum.inr (i, a), Sum.inr (j, b) =>
        (if i = j then (γ i) ^ 2 else 0) * ϕ₁ (∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2) -
          (γ i) ^ 2 * (γ j) ^ 2 * (X a i - X b i) * (X a j - X b j) *
            ϕ₂ (∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2)

/-- Definitional expansion of `radialGradMatrix`. -/
theorem radialGradMatrix_def {n_x d : ℕ} (ϕ₀ ϕ₁ ϕ₂ : ℝ → ℝ)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    radialGradMatrix ϕ₀ ϕ₁ ϕ₂ X γ =
      Matrix.of fun u v ↦ match u, v with
        | Sum.inl a, Sum.inl b => ϕ₀ (∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2)
        | Sum.inl a, Sum.inr (j, b) =>
            (γ j) ^ 2 * (X a j - X b j) * ϕ₁ (∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2)
        | Sum.inr (i, a), Sum.inl b =>
            -(γ i) ^ 2 * (X a i - X b i) * ϕ₁ (∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2)
        | Sum.inr (i, a), Sum.inr (j, b) =>
            (if i = j then (γ i) ^ 2 else 0) * ϕ₁ (∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2) -
              (γ i) ^ 2 * (γ j) ^ 2 * (X a i - X b i) * (X a j - X b j) *
                ϕ₂ (∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2) := by
  rfl

/-- `radialGradMatrix ϕ₀ ϕ₁ ϕ₂ X γ` is symmetric for arbitrary profile functions `ϕ₀, ϕ₁, ϕ₂`. -/
theorem isSymm_radialGradMatrix {n_x d : ℕ} (ϕ₀ ϕ₁ ϕ₂ : ℝ → ℝ)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) : (radialGradMatrix ϕ₀ ϕ₁ ϕ₂ X γ).IsSymm := by
  ext u v; rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
  · simp only [Matrix.transpose_apply, radialGradMatrix_def, Matrix.of_apply,
      scaledSqSum_symm γ (X b) (X a)]
  · simp only [Matrix.transpose_apply, radialGradMatrix_def, Matrix.of_apply,
      scaledSqSum_symm γ (X b) (X a)]; ring
  · simp only [Matrix.transpose_apply, radialGradMatrix_def, Matrix.of_apply,
      scaledSqSum_symm γ (X b) (X a)]; ring
  · simp only [Matrix.transpose_apply, radialGradMatrix_def, Matrix.of_apply,
      scaledSqSum_symm γ (X b) (X a)]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp only [hij, Ne.symm hij, ↓reduceIte]; ring

/-- Diagonal preconditioning congruence `P⁻¹ * radialGradMatrix * P⁻¹` replaces `X` by
`scaledPoints X γ` and `γ` by `fun _ ↦ 1`, whenever `∀ j, γ j ≠ 0`. -/
theorem precond_conj_radialGradMatrix {n_x d : ℕ} (ϕ₀ ϕ₁ ϕ₂ : ℝ → ℝ)
    (X : Fin n_x → Fin d → ℝ) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ≠ 0) :
    (precondMatrix (n_x := n_x) γ)⁻¹ * radialGradMatrix ϕ₀ ϕ₁ ϕ₂ X γ *
        (precondMatrix (n_x := n_x) γ)⁻¹ =
      radialGradMatrix ϕ₀ ϕ₁ ϕ₂ (scaledPoints X γ) (fun _ ↦ 1) := by
  rw [precondMatrix_inv hγ]; ext u v
  rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, radialGradMatrix_def, Matrix.of_apply,
      one_mul, mul_one, scaledSqSum_scaledPoints]
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, radialGradMatrix_def, Matrix.of_apply,
      one_mul, mul_one, one_pow, scaledPoints_apply]
    field_simp [hγ j]
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, radialGradMatrix_def, Matrix.of_apply,
      one_mul, mul_one, one_pow, scaledPoints_apply]
    field_simp [hγ i]
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, radialGradMatrix_def, Matrix.of_apply,
      one_mul, one_pow, scaledPoints_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; field_simp [hγ i]
    · simp only [hij, ↓reduceIte, zero_mul, zero_sub]; field_simp [hγ i, hγ j]

/-- Generalized `Eq_Pmat_gen` identification: for `γ ≥ 0`, any matrix `M` with diagonal `1` on
value indices and `γ_i²` on gradient indices has `precondMatrix γ = diagonal (fun u ↦ √(M u u))`. -/
theorem precondMatrix_eq_sqrt_diag_of {n_x d : ℕ}
    (M : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ) {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j)
    (hd : ∀ u, M u u = match u with | Sum.inl _ => 1 | Sum.inr (i, _) => (γ i) ^ 2) :
    precondMatrix (n_x := n_x) γ = Matrix.diagonal fun u ↦ Real.sqrt (M u u) := by
  rw [precondMatrix_def]; congr 1; ext u
  rcases u with _ | ⟨i, _⟩ <;> simp [hd, Real.sqrt_sq (hγ _)]

/-- **Gaussian scale-mixture positive semidefiniteness**: whenever `ϕ₀, ϕ₁, ϕ₂` arise as moments
`∫ scale(s)^k exp(-(1/2) scale(s) q) w(s) dμ(s)` (`k = 0, 1, 2`) against a measure `μ` with
`scale > 0` `μ`-a.e. and `w ≥ 0` `μ`-a.e., `radialGradMatrix ϕ₀ ϕ₁ ϕ₂ X γ` is positive
semidefinite. -/
theorem posSemidef_radialGradMatrix_of_mixture {n_x d : ℕ} {ϕ₀ ϕ₁ ϕ₂ : ℝ → ℝ}
    {μ : Measure ℝ} {scale w : ℝ → ℝ} (hscale : ∀ᵐ s ∂μ, 0 < scale s) (hw : ∀ᵐ s ∂μ, 0 ≤ w s)
    (hint : ∀ k ≤ 2, ∀ q ≥ 0,
      Integrable (fun s ↦ scale s ^ k * Real.exp (-(1 / 2 : ℝ) * scale s * q) * w s) μ)
    (h0 : ∀ q ≥ 0, ϕ₀ q = ∫ s, Real.exp (-(1 / 2 : ℝ) * scale s * q) * w s ∂μ)
    (h1 : ∀ q ≥ 0, ϕ₁ q = ∫ s, scale s * Real.exp (-(1 / 2 : ℝ) * scale s * q) * w s ∂μ)
    (h2 : ∀ q ≥ 0, ϕ₂ q = ∫ s, scale s ^ 2 * Real.exp (-(1 / 2 : ℝ) * scale s * q) * w s ∂μ)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (radialGradMatrix ϕ₀ ϕ₁ ϕ₂ X γ).PosSemidef := by
  have hint0 (q : ℝ) (hq : 0 ≤ q) := by simpa only [pow_zero, one_mul] using hint 0 (by omega) q hq
  have hint1 (q : ℝ) (hq : 0 ≤ q) := by simpa only [pow_one] using hint 1 (by omega) q hq
  have hint2 (q : ℝ) (hq : 0 ≤ q) := hint 2 le_rfl q hq
  have hgk (a b : Fin n_x) {s : ℝ} (hs : 0 < scale s) :
      gaussianKernel (fun l ↦ Real.sqrt (scale s) * γ l) (X a) (X b) =
        Real.exp (-(1 / 2 : ℝ) * scale s * ∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2) := by
    rw [gaussianKernel_def]; congr 1
    have hsum : (∑ l : Fin d, (Real.sqrt (scale s) * γ l) ^ 2 * (X a l - X b l) ^ 2) =
        scale s * ∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt hs.le]; ring
    rw [hsum]; ring
  have hEntry (u v : GradIdx n_x d) :
      Integrable (fun s ↦ gradKernelMatrix X (fun l ↦ Real.sqrt (scale s) * γ l) u v * w s) μ ∧
      radialGradMatrix ϕ₀ ϕ₁ ϕ₂ X γ u v =
        ∫ s, gradKernelMatrix X (fun l ↦ Real.sqrt (scale s) * γ l) u v * w s ∂μ := by
    rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩ <;>
      (set q := ∑ l : Fin d, (γ l * (X a l - X b l)) ^ 2
       have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hae : (fun s ↦ gradKernelMatrix X (fun l ↦ Real.sqrt (scale s) * γ l)
          (Sum.inl a) (Sum.inl b) * w s) =ᵐ[μ]
          fun s ↦ Real.exp (-(1 / 2 : ℝ) * scale s * q) * w s := by
        filter_upwards [hscale] with s hs; simp [gradKernelMatrix_inl_inl, hgk a b hs, q]
      exact ⟨(hint0 q hq).congr hae.symm, by rw [integral_congr_ae hae, ← h0 q hq]; rfl⟩
    · set c := (γ j) ^ 2 * (X a j - X b j)
      have hae : (fun s ↦ gradKernelMatrix X (fun l ↦ Real.sqrt (scale s) * γ l)
          (Sum.inl a) (Sum.inr (j, b)) * w s) =ᵐ[μ]
          fun s ↦ c * (scale s * Real.exp (-(1 / 2 : ℝ) * scale s * q) * w s) := by
        filter_upwards [hscale] with s hs
        simp [gradKernelMatrix_inl_inr, gaussianKernelDerivRight_def, mul_pow,
          Real.sq_sqrt hs.le, hgk a b hs, c, q]; ring
      exact ⟨((hint1 q hq).const_mul c).congr hae.symm,
        by rw [integral_congr_ae hae, integral_const_mul, ← h1 q hq]; rfl⟩
    · set c := -(γ i) ^ 2 * (X a i - X b i)
      have hae : (fun s ↦ gradKernelMatrix X (fun l ↦ Real.sqrt (scale s) * γ l)
          (Sum.inr (i, a)) (Sum.inl b) * w s) =ᵐ[μ]
          fun s ↦ c * (scale s * Real.exp (-(1 / 2 : ℝ) * scale s * q) * w s) := by
        filter_upwards [hscale] with s hs
        simp [gradKernelMatrix_inr_inl, gaussianKernelDerivLeft_def, mul_pow,
          Real.sq_sqrt hs.le, hgk a b hs, c, q]; ring
      exact ⟨((hint1 q hq).const_mul c).congr hae.symm,
        by rw [integral_congr_ae hae, integral_const_mul, ← h1 q hq]; rfl⟩
    · set c₁ := if i = j then (γ i) ^ 2 else 0
      set c₂ := (γ i) ^ 2 * (γ j) ^ 2 * (X a i - X b i) * (X a j - X b j)
      have hae : (fun s ↦ gradKernelMatrix X (fun l ↦ Real.sqrt (scale s) * γ l)
          (Sum.inr (i, a)) (Sum.inr (j, b)) * w s) =ᵐ[μ]
          fun s ↦ c₁ * (scale s * Real.exp (-(1 / 2 : ℝ) * scale s * q) * w s) -
            c₂ * (scale s ^ 2 * Real.exp (-(1 / 2 : ℝ) * scale s * q) * w s) := by
        filter_upwards [hscale] with s hs
        simp only [gradKernelMatrix_inr_inr, gaussianKernelMixedDeriv_def, mul_pow,
          Real.sq_sqrt hs.le, hgk a b hs, c₁, c₂, q]
        by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring
      refine ⟨(((hint1 q hq).const_mul c₁).sub ((hint2 q hq).const_mul c₂)).congr hae.symm, ?_⟩
      rw [integral_congr_ae hae, integral_sub ((hint1 q hq).const_mul c₁)
        ((hint2 q hq).const_mul c₂), integral_const_mul, integral_const_mul, ← h1 q hq, ← h2 q hq]
      rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_radialGradMatrix _ _ _ X γ) fun c ↦ ?_
  have hmul (M : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ) :
      c ⬝ᵥ (M *ᵥ c) = ∑ p : GradIdx n_x d × GradIdx n_x d, c p.1 * c p.2 * M p.1 p.2 := by
    rw [Fintype.sum_prod_type]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_eq :
      (∑ p : GradIdx n_x d × GradIdx n_x d,
        c p.1 * c p.2 * radialGradMatrix ϕ₀ ϕ₁ ϕ₂ X γ p.1 p.2) =
      ∑ p : GradIdx n_x d × GradIdx n_x d, ∫ s, c p.1 * c p.2 *
        (gradKernelMatrix X (fun l ↦ Real.sqrt (scale s) * γ l) p.1 p.2 * w s) ∂μ :=
    Finset.sum_congr rfl fun p _ ↦ by rw [(hEntry p.1 p.2).2, ← integral_const_mul]
  have hlin := (MeasureTheory.integral_finsetSum
    (Finset.univ : Finset (GradIdx n_x d × GradIdx n_x d))
    fun p _ ↦ (hEntry p.1 p.2).1.const_mul (c p.1 * c p.2)).symm
  have hquad :
      (∫ s, (∑ p : GradIdx n_x d × GradIdx n_x d, c p.1 * c p.2 *
        (gradKernelMatrix X (fun l ↦ Real.sqrt (scale s) * γ l) p.1 p.2 * w s)) ∂μ) =
      ∫ s, (c ⬝ᵥ (gradKernelMatrix X (fun l ↦ Real.sqrt (scale s) * γ l) *ᵥ c)) * w s ∂μ := by
    congr 1; ext s; rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change 0 ≤ c ⬝ᵥ (radialGradMatrix ϕ₀ ϕ₁ ϕ₂ X γ *ᵥ c)
  rw [hmul, hsum_eq, hlin, hquad]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hw] with s hs
  exact mul_nonneg ((posSemidef_gradKernelMatrix X _).dotProduct_mulVec_nonneg c) hs

/-- General `O(n_x d)` trace condition-number bound specialized to correlation matrices indexed by
`GradIdx n_x d` (Section 6.2, `Eq_etaKg_w_trace` / `Eq_req_etaKgtil_w_trace`). -/
theorem l2CondNumber_gradIdx_correlationMatrix_le {n_x d : ℕ} (hn : 1 ≤ n_x)
    {C : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ} (hC : IsCorrelationMatrix C)
    {σ_K κ_max η : ℝ} (hσ : σ_K ≠ 0) (hκ : 1 < κ_max) (hη : etaKgtilTrace n_x d κ_max ≤ η) :
    (σ_K ^ 2 • (C + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))).l2CondNumber ≤ κ_max := by
  have : Nonempty (GradIdx n_x d) := ⟨Sum.inl ⟨0, hn⟩⟩
  refine l2CondNumber_correlationMatrix_le hC hσ hκ ?_
  have hcard : (Fintype.card (GradIdx n_x d) : ℝ) = (n_x : ℝ) * ((d : ℝ) + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [hcard, ← etaKgtilTrace_def]; exact hη

end Papers.arxiv_2307_05855
