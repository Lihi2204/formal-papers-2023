module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankalp Tiwari, Anindya Chatterjee,
   "Solution of planar elastic stress problems using stress basis functions", arXiv:2304.13251,
   https://arxiv.org/abs/2304.13251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2304_13251.Defs
public import Papers.arxiv_2304_13251.PlanarTrace
public import Papers.arxiv_2304_13251.ResidualBasis

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strain-Energy and Planar-Trace Galerkin Solution Methods

Formalization of Sections 3.1–3.2 of `arXiv:2304.13251v1` (*Solution of planar elastic stress
problems using stress basis functions*, Tiwari & Chatterjee), building on the residual-stress
spectral basis in `ResidualBasis.lean` and Theorem 3.1 in `PlanarTrace.lean`:

1. **Strain-energy Galerkin method (`\ref{gleb}`, `\ref{simpMaf}`, `\ref{hetero}`)**:
   `galerkinComplianceMatrix`, `galerkinComplianceRHS`, `galerkinApproxStress`, symmetry and
   strict positive definiteness (`galerkinComplianceMatrix_posDef`,
   `galerkinComplianceMatrix_posDef_of_orthonormal`), normal-equation optimality, Céa
   quasi-optimality (`strainEnergy_galerkin_projection`), and convergence
   (`strainEnergy_galerkin_convergence`).
2. **Planar-trace Galerkin method (`\ref{simpMaf}`, `\ref{af}`, `\ref{homo}`)**:
   `galerkinTraceMatrix`, `galerkinTraceRHS`, `galerkinBodyForceTraceRHS`, diagonalization
   `M_T = I_N` and `a = f_T` (`trace_galerkin_matrix_eq_one_of_orthonormal`,
   `trace_galerkin_matrix_eq_one_of_airyStress`, `trace_galerkin_matrix_eq_one_of_starConvex`,
   `trace_galerkin_diagonal_eq`), trace-energy projection and convergence
   (`traceEnergy_galerkin_projection`, `traceEnergy_galerkin_convergence`), and induced
   strain-energy convergence (`strainEnergy_galerkin_convergence_of_trace`).

## Main declarations

- `Papers.arxiv_2304_13251.galerkinComplianceMatrix`, `galerkinComplianceRHS`,
  `galerkinApproxStress`
- `Papers.arxiv_2304_13251.galerkinComplianceMatrix_posDef`
- `Papers.arxiv_2304_13251.galerkinComplianceMatrix_posDef_of_orthonormal`
- `Papers.arxiv_2304_13251.strainEnergy_galerkin_normal_eq`
- `Papers.arxiv_2304_13251.strainEnergy_galerkin_projection`
- `Papers.arxiv_2304_13251.strainEnergy_galerkin_convergence`
- `Papers.arxiv_2304_13251.galerkinTraceMatrix`, `galerkinTraceRHS`,
  `galerkinBodyForceTraceRHS`
- `Papers.arxiv_2304_13251.trace_galerkin_matrix_eq_one_of_orthonormal`
- `Papers.arxiv_2304_13251.trace_galerkin_matrix_eq_one_of_airyStress`
- `Papers.arxiv_2304_13251.trace_galerkin_matrix_eq_one_of_starConvex`
- `Papers.arxiv_2304_13251.trace_galerkin_diagonal_eq`
- `Papers.arxiv_2304_13251.traceEnergy_galerkin_projection`,
  `traceEnergy_galerkin_convergence`
- `Papers.arxiv_2304_13251.strainEnergy_galerkin_convergence_of_trace`

## Source correspondence

- `ManuscriptArXiv.tex:432-564` (Section 3)

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13251

open Elasticity Filter Matrix MeasureTheory Set Topology TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Section 3.1 Strain-Energy Galerkin Method (`\ref{gleb}`, `\ref{simpMaf}`) -/

section StrainEnergyGalerkin

variable {d : ℕ}

/-- Strain-energy Galerkin stiffness matrix `M(i, j) = \int_Ω C⁻¹ φ_j · φ_i \, dA`. -/
def galerkinComplianceMatrix (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ complianceBilin CInv Ω (φ j) (φ i)

theorem galerkinComplianceMatrix_apply
    (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (i j : Fin N) :
    galerkinComplianceMatrix CInv Ω φ i j = complianceBilin CInv Ω (φ j) (φ i) := by rfl

/-- Strain-energy Galerkin right-hand side `f(i) = -\int_Ω C⁻¹ σ_p · φ_i \, dA`. -/
def galerkinComplianceRHS (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ_p : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Fin N → ℝ :=
  fun i ↦ -complianceBilin CInv Ω σ_p (φ i)

theorem galerkinComplianceRHS_apply
    (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ_p : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (i : Fin N) :
    galerkinComplianceRHS CInv Ω σ_p φ i = -complianceBilin CInv Ω σ_p (φ i) := by rfl

/-- Finite-rank Galerkin stress approximation `σ^N = σ_p + \sum_{i=1}^N a_i φ_i`. -/
def galerkinApproxStress (σ_p : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (a : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
  fun x ↦ σ_p x + ∑ i : Fin N, a i • φ i x

theorem galerkinApproxStress_def (σ_p : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {N : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (a : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    galerkinApproxStress σ_p φ a x = σ_p x + ∑ i : Fin N, a i • φ i x := by rfl

/-- Major symmetry of `C⁻¹` implies symmetry of `galerkinComplianceMatrix`. -/
theorem galerkinComplianceMatrix_isSymm
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hΩ : MeasurableSet Ω) (hMaj : ∀ x ∈ Ω, HasMajorSymm (CInv x)) :
    (galerkinComplianceMatrix CInv Ω φ).IsSymm := by
  ext i j; simp only [transpose_apply, galerkinComplianceMatrix_apply, complianceBilin_def]
  exact setIntegral_congr_fun hΩ fun x hx ↦ frobenius_inner_applyMatrix_comm (hMaj x hx) _ _

private theorem applyMatrix_sum_right {κ : Type*} (s : Finset κ) (C : FourthOrderTensor (Fin d))
    (F : κ → Matrix (Fin d) (Fin d) ℝ) :
    applyMatrix C (∑ r ∈ s, F r) = ∑ r ∈ s, applyMatrix C (F r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, applyMatrix_add_right, ih, Finset.sum_insert ha]

private theorem isSymm_finset_sum {ι : Type*} (s : Finset ι)
    {M : ι → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i ∈ s, (M i).IsSymm) :
    (∑ i ∈ s, M i).IsSymm :=
  Finset.sum_induction M (fun A ↦ A.IsSymm) (fun _ _ ha hb ↦ ha.add hb) Matrix.isSymm_zero hM

private theorem memLp_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E} {p : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    exact heq ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem frobenius_smul_inner_smul (a b : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪a • A, b • B⟫_ℝ = (a * b) * ⟪A, B⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.smul_apply, smul_eq_mul]; ring

private theorem integrableOn_inner_of_memLp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    IntegrableOn (fun x ↦ ⟪f x, g x⟫_ℝ) Ω :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ (norm_inner_le_norm (f x) (g x)).trans_eq (by simp))

/-- **Positive definiteness of `galerkinComplianceMatrix`**: under uniform lower compliance
coercivity `γ ‖S‖² ≤ ⟪C⁻¹ S, S⟫` (`γ > 0`) on symmetric matrices and `L²(Ω)`-linear
independence of `{φ_0, …, φ_{N-1}}`, the Galerkin matrix `M` is strictly positive definite. -/
theorem galerkinComplianceMatrix_posDef
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hΩ : MeasurableSet Ω) (hMaj : ∀ x ∈ Ω, HasMajorSymm (CInv x))
    (hγ : 0 < γ) (hCoerc : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ,
      S.IsSymm → γ * ‖S‖ ^ 2 ≤ ⟪applyMatrix (CInv x) S, S⟫_ℝ)
    (hφ_symm : ∀ i x, x ∈ Ω → (φ i x).IsSymm)
    (hφ_int : ∀ i j, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ) Ω)
    (hφ_mem : ∀ i, MemLp (φ i) 2 (volume.restrict Ω))
    (hIndep : ∀ c : Fin N → ℝ, c ≠ 0 → 0 < ∫ x in Ω, ‖∑ i : Fin N, c i • φ i x‖ ^ 2) :
    (galerkinComplianceMatrix CInv Ω φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact galerkinComplianceMatrix_isSymm hΩ hMaj) fun c hc ↦ ?_
  simp only [star_trivial]
  have hint : ∀ i j : Fin N,
      IntegrableOn (fun x ↦ (c i * c j) * ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ) Ω :=
    fun i j ↦ (hφ_int i j).const_mul _
  have hquad_eq : ∀ x,
      (∑ i : Fin N, ∑ j : Fin N, (c i * c j) * ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ) =
      ⟪applyMatrix (CInv x) (∑ j : Fin N, c j • φ j x), ∑ i : Fin N, c i • φ i x⟫_ℝ := fun x ↦ by
    rw [inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [applyMatrix_sum_right, sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [applyMatrix_smul_right]; simpa [mul_comm] using
      (frobenius_smul_inner_smul (c j) (c i) (applyMatrix (CInv x) (φ j x)) (φ i x)).symm
  have hbilin : c ⬝ᵥ (galerkinComplianceMatrix CInv Ω φ *ᵥ c) =
      ∫ x in Ω, ⟪applyMatrix (CInv x) (∑ j : Fin N, c j • φ j x),
        ∑ i : Fin N, c i • φ i x⟫_ℝ := by
    simp only [dotProduct, Matrix.mulVec, galerkinComplianceMatrix_apply, complianceBilin_def,
      Finset.mul_sum]
    have hterm : ∀ i j : Fin N,
        c i * ((∫ x in Ω, ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ) * c j) =
        ∫ x in Ω, (c i * c j) * ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ := fun i j ↦ by
      rw [← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    simp_rw [hterm, fun i : Fin N ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    exact setIntegral_congr_fun hΩ fun x _ ↦ hquad_eq x
  rw [hbilin]
  have hsum_mem := memLp_finset_sum_fun Finset.univ fun i _ ↦ (hφ_mem i).const_smul (c i)
  have hquad_int : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (∑ j : Fin N, c j • φ j x),
      ∑ i : Fin N, c i • φ i x⟫_ℝ) Ω :=
    IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j) (fun x _ ↦ hquad_eq x) hΩ
  have hmono := setIntegral_mono_on (hsum_mem.norm.integrable_sq.const_mul γ) hquad_int hΩ
    fun x hx ↦ hCoerc x hx _
      (isSymm_finset_sum Finset.univ fun i _ ↦ (hφ_symm i x hx).smul (c i))
  exact lt_of_lt_of_le (by rw [integral_const_mul]; exact mul_pos hγ (hIndep c hc)) hmono

/-- Orthonormality of `{φ_0, …, φ_{N-1}}` in `L²(Ω)` together with uniform lower compliance
coercivity yields strict positive definiteness of `galerkinComplianceMatrix`. -/
theorem galerkinComplianceMatrix_posDef_of_orthonormal
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hΩ : MeasurableSet Ω) (hMaj : ∀ x ∈ Ω, HasMajorSymm (CInv x))
    (hγ : 0 < γ) (hCoerc : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ,
      S.IsSymm → γ * ‖S‖ ^ 2 ≤ ⟪applyMatrix (CInv x) S, S⟫_ℝ)
    (hφ_symm : ∀ i x, x ∈ Ω → (φ i x).IsSymm)
    (hφ_int : ∀ i j, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ) Ω)
    (hφ_mem : ∀ i, MemLp (φ i) 2 (volume.restrict Ω))
    (hOrth : ∀ i j : Fin N, ∫ x in Ω, ⟪φ i x, φ j x⟫_ℝ = if i = j then 1 else 0) :
    (galerkinComplianceMatrix CInv Ω φ).PosDef := by
  refine galerkinComplianceMatrix_posDef hΩ hMaj hγ hCoerc hφ_symm hφ_int hφ_mem fun c hc ↦ ?_
  have hint : ∀ i j : Fin N, IntegrableOn (fun x ↦ (c i * c j) * ⟪φ i x, φ j x⟫_ℝ) Ω :=
    fun i j ↦ (integrableOn_inner_of_memLp (hφ_mem i) (hφ_mem j)).const_mul _
  have hsq : ∀ x, ‖∑ i : Fin N, c i • φ i x‖ ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * ⟪φ i x, φ j x⟫_ℝ := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ frobenius_smul_inner_smul (c i) (c j) (φ i x) (φ j x)
  have heq : ∫ x in Ω, ‖∑ i : Fin N, c i • φ i x‖ ^ 2 = ∑ i : Fin N, c i ^ 2 := by
    rw [setIntegral_congr_fun hΩ fun x _ ↦ hsq x, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]; simp_rw [integral_const_mul, hOrth]
    simp [sq]
  rw [heq]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ i₀))

/-- Positive definiteness guarantees nonsingularity of `galerkinComplianceMatrix`. -/
theorem galerkinComplianceMatrix_det_ne_zero
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPos : (galerkinComplianceMatrix CInv Ω φ).PosDef) :
    (galerkinComplianceMatrix CInv Ω φ).det ≠ 0 := hPos.det_pos.ne'

/-- Matrix inversion `a = M⁻¹ *ᵥ f` solves `M *ᵥ a = f` (`ManuscriptArXiv.tex:477`). -/
theorem galerkinComplianceMatrix_mulVec_inv
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPos : (galerkinComplianceMatrix CInv Ω φ).PosDef) (f : Fin N → ℝ) :
    (galerkinComplianceMatrix CInv Ω φ) *ᵥ ((galerkinComplianceMatrix CInv Ω φ)⁻¹ *ᵥ f) = f := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (galerkinComplianceMatrix_det_ne_zero hPos)),
    Matrix.one_mulVec]

private theorem complianceBilin_approx_apply
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ_p : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (a : Fin N → ℝ) (i : Fin N) (hΩ : MeasurableSet Ω)
    (hσp_int : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ_p x), φ i x⟫_ℝ) Ω)
    (hφ_int : ∀ j, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ) Ω) :
    complianceBilin CInv Ω (galerkinApproxStress σ_p φ a) (φ i) =
      complianceBilin CInv Ω σ_p (φ i) +
        ∑ j : Fin N, a j * complianceBilin CInv Ω (φ j) (φ i) := by
  have hpt : ∀ x, ⟪applyMatrix (CInv x) (galerkinApproxStress σ_p φ a x), φ i x⟫_ℝ =
      ⟪applyMatrix (CInv x) (σ_p x), φ i x⟫_ℝ +
        ∑ j : Fin N, a j * ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ := fun x ↦ by
    simp only [galerkinApproxStress, applyMatrix_add_right, inner_add_left, applyMatrix_sum_right,
      sum_inner]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [applyMatrix_smul_right]; simpa [one_smul, one_mul] using
      frobenius_smul_inner_smul (a j) 1 (applyMatrix (CInv x) (φ j x)) (φ i x)
  rw [complianceBilin_def, setIntegral_congr_fun hΩ fun x _ ↦ hpt x,
    integral_add hσp_int (integrable_finsetSum Finset.univ fun j _ ↦ (hφ_int j).const_mul _),
    integral_finsetSum Finset.univ fun j _ ↦ (hφ_int j).const_mul _]
  simp_rw [integral_const_mul, complianceBilin_def]

/-- **Strain-Energy Galerkin Normal Equations and Orthogonality (`\ref{gleb}`, `\ref{simpMaf}`)**:
solving `M *ᵥ a = f` enforces `complianceBilin CInv Ω (galerkinApproxStress σ_p φ a) (φ i) = 0`,
and hence Galerkin orthogonality `complianceBilin CInv Ω (σ - σ^N) (φ i) = 0`. -/
theorem strainEnergy_galerkin_normal_eq
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ σ_p : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {a : Fin N → ℝ}
    (hΩ : MeasurableSet Ω)
    (hσ_int : ∀ i, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ x), φ i x⟫_ℝ) Ω)
    (hσp_int : ∀ i, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ_p x), φ i x⟫_ℝ) Ω)
    (hφ_int : ∀ i j, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ) Ω)
    (hM : (galerkinComplianceMatrix CInv Ω φ) *ᵥ a = galerkinComplianceRHS CInv Ω σ_p φ)
    (hσ_orth : ∀ i, complianceBilin CInv Ω σ (φ i) = 0) :
    (∀ i : Fin N, complianceBilin CInv Ω (galerkinApproxStress σ_p φ a) (φ i) = 0) ∧
      ∀ i : Fin N,
        complianceBilin CInv Ω (fun x ↦ σ x - galerkinApproxStress σ_p φ a x) (φ i) = 0 := by
  have h1 : ∀ i : Fin N,
      complianceBilin CInv Ω (galerkinApproxStress σ_p φ a) (φ i) = 0 := fun i ↦ by
    rw [complianceBilin_approx_apply a i hΩ (hσp_int i) (hφ_int i)]
    have hrow := congrFun hM i
    simp only [Matrix.mulVec, dotProduct, galerkinComplianceMatrix_apply,
      galerkinComplianceRHS_apply] at hrow
    have hcomm : ∑ j : Fin N, a j * complianceBilin CInv Ω (φ j) (φ i) =
        ∑ j : Fin N, complianceBilin CInv Ω (φ j) (φ i) * a j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  refine ⟨h1, fun i ↦ ?_⟩
  have happ_int : IntegrableOn
      (fun x ↦ ⟪applyMatrix (CInv x) (galerkinApproxStress σ_p φ a x), φ i x⟫_ℝ) Ω :=
    ((hσp_int i).add (integrable_finsetSum Finset.univ fun j _ ↦
      (hφ_int i j).const_mul (a j))).congr_fun (fun x _ ↦ by
      simp only [Pi.add_apply, galerkinApproxStress, applyMatrix_add_right, inner_add_left,
        applyMatrix_sum_right, sum_inner]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [applyMatrix_smul_right]; simpa [one_smul, one_mul] using
          (frobenius_smul_inner_smul (a j) 1 (applyMatrix (CInv x) (φ j x)) (φ i x)).symm) hΩ
  rw [complianceBilin_def, setIntegral_congr_fun hΩ
      (fun x _ ↦ by rw [applyMatrix_sub_right, inner_sub_left]),
    integral_sub (hσ_int i) happ_int, ← complianceBilin_def, ← complianceBilin_def,
    hσ_orth i, h1 i, sub_zero]

private theorem integrableOn_compliance_combo
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {r₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hΩ : MeasurableSet Ω) (hMaj : ∀ x ∈ Ω, HasMajorSymm (CInv x))
    (hr0_int : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (r₀ x), r₀ x⟫_ℝ) Ω)
    (hr0_φ : ∀ i, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (r₀ x), φ i x⟫_ℝ) Ω)
    (hφ_int : ∀ i j, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ) Ω)
    (α₁ α₂ : ℝ) (d₁ d₂ : Fin N → ℝ) :
    IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (α₁ • r₀ x + ∑ j : Fin N, d₁ j • φ j x),
        α₂ • r₀ x + ∑ i : Fin N, d₂ i • φ i x⟫_ℝ) Ω := by
  have h1 : IntegrableOn (fun x ↦ (α₁ * α₂) * ⟪applyMatrix (CInv x) (r₀ x), r₀ x⟫_ℝ +
      (∑ i : Fin N, (α₁ * d₂ i) * ⟪applyMatrix (CInv x) (r₀ x), φ i x⟫_ℝ) +
      (∑ j : Fin N, (d₁ j * α₂) * ⟪applyMatrix (CInv x) (r₀ x), φ j x⟫_ℝ) +
      ∑ j : Fin N, ∑ i : Fin N, (d₁ j * d₂ i) * ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ) Ω :=
    (((hr0_int.const_mul _).add
        (integrable_finsetSum Finset.univ fun i _ ↦ (hr0_φ i).const_mul _)).add
      (integrable_finsetSum Finset.univ fun j _ ↦ (hr0_φ j).const_mul _)).add
      (integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ (hφ_int i j).const_mul _)
  refine h1.congr_fun (fun x hx ↦ ?_) hΩ
  rw [applyMatrix_add_right, applyMatrix_smul_right, inner_add_left, inner_add_right,
    inner_add_right, applyMatrix_sum_right, sum_inner, inner_sum, sum_inner]
  have h0 := frobenius_smul_inner_smul α₁ α₂ (applyMatrix (CInv x) (r₀ x)) (r₀ x)
  have hA : ∑ i : Fin N, ⟪α₁ • applyMatrix (CInv x) (r₀ x), d₂ i • φ i x⟫_ℝ =
      ∑ i : Fin N, (α₁ * d₂ i) * ⟪applyMatrix (CInv x) (r₀ x), φ i x⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦
      frobenius_smul_inner_smul α₁ (d₂ i) (applyMatrix (CInv x) (r₀ x)) (φ i x)
  have hB : ∑ j : Fin N, ⟪applyMatrix (CInv x) (d₁ j • φ j x), α₂ • r₀ x⟫_ℝ =
      ∑ j : Fin N, (d₁ j * α₂) * ⟪applyMatrix (CInv x) (r₀ x), φ j x⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [applyMatrix_smul_right,
        frobenius_smul_inner_smul (d₁ j) α₂ (applyMatrix (CInv x) (φ j x)) (r₀ x),
        frobenius_inner_applyMatrix_comm (hMaj x hx)]
  have hC : ∑ j : Fin N, ⟪applyMatrix (CInv x) (d₁ j • φ j x), ∑ i : Fin N, d₂ i • φ i x⟫_ℝ =
      ∑ j : Fin N, ∑ i : Fin N, (d₁ j * d₂ i) * ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [applyMatrix_smul_right, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        frobenius_smul_inner_smul (d₁ j) (d₂ i) (applyMatrix (CInv x) (φ j x)) (φ i x)
  rw [h0, hA, hB, hC]; ring

/-- **Strain-Energy Céa Best-Approximation and `L²` Error Bound (`ManuscriptArXiv.tex:481-488`,
Footnote 3)**: `σ^N` minimizes `strainEnergy CInv Ω (σ - ·)` over `c : Fin N → ℝ` and
satisfies `strainEnergy CInv Ω (σ - σ^N) ≤ Λ ∫_Ω ‖(σ - σ_p) - ∑ c_i φ_i‖²`. -/
theorem strainEnergy_galerkin_projection
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ σ_p : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {a : Fin N → ℝ} {Λ : ℝ}
    (hΩ : MeasurableSet Ω) (hMaj : ∀ x ∈ Ω, HasMajorSymm (CInv x))
    (hPos : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ,
      S.IsSymm → 0 ≤ ⟪applyMatrix (CInv x) S, S⟫_ℝ)
    (hUpper : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ,
      S.IsSymm → ⟪applyMatrix (CInv x) S, S⟫_ℝ ≤ Λ * ‖S‖ ^ 2)
    (hσ_symm : ∀ x ∈ Ω, (σ x).IsSymm) (hσp_symm : ∀ x ∈ Ω, (σ_p x).IsSymm)
    (hφ_symm : ∀ i x, x ∈ Ω → (φ i x).IsSymm)
    (hr0_mem : MemLp (fun x ↦ σ x - σ_p x) 2 (volume.restrict Ω))
    (hφ_mem : ∀ i, MemLp (φ i) 2 (volume.restrict Ω))
    (hr0_int : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ x - σ_p x), σ x - σ_p x⟫_ℝ) Ω)
    (hσ_φ_int : ∀ i, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ x), φ i x⟫_ℝ) Ω)
    (hσp_φ_int : ∀ i, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ_p x), φ i x⟫_ℝ) Ω)
    (hφ_int : ∀ i j, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (φ j x), φ i x⟫_ℝ) Ω)
    (hM : (galerkinComplianceMatrix CInv Ω φ) *ᵥ a = galerkinComplianceRHS CInv Ω σ_p φ)
    (hσ_orth : ∀ i, complianceBilin CInv Ω σ (φ i) = 0) (c : Fin N → ℝ) :
    strainEnergy CInv Ω (fun x ↦ σ x - galerkinApproxStress σ_p φ a x) ≤
        strainEnergy CInv Ω (fun x ↦ σ x - galerkinApproxStress σ_p φ c x) ∧
      strainEnergy CInv Ω (fun x ↦ σ x - galerkinApproxStress σ_p φ a x) ≤
        Λ * ∫ x in Ω, ‖(σ x - σ_p x) - ∑ i : Fin N, c i • φ i x‖ ^ 2 := by
  have hr0_φ : ∀ i, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ x - σ_p x), φ i x⟫_ℝ) Ω :=
    fun i ↦ IntegrableOn.congr_fun ((hσ_φ_int i).sub (hσp_φ_int i))
      (fun x _ ↦ by rw [Pi.sub_apply, applyMatrix_sub_right, inner_sub_left]) hΩ
  have hnorm := (strainEnergy_galerkin_normal_eq hΩ hσ_φ_int hσp_φ_int hφ_int hM hσ_orth).2
  let e_a := fun x ↦ σ x - galerkinApproxStress σ_p φ a x
  let e_c := fun x ↦ σ x - galerkinApproxStress σ_p φ c x
  let w := fun x ↦ ∑ i : Fin N, (c i - a i) • φ i x
  have hea_eq : ∀ x, (1 : ℝ) • (σ x - σ_p x) + ∑ i : Fin N, (-a i) • φ i x = e_a x := fun x ↦ by
    simp only [e_a, galerkinApproxStress, one_smul, neg_smul, Finset.sum_neg_distrib]; abel
  have hec_eq : ∀ x, (1 : ℝ) • (σ x - σ_p x) + ∑ i : Fin N, (-c i) • φ i x = e_c x := fun x ↦ by
    simp only [e_c, galerkinApproxStress, one_smul, neg_smul, Finset.sum_neg_distrib]; abel
  have hw_eq : ∀ x, (0 : ℝ) • (σ x - σ_p x) + ∑ i : Fin N, (c i - a i) • φ i x = w x := fun _ ↦
    by simp [w]
  have hec_sub : ∀ x, e_c x = e_a x - w x := fun x ↦ by
    simp only [e_c, e_a, w, galerkinApproxStress, sub_smul, Finset.sum_sub_distrib]; abel
  have hea_int : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (e_a x), e_a x⟫_ℝ) Ω :=
    (integrableOn_compliance_combo hΩ hMaj hr0_int hr0_φ hφ_int 1 1 (fun i ↦ -a i)
      (fun i ↦ -a i)).congr_fun (fun x _ ↦ by dsimp only; rw [hea_eq x]) hΩ
  have hw_int : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (w x), w x⟫_ℝ) Ω :=
    (integrableOn_compliance_combo hΩ hMaj hr0_int hr0_φ hφ_int 0 0 (fun i ↦ c i - a i)
      (fun i ↦ c i - a i)).congr_fun (fun x _ ↦ by dsimp only; rw [hw_eq x]) hΩ
  have hea_w_int : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (e_a x), w x⟫_ℝ) Ω :=
    (integrableOn_compliance_combo hΩ hMaj hr0_int hr0_φ hφ_int 1 0 (fun i ↦ -a i)
      (fun i ↦ c i - a i)).congr_fun (fun x _ ↦ by dsimp only; rw [hea_eq x, hw_eq x]) hΩ
  have hpyth : strainEnergy CInv Ω e_c =
      strainEnergy CInv Ω e_a - 2 * complianceBilin CInv Ω e_a w + strainEnergy CInv Ω w := by
    have hpt : ∀ x ∈ Ω, ⟪applyMatrix (CInv x) (e_c x), e_c x⟫_ℝ =
        (⟪applyMatrix (CInv x) (e_a x), e_a x⟫_ℝ - 2 * ⟪applyMatrix (CInv x) (e_a x), w x⟫_ℝ) +
          ⟪applyMatrix (CInv x) (w x), w x⟫_ℝ := fun x hx ↦ by
      rw [hec_sub x, applyMatrix_sub_right, inner_sub_left,
        inner_sub_right (applyMatrix (CInv x) (e_a x)),
        inner_sub_right (applyMatrix (CInv x) (w x)),
        frobenius_inner_applyMatrix_comm (hMaj x hx) (w x) (e_a x)]; ring
    have hadd := integral_add (hea_int.sub (hea_w_int.const_mul 2)) hw_int
    have hsub := integral_sub hea_int (hea_w_int.const_mul 2)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    rw [strainEnergy_def, strainEnergy_def, strainEnergy_def, complianceBilin_def,
      setIntegral_congr_fun hΩ hpt, hadd, hsub, integral_const_mul]
  have heaw0 : complianceBilin CInv Ω e_a w = 0 := by
    have hpt : ∀ x, ⟪applyMatrix (CInv x) (e_a x), w x⟫_ℝ =
        ∑ i : Fin N, (c i - a i) * ⟪applyMatrix (CInv x) (e_a x), φ i x⟫_ℝ := fun x ↦ by
      rw [inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [one_smul, one_mul] using
        frobenius_smul_inner_smul 1 (c i - a i) (applyMatrix (CInv x) (e_a x)) (φ i x)
    have hint_i : ∀ i : Fin N,
        IntegrableOn (fun x ↦ (c i - a i) * ⟪applyMatrix (CInv x) (e_a x), φ i x⟫_ℝ) Ω :=
      fun i ↦ by
        have hbase := ((hσ_φ_int i).sub (hσp_φ_int i)).sub
          (integrable_finsetSum Finset.univ fun j _ ↦ (hφ_int i j).const_mul (a j))
        refine IntegrableOn.congr_fun (hbase.const_mul (c i - a i)) (fun x _ ↦ ?_) hΩ
        congr 1; simp only [Pi.sub_apply, e_a, galerkinApproxStress, applyMatrix_sub_right,
          applyMatrix_sum_right, inner_sub_left, sum_inner, sub_add_eq_sub_sub]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [applyMatrix_smul_right]; simpa [one_smul, one_mul] using
            (frobenius_smul_inner_smul (a j) 1 (applyMatrix (CInv x) (φ j x)) (φ i x)).symm
    rw [complianceBilin_def, setIntegral_congr_fun hΩ fun x _ ↦ hpt x,
      integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, ← complianceBilin_def, hnorm i, mul_zero]
  have hw_nonneg : 0 ≤ strainEnergy CInv Ω w := by
    rw [strainEnergy_def]; exact setIntegral_nonneg hΩ fun x hx ↦
      hPos x hx _ (isSymm_finset_sum Finset.univ fun i _ ↦ (hφ_symm i x hx).smul _)
  have hcea : strainEnergy CInv Ω e_a ≤ strainEnergy CInv Ω e_c := by linarith
  have hec_int : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (e_c x), e_c x⟫_ℝ) Ω :=
    (integrableOn_compliance_combo hΩ hMaj hr0_int hr0_φ hφ_int 1 1 (fun i ↦ -c i)
      (fun i ↦ -c i)).congr_fun (fun x _ ↦ by dsimp only; rw [hec_eq x]) hΩ
  have hec_norm_mem :=
    hr0_mem.sub (memLp_finset_sum_fun Finset.univ fun i _ ↦ (hφ_mem i).const_smul (c i))
  have hbd : strainEnergy CInv Ω e_c ≤
      Λ * ∫ x in Ω, ‖(σ x - σ_p x) - ∑ i : Fin N, c i • φ i x‖ ^ 2 := by
    rw [strainEnergy_def, ← integral_const_mul]
    refine setIntegral_mono_on hec_int (hec_norm_mem.norm.integrable_sq.const_mul Λ) hΩ
      fun x hx ↦ ?_
    have heq : (σ x - σ_p x) - ∑ i : Fin N, c i • φ i x = e_c x := by
      simp only [e_c, galerkinApproxStress]; abel
    rw [heq]; exact hUpper x hx _ ((hσ_symm x hx).sub
      ((hσp_symm x hx).add (isSymm_finset_sum Finset.univ fun i _ ↦ (hφ_symm i x hx).smul _)))
  exact ⟨hcea, hcea.trans hbd⟩

/-- **Strain-Energy Galerkin Convergence (`ManuscriptArXiv.tex:481-488`, Footnote 3)**: if
`(σ - σ_p)` is `L²(Ω)`-approximable by finite linear combinations of `φ_0, φ_1, …`, then the
Galerkin approximations `σ^N` converge to `σ` in strain energy. -/
theorem strainEnergy_galerkin_convergence
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ σ_p : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {a : ∀ N : ℕ, Fin N → ℝ} {c : ℕ → ℕ → ℝ} {Λ : ℝ}
    (hΩ : MeasurableSet Ω) (hMaj : ∀ x ∈ Ω, HasMajorSymm (CInv x))
    (hPos : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ,
      S.IsSymm → 0 ≤ ⟪applyMatrix (CInv x) S, S⟫_ℝ)
    (hUpper : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ,
      S.IsSymm → ⟪applyMatrix (CInv x) S, S⟫_ℝ ≤ Λ * ‖S‖ ^ 2)
    (hσ_symm : ∀ x ∈ Ω, (σ x).IsSymm) (hσp_symm : ∀ x ∈ Ω, (σ_p x).IsSymm)
    (hφ_symm : ∀ n x, x ∈ Ω → (φ n x).IsSymm)
    (hr0_mem : MemLp (fun x ↦ σ x - σ_p x) 2 (volume.restrict Ω))
    (hφ_mem : ∀ n, MemLp (φ n) 2 (volume.restrict Ω))
    (hr0_int : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ x - σ_p x), σ x - σ_p x⟫_ℝ) Ω)
    (hσ_φ_int : ∀ n, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ x), φ n x⟫_ℝ) Ω)
    (hσp_φ_int : ∀ n, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ_p x), φ n x⟫_ℝ) Ω)
    (hφ_int : ∀ m n, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (φ n x), φ m x⟫_ℝ) Ω)
    (hM : ∀ N : ℕ, (galerkinComplianceMatrix CInv Ω (fun i : Fin N ↦ φ i)) *ᵥ a N =
      galerkinComplianceRHS CInv Ω σ_p (fun i : Fin N ↦ φ i))
    (hσ_orth : ∀ n, complianceBilin CInv Ω σ (φ n) = 0)
    (hApprox : Tendsto (fun N : ℕ ↦
      ∫ x in Ω, ‖(σ x - σ_p x) - ∑ i : Fin N, c N i.1 • φ i.1 x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      strainEnergy CInv Ω (fun x ↦ σ x - galerkinApproxStress σ_p (fun i : Fin N ↦ φ i) (a N) x))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mul_zero] using hApprox.const_mul Λ)
    (fun N ↦ by
      rw [strainEnergy_def]; refine setIntegral_nonneg hΩ fun x hx ↦ hPos x hx _ ?_
      exact (hσ_symm x hx).sub
        ((hσp_symm x hx).add (isSymm_finset_sum Finset.univ fun i _ ↦ (hφ_symm i x hx).smul _)))
    (fun N ↦ (strainEnergy_galerkin_projection hΩ hMaj hPos hUpper hσ_symm hσp_symm
      (fun i x hx ↦ hφ_symm i.1 x hx) hr0_mem (fun i ↦ hφ_mem i.1) hr0_int
      (fun i ↦ hσ_φ_int i.1) (fun i ↦ hσp_φ_int i.1) (fun i j ↦ hφ_int i.1 j.1)
      (hM N) (fun i ↦ hσ_orth i.1) (fun i ↦ c N i.1)).2)

end StrainEnergyGalerkin

/-! ### 2. Section 3.2 Planar-Trace Galerkin Method (`\ref{simpMaf}`, `\ref{af}`, `\ref{homo}`) -/

section PlanarTraceGalerkin

private theorem planarTrace_sq_le (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (planarTrace A) ^ 2 ≤ 2 * ‖A‖ ^ 2 := by
  rw [planarTrace_apply, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1), sq_nonneg (A 1 0)]

private def planarTraceCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous ({
    toFun := planarTrace
    map_add' := planarTrace_add
    map_smul' := fun c A ↦ by simp } : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ) 2 fun A ↦
    le_of_sq_le_sq (by
      have h := planarTrace_sq_le A; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖A‖]) (by positivity)

private theorem memLp_planarTrace {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ planarTrace (f x)) 2 μ :=
  (planarTraceCLM.comp_memLp' hf).ae_eq
    (ae_of_all _ fun x ↦ by simp [planarTraceCLM])

private theorem planarTrace_sum {N : ℕ} (d : Fin N → ℝ)
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarTrace (∑ i : Fin N, d i • φ i x) = ∑ i : Fin N, d i * planarTrace (φ i x) := by
  classical
  suffices ∀ s : Finset (Fin N),
      planarTrace (∑ i ∈ s, d i • φ i x) = ∑ i ∈ s, d i * planarTrace (φ i x) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, planarTrace_add, planarTrace_smul, ih, Finset.sum_insert hk]

/-- Planar-trace Galerkin matrix `M_T(i, j) = \int_Ω \bar{φ}_j \bar{φ}_i \, dA`. -/
def galerkinTraceMatrix (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, planarTrace (φ j x) * planarTrace (φ i x)

@[simp]
theorem galerkinTraceMatrix_apply (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin N) :
    galerkinTraceMatrix Ω φ i j = ∫ x in Ω, planarTrace (φ j x) * planarTrace (φ i x) := by rfl

/-- Planar-trace Galerkin right-hand side `f_T(i) = -\int_Ω \bar{σ}_p \bar{φ}_i \, dA`. -/
def galerkinTraceRHS (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) : Fin N → ℝ :=
  fun i ↦ -∫ x in Ω, planarTrace (σ_p x) * planarTrace (φ i x)

@[simp]
theorem galerkinTraceRHS_apply (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin N) :
    galerkinTraceRHS Ω σ_p φ i = -∫ x in Ω, planarTrace (σ_p x) * planarTrace (φ i x) := by rfl

/-- Body-force planar-trace Galerkin right-hand side
`f_{T,b}(i) = -\int_Ω (\bar{σ}_p - V / (1 - ν)) \bar{φ}_i \, dA`. -/
def galerkinBodyForceTraceRHS (ν : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) : Fin N → ℝ :=
  fun i ↦ -∫ x in Ω, (planarTrace (σ_p x) - V x / (1 - ν)) * planarTrace (φ i x)

@[simp]
theorem galerkinBodyForceTraceRHS_apply (ν : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) {N : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin N) :
    galerkinBodyForceTraceRHS ν V Ω σ_p φ i =
      -∫ x in Ω, (planarTrace (σ_p x) - V x / (1 - ν)) * planarTrace (φ i x) := by rfl

/-- **Orthonormal Trace Diagonalization (`ManuscriptArXiv.tex:514-522`)**: when `L²`-orthonormal
basis functions `{φ_i}` satisfy `\int_Ω \bar{φ}_j \bar{φ}_i = \int_Ω ⟪φ_j, φ_i⟫`, the trace
Galerkin matrix reduces to the identity matrix `1`. -/
theorem trace_galerkin_matrix_eq_one_of_orthonormal
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hIp : ∀ i j : Fin N,
      ∫ x in Ω, planarTrace (φ j x) * planarTrace (φ i x) = ∫ x in Ω, ⟪φ j x, φ i x⟫_ℝ)
    (hOrth : ∀ i j : Fin N, ∫ x in Ω, ⟪φ j x, φ i x⟫_ℝ = if i = j then 1 else 0) :
    galerkinTraceMatrix Ω φ = 1 := by
  ext i j; rw [galerkinTraceMatrix_apply, hIp i j, hOrth i j, Matrix.one_apply]

/-- **Planar-Trace Diagonalization from Airy Residual Basis (`\ref{ipTraces}`)**: on any
compact smooth domain `Ω ⊆ W`, `L²`-orthonormal regular residual stresses `φ i` admitting `C²`
Airy potentials `ψ i` produce the identity trace Galerkin matrix `galerkinTraceMatrix Ω φ = 1`. -/
theorem trace_galerkin_matrix_eq_one_of_airyStress
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W) {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {ψ : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hRes : ∀ i, IsResidualStress (φ i) Ω W)
    (hψ : ∀ i, ContDiffOn ℝ 2 (ψ i) W)
    (hAiry : ∀ i, ∀ x ∈ Ω, φ i x = airyStress (ψ i) x)
    (hOrth : ∀ i j : Fin N, ∫ x in Ω, ⟪φ j x, φ i x⟫_ℝ = if i = j then 1 else 0) :
    galerkinTraceMatrix Ω φ = 1 :=
  trace_galerkin_matrix_eq_one_of_orthonormal
    (fun i j ↦ (integral_inner_eq_integral_planarTrace_of_airyStress hΩ hW hΩW
      (hRes j) (hψ i) (hAiry i)).symm) hOrth

/-- **Planar-Trace Diagonalization on Star-Convex Domains (`\ref{ipTraces}`)**: on any compact
smooth domain `Ω` inside an open star-convex set `W`, `L²`-orthonormal residual stresses `φ i`
that are divergence-free on `W` produce the identity trace Galerkin matrix
`galerkinTraceMatrix Ω φ = 1`. -/
theorem trace_galerkin_matrix_eq_one_of_starConvex
    {x₀ : EuclideanSpace ℝ (Fin 2)} {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hs : StarConvex ℝ x₀ W) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {N : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hRes : ∀ i, IsResidualStress (φ i) Ω W)
    (hDiv : ∀ i, ∀ x ∈ W, tensorDiv (φ i) x = 0)
    (hOrth : ∀ i j : Fin N, ∫ x in Ω, ⟪φ j x, φ i x⟫_ℝ = if i = j then 1 else 0) :
    galerkinTraceMatrix Ω φ = 1 :=
  trace_galerkin_matrix_eq_one_of_orthonormal
    (fun i j ↦ (integral_inner_eq_integral_planarTrace_of_starConvex hΩ hs hW hΩW
      (hRes j) (isResidualStress_iff.mp (hRes i)).1 (hDiv i)).symm) hOrth

/-- **Planar-Trace Galerkin Solution Without Matrix Inversion (`\ref{af}`, `\ref{homo}`,
`ManuscriptArXiv.tex:516, 558`)**: when `galerkinTraceMatrix Ω φ = 1`, `M *ᵥ a = f` reduces to
`a = f`, yielding `σ^N = σ_p + ∑ (-∫_Ω \bar{σ}_p \bar{φ}_i) φ_i`. -/
theorem trace_galerkin_diagonal_eq {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hId : galerkinTraceMatrix Ω φ = 1) (a : Fin N → ℝ) :
    ((galerkinTraceMatrix Ω φ) *ᵥ a = galerkinTraceRHS Ω σ_p φ ↔
      a = galerkinTraceRHS Ω σ_p φ) ∧
      galerkinApproxStress σ_p φ (galerkinTraceRHS Ω σ_p φ) = fun x ↦
        σ_p x + ∑ i : Fin N, (-∫ y in Ω, planarTrace (σ_p y) * planarTrace (φ i y)) • φ i x :=
  ⟨by rw [hId, Matrix.one_mulVec], rfl⟩

/-- **Planar-Trace Céa Best-Approximation and `L²` Error Bound**: any solution `a` of
`M_T *ᵥ a = f_T` (where `\int_Ω \bar{σ} \bar{φ}_i = 0`) minimizes `traceEnergy Ω (σ - ·)` over
`c : Fin N → ℝ` and satisfies `traceEnergy Ω (σ - σ^N) ≤ 2 ∫_Ω ‖(σ - σ_p) - ∑ c_i φ_i‖²`. -/
theorem traceEnergy_galerkin_projection
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {σ σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {a : Fin N → ℝ}
    (hΩ : MeasurableSet Ω)
    (hr0_mem : MemLp (fun x ↦ σ x - σ_p x) 2 (volume.restrict Ω))
    (hσp_mem : MemLp σ_p 2 (volume.restrict Ω))
    (hφ_mem : ∀ i, MemLp (φ i) 2 (volume.restrict Ω))
    (hM : (galerkinTraceMatrix Ω φ) *ᵥ a = galerkinTraceRHS Ω σ_p φ)
    (hσ_orth : ∀ i : Fin N, ∫ x in Ω, planarTrace (σ x) * planarTrace (φ i x) = 0)
    (c : Fin N → ℝ) :
    traceEnergy Ω (fun x ↦ σ x - galerkinApproxStress σ_p φ a x) ≤
        traceEnergy Ω (fun x ↦ σ x - galerkinApproxStress σ_p φ c x) ∧
      traceEnergy Ω (fun x ↦ σ x - galerkinApproxStress σ_p φ a x) ≤
        2 * ∫ x in Ω, ‖(σ x - σ_p x) - ∑ i : Fin N, c i • φ i x‖ ^ 2 := by
  let μ := volume.restrict Ω
  have htr_r0 := memLp_planarTrace hr0_mem; have htr_σp := memLp_planarTrace hσp_mem
  have htr_φ : ∀ i, MemLp (fun x ↦ planarTrace (φ i x)) 2 μ := fun i ↦
    memLp_planarTrace (hφ_mem i)
  have htr_σ : MemLp (fun x ↦ planarTrace (σ x)) 2 μ :=
    (htr_r0.add htr_σp).ae_eq (ae_of_all _ fun x ↦ by simp [planarTrace_sub])
  have htr_inner : ∀ (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
      ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x in Ω, f x * g x := fun f g hf hg ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]
  let r0_lp := htr_r0.toLp _; let σp_lp := htr_σp.toLp _; let σ_lp := htr_σ.toLp _
  let φ_lp : Fin N → Lp ℝ 2 μ := fun i ↦ (htr_φ i).toLp (fun x ↦ planarTrace (φ i x))
  have hcoe_sum : ∀ d : Fin N → ℝ, (⇑(∑ i : Fin N, d i • φ_lp i) : _ → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i : Fin N, d i * planarTrace (φ i x) := fun d ↦ by
    classical
    suffices ∀ s : Finset (Fin N), (⇑(∑ i ∈ s, d i • φ_lp i) : _ → ℝ) =ᵐ[μ]
        fun x ↦ ∑ i ∈ s, d i * planarTrace (φ i x) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 μ
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (d k • φ_lp k) (∑ i ∈ s, d i • φ_lp i),
        Lp.coeFn_smul (d k) (φ_lp k), (htr_φ k).coeFn_toLp, ih] with x hadd hsm hka hsa
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hka, hsa, Finset.sum_insert hk]
  have hσ_lp_eq : σ_lp = r0_lp + σp_lp := Lp.ext (by
    filter_upwards [htr_σ.coeFn_toLp, Lp.coeFn_add r0_lp σp_lp, htr_r0.coeFn_toLp,
      htr_σp.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, planarTrace_sub]; ring)
  let e_a := fun x ↦ σ x - galerkinApproxStress σ_p φ a x
  let e_c := fun x ↦ σ x - galerkinApproxStress σ_p φ c x
  have htr_err : ∀ b : Fin N → ℝ,
      MemLp (fun x ↦ planarTrace (σ x - galerkinApproxStress σ_p φ b x)) 2 μ := fun b ↦
    (htr_r0.sub (memLp_finset_sum_fun Finset.univ fun i _ ↦ (htr_φ i).const_smul (b i))).ae_eq
      (ae_of_all _ fun x ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, galerkinApproxStress,
          planarTrace_sub, planarTrace_add, planarTrace_sum]; ring)
  let ea_lp := (htr_err a).toLp _; let ec_lp := (htr_err c).toLp _
  have herr_lp : ∀ b : Fin N → ℝ, (htr_err b).toLp _ = r0_lp - ∑ i : Fin N, b i • φ_lp i :=
    fun b ↦ Lp.ext (by
      filter_upwards [(htr_err b).coeFn_toLp, Lp.coeFn_sub r0_lp (∑ i : Fin N, b i • φ_lp i),
        htr_r0.coeFn_toLp, hcoe_sum b] with x h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4]
      simp only [galerkinApproxStress, planarTrace_sub, planarTrace_add, planarTrace_sum]; ring)
  let w_lp : Lp ℝ 2 μ := ∑ i : Fin N, (c i - a i) • φ_lp i
  have hec_sub : ec_lp = ea_lp - w_lp := by
    change (htr_err c).toLp _ = (htr_err a).toLp _ - w_lp
    rw [herr_lp c, herr_lp a]; dsimp only [w_lp]; simp_rw [sub_smul, Finset.sum_sub_distrib]; abel
  have horth_i : ∀ i : Fin N, ⟪ea_lp, φ_lp i⟫_ℝ = 0 := fun i ↦ by
    change ⟪(htr_err a).toLp _, φ_lp i⟫_ℝ = 0; rw [herr_lp a, inner_sub_left, sum_inner]
    have hr0_i : ⟪r0_lp, φ_lp i⟫_ℝ = ⟪σ_lp, φ_lp i⟫_ℝ - ⟪σp_lp, φ_lp i⟫_ℝ := by
      rw [eq_sub_of_add_eq hσ_lp_eq.symm, inner_sub_left]
    rw [hr0_i, htr_inner _ _ htr_σ (htr_φ i), hσ_orth i, htr_inner _ _ htr_σp (htr_φ i)]
    have hsum_i : ∑ j : Fin N, ⟪a j • φ_lp j, φ_lp i⟫_ℝ =
        ∑ j : Fin N, galerkinTraceMatrix Ω φ i j * a j := Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, htr_inner _ _ (htr_φ j) (htr_φ i),
        galerkinTraceMatrix_apply, mul_comm]
    have hrow := congrFun hM i
    simp only [Matrix.mulVec, dotProduct, galerkinTraceRHS_apply] at hrow; linarith [hsum_i, hrow]
  have heaw0 : ⟪ea_lp, w_lp⟫_ℝ = 0 := by
    dsimp only [w_lp]; rw [inner_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_right, horth_i i, mul_zero]
  have hnorm_err : ∀ b : Fin N → ℝ, ‖(htr_err b).toLp _‖ ^ 2 =
      traceEnergy Ω (fun x ↦ σ x - galerkinApproxStress σ_p φ b x) := fun b ↦ by
    rw [← real_inner_self_eq_norm_sq, htr_inner _ _ (htr_err b) (htr_err b), traceEnergy_def]
    exact setIntegral_congr_fun hΩ fun x _ ↦ (sq _).symm
  have hpyth : traceEnergy Ω e_c = traceEnergy Ω e_a + ‖w_lp‖ ^ 2 := by
    change traceEnergy Ω (fun x ↦ σ x - galerkinApproxStress σ_p φ c x) =
      traceEnergy Ω (fun x ↦ σ x - galerkinApproxStress σ_p φ a x) + ‖w_lp‖ ^ 2
    rw [← hnorm_err c, ← hnorm_err a]; change ‖ec_lp‖ ^ 2 = ‖ea_lp‖ ^ 2 + ‖w_lp‖ ^ 2
    rw [hec_sub, norm_sub_sq_real, heaw0]; ring
  have hcea : traceEnergy Ω e_a ≤ traceEnergy Ω e_c := by linarith [sq_nonneg ‖w_lp‖]
  have hec_norm_mem :=
    hr0_mem.sub (memLp_finset_sum_fun Finset.univ fun i _ ↦ (hφ_mem i).const_smul (c i))
  have hbd : traceEnergy Ω e_c ≤ 2 * ∫ x in Ω, ‖(σ x - σ_p x) - ∑ i : Fin N, c i • φ i x‖ ^ 2 :=
    by
      rw [traceEnergy_def, ← integral_const_mul]
      refine setIntegral_mono_on (htr_err c).integrable_sq
        (hec_norm_mem.norm.integrable_sq.const_mul 2) hΩ fun x _ ↦ ?_
      have heq : (σ x - σ_p x) - ∑ i : Fin N, c i • φ i x = e_c x := by
        simp only [e_c, galerkinApproxStress]; abel
      rw [heq]; exact planarTrace_sq_le (e_c x)
  exact ⟨hcea, hcea.trans hbd⟩

/-- **Planar-Trace Galerkin Convergence (`ManuscriptArXiv.tex:523-532`)**: if `(σ - σ_p)` is
`L²(Ω)`-approximable by finite linear combinations of `φ_0, φ_1, …`, then
`traceEnergy Ω (σ - σ^N)` converges to `0`. -/
theorem traceEnergy_galerkin_convergence
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {σ σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {a : ∀ N : ℕ, Fin N → ℝ} {c : ℕ → ℕ → ℝ}
    (hΩ : MeasurableSet Ω)
    (hr0_mem : MemLp (fun x ↦ σ x - σ_p x) 2 (volume.restrict Ω))
    (hσp_mem : MemLp σ_p 2 (volume.restrict Ω))
    (hφ_mem : ∀ n, MemLp (φ n) 2 (volume.restrict Ω))
    (hM : ∀ N : ℕ, (galerkinTraceMatrix Ω (fun i : Fin N ↦ φ i)) *ᵥ a N =
      galerkinTraceRHS Ω σ_p (fun i : Fin N ↦ φ i))
    (hσ_orth : ∀ n, ∫ x in Ω, planarTrace (σ x) * planarTrace (φ n x) = 0)
    (hApprox : Tendsto (fun N : ℕ ↦
      ∫ x in Ω, ‖(σ x - σ_p x) - ∑ i : Fin N, c N i.1 • φ i.1 x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      traceEnergy Ω (fun x ↦ σ x - galerkinApproxStress σ_p (fun i : Fin N ↦ φ i) (a N) x))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mul_zero] using hApprox.const_mul 2)
    (fun _ ↦ by rw [traceEnergy_def]; exact setIntegral_nonneg hΩ fun _ _ ↦ sq_nonneg _)
    (fun N ↦ (traceEnergy_galerkin_projection hΩ hr0_mem hσp_mem (fun i ↦ hφ_mem i.1)
      (hM N) (fun i ↦ hσ_orth i.1) (fun i ↦ c N i.1)).2)

/-- **Strain-Energy Convergence from Planar-Trace Convergence (`ManuscriptArXiv.tex:527`,
Footnote 3)**: whenever residual stress errors satisfy `∫_Ω ‖σ - σ^N‖² = traceEnergy Ω (σ - σ^N)`
and compliance is bounded above by `Λ ‖S‖²`, trace-energy convergence implies strain-energy
convergence. -/
theorem strainEnergy_galerkin_convergence_of_trace
    {CInv : EuclideanSpace ℝ (Fin 2) → FourthOrderTensor (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {σ_N : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {Λ : ℝ}
    (hΩ : MeasurableSet Ω)
    (hPos : ∀ x ∈ Ω, ∀ S : Matrix (Fin 2) (Fin 2) ℝ,
      S.IsSymm → 0 ≤ ⟪applyMatrix (CInv x) S, S⟫_ℝ)
    (hUpper : ∀ x ∈ Ω, ∀ S : Matrix (Fin 2) (Fin 2) ℝ,
      S.IsSymm → ⟪applyMatrix (CInv x) S, S⟫_ℝ ≤ Λ * ‖S‖ ^ 2)
    (hSymm : ∀ N x, x ∈ Ω → (σ x - σ_N N x).IsSymm)
    (hInt : ∀ N, IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ x - σ_N N x), σ x - σ_N N x⟫_ℝ) Ω)
    (hMem : ∀ N, MemLp (fun x ↦ σ x - σ_N N x) 2 (volume.restrict Ω))
    (hIp : ∀ N, ∫ x in Ω, ‖σ x - σ_N N x‖ ^ 2 = traceEnergy Ω (fun x ↦ σ x - σ_N N x))
    (hTrace : Tendsto (fun N ↦ traceEnergy Ω (fun x ↦ σ x - σ_N N x)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ strainEnergy CInv Ω (fun x ↦ σ x - σ_N N x)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mul_zero] using hTrace.const_mul Λ)
    (fun N ↦ by
      rw [strainEnergy_def]; exact setIntegral_nonneg hΩ fun x hx ↦ hPos x hx _ (hSymm N x hx))
    (fun N ↦ by
      rw [strainEnergy_def, ← hIp N, ← integral_const_mul]
      exact setIntegral_mono_on (hInt N) ((hMem N).norm.integrable_sq.const_mul Λ) hΩ fun x hx ↦
        hUpper x hx _ (hSymm N x hx))

end PlanarTraceGalerkin

end Papers.arxiv_2304_13251
