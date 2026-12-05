module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty and Ferdinand Thein,
   "Boundary feedback control for hyperbolic systems", arXiv:2303.05598,
   https://arxiv.org/abs/2303.05598 (published in ESAIM: COCV 30 (2024) 71,
   DOI: 10.1051/cocv/2024062). Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05598.BarotropicEuler
public import Papers.arxiv_2303_05598.HyperbolicSystem
public import Papers.arxiv_2303_05598.LyapunovDecay

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# End-to-End Boundary Feedback Stabilization of Multi-Dimensional Linear Hyperbolic Systems

This module assembles the algebraic, analytic, and geometric measure-theoretic ingredients from
`HyperbolicSystem`, `LyapunovDecay`, and `BarotropicEuler` to establish the main exponential
stabilization theorem and its combined-LMI variant directly from the hyperbolic PDE, the control
LMI, the Gauss–Green divergence formula on bounded Lipschitz domains, and the boundary feedback
inequality.

1. **Characteristic decomposition and nonnegativity of the boundary flux**: rewrites the reduced
   boundary flux integral `ℬ(t) = ∫_{∂*Ω} ⟪fluxField A μ (w t), ν⟫ dμHE[d - 1]` into inflow
   (`Γ_i⁻`) and outflow (`Γ_i⁺`) characteristic integrals (`boundaryFlux_eq_sum_characteristic`)
   and deduces `0 ≤ ℬ(t)` from `BoundaryFeedbackIneq`
   (`boundaryFlux_nonneg_of_boundaryFeedbackIneq`).
2. **PDE energy identity and volume estimate**: differentiates `lyapunovFn Ω μ w` under the
   integral sign, substitutes the hyperbolic balance law, integrates by parts via Gauss–Green to
   obtain `L'(t) = -ℬ(t) + ℐ(t)` (`lyapunovFn_hasDerivAt_eq_neg_boundary_add_volume`), and bounds
   `ℐ(t) ≤ -C_L L(t)` from the combined remainder LMI (`volumeIntegral_le_neg_mul_lyapunovFn`).
3. **Main stabilization theorems**: derives the Lyapunov differential inequality and both
   finite-horizon (`[0, T)`) and global (`[0, ∞)`) $L^2(\Omega)$ exponential stability under the
   combined remainder LMI (`main_theorem_with_remainder_finite_horizon`,
   `main_theorem_with_remainder_global`) and under a feasible Lyapunov potential plus remainder
   bound (`main_theorem_finite_horizon`, `main_theorem_global`).
4. **Intended-domain witness**: instantiates `main_theorem_global` directly on the two-dimensional
   linearized symmetrized barotropic Euler system on the unit disk `Metric.ball 0 1 ⊆ ℝ²` with a
   nontrivial analytical solution of strictly positive initial $L^2$ norm
   (`barotropicEuler_disk_main_theorem_witness`).

## Main declarations

* `Papers.arxiv_2303_05598.boundaryFlux_eq_sum_characteristic`
* `Papers.arxiv_2303_05598.boundaryFlux_nonneg_of_boundaryFeedbackIneq`
* `Papers.arxiv_2303_05598.lyapunovFn_hasDerivAt_eq_neg_boundary_add_volume`
* `Papers.arxiv_2303_05598.volumeIntegral_le_neg_mul_lyapunovFn`
* `Papers.arxiv_2303_05598.lyapunovFn_hasDerivAt_le_of_lmiWithRemainder`
* `Papers.arxiv_2303_05598.lyapunovFn_hasDerivAt_le_of_pde`
* `Papers.arxiv_2303_05598.main_theorem_with_remainder_finite_horizon`
* `Papers.arxiv_2303_05598.main_theorem_with_remainder_global`
* `Papers.arxiv_2303_05598.main_theorem_finite_horizon`
* `Papers.arxiv_2303_05598.main_theorem_global`
* `Papers.arxiv_2303_05598.barotropicEuler_disk_main_theorem_witness`

## Source correspondence

* `main.tex` (`arXiv:2303.05598`):
  * Section 3.1: `Papers.arxiv_2303_05598.boundaryFlux_eq_sum_characteristic`,
    `Papers.arxiv_2303_05598.boundaryFlux_nonneg_of_boundaryFeedbackIneq`.
  * Section 3:
    `Papers.arxiv_2303_05598.lyapunovFn_hasDerivAt_eq_neg_boundary_add_volume`,
    `Papers.arxiv_2303_05598.volumeIntegral_le_neg_mul_lyapunovFn`.
  * Section 2, Theorem:
    `Papers.arxiv_2303_05598.lyapunovFn_hasDerivAt_le_of_pde`,
    `Papers.arxiv_2303_05598.main_theorem_finite_horizon`,
    `Papers.arxiv_2303_05598.main_theorem_global`.
  * Section 3, Remark (, `\eqref{ineq:control_LMI2}`):
    `Papers.arxiv_2303_05598.lyapunovFn_hasDerivAt_le_of_lmiWithRemainder`,
    `Papers.arxiv_2303_05598.main_theorem_with_remainder_finite_horizon`,
    `Papers.arxiv_2303_05598.main_theorem_with_remainder_global`.
  * Section 4.1 & Appendix A (2D Barotropic Euler application):
    `Papers.arxiv_2303_05598.barotropicEuler_disk_main_theorem_witness`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise NNReal
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2303_05598

/-! ### 1. Characteristic Decomposition and Nonnegativity of the Boundary Flux -/

section BoundaryFlux

variable {d n : ℕ}

private def matrixEntryCLM (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℝ) i)

private lemma euclideanHausdorffMeasure_reducedBoundary_lt_top
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    μHE[d - 1]
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) < ⊤ := by
  have hper := hΩ.hasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary
  rw [finrank_euclideanSpace_fin] at hper
  rw [← hper]
  exact hΩ.perimeter_lt_top

private lemma nullMeasurableSet_inter_of_restrict {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {rb s : Set X} (hrb : MeasurableSet rb)
    (hs : NullMeasurableSet s (μ.restrict rb)) :
    NullMeasurableSet (rb ∩ s) μ := by
  rcases hs with ⟨t, ht, hst⟩
  refine ⟨rb ∩ t, hrb.inter ht, ae_eq_set.mpr ⟨?_, ?_⟩⟩
  · have h1 := (ae_eq_set.mp hst).1
    rw [Measure.restrict_apply' hrb] at h1
    have hset : (rb ∩ s) \ (rb ∩ t) = (s \ t) ∩ rb := by ext x; simp; tauto
    rwa [hset]
  · have h2 := (ae_eq_set.mp hst).2
    rw [Measure.restrict_apply' hrb] at h2
    have hset : (rb ∩ t) \ (rb ∩ s) = (t \ s) ∩ rb := by ext x; simp; tauto
    rwa [hset]

private lemma nullMeasurableSet_reducedBoundary_inter_preimage
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set ℝ}
    (hf : AEStronglyMeasurable f
      (μHE[d - 1].restrict
        (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω)))
    (hS : MeasurableSet S) :
    NullMeasurableSet
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω ∩ f ⁻¹' S)
      μHE[d - 1] :=
  nullMeasurableSet_inter_of_restrict TauCeti.measurableSet_reducedBoundary_measurability
    (hf.aemeasurable.nullMeasurableSet_preimage hS)

private lemma abs_eigval_le_sum_abs_entries {M T : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hT : T * Tᵀ = 1) (hdiag : Tᵀ * M * T = Matrix.diagonal lam) (i : Fin n) :
    |lam i| ≤ ∑ r : Fin n, ∑ s : Fin n, |M r s| := by
  have hTT : Tᵀ * T = 1 := mul_eq_one_comm.mp hT
  have hcol : ∀ r : Fin n, |T r i| ≤ 1 := fun r ↦ by
    have hdiag_ii : (Tᵀ * T) i i = 1 := by rw [hTT]; simp
    rw [Matrix.mul_apply] at hdiag_ii
    have hsq_le : (T r i) ^ 2 ≤ 1 := by
      calc (T r i) ^ 2 = Tᵀ i r * T r i := by simp [sq]
        _ ≤ ∑ s : Fin n, Tᵀ i s * T s i :=
          Finset.single_le_sum (f := fun s : Fin n ↦ Tᵀ i s * T s i)
            (fun s _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _) (Finset.mem_univ r)
        _ = 1 := hdiag_ii
    have habs_sq : |T r i| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq_le
    nlinarith [abs_nonneg (T r i)]
  have hlam_eq : lam i = ∑ r : Fin n, ∑ s : Fin n, T r i * M r s * T s i := by
    have hii := congr_fun (congr_fun hdiag i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.transpose_apply] at hii
    rw [← hii]
    calc ∑ s : Fin n, (∑ r : Fin n, T r i * M r s) * T s i
        = ∑ s : Fin n, ∑ r : Fin n, T r i * M r s * T s i :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_mul _ _ _
      _ = ∑ r : Fin n, ∑ s : Fin n, T r i * M r s * T s i := Finset.sum_comm
  rw [hlam_eq]
  calc |∑ r : Fin n, ∑ s : Fin n, T r i * M r s * T s i|
      ≤ ∑ r : Fin n, |∑ s : Fin n, T r i * M r s * T s i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin n, ∑ s : Fin n, |T r i * M r s * T s i| :=
        Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin n, ∑ s : Fin n, |M r s| := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
        rw [abs_mul, abs_mul]
        calc |T r i| * |M r s| * |T s i|
            ≤ 1 * |M r s| * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hcol r) (abs_nonneg _))
                (hcol s) (abs_nonneg _) (by positivity)
          _ = |M r s| := by ring

private lemma sq_mulVec_transpose_le_dotProduct {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T * Tᵀ = 1) (w : Fin n → ℝ) (i : Fin n) :
    ((Tᵀ *ᵥ w) i) ^ 2 ≤ w ⬝ᵥ w := by
  have hnorm : (Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w) = w ⬝ᵥ w := by
    calc (Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w)
        = ((Tᵀ *ᵥ w) ᵥ* Tᵀ) ⬝ᵥ w := Matrix.dotProduct_mulVec _ Tᵀ w
      _ = (T *ᵥ (Tᵀ *ᵥ w)) ⬝ᵥ w := by rw [Matrix.vecMul_transpose]
      _ = ((T * Tᵀ) *ᵥ w) ⬝ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = w ⬝ᵥ w := by rw [hT, Matrix.one_mulVec]
  rw [← hnorm, dotProduct]
  simpa [sq] using
    Finset.single_le_sum (f := fun j : Fin n ↦ (Tᵀ *ᵥ w) j * (Tᵀ *ᵥ w) j)
      (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)

section BoundaryFluxCore

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
  {μ : EuclideanSpace ℝ (Fin d) → ℝ}
  {w : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
  {T : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
  {lam : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
  (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
  (hA_cont : ∀ k, ContinuousOn (A k) (closure Ω))
  (hμ_cont : ContinuousOn μ (closure Ω))
  (hw_cont : ContinuousOn w (closure Ω))
  (hT_meas : AEStronglyMeasurable T
    (μHE[d - 1].restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω)))
  (hlam_meas : ∀ i, AEStronglyMeasurable (lam i)
    (μHE[d - 1].restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω)))
  (hT_orth : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
    T y * (T y)ᵀ = 1)
  (hT_diag : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
    (T y)ᵀ * pencilMatrix (fun k ↦ A k y)
      (WithLp.ofLp (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y)) *
      T y = Matrix.diagonal (fun i ↦ lam i y))

include hΩ hA_cont hμ_cont hw_cont hT_meas hlam_meas hT_orth hT_diag

private lemma integrableOn_boundary_characteristic (i : Fin n) :
    IntegrableOn (fun y ↦ lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y))
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) μHE[d - 1] := by
  let rb := TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
  let ν := TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
  have hrb_meas : MeasurableSet rb := TauCeti.measurableSet_reducedBoundary_measurability
  have hrb_sub : rb ⊆ closure Ω :=
    TauCeti.reducedBoundary_subset_frontier.trans frontier_subset_closure
  have hcl_cpt : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure
      (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1.closure
  have hfin : IsFiniteMeasure (μHE[d - 1].restrict rb) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      euclideanHausdorffMeasure_reducedBoundary_lt_top hΩ⟩
  have hcont_A : ContinuousOn
      (fun y ↦ ∑ k : Fin d, ∑ r : Fin n, ∑ s : Fin n, |A k y r s|) (closure Ω) :=
    continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun r _ ↦
      continuousOn_finsetSum _ fun s _ ↦
        continuous_abs.comp_continuousOn
          ((matrixEntryCLM r s).continuous.comp_continuousOn (hA_cont k))
  obtain ⟨M_A, hM_A⟩ := hcl_cpt.exists_bound_of_continuousOn hcont_A
  have hcont_w : ContinuousOn (fun y ↦ (w y ⬝ᵥ w y) * Real.exp (μ y)) (closure Ω) :=
    (continuousOn_finsetSum _ fun j _ ↦ ((continuous_apply j).comp_continuousOn hw_cont).mul
      ((continuous_apply j).comp_continuousOn hw_cont)).mul
        (Real.continuous_exp.comp_continuousOn hμ_cont)
  obtain ⟨M_w, hM_w⟩ := hcl_cpt.exists_bound_of_continuousOn hcont_w
  have hq_meas : AEStronglyMeasurable (fun y ↦ ((T y)ᵀ *ᵥ w y) i) (μHE[d - 1].restrict rb) := by
    have hfun : (fun y ↦ ((T y)ᵀ *ᵥ w y) i) = fun y ↦ ∑ j : Fin n, T y j i * w y j := by
      ext y; simp [Matrix.mulVec, dotProduct]
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact ((matrixEntryCLM j i).continuous.comp_aestronglyMeasurable hT_meas).mul
      ((((continuous_apply j).comp_continuousOn hw_cont).mono hrb_sub).aestronglyMeasurable
        hrb_meas)
  have hexp_meas : AEStronglyMeasurable (fun y ↦ Real.exp (μ y)) (μHE[d - 1].restrict rb) :=
    ((Real.continuous_exp.comp_continuousOn hμ_cont).mono hrb_sub).aestronglyMeasurable hrb_meas
  refine Integrable.of_bound (((hlam_meas i).mul (hq_meas.pow 2)).mul hexp_meas)
    (max M_A 0 * max M_w 0) ?_
  filter_upwards [ae_restrict_mem hrb_meas] with y hy
  have hlam_bd : |lam i y| ≤ max M_A 0 := by
    have h1 := abs_eigval_le_sum_abs_entries (hT_orth y hy) (hT_diag y hy) i
    have hν1 : ‖ν y‖ = 1 := TauCeti.norm_outerNormal hy
    have h2 : ∑ r : Fin n, ∑ s : Fin n,
        |pencilMatrix (fun k ↦ A k y) (WithLp.ofLp (ν y)) r s| ≤
        ∑ k : Fin d, ∑ r : Fin n, ∑ s : Fin n, |A k y r s| := by
      calc ∑ r : Fin n, ∑ s : Fin n,
            |pencilMatrix (fun k ↦ A k y) (WithLp.ofLp (ν y)) r s|
          = ∑ r : Fin n, ∑ s : Fin n, |∑ k : Fin d, ν y k * A k y r s| := by
            simp only [pencilMatrix_apply]
        _ ≤ ∑ r : Fin n, ∑ s : Fin n, ∑ k : Fin d, |ν y k * A k y r s| :=
            Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin n, ∑ s : Fin n, ∑ k : Fin d, |A k y r s| := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
              Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _)
              ((Real.norm_eq_abs (ν y k) ▸ PiLp.norm_apply_le (ν y) k).trans_eq hν1)
        _ = ∑ r : Fin n, ∑ k : Fin d, ∑ s : Fin n, |A k y r s| :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ k : Fin d, ∑ r : Fin n, ∑ s : Fin n, |A k y r s| := Finset.sum_comm
    have h3 : ∑ k : Fin d, ∑ r : Fin n, ∑ s : Fin n, |A k y r s| ≤ M_A := by
      have hnorm := hM_A y (hrb_sub hy)
      have hnn : 0 ≤ ∑ k : Fin d, ∑ r : Fin n, ∑ s : Fin n, |A k y r s| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rwa [Real.norm_of_nonneg hnn] at hnorm
    exact (h1.trans (h2.trans h3)).trans (le_max_left _ _)
  have hw_bd : ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ≤ max M_w 0 := by
    have hsq := sq_mulVec_transpose_le_dotProduct (hT_orth y hy) (w y) i
    have hnonneg : 0 ≤ (w y ⬝ᵥ w y) * Real.exp (μ y) :=
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _) (Real.exp_pos _).le
    have hMw : (w y ⬝ᵥ w y) * Real.exp (μ y) ≤ M_w := by
      have hnorm := hM_w y (hrb_sub hy)
      rwa [Real.norm_of_nonneg hnonneg] at hnorm
    exact ((mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le).trans hMw).trans (le_max_left _ _)
  rw [Real.norm_eq_abs, mul_assoc, abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul hlam_bd hw_bd (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (le_max_right _ _)

/-- **Characteristic boundary flux decomposition.** On the reduced boundary `∂*Ω` of a bounded
Lipschitz domain `Ω`, under an orthogonal diagonalization `Tᵀ A*(ν) T = diag(λ)` and incoming
characteristic boundary condition `(Tᵀ w)_i = ũ_i` on `Γ_i⁻`, the boundary flux integral
`∫_{∂*Ω} ⟪fluxField A μ w, ν⟫ dμHE[d - 1]` splits into the sum of inflow (`Γ_i⁻`) and outflow
(`Γ_i⁺`) weighted characteristic integrals. -/
theorem boundaryFlux_eq_sum_characteristic
    {utilde : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbc : ∀ i, ∀ y ∈ boundaryNegPart
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam i,
      ((T y)ᵀ *ᵥ w y) i = utilde i y) :
    ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
      ⟪fluxField A μ w y,
        TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ ∂μHE[d - 1] =
      (∑ i : Fin n, ∫ y in boundaryNegPart
          (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam i,
          lam i y * (utilde i y) ^ 2 * Real.exp (μ y) ∂μHE[d - 1]) +
        ∑ i : Fin n, ∫ y in boundaryPosPart
          (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam i,
          lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ∂μHE[d - 1] := by
  let rb := TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
  let ν := TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
  have hint : ∀ i : Fin n,
      IntegrableOn (fun y ↦ lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y)) rb μHE[d - 1] :=
    integrableOn_boundary_characteristic hΩ hA_cont hμ_cont hw_cont hT_meas hlam_meas
      hT_orth hT_diag
  have hcongr : ∫ y in rb, ⟪fluxField A μ w y, ν y⟫_ℝ ∂μHE[d - 1] =
      ∫ y in rb, ∑ i : Fin n, lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ∂μHE[d - 1] := by
    refine setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
    rw [inner_fluxField_eq_pencilMatrix,
      dotProduct_mulVec_eq_sum_eigenvalues (hT_orth y hy) (hT_diag y hy) (w y), Finset.sum_mul]
  have hsplit : ∀ i : Fin n,
      ∫ y in rb, lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ∂μHE[d - 1] =
        (∫ y in boundaryNegPart rb lam i,
          lam i y * (utilde i y) ^ 2 * Real.exp (μ y) ∂μHE[d - 1]) +
        ∫ y in boundaryPosPart rb lam i,
          lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ∂μHE[d - 1] := by
    intro i
    have hunion : boundaryNegPart rb lam i ∪ boundaryPosPart rb lam i = rb := by
      rw [Set.union_comm, boundaryPosPart_union_boundaryNegPart]
    have hdisj : Disjoint (boundaryNegPart rb lam i) (boundaryPosPart rb lam i) :=
      (disjoint_boundaryPosPart_boundaryNegPart rb lam i).symm
    have hpos_eq : boundaryPosPart rb lam i = rb ∩ (lam i) ⁻¹' Set.Ici 0 := by
      ext y; simp [mem_boundaryPosPart]
    have hneg_eq : boundaryNegPart rb lam i = rb ∩ (lam i) ⁻¹' Set.Iio 0 := by
      ext y; simp [mem_boundaryNegPart]
    have hpos_nm : NullMeasurableSet (boundaryPosPart rb lam i) μHE[d - 1] :=
      hpos_eq ▸ nullMeasurableSet_reducedBoundary_inter_preimage (hlam_meas i) measurableSet_Ici
    have hneg_nm : NullMeasurableSet (boundaryNegPart rb lam i) μHE[d - 1] :=
      hneg_eq ▸ nullMeasurableSet_reducedBoundary_inter_preimage (hlam_meas i) measurableSet_Iio
    calc ∫ y in rb, lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ∂μHE[d - 1]
        = ∫ y in boundaryNegPart rb lam i ∪ boundaryPosPart rb lam i,
            lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ∂μHE[d - 1] := by rw [hunion]
      _ = (∫ y in boundaryNegPart rb lam i,
            lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ∂μHE[d - 1]) +
          ∫ y in boundaryPosPart rb lam i,
            lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ∂μHE[d - 1] :=
          setIntegral_union₀ hdisj.aedisjoint hpos_nm
            ((hint i).mono_set fun _ hy ↦ (mem_boundaryNegPart.mp hy).1)
            ((hint i).mono_set fun _ hy ↦ (mem_boundaryPosPart.mp hy).1)
      _ = (∫ y in boundaryNegPart rb lam i,
            lam i y * (utilde i y) ^ 2 * Real.exp (μ y) ∂μHE[d - 1]) +
          ∫ y in boundaryPosPart rb lam i,
            lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ∂μHE[d - 1] := by
          congr 1
          exact setIntegral_congr_fun₀ hneg_nm fun y hy ↦ by rw [hbc i y hy]
  change ∫ y in rb, ⟪fluxField A μ w y, ν y⟫_ℝ ∂μHE[d - 1] =
    (∑ i : Fin n, ∫ y in boundaryNegPart rb lam i,
      lam i y * (utilde i y) ^ 2 * Real.exp (μ y) ∂μHE[d - 1]) +
    ∑ i : Fin n, ∫ y in boundaryPosPart rb lam i,
      lam i y * ((T y)ᵀ *ᵥ w y) i ^ 2 * Real.exp (μ y) ∂μHE[d - 1]
  rw [hcongr, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp_rw [hsplit, Finset.sum_add_distrib]

/-- **Nonnegativity of the boundary flux under feedback control.** Under the orthogonal
diagonalization and boundary condition of `boundaryFlux_eq_sum_characteristic`, if the inflow
controls satisfy `BoundaryFeedbackIneq`, then the reduced boundary flux integral is nonnegative.
-/
theorem boundaryFlux_nonneg_of_boundaryFeedbackIneq
    {utilde : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbc : ∀ i, ∀ y ∈ boundaryNegPart
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam i,
      ((T y)ᵀ *ᵥ w y) i = utilde i y)
    (hctrl : BoundaryFeedbackIneq μHE[d - 1]
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam μ
      (fun i y ↦ ((T y)ᵀ *ᵥ w y) i) utilde) :
    0 ≤ ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
      ⟪fluxField A μ w y,
        TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ ∂μHE[d - 1] := by
  rw [boundaryFlux_eq_sum_characteristic hΩ hA_cont hμ_cont hw_cont hT_meas hlam_meas
    hT_orth hT_diag hbc]
  exact (boundaryFeedbackIneq_iff_sum_nonneg _ _ _ _ _ _).mp hctrl

end BoundaryFluxCore

end BoundaryFlux

/-! ### 2. PDE Energy Identity and Volume Integral Estimate -/

section EnergyIdentity

variable {d n : ℕ}

private lemma continuous_coordDeriv_of_contDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f) (k : Fin d) :
    Continuous (fun x ↦ coordDeriv f k x) := by
  have hfun : (fun x ↦ coordDeriv f k x) =
      fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1) := by
    ext x; exact coordDeriv_def f k x
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single k 1)).continuous.comp
    (hf.continuous_fderiv one_ne_zero)

private lemma continuous_trace_fderiv_of_contDiff
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    Continuous (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) := by
  have hfun : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) =
      fun x ↦ ∑ k : Fin d, coordDeriv (fun y ↦ F y k) k x := by
    ext x; exact trace_fderiv_eq_sum_coordDeriv (hF.differentiable one_ne_zero x)
  rw [hfun]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  exact continuous_coordDeriv_of_contDiff ((EuclideanSpace.proj k).contDiff.comp hF) k

private lemma continuousOn_quadForm {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ v x ⬝ᵥ (M x *ᵥ v x)) s := by
  have hfun : (fun x ↦ v x ⬝ᵥ (M x *ᵥ v x)) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n, v x i * (M x i j * v x j) := by
    ext x; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hfun]
  exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
    ((continuous_apply i).comp_continuousOn hv).mul
      (((matrixEntryCLM i j).continuous.comp_continuousOn hM).mul
        ((continuous_apply j).comp_continuousOn hv))

private lemma integrableOn_volumeIntegrand
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (hA_cd : ∀ k, ContDiff ℝ 1 (A k))
    (hB_cont : ContinuousOn B (closure Ω))
    (hμ_cd : ContDiff ℝ 1 μ)
    (hv_cont : ContinuousOn v (closure Ω)) :
    IntegrableOn
      (fun x ↦ ((∑ k : Fin d, coordDeriv μ k x * (v x ⬝ᵥ (A k x *ᵥ v x))) +
        (∑ k : Fin d, v x ⬝ᵥ (coordDeriv (A k) k x *ᵥ v x)) -
        2 * (v x ⬝ᵥ (B x *ᵥ v x))) * Real.exp (μ x)) Ω := by
  have hcl_cpt : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure
      (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1.closure
  have h1 : ContinuousOn
      (fun x ↦ ∑ k : Fin d, coordDeriv μ k x * (v x ⬝ᵥ (A k x *ᵥ v x))) (closure Ω) :=
    continuousOn_finsetSum _ fun k _ ↦
      (continuous_coordDeriv_of_contDiff hμ_cd k).continuousOn.mul
        (continuousOn_quadForm (hA_cd k).continuous.continuousOn hv_cont)
  have h2 : ContinuousOn
      (fun x ↦ ∑ k : Fin d, v x ⬝ᵥ (coordDeriv (A k) k x *ᵥ v x)) (closure Ω) :=
    continuousOn_finsetSum _ fun k _ ↦
      continuousOn_quadForm (continuous_coordDeriv_of_contDiff (hA_cd k) k).continuousOn hv_cont
  have h3 : ContinuousOn (fun x ↦ 2 * (v x ⬝ᵥ (B x *ᵥ v x))) (closure Ω) :=
    continuousOn_const.mul (continuousOn_quadForm hB_cont hv_cont)
  exact ((((h1.add h2).sub h3).mul
    (Real.continuous_exp.comp hμ_cd.continuous).continuousOn).integrableOn_compact
      hcl_cpt).mono_set subset_closure

/-- **PDE energy identity for the weighted Lyapunov functional.** For a solution `w` of the
symmetric linear hyperbolic balance law `∂_t w + ∑_k A^(k) ∂_{x_k} w + B w = 0` on a bounded
Lipschitz domain `Ω`, the time derivative of `lyapunovFn Ω μ w` at `t₀ ∈ (a, b)` equals
`2 ∫_Ω (wᵀ ∂_t w) exp(μ)` and decomposes via Gauss–Green into `-ℬ(t₀) + ℐ(t₀)`. -/
theorem lyapunovFn_hasDerivAt_eq_neg_boundary_add_volume
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w w_t : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {a b t₀ : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hAsym : ∀ k y, (A k y).IsHermitian)
    (hA_cd : ∀ k, ContDiff ℝ 1 (A k))
    (hB_cont : ContinuousOn B (closure Ω))
    (hμ_cd : ContDiff ℝ 1 μ)
    (hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ioo a b ×ˢ closure Ω))
    (hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_t p.1 p.2)
      (Set.Ioo a b ×ˢ closure Ω))
    (hw_tdiff : ∀ t ∈ Set.Ioo a b, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ w τ x) (w_t t x) t)
    (hw_xcd : ContDiff ℝ 1 (w t₀))
    (hpde : ∀ x ∈ Ω,
      w_t t₀ x + (∑ k : Fin d, A k x *ᵥ coordDeriv (w t₀) k x) + B x *ᵥ w t₀ x = 0) :
    HasDerivAt (lyapunovFn Ω μ w)
      (2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x)) t₀ ∧
    2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x) =
      -(∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
          ⟪fluxField A μ (w t₀) y,
            TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
            ∂μHE[d - 1]) +
      ∫ x in Ω,
        ((∑ k : Fin d, coordDeriv μ k x * (w t₀ x ⬝ᵥ (A k x *ᵥ w t₀ x))) +
          (∑ k : Fin d, w t₀ x ⬝ᵥ (coordDeriv (A k) k x *ᵥ w t₀ x)) -
          2 * (w t₀ x ⬝ᵥ (B x *ᵥ w t₀ x))) * Real.exp (μ x) := by
  have hΩ_bdd : Bornology.IsBounded Ω := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hcl_cpt : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  refine ⟨hasDerivAt_lyapunovFn_of_continuousOn hΩ.isOpen.measurableSet hΩ_bdd ht₀
    hμ_cd.continuous.continuousOn hw_cont hwt_cont hw_tdiff, ?_⟩
  have hflux_cd : ContDiff ℝ 1 (fluxField A μ (w t₀)) := contDiff_fluxField hA_cd hμ_cd hw_xcd
  have hdiv_int : IntegrableOn
      (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fluxField A μ (w t₀)) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) Ω :=
    ((continuous_trace_fderiv_of_contDiff hflux_cd).continuousOn.integrableOn_compact
      hcl_cpt).mono_set subset_closure
  have hdiv_neg : IntegrableOn
      (fun x ↦ -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fluxField A μ (w t₀)) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))) Ω := hdiv_int.neg
  have hvol_int :=
    integrableOn_volumeIntegrand hΩ hA_cd hB_cont hμ_cd hw_xcd.continuous.continuousOn
  have hpt : ∀ x ∈ Ω,
      2 * ((w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x)) =
        -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fluxField A μ (w t₀)) x :
              EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) +
        ((∑ k : Fin d, coordDeriv μ k x * (w t₀ x ⬝ᵥ (A k x *ᵥ w t₀ x))) +
          (∑ k : Fin d, w t₀ x ⬝ᵥ (coordDeriv (A k) k x *ᵥ w t₀ x)) -
          2 * (w t₀ x ⬝ᵥ (B x *ᵥ w t₀ x))) * Real.exp (μ x) := by
    intro x hx
    have hwt_eq : w_t t₀ x =
        -(∑ k : Fin d, A k x *ᵥ coordDeriv (w t₀) k x) - B x *ᵥ w t₀ x := by
      ext i
      have hpi := congr_fun (hpde x hx) i
      simp only [Pi.add_apply, Pi.zero_apply] at hpi
      simp only [Pi.sub_apply, Pi.neg_apply]
      linarith
    have hdot_wt : w t₀ x ⬝ᵥ w_t t₀ x =
        -(∑ k : Fin d, w t₀ x ⬝ᵥ (A k x *ᵥ coordDeriv (w t₀) k x)) -
          w t₀ x ⬝ᵥ (B x *ᵥ w t₀ x) := by
      rw [hwt_eq, dotProduct_sub, dotProduct_neg, dotProduct_sum]
    have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fluxField A μ (w t₀)) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (2 * (∑ k : Fin d, w t₀ x ⬝ᵥ (A k x *ᵥ coordDeriv (w t₀) k x)) +
          (∑ k : Fin d, w t₀ x ⬝ᵥ (coordDeriv (A k) k x *ᵥ w t₀ x)) +
          ∑ k : Fin d, coordDeriv μ k x * (w t₀ x ⬝ᵥ (A k x *ᵥ w t₀ x))) * Real.exp (μ x) := by
      rw [trace_fderiv_fluxField_eq (fun k ↦ (hA_cd k).differentiable one_ne_zero x)
        (hμ_cd.differentiable one_ne_zero x) (hw_xcd.differentiable one_ne_zero x)]
      have hterm : ∀ k : Fin d,
          coordDeriv (fun y ↦ (w t₀ y ⬝ᵥ (A k y *ᵥ w t₀ y)) * Real.exp (μ y)) k x =
            (2 * (w t₀ x ⬝ᵥ (A k x *ᵥ coordDeriv (w t₀) k x)) +
              w t₀ x ⬝ᵥ (coordDeriv (A k) k x *ᵥ w t₀ x) +
              coordDeriv μ k x * (w t₀ x ⬝ᵥ (A k x *ᵥ w t₀ x))) * Real.exp (μ x) := fun k ↦
        coordDeriv_quadForm_mul_exp (hw_xcd.differentiable one_ne_zero x)
          ((hA_cd k).differentiable one_ne_zero x) (hμ_cd.differentiable one_ne_zero x)
          (hAsym k x) k
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdot_wt, htr]; ring
  calc 2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x)
      = ∫ x in Ω, 2 * ((w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x)) := (integral_const_mul 2 _).symm
    _ = ∫ x in Ω,
          (-(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
              (fderiv ℝ (fluxField A μ (w t₀)) x :
                EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) +
            ((∑ k : Fin d, coordDeriv μ k x * (w t₀ x ⬝ᵥ (A k x *ᵥ w t₀ x))) +
              (∑ k : Fin d, w t₀ x ⬝ᵥ (coordDeriv (A k) k x *ᵥ w t₀ x)) -
              2 * (w t₀ x ⬝ᵥ (B x *ᵥ w t₀ x))) * Real.exp (μ x)) :=
        setIntegral_congr_fun hΩ.isOpen.measurableSet hpt
    _ = -(∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fluxField A μ (w t₀)) x :
              EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) +
        ∫ x in Ω,
          ((∑ k : Fin d, coordDeriv μ k x * (w t₀ x ⬝ᵥ (A k x *ᵥ w t₀ x))) +
            (∑ k : Fin d, w t₀ x ⬝ᵥ (coordDeriv (A k) k x *ᵥ w t₀ x)) -
            2 * (w t₀ x ⬝ᵥ (B x *ᵥ w t₀ x))) * Real.exp (μ x) := by
        rw [integral_add hdiv_neg hvol_int, integral_neg]
    _ = -(∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
            ⟪fluxField A μ (w t₀) y,
              TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
              ∂μHE[d - 1]) +
        ∫ x in Ω,
          ((∑ k : Fin d, coordDeriv μ k x * (w t₀ x ⬝ᵥ (A k x *ᵥ w t₀ x))) +
            (∑ k : Fin d, w t₀ x ⬝ᵥ (coordDeriv (A k) k x *ᵥ w t₀ x)) -
            2 * (w t₀ x ⬝ᵥ (B x *ᵥ w t₀ x))) * Real.exp (μ x) := by
        rw [integral_trace_fderiv_eq_reducedBoundary hΩ hflux_cd]

/-- **Volume integral estimate from the combined remainder LMI.** If
`lmiMatrixWithRemainder C_L A B (fun k ↦ coordDeriv μ k x) x ≤ 0` holds pointwise on `Ω`, then the
volume term `ℐ(t₀)` is bounded above by `-C_L * lyapunovFn Ω μ w t₀`. -/
theorem volumeIntegral_le_neg_mul_lyapunovFn
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {C_L t₀ : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (hA_cd : ∀ k, ContDiff ℝ 1 (A k))
    (hB_cont : ContinuousOn B (closure Ω))
    (hμ_cd : ContDiff ℝ 1 μ)
    (hw_cont : ContinuousOn (w t₀) (closure Ω))
    (hLMI : ∀ x ∈ Ω, lmiMatrixWithRemainder C_L A B (fun k ↦ coordDeriv μ k x) x ≤ 0) :
    ∫ x in Ω,
      ((∑ k : Fin d, coordDeriv μ k x * (w t₀ x ⬝ᵥ (A k x *ᵥ w t₀ x))) +
        (∑ k : Fin d, w t₀ x ⬝ᵥ (coordDeriv (A k) k x *ᵥ w t₀ x)) -
        2 * (w t₀ x ⬝ᵥ (B x *ᵥ w t₀ x))) * Real.exp (μ x) ≤
      -C_L * lyapunovFn Ω μ w t₀ := by
  have hcl_cpt : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure
      (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1.closure
  have hvol_int := integrableOn_volumeIntegrand hΩ hA_cd hB_cont hμ_cd hw_cont
  have hlyap_int : IntegrableOn (fun x ↦ (w t₀ x ⬝ᵥ w t₀ x) * Real.exp (μ x)) Ω :=
    (((continuousOn_finsetSum _ fun j _ ↦ ((continuous_apply j).comp_continuousOn hw_cont).mul
      ((continuous_apply j).comp_continuousOn hw_cont)).mul
        (Real.continuous_exp.comp hμ_cd.continuous).continuousOn).integrableOn_compact
          hcl_cpt).mono_set subset_closure
  rw [lyapunovFn_def, ← integral_const_mul]
  refine setIntegral_mono_on hvol_int (hlyap_int.const_mul (-C_L)) hΩ.isOpen.measurableSet
    fun x hx ↦ ?_
  have hpt := dotProduct_mulVec_le_neg_of_lmiMatrixWithRemainder (hLMI x hx) (w t₀ x)
  calc ((∑ k : Fin d, coordDeriv μ k x * (w t₀ x ⬝ᵥ (A k x *ᵥ w t₀ x))) +
          (∑ k : Fin d, w t₀ x ⬝ᵥ (coordDeriv (A k) k x *ᵥ w t₀ x)) -
          2 * (w t₀ x ⬝ᵥ (B x *ᵥ w t₀ x))) * Real.exp (μ x)
      ≤ (-C_L * (w t₀ x ⬝ᵥ w t₀ x)) * Real.exp (μ x) :=
        mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le
    _ = -C_L * ((w t₀ x ⬝ᵥ w t₀ x) * Real.exp (μ x)) := by ring

end EnergyIdentity

/-! ### 3. Main Exponential Stabilization Theorems -/

section MainTheorems

variable {d n : ℕ}

private lemma exists_bounds_on_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hμ_cont : Continuous μ) :
    ∃ m M : ℝ, (∀ x ∈ Ω, m ≤ μ x) ∧ (∀ x ∈ Ω, μ x ≤ M) := by
  have hcl_cpt : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure
      (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1.closure
  obtain ⟨M, hM⟩ := hcl_cpt.exists_bound_of_continuousOn hμ_cont.continuousOn
  exact ⟨-M, M,
    fun x hx ↦ (abs_le.mp (by simpa [Real.norm_eq_abs] using hM x (subset_closure hx))).1,
    fun x hx ↦ (abs_le.mp (by simpa [Real.norm_eq_abs] using hM x (subset_closure hx))).2⟩

private lemma integrableOn_dotProduct_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hv : ContinuousOn v (closure Ω)) :
    IntegrableOn (fun x ↦ v x ⬝ᵥ v x) Ω := by
  have hcl_cpt : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure
      (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1.closure
  exact ((continuousOn_finsetSum _ fun j _ ↦ ((continuous_apply j).comp_continuousOn hv).mul
    ((continuous_apply j).comp_continuousOn hv)).integrableOn_compact hcl_cpt).mono_set
      subset_closure

section SharedPDEData

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
  {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
  {μ : EuclideanSpace ℝ (Fin d) → ℝ}
  {w w_t : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
  {Tmat : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
  {lam : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
  (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
  (hAsym : ∀ k y, (A k y).IsHermitian)
  (hA_cd : ∀ k, ContDiff ℝ 1 (A k))
  (hB_cont : ContinuousOn B (closure Ω))
  (hμ_cd : ContDiff ℝ 1 μ)
  (hT_meas : AEStronglyMeasurable Tmat
    (μHE[d - 1].restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω)))
  (hlam_meas : ∀ i, AEStronglyMeasurable (lam i)
    (μHE[d - 1].restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω)))
  (hT_orth : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
    Tmat y * (Tmat y)ᵀ = 1)
  (hT_diag : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
    (Tmat y)ᵀ * pencilMatrix (fun k ↦ A k y)
      (WithLp.ofLp (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y)) *
      Tmat y = Matrix.diagonal (fun i ↦ lam i y))

include hΩ hAsym hA_cd hB_cont hμ_cd hT_meas hlam_meas hT_orth hT_diag

/-- **Pointwise Lyapunov differential inequality under the combined remainder LMI.** At any
`t₀ ∈ (a, b)`, a solution of the symmetric hyperbolic PDE satisfying the combined remainder LMI
`lmiMatrixWithRemainder C_L A B (∇μ) ≤ 0` on `Ω` and `BoundaryFeedbackIneq` on `∂*Ω` satisfies
`L'(t₀) ≤ -C_L * L(t₀)`. -/
theorem lyapunovFn_hasDerivAt_le_of_lmiWithRemainder
    {utilde : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {C_L a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hLMI : ∀ x ∈ Ω, lmiMatrixWithRemainder C_L A B (fun k ↦ coordDeriv μ k x) x ≤ 0)
    (hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ioo a b ×ˢ closure Ω))
    (hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_t p.1 p.2)
      (Set.Ioo a b ×ˢ closure Ω))
    (hw_tdiff : ∀ t ∈ Set.Ioo a b, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ w τ x) (w_t t x) t)
    (hw_xcd : ContDiff ℝ 1 (w t₀))
    (hpde : ∀ x ∈ Ω,
      w_t t₀ x + (∑ k : Fin d, A k x *ᵥ coordDeriv (w t₀) k x) + B x *ᵥ w t₀ x = 0)
    (hbc : ∀ i, ∀ y ∈ boundaryNegPart
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam i,
      ((Tmat y)ᵀ *ᵥ w t₀ y) i = utilde i y)
    (hctrl : BoundaryFeedbackIneq μHE[d - 1]
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam μ
      (fun i y ↦ ((Tmat y)ᵀ *ᵥ w t₀ y) i) utilde) :
    HasDerivAt (lyapunovFn Ω μ w)
      (2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x)) t₀ ∧
    2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x) ≤ -C_L * lyapunovFn Ω μ w t₀ := by
  obtain ⟨hderiv, hdecomp⟩ := lyapunovFn_hasDerivAt_eq_neg_boundary_add_volume
    hΩ ht₀ hAsym hA_cd hB_cont hμ_cd hw_cont hwt_cont hw_tdiff hw_xcd hpde
  have hbd := boundaryFlux_nonneg_of_boundaryFeedbackIneq hΩ
    (fun k ↦ (hA_cd k).continuous.continuousOn) hμ_cd.continuous.continuousOn
    hw_xcd.continuous.continuousOn hT_meas hlam_meas hT_orth hT_diag hbc hctrl
  have hvol := volumeIntegral_le_neg_mul_lyapunovFn hΩ hA_cd hB_cont hμ_cd
    hw_xcd.continuous.continuousOn hLMI
  exact ⟨hderiv, by linarith⟩

/-- **Pointwise Lyapunov differential inequality from a feasible potential and remainder bound.**
At any `t₀ ∈ (a, b)`, a solution of the symmetric hyperbolic PDE with feasible Lyapunov potential
`IsFeasibleLyapunovPotential Ω A C_A μ`, remainder bound `vᵀ R(x) v ≤ C_B (vᵀ v)`, and
`BoundaryFeedbackIneq` satisfies `L'(t₀) ≤ -(C_A - C_B) * L(t₀)`. -/
theorem lyapunovFn_hasDerivAt_le_of_pde
    {utilde : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {C_A C_B a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hfeas : IsFeasibleLyapunovPotential Ω A C_A μ)
    (hrem : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      v ⬝ᵥ (remainderMatrix A B x *ᵥ v) ≤ C_B * (v ⬝ᵥ v))
    (hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ioo a b ×ˢ closure Ω))
    (hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_t p.1 p.2)
      (Set.Ioo a b ×ˢ closure Ω))
    (hw_tdiff : ∀ t ∈ Set.Ioo a b, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ w τ x) (w_t t x) t)
    (hw_xcd : ContDiff ℝ 1 (w t₀))
    (hpde : ∀ x ∈ Ω,
      w_t t₀ x + (∑ k : Fin d, A k x *ᵥ coordDeriv (w t₀) k x) + B x *ᵥ w t₀ x = 0)
    (hbc : ∀ i, ∀ y ∈ boundaryNegPart
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam i,
      ((Tmat y)ᵀ *ᵥ w t₀ y) i = utilde i y)
    (hctrl : BoundaryFeedbackIneq μHE[d - 1]
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam μ
      (fun i y ↦ ((Tmat y)ᵀ *ᵥ w t₀ y) i) utilde) :
    HasDerivAt (lyapunovFn Ω μ w)
      (2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x)) t₀ ∧
    2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x) ≤
      -(C_A - C_B) * lyapunovFn Ω μ w t₀ :=
  lyapunovFn_hasDerivAt_le_of_lmiWithRemainder hΩ hAsym hA_cd hB_cont hμ_cd
    hT_meas hlam_meas hT_orth hT_diag ht₀
    (fun x hx ↦ lmiMatrixWithRemainder_le_zero_of_source_est hAsym
      (fun k ↦ (hA_cd k).differentiable one_ne_zero x) (hrem x hx)
      ((isFeasibleLyapunovPotential_iff.mp hfeas).2 x hx))
    hw_cont hwt_cont hw_tdiff hw_xcd hpde hbc hctrl

/-- **Finite-horizon boundary feedback stabilization under the combined remainder LMI.**
On `[0, T)`, a solution `w` of the symmetric hyperbolic balance law on a bounded Lipschitz domain
`Ω` satisfying `lmiMatrixWithRemainder C_L A B (∇μ) ≤ 0` with `0 < C_L` and `BoundaryFeedbackIneq`
on `∂*Ω` obeys `L'(t) ≤ -C_L L(t)` on `(0, T)` and is exponentially stable in $L^2(\Omega)$ on
`[0, T)`. -/
theorem main_theorem_with_remainder_finite_horizon
    {utilde : ℝ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {C_L T : ℝ}
    (hCL : 0 < C_L)
    (hLMI : ∀ x ∈ Ω, lmiMatrixWithRemainder C_L A B (fun k ↦ coordDeriv μ k x) x ≤ 0)
    (hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ico 0 T ×ˢ closure Ω))
    (hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_t p.1 p.2)
      (Set.Ioo 0 T ×ˢ closure Ω))
    (hw_tdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ w τ x) (w_t t x) t)
    (hw_xcd : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 1 (w t))
    (hpde : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω,
      w_t t x + (∑ k : Fin d, A k x *ᵥ coordDeriv (w t) k x) + B x *ᵥ w t x = 0)
    (hbc : ∀ t ∈ Set.Ioo 0 T, ∀ i, ∀ y ∈ boundaryNegPart
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam i,
      ((Tmat y)ᵀ *ᵥ w t y) i = utilde t i y)
    (hctrl : ∀ t ∈ Set.Ioo 0 T, BoundaryFeedbackIneq μHE[d - 1]
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam μ
      (fun i y ↦ ((Tmat y)ᵀ *ᵥ w t y) i) (utilde t)) :
    (∀ t ∈ Set.Ioo 0 T, ∃ L', HasDerivAt (lyapunovFn Ω μ w) L' t ∧
      L' ≤ -C_L * lyapunovFn Ω μ w t) ∧
    IsExpStableL2On T Ω w := by
  have hΩ_bdd : Bornology.IsBounded Ω := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hw_Ioo : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ioo 0 T ×ˢ closure Ω) :=
    hw_cont.mono (Set.prod_mono (fun _ ht ↦ ⟨ht.1.le, ht.2⟩) Subset.rfl)
  have hderiv : ∀ t ∈ Set.Ioo 0 T, ∃ L', HasDerivAt (lyapunovFn Ω μ w) L' t ∧
      L' ≤ -C_L * lyapunovFn Ω μ w t := fun t ht ↦
    ⟨2 * ∫ x in Ω, (w t x ⬝ᵥ w_t t x) * Real.exp (μ x),
      lyapunovFn_hasDerivAt_le_of_lmiWithRemainder hΩ hAsym hA_cd hB_cont hμ_cd
        hT_meas hlam_meas hT_orth hT_diag ht hLMI hw_Ioo hwt_cont hw_tdiff (hw_xcd t ht)
        (hpde t ht) (hbc t ht) (hctrl t ht)⟩
  obtain ⟨m, M, hm, hM⟩ := exists_bounds_on_closure hΩ hμ_cd.continuous
  have hL_cont := continuousOn_lyapunovFn_Ico_of_continuousOn hΩ.isOpen.measurableSet hΩ_bdd
    hμ_cd.continuous.continuousOn hw_cont
  have hint : ∀ t ∈ Set.Ico 0 T, IntegrableOn (fun x ↦ w t x ⬝ᵥ w t x) Ω := fun t ht ↦
    integrableOn_dotProduct_of_continuousOn hΩ
      (hw_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩)
  exact ⟨hderiv, isExpStableL2On_of_lyapunov_decay hΩ.isOpen.measurableSet hCL
    hμ_cd.continuous.aestronglyMeasurable hm hM hint hL_cont hderiv⟩

/-- **Global boundary feedback stabilization under the combined remainder LMI.**
On `[0, ∞)`, a solution `w` of the symmetric hyperbolic balance law on a bounded Lipschitz domain
`Ω` satisfying `lmiMatrixWithRemainder C_L A B (∇μ) ≤ 0` with `0 < C_L` and `BoundaryFeedbackIneq`
on `∂*Ω` obeys `L'(t) ≤ -C_L L(t)` for all `t > 0` and is globally exponentially stable in
$L^2(\Omega)$. -/
theorem main_theorem_with_remainder_global
    {utilde : ℝ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {C_L : ℝ}
    (hCL : 0 < C_L)
    (hLMI : ∀ x ∈ Ω, lmiMatrixWithRemainder C_L A B (fun k ↦ coordDeriv μ k x) x ≤ 0)
    (hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ici 0 ×ˢ closure Ω))
    (hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_t p.1 p.2)
      (Set.Ioi 0 ×ˢ closure Ω))
    (hw_tdiff : ∀ t > 0, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ w τ x) (w_t t x) t)
    (hw_xcd : ∀ t > 0, ContDiff ℝ 1 (w t))
    (hpde : ∀ t > 0, ∀ x ∈ Ω,
      w_t t x + (∑ k : Fin d, A k x *ᵥ coordDeriv (w t) k x) + B x *ᵥ w t x = 0)
    (hbc : ∀ t > 0, ∀ i, ∀ y ∈ boundaryNegPart
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam i,
      ((Tmat y)ᵀ *ᵥ w t y) i = utilde t i y)
    (hctrl : ∀ t > 0, BoundaryFeedbackIneq μHE[d - 1]
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam μ
      (fun i y ↦ ((Tmat y)ᵀ *ᵥ w t y) i) (utilde t)) :
    (∀ t > 0, ∃ L', HasDerivAt (lyapunovFn Ω μ w) L' t ∧
      L' ≤ -C_L * lyapunovFn Ω μ w t) ∧
    IsExpStableL2 Ω w := by
  have hΩ_bdd : Bornology.IsBounded Ω := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hderiv : ∀ t > 0, ∃ L', HasDerivAt (lyapunovFn Ω μ w) L' t ∧
      L' ≤ -C_L * lyapunovFn Ω μ w t := fun t ht ↦
    ⟨2 * ∫ x in Ω, (w t x ⬝ᵥ w_t t x) * Real.exp (μ x),
      lyapunovFn_hasDerivAt_le_of_lmiWithRemainder (a := 0) (b := t + 1) hΩ hAsym hA_cd
        hB_cont hμ_cd hT_meas hlam_meas hT_orth hT_diag ⟨ht, lt_add_one t⟩ hLMI
        (hw_cont.mono (Set.prod_mono (fun _ hs ↦ hs.1.le) Subset.rfl))
        (hwt_cont.mono (Set.prod_mono (fun _ hs ↦ hs.1) Subset.rfl))
        (fun s hs x hx ↦ hw_tdiff s hs.1 x hx) (hw_xcd t ht) (hpde t ht)
        (hbc t ht) (hctrl t ht)⟩
  obtain ⟨m, M, hm, hM⟩ := exists_bounds_on_closure hΩ hμ_cd.continuous
  have hL_cont := continuousOn_lyapunovFn_Ici_of_continuousOn hΩ.isOpen.measurableSet hΩ_bdd
    hμ_cd.continuous.continuousOn hw_cont
  have hint : ∀ t ≥ 0, IntegrableOn (fun x ↦ w t x ⬝ᵥ w t x) Ω := fun t ht ↦
    integrableOn_dotProduct_of_continuousOn hΩ
      (hw_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩)
  exact ⟨hderiv, isExpStableL2_of_lyapunov_decay hΩ.isOpen.measurableSet hCL
    hμ_cd.continuous.aestronglyMeasurable hm hM hint hL_cont hderiv⟩

/-- **Main stabilization theorem (finite horizon `[0, T)`).** Let `w` solve the multi-dimensional
symmetric linear hyperbolic balance law `∂_t w + ∑_k A^(k) ∂_{x_k} w + B w = 0` on a bounded
Lipschitz domain `Ω`. Assume `μ` is a feasible Lyapunov potential with constant `C_A`, the
remainder matrix satisfies `vᵀ R(x) v ≤ C_B (vᵀ v)` on `Ω` with `C_B < C_A`, and the incoming
boundary characteristic variables satisfy `BoundaryFeedbackIneq` on `∂*Ω`. Then with
`C_L = C_A - C_B > 0`, the Lyapunov functional satisfies `L'(t) ≤ -C_L L(t)` on `(0, T)` and `w`
is exponentially stable in $L^2(\Omega)$ on `[0, T)`. -/
theorem main_theorem_finite_horizon
    {utilde : ℝ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {C_A C_B T : ℝ}
    (hfeas : IsFeasibleLyapunovPotential Ω A C_A μ)
    (hCB_lt : C_B < C_A)
    (hrem : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      v ⬝ᵥ (remainderMatrix A B x *ᵥ v) ≤ C_B * (v ⬝ᵥ v))
    (hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ico 0 T ×ˢ closure Ω))
    (hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_t p.1 p.2)
      (Set.Ioo 0 T ×ˢ closure Ω))
    (hw_tdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ w τ x) (w_t t x) t)
    (hw_xcd : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 1 (w t))
    (hpde : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω,
      w_t t x + (∑ k : Fin d, A k x *ᵥ coordDeriv (w t) k x) + B x *ᵥ w t x = 0)
    (hbc : ∀ t ∈ Set.Ioo 0 T, ∀ i, ∀ y ∈ boundaryNegPart
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam i,
      ((Tmat y)ᵀ *ᵥ w t y) i = utilde t i y)
    (hctrl : ∀ t ∈ Set.Ioo 0 T, BoundaryFeedbackIneq μHE[d - 1]
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam μ
      (fun i y ↦ ((Tmat y)ᵀ *ᵥ w t y) i) (utilde t)) :
    (∀ t ∈ Set.Ioo 0 T, ∃ L', HasDerivAt (lyapunovFn Ω μ w) L' t ∧
      L' ≤ -(C_A - C_B) * lyapunovFn Ω μ w t) ∧
    IsExpStableL2On T Ω w :=
  main_theorem_with_remainder_finite_horizon hΩ hAsym hA_cd hB_cont hμ_cd
    hT_meas hlam_meas hT_orth hT_diag (sub_pos.mpr hCB_lt)
    (fun x hx ↦ lmiMatrixWithRemainder_le_zero_of_source_est hAsym
      (fun k ↦ (hA_cd k).differentiable one_ne_zero x) (hrem x hx)
      ((isFeasibleLyapunovPotential_iff.mp hfeas).2 x hx))
    hw_cont hwt_cont hw_tdiff hw_xcd hpde hbc hctrl

/-- **Main stabilization theorem (global `[0, ∞)`).** Let `w` solve the multi-dimensional symmetric
linear hyperbolic balance law `∂_t w + ∑_k A^(k) ∂_{x_k} w + B w = 0` on a bounded Lipschitz domain
`Ω`. Assume `μ` is a feasible Lyapunov potential with constant `C_A`, the remainder matrix
satisfies `vᵀ R(x) v ≤ C_B (vᵀ v)` on `Ω` with `C_B < C_A`, and the incoming boundary
characteristic variables satisfy `BoundaryFeedbackIneq` on `∂*Ω`. Then with `C_L = C_A - C_B > 0`,
the Lyapunov functional satisfies `L'(t) ≤ -C_L L(t)` for all `t > 0` and `w` is globally
exponentially stable in $L^2(\Omega)$. -/
theorem main_theorem_global
    {utilde : ℝ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {C_A C_B : ℝ}
    (hfeas : IsFeasibleLyapunovPotential Ω A C_A μ)
    (hCB_lt : C_B < C_A)
    (hrem : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      v ⬝ᵥ (remainderMatrix A B x *ᵥ v) ≤ C_B * (v ⬝ᵥ v))
    (hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ici 0 ×ˢ closure Ω))
    (hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_t p.1 p.2)
      (Set.Ioi 0 ×ˢ closure Ω))
    (hw_tdiff : ∀ t > 0, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ w τ x) (w_t t x) t)
    (hw_xcd : ∀ t > 0, ContDiff ℝ 1 (w t))
    (hpde : ∀ t > 0, ∀ x ∈ Ω,
      w_t t x + (∑ k : Fin d, A k x *ᵥ coordDeriv (w t) k x) + B x *ᵥ w t x = 0)
    (hbc : ∀ t > 0, ∀ i, ∀ y ∈ boundaryNegPart
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam i,
      ((Tmat y)ᵀ *ᵥ w t y) i = utilde t i y)
    (hctrl : ∀ t > 0, BoundaryFeedbackIneq μHE[d - 1]
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) lam μ
      (fun i y ↦ ((Tmat y)ᵀ *ᵥ w t y) i) (utilde t)) :
    (∀ t > 0, ∃ L', HasDerivAt (lyapunovFn Ω μ w) L' t ∧
      L' ≤ -(C_A - C_B) * lyapunovFn Ω μ w t) ∧
    IsExpStableL2 Ω w :=
  main_theorem_with_remainder_global hΩ hAsym hA_cd hB_cont hμ_cd
    hT_meas hlam_meas hT_orth hT_diag (sub_pos.mpr hCB_lt)
    (fun x hx ↦ lmiMatrixWithRemainder_le_zero_of_source_est hAsym
      (fun k ↦ (hA_cd k).differentiable one_ne_zero x) (hrem x hx)
      ((isFeasibleLyapunovPotential_iff.mp hfeas).2 x hx))
    hw_cont hwt_cont hw_tdiff hw_xcd hpde hbc hctrl

end SharedPDEData

end MainTheorems

/-! ### 4. Intended-Domain Non-Vacuity Witness: 2D Barotropic Euler on the Unit Disk -/

section BarotropicEulerWitness

private def witnessEulerJac : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun k ↦ if k = 0 then BarotropicEuler.symmJac1 2 1 else BarotropicEuler.symmJac2 0 1

private noncomputable def witnessEulerSol (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  Real.exp (-2 * t + x 0) • (![0, 0, 1] : Fin 3 → ℝ)

private lemma contDiff_coord_zero :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma coordDeriv_coord_zero (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    coordDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) k x = if k = 0 then 1 else 0 := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
      ⇑(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := rfl
  rw [coordDeriv_def, hfun,
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).fderiv]
  fin_cases k <;> simp

private lemma witnessEuler_feas (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsFeasibleLyapunovPotential Ω (fun k _ ↦ witnessEulerJac k) (1 / 2) (fun x ↦ -x 0) := by
  have hμ_lin : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0) =
      fun x ↦ ∑ j : Fin 2, (![(-1 : ℝ), 0] j) * x j := by
    ext x; simp [Fin.sum_univ_two]
  rw [hμ_lin]
  refine isFeasibleLyapunovPotential_linear Ω (by norm_num) ?_
  have hdiagDom := BarotropicEuler.eulerLMI_le_zero_of_diagDom
    (v₁ := 2) (v₂ := 0) (a := 1) (mbar₁ := 2) (mbar₂ := 0) (σ := 3 / 2) (C_L := 1 / 2)
    one_pos (by norm_num) (by norm_num) (by norm_num)
  have hlmi_eq : lmiMatrix (1 / 2) witnessEulerJac ![-1, 0] =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (-(1 / 2 : ℝ) * 2) • BarotropicEuler.symmJac1 2 1 +
        (-(1 / 2 : ℝ) * 0) • BarotropicEuler.symmJac2 0 1 := by
    rw [lmiMatrix_def, Fin.sum_univ_two]
    have h1 : (-(1 / 2 : ℝ) * 2) = -1 := by norm_num
    have h2 : (-(1 / 2 : ℝ) * 0) = 0 := by norm_num
    rw [h1, h2, add_assoc]
    rfl
  rw [hlmi_eq]
  exact hdiagDom

private lemma witnessEuler_coordDeriv (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    coordDeriv (witnessEulerSol t) k x =
      if k = 0 then Real.exp (-2 * t + x 0) • (![0, 0, 1] : Fin 3 → ℝ) else 0 := by
  let e₂ : Fin 3 → ℝ := ![0, 0, 1]
  have hclm : witnessEulerSol t =
      fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₂ (Real.exp (-2 * t + y 0)) := by
    ext y i; simp [witnessEulerSol, e₂]
  have hp0_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
    contDiff_coord_zero.differentiable one_ne_zero x
  have hlin_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -2 * t + y 0) x :=
    (differentiableAt_const (-2 * t)).add hp0_diff
  rw [hclm, coordDeriv_comp_continuousLinearMap _ hlin_diff.exp k, coordDeriv_exp hlin_diff k]
  have hcd_lin : coordDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ -2 * t + y 0) k x =
      if k = 0 then 1 else 0 := by
    rw [coordDeriv_add (differentiableAt_const _) hp0_diff,
      coordDeriv_const, zero_add, coordDeriv_coord_zero]
  rw [hcd_lin]
  fin_cases k <;> simp [e₂]

private lemma witnessEuler_pde (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (-2 * Real.exp (-2 * t + x 0)) • (![0, 0, 1] : Fin 3 → ℝ) +
      (∑ k : Fin 2, witnessEulerJac k *ᵥ coordDeriv (witnessEulerSol t) k x) = 0 := by
  have hAe₂ : BarotropicEuler.symmJac1 2 1 *ᵥ (![0, 0, 1] : Fin 3 → ℝ) =
      (2 : ℝ) • (![0, 0, 1] : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [Fin.sum_univ_two, witnessEuler_coordDeriv t x 0, witnessEuler_coordDeriv t x 1]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Matrix.mulVec_zero, add_zero,
    witnessEulerJac, Matrix.mulVec_smul, hAe₂]
  ext i; fin_cases i <;> simp; ring

private lemma witnessEuler_div_nonneg (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (fluxField (fun k _ ↦ witnessEulerJac k) (fun y ↦ -y 0) (witnessEulerSol t)) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hAe₂ : BarotropicEuler.symmJac1 2 1 *ᵥ (![0, 0, 1] : Fin 3 → ℝ) =
      (2 : ℝ) • (![0, 0, 1] : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hw_cd : ContDiff ℝ 1 (witnessEulerSol t) :=
    (Real.contDiff_exp.comp (contDiff_const.add contDiff_coord_zero)).smul contDiff_const
  have hflux_cd : ContDiff ℝ 1
      (fluxField (fun k _ ↦ witnessEulerJac k) (fun y ↦ -y 0) (witnessEulerSol t)) :=
    contDiff_fluxField (fun _ ↦ contDiff_const) contDiff_coord_zero.neg hw_cd
  have hflux_eq : fluxField (fun k _ ↦ witnessEulerJac k) (fun y ↦ -y 0) (witnessEulerSol t) =
      fun y ↦ WithLp.toLp 2 (fun k : Fin 2 ↦
        if k = 0 then 2 * Real.exp (-4 * t) * Real.exp (y 0) else 0) := by
    ext y k
    rw [fluxField_apply]
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, witnessEulerJac, witnessEulerSol,
        Matrix.mulVec_smul, hAe₂, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have he2 : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (![0, 0, 1] : Fin 3 → ℝ) = 1 := by
        simp [dotProduct, Fin.sum_univ_three]
      rw [he2, mul_one]
      calc Real.exp (-2 * t + y 0) * (2 * Real.exp (-2 * t + y 0)) * Real.exp (-y 0)
          = 2 * (Real.exp (-2 * t + y 0) * Real.exp (-2 * t + y 0) * Real.exp (-y 0)) := by ring
        _ = 2 * Real.exp ((-2 * t + y 0) + (-2 * t + y 0) + -y 0) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ = 2 * Real.exp (-4 * t + y 0) := by congr 2; ring
        _ = 2 * Real.exp (-4 * t) * Real.exp (y 0) := by rw [Real.exp_add]; ring
    · have hA2e2 : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ
          (BarotropicEuler.symmJac2 0 1 *ᵥ (![0, 0, 1] : Fin 3 → ℝ)) = 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.mk_one, Fin.isValue, h10, ↓reduceIte, witnessEulerJac, witnessEulerSol,
        Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hA2e2, mul_zero,
        zero_mul]
  rw [trace_fderiv_eq_sum_coordDeriv (hflux_cd.differentiable one_ne_zero x), Fin.sum_univ_two]
  have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fluxField (fun k _ ↦ witnessEulerJac k) (fun z ↦ -z 0) (witnessEulerSol t) y 0) =
      fun y ↦ (2 * Real.exp (-4 * t)) * Real.exp (y 0) := by
    ext y; rw [hflux_eq]; simp
  have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fluxField (fun k _ ↦ witnessEulerJac k) (fun z ↦ -z 0) (witnessEulerSol t) y 1) =
      fun _ ↦ 0 := by
    ext y; rw [hflux_eq]; simp
  have hp0_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
    contDiff_coord_zero.differentiable one_ne_zero x
  rw [h0, h1, coordDeriv_const, add_zero, coordDeriv_const_mul _ hp0_diff.exp,
    coordDeriv_exp hp0_diff, coordDeriv_coord_zero]
  simp only [↓reduceIte, one_mul]
  positivity

private lemma witnessEuler_init_pos :
    0 < l2Norm (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (witnessEulerSol 0) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  rw [l2Norm_def]
  refine Real.sqrt_pos.mpr ?_
  rw [l2SqNorm_def]
  have hlow : ∀ x ∈ Ω, Real.exp (-2) ≤ witnessEulerSol 0 x ⬝ᵥ witnessEulerSol 0 x := fun x hx ↦ by
    have hx0 : -1 ≤ x 0 := by
      have hlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hx
      have habs : |x 0| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x 0
      linarith [(abs_le.mp (habs.trans hlt.le)).1]
    have he2 : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (![0, 0, 1] : Fin 3 → ℝ) = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    have hdot : witnessEulerSol 0 x ⬝ᵥ witnessEulerSol 0 x = Real.exp (2 * x 0) := by
      simp only [witnessEulerSol, mul_zero, zero_add, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, he2, mul_one, ← Real.exp_add]
      congr 1; ring
    rw [hdot]
    exact Real.exp_le_exp.mpr (by linarith)
  have hvol_pos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
      measure_ball_lt_top.ne
  have hw0_cont : ContinuousOn (witnessEulerSol 0) (closure Ω) :=
    ((Real.continuous_exp.comp (continuous_const.add
      contDiff_coord_zero.continuous)).smul continuous_const).continuousOn
  have hint0 := integrableOn_dotProduct_of_continuousOn
    MeasureTheory.isBoundedLipschitzDomain_ball_fin_two hw0_cont
  have hmono := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint0
    Metric.isOpen_ball.measurableSet hlow
  have hconst_eq : ∫ _ in Ω, Real.exp (-2) = (volume Ω).toReal * Real.exp (-2) := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul]
  rw [hconst_eq] at hmono
  exact lt_of_lt_of_le (mul_pos hvol_pos (Real.exp_pos _)) hmono

/-- **Concrete intended-domain witness for `main_theorem_global`.** On the two-dimensional unit
disk `Ω = Metric.ball 0 1 ⊆ ℝ²`, the linearized symmetrized barotropic Euler system with
supersonic horizontal flow `(v₁, v₂) = (2, 0)` and sound speed `a = 1`, linear Lyapunov potential
`μ(x) = -x₀` (`C_A = 1 / 2`, `C_B = 0`), explicit orthogonal boundary diagonalization along the
reduced-boundary outer normal, and analytical solution `w(t, x) = exp(-2 t + x₀) • (0, 0, 1)ᵀ`
jointly satisfies every hypothesis of `main_theorem_global`, has strictly positive initial $L^2$
norm, and achieves global $L^2(\Omega)$ exponential stability. -/
theorem barotropicEuler_disk_main_theorem_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let A : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun k _ ↦ if k = 0 then BarotropicEuler.symmJac1 2 1 else BarotropicEuler.symmJac2 0 1
    let μ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0
    let w : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ :=
      fun t x ↦ Real.exp (-2 * t + x 0) • (![0, 0, 1] : Fin 3 → ℝ)
    MeasureTheory.IsBoundedLipschitzDomain Ω ∧
    IsFeasibleLyapunovPotential Ω A (1 / 2) μ ∧
    (∀ t > 0, ∀ x ∈ Ω,
      (-2 * Real.exp (-2 * t + x 0)) • (![0, 0, 1] : Fin 3 → ℝ) +
        (∑ k : Fin 2, A k x *ᵥ coordDeriv (w t) k x) = 0) ∧
    0 < l2Norm Ω (w 0) ∧
    (∀ t > 0, ∃ L', HasDerivAt (lyapunovFn Ω μ w) L' t ∧
      L' ≤ -(1 / 2) * lyapunovFn Ω μ w t) ∧
    IsExpStableL2 Ω w := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let A : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun k _ ↦ witnessEulerJac k
  let B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 0
  let μ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0
  let w : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ := witnessEulerSol
  let w_t : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ :=
    fun t x ↦ (-2 * Real.exp (-2 * t + x 0)) • (![0, 0, 1] : Fin 3 → ℝ)
  let rb := TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) Ω
  let ν := TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) Ω
  let νB := TauCeti.outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) Ω
  let Tmat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun y ↦ BarotropicEuler.eulerTransformMatrix (νB y 0) (νB y 1)
  let lam : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i y ↦ BarotropicEuler.eulerEigval 2 0 1 (νB y 0) (νB y 1) i
  let utilde : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t i y ↦ ((Tmat y)ᵀ *ᵥ w t y) i
  have hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω :=
    MeasureTheory.isBoundedLipschitzDomain_ball_fin_two
  have hAsym : ∀ k y, (A k y).IsHermitian := fun k _ ↦ by
    fin_cases k
    · exact BarotropicEuler.symmJac1_isHermitian 2 1
    · exact BarotropicEuler.symmJac2_isHermitian 0 1
  have hA_cd : ∀ k, ContDiff ℝ 1 (A k) := fun _ ↦ contDiff_const
  have hB_cont : ContinuousOn B (closure Ω) := continuousOn_const
  have hμ_cd : ContDiff ℝ 1 μ := contDiff_coord_zero.neg
  have hfeas : IsFeasibleLyapunovPotential Ω A (1 / 2) μ := witnessEuler_feas Ω
  have hrem : ∀ x ∈ Ω, ∀ v : Fin 3 → ℝ,
      v ⬝ᵥ (remainderMatrix A B x *ᵥ v) ≤ 0 * (v ⬝ᵥ v) := fun x _ v ↦ by
    rw [dotProduct_mulVec_remainderMatrix]; simp [A, B, coordDeriv_const]
  have hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ w p.1 p.2)
      (Set.Ici 0 ×ˢ closure Ω) :=
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_fst).add
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd))).smul
        continuous_const).continuousOn
  have hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ w_t p.1 p.2)
      (Set.Ioi 0 ×ˢ closure Ω) :=
    ((continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).add
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd)))).smul
        continuous_const).continuousOn
  have hw_tdiff : ∀ t > 0, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ w τ x) (w_t t x) t := fun t _ x _ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * τ + x 0) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).add_const (x 0)
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * τ + x 0))
        (-2 * Real.exp (-2 * t + x 0)) t := by
      simpa [mul_comm] using hlin.exp
    exact hexp.smul_const (![0, 0, 1] : Fin 3 → ℝ)
  have hw_xcd : ∀ t > 0, ContDiff ℝ 1 (w t) := fun t _ ↦
    (Real.contDiff_exp.comp (contDiff_const.add contDiff_coord_zero)).smul contDiff_const
  have hpde : ∀ t > 0, ∀ x ∈ Ω,
      w_t t x + (∑ k : Fin 2, A k x *ᵥ coordDeriv (w t) k x) + B x *ᵥ w t x = 0 :=
    fun t _ x _ ↦ by simp only [B, Matrix.zero_mulVec, add_zero]; exact witnessEuler_pde t x
  have hνB0 : Measurable (fun y ↦ νB y 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp TauCeti.measurable_outerNormalBorel
  have hνB1 : Measurable (fun y ↦ νB y 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp TauCeti.measurable_outerNormalBorel
  have hT_meas : AEStronglyMeasurable Tmat (μHE[1].restrict rb) := by
    have hcont_mat : Continuous (fun p : ℝ × ℝ ↦ BarotropicEuler.eulerTransformMatrix p.1 p.2) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          BarotropicEuler.eulerTransformMatrix_00, BarotropicEuler.eulerTransformMatrix_01,
          BarotropicEuler.eulerTransformMatrix_02, BarotropicEuler.eulerTransformMatrix_10,
          BarotropicEuler.eulerTransformMatrix_11, BarotropicEuler.eulerTransformMatrix_12,
          BarotropicEuler.eulerTransformMatrix_20, BarotropicEuler.eulerTransformMatrix_21,
          BarotropicEuler.eulerTransformMatrix_22] <;>
        fun_prop
    exact hcont_mat.comp_aestronglyMeasurable (hνB0.prodMk hνB1).aestronglyMeasurable
  have hlam_meas : ∀ i : Fin 3, AEStronglyMeasurable (lam i) (μHE[1].restrict rb) := fun i ↦ by
    have hcont_l : Continuous (fun p : ℝ × ℝ ↦ BarotropicEuler.eulerEigval 2 0 1 p.1 p.2 i) := by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          BarotropicEuler.eulerEigval_zero, BarotropicEuler.eulerEigval_one,
          BarotropicEuler.eulerEigval_two] <;>
        fun_prop
    exact (hcont_l.measurable.comp (hνB0.prodMk hνB1)).aestronglyMeasurable
  have hν_unit : ∀ y ∈ rb, (νB y 0) ^ 2 + (νB y 1) ^ 2 = 1 := fun y hy ↦ by
    have hsq : ‖ν y‖ ^ 2 = 1 := by rw [TauCeti.norm_outerNormal hy, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [νB, TauCeti.outerNormalBorel_of_mem hy] using hsq
  have hT_orth : ∀ y ∈ rb, Tmat y * (Tmat y)ᵀ = 1 := fun y hy ↦
    BarotropicEuler.eulerTransformMatrix_mul_transpose_self (hν_unit y hy)
  have hT_diag : ∀ y ∈ rb,
      (Tmat y)ᵀ * pencilMatrix (fun k ↦ A k y) (WithLp.ofLp (ν y)) * Tmat y =
        Matrix.diagonal (fun i ↦ lam i y) := fun y hy ↦ by
    have hpencil : pencilMatrix (fun k ↦ A k y) (WithLp.ofLp (ν y)) =
        BarotropicEuler.eulerPencil 2 0 1 (νB y 0) (νB y 1) := by
      rw [pencilMatrix_def, BarotropicEuler.eulerPencil_def, Fin.sum_univ_two]
      simp only [A, witnessEulerJac, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        νB, TauCeti.outerNormalBorel_of_mem hy]
      rfl
    rw [hpencil]
    exact BarotropicEuler.eulerTransformMatrix_diag (hν_unit y hy) 2 0 1
  have hbc : ∀ t > 0, ∀ i, ∀ y ∈ boundaryNegPart rb lam i,
      ((Tmat y)ᵀ *ᵥ w t y) i = utilde t i y := fun _ _ _ _ _ ↦ rfl
  have hctrl : ∀ t > 0, BoundaryFeedbackIneq μHE[1] rb lam μ
      (fun i y ↦ ((Tmat y)ᵀ *ᵥ w t y) i) (utilde t) := fun t ht ↦ by
    rw [boundaryFeedbackIneq_iff_sum_nonneg,
      ← boundaryFlux_eq_sum_characteristic hΩ (fun k ↦ (hA_cd k).continuous.continuousOn)
        hμ_cd.continuous.continuousOn (hw_xcd t ht).continuous.continuousOn
        hT_meas hlam_meas hT_orth hT_diag (hbc t ht),
      ← integral_trace_fderiv_eq_reducedBoundary hΩ (contDiff_fluxField hA_cd hμ_cd (hw_xcd t ht))]
    exact integral_nonneg (witnessEuler_div_nonneg t)
  have hmain := main_theorem_global (C_A := 1 / 2) (C_B := 0) hΩ hAsym hA_cd hB_cont hμ_cd
    hT_meas hlam_meas hT_orth hT_diag hfeas (by norm_num) hrem
    hw_cont hwt_cont hw_tdiff hw_xcd hpde hbc hctrl
  refine ⟨hΩ, hfeas, fun t _ x _ ↦ witnessEuler_pde t x, witnessEuler_init_pos, ?_, hmain.2⟩
  intro t ht
  rcases hmain.1 t ht with ⟨L', hd, hle⟩
  rw [sub_zero] at hle
  exact ⟨L', hd, hle⟩

end BarotropicEulerWitness

end Papers.arxiv_2303_05598
