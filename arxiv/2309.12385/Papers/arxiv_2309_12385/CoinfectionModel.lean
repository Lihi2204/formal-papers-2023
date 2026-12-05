module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhoana P. Romero-Leiton, Idriss Sekkak,
   Julien Arino, Bouchra Nasri, "Mathematical modelling of the first HIV/ZIKV co-infection cases
   in Colombia and Brazil", arXiv:2309.12385 (v1), https://arxiv.org/abs/2309.12385v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12385.OptimalControlWellPosed
public import Papers.arxiv_2309_12385.ZikvThresholds

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Qualitative Analysis of the HIV/ZIKV Co-Infection Model (`Fin 8`)

Compactness, positive invariance, and global forward well-posedness of `coinfOmega`,
next-generation matrix inversion, characteristic polynomial, spectrum, and spectral radius
`coinfR0`, normalized forward sensitivity indices of `hivRh` and `zikvRz`, Fréchet
differentiability of `coinfField`, factorization of the Jacobian characteristic polynomial at
`coinfDFE`, and local asymptotic stability when `coinfR0 < 1`.

## Main declarations

* **Invariant region & global flow**: `isCompact_coinfOmega`, `coinfDFE_mem_coinfOmega`,
  `coinfField_coinfDFE`, `hasFDerivAt_coinfField`, `isPositivelyInvariant_coinfOmega`,
  `existsUnique_coinf_global_sol`.
* **Next-generation operator & `coinfR0`**: `det_coinfVMatrix`, `det_coinfVMatrix_ne_zero`,
  `coinfVMatrix_inv`, `coinfFMatrix_mul_inv_coinfVMatrix`, `charpoly_coinfNextGen`,
  `spectrum_coinfNextGen`, `spectralRadius_coinfNextGen`.
* **Sensitivity indices**: `hasDerivAt_hivRh_*`, `sensitivityIndex_hivRh_*`,
  `hasDerivAt_zikvRz_*`, `sensitivityIndex_zikvRz_*`, `sensitivityIndex_zikvRz_signs`.
* **DFE linearization & stability**: `charpoly_coinfJacobian_dfe`,
  `coinfJacobian_dfe_apply_two_two`, `isHurwitzStable_coinfJacobian_dfe`,
  `coinf_dfe_las_of_R0_lt_one`.

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* Section `\label{sec-coinfection}` (`Template3.tex:700-848`): `\label{omega}`,
  `\label{prop-las-dfe}`.
* Appendix `\label{appendix:A6}` (`Template3.tex:1449-1466`).

## Formalization Notes

* At `Template3.tex:825`, `\mathbf{D}_{44}` prints `+\kappa_2 - \beta_h \Lambda / \mu =`
  `(\sigma_1 + \mu)(1 - \mathcal{R}_h)` without its leading minus sign; the exact Jacobian entry is
  `(\sigma_1 + \mu)(\mathcal{R}_h - 1)` (`coinfJacobian_dfe_apply_two_two`), matching
  `charpoly_coinfJacobian_dfe`.
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Matrix Metric Polynomial Set Topology
open scoped NNReal ENNReal

/-! ### 1. Compactness, Fréchet Derivative, Positive Invariance & Global Flow -/

/-- The biological state region `coinfOmega Λ μ Λ_m μ_m` is compact in `EuclideanSpace ℝ (Fin
8)`. -/
theorem isCompact_coinfOmega (Λ μ Λ_m μ_m : ℝ) :
    IsCompact (coinfOmega Λ μ Λ_m μ_m) := by
  have hproj (i : Fin 8) : Continuous (fun x : EuclideanSpace ℝ (Fin 8) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have h0 := hproj 0; have h1 := hproj 1; have h2 := hproj 2; have h3 := hproj 3
  have h4 := hproj 4; have h5 := hproj 5; have h6 := hproj 6; have h7 := hproj 7
  have hclosed : IsClosed (coinfOmega Λ μ Λ_m μ_m) := by
    rw [coinfOmega_def]
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 8) ↦ coinfHumanPop x) := by
      simp only [coinfHumanPop_apply]; fun_prop
    have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin 8) ↦ coinfMosquitoPop x) := by
      simp only [coinfMosquitoPop_apply]; fun_prop
    exact (ODE.isClosed_nonnegOrthant (Fin 8)).inter
      ((isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const))
  by_cases hΛμ : 0 ≤ Λ / μ
  · refine isCompact_of_isClosed_isBounded hclosed
      (isBounded_iff_forall_norm_le.mpr ⟨3 * max (Λ / μ) (Λ_m / μ_m),
        fun _ hx ↦ norm_le_of_mem_coinfOmega hΛμ hx⟩)
  · have hempty : coinfOmega Λ μ Λ_m μ_m = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      rw [mem_coinfOmega_iff] at hx
      exact hΛμ (by linarith [hx.1 0, hx.1 1, hx.1 2, hx.1 3, hx.1 4, hx.1 5, hx.2.1])
    exact hempty ▸ isCompact_empty

/-- The disease-free equilibrium `coinfDFE Λ μ Λ_m μ_m` lies in `coinfOmega Λ μ Λ_m μ_m`
whenever `0 ≤ Λ`, `0 < μ`, `0 ≤ Λ_m`, and `0 < μ_m`. -/
theorem coinfDFE_mem_coinfOmega {Λ μ Λ_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hμ : 0 < μ) (hΛ_m : 0 ≤ Λ_m) (hμ_m : 0 < μ_m) :
    coinfDFE Λ μ Λ_m μ_m ∈ coinfOmega Λ μ Λ_m μ_m := by
  rw [mem_coinfOmega_iff]
  refine ⟨fun i ↦ ?_, by simp, by simp⟩
  fin_cases i <;> simp [div_nonneg hΛ hμ.le, div_nonneg hΛ_m hμ_m.le]

/-- The uncontrolled co-infection vector field `coinfField` vanishes at `coinfDFE` whenever
`μ ≠ 0` and `μ_m ≠ 0`. -/
@[simp] theorem coinfField_coinfDFE
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ}
    (hμ : μ ≠ 0) (hμ_m : μ_m ≠ 0) :
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      (coinfDFE Λ μ Λ_m μ_m) = 0 := by
  ext i
  fin_cases i <;> simp [mul_div_cancel₀ _ hμ, mul_div_cancel₀ _ hμ_m]

/-- The co-infection vector field `coinfField` has Fréchet derivative
`Matrix.toEuclideanCLM (coinfJacobian ... x)` at every state `x : EuclideanSpace ℝ (Fin 8)`. -/
theorem hasFDerivAt_coinfField
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    HasFDerivAt
      (coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m x)) x := by
  let e : EuclideanSpace ℝ (Fin 8) ≃L[ℝ] (Fin 8 → ℝ) := EuclideanSpace.equiv (Fin 8) ℝ
  let p : Fin 8 → EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
  have hp : ∀ j : Fin 8, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 8) ↦ y j) (p j) x :=
    fun j ↦ (p j).hasFDerivAt
  have h0_712 := (((((hp 7).const_mul β_m).fun_add ((hp 1).const_mul β_z)).fun_add
    ((hp 2).const_mul β_h)).fun_mul (hp 0))
  have h0_71 := ((((hp 7).const_mul β_m).fun_add ((hp 1).const_mul β_z)).fun_mul (hp 0))
  have h12 := ((hp 1).const_mul (ω₂ * β_h)).fun_mul (hp 2)
  have h21 := ((hp 2).const_mul (ω₂ * β_h)).fun_mul (hp 1)
  have h20 := ((hp 2).const_mul β_h).fun_mul (hp 0)
  have h71_2 :=
    (((((hp 7).const_mul β_m).fun_add ((hp 1).const_mul β_z)).const_mul ω₁).fun_mul (hp 2))
  have hmos := ((((hp 1).fun_add (hp 3)).const_mul α_m).fun_mul (hp 6))
  let M := Matrix.toEuclideanCLM (𝕜 := ℝ)
    (coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m x)
  have hm (i : Fin 8) (v : EuclideanSpace ℝ (Fin 8)) :
      ((p i).comp M) v =
        ∑ j : Fin 8,
          coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m x i j *
            v j := by
    change (M v) i = _; exact Matrix.toEuclideanCLM_apply_apply _ _ _
  have hpi : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 8) ↦ fun i : Fin 8 ↦
        coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m y i)
      (ContinuousLinearMap.pi fun i ↦ (p i).comp M) x := by
    rw [hasFDerivAt_pi]; intro i
    fin_cases i
    · refine ((((hasFDerivAt_const Λ x).fun_sub h0_712).fun_sub
        ((hp 0).const_mul μ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [coinfField_apply_zero])).congr_fderiv ?_
      ext v; rw [hm]; simp [p, coinfJacobian_def, Fin.sum_univ_eight]; ring
    · refine (((h0_71.fun_sub h12).fun_sub
        ((hp 1).const_mul (μ_z + δ_z + μ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [coinfField_apply_one, mul_assoc])).congr_fderiv ?_
      ext v; rw [hm]; simp [p, coinfJacobian_def, Fin.sum_univ_eight]; ring
    · refine (((h20.fun_sub h71_2).fun_sub
        ((hp 2).const_mul (σ₁ + μ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [coinfField_apply_two, mul_assoc])).congr_fderiv ?_
      ext v; rw [hm]; simp [p, coinfJacobian_def, Fin.sum_univ_eight]; ring
    · refine ((((h71_2.fun_add h21).fun_sub ((hp 3).const_mul (ε * δ_z))).fun_sub
        ((hp 3).const_mul (σ₂ + μ_hz + μ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          simp [coinfField_apply_three, mul_assoc])).congr_fderiv ?_
      ext v; rw [hm]; simp [p, coinfJacobian_def, Fin.sum_univ_eight]; ring
    · refine (((((hp 2).const_mul σ₁).fun_add ((hp 3).const_mul σ₂)).fun_sub
        ((hp 4).const_mul (μ_h + μ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [coinfField_apply_four])).congr_fderiv ?_
      ext v; rw [hm]; simp [p, coinfJacobian_def, Fin.sum_univ_eight]; ring
    · refine (((((hp 1).const_mul δ_z).fun_add ((hp 3).const_mul (ε * δ_z))).fun_sub
        ((hp 5).const_mul μ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [coinfField_apply_five, mul_assoc])).congr_fderiv ?_
      ext v; rw [hm]; simp [p, coinfJacobian_def, Fin.sum_univ_eight]; ring
    · refine ((((hasFDerivAt_const Λ_m x).fun_sub hmos).fun_sub
        ((hp 6).const_mul μ_m)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [coinfField_apply_six])).congr_fderiv ?_
      ext v; rw [hm]; simp [p, coinfJacobian_def, Fin.sum_univ_eight]; ring
    · refine ((hmos.fun_sub ((hp 7).const_mul μ_m)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [coinfField_apply_seven])).congr_fderiv ?_
      ext v; rw [hm]; simp [p, coinfJacobian_def, Fin.sum_univ_eight]; ring
  exact (e.symm.hasFDerivAt.comp x hpi).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by ext i; simp [e, p, M, ContinuousLinearMap.comp_apply])

private lemma continuous_coinfJacobian
    (β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m : ℝ) :
    Continuous (coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m) := by
  have hp : ∀ k : Fin 8, Continuous (fun x : EuclideanSpace ℝ (Fin 8) ↦ x k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  have h6 := hp 6; have h7 := hp 7
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [coinfJacobian_def, Matrix.of_apply] <;> fun_prop

private lemma exists_lipschitzOnWith_coinfField
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin 8))} (hs_conv : Convex ℝ s) (hs_comp : IsCompact s) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m) s := by
  have hcont : Continuous (fun x ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m x)‖) :=
    continuous_norm.comp (Matrix.continuous_toEuclideanCLM.comp
      (continuous_coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m))
  obtain ⟨C, hC⟩ := hs_comp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
  simp only [dist_eq_norm]
  exact hs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hasFDerivAt_coinfField
      Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m z).hasFDerivWithinAt)
    (fun z hz ↦ (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_left C 0)))
    (by assumption) (by assumption)

private lemma locallyLipschitzOn_coinfField
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ) :
    LocallyLipschitzOn univ
      (coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m) := by
  refine LocallyLipschitz.locallyLipschitzOn fun x ↦ ?_
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_coinfField
    Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
    (convex_closedBall x 1) (isCompact_closedBall x 1)
  exact ⟨K, closedBall x 1, closedBall_mem_nhds x one_pos, hK⟩

private lemma localSol_mem_coinfOmega
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hβ_h : 0 ≤ β_h)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hμ_h : 0 ≤ μ_h) (hμ_hz : 0 ≤ μ_hz) (hδ_z : 0 ≤ δ_z) (hω₁ : 0 ≤ ω₁)
    (hω₂ : 0 ≤ ω₂) (hε : 0 ≤ ε) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hx : ODE.IsLocalForwardODESol
      (coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m) univ (x 0) T x)
    (hx0 : x 0 ∈ coinfOmega Λ μ Λ_m μ_m) :
    ∀ t ∈ Icc 0 T, x t ∈ coinfOmega Λ μ Λ_m μ_m := by
  let f := coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hx.continuousOn).isBounded.exists_norm_le
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hlu : -M ≤ M := by linarith
  have hbox_comp : IsCompact (ODE.boxCube (Fin 8) (-M) M) := by
    refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 8) (-M) M)
      (isBounded_iff_forall_norm_le.mpr ⟨3 * M, fun y hy ↦ ?_⟩)
    rw [← sq_le_sq₀ (norm_nonneg y) (by positivity), EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin 8, y i ^ 2 ≤ ∑ _i : Fin 8, M ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr (by rw [abs_le, abs_of_pos hM_pos]; exact hy i)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    norm_num at hsum; nlinarith [sq_nonneg M]
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_coinfField
    Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
    (ODE.convex_boxCube (Fin 8) (-M) M) hbox_comp
  let g : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8) := fun y ↦ f (ODE.clampCube hlu y)
  have hg_lip : ∀ y z, ‖g y - g z‖ ≤ (L : ℝ) * ‖y - z‖ := fun y z ↦ by
    have h1 := hL.dist_le_mul _ (ODE.clampCube_mem_boxCube hlu y)
      _ (ODE.clampCube_mem_boxCube hlu z)
    have h2 := (ODE.lipschitzWith_one_clampCube (ι := Fin 8) hlu).dist_le_mul y z
    simp only [dist_eq_norm, NNReal.coe_one, one_mul] at h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
  have hx_in_box : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 8) (-M) M := fun t ht i ↦
    abs_le.mp ((PiLp.norm_apply_le (x t) i).trans
      ((hR (x t) ⟨t, ht, rfl⟩).trans ((le_max_left R 0).trans (by linarith : max R 0 ≤ M))))
  have hx_deriv_g : ∀ t ∈ Ioo 0 T, HasDerivAt x (g (x t)) t := fun t ht ↦ by
    have heq : g (x t) = f (x t) := by
      dsimp [g]; rw [ODE.clampCube_eq_self hlu (hx_in_box t (Ioo_subset_Icc_self ht))]
    rw [heq]; exact hx.hasDerivAt ht
  have hg_inward : ∀ y ∈ ODE.nonnegOrthant (Fin 8), ∀ i, y i = 0 → 0 ≤ g y i := by
    intro y hy i hyi
    let z := ODE.clampCube hlu y
    have hz_nn : ∀ j : Fin 8, 0 ≤ z j := fun j ↦ by
      change 0 ≤ ODE.clampCube hlu y j; rw [ODE.clampCube_apply]
      by_cases hjM : y j ≤ M
      · rw [Set.projIcc_of_mem hlu ⟨by linarith [hy j], hjM⟩]; exact hy j
      · push Not at hjM; rw [Set.projIcc_of_right_le hlu hjM.le]; exact hM_pos.le
    have hzi : z i = 0 := by
      change ODE.clampCube hlu y i = 0
      rw [ODE.clampCube_apply, hyi, Set.projIcc_of_mem hlu ⟨by linarith, hM_pos.le⟩]
    have hz0 := hz_nn 0; have hz1 := hz_nn 1; have hz2 := hz_nn 2; have hz3 := hz_nn 3
    have hz6 := hz_nn 6; have hz7 := hz_nn 7
    change 0 ≤ f z i
    fin_cases i
    · dsimp [f] at hzi ⊢; rw [coinfField_apply_zero, hzi]; linarith
    · dsimp [f] at hzi ⊢; rw [coinfField_apply_one, hzi]
      simp only [mul_zero, zero_mul, add_zero, sub_zero]; positivity
    · dsimp [f] at hzi ⊢; rw [coinfField_apply_two, hzi]; simp
    · dsimp [f] at hzi ⊢; rw [coinfField_apply_three, hzi]
      simp only [mul_zero, sub_zero]; positivity
    · dsimp [f] at hzi ⊢; rw [coinfField_apply_four, hzi]
      simp only [mul_zero, sub_zero]; positivity
    · dsimp [f] at hzi ⊢; rw [coinfField_apply_five, hzi]
      simp only [mul_zero, sub_zero]; positivity
    · dsimp [f] at hzi ⊢; rw [coinfField_apply_six, hzi]; linarith
    · dsimp [f] at hzi ⊢; rw [coinfField_apply_seven, hzi]
      simp only [mul_zero, sub_zero]; positivity
  rw [mem_coinfOmega_iff] at hx0
  have hnn_all : ∀ t ∈ Icc 0 T, ∀ i : Fin 8, 0 ≤ x t i := fun t ht ↦
    ODE.mem_nonnegOrthant_of_inward (v := fun _ ↦ g) hx.continuousOn hx_deriv_g hx0.1
      (fun _ _ ↦ hg_lip) (fun _ _ ↦ hg_inward) t ht
  have hcoord_d (i : Fin 8) : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ x u i) (f (x s) i) (Ici s) s := fun s hs ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs)
  have hcoord_c (i : Fin 8) : ContinuousOn (fun u ↦ x u i) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx.continuousOn
  intro t ht
  rw [mem_coinfOmega_iff]
  refine ⟨hnn_all t ht, ?_, ?_⟩
  · let Wh : ℝ → ℝ := fun u ↦ x u 0 + x u 1 + x u 2 + x u 3 + x u 4 + x u 5 - Λ / μ
    have hWh_c : ContinuousOn Wh (Icc 0 t) :=
      (((((((hcoord_c 0).add (hcoord_c 1)).add (hcoord_c 2)).add (hcoord_c 3)).add
        (hcoord_c 4)).add (hcoord_c 5)).sub continuousOn_const).mono (Icc_subset_Icc_right ht.2)
    have hWh_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt Wh
        (f (x s) 0 + f (x s) 1 + f (x s) 2 + f (x s) 3 + f (x s) 4 + f (x s) 5) (Ici s) s :=
      fun s hs ↦ by
        have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
        simpa [Wh] using ((((((hcoord_d 0 s hsT).add (hcoord_d 1 s hsT)).add
          (hcoord_d 2 s hsT)).add (hcoord_d 3 s hsT)).add (hcoord_d 4 s hsT)).add
          (hcoord_d 5 s hsT)).sub_const (Λ / μ)
    have hWh_le : ∀ s ∈ Ico 0 t,
        f (x s) 0 + f (x s) 1 + f (x s) 2 + f (x s) 3 + f (x s) 4 + f (x s) 5 ≤ -μ * Wh s :=
      fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
        have hid : f (x s) 0 + f (x s) 1 + f (x s) 2 + f (x s) 3 + f (x s) 4 + f (x s) 5 =
            -μ * Wh s - μ_z * x s 1 - μ_hz * x s 3 - μ_h * x s 4 := by
          simp only [f, Wh, coinfField_apply_zero, coinfField_apply_one, coinfField_apply_two,
            coinfField_apply_three, coinfField_apply_four, coinfField_apply_five]
          field_simp [hμ.ne']; ring
        linarith [mul_nonneg hμ_z (hnn_all s hsT 1), mul_nonneg hμ_hz (hnn_all s hsT 3),
          mul_nonneg hμ_h (hnn_all s hsT 4)]
    have hb := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hWh_c hWh_d hWh_le ⟨ht.1, le_rfl⟩
    have h0 : Wh 0 * Real.exp (-(μ * (t - 0))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by dsimp [Wh]; linarith [hx0.2.1]) (Real.exp_nonneg _)
    dsimp [Wh] at hb; linarith
  · let Wm : ℝ → ℝ := fun u ↦ x u 6 + x u 7 - Λ_m / μ_m
    have hWm_c : ContinuousOn Wm (Icc 0 t) :=
      (((hcoord_c 6).add (hcoord_c 7)).sub continuousOn_const).mono (Icc_subset_Icc_right ht.2)
    have hWm_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt Wm (f (x s) 6 + f (x s) 7) (Ici s) s :=
      fun s hs ↦ by
        have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
        simpa [Wm] using ((hcoord_d 6 s hsT).add (hcoord_d 7 s hsT)).sub_const (Λ_m / μ_m)
    have hWm_le : ∀ s ∈ Ico 0 t, f (x s) 6 + f (x s) 7 ≤ -μ_m * Wm s := fun s _ ↦ by
      have hid : f (x s) 6 + f (x s) 7 = -μ_m * Wm s := by
        simp only [f, Wm, coinfField_apply_six, coinfField_apply_seven]
        field_simp [hμ_m.ne']; ring
      linarith
    have hb := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hWm_c hWm_d hWm_le ⟨ht.1, le_rfl⟩
    have h0 : Wm 0 * Real.exp (-(μ_m * (t - 0))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by dsimp [Wm]; linarith [hx0.2.2]) (Real.exp_nonneg _)
    dsimp [Wm] at hb; linarith

/-- Positive invariance of the biological region `coinfOmega Λ μ Λ_m μ_m` under the uncontrolled
co-infection flow `coinfField`. -/
theorem isPositivelyInvariant_coinfOmega
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hβ_h : 0 ≤ β_h)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hμ_h : 0 ≤ μ_h) (hμ_hz : 0 ≤ μ_hz) (hδ_z : 0 ≤ δ_z) (hω₁ : 0 ≤ ω₁)
    (hω₂ : 0 ≤ ω₂) (hε : 0 ≤ ε) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    ODE.IsPositivelyInvariant
      (coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m)
      (coinfOmega Λ μ Λ_m μ_m) :=
  fun _ hx hx0 t ht ↦ localSol_mem_coinfOmega hΛ hβ_m hβ_z hβ_h hσ₁ hσ₂ hμ hμ_z hμ_h hμ_hz hδ_z
    hω₁ hω₂ hε hΛ_m hα_m hμ_m (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

/-- Global forward existence, uniqueness, and forward invariance on `[0, ∞)` for the uncontrolled
HIV/ZIKV co-infection ODE system from any initial state `x₀ ∈ coinfOmega Λ μ Λ_m μ_m`. -/
theorem existsUnique_coinf_global_sol
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hβ_h : 0 ≤ β_h)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hμ_h : 0 ≤ μ_h) (hμ_hz : 0 ≤ μ_hz) (hδ_z : 0 ≤ δ_z) (hω₁ : 0 ≤ ω₁)
    (hω₂ : 0 ≤ ω₂) (hε : 0 ≤ ε) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hx₀ : x₀ ∈ coinfOmega Λ μ Λ_m μ_m) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
      ODE.IsGlobalForwardODESol
        (coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m) univ x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ coinfOmega Λ μ Λ_m μ_m) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 8),
        ODE.IsGlobalForwardODESol
          (coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m) univ x₀ y →
        EqOn y x (Ici 0) :=
  ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_coinfField
      Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m)
    (isCompact_coinfOmega Λ μ Λ_m μ_m) (subset_univ _) hx₀ fun _ _ _ hy ↦
      localSol_mem_coinfOmega hΛ hβ_m hβ_z hβ_h hσ₁ hσ₂ hμ hμ_z hμ_h hμ_hz hδ_z
        hω₁ hω₂ hε hΛ_m hα_m hμ_m (hy.apply_zero.symm ▸ hy) (hy.apply_zero.symm ▸ hx₀)

/-! ### 2. Next-Generation Matrix Inverse, Eigenvalues, and Spectral Radius `coinfR0` -/

private lemma coinfVMatrix_eq_diagonal (σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m : ℝ) :
    coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m =
      Matrix.diagonal ![μ_z + δ_z + μ, σ₁ + μ, ε * δ_z + (σ₂ + μ_hz + μ), μ_h + μ, μ_m] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coinfVMatrix_def]

/-- Determinant of the five-by-five co-infection next-generation transition matrix
`coinfVMatrix` (`Template3.tex:738-745`). -/
theorem det_coinfVMatrix (σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m : ℝ) :
    (coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m).det =
      (μ_z + δ_z + μ) * (σ₁ + μ) * (ε * δ_z + (σ₂ + μ_hz + μ)) * (μ_h + μ) * μ_m := by
  rw [coinfVMatrix_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_five]; dsimp

/-- The co-infection transition matrix `coinfVMatrix` has nonzero determinant whenever all five
diagonal transition rates are nonzero. -/
theorem det_coinfVMatrix_ne_zero {σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m : ℝ}
    (hκ₁ : μ_z + δ_z + μ ≠ 0) (hκ₂ : σ₁ + μ ≠ 0)
    (hκ₃ : ε * δ_z + (σ₂ + μ_hz + μ) ≠ 0) (hκ₄ : μ_h + μ ≠ 0) (hμ_m : μ_m ≠ 0) :
    (coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m).det ≠ 0 := by
  rw [det_coinfVMatrix]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hκ₁ hκ₂) hκ₃) hκ₄) hμ_m

/-- Explicit inverse of the diagonal five-by-five transition matrix `coinfVMatrix`. -/
theorem coinfVMatrix_inv {σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m : ℝ}
    (hκ₁ : μ_z + δ_z + μ ≠ 0) (hκ₂ : σ₁ + μ ≠ 0)
    (hκ₃ : ε * δ_z + (σ₂ + μ_hz + μ) ≠ 0) (hκ₄ : μ_h + μ ≠ 0) (hμ_m : μ_m ≠ 0) :
    (coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m)⁻¹ =
      Matrix.of ![
        ![(μ_z + δ_z + μ)⁻¹, 0, 0, 0, 0],
        ![0, (σ₁ + μ)⁻¹, 0, 0, 0],
        ![0, 0, (ε * δ_z + (σ₂ + μ_hz + μ))⁻¹, 0, 0],
        ![0, 0, 0, (μ_h + μ)⁻¹, 0],
        ![0, 0, 0, 0, μ_m⁻¹]] := by
  have hdiag :
      Matrix.of ![
        ![(μ_z + δ_z + μ)⁻¹, 0, 0, 0, 0], ![0, (σ₁ + μ)⁻¹, 0, 0, 0],
        ![0, 0, (ε * δ_z + (σ₂ + μ_hz + μ))⁻¹, 0, 0], ![0, 0, 0, (μ_h + μ)⁻¹, 0],
        ![0, 0, 0, 0, μ_m⁻¹]] =
      Matrix.diagonal
        ![(μ_z + δ_z + μ)⁻¹, (σ₁ + μ)⁻¹, (ε * δ_z + (σ₂ + μ_hz + μ))⁻¹, (μ_h + μ)⁻¹, μ_m⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine Matrix.inv_eq_right_inv ?_
  rw [coinfVMatrix_eq_diagonal, hdiag, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hκ₁, hκ₂, hκ₃, hκ₄, hμ_m]

/-- Explicit next-generation matrix product `F * V⁻¹` for the HIV/ZIKV co-infection model
(`Template3.tex:750-759`). -/
theorem coinfFMatrix_mul_inv_coinfVMatrix
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε Λ_m α_m μ_m : ℝ}
    (hκ₁ : μ_z + δ_z + μ ≠ 0) (hκ₂ : σ₁ + μ ≠ 0)
    (hκ₃ : ε * δ_z + (σ₂ + μ_hz + μ) ≠ 0) (hκ₄ : μ_h + μ ≠ 0) (hμ_m : μ_m ≠ 0) :
    coinfFMatrix Λ β_m β_z β_h μ Λ_m α_m μ_m *
        (coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m)⁻¹ =
      Matrix.of ![
        ![β_z * (Λ / μ) / (μ_z + δ_z + μ), 0, 0, 0, β_m * (Λ / μ) / μ_m],
        ![0, β_h * (Λ / μ) / (σ₁ + μ), 0, 0, 0],
        ![0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0],
        ![α_m * (Λ_m / μ_m) / (μ_z + δ_z + μ), 0,
          α_m * (Λ_m / μ_m) / (ε * δ_z + (σ₂ + μ_hz + μ)), 0, 0]] := by
  rw [coinfVMatrix_inv hκ₁ hκ₂ hκ₃ hκ₄ hμ_m, coinfFMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, div_eq_mul_inv]

private lemma perm_fin5_eq_one_or_swap {σ : Equiv.Perm (Fin 5)}
    (h1 : σ 1 = 1) (h2 : σ 2 = 2) (h3 : σ 3 = 3) :
    σ = 1 ∨ σ = Equiv.swap 0 4 := by
  have hne : ∀ {a b : Fin 5}, a ≠ b → σ a ≠ σ b := fun h he ↦ h (σ.injective he)
  have h0 : σ 0 = 0 ∨ σ 0 = 4 := by
    obtain ⟨a, ha⟩ : ∃ a, σ 0 = a := ⟨σ 0, rfl⟩
    fin_cases a
    · exact Or.inl ha
    · exact absurd (ha.trans h1.symm) (hne (by decide))
    · exact absurd (ha.trans h2.symm) (hne (by decide))
    · exact absurd (ha.trans h3.symm) (hne (by decide))
    · exact Or.inr ha
  obtain ⟨b, hb⟩ : ∃ b, σ 4 = b := ⟨σ 4, rfl⟩
  rcases h0 with h0 | h0 <;> fin_cases b
  · exact absurd (hb.trans h0.symm) (hne (by decide))
  · exact absurd (hb.trans h1.symm) (hne (by decide))
  · exact absurd (hb.trans h2.symm) (hne (by decide))
  · exact absurd (hb.trans h3.symm) (hne (by decide))
  · exact Or.inl (Equiv.ext fun i ↦ by
      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact hb)
  · exact Or.inr (Equiv.ext fun i ↦ by
      fin_cases i <;> first | exact h0.trans (by decide) | exact h1.trans (by decide) |
        exact h2.trans (by decide) | exact h3.trans (by decide) | exact hb.trans (by decide))
  · exact absurd (hb.trans h1.symm) (hne (by decide))
  · exact absurd (hb.trans h2.symm) (hne (by decide))
  · exact absurd (hb.trans h3.symm) (hne (by decide))
  · exact absurd (hb.trans h0.symm) (hne (by decide))

/-- Factored characteristic polynomial of the complexified co-infection next-generation matrix
`(F * V⁻¹).map Complex.ofReal` (`Template3.tex:761-769`). -/
theorem charpoly_coinfNextGen
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hκ₂ : σ₁ + μ ≠ 0) (hκ₃ : ε * δ_z + (σ₂ + μ_hz + μ) ≠ 0) (hκ₄ : μ_h + μ ≠ 0) :
    ((coinfFMatrix Λ β_m β_z β_h μ Λ_m α_m μ_m *
      (coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m)⁻¹).map Complex.ofReal).charpoly =
      X ^ 2 * (X - C (hivRh Λ β_h σ₁ μ : ℂ)) *
        (X - C ((zikvRz1 Λ β_z μ μ_z δ_z +
          zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℂ)) *
        (X - C ((zikvRz1 Λ β_z μ μ_z δ_z -
          zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℂ)) := by
  have hκ₁ : μ_z + δ_z + μ ≠ 0 := by linarith
  let K : Matrix (Fin 5) (Fin 5) ℂ :=
    (coinfFMatrix Λ β_m β_z β_h μ Λ_m α_m μ_m *
      (coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m)⁻¹).map Complex.ofReal
  let A : Matrix (Fin 5) (Fin 5) ℂ[X] := K.charmatrix
  change A.det = _
  have hK : K = Matrix.of ![
      ![((β_z * (Λ / μ) / (μ_z + δ_z + μ) : ℝ) : ℂ), 0, 0, 0,
        ((β_m * (Λ / μ) / μ_m : ℝ) : ℂ)],
      ![0, ((hivRh Λ β_h σ₁ μ : ℝ) : ℂ), 0, 0, 0],
      ![0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0],
      ![((α_m * (Λ_m / μ_m) / (μ_z + δ_z + μ) : ℝ) : ℂ), 0,
        ((α_m * (Λ_m / μ_m) / (ε * δ_z + (σ₂ + μ_hz + μ)) : ℝ) : ℂ), 0, 0]] := by
    dsimp [K]; rw [coinfFMatrix_mul_inv_coinfVMatrix hκ₁ hκ₂ hκ₃ hκ₄ hμ_m.ne']
    ext i j; fin_cases i <;> fin_cases j <;> simp [hivRh_def]; ring
  have hrow1 : ∀ j : Fin 5, j ≠ 1 → A 1 j = 0 := fun j hj ↦ by fin_cases j <;> simp_all [A]
  have hrow2 : ∀ j : Fin 5, j ≠ 2 → A 2 j = 0 := fun j hj ↦ by fin_cases j <;> simp_all [A]
  have hrow3 : ∀ j : Fin 5, j ≠ 3 → A 3 j = 0 := fun j hj ↦ by fin_cases j <;> simp_all [A]
  let f : Equiv.Perm (Fin 5) → ℂ[X] := fun σ ↦ Equiv.Perm.sign σ • ∏ i : Fin 5, A (σ i) i
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 5))),
      σ ∉ ({1, Equiv.swap (0 : Fin 5) 4} : Finset (Equiv.Perm (Fin 5))) → f σ = 0 := by
    intro σ _ hσ
    dsimp [f]
    have hprod0 : ∏ i : Fin 5, A (σ i) i = 0 := by
      by_contra hnz
      have hrow_fix : ∀ k : Fin 5, (∀ j ≠ k, A k j = 0) → σ k = k := fun k hk ↦ by
        by_contra h
        have h' : σ.symm k ≠ k := fun hs ↦ h (by calc σ k = σ (σ.symm k) := by rw [hs]
          _ = k := σ.apply_symm_apply k)
        exact hnz (Finset.prod_eq_zero (Finset.mem_univ (σ.symm k))
          (by rw [Equiv.apply_symm_apply]; exact hk (σ.symm k) h'))
      rcases perm_fin5_eq_one_or_swap
        (hrow_fix 1 hrow1) (hrow_fix 2 hrow2) (hrow_fix 3 hrow3) with rfl | rfl <;> simp at hσ
    rw [hprod0, smul_zero]
  have hdet : A.det = f 1 + f (Equiv.swap 0 4) := by
    rw [Matrix.det_apply]
    change ∑ σ, f σ = f 1 + f (Equiv.swap 0 4)
    rw [← Finset.sum_subset (Finset.subset_univ ({1, Equiv.swap (0 : Fin 5) 4})) hzero,
      Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 5)) ≠ Equiv.swap 0 4)]
  rw [hdet]
  let r₁ := zikvRz1 Λ β_z μ μ_z δ_z
  let r₂b := zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m
  let r₂ := zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  have hr₂_sq : r₂ ^ 2 = r₁ ^ 2 + r₂b := by
    dsimp [r₂, r₁, r₂b]; rw [zikvRz2_def]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (by rw [zikvRz2Bar_def]; positivity))
  have h2r₁ : (β_z * (Λ / μ) / (μ_z + δ_z + μ) : ℝ) = 2 * r₁ := by
    dsimp [r₁]; rw [zikvRz1_def]; field_simp [hμ.ne', hκ₁]
  have hprod_off :
      (β_m * (Λ / μ) / μ_m : ℝ) * (α_m * (Λ_m / μ_m) / (μ_z + δ_z + μ)) = r₂b := by
    dsimp [r₂b]; rw [zikvRz2Bar_def]; field_simp [hμ.ne', hμ_m.ne', hκ₁]
  have hA00 : A 0 0 = X - C ((2 * r₁ : ℝ) : ℂ) := by simp [A, hK, h2r₁]
  have hA11 : A 1 1 = X - C (hivRh Λ β_h σ₁ μ : ℂ) := by simp [A, hK]
  have hA22 : A 2 2 = X := by simp [A, hK]
  have hA33 : A 3 3 = X := by simp [A, hK]
  have hA44 : A 4 4 = X := by simp [A, hK]
  have hA40 : A 4 0 = -C ((α_m * (Λ_m / μ_m) / (μ_z + δ_z + μ) : ℝ) : ℂ) := by simp [A, hK]
  have hA04 : A 0 4 = -C ((β_m * (Λ / μ) / μ_m : ℝ) : ℂ) := by simp [A, hK]
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 5) 4) = -1 :=
    Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 4)
  have hf1 : f 1 = (X - C ((2 * r₁ : ℝ) : ℂ)) * (X - C (hivRh Λ β_h σ₁ μ : ℂ)) * X ^ 3 := by
    dsimp [f]; rw [Equiv.Perm.sign_one, one_smul, Fin.prod_univ_five]
    simp only [hA00, hA11, hA22, hA33, hA44]; ring
  have hf2 : f (Equiv.swap 0 4) = -C (r₂b : ℂ) * (X - C (hivRh Λ β_h σ₁ μ : ℂ)) * X ^ 2 := by
    dsimp [f]
    rw [Units.smul_def, hsign, Units.val_neg, Units.val_one, neg_smul, one_smul,
      Fin.prod_univ_five, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 5) 4 1 = 1 by decide,
      show Equiv.swap (0 : Fin 5) 4 2 = 2 by decide,
      show Equiv.swap (0 : Fin 5) 4 3 = 3 by decide,
      hA40, hA11, hA22, hA33, hA04]
    have hCmul : -C ((α_m * (Λ_m / μ_m) / (μ_z + δ_z + μ) : ℝ) : ℂ) *
        -C ((β_m * (Λ / μ) / μ_m : ℝ) : ℂ) = C (r₂b : ℂ) := by
      rw [neg_mul_neg, ← map_mul]; congr 1; exact_mod_cast (mul_comm _ _).trans hprod_off
    linear_combination (-(X - C (hivRh Λ β_h σ₁ μ : ℂ)) * X ^ 2) * hCmul
  rw [hf1, hf2]
  have hr₂C : C ((r₂ : ℝ) : ℂ) ^ 2 = C ((r₁ : ℝ) : ℂ) ^ 2 + C (r₂b : ℂ) := by
    have h : ((r₂ : ℝ) : ℂ) ^ 2 = ((r₁ : ℝ) : ℂ) ^ 2 + (r₂b : ℂ) := by exact_mod_cast hr₂_sq
    rw [← map_pow, ← map_pow, ← map_add, h]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    map_add, map_sub, map_mul, map_ofNat]
  linear_combination (X ^ 2 * (X - C (hivRh Λ β_h σ₁ μ : ℂ))) * hr₂C

/-- Complex spectrum `{0, R_h, R_{z_1} + R_{z_2}, R_{z_1} - R_{z_2}}` of the co-infection
next-generation operator `F * V⁻¹`. -/
theorem spectrum_coinfNextGen
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hκ₂ : σ₁ + μ ≠ 0) (hκ₃ : ε * δ_z + (σ₂ + μ_hz + μ) ≠ 0) (hκ₄ : μ_h + μ ≠ 0) :
    spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((coinfFMatrix Λ β_m β_z β_h μ Λ_m α_m μ_m *
        (coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m)⁻¹).map Complex.ofReal)) =
      {0, (hivRh Λ β_h σ₁ μ : ℂ),
        ((zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℂ),
        ((zikvRz1 Λ β_z μ μ_z δ_z - zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℂ)} := by
  let K : Matrix (Fin 5) (Fin 5) ℂ :=
    (coinfFMatrix Λ β_m β_z β_h μ Λ_m α_m μ_m *
      (coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m)⁻¹).map Complex.ofReal
  change spectrum ℂ ((Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℂ)).toAlgEquiv K) = _
  rw [AlgEquiv.spectrum_eq]
  ext z
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet_eq : (algebraMap ℂ (Matrix (Fin 5) (Fin 5) ℂ) z - K).det = K.charpoly.eval z := by
    change _ = (evalRingHom z) K.charmatrix.det
    rw [RingHom.map_det]
    congr 1; ext i j
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h]
  rw [hdet_eq, charpoly_coinfNextGen hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m hκ₂ hκ₃ hκ₄]
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, mul_eq_zero, pow_eq_zero_iff,
    OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, sub_eq_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

/-- The spectral radius of the co-infection next-generation matrix `F * V⁻¹` over `ℂ` equals
`ENNReal.ofReal (coinfR0 ...)`. -/
theorem spectralRadius_coinfNextGen
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hβ_h : 0 ≤ β_h)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hμ_h : 0 ≤ μ_h) (hμ_hz : 0 ≤ μ_hz) (hδ_z : 0 ≤ δ_z) (hε : 0 ≤ ε)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    spectralRadius ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((coinfFMatrix Λ β_m β_z β_h μ Λ_m α_m μ_m *
        (coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m)⁻¹).map Complex.ofReal)) =
      ENNReal.ofReal (coinfR0 Λ β_m β_z β_h σ₁ μ μ_z δ_z Λ_m α_m μ_m) := by
  have hκ₂ : σ₁ + μ ≠ 0 := by linarith
  have hκ₃ : ε * δ_z + (σ₂ + μ_hz + μ) ≠ 0 := by positivity
  have hκ₄ : μ_h + μ ≠ 0 := by linarith
  rw [spectralRadius_eq_of_unital,
    spectrum_coinfNextGen hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m hκ₂ hκ₃ hκ₄,
    iSup_insert, iSup_insert, iSup_insert, iSup_singleton]
  let r_h := hivRh Λ β_h σ₁ μ
  let r₁ := zikvRz1 Λ β_z μ μ_z δ_z
  let r₂ := zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  have hrh_nn : 0 ≤ r_h := by
    dsimp [r_h]; rw [hivRh_def]
    exact mul_nonneg (div_nonneg hβ_h (by linarith)) (div_nonneg hΛ hμ.le)
  have hr₁_nn : 0 ≤ r₁ := by
    dsimp [r₁]; rw [zikvRz1_def]; exact div_nonneg (mul_nonneg hβ_z hΛ) (by positivity)
  have hr₂b_nn : 0 ≤ zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2Bar_def]; positivity
  have hr₁_le_r₂ : r₁ ≤ r₂ := by
    rw [← Real.sqrt_sq hr₁_nn]; dsimp [r₂]; rw [zikvRz2_def]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hr₂b_nn)
  have hnorm (s : ℝ) : (‖(s : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal |s| := by
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  rw [nnNorm_zero, ENNReal.coe_zero, hnorm, hnorm, hnorm,
    abs_of_nonneg hrh_nn, abs_of_nonneg (add_nonneg hr₁_nn (hr₁_nn.trans hr₁_le_r₂)),
    abs_of_nonpos (sub_nonpos.mpr hr₁_le_r₂)]
  have hsub_le : ENNReal.ofReal (-(r₁ - r₂)) ≤ ENNReal.ofReal (r₁ + r₂) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  rw [max_eq_left hsub_le, max_eq_right zero_le, ← ENNReal.ofReal_max,
    coinfR0_def, zikvRz_def]

/-! ### 3. Local Sensitivity Indices (`\label{sec:R0indices}`, Appendix `\label{appendix:A6}`) -/

/-- Derivative of `hivRh` with respect to HIV transmission rate `β_h`. -/
theorem hasDerivAt_hivRh_beta_h (Λ β_h σ₁ μ : ℝ) :
    HasDerivAt (fun b ↦ hivRh Λ b σ₁ μ) (Λ / ((σ₁ + μ) * μ)) β_h := by
  have h := ((hasDerivAt_id' β_h).div_const (σ₁ + μ)).mul_const (Λ / μ)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ hivRh_def ..)).congr_deriv ?_
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Derivative of `hivRh` with respect to human recruitment rate `Λ`. -/
theorem hasDerivAt_hivRh_Lambda (Λ β_h σ₁ μ : ℝ) :
    HasDerivAt (fun l ↦ hivRh l β_h σ₁ μ) (β_h / ((σ₁ + μ) * μ)) Λ := by
  have h := ((hasDerivAt_id' Λ).div_const μ).const_mul (β_h / (σ₁ + μ))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun l ↦ hivRh_def ..)).congr_deriv ?_
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Derivative of `hivRh` with respect to natural human death rate `μ`. -/
theorem hasDerivAt_hivRh_mu (Λ β_h σ₁ : ℝ) {μ : ℝ} (hσμ : σ₁ + μ ≠ 0) (hμ : μ ≠ 0) :
    HasDerivAt (fun m ↦ hivRh Λ β_h σ₁ m)
      (-(β_h * Λ * (σ₁ + 2 * μ)) / ((σ₁ + μ) * μ) ^ 2) μ := by
  have hden : HasDerivAt (fun m : ℝ ↦ (σ₁ + m) * m) _ μ :=
    ((hasDerivAt_const μ σ₁).fun_add (hasDerivAt_id' μ)).fun_mul (hasDerivAt_id' μ)
  have hq := (hasDerivAt_const μ (β_h * Λ)).fun_div hden (mul_ne_zero hσμ hμ)
  refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun m ↦ ?_)).congr_deriv (by ring)
  rw [hivRh_def]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Derivative of `hivRh` with respect to HIV progression rate `σ₁`. -/
theorem hasDerivAt_hivRh_sigma1 (Λ β_h : ℝ) {σ₁ μ : ℝ} (hσμ : σ₁ + μ ≠ 0) :
    HasDerivAt (fun s ↦ hivRh Λ β_h s μ) (-(β_h * (Λ / μ)) / (σ₁ + μ) ^ 2) σ₁ := by
  have hden : HasDerivAt (fun s : ℝ ↦ s + μ) 1 σ₁ := by
    simpa using (hasDerivAt_id' σ₁).fun_add (hasDerivAt_const σ₁ μ)
  have hq := (hasDerivAt_const σ₁ (β_h * (Λ / μ))).fun_div hden hσμ
  refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv (by ring)
  rw [hivRh_def]; ring

/-- Normalized sensitivity index of `hivRh` with respect to `β_h` equals `1`. -/
theorem sensitivityIndex_hivRh_beta_h {Λ β_h σ₁ μ : ℝ}
    (hΛ : Λ ≠ 0) (hβ : β_h ≠ 0) (hσμ : σ₁ + μ ≠ 0) (hμ : μ ≠ 0) :
    sensitivityIndex (fun b ↦ hivRh Λ b σ₁ μ) β_h = 1 := by
  rw [sensitivityIndex_def, (hasDerivAt_hivRh_beta_h Λ β_h σ₁ μ).deriv, hivRh_def]
  field_simp [hΛ, hβ, hσμ, hμ]

/-- Normalized sensitivity index of `hivRh` with respect to `Λ` equals `1`. -/
theorem sensitivityIndex_hivRh_Lambda {Λ β_h σ₁ μ : ℝ}
    (hΛ : Λ ≠ 0) (hβ : β_h ≠ 0) (hσμ : σ₁ + μ ≠ 0) (hμ : μ ≠ 0) :
    sensitivityIndex (fun l ↦ hivRh l β_h σ₁ μ) Λ = 1 := by
  rw [sensitivityIndex_def, (hasDerivAt_hivRh_Lambda Λ β_h σ₁ μ).deriv, hivRh_def]
  field_simp [hΛ, hβ, hσμ, hμ]

/-- Normalized sensitivity index of `hivRh` with respect to `μ` equals
`-(σ₁ + 2 * μ) / (σ₁ + μ)`. -/
theorem sensitivityIndex_hivRh_mu {Λ β_h σ₁ μ : ℝ}
    (hΛ : Λ ≠ 0) (hβ : β_h ≠ 0) (hσμ : σ₁ + μ ≠ 0) (hμ : μ ≠ 0) :
    sensitivityIndex (fun m ↦ hivRh Λ β_h σ₁ m) μ = -(σ₁ + 2 * μ) / (σ₁ + μ) := by
  rw [sensitivityIndex_def, (hasDerivAt_hivRh_mu Λ β_h σ₁ hσμ hμ).deriv, hivRh_def]
  field_simp [hΛ, hβ, hσμ, hμ]

/-- Normalized sensitivity index of `hivRh` with respect to `σ₁` equals
`-σ₁ / (σ₁ + μ)`. -/
theorem sensitivityIndex_hivRh_sigma1 {Λ β_h σ₁ μ : ℝ}
    (hΛ : Λ ≠ 0) (hβ : β_h ≠ 0) (hσμ : σ₁ + μ ≠ 0) (hμ : μ ≠ 0) :
    sensitivityIndex (fun s ↦ hivRh Λ β_h s μ) σ₁ = -σ₁ / (σ₁ + μ) := by
  rw [sensitivityIndex_def, (hasDerivAt_hivRh_sigma1 Λ β_h hσμ).deriv, hivRh_def]
  field_simp [hΛ, hβ, hσμ, hμ]

private lemma hasDerivAt_zikvRz_of {f₁ f₂b : ℝ → ℝ} {p d₁ d₂b : ℝ}
    (h₁ : HasDerivAt f₁ d₁ p) (h₂ : HasDerivAt f₂b d₂b p)
    (hr2 : 0 < (f₁ p) ^ 2 + f₂b p) :
    HasDerivAt (fun t ↦ f₁ t + Real.sqrt ((f₁ t) ^ 2 + f₂b t))
      (d₁ + (2 * f₁ p * d₁ + d₂b) / (2 * Real.sqrt ((f₁ p) ^ 2 + f₂b p))) p := by
  have hsq : HasDerivAt (fun t ↦ (f₁ t) ^ 2 + f₂b t) (2 * f₁ p * d₁ + d₂b) p := by
    simpa [pow_one, mul_comm, mul_assoc] using (h₁.fun_pow 2).fun_add h₂
  exact h₁.fun_add (hsq.sqrt hr2.ne')

private lemma hasDerivAt_zikvRz_scale {g : ℝ → ℝ} {a₁ a₂ p dg : ℝ}
    (hg : HasDerivAt g dg p) (hgp : g p ≠ 0) (hr2 : 0 < (a₁ * g p) ^ 2 + a₂ * g p) :
    HasDerivAt (fun t ↦ a₁ * g t + Real.sqrt ((a₁ * g t) ^ 2 + a₂ * g t))
      (dg / g p * (a₁ * g p + Real.sqrt ((a₁ * g p) ^ 2 + a₂ * g p)) ^ 2 /
        (2 * Real.sqrt ((a₁ * g p) ^ 2 + a₂ * g p))) p := by
  set S := Real.sqrt ((a₁ * g p) ^ 2 + a₂ * g p)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hr2
  have hS_sq : S ^ 2 = (a₁ * g p) ^ 2 + a₂ * g p := Real.sq_sqrt hr2.le
  refine (hasDerivAt_zikvRz_of (hg.const_mul a₁) (hg.const_mul a₂) hr2).congr_deriv ?_
  change a₁ * dg + (2 * (a₁ * g p) * (a₁ * dg) + a₂ * dg) / (2 * S) =
    dg / g p * (a₁ * g p + S) ^ 2 / (2 * S)
  field_simp [hgp, hS_pos.ne']
  linear_combination -dg * hS_sq

private lemma hasDerivAt_zikvRz_lin2b {r₁ a p : ℝ} (hr2 : 0 < r₁ ^ 2 + a * p) :
    HasDerivAt (fun t ↦ r₁ + Real.sqrt (r₁ ^ 2 + a * t))
      (a / (2 * Real.sqrt (r₁ ^ 2 + a * p))) p := by
  have h := hasDerivAt_zikvRz_of (hasDerivAt_const p r₁) ((hasDerivAt_id' p).const_mul a) hr2
  refine h.congr_deriv ?_
  simp only [mul_one, zero_add, mul_zero]

private lemma zikv_nonzero_of_rad_pos {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    μ ≠ 0 ∧ μ_z + δ_z + μ ≠ 0 ∧ Λ ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [zikvRz1_def, zikvRz2Bar_def, h] at hr2

private lemma zikvRz_pos_of_rad_pos {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    0 < zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  rw [zikvRz_def, zikvRz2_def]
  have hr₁ : 0 ≤ zikvRz1 Λ β_z μ μ_z δ_z := by
    rw [zikvRz1_def]; exact div_nonneg (mul_nonneg hβ_z hΛ) (by positivity)
  linarith [Real.sqrt_pos.mpr hr2]

private lemma hasDerivAt_zikvRz_of_kappa {a₁ a₂ p : ℝ} {k : ℝ → ℝ}
    (hk : HasDerivAt k 1 p) (hkp : k p ≠ 0) (hr2 : 0 < (a₁ / k p) ^ 2 + a₂ / k p) :
    HasDerivAt (fun t ↦ a₁ / k t + Real.sqrt ((a₁ / k t) ^ 2 + a₂ / k t))
      (-((a₁ / k p + Real.sqrt ((a₁ / k p) ^ 2 + a₂ / k p)) ^ 2) /
        (2 * k p * Real.sqrt ((a₁ / k p) ^ 2 + a₂ / k p))) p := by
  have hinv : HasDerivAt (fun t ↦ (k t)⁻¹) (-(1 : ℝ) / (k p) ^ 2) p :=
    (hk.inv hkp).congr_deriv (by ring)
  refine ((hasDerivAt_zikvRz_scale hinv (inv_ne_zero hkp)
    (by simpa [div_eq_mul_inv] using hr2)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
  set S := Real.sqrt ((a₁ / k p) ^ 2 + a₂ / k p)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hr2
  have hS_eq : Real.sqrt ((a₁ * (k p)⁻¹) ^ 2 + a₂ * (k p)⁻¹) = S := by simp [S, div_eq_mul_inv]
  rw [hS_eq]; field_simp [hkp, hS_pos.ne']

/-- Derivative of `zikvRz` with respect to sexual ZIKV transmission rate `β_z`
(Appendix `\label{appendix:A6}`, `Template3.tex:1454-1459`). -/
theorem hasDerivAt_zikvRz_beta_z {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    HasDerivAt (fun b ↦ zikvRz Λ β_m b μ μ_z δ_z Λ_m α_m μ_m)
      (Λ / (2 * μ * (μ_z + δ_z + μ)) +
        β_z * Λ ^ 2 / (4 * μ ^ 2 * (μ_z + δ_z + μ) ^ 2 *
          zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) β_z := by
  obtain ⟨hμ, hκ, _⟩ := zikv_nonzero_of_rad_pos hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have h₁ : HasDerivAt (fun b ↦ zikvRz1 Λ b μ μ_z δ_z) (Λ / (2 * μ * (μ_z + δ_z + μ))) β_z :=
    (((hasDerivAt_id' β_z).mul_const Λ).div_const (2 * μ * (μ_z + δ_z + μ))).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ zikvRz1_def ..) |>.congr_deriv (by simp)
  have h₂ := hasDerivAt_const β_z (zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m)
  refine ((hasDerivAt_zikvRz_of h₁ h₂ hr2).congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ by rw [zikvRz_def, zikvRz2_def])).congr_deriv ?_
  rw [← zikvRz2_def, zikvRz1_def]; field_simp [hμ, hκ, hr₂_pos.ne']; ring

/-- Normalized sensitivity index of `zikvRz` with respect to `β_z` equals `R_{z_1} / R_{z_2}`
(`\label{sec:R0indices}`, Appendix `\label{appendix:A6}`). -/
theorem sensitivityIndex_zikvRz_beta_z {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    sensitivityIndex (fun b ↦ zikvRz Λ β_m b μ μ_z δ_z Λ_m α_m μ_m) β_z =
      zikvRz1 Λ β_z μ μ_z δ_z / zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  have hRz_pos := zikvRz_pos_of_rad_pos hΛ hβ_z hμ hμ_z hδ_z hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have hκ : μ_z + δ_z + μ ≠ 0 := by linarith
  rw [sensitivityIndex_def, (hasDerivAt_zikvRz_beta_z hr2).deriv]
  rw [zikvRz_def, zikvRz1_def] at hRz_pos ⊢
  field_simp [hμ.ne', hκ, hr₂_pos.ne', hRz_pos.ne']; ring

/-- Derivative of `zikvRz` with respect to human recruitment rate `Λ`. -/
theorem hasDerivAt_zikvRz_Lambda {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    HasDerivAt (fun l ↦ zikvRz l β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
      ((zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) ^ 2 /
        (2 * Λ * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) Λ := by
  obtain ⟨_, _, hΛ⟩ := zikv_nonzero_of_rad_pos hr2
  have h1 (l : ℝ) : β_z / (2 * μ * (μ_z + δ_z + μ)) * l = zikvRz1 l β_z μ μ_z δ_z := by
    rw [zikvRz1_def]; ring
  have h2 (l : ℝ) : β_m * α_m * Λ_m / (μ * μ_m ^ 2 * (μ_z + δ_z + μ)) * l =
      zikvRz2Bar l β_m μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2Bar_def]; ring
  have hr2' : 0 < (β_z / (2 * μ * (μ_z + δ_z + μ)) * Λ) ^ 2 +
      β_m * α_m * Λ_m / (μ * μ_m ^ 2 * (μ_z + δ_z + μ)) * Λ := by
    rwa [h1 Λ, h2 Λ]
  refine ((hasDerivAt_zikvRz_scale (hasDerivAt_id' Λ) hΛ hr2').congr_of_eventuallyEq
    (Eventually.of_forall fun l ↦ by
      dsimp only; rw [zikvRz_def, zikvRz2_def, h1 l, h2 l])).congr_deriv ?_
  rw [h1 Λ, h2 Λ, ← zikvRz2_def, ← zikvRz_def]; ring

/-- Normalized sensitivity index of `zikvRz` with respect to `Λ` equals `R_z / (2 R_{z_2})`. -/
theorem sensitivityIndex_zikvRz_Lambda {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    sensitivityIndex (fun l ↦ zikvRz l β_m β_z μ μ_z δ_z Λ_m α_m μ_m) Λ =
      zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m /
        (2 * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  obtain ⟨_, _, hΛ_nz⟩ := zikv_nonzero_of_rad_pos hr2
  have hRz_pos := zikvRz_pos_of_rad_pos hΛ hβ_z hμ hμ_z hδ_z hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  rw [sensitivityIndex_def, (hasDerivAt_zikvRz_Lambda hr2).deriv]
  field_simp [hΛ_nz, hr₂_pos.ne', hRz_pos.ne']

/-- Derivative of `zikvRz` with respect to mosquito-to-human transmission rate `β_m`. -/
theorem hasDerivAt_zikvRz_beta_m {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    HasDerivAt (fun b ↦ zikvRz Λ b β_z μ μ_z δ_z Λ_m α_m μ_m)
      (α_m * Λ_m * Λ / (2 * μ * μ_m ^ 2 * (μ_z + δ_z + μ) *
        zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) β_m := by
  have h2 (b : ℝ) : α_m * Λ_m * Λ / (μ * μ_m ^ 2 * (μ_z + δ_z + μ)) * b =
      zikvRz2Bar Λ b μ μ_z δ_z Λ_m α_m μ_m := by rw [zikvRz2Bar_def]; ring
  have hs := hasDerivAt_zikvRz_lin2b (r₁ := zikvRz1 Λ β_z μ μ_z δ_z)
    (a := α_m * Λ_m * Λ / (μ * μ_m ^ 2 * (μ_z + δ_z + μ))) (p := β_m) (by rwa [h2 β_m])
  refine (hs.congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ by
      dsimp only; rw [zikvRz_def, zikvRz2_def, h2 b])).congr_deriv ?_
  rw [h2 β_m, ← zikvRz2_def, div_div]
  exact congrArg (fun d ↦ α_m * Λ_m * Λ / d) (by ring)

/-- Normalized sensitivity index of `zikvRz` with respect to `β_m` equals
`R̄_{z_2} / (2 R_{z_2} R_z)`. -/
theorem sensitivityIndex_zikvRz_beta_m {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hμ_m : 0 < μ_m)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    sensitivityIndex (fun b ↦ zikvRz Λ b β_z μ μ_z δ_z Λ_m α_m μ_m) β_m =
      zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m /
        (2 * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m *
          zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  have hRz_pos := zikvRz_pos_of_rad_pos hΛ hβ_z hμ hμ_z hδ_z hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have hκ : μ_z + δ_z + μ ≠ 0 := by linarith
  rw [sensitivityIndex_def, (hasDerivAt_zikvRz_beta_m hr2).deriv, zikvRz2Bar_def]
  field_simp [hμ.ne', hμ_m.ne', hκ, hr₂_pos.ne', hRz_pos.ne']

/-- Derivative of `zikvRz` with respect to human-to-mosquito transmission rate `α_m`. -/
theorem hasDerivAt_zikvRz_alpha_m {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    HasDerivAt (fun a ↦ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m a μ_m)
      (β_m * Λ_m * Λ / (2 * μ * μ_m ^ 2 * (μ_z + δ_z + μ) *
        zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) α_m := by
  have h2 (a : ℝ) : β_m * Λ_m * Λ / (μ * μ_m ^ 2 * (μ_z + δ_z + μ)) * a =
      zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m a μ_m := by rw [zikvRz2Bar_def]; ring
  have hs := hasDerivAt_zikvRz_lin2b (r₁ := zikvRz1 Λ β_z μ μ_z δ_z)
    (a := β_m * Λ_m * Λ / (μ * μ_m ^ 2 * (μ_z + δ_z + μ))) (p := α_m) (by rwa [h2 α_m])
  refine (hs.congr_of_eventuallyEq
    (Eventually.of_forall fun a ↦ by
      dsimp only; rw [zikvRz_def, zikvRz2_def, h2 a])).congr_deriv ?_
  rw [h2 α_m, ← zikvRz2_def, div_div]
  exact congrArg (fun d ↦ β_m * Λ_m * Λ / d) (by ring)

/-- Normalized sensitivity index of `zikvRz` with respect to `α_m` equals
`R̄_{z_2} / (2 R_{z_2} R_z)`. -/
theorem sensitivityIndex_zikvRz_alpha_m {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hμ_m : 0 < μ_m)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    sensitivityIndex (fun a ↦ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m a μ_m) α_m =
      zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m /
        (2 * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m *
          zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  have hRz_pos := zikvRz_pos_of_rad_pos hΛ hβ_z hμ hμ_z hδ_z hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have hκ : μ_z + δ_z + μ ≠ 0 := by linarith
  rw [sensitivityIndex_def, (hasDerivAt_zikvRz_alpha_m hr2).deriv, zikvRz2Bar_def]
  field_simp [hμ.ne', hμ_m.ne', hκ, hr₂_pos.ne', hRz_pos.ne']

/-- Derivative of `zikvRz` with respect to mosquito recruitment rate `Λ_m`. -/
theorem hasDerivAt_zikvRz_Lambda_m {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    HasDerivAt (fun lm ↦ zikvRz Λ β_m β_z μ μ_z δ_z lm α_m μ_m)
      (β_m * α_m * Λ / (2 * μ * μ_m ^ 2 * (μ_z + δ_z + μ) *
        zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) Λ_m := by
  have h2 (lm : ℝ) : β_m * α_m * Λ / (μ * μ_m ^ 2 * (μ_z + δ_z + μ)) * lm =
      zikvRz2Bar Λ β_m μ μ_z δ_z lm α_m μ_m := by rw [zikvRz2Bar_def]; ring
  have hs := hasDerivAt_zikvRz_lin2b (r₁ := zikvRz1 Λ β_z μ μ_z δ_z)
    (a := β_m * α_m * Λ / (μ * μ_m ^ 2 * (μ_z + δ_z + μ))) (p := Λ_m) (by rwa [h2 Λ_m])
  refine (hs.congr_of_eventuallyEq
    (Eventually.of_forall fun lm ↦ by
      dsimp only; rw [zikvRz_def, zikvRz2_def, h2 lm])).congr_deriv ?_
  rw [h2 Λ_m, ← zikvRz2_def, div_div]
  exact congrArg (fun d ↦ β_m * α_m * Λ / d) (by ring)

/-- Normalized sensitivity index of `zikvRz` with respect to `Λ_m` equals
`R̄_{z_2} / (2 R_{z_2} R_z)`. -/
theorem sensitivityIndex_zikvRz_Lambda_m {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hμ_m : 0 < μ_m)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    sensitivityIndex (fun lm ↦ zikvRz Λ β_m β_z μ μ_z δ_z lm α_m μ_m) Λ_m =
      zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m /
        (2 * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m *
          zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  have hRz_pos := zikvRz_pos_of_rad_pos hΛ hβ_z hμ hμ_z hδ_z hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have hκ : μ_z + δ_z + μ ≠ 0 := by linarith
  rw [sensitivityIndex_def, (hasDerivAt_zikvRz_Lambda_m hr2).deriv, zikvRz2Bar_def]
  field_simp [hμ.ne', hμ_m.ne', hκ, hr₂_pos.ne', hRz_pos.ne']

/-- Derivative of `zikvRz` with respect to mosquito mortality rate `μ_m`. -/
theorem hasDerivAt_zikvRz_mu_m {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hμ_m : μ_m ≠ 0)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    HasDerivAt (fun mm ↦ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m mm)
      (-zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m /
        (μ_m * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) μ_m := by
  obtain ⟨hμ, hκ, _⟩ := zikv_nonzero_of_rad_pos hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have h₁ := hasDerivAt_const μ_m (zikvRz1 Λ β_z μ μ_z δ_z)
  have h₂ : HasDerivAt (fun mm ↦ zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m mm)
      (-2 * zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m / μ_m) μ_m := by
    have hpow : HasDerivAt (fun mm : ℝ ↦ μ * mm ^ 2 * (μ_z + δ_z + μ))
        (μ * (2 * μ_m ^ 1) * (μ_z + δ_z + μ)) μ_m := by
      simpa using (((hasDerivAt_id' μ_m).fun_pow 2).const_mul μ).mul_const (μ_z + δ_z + μ)
    have hq := (hasDerivAt_const μ_m (β_m * α_m * Λ_m * Λ)).fun_div hpow
      (mul_ne_zero (mul_ne_zero hμ (pow_ne_zero 2 hμ_m)) hκ)
    refine (hq.congr_of_eventuallyEq
      (Eventually.of_forall fun mm ↦ zikvRz2Bar_def ..)).congr_deriv ?_
    rw [zikvRz2Bar_def]; field_simp [hμ, hκ, hμ_m]; ring
  refine ((hasDerivAt_zikvRz_of h₁ h₂ hr2).congr_of_eventuallyEq
    (Eventually.of_forall fun mm ↦ by rw [zikvRz_def, zikvRz2_def])).congr_deriv ?_
  rw [← zikvRz2_def]; field_simp [hμ_m, hr₂_pos.ne']; ring

/-- Normalized sensitivity index of `zikvRz` with respect to `μ_m` equals
`-R̄_{z_2} / (R_{z_2} R_z)`. -/
theorem sensitivityIndex_zikvRz_mu_m {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hμ_m : 0 < μ_m)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    sensitivityIndex (fun mm ↦ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m mm) μ_m =
      -zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m /
        (zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m *
          zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  have hRz_pos := zikvRz_pos_of_rad_pos hΛ hβ_z hμ hμ_z hδ_z hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  rw [sensitivityIndex_def, (hasDerivAt_zikvRz_mu_m hμ_m.ne' hr2).deriv]
  field_simp [hμ_m.ne', hr₂_pos.ne', hRz_pos.ne']

/-- Derivative of `zikvRz` with respect to ZIKV disease-induced death rate `μ_z`. -/
theorem hasDerivAt_zikvRz_mu_z {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    HasDerivAt (fun mz ↦ zikvRz Λ β_m β_z μ mz δ_z Λ_m α_m μ_m)
      (-((zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) ^ 2) /
        (2 * (μ_z + δ_z + μ) * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) μ_z := by
  obtain ⟨_, hκ, _⟩ := zikv_nonzero_of_rad_pos hr2
  have hk : HasDerivAt (fun mz : ℝ ↦ mz + δ_z + μ) 1 μ_z := by
    simpa using ((hasDerivAt_id' μ_z).fun_add (hasDerivAt_const μ_z δ_z)).fun_add
      (hasDerivAt_const μ_z μ)
  have h1 (mz : ℝ) : β_z * Λ / (2 * μ) / (mz + δ_z + μ) = zikvRz1 Λ β_z μ mz δ_z := by
    rw [zikvRz1_def, div_div, mul_assoc]
  have h2 (mz : ℝ) : β_m * α_m * Λ_m * Λ / (μ * μ_m ^ 2) / (mz + δ_z + μ) =
      zikvRz2Bar Λ β_m μ mz δ_z Λ_m α_m μ_m := by rw [zikvRz2Bar_def, div_div, mul_assoc]
  have hs := hasDerivAt_zikvRz_of_kappa
    (a₁ := β_z * Λ / (2 * μ)) (a₂ := β_m * α_m * Λ_m * Λ / (μ * μ_m ^ 2))
    hk hκ (by rwa [h1 μ_z, h2 μ_z])
  refine (hs.congr_of_eventuallyEq
    (Eventually.of_forall fun mz ↦ by
      dsimp only; rw [zikvRz_def, zikvRz2_def, h1 mz, h2 mz])).congr_deriv ?_
  rw [h1 μ_z, h2 μ_z, ← zikvRz2_def, ← zikvRz_def]

/-- Normalized sensitivity index of `zikvRz` with respect to `μ_z` equals
`-(μ_z / (μ_z + δ_z + μ)) * (R_z / (2 R_{z_2}))`. -/
theorem sensitivityIndex_zikvRz_mu_z {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    sensitivityIndex (fun mz ↦ zikvRz Λ β_m β_z μ mz δ_z Λ_m α_m μ_m) μ_z =
      -(μ_z / (μ_z + δ_z + μ)) *
        (zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m /
          (2 * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) := by
  have hRz_pos := zikvRz_pos_of_rad_pos hΛ hβ_z hμ hμ_z hδ_z hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have hκ : μ_z + δ_z + μ ≠ 0 := by linarith
  rw [sensitivityIndex_def, (hasDerivAt_zikvRz_mu_z hr2).deriv]
  field_simp [hκ, hr₂_pos.ne', hRz_pos.ne']

/-- Derivative of `zikvRz` with respect to ZIKV recovery rate `δ_z`. -/
theorem hasDerivAt_zikvRz_delta_z {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    HasDerivAt (fun dz ↦ zikvRz Λ β_m β_z μ μ_z dz Λ_m α_m μ_m)
      (-((zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) ^ 2) /
        (2 * (μ_z + δ_z + μ) * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) δ_z := by
  obtain ⟨_, hκ, _⟩ := zikv_nonzero_of_rad_pos hr2
  have hk : HasDerivAt (fun dz : ℝ ↦ μ_z + dz + μ) 1 δ_z := by
    simpa using ((hasDerivAt_const δ_z μ_z).fun_add (hasDerivAt_id' δ_z)).fun_add
      (hasDerivAt_const δ_z μ)
  have h1 (dz : ℝ) : β_z * Λ / (2 * μ) / (μ_z + dz + μ) = zikvRz1 Λ β_z μ μ_z dz := by
    rw [zikvRz1_def, div_div, mul_assoc]
  have h2 (dz : ℝ) : β_m * α_m * Λ_m * Λ / (μ * μ_m ^ 2) / (μ_z + dz + μ) =
      zikvRz2Bar Λ β_m μ μ_z dz Λ_m α_m μ_m := by rw [zikvRz2Bar_def, div_div, mul_assoc]
  have hs := hasDerivAt_zikvRz_of_kappa
    (a₁ := β_z * Λ / (2 * μ)) (a₂ := β_m * α_m * Λ_m * Λ / (μ * μ_m ^ 2))
    hk hκ (by rwa [h1 δ_z, h2 δ_z])
  refine (hs.congr_of_eventuallyEq
    (Eventually.of_forall fun dz ↦ by
      dsimp only; rw [zikvRz_def, zikvRz2_def, h1 dz, h2 dz])).congr_deriv ?_
  rw [h1 δ_z, h2 δ_z, ← zikvRz2_def, ← zikvRz_def]

/-- Normalized sensitivity index of `zikvRz` with respect to `δ_z` equals
`-(δ_z / (μ_z + δ_z + μ)) * (R_z / (2 R_{z_2}))`. -/
theorem sensitivityIndex_zikvRz_delta_z {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    sensitivityIndex (fun dz ↦ zikvRz Λ β_m β_z μ μ_z dz Λ_m α_m μ_m) δ_z =
      -(δ_z / (μ_z + δ_z + μ)) *
        (zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m /
          (2 * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) := by
  have hRz_pos := zikvRz_pos_of_rad_pos hΛ hβ_z hμ hμ_z hδ_z hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have hκ : μ_z + δ_z + μ ≠ 0 := by linarith
  rw [sensitivityIndex_def, (hasDerivAt_zikvRz_delta_z hr2).deriv]
  field_simp [hκ, hr₂_pos.ne', hRz_pos.ne']

/-- Derivative of `zikvRz` with respect to natural human death rate `μ`. -/
theorem hasDerivAt_zikvRz_mu {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    HasDerivAt (fun m ↦ zikvRz Λ β_m β_z m μ_z δ_z Λ_m α_m μ_m)
      (-((μ_z + δ_z + 2 * μ) * (zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) ^ 2) /
        (2 * μ * (μ_z + δ_z + μ) * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) μ := by
  obtain ⟨hμ, hκ, _⟩ := zikv_nonzero_of_rad_pos hr2
  have hden_nz : μ * (μ_z + δ_z + μ) ≠ 0 := mul_ne_zero hμ hκ
  have hden_d : HasDerivAt (fun m : ℝ ↦ m * (μ_z + δ_z + m)) _ μ :=
    (hasDerivAt_id' μ).fun_mul ((hasDerivAt_const μ (μ_z + δ_z)).fun_add (hasDerivAt_id' μ))
  have hinv_d : HasDerivAt (fun m : ℝ ↦ (m * (μ_z + δ_z + m))⁻¹)
      (-(μ_z + δ_z + 2 * μ) / (μ * (μ_z + δ_z + μ)) ^ 2) μ :=
    (hden_d.inv hden_nz).congr_deriv (by ring)
  have h1 (m : ℝ) : β_z * Λ / 2 * (m * (μ_z + δ_z + m))⁻¹ = zikvRz1 Λ β_z m μ_z δ_z := by
    rw [zikvRz1_def]; simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
  have h2 (m : ℝ) : β_m * α_m * Λ_m * Λ / μ_m ^ 2 * (m * (μ_z + δ_z + m))⁻¹ =
      zikvRz2Bar Λ β_m m μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2Bar_def]; simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
  have hr2' : 0 < (β_z * Λ / 2 * (μ * (μ_z + δ_z + μ))⁻¹) ^ 2 +
      β_m * α_m * Λ_m * Λ / μ_m ^ 2 * (μ * (μ_z + δ_z + μ))⁻¹ := by rwa [h1 μ, h2 μ]
  refine ((hasDerivAt_zikvRz_scale hinv_d (inv_ne_zero hden_nz) hr2').congr_of_eventuallyEq
    (Eventually.of_forall fun m ↦ by
      dsimp only; rw [zikvRz_def, zikvRz2_def, h1 m, h2 m])).congr_deriv ?_
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  rw [h1 μ, h2 μ, ← zikvRz2_def, ← zikvRz_def]
  field_simp [hμ, hκ, hr₂_pos.ne']

/-- Normalized sensitivity index of `zikvRz` with respect to `μ` equals
`-((μ_z + δ_z + 2 * μ) / (μ_z + δ_z + μ)) * (R_z / (2 R_{z_2}))`. -/
theorem sensitivityIndex_zikvRz_mu {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    sensitivityIndex (fun m ↦ zikvRz Λ β_m β_z m μ_z δ_z Λ_m α_m μ_m) μ =
      -((μ_z + δ_z + 2 * μ) / (μ_z + δ_z + μ)) *
        (zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m /
          (2 * zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) := by
  have hRz_pos := zikvRz_pos_of_rad_pos hΛ hβ_z hμ hμ_z hδ_z hr2
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have hκ : μ_z + δ_z + μ ≠ 0 := by linarith
  rw [sensitivityIndex_def, (hasDerivAt_zikvRz_mu hr2).deriv]
  field_simp [hμ.ne', hκ, hr₂_pos.ne', hRz_pos.ne']

/-- Sign properties of the normalized sensitivity indices of `zikvRz` across all nine parameters:
positive sensitivity with respect to `{Λ, β_z, β_m, α_m, Λ_m}` and negative sensitivity with
respect to `{μ, μ_z, δ_z, μ_m}`. -/
theorem sensitivityIndex_zikvRz_signs {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_m : 0 < β_m) (hβ_z : 0 < β_z) (hμ : 0 < μ)
    (hμ_z : 0 < μ_z) (hδ_z : 0 < δ_z) (hΛ_m : 0 < Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m) :
    0 < sensitivityIndex (fun l ↦ zikvRz l β_m β_z μ μ_z δ_z Λ_m α_m μ_m) Λ ∧
    0 < sensitivityIndex (fun b ↦ zikvRz Λ β_m b μ μ_z δ_z Λ_m α_m μ_m) β_z ∧
    0 < sensitivityIndex (fun b ↦ zikvRz Λ b β_z μ μ_z δ_z Λ_m α_m μ_m) β_m ∧
    0 < sensitivityIndex (fun a ↦ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m a μ_m) α_m ∧
    0 < sensitivityIndex (fun lm ↦ zikvRz Λ β_m β_z μ μ_z δ_z lm α_m μ_m) Λ_m ∧
    sensitivityIndex (fun m ↦ zikvRz Λ β_m β_z m μ_z δ_z Λ_m α_m μ_m) μ < 0 ∧
    sensitivityIndex (fun mz ↦ zikvRz Λ β_m β_z μ mz δ_z Λ_m α_m μ_m) μ_z < 0 ∧
    sensitivityIndex (fun dz ↦ zikvRz Λ β_m β_z μ μ_z dz Λ_m α_m μ_m) δ_z < 0 ∧
    sensitivityIndex (fun mm ↦ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m mm) μ_m < 0 := by
  have hκ : 0 < μ_z + δ_z + μ := by linarith
  have hr₁_pos : 0 < zikvRz1 Λ β_z μ μ_z δ_z := by rw [zikvRz1_def]; positivity
  have hr₂b_pos : 0 < zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by rw [zikvRz2Bar_def]; positivity
  have hr2 : 0 < (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by
    positivity
  have hr₂_pos : 0 < zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have hRz_pos := zikvRz_pos_of_rad_pos hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2
  rw [sensitivityIndex_zikvRz_Lambda hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2,
    sensitivityIndex_zikvRz_beta_z hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2,
    sensitivityIndex_zikvRz_beta_m hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hμ_m hr2,
    sensitivityIndex_zikvRz_alpha_m hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hμ_m hr2,
    sensitivityIndex_zikvRz_Lambda_m hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hμ_m hr2,
    sensitivityIndex_zikvRz_mu hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2,
    sensitivityIndex_zikvRz_mu_z hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2,
    sensitivityIndex_zikvRz_delta_z hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2,
    sensitivityIndex_zikvRz_mu_m hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hμ_m hr2]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
    ?_, ?_, ?_, ?_⟩
  · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (by linarith) hκ)) (by positivity)
  · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hμ_z hκ)) (by positivity)
  · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hδ_z hκ)) (by positivity)
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hr₂b_pos) (by positivity)

/-! ### 4. DFE Jacobian Characteristic Polynomial and Local Asymptotic Stability -/

private lemma perm_fin8_eq_one_or_swap {σ : Equiv.Perm (Fin 8)}
    (h0 : σ 0 = 0) (h2 : σ 2 = 2) (h3 : σ 3 = 3)
    (h4 : σ 4 = 4) (h5 : σ 5 = 5) (h6 : σ 6 = 6) :
    σ = 1 ∨ σ = Equiv.swap 1 7 := by
  have hne : ∀ {a b : Fin 8}, a ≠ b → σ a ≠ σ b := fun h he ↦ h (σ.injective he)
  have h1 : σ 1 = 1 ∨ σ 1 = 7 := by
    obtain ⟨a, ha⟩ : ∃ a, σ 1 = a := ⟨σ 1, rfl⟩
    fin_cases a
    · exact absurd (ha.trans h0.symm) (hne (by decide))
    · exact Or.inl ha
    · exact absurd (ha.trans h2.symm) (hne (by decide))
    · exact absurd (ha.trans h3.symm) (hne (by decide))
    · exact absurd (ha.trans h4.symm) (hne (by decide))
    · exact absurd (ha.trans h5.symm) (hne (by decide))
    · exact absurd (ha.trans h6.symm) (hne (by decide))
    · exact Or.inr ha
  obtain ⟨b, hb⟩ : ∃ b, σ 7 = b := ⟨σ 7, rfl⟩
  rcases h1 with h1 | h1 <;> fin_cases b
  · exact absurd (hb.trans h0.symm) (hne (by decide))
  · exact absurd (hb.trans h1.symm) (hne (by decide))
  · exact absurd (hb.trans h2.symm) (hne (by decide))
  · exact absurd (hb.trans h3.symm) (hne (by decide))
  · exact absurd (hb.trans h4.symm) (hne (by decide))
  · exact absurd (hb.trans h5.symm) (hne (by decide))
  · exact absurd (hb.trans h6.symm) (hne (by decide))
  · exact Or.inl (Equiv.ext fun i ↦ by
      fin_cases i <;>
        first
        | exact h0 | exact h1 | exact h2 | exact h3
        | exact h4 | exact h5 | exact h6 | exact hb)
  · exact absurd (hb.trans h0.symm) (hne (by decide))
  · exact Or.inr (Equiv.ext fun i ↦ by
      fin_cases i <;>
        first
        | exact h0.trans (by decide) | exact h1.trans (by decide)
        | exact h2.trans (by decide) | exact h3.trans (by decide)
        | exact h4.trans (by decide) | exact h5.trans (by decide)
        | exact h6.trans (by decide) | exact hb.trans (by decide))
  · exact absurd (hb.trans h2.symm) (hne (by decide))
  · exact absurd (hb.trans h3.symm) (hne (by decide))
  · exact absurd (hb.trans h4.symm) (hne (by decide))
  · exact absurd (hb.trans h5.symm) (hne (by decide))
  · exact absurd (hb.trans h6.symm) (hne (by decide))
  · exact absurd (hb.trans h1.symm) (hne (by decide))

/-- Factored characteristic polynomial of the `8 × 8` Jacobian `coinfJacobian` evaluated at the
disease-free equilibrium `coinfDFE` (`\label{characteristic}`, `Template3.tex:812-837`). -/
theorem charpoly_coinfJacobian_dfe
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ}
    (hμ : μ ≠ 0) (hσμ : σ₁ + μ ≠ 0) (hμ_m : μ_m ≠ 0) (hκ₁ : μ_z + δ_z + μ ≠ 0) :
    (coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
      (coinfDFE Λ μ Λ_m μ_m)).charpoly =
      (X + C μ) ^ 2 * (X + C μ_m) * (X + C (μ_h + μ)) *
        (X + C (ε * δ_z + (σ₂ + μ_hz + μ))) *
        (X - C ((σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1))) *
        (X ^ 2 +
          C (μ_m + (μ_z + δ_z + μ) * (1 - 2 * zikvRz1 Λ β_z μ μ_z δ_z)) * X +
          C ((μ_z + δ_z + μ) * μ_m *
            (1 - zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m))) := by
  let r_h := (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1)
  let b_z := β_z * (Λ / μ) - (μ_z + δ_z + μ)
  have hrh : β_h * (Λ / μ) - (σ₁ + μ) = r_h := by
    dsimp [r_h]; rw [hivRh_def]; field_simp [hσμ]
  let J := coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
    (coinfDFE Λ μ Λ_m μ_m)
  have hJ : J = Matrix.of ![
      ![-μ, -β_z * (Λ / μ), -β_h * (Λ / μ), 0, 0, 0, 0, -β_m * (Λ / μ)],
      ![0, b_z, 0, 0, 0, 0, 0, β_m * (Λ / μ)],
      ![0, 0, r_h, 0, 0, 0, 0, 0],
      ![0, 0, 0, -(ε * δ_z + (σ₂ + μ_hz + μ)), 0, 0, 0, 0],
      ![0, 0, σ₁, σ₂, -(μ_h + μ), 0, 0, 0],
      ![0, δ_z, 0, ε * δ_z, 0, -μ, 0, 0],
      ![0, -α_m * (Λ_m / μ_m), 0, -α_m * (Λ_m / μ_m), 0, 0, -μ_m, 0],
      ![0, α_m * (Λ_m / μ_m), 0, α_m * (Λ_m / μ_m), 0, 0, 0, -μ_m]] := by
    dsimp [J, b_z]; rw [coinfJacobian_def]
    simp only [coinfDFE_apply_zero, coinfDFE_apply_one, coinfDFE_apply_two,
      coinfDFE_apply_three, coinfDFE_apply_six, coinfDFE_apply_seven,
      mul_zero, add_zero, zero_add, sub_zero, hrh]
  let A : Matrix (Fin 8) (Fin 8) ℝ[X] := J.charmatrix
  change A.det = _
  have hcol0 : ∀ i : Fin 8, i ≠ 0 → A i 0 = 0 := fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | simp [A, hJ]
  have hcol4 : ∀ i : Fin 8, i ≠ 4 → A i 4 = 0 := fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | simp [A, hJ]
  have hcol5 : ∀ i : Fin 8, i ≠ 5 → A i 5 = 0 := fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | simp [A, hJ]
  have hcol6 : ∀ i : Fin 8, i ≠ 6 → A i 6 = 0 := fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | simp [A, hJ]
  have hrow2 : ∀ j : Fin 8, j ≠ 2 → A 2 j = 0 := fun j hj ↦ by
    fin_cases j <;> first | exact absurd rfl hj | simp [A, hJ]
  have hrow3 : ∀ j : Fin 8, j ≠ 3 → A 3 j = 0 := fun j hj ↦ by
    fin_cases j <;> first | exact absurd rfl hj | simp [A, hJ]
  let f : Equiv.Perm (Fin 8) → ℝ[X] := fun σ ↦ Equiv.Perm.sign σ • ∏ i : Fin 8, A (σ i) i
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))),
      σ ∉ ({1, Equiv.swap (1 : Fin 8) 7} : Finset (Equiv.Perm (Fin 8))) → f σ = 0 := by
    intro σ _ hσ
    dsimp [f]
    have hprod0 : ∏ i : Fin 8, A (σ i) i = 0 := by
      by_contra hnz
      have hcol_fix : ∀ k : Fin 8, (∀ i ≠ k, A i k = 0) → σ k = k := fun k hk ↦ by
        by_contra h
        exact hnz (Finset.prod_eq_zero (Finset.mem_univ k) (hk (σ k) h))
      have hrow_fix : ∀ k : Fin 8, (∀ j ≠ k, A k j = 0) → σ k = k := fun k hk ↦ by
        by_contra h
        have h' : σ.symm k ≠ k := fun hs ↦ h (by calc σ k = σ (σ.symm k) := by rw [hs]
          _ = k := σ.apply_symm_apply k)
        exact hnz (Finset.prod_eq_zero (Finset.mem_univ (σ.symm k))
          (by rw [Equiv.apply_symm_apply]; exact hk (σ.symm k) h'))
      rcases perm_fin8_eq_one_or_swap (hcol_fix 0 hcol0) (hrow_fix 2 hrow2) (hrow_fix 3 hrow3)
        (hcol_fix 4 hcol4) (hcol_fix 5 hcol5) (hcol_fix 6 hcol6) with rfl | rfl <;> simp at hσ
    rw [hprod0, smul_zero]
  have hne1 : (1 : Equiv.Perm (Fin 8)) ≠ Equiv.swap 1 7 := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp at this
  have hdet : A.det = f 1 + f (Equiv.swap 1 7) := by
    rw [Matrix.det_apply]
    change ∑ σ, f σ = f 1 + f (Equiv.swap 1 7)
    rw [← Finset.sum_subset (Finset.subset_univ ({1, Equiv.swap (1 : Fin 8) 7})) hzero,
      Finset.sum_pair hne1]
  rw [hdet]
  have hc1 : -b_z + μ_m = μ_m + (μ_z + δ_z + μ) * (1 - 2 * zikvRz1 Λ β_z μ μ_z δ_z) := by
    dsimp [b_z]; rw [zikvRz1_def]; field_simp [hμ, hκ₁]; ring
  have hc2 : -b_z * μ_m - (α_m * (Λ_m / μ_m)) * (β_m * (Λ / μ)) =
      (μ_z + δ_z + μ) * μ_m * (1 - zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
    dsimp [b_z]; rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]
    field_simp [hμ, hμ_m, hκ₁]; ring
  have hA00 : A 0 0 = X + C μ := by simp [A, hJ]
  have hA11 : A 1 1 = X - C b_z := by simp [A, hJ]
  have hA22 : A 2 2 = X - C r_h := by simp [A, hJ]
  have hA33 : A 3 3 = X + C (ε * δ_z + (σ₂ + μ_hz + μ)) := by simp [A, hJ]; ring
  have hA44 : A 4 4 = X + C (μ_h + μ) := by simp [A, hJ]; ring
  have hA55 : A 5 5 = X + C μ := by simp [A, hJ]
  have hA66 : A 6 6 = X + C μ_m := by simp [A, hJ]
  have hA77 : A 7 7 = X + C μ_m := by simp [A, hJ]
  have hA71 : A 7 1 = -C (α_m * (Λ_m / μ_m)) := by simp [A, hJ]
  have hA17 : A 1 7 = -C (β_m * (Λ / μ)) := by simp [A, hJ]
  set p0 := X + C μ
  set p2 := X - C r_h
  set p3 := X + C (ε * δ_z + (σ₂ + μ_hz + μ))
  set p4 := X + C (μ_h + μ)
  set p6 := X + C μ_m
  let P : ℝ[X] := p0 ^ 2 * p6 * p4 * p3 * p2
  have hsign : Equiv.Perm.sign (Equiv.swap (1 : Fin 8) 7) = -1 :=
    Equiv.Perm.sign_swap (by decide : (1 : Fin 8) ≠ 7)
  have hf1 : f 1 = P * ((X - C b_z) * p6) := by
    dsimp [f, P]; rw [Equiv.Perm.sign_one, one_smul, Fin.prod_univ_eight]
    simp only [hA00, hA11, hA22, hA33, hA44, hA55, hA66, hA77]
    dsimp only [p0, p2, p3, p4, p6]; ring
  have hf2 : f (Equiv.swap 1 7) = P * (-C ((α_m * (Λ_m / μ_m)) * (β_m * (Λ / μ)))) := by
    dsimp [f, P]
    rw [Units.smul_def, hsign, Units.val_neg, Units.val_one, neg_smul, one_smul,
      Fin.prod_univ_eight, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (1 : Fin 8) 7 0 = 0 by decide,
      show Equiv.swap (1 : Fin 8) 7 2 = 2 by decide,
      show Equiv.swap (1 : Fin 8) 7 3 = 3 by decide,
      show Equiv.swap (1 : Fin 8) 7 4 = 4 by decide,
      show Equiv.swap (1 : Fin 8) 7 5 = 5 by decide,
      show Equiv.swap (1 : Fin 8) 7 6 = 6 by decide,
      hA00, hA71, hA22, hA33, hA44, hA55, hA66, hA17]
    simp only [map_mul]
    dsimp only [p0, p2, p3, p4, p6]; ring
  have hquad : (X - C b_z) * p6 + -C ((α_m * (Λ_m / μ_m)) * (β_m * (Λ / μ))) =
      X ^ 2 +
        C (μ_m + (μ_z + δ_z + μ) * (1 - 2 * zikvRz1 Λ β_z μ μ_z δ_z)) * X +
        C ((μ_z + δ_z + μ) * μ_m *
          (1 - zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) := by
    rw [← hc1, ← hc2]; dsimp only [p6]
    simp only [map_sub, map_add, map_mul, map_neg]; ring
  rw [hf1, hf2, ← mul_add, hquad]

/-- Exact `(2, 2)` diagonal entry of `coinfJacobian` at `coinfDFE` (`I_h` row of
`\mathbf{D}_{44}`, `Template3.tex:825`): `coinfJacobian ... 2 2 = (σ₁ + μ) * (hivRh - 1)`, which
has opposite sign to the printed expression `κ₂ - β_h * Λ / μ = (σ₁ + μ) * (1 - hivRh)`
(`Template3.tex:825`) and disagrees strictly whenever `hivRh ≠ 1`. -/
theorem coinfJacobian_dfe_apply_two_two
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ}
    (hσμ : σ₁ + μ ≠ 0) :
    coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
        (coinfDFE Λ μ Λ_m μ_m) 2 2 =
      (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1) ∧
    (hivRh Λ β_h σ₁ μ ≠ 1 →
      coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
          (coinfDFE Λ μ Λ_m μ_m) 2 2 ≠
        (σ₁ + μ) * (1 - hivRh Λ β_h σ₁ μ)) := by
  have heq : coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
      (coinfDFE Λ μ Λ_m μ_m) 2 2 = (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1) := by
    rw [coinfJacobian_def]
    change β_h * coinfDFE Λ μ Λ_m μ_m 0 -
        ω₁ * (β_m * coinfDFE Λ μ Λ_m μ_m 7 + β_z * coinfDFE Λ μ Λ_m μ_m 1) - (σ₁ + μ) =
      (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1)
    simp only [coinfDFE_apply_zero, coinfDFE_apply_one, coinfDFE_apply_seven,
      mul_zero, add_zero, sub_zero]
    rw [hivRh_def]
    field_simp [hσμ]
  refine ⟨heq, fun hne hbad ↦ ?_⟩
  rw [heq] at hbad
  exact mul_ne_zero hσμ (sub_ne_zero.mpr hne) (by linarith)

/-- When `coinfR0 < 1`, the Jacobian matrix `coinfJacobian` at `coinfDFE` is Hurwitz stable
(`Template3.tex:841-843`). -/
theorem isHurwitzStable_coinfJacobian_dfe
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hμ_h : 0 ≤ μ_h)
    (hμ_hz : 0 ≤ μ_hz) (hδ_z : 0 ≤ δ_z) (hε : 0 ≤ ε) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hR0 : coinfR0 Λ β_m β_z β_h σ₁ μ μ_z δ_z Λ_m α_m μ_m < 1) :
    (coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
      (coinfDFE Λ μ Λ_m μ_m)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  have hσμ : 0 < σ₁ + μ := by linarith
  have hκ₁ : 0 < μ_z + δ_z + μ := by linarith
  rw [charpoly_coinfJacobian_dfe hμ.ne' hσμ.ne' hμ_m.ne' hκ₁.ne'] at hz
  rw [coinfR0_def, max_lt_iff] at hR0
  obtain ⟨hRh, hRz⟩ := hR0
  have hStar : zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1 :=
    (zikvRzStar_lt_one_iff_zikvRz_lt_one hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m).mpr hRz
  have h2r1 : 2 * zikvRz1 Λ β_z μ μ_z δ_z < 1 :=
    (zikv_lemmaRStar_i hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m hStar).1
  simp only [map_mul, map_pow, aeval_add, aeval_sub, aeval_X, aeval_C, mul_eq_zero,
    pow_eq_zero_iff, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true] at hz
  rcases hz with ((((hz1 | hz2) | hz3) | hz4) | hz5) | hz6
  · have hre : z.re + μ = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz1
    linarith
  · have hre : z.re + μ_m = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz2
    linarith
  · have hre : z.re + (μ_h + μ) = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz3
    linarith
  · have hre : z.re + (ε * δ_z + (σ₂ + μ_hz + μ)) = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz4
    nlinarith [mul_nonneg hε hδ_z]
  · have hre : z.re - (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1) = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz5
    nlinarith [mul_neg_of_pos_of_neg hσμ (sub_neg.mpr hRh)]
  · let c₁ : ℝ := μ_m + (μ_z + δ_z + μ) * (1 - 2 * zikvRz1 Λ β_z μ μ_z δ_z)
    let c₂ : ℝ := (μ_z + δ_z + μ) * μ_m * (1 - zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
    have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith [mul_pos hκ₁ (sub_pos.mpr h2r1)]
    have hc₂ : 0 < c₂ := mul_pos (mul_pos hκ₁ hμ_m) (sub_pos.mpr hStar)
    exact (ODE.forall_re_neg_of_quadratic_iff c₁ c₂).mpr ⟨hc₁, hc₂⟩ z
      (by simpa [c₁, c₂, Algebra.algebraMap_eq_smul_one] using hz6)

/-- **Local asymptotic stability of the disease-free equilibrium `E₀`**:
whenever `coinfR0 < 1` under nonnegative biological parameters (`μ > 0`, `μ_m > 0`), `coinfDFE`
lies in `coinfOmega` and is locally asymptotically stable for the co-infection ODE
`coinfField`. -/
theorem coinf_dfe_las_of_R0_lt_one
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hμ_h : 0 ≤ μ_h)
    (hμ_hz : 0 ≤ μ_hz) (hδ_z : 0 ≤ δ_z) (hε : 0 ≤ ε) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hR0 : coinfR0 Λ β_m β_z β_h σ₁ μ μ_z δ_z Λ_m α_m μ_m < 1) :
    coinfDFE Λ μ Λ_m μ_m ∈ coinfOmega Λ μ Λ_m μ_m ∧
      ODE.IsLocallyAsymptoticallyStable
        (coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m)
        (coinfDFE Λ μ Λ_m μ_m) :=
  ⟨coinfDFE_mem_coinfOmega hΛ hμ hΛ_m hμ_m,
    isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitzMatrix
      (coinfField_coinfDFE hμ.ne' hμ_m.ne')
      (hasFDerivAt_coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        (coinfDFE Λ μ Λ_m μ_m))
      (isHurwitzStable_coinfJacobian_dfe hΛ hβ_m hμ hμ_z hμ_h hμ_hz hδ_z hε hσ₁ hσ₂
        hΛ_m hα_m hμ_m hR0)⟩

end Papers.arxiv_2309_12385
