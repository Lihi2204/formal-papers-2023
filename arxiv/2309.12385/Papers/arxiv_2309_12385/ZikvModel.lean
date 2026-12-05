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

public import Papers.arxiv_2309_12385.ZikvEquilibria

/-!
# Well-Posedness and Positive Invariance of the ZIKV Submodel (`Fin 5`)

Compactness, Fréchet differentiability, positive invariance of `zikvOmega`, and global forward ODE
existence and uniqueness for the five-compartment ZIKV submodel on `EuclideanSpace ℝ (Fin 5)`.

## Main declarations

* **Region compactness, differentiability & positive invariance**: `isCompact_zikvOmega`,
  `hasFDerivAt_zikvField`, `isPositivelyInvariant_zikvOmega`, `existsUnique_zikv_global_sol`.

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* ZIKV submodel `\label{sec-zikv-only}`: `\label{model-zikv}`,
  `\label{jacobian-zikv}` (`Template3.tex:420-446, 509-516`).
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Matrix Metric Polynomial Set Topology
open scoped NNReal ENNReal

/-! ### 1. Compactness, Fréchet Derivative, Positive Invariance & Well-Posedness -/

/-- The biological state region `zikvOmega Λ μ Λ_m μ_m` is compact in `EuclideanSpace ℝ (Fin 5)`. -/
theorem isCompact_zikvOmega (Λ μ Λ_m μ_m : ℝ) :
    IsCompact (zikvOmega Λ μ Λ_m μ_m) := by
  have hproj (i : Fin 5) : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have h0 := hproj 0; have h1 := hproj 1; have h2 := hproj 2
  have h3 := hproj 3; have h4 := hproj 4
  have hclosed : IsClosed (zikvOmega Λ μ Λ_m μ_m) := by
    rw [zikvOmega_def]
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ zikvHumanPop x) := by
      simp only [zikvHumanPop_apply]; fun_prop
    have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ zikvMosquitoPop x) := by
      simp only [zikvMosquitoPop_apply]; fun_prop
    exact (ODE.isClosed_nonnegOrthant (Fin 5)).inter
      ((isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const))
  let B : ℝ := max 0 (max (Λ / μ) (Λ_m / μ_m))
  have hB : 0 ≤ B := le_max_left _ _
  refine isCompact_of_isClosed_isBounded hclosed (isBounded_iff_forall_norm_le.mpr ⟨3 * B, ?_⟩)
  intro x hx
  rw [mem_zikvOmega_iff] at hx
  obtain ⟨hnn, hh, hm⟩ := hx
  have hB1 : Λ / μ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : Λ_m / μ_m ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hcoord (i : Fin 5) : x i ≤ B := by
    fin_cases i
    · change x 0 ≤ B; linarith [hnn 1, hnn 2]
    · change x 1 ≤ B; linarith [hnn 0, hnn 2]
    · change x 2 ≤ B; linarith [hnn 0, hnn 1]
    · change x 3 ≤ B; linarith [hnn 4]
    · change x 4 ≤ B; linarith [hnn 3]
  rw [← sq_le_sq₀ (norm_nonneg x) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : Fin 5, x i ^ 2 ≤ ∑ _i : Fin 5, B ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (hnn i) hB).mpr (hcoord i)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  nlinarith [sq_nonneg B]

/-- The ZIKV vector field `zikvField` has Fréchet derivative
`Matrix.toEuclideanCLM (zikvJacobian ... x)` at every `x : EuclideanSpace ℝ (Fin 5)`. -/
theorem hasFDerivAt_zikvField (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x)) x := by
  let e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] (Fin 5 → ℝ) := EuclideanSpace.equiv (Fin 5) ℝ
  let p : Fin 5 → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
  have hp : ∀ j : Fin 5, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ y j) (p j) x :=
    fun j ↦ (p j).hasFDerivAt
  have htr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ (β_m * y 4 + β_z * y 1) * y 0)
      (((β_m • p 4 + β_z • p 1).smulRight (x 0)) + (β_m * x 4 + β_z * x 1) • p 0) x := by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ β_m * y 4 + β_z * y 1)
        (β_m • p 4 + β_z • p 1) x := ((hp 4).const_mul β_m).add ((hp 1).const_mul β_z)
    refine (hlin.mul (hp 0)).congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.smulRight_apply]
    ring
  have hmos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ α_m * y 1 * y 3)
      (((α_m • p 1).smulRight (x 3)) + (α_m * x 1) • p 3) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ α_m * y 1) (α_m • p 1) x :=
      (hp 1).const_mul α_m
    refine (h1.mul (hp 3)).congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.smulRight_apply]
    ring
  let L : Fin 5 → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
    ![-(((β_m • p 4 + β_z • p 1).smulRight (x 0)) + (β_m * x 4 + β_z * x 1) • p 0) - μ • p 0,
      (((β_m • p 4 + β_z • p 1).smulRight (x 0)) + (β_m * x 4 + β_z * x 1) • p 0) -
        (μ_z + δ_z + μ) • p 1,
      δ_z • p 1 - μ • p 2,
      -(((α_m • p 1).smulRight (x 3)) + (α_m * x 1) • p 3) - μ_m • p 3,
      (((α_m • p 1).smulRight (x 3)) + (α_m * x 1) • p 3) - μ_m • p 4]
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦
      fun i : Fin 5 ↦ zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m y i)
      (ContinuousLinearMap.pi L) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · refine ((((hasFDerivAt_const Λ x).sub htr).sub ((hp 0).const_mul μ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [zikvField_apply_zero])).congr_fderiv ?_
      simp [L, zero_sub]
    · refine (htr.sub ((hp 1).const_mul (μ_z + δ_z + μ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [zikvField_apply_one])
    · refine (((hp 1).const_mul δ_z).sub ((hp 2).const_mul μ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [zikvField_apply_two])
    · refine ((((hasFDerivAt_const Λ_m x).sub hmos).sub ((hp 3).const_mul μ_m))
        |>.congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [zikvField_apply_three])).congr_fderiv ?_
      simp [L, zero_sub]
    · refine (hmos.sub ((hp 4).const_mul μ_m)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [zikvField_apply_four])
  have hcomp : HasFDerivAt (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
      ((e.symm : (Fin 5 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 5)).comp (ContinuousLinearMap.pi L)) x :=
    e.symm.hasFDerivAt.comp x hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Matrix.toEuclideanCLM_apply_apply]
  fin_cases i <;>
    simp [e, p, L, zikvJacobian_def, Fin.sum_univ_five] <;>
    ring

private lemma continuous_zikvJacobian (β_m β_z μ μ_z δ_z α_m μ_m : ℝ) :
    Continuous (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m) := by
  have hp : ∀ k : Fin 5, Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have h0 := hp 0; have h1 := hp 1; have h3 := hp 3; have h4 := hp 4
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [zikvJacobian_def, Matrix.of_apply] <;> fun_prop

private lemma exists_lipschitzOnWith_zikvField (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin 5))} (hs_conv : Convex ℝ s) (hs_comp : IsCompact s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) s := by
  have hcont : Continuous (fun x ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x)‖) :=
    continuous_norm.comp (Matrix.continuous_toEuclideanCLM.comp
      (continuous_zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m))
  obtain ⟨C, hC⟩ := hs_comp.exists_bound_of_continuousOn hcont.continuousOn
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simp only [dist_eq_norm]
  exact hs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hasFDerivAt_zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m z).hasFDerivWithinAt)
    (fun z hz ↦ (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_left C 0)))
    hy hx

private lemma locallyLipschitz_zikvField (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    LocallyLipschitz (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  intro x
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
    (convex_closedBall x 1) (isCompact_closedBall x 1)
  exact ⟨K, closedBall x 1, closedBall_mem_nhds x one_pos, hK⟩

private lemma localSol_mem_zikvOmega {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hx : ODE.IsLocalForwardODESol (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) univ (x 0) T x)
    (hx0 : x 0 ∈ zikvOmega Λ μ Λ_m μ_m) :
    ∀ t ∈ Icc 0 T, x t ∈ zikvOmega Λ μ Λ_m μ_m := by
  let f := zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hx.continuousOn).isBounded.exists_norm_le
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hlu : -M ≤ M := by linarith
  have hbox_comp : IsCompact (ODE.boxCube (Fin 5) (-M) M) := by
    refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 5) (-M) M)
      (isBounded_iff_forall_norm_le.mpr ⟨3 * M, fun y hy ↦ ?_⟩)
    rw [← sq_le_sq₀ (norm_nonneg y) (by positivity), EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin 5, y i ^ 2 ≤ ∑ _i : Fin 5, M ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr (by rw [abs_le, abs_of_pos hM_pos]; exact hy i)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    norm_num at hsum
    nlinarith [sq_nonneg M]
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
    (ODE.convex_boxCube (Fin 5) (-M) M) hbox_comp
  let g : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun y ↦ f (ODE.clampCube hlu y)
  have hg_lip : ∀ y z, ‖g y - g z‖ ≤ (L : ℝ) * ‖y - z‖ := fun y z ↦ by
    have h1 := hL.dist_le_mul (ODE.clampCube hlu y) (ODE.clampCube_mem_boxCube hlu y)
      (ODE.clampCube hlu z) (ODE.clampCube_mem_boxCube hlu z)
    have h2 := (ODE.lipschitzWith_one_clampCube (ι := Fin 5) hlu).dist_le_mul y z
    simp only [dist_eq_norm, NNReal.coe_one, one_mul] at h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
  have hx_in_box : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 5) (-M) M := fun t ht i ↦ by
    have hni : |x t i| ≤ ‖x t‖ := PiLp.norm_apply_le (x t) i
    have hxt : ‖x t‖ ≤ R := hR (x t) ⟨t, ht, rfl⟩
    exact abs_le.mp (hni.trans (hxt.trans ((le_max_left R 0).trans (by linarith : max R 0 ≤ M))))
  have hx_deriv_g : ∀ t ∈ Ioo 0 T, HasDerivAt x (g (x t)) t := fun t ht ↦ by
    have heq : g (x t) = f (x t) := by
      dsimp [g]; rw [ODE.clampCube_eq_self hlu (hx_in_box t (Ioo_subset_Icc_self ht))]
    rw [heq]; exact hx.hasDerivAt ht
  have hg_inward : ∀ y ∈ ODE.nonnegOrthant (Fin 5), ∀ i, y i = 0 → 0 ≤ g y i := by
    intro y hy i hyi
    let z := ODE.clampCube hlu y
    have hz_nn : ∀ j : Fin 5, 0 ≤ z j := fun j ↦ by
      change 0 ≤ ODE.clampCube hlu y j
      rw [ODE.clampCube_apply]
      by_cases hjM : y j ≤ M
      · rw [Set.projIcc_of_mem hlu ⟨by linarith [hy j], hjM⟩]; exact hy j
      · push Not at hjM; rw [Set.projIcc_of_right_le hlu hjM.le]; exact hM_pos.le
    have hzi : z i = 0 := by
      change ODE.clampCube hlu y i = 0
      rw [ODE.clampCube_apply, hyi, Set.projIcc_of_mem hlu ⟨by linarith, hM_pos.le⟩]
    change 0 ≤ f z i
    fin_cases i
    · change z 0 = 0 at hzi; dsimp [f]; rw [zikvField_apply_zero, hzi]; linarith
    · change z 1 = 0 at hzi; dsimp [f]; rw [zikvField_apply_one, hzi]
      simp only [mul_zero, add_zero, sub_zero]
      exact mul_nonneg (mul_nonneg hβ_m (hz_nn 4)) (hz_nn 0)
    · change z 2 = 0 at hzi; dsimp [f]; rw [zikvField_apply_two, hzi]
      simp only [mul_zero, sub_zero]
      exact mul_nonneg hδ_z (hz_nn 1)
    · change z 3 = 0 at hzi; dsimp [f]; rw [zikvField_apply_three, hzi]; linarith
    · change z 4 = 0 at hzi; dsimp [f]; rw [zikvField_apply_four, hzi]
      simp only [mul_zero, sub_zero]
      exact mul_nonneg (mul_nonneg hα_m (hz_nn 1)) (hz_nn 3)
  rw [mem_zikvOmega_iff] at hx0
  have hnn_all : ∀ t ∈ Icc 0 T, ∀ i : Fin 5, 0 ≤ x t i := fun t ht ↦
    ODE.mem_nonnegOrthant_of_inward (v := fun _ ↦ g) hx.continuousOn hx_deriv_g hx0.1
      (fun _ _ ↦ hg_lip) (fun _ _ ↦ hg_inward) t ht
  have hcoord_d (i : Fin 5) : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ x u i) (f (x s) i) (Ici s) s := fun s hs ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs)
  have hcoord_c (i : Fin 5) : ContinuousOn (fun u ↦ x u i) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx.continuousOn
  intro t ht
  rw [mem_zikvOmega_iff]
  refine ⟨hnn_all t ht, ?_, ?_⟩
  · let Wh : ℝ → ℝ := fun u ↦ x u 0 + x u 1 + x u 2 - Λ / μ
    have hWh_c : ContinuousOn Wh (Icc 0 t) :=
      ((((hcoord_c 0).add (hcoord_c 1)).add (hcoord_c 2)).sub continuousOn_const).mono
        (Icc_subset_Icc_right ht.2)
    have hWh_d : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt Wh (f (x s) 0 + f (x s) 1 + f (x s) 2) (Ici s) s := fun s hs ↦ by
      have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      simpa [Wh] using
        (((hcoord_d 0 s hsT).add (hcoord_d 1 s hsT)).add (hcoord_d 2 s hsT)).sub_const (Λ / μ)
    have hWh_le : ∀ s ∈ Ico 0 t, f (x s) 0 + f (x s) 1 + f (x s) 2 ≤ -μ * Wh s := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have h1 : 0 ≤ μ_z * x s 1 := mul_nonneg hμ_z (hnn_all s hsT 1)
      have hid : f (x s) 0 + f (x s) 1 + f (x s) 2 =
          -μ * Wh s - μ_z * x s 1 := by
        simp only [f, Wh, zikvField_apply_zero, zikvField_apply_one, zikvField_apply_two]
        field_simp [hμ.ne']; ring
      linarith
    have hb := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hWh_c hWh_d hWh_le ⟨ht.1, le_rfl⟩
    have h0 : Wh 0 * Real.exp (-(μ * (t - 0))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by dsimp [Wh]; linarith [hx0.2.1]) (Real.exp_nonneg _)
    dsimp [Wh] at hb; linarith
  · let Wm : ℝ → ℝ := fun u ↦ x u 3 + x u 4 - Λ_m / μ_m
    have hWm_c : ContinuousOn Wm (Icc 0 t) :=
      (((hcoord_c 3).add (hcoord_c 4)).sub continuousOn_const).mono (Icc_subset_Icc_right ht.2)
    have hWm_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt Wm (f (x s) 3 + f (x s) 4) (Ici s) s :=
      fun s hs ↦ by
        have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
        simpa [Wm] using ((hcoord_d 3 s hsT).add (hcoord_d 4 s hsT)).sub_const (Λ_m / μ_m)
    have hWm_le : ∀ s ∈ Ico 0 t, f (x s) 3 + f (x s) 4 ≤ -μ_m * Wm s := fun s _ ↦ by
      have hid : f (x s) 3 + f (x s) 4 = -μ_m * Wm s := by
        simp only [f, Wm, zikvField_apply_three, zikvField_apply_four]
        field_simp [hμ_m.ne']; ring
      linarith
    have hb := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hWm_c hWm_d hWm_le ⟨ht.1, le_rfl⟩
    have h0 : Wm 0 * Real.exp (-(μ_m * (t - 0))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by dsimp [Wm]; linarith [hx0.2.2]) (Real.exp_nonneg _)
    dsimp [Wm] at hb; linarith

/-- Positive invariance of the biological region `zikvOmega Λ μ Λ_m μ_m` under the ZIKV ODE flow. -/
theorem isPositivelyInvariant_zikvOmega {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    ODE.IsPositivelyInvariant (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
      (zikvOmega Λ μ Λ_m μ_m) :=
  fun _ hx hx0 t ht ↦ localSol_mem_zikvOmega hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m
    (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

/-- Global forward existence, uniqueness, and forward invariance on `[0, ∞)` for the ZIKV ODE
system from any initial state `x₀ ∈ zikvOmega Λ μ Λ_m μ_m`. -/
theorem existsUnique_zikv_global_sol {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 5)}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hx₀ : x₀ ∈ zikvOmega Λ μ Λ_m μ_m) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalForwardODESol (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) univ x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ zikvOmega Λ μ Λ_m μ_m) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalForwardODESol (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) univ x₀ y →
        EqOn y x (Ici 0) :=
  ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitz_zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m).locallyLipschitzOn
    (isCompact_zikvOmega Λ μ Λ_m μ_m) (subset_univ _) hx₀ fun _ _ _ hy ↦
      localSol_mem_zikvOmega hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m
        (hy.apply_zero.symm ▸ hy) (hy.apply_zero.symm ▸ hx₀)


end Papers.arxiv_2309_12385
