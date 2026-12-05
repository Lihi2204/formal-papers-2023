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

public import Papers.arxiv_2309_12385.Defs

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Well-Posedness, Equilibria, and Linearization of the HIV/AIDS Submodel

Compactness, positive invariance, and global forward well-posedness of the biological region
`hivOmega`, next-generation matrix inversion and complex operator spectral radius `hivRh`,
complete classification of equilibria, Fréchet differentiability and Jacobian characteristic
polynomials, Hurwitz spectral stability criteria, and Lyapunov and Dulac divergence calculations
on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* **Invariant region and global flow**: `isCompact_hivOmega`, `isPositivelyInvariant_hivOmega`,
  `existsUnique_globalForwardODESol_hivField`.
* **Next-generation spectral radius**: `det_hivVMatrix`, `det_hivVMatrix_ne_zero`,
  `hivFMatrix_mul_inv_hivVMatrix`, `charpoly_hivNextGen`, `eval_charpoly_hivNextGen_eq_zero_iff`,
  `spectralRadius_hivNextGen`.
* **Equilibria classification**: `hivField_hivDFE`, `hivDFE_mem_hivOmega`, `hivField_hivEndemic`,
  `hivEndemic_mem_hivOmega`, `hivField_eq_zero_iff`, `hivField_eq_zero_in_hivOmega_iff`.
* **Jacobian linearization**: `hasFDerivAt_hivField`, `charpoly_hivJacobian_hivDFE`,
  `charpoly_hivJacobian_hivEndemic`, `hivEndemicJ11Printed`,
  `exists_hivEndemicJ11Printed_counterexample`, `isHurwitzStable_hivJacobian_hivDFE`,
  `isSpectrallyHyperbolic_hivJacobian_hivDFE`, `isHurwitzStable_hivJacobian_hivEndemic`.
* **Lyapunov and Dulac calculations**: `hivLyapunovDFE`, `hivField_one_div_le_of_mem_hivOmega`,
  `hivPlanarField`, `hivDulacMultiplier`, `planarDivergence_hivDulac_hivPlanarField`.

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* Section `\label{sec-hiv-only}` (`Template3.tex:298-401`): `\label{model-hiv}`,
  `\label{jacobian-hiv}`.
* Appendices `\label{appendix:A1}` and `\label{appendix:A2}` (`Template3.tex:1300-1369`):
  `\label{lyapunov-hiv}`, `\label{planar-hiv}`.

## Formalization Notes

* At `Template3.tex:397`, the printed `(2, 1)` entry of `\mathbf{J}_{11}(\mathbf{E}_h^*)` is
  written `μ * \mathcal{R}_h` instead of `β_h * I_h^* = μ * (\mathcal{R}_h - 1)` (which
  produces the spurious constant factor `μ * (σ₁ + μ) * \mathcal{R}_h` in the characteristic
  polynomial); formalized in `hivEndemicJ11Printed` and refuted on positive parameters in
  `exists_hivEndemicJ11Printed_counterexample`.
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Matrix Metric Polynomial Set Topology
open scoped ENNReal NNReal

/-! ### 1. Smoothness, Compactness, Positive Invariance, and Global Well-Posedness -/

private lemma hivField_eq_sum_single (Λ β_h σ₁ μ μ_h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hivField Λ β_h σ₁ μ μ_h x =
      (Λ - β_h * x 1 * x 0 - μ * x 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (β_h * x 1 * x 0 - (σ₁ + μ) * x 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (σ₁ * x 1 - (μ_h + μ) * x 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

/-- The HIV/AIDS vector field `hivField Λ β_h σ₁ μ μ_h` has Fréchet derivative
`Matrix.toEuclideanCLM (hivJacobian β_h σ₁ μ μ_h x)` at every state `x`. -/
theorem hasFDerivAt_hivField (Λ β_h σ₁ μ μ_h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (hivField Λ β_h σ₁ μ μ_h)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (hivJacobian β_h σ₁ μ μ_h x)) x := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) p1 x := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) p2 x := p2.hasFDerivAt
  have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ β_h * y 1 * y 0)
      ((β_h * x 1) • p0 + (β_h * x 0) • p1) x := by
    refine ((hp1.const_mul β_h).mul hp0).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    dsimp [p0, p1]
    ring
  have hf0 := ((hasFDerivAt_const (Λ : ℝ) x).sub hprod).sub (hp0.const_mul μ)
  have hf1 := hprod.sub (hp1.const_mul (σ₁ + μ))
  have hf2 := (hp1.const_mul σ₁).sub (hp2.const_mul (μ_h + μ))
  have hsum :=
    ((hf0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      (hf1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
      (hf2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have heq : hivField Λ β_h σ₁ μ μ_h = fun y ↦
      (Λ - β_h * y 1 * y 0 - μ * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (β_h * y 1 * y 0 - (σ₁ + μ) * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (σ₁ * y 1 - (μ_h + μ) * y 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    funext (hivField_eq_sum_single Λ β_h σ₁ μ μ_h)
  rw [heq]
  refine hsum.congr_fderiv ?_
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) - ((β_h * x 1) • p0 + (β_h * x 0) • p1) - μ • p0)
      |>.smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) +
    ((((β_h * x 1) • p0 + (β_h * x 0) • p1) - (σ₁ + μ) • p1)
      |>.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
    ((σ₁ • p1 - (μ_h + μ) • p2).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  change L = Matrix.toEuclideanCLM (𝕜 := ℝ) (hivJacobian β_h σ₁ μ μ_h x)
  ext v j
  have happ := Matrix.toEuclideanCLM_apply_apply (𝕜 := ℝ) (hivJacobian β_h σ₁ μ μ_h x) v j
  fin_cases j
  · simp only [Fin.zero_eta] at happ ⊢
    have hl : L v 0 = -(β_h * x 1 * v 0 + β_h * x 0 * v 1) - μ * v 0 := by
      simp [L, p0, p1, p2, EuclideanSpace.single]
    have hr : (∑ k : Fin 3, hivJacobian β_h σ₁ μ μ_h x 0 k * v k) =
        -(β_h * x 1 + μ) * v 0 + (-β_h * x 0) * v 1 + 0 * v 2 := by
      rw [Fin.sum_univ_three]; simp [hivJacobian_def]
    rw [hl, happ, hr]; ring
  · simp only [Fin.mk_one] at happ ⊢
    have hl : L v 1 = β_h * x 1 * v 0 + β_h * x 0 * v 1 - (σ₁ + μ) * v 1 := by
      simp [L, p0, p1, p2, EuclideanSpace.single]
    have hr : (∑ k : Fin 3, hivJacobian β_h σ₁ μ μ_h x 1 k * v k) =
        β_h * x 1 * v 0 + (β_h * x 0 - (σ₁ + μ)) * v 1 + 0 * v 2 := by
      rw [Fin.sum_univ_three]; simp [hivJacobian_def]
    rw [hl, happ, hr]; ring
  · simp only [Fin.reduceFinMk] at happ ⊢
    have hl : L v 2 = σ₁ * v 1 - (μ_h + μ) * v 2 := by
      simp [L, p0, p1, p2, EuclideanSpace.single]
    have hr : (∑ k : Fin 3, hivJacobian β_h σ₁ μ μ_h x 2 k * v k) =
        0 * v 0 + σ₁ * v 1 + -(μ_h + μ) * v 2 := by
      rw [Fin.sum_univ_three]; simp [hivJacobian_def]
    rw [hl, happ, hr]; ring

private lemma contDiff_hivField (Λ β_h σ₁ μ μ_h : ℝ) :
    ContDiff ℝ ⊤ (hivField Λ β_h σ₁ μ μ_h) := by
  have heq : hivField Λ β_h σ₁ μ μ_h = fun y ↦
      (Λ - β_h * y 1 * y 0 - μ * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (β_h * y 1 * y 0 - (σ₁ + μ) * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (σ₁ * y 1 - (μ_h + μ) * y 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    funext (hivField_eq_sum_single Λ β_h σ₁ μ μ_h)
  rw [heq]
  have hp (i : Fin 3) : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  fun_prop

private lemma locallyLipschitzOn_hivField (Λ β_h σ₁ μ μ_h : ℝ) :
    LocallyLipschitzOn univ (hivField Λ β_h σ₁ μ μ_h) :=
  ((contDiff_hivField Λ β_h σ₁ μ μ_h).of_le le_top).locallyLipschitz.locallyLipschitzOn

private lemma isClosed_hivOmega (Λ μ : ℝ) : IsClosed (hivOmega Λ μ) := by
  rw [hivOmega_def]
  have hp (i : Fin 3) : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ hivPop x) := by
    simp only [hivPop_apply]
    fun_prop
  exact (ODE.isClosed_nonnegOrthant (Fin 3)).inter (isClosed_le hsum continuous_const)

/-- The biological state region `hivOmega Λ μ` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_hivOmega (Λ μ : ℝ) : IsCompact (hivOmega Λ μ) := by
  by_cases hB : 0 ≤ Λ / μ
  · refine isCompact_of_isClosed_isBounded (isClosed_hivOmega Λ μ) ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨Λ / μ, fun x hx ↦ ?_⟩
    rw [mem_hivOmega_iff] at hx
    rcases hx with ⟨hnn, hsum⟩
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
    rw [← sq_le_sq₀ (norm_nonneg x) hB, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith
  · have hempty : hivOmega Λ μ = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      rw [mem_hivOmega_iff] at hx
      rcases hx with ⟨hnn, hsum⟩
      exact hB (by linarith [hnn 0, hnn 1, hnn 2])
    exact hempty ▸ isCompact_empty

private lemma localSol_mem_hivOmega {Λ β_h σ₁ μ μ_h T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hΛ : 0 ≤ Λ) (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h)
    (hx : ODE.IsLocalForwardODESol (hivField Λ β_h σ₁ μ μ_h) univ x₀ T x)
    (hx₀ : x₀ ∈ hivOmega Λ μ) : ∀ t ∈ Icc 0 T, x t ∈ hivOmega Λ μ := by
  have hT := hx.nonneg
  have hx₀_nn : x₀ ∈ ODE.nonnegOrthant (Fin 3) := (mem_hivOmega_iff.mp hx₀).1
  have hnonneg : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) := by
    rcases hT.eq_or_lt with rfl | _
    · intro t ht
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      rw [hx.apply_zero]; exact hx₀_nn
    · have himg := (isCompact_Icc (a := 0) (b := T)).image_of_continuousOn hx.continuousOn
      obtain ⟨R₀, hR₀⟩ := himg.isBounded.subset_closedBall 0
      set R : ℝ := max 1 R₀
      have hR1 : (1 : ℝ) ≤ R := le_max_left _ _
      have hlu : -R ≤ R := by linarith
      have hx_box : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 3) (-R) R := fun t ht i ↦ by
        have hmem : x t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
          closedBall_subset_closedBall (le_max_right 1 R₀) (hR₀ ⟨t, ht, rfl⟩)
        rw [mem_closedBall_zero_iff] at hmem
        exact abs_le.mp ((PiLp.norm_apply_le (x t) i).trans hmem)
      have hcube_compact : IsCompact (ODE.boxCube (Fin 3) (-R) R) := by
        refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 3) (-R) R) ?_
        refine isBounded_iff_forall_norm_le.mpr ⟨3 * R, fun y hy ↦ ?_⟩
        have hR0 : 0 ≤ 3 * R := by linarith
        rw [← sq_le_sq₀ (norm_nonneg y) hR0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have b0 := hy 0; have b1 := hy 1; have b2 := hy 2
        nlinarith
      have hc1 : ContDiffOn ℝ 1 (hivField Λ β_h σ₁ μ μ_h) (ODE.boxCube (Fin 3) (-R) R) :=
        ((contDiff_hivField Λ β_h σ₁ μ μ_h).of_le le_top).contDiffOn
      obtain ⟨K, hK⟩ :=
        hc1.exists_lipschitzOnWith one_ne_zero (ODE.convex_boxCube (Fin 3) (-R) R) hcube_compact
      let w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
        fun y ↦ hivField Λ β_h σ₁ μ μ_h (ODE.clampCube hlu y)
      have hw_lip : ∀ y z, ‖w y - w z‖ ≤ (K : ℝ) * ‖y - z‖ := fun y z ↦ by
        have h1 := hK.dist_le_mul (ODE.clampCube hlu y) (ODE.clampCube_mem_boxCube hlu y)
          (ODE.clampCube hlu z) (ODE.clampCube_mem_boxCube hlu z)
        have h2 := (ODE.lipschitzWith_one_clampCube hlu).dist_le_mul y z
        simp only [dist_eq_norm, NNReal.coe_one, one_mul] at h1 h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
      refine ODE.mem_nonnegOrthant_of_inward (v := fun _ ↦ w) (L := K) hx.continuousOn
        (fun t ht ↦ ?_) (by rw [hx.apply_zero]; exact hx₀_nn)
        (fun _ _ y z ↦ hw_lip y z) (fun _ _ y hy i hyi ↦ ?_)
      · have hcl : ODE.clampCube hlu (x t) = x t :=
          ODE.clampCube_eq_self hlu (hx_box t (Ioo_subset_Icc_self ht))
        simpa [w, hcl] using hx.hasDerivAt ht
      · have hcl_nn : ∀ j : Fin 3, 0 ≤ ODE.clampCube hlu y j := fun j ↦ by
          rw [ODE.clampCube_apply, Set.coe_projIcc]
          exact le_max_of_le_right (le_min (by linarith) (hy j))
        have hcl_i : ODE.clampCube hlu y i = 0 := by
          rw [ODE.clampCube_apply, Set.coe_projIcc, hyi, min_eq_right (by linarith),
            max_eq_right (by linarith)]
        fin_cases i
        · have h0 : ODE.clampCube hlu y 0 = 0 := hcl_i
          change 0 ≤ hivField Λ β_h σ₁ μ μ_h (ODE.clampCube hlu y) 0
          rw [hivField_apply_zero, h0]; linarith
        · have h1 : ODE.clampCube hlu y 1 = 0 := hcl_i
          change 0 ≤ hivField Λ β_h σ₁ μ μ_h (ODE.clampCube hlu y) 1
          rw [hivField_apply_one, h1]; linarith
        · have h2 : ODE.clampCube hlu y 2 = 0 := hcl_i
          change 0 ≤ hivField Λ β_h σ₁ μ μ_h (ODE.clampCube hlu y) 2
          rw [hivField_apply_two, h2]
          linarith [mul_nonneg hσ₁ (hcl_nn 1)]
  intro t ht
  refine mem_hivOmega_iff.mpr ⟨hnonneg t ht, ?_⟩
  let z : ℝ → ℝ := fun s ↦ x s 0 + x s 1 + x s 2 - Λ / μ
  have hz_cont : ContinuousOn z (Icc 0 T) := by
    have hp (i : Fin 3) : ContinuousOn (fun s ↦ x s i) (Icc 0 T) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
        hx.continuousOn
    fun_prop
  have hz_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt z (Λ - μ * (x s 0 + x s 1 + x s 2) - μ_h * x s 2) (Ici s) s := by
    intro s hs
    have hd := hx.hasDerivWithinAt_Ici hs
    have hd_coord (i : Fin 3) :
        HasDerivWithinAt (fun r ↦ x r i) (hivField Λ β_h σ₁ μ μ_h (x s) i) (Ici s) s :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
        s hd
    refine ((((hd_coord 0).add (hd_coord 1)).add (hd_coord 2)).sub_const (Λ / μ)).congr_deriv ?_
    simp; ring
  have hz_le : ∀ s ∈ Ico 0 T,
      Λ - μ * (x s 0 + x s 1 + x s 2) - μ_h * x s 2 ≤ -μ * z s := fun s hs ↦ by
    have hs2 : 0 ≤ x s 2 := hnonneg s (Ico_subset_Icc_self hs) 2
    have hmul : 0 ≤ μ_h * x s 2 := mul_nonneg hμ_h hs2
    have hid : Λ - μ * (x s 0 + x s 1 + x s 2) = -μ * z s := by
      dsimp [z]; field_simp [hμ.ne']; ring
    linarith
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hz_cont hz_deriv hz_le ht
  have hz0 : z 0 ≤ 0 := by
    dsimp [z]; rw [hx.apply_zero]
    linarith [(mem_hivOmega_iff.mp hx₀).2]
  have hexp_nonpos : z 0 * Real.exp (-μ * (t - 0)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hz0 (Real.exp_pos _).le
  rw [← neg_mul] at hbound
  dsimp [z] at hbound hexp_nonpos
  linarith

/-- The biological region `hivOmega Λ μ` is positively invariant under `hivField Λ β_h σ₁ μ μ_h`
whenever `0 ≤ Λ`, `0 ≤ σ₁`, `0 < μ`, and `0 ≤ μ_h`. -/
theorem isPositivelyInvariant_hivOmega {Λ β_h σ₁ μ μ_h : ℝ}
    (hΛ : 0 ≤ Λ) (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h) :
    ODE.IsPositivelyInvariant (hivField Λ β_h σ₁ μ μ_h) (hivOmega Λ μ) :=
  fun _ hx hx0 t ht ↦ localSol_mem_hivOmega hΛ hσ₁ hμ hμ_h (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

/-- Every initial state `x₀ ∈ hivOmega Λ μ` admits a unique global forward ODE trajectory on
`[0, ∞)` remaining in `hivOmega Λ μ` for all `t ≥ 0`. -/
theorem existsUnique_globalForwardODESol_hivField {Λ β_h σ₁ μ μ_h : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hΛ : 0 ≤ Λ) (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h)
    (hx₀ : x₀ ∈ hivOmega Λ μ) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (hivField Λ β_h σ₁ μ μ_h) univ x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ hivOmega Λ μ) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsGlobalForwardODESol (hivField Λ β_h σ₁ μ μ_h) univ x₀ y → EqOn y x (Ici 0) :=
  ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_hivField Λ β_h σ₁ μ μ_h) (isCompact_hivOmega Λ μ) (subset_univ _) hx₀
    (fun _ _ _ hx ↦ localSol_mem_hivOmega hΛ hσ₁ hμ hμ_h hx hx₀)

/-! ### 2. Next-Generation Matrices and Spectral Radius -/

/-- Determinant of the HIV/AIDS next-generation transition matrix `hivVMatrix`. -/
theorem det_hivVMatrix (σ₁ μ μ_h : ℝ) :
    (hivVMatrix σ₁ μ μ_h).det = (σ₁ + μ) * (μ_h + μ) := by
  rw [hivVMatrix_def, Matrix.det_fin_two]
  simp

/-- The HIV/AIDS transition matrix `hivVMatrix σ₁ μ μ_h` has nonzero determinant whenever
`σ₁ + μ ≠ 0` and `μ_h + μ ≠ 0`. -/
theorem det_hivVMatrix_ne_zero {σ₁ μ μ_h : ℝ} (hσμ : σ₁ + μ ≠ 0) (hμh : μ_h + μ ≠ 0) :
    (hivVMatrix σ₁ μ μ_h).det ≠ 0 := by
  rw [det_hivVMatrix]
  exact mul_ne_zero hσμ hμh

private lemma inv_hivVMatrix {σ₁ μ μ_h : ℝ} (hσμ : σ₁ + μ ≠ 0) (hμh : μ_h + μ ≠ 0) :
    (hivVMatrix σ₁ μ μ_h)⁻¹ =
      Matrix.of ![![(σ₁ + μ)⁻¹, 0], ![σ₁ / ((σ₁ + μ) * (μ_h + μ)), (μ_h + μ)⁻¹]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hivVMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, hσμ, hμh]
  field_simp [hσμ, hμh]; ring

/-- Explicit next-generation matrix product `F * V⁻¹` for the HIV/AIDS submodel. -/
theorem hivFMatrix_mul_inv_hivVMatrix {Λ β_h σ₁ μ μ_h : ℝ}
    (hσμ : σ₁ + μ ≠ 0) (hμh : μ_h + μ ≠ 0) :
    hivFMatrix Λ β_h μ * (hivVMatrix σ₁ μ μ_h)⁻¹ =
      Matrix.of ![![hivRh Λ β_h σ₁ μ, 0], ![0, 0]] := by
  rw [inv_hivVMatrix hσμ hμh, hivFMatrix_def, hivRh_def]
  ext i j
  fin_cases i <;> fin_cases j
  · dsimp [Matrix.mul_apply]; rw [Fin.sum_univ_two]; dsimp; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Characteristic polynomial of the complexified HIV/AIDS next-generation matrix `F * V⁻¹`. -/
theorem charpoly_hivNextGen {Λ β_h σ₁ μ μ_h : ℝ}
    (hσμ : σ₁ + μ ≠ 0) (hμh : μ_h + μ ≠ 0) :
    ((hivFMatrix Λ β_h μ * (hivVMatrix σ₁ μ μ_h)⁻¹).map Complex.ofReal).charpoly =
      X * (X - C (hivRh Λ β_h σ₁ μ : ℂ)) := by
  rw [hivFMatrix_mul_inv_hivVMatrix hσμ hμh, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  dsimp
  simp only [add_zero, mul_zero, sub_zero, map_zero]
  ring

/-- The eigenvalues of the complexified HIV/AIDS next-generation matrix `F * V⁻¹` are precisely
`0` and `hivRh Λ β_h σ₁ μ`. -/
theorem eval_charpoly_hivNextGen_eq_zero_iff {Λ β_h σ₁ μ μ_h : ℝ}
    (hσμ : σ₁ + μ ≠ 0) (hμh : μ_h + μ ≠ 0) (z : ℂ) :
    ((hivFMatrix Λ β_h μ * (hivVMatrix σ₁ μ μ_h)⁻¹).map Complex.ofReal).charpoly.eval z = 0 ↔
      z = 0 ∨ z = (hivRh Λ β_h σ₁ μ : ℂ) := by
  rw [charpoly_hivNextGen hσμ hμh, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]

private lemma spectrum_rankOne_upperLeft (r : ℂ) :
    spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of ![![r, (0 : ℂ)], ![0, 0]])) =
      {0, r} := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![r, 0], ![0, 0]]
  change spectrum ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) = {0, r}
  rw [AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) A]
  ext z
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - A).det = (z - r) * z := by
    rw [Matrix.det_fin_two]
    simp [A, Algebra.algebraMap_eq_smul_one]
  rw [hdet, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]

/-- Spectral radius identity `ρ(F * V⁻¹) = R_h` for the complexified Euclidean operator of the
HIV/AIDS next-generation matrix. -/
theorem spectralRadius_hivNextGen {Λ β_h σ₁ μ μ_h : ℝ}
    (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β_h) (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h) :
    spectralRadius ℂ
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((hivFMatrix Λ β_h μ * (hivVMatrix σ₁ μ μ_h)⁻¹).map Complex.ofReal)) =
      ENNReal.ofReal (hivRh Λ β_h σ₁ μ) := by
  have hσμ : σ₁ + μ ≠ 0 := by linarith
  have hμh : μ_h + μ ≠ 0 := by linarith
  have hRh_nn : 0 ≤ hivRh Λ β_h σ₁ μ := by
    rw [hivRh_def]
    exact mul_nonneg (div_nonneg hβ (by linarith)) (div_nonneg hΛ hμ.le)
  have hmap : ((hivFMatrix Λ β_h μ * (hivVMatrix σ₁ μ μ_h)⁻¹).map Complex.ofReal) =
      Matrix.of ![![(hivRh Λ β_h σ₁ μ : ℂ), 0], ![0, 0]] := by
    rw [hivFMatrix_mul_inv_hivVMatrix hσμ hμh]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmap, spectralRadius_eq_of_unital, spectrum_rankOne_upperLeft]
  simp only [iSup_insert, iSup_singleton, nnNorm_zero, ENNReal.coe_zero, max_eq_right, zero_le]
  rw [Complex.nnNorm_real, Real.nnNorm_of_nonneg hRh_nn, ENNReal.ofReal,
    Real.toNNReal_of_nonneg hRh_nn]

/-! ### 3. Classification of Equilibria -/

/-- The disease-free point `hivDFE Λ μ` is an equilibrium of `hivField` whenever `μ ≠ 0`. -/
theorem hivField_hivDFE {Λ β_h σ₁ μ μ_h : ℝ} (hμ : μ ≠ 0) :
    hivField Λ β_h σ₁ μ μ_h (hivDFE Λ μ) = 0 := by
  ext i
  fin_cases i <;> simp [mul_div_cancel₀ _ hμ]

/-- The disease-free equilibrium `hivDFE Λ μ` belongs to `hivOmega Λ μ` for `0 ≤ Λ` and `0 < μ`. -/
theorem hivDFE_mem_hivOmega {Λ μ : ℝ} (hΛ : 0 ≤ Λ) (hμ : 0 < μ) :
    hivDFE Λ μ ∈ hivOmega Λ μ := by
  rw [mem_hivOmega_iff]
  refine ⟨fun i ↦ ?_, by simp⟩
  fin_cases i <;> simp [div_nonneg hΛ hμ.le]

/-- The endemic point `hivEndemic Λ β_h σ₁ μ μ_h` is an equilibrium of `hivField` whenever
`β_h ≠ 0`, `σ₁ + μ ≠ 0`, `μ ≠ 0`, and `μ_h + μ ≠ 0`. -/
theorem hivField_hivEndemic {Λ β_h σ₁ μ μ_h : ℝ}
    (hβ : β_h ≠ 0) (hσμ : σ₁ + μ ≠ 0) (hμ : μ ≠ 0) (hμh : μ_h + μ ≠ 0) :
    hivField Λ β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h) = 0 := by
  rw [hivField_def, hivEndemic_def, hivRh_def]
  ext i
  fin_cases i
  · dsimp; field_simp [hβ, hσμ, hμ]; ring
  · dsimp; field_simp [hβ]; ring
  · dsimp; field_simp [hβ, hμh]; ring

/-- When `1 < hivRh Λ β_h σ₁ μ`, the endemic equilibrium `hivEndemic` lies in `hivOmega Λ μ` and
all three of its coordinates are strictly positive. -/
theorem hivEndemic_mem_hivOmega {Λ β_h σ₁ μ μ_h : ℝ}
    (hβ : 0 < β_h) (hσ₁ : 0 < σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h)
    (hRh : 1 < hivRh Λ β_h σ₁ μ) :
    hivEndemic Λ β_h σ₁ μ μ_h ∈ hivOmega Λ μ ∧
      0 < hivEndemic Λ β_h σ₁ μ μ_h 0 ∧
      0 < hivEndemic Λ β_h σ₁ μ μ_h 1 ∧
      0 < hivEndemic Λ β_h σ₁ μ μ_h 2 := by
  have h0 : 0 < hivEndemic Λ β_h σ₁ μ μ_h 0 := by
    rw [hivEndemic_apply_zero]; positivity
  have h1 : 0 < hivEndemic Λ β_h σ₁ μ μ_h 1 := by
    rw [hivEndemic_apply_one]; exact mul_pos (div_pos hμ hβ) (sub_pos.mpr hRh)
  have h2 : 0 < hivEndemic Λ β_h σ₁ μ μ_h 2 := by
    rw [hivEndemic_apply_two]
    exact mul_pos (div_pos (mul_pos hμ hσ₁) (mul_pos hβ (by linarith))) (sub_pos.mpr hRh)
  refine ⟨mem_hivOmega_iff.mpr ⟨fun i ↦ ?_, ?_⟩, h0, h1, h2⟩
  · fin_cases i
    · exact h0.le
    · exact h1.le
    · exact h2.le
  · have heq := hivField_hivEndemic (Λ := Λ) (σ₁ := σ₁) (μ_h := μ_h)
      hβ.ne' (by linarith) hμ.ne' (by linarith)
    have h0eq : hivField Λ β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h) 0 = 0 := by rw [heq]; rfl
    have h1eq : hivField Λ β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h) 1 = 0 := by rw [heq]; rfl
    have h2eq : hivField Λ β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h) 2 = 0 := by rw [heq]; rfl
    simp only [hivField_apply_zero, hivField_apply_one, hivField_apply_two] at h0eq h1eq h2eq
    let e := hivEndemic Λ β_h σ₁ μ μ_h
    have hsum : μ * (e 0 + e 1 + e 2) = Λ - μ_h * e 2 := by linarith
    have hle : μ * (e 0 + e 1 + e 2) ≤ Λ := by linarith [mul_nonneg hμ_h h2.le]
    rwa [le_div_iff₀ hμ, mul_comm]

/-- Complete algebraic classification of equilibria of `hivField Λ β_h σ₁ μ μ_h`. -/
theorem hivField_eq_zero_iff {Λ β_h σ₁ μ μ_h : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hβ : β_h ≠ 0) (hσμ : σ₁ + μ ≠ 0) (hμ : μ ≠ 0) (hμh : μ_h + μ ≠ 0) :
    hivField Λ β_h σ₁ μ μ_h x = 0 ↔
      x = hivDFE Λ μ ∨ x = hivEndemic Λ β_h σ₁ μ μ_h := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have h0 : Λ - β_h * x 1 * x 0 - μ * x 0 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hx
    have h1 : β_h * x 1 * x 0 - (σ₁ + μ) * x 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hx
    have h2 : σ₁ * x 1 - (μ_h + μ) * x 2 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hx
    have hfac : x 1 * (β_h * x 0 - (σ₁ + μ)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hx1 | hx0_eq
    · left
      have hx0 : x 0 = Λ / μ := by
        rw [eq_div_iff hμ]; rw [hx1] at h0; linarith
      have hx2 : x 2 = 0 := by
        rw [hx1] at h2
        exact (mul_eq_zero.mp (show (μ_h + μ) * x 2 = 0 by linarith)).resolve_left hμh
      ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · right
      have hx0 : x 0 = (σ₁ + μ) / β_h := by
        rw [eq_div_iff hβ]; linarith
      have hx1 : x 1 = (μ / β_h) * (hivRh Λ β_h σ₁ μ - 1) := by
        rw [hivRh_def]
        have hlin : (σ₁ + μ) * x 1 = Λ - μ * ((σ₁ + μ) / β_h) := by
          have : β_h * x 1 * x 0 = (σ₁ + μ) * x 1 := by
            calc β_h * x 1 * x 0 = x 1 * (β_h * x 0) := by ring
              _ = x 1 * (σ₁ + μ) := by rw [sub_eq_zero.mp hx0_eq]
              _ = (σ₁ + μ) * x 1 := by ring
          rw [← hx0]; linarith
        apply mul_left_cancel₀ hσμ
        rw [hlin]
        field_simp [hβ, hσμ, hμ]
      have hx2 : x 2 = (μ * σ₁ / (β_h * (μ_h + μ))) * (hivRh Λ β_h σ₁ μ - 1) := by
        apply mul_left_cancel₀ hμh
        have hlin : (μ_h + μ) * x 2 = σ₁ * x 1 := by linarith
        rw [hlin, hx1]
        field_simp [hβ, hμh]
      ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · rintro (rfl | rfl)
    · exact hivField_hivDFE hμ
    · exact hivField_hivEndemic hβ hσμ hμ hμh

/-- When `hivRh Λ β_h σ₁ μ ≤ 1`, the disease-free equilibrium `hivDFE Λ μ` is the unique
equilibrium of `hivField` inside `hivOmega Λ μ`. -/
theorem hivField_eq_zero_in_hivOmega_iff {Λ β_h σ₁ μ μ_h : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hΛ : 0 ≤ Λ) (hβ : 0 < β_h) (hσ₁ : 0 < σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h)
    (hRh : hivRh Λ β_h σ₁ μ ≤ 1) :
    x ∈ hivOmega Λ μ ∧ hivField Λ β_h σ₁ μ μ_h x = 0 ↔ x = hivDFE Λ μ := by
  refine ⟨fun ⟨hxΩ, hx0⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (hivField_eq_zero_iff hβ.ne' (by linarith) hμ.ne' (by linarith)).mp hx0 with rfl | rfl
    · rfl
    · have hnn1 : 0 ≤ (μ / β_h) * (hivRh Λ β_h σ₁ μ - 1) := by
        simpa using (mem_hivOmega_iff.mp hxΩ).1 1
      have hRh_eq : hivRh Λ β_h σ₁ μ = 1 := by
        have hge : 0 ≤ hivRh Λ β_h σ₁ μ - 1 :=
          nonneg_of_mul_nonneg_right hnn1 (div_pos hμ hβ)
        linarith
      have hS_eq : (σ₁ + μ) / β_h = Λ / μ := by
        rw [hivRh_def] at hRh_eq
        have hσμ : σ₁ + μ ≠ 0 := by linarith
        field_simp [hβ.ne', hσμ, hμ.ne'] at hRh_eq ⊢
        linarith
      ext i; fin_cases i <;> simp [hRh_eq, hS_eq]
  · subst h
    exact ⟨hivDFE_mem_hivOmega hΛ hμ, hivField_hivDFE hμ.ne'⟩

/-! ### 4. Jacobian Characteristic Polynomials and Spectral Stability -/

/-- Factored characteristic polynomial of `hivJacobian` at `hivDFE Λ μ`. -/
theorem charpoly_hivJacobian_hivDFE {Λ β_h σ₁ μ μ_h : ℝ} (hσμ : σ₁ + μ ≠ 0) :
    (hivJacobian β_h σ₁ μ μ_h (hivDFE Λ μ)).charpoly =
      (X + C μ) * (X - C ((σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1))) * (X + C (μ_h + μ)) := by
  rw [Matrix.charpoly_fin_three]
  have hr : β_h * (Λ / μ) - (σ₁ + μ) = (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1) := by
    rw [hivRh_def]; field_simp [hσμ]
  have h2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  set r : ℝ := (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1)
  have htr : (hivJacobian β_h σ₁ μ μ_h (hivDFE Λ μ)).trace = -μ + r - (μ_h + μ) := by
    rw [hivJacobian_def, Matrix.trace, Fin.sum_univ_three]
    dsimp [Matrix.diag]
    rw [h2, hivDFE_apply_zero, hivDFE_apply_one, hr]
    ring
  have hmin : (hivJacobian β_h σ₁ μ μ_h (hivDFE Λ μ)).principalMinorSum 2 =
      (-μ) * r + (-μ) * (-(μ_h + μ)) + r * (-(μ_h + μ)) := by
    rw [Matrix.principalMinorSum_two_fin_three, hivJacobian_def]
    dsimp
    rw [h2, hivDFE_apply_zero, hivDFE_apply_one, hr]
    ring
  have hdet : (hivJacobian β_h σ₁ μ μ_h (hivDFE Λ μ)).det = (-μ) * r * (-(μ_h + μ)) := by
    rw [Matrix.det_fin_three, hivJacobian_def]
    dsimp
    rw [h2, hivDFE_apply_zero, hivDFE_apply_one, hr]
    ring
  rw [htr, hmin, hdet]
  simp only [map_add, map_sub, map_mul, map_neg]
  ring

/-- Factored characteristic polynomial of `hivJacobian` at `hivEndemic Λ β_h σ₁ μ μ_h`. -/
theorem charpoly_hivJacobian_hivEndemic {Λ β_h σ₁ μ μ_h : ℝ} (hβ : β_h ≠ 0) :
    (hivJacobian β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h)).charpoly =
      (X + C (μ_h + μ)) *
        (X ^ 2 + C (μ * hivRh Λ β_h σ₁ μ) * X +
          C (μ * (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1))) := by
  rw [Matrix.charpoly_fin_three]
  have h0 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 0 = a := fun _ _ _ ↦ rfl
  have h1 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 1 = b := fun _ _ _ ↦ rfl
  have h2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  set r : ℝ := hivRh Λ β_h σ₁ μ
  have he0 : β_h * ((σ₁ + μ) / β_h) = σ₁ + μ := mul_div_cancel₀ _ hβ
  have he0' : -β_h * ((σ₁ + μ) / β_h) = -(σ₁ + μ) := by linarith
  have he1 : β_h * ((μ / β_h) * (r - 1)) = μ * (r - 1) := by
    field_simp [hβ]
  have htr : (hivJacobian β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h)).trace =
      -(μ * r) - (μ_h + μ) := by
    rw [hivJacobian_def, Matrix.trace, Fin.sum_univ_three]
    dsimp [Matrix.diag]
    rw [h2, hivEndemic_apply_zero, hivEndemic_apply_one,
      show hivRh Λ β_h σ₁ μ = r from rfl, he0, he1]
    ring
  have hmin : (hivJacobian β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h)).principalMinorSum 2 =
      μ * (σ₁ + μ) * (r - 1) + (μ_h + μ) * (μ * r) := by
    rw [Matrix.principalMinorSum_two_fin_three, hivJacobian_def]
    dsimp
    rw [h0, h1, h2, hivEndemic_apply_zero, hivEndemic_apply_one,
      show hivRh Λ β_h σ₁ μ = r from rfl, he0, he0', he1]
    ring
  have hdet : (hivJacobian β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h)).det =
      -(μ_h + μ) * (μ * (σ₁ + μ) * (r - 1)) := by
    rw [Matrix.det_fin_three, hivJacobian_def]
    dsimp
    rw [h0, h1, h2, hivEndemic_apply_zero, hivEndemic_apply_one,
      show hivRh Λ β_h σ₁ μ = r from rfl, he0, he0', he1]
    ring
  rw [htr, hmin, hdet]
  simp only [map_add, map_sub, map_mul, map_neg]
  ring

/-- Printed upper-left `2 × 2` Jacobian block `\mathbf{J}_{11}(\mathbf{E}_h^*)` at
`Template3.tex:394-398`, which writes `(1, 0)` entry `μ * \mathcal{R}_h` instead of
`β_h * I_h^* = μ * (\mathcal{R}_h - 1)`. -/
noncomputable def hivEndemicJ11Printed (Λ β_h σ₁ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(μ * hivRh Λ β_h σ₁ μ), -(σ₁ + μ)], ![μ * hivRh Λ β_h σ₁ μ, 0]]

/-- Defining matrix formula for `hivEndemicJ11Printed`. -/
theorem hivEndemicJ11Printed_def (Λ β_h σ₁ μ : ℝ) :
    hivEndemicJ11Printed Λ β_h σ₁ μ =
      Matrix.of ![![-(μ * hivRh Λ β_h σ₁ μ), -(σ₁ + μ)],
        ![μ * hivRh Λ β_h σ₁ μ, 0]] := by
  rfl

/-- Strictly positive parameter counterexample (`1 < hivRh`) refuting the printed
`\mathbf{J}_{11}(\mathbf{E}_h^*)` block (`Template3.tex:394-398`): the `(1, 0)` entry of
`hivEndemicJ11Printed` disagrees with `hivJacobian` at `hivEndemic`, and its factored
characteristic polynomial disagrees with `charpoly_hivJacobian_hivEndemic`. -/
theorem exists_hivEndemicJ11Printed_counterexample :
    ∃ Λ β_h σ₁ μ μ_h : ℝ, 0 < Λ ∧ 0 < β_h ∧ 0 < σ₁ ∧ 0 < μ ∧ 0 < μ_h ∧
      1 < hivRh Λ β_h σ₁ μ ∧
      hivJacobian β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h) 1 0 ≠
        hivEndemicJ11Printed Λ β_h σ₁ μ 1 0 ∧
      (X + C (μ_h + μ)) * (hivEndemicJ11Printed Λ β_h σ₁ μ).charpoly ≠
        (hivJacobian β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h)).charpoly := by
  have hRh : (1 : ℝ) < hivRh 2 2 1 1 := by rw [hivRh_def]; norm_num
  refine ⟨2, 2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hRh, ?_, ?_⟩
  · simp only [hivJacobian_def, hivEndemicJ11Printed_def, hivEndemic_apply_one, hivRh_def]
    norm_num
  · intro heq
    have heval := congrArg (Polynomial.eval 0) heq
    rw [charpoly_hivJacobian_hivEndemic (by norm_num : (2 : ℝ) ≠ 0),
      hivEndemicJ11Printed_def, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] at heval
    dsimp at heval
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, hivRh_def] at heval
    norm_num at heval

/-- When `hivRh Λ β_h σ₁ μ < 1`, the Jacobian matrix at `hivDFE Λ μ` is Hurwitz stable. -/
theorem isHurwitzStable_hivJacobian_hivDFE {Λ β_h σ₁ μ μ_h : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h) (hRh : hivRh Λ β_h σ₁ μ < 1) :
    (hivJacobian β_h σ₁ μ μ_h (hivDFE Λ μ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_hivJacobian_hivDFE (by linarith)] at hz
  simp only [map_mul, aeval_add, aeval_sub, aeval_X, aeval_C, mul_eq_zero] at hz
  rcases hz with (hz1 | hz2) | hz3
  · have hre : z.re + μ = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz1
    linarith
  · have hre : z.re - (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1) = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz2
    nlinarith [mul_neg_of_pos_of_neg (show 0 < σ₁ + μ by linarith) (sub_neg.mpr hRh)]
  · have hre : z.re + (μ_h + μ) = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz3
    linarith

/-- When `hivRh Λ β_h σ₁ μ ≠ 1`, the Jacobian matrix at `hivDFE Λ μ` is spectrally hyperbolic. -/
theorem isSpectrallyHyperbolic_hivJacobian_hivDFE {Λ β_h σ₁ μ μ_h : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h) (hRh : hivRh Λ β_h σ₁ μ ≠ 1) :
    (hivJacobian β_h σ₁ μ μ_h (hivDFE Λ μ)).IsSpectrallyHyperbolic := by
  rw [Matrix.isSpectrallyHyperbolic_iff]
  intro z hz
  rw [charpoly_hivJacobian_hivDFE (by linarith)] at hz
  simp only [map_mul, aeval_add, aeval_sub, aeval_X, aeval_C, mul_eq_zero] at hz
  rcases hz with (hz1 | hz2) | hz3
  · have hre : z.re + μ = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz1
    linarith
  · have hre : z.re - (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1) = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz2
    intro h0
    exact mul_ne_zero (by linarith : σ₁ + μ ≠ 0) (sub_ne_zero.mpr hRh) (by linarith)
  · have hre : z.re + (μ_h + μ) = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz3
    linarith

/-- When `1 < hivRh Λ β_h σ₁ μ`, the Jacobian matrix at `hivEndemic` is Hurwitz stable. -/
theorem isHurwitzStable_hivJacobian_hivEndemic {Λ β_h σ₁ μ μ_h : ℝ}
    (hβ : 0 < β_h) (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h)
    (hRh : 1 < hivRh Λ β_h σ₁ μ) :
    (hivJacobian β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_hivJacobian_hivEndemic hβ.ne'] at hz
  simp only [map_mul, aeval_add, map_pow, aeval_X, aeval_C, mul_eq_zero] at hz
  rcases hz with hz1 | hz2
  · have hre : z.re + (μ_h + μ) = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz1
    linarith
  · exact (ODE.forall_re_neg_of_quadratic_iff
      (μ * hivRh Λ β_h σ₁ μ) (μ * (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1))).mpr
      ⟨mul_pos hμ (zero_lt_one.trans hRh),
        mul_pos (mul_pos hμ (by linarith)) (sub_pos.mpr hRh)⟩ z
      (by simpa [Algebra.algebraMap_eq_smul_one] using hz2)

/-! ### 5. Lyapunov Function and Planar Dulac Divergence -/

/-- Linear Lyapunov function `V(S, I_h, A) = I_h / (σ₁ + μ)` around the disease-free equilibrium
of the HIV/AIDS submodel. -/
noncomputable def hivLyapunovDFE (σ₁ μ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 1 / (σ₁ + μ)

/-- Defining formula for `hivLyapunovDFE`. -/
theorem hivLyapunovDFE_def (σ₁ μ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hivLyapunovDFE σ₁ μ x = x 1 / (σ₁ + μ) := by rfl

@[simp] theorem hivLyapunovDFE_hivDFE (Λ σ₁ μ : ℝ) :
    hivLyapunovDFE σ₁ μ (hivDFE Λ μ) = 0 := by
  simp [hivLyapunovDFE_def]

/-- Orbital derivative bound `(hivField x) 1 / (σ₁ + μ) ≤ (hivRh - 1) * x 1 ≤ 0` for
`hivLyapunovDFE` on `hivOmega Λ μ` when `hivRh Λ β_h σ₁ μ ≤ 1`. -/
theorem hivField_one_div_le_of_mem_hivOmega {Λ β_h σ₁ μ μ_h : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hβ : 0 ≤ β_h) (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ)
    (hRh : hivRh Λ β_h σ₁ μ ≤ 1) (hx : x ∈ hivOmega Λ μ) :
    hivField Λ β_h σ₁ μ μ_h x 1 / (σ₁ + μ) ≤ (hivRh Λ β_h σ₁ μ - 1) * x 1 ∧
      (hivRh Λ β_h σ₁ μ - 1) * x 1 ≤ 0 := by
  rw [mem_hivOmega_iff] at hx
  rcases hx with ⟨hnn, hsum⟩
  have hx0_le : x 0 ≤ Λ / μ := by linarith [hnn 1, hnn 2]
  have hx1_nn : 0 ≤ x 1 := hnn 1
  have hσμ_pos : 0 < σ₁ + μ := by linarith
  refine ⟨?_, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hRh) hx1_nn⟩
  rw [hivField_apply_one, div_le_iff₀ hσμ_pos]
  have hmul : β_h * x 1 * x 0 ≤ β_h * x 1 * (Λ / μ) :=
    mul_le_mul_of_nonneg_left hx0_le (mul_nonneg hβ hx1_nn)
  have hid : (hivRh Λ β_h σ₁ μ - 1) * x 1 * (σ₁ + μ) =
      β_h * x 1 * (Λ / μ) - (σ₁ + μ) * x 1 := by
    rw [hivRh_def]; field_simp [hσμ_pos.ne']
  linarith

/-- Quasi-steady planar reduction `(S', A')` of the HIV/AIDS submodel obtained by substituting
`I_h = ((μ_h + μ) / σ₁) * A`. -/
noncomputable def hivPlanarField (Λ β_h σ₁ μ μ_h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Λ - β_h * ((μ_h + μ) / σ₁) * p.1 * p.2 - μ * p.1,
   β_h * p.2 * p.1 - (σ₁ + μ) * p.2)

/-- Defining formula for `hivPlanarField`. -/
theorem hivPlanarField_def (Λ β_h σ₁ μ μ_h : ℝ) (p : ℝ × ℝ) :
    hivPlanarField Λ β_h σ₁ μ μ_h p =
      (Λ - β_h * ((μ_h + μ) / σ₁) * p.1 * p.2 - μ * p.1,
       β_h * p.2 * p.1 - (σ₁ + μ) * p.2) := by rfl

/-- Reciprocal Dulac multiplier `φ(S, A) = 1 / (S * A)` on the positive quadrant. -/
noncomputable def hivDulacMultiplier (S A : ℝ) : ℝ :=
  1 / (S * A)

/-- Defining formula for `hivDulacMultiplier`. -/
theorem hivDulacMultiplier_def (S A : ℝ) :
    hivDulacMultiplier S A = 1 / (S * A) := by rfl

/-- Dulac divergence identity `∇ · (φ X) = -Λ / (A * S ^ 2) < 0` on the positive quadrant
`0 < S`, `0 < A` for `0 < Λ`. -/
theorem planarDivergence_hivDulac_hivPlanarField {Λ β_h σ₁ μ μ_h S A : ℝ}
    (hΛ : 0 < Λ) (hS : 0 < S) (hA : 0 < A) :
    ODE.planarDivergence
        (fun s a ↦ hivDulacMultiplier s a * (hivPlanarField Λ β_h σ₁ μ μ_h (s, a)).1)
        (fun s a ↦ hivDulacMultiplier s a * (hivPlanarField Λ β_h σ₁ μ μ_h (s, a)).2) S A =
      -Λ / (A * S ^ 2) ∧
    -Λ / (A * S ^ 2) < 0 := by
  let u : ℝ → ℝ → ℝ := fun s a ↦ s * a
  let f0 : ℝ → ℝ → ℝ := fun s a ↦ Λ - β_h * ((μ_h + μ) / σ₁) * s * a - μ * s
  let g0 : ℝ → ℝ → ℝ := fun s a ↦ β_h * a * s - (σ₁ + μ) * a
  have hu0 : u S A ≠ 0 := mul_ne_zero hS.ne' hA.ne'
  have hux : HasDerivAt (fun s ↦ u s A) A S :=
    ((hasDerivAt_id' S).mul_const A).congr_deriv (by ring)
  have huy : HasDerivAt (fun a ↦ u S a) S A :=
    ((hasDerivAt_id' A).const_mul S).congr_deriv (by ring)
  have hfx : HasDerivAt (fun s ↦ f0 s A) (-(β_h * ((μ_h + μ) / σ₁) * A) - μ) S := by
    have h1 := ((hasDerivAt_id' S).const_mul (β_h * ((μ_h + μ) / σ₁))).mul_const A
    have h2 := (hasDerivAt_id' S).const_mul μ
    exact (((hasDerivAt_const S Λ).sub h1).sub h2).congr_deriv (by ring)
  have hgy : HasDerivAt (fun a ↦ g0 S a) (β_h * S - (σ₁ + μ)) A := by
    have h1 := ((hasDerivAt_id' A).const_mul β_h).mul_const S
    have h2 := (hasDerivAt_id' A).const_mul (σ₁ + μ)
    exact (h1.sub h2).congr_deriv (by ring)
  have hdiv := ODE.planarDivergence_inv_mul_eq (u := u) (f := f0) (g := g0) hux huy hu0 hfx hgy
  simp only [hivDulacMultiplier_def, hivPlanarField_def, one_div]
  refine ⟨hdiv.trans ?_, div_neg_of_neg_of_pos (neg_neg_of_pos hΛ) (mul_pos hA (sq_pos_of_pos hS))⟩
  dsimp [u, f0, g0]
  field_simp [hS.ne', hA.ne']
  ring

end Papers.arxiv_2309_12385
