module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17186.FirstExampleNet
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Taylor

/-!
# Synchronous and Reluctant Bifurcation Branches on the Five-Node Hypernetwork

Formalization of the steady-state bifurcation analysis in Section 2 and Example 3.3 of Sören von
der Gracht, Eddie Nijholt, and Bob Rink, *Higher order interactions lead to "reluctant" synchrony
breaking* (`arXiv:2311.17186v3`), building on `Papers.arxiv-2311.17186.FirstExampleNet`.

## Main declarations

- **General implicit-function-theorem auxiliary branches (`a ≠ 0`)**:
  - `Hypernetwork.exists_auxSyncBranch_of_a_ne_zero`: along any smooth synchronous core branch
    $x(\lambda) = D_0 \lambda + O(\lambda^2)$, the auxiliary equations coincide
    and admit a smooth local solution
    $y(\lambda) = \frac{-3 D_0 (b + c) - d}{a}\lambda + O(\lambda^2)$ (lines 263–277).
  - `Hypernetwork.exists_auxReluctantBranch_of_a_ne_zero`: along any smooth core branch
    $(x_0, x_1, x_2)$ with derivatives $(D_0, D_1, D_2)$ at $0$, the auxiliary equations admit
    smooth local solutions $y_0(\lambda), y_1(\lambda)$ that share the identical first-order slope
    $\frac{-(b + c)(D_0 + D_1 + D_2) - d}{a}\lambda + O(\lambda^2)$, so $y_0(\lambda) -
    y_1(\lambda) = O(\lambda^2)$ automatically agrees to
    first order (lines 279–299).
- **Concrete transcritical realization & exact cubic $O(\lambda^3)$ reluctant synchrony breaking**:
  - `Hypernetwork.firstExWitnessG`, `Hypernetwork.firstExWitnessF`,
    `Hypernetwork.firstExWitnessField`,
    `Hypernetwork.isAdmissibleParamScalarField_firstExWitnessField`.
  - `Hypernetwork.firstExSyncBranch`, `Hypernetwork.firstExReluctantBranch`,
    `Hypernetwork.firstExSyncBranch_equilibrium`, `Hypernetwork.firstExReluctantBranch_equilibrium`,
    `Hypernetwork.firstExReluctantBranch_asymptotics`.
  - `Hypernetwork.exists_reluctantSynchronyBreaking_firstExNet`: main existence theorem proving the
    simultaneous emergence of a synchronous branch `z_sync(λ)` in `firstExPart012Aux` and a
    reluctant branch `z_rel(λ)` whose core coordinates split at first order $O(\lambda)$ with
    pairwise distinct non-zero slopes $(1, -2, -1/2)$ while $y_0(\lambda) - y_1(\lambda) =
    \frac{27}{20}\lambda^3 + O(\lambda^4)$ splits at non-zero cubic order, breaking every
    non-discrete robust synchrony subspace of `firstExNet`.

## Source correspondence

- Section 2 (`\label{firstbranchs}`, and Figure 3, lines 238–339) and Section 3
  Example 3.3 (lines 412–416).

## Formalization Notes

None.
-/

public section

open Filter Asymptotics
open scoped ContDiff Topology

namespace Papers.arxiv_2311_17186.Hypernetwork

/-! ### 1. General IFT Auxiliary Branches (`a ≠ 0`) -/

private theorem scalar_ift_first_order {Φ : ℝ × ℝ → ℝ} {a β : ℝ}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ0 : Φ (0, 0) = 0)
    (hΦ_y : fderiv ℝ Φ (0, 0) (1, 0) = a) (hΦ_lam : fderiv ℝ Φ (0, 0) (0, 1) = β)
    (ha : a ≠ 0) :
    ∃ y : ℝ → ℝ, y 0 = 0 ∧ ContDiffAt ℝ ∞ y 0 ∧
      (∀ᶠ lam in 𝓝 0, Φ (y lam, lam) = 0) ∧
      ((fun lam ↦ y lam - (-β / a) * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) := by
  have hΦ_diff : DifferentiableAt ℝ Φ (0, 0) :=
    (hΦ_smooth.contDiffAt.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
  let F_map : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Φ p, p.2)
  have hF_map_sm : ContDiffAt ℝ ∞ F_map (0, 0) := hΦ_smooth.contDiffAt.prodMk contDiffAt_snd
  let E_tot : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (fderiv ℝ Φ (0, 0) p, p.2)
      map_add' := fun p q ↦ by simp
      map_smul' := fun r p ↦ by simp
      invFun := fun q ↦ ((q.1 - β * q.2) / a, q.2)
      left_inv := fun ⟨u, lam⟩ ↦ by
        have hdecomp : (u, lam) = u • ((1 : ℝ), (0 : ℝ)) + lam • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        have hval : fderiv ℝ Φ (0, 0) (u, lam) = a * u + β * lam := by
          rw [hdecomp, map_add, map_smul, map_smul, hΦ_y, hΦ_lam]; simp [mul_comm]
        ext <;> simp [hval, ha]
      right_inv := fun ⟨w, lam⟩ ↦ by
        have u_def : ((w - β * lam) / a, lam) =
            ((w - β * lam) / a) • ((1 : ℝ), (0 : ℝ)) + lam • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        have hval : fderiv ℝ Φ (0, 0) ((w - β * lam) / a, lam) = w := by
          rw [u_def, map_add, map_smul, map_smul, hΦ_y, hΦ_lam]
          simp only [smul_eq_mul]; field_simp [ha]; ring
        ext <;> simp [hval]
      continuous_toFun := (fderiv ℝ Φ (0, 0)).continuous.prodMk continuous_snd
      continuous_invFun := ((continuous_fst.sub (continuous_const.mul continuous_snd)).div_const
        a).prodMk continuous_snd }
  have hF_fd : HasFDerivAt F_map (E_tot : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 0) :=
    hΦ_diff.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hne_top : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let φ := hF_map_sm.toOpenPartialHomeomorph F_map hF_fd hne_top
  let locInv := hF_map_sm.localInverse hF_fd hne_top
  let y : ℝ → ℝ := fun lam ↦ (locInv (0, lam)).1
  have h0_img : F_map (0, 0) = (0, 0) := by simp [F_map, hΦ0]
  have hy0 : y 0 = 0 := by
    have h := congr_arg Prod.fst (hF_map_sm.localInverse_apply_image hF_fd hne_top)
    change (locInv (F_map (0, 0))).1 = 0 at h
    rwa [h0_img] at h
  have hinv_sm : ContDiffAt ℝ ∞ locInv (0, 0) := by
    have h := hF_map_sm.to_localInverse hF_fd hne_top
    change ContDiffAt ℝ ∞ locInv (F_map (0, 0)) at h
    rwa [h0_img] at h
  have hy_smooth : ContDiffAt ℝ ∞ y 0 :=
    contDiffAt_fst.comp 0 (hinv_sm.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
  have hev_zero : ∀ᶠ lam in 𝓝 0, Φ (y lam, lam) = 0 := by
    have hmem_tgt : ((0 : ℝ), (0 : ℝ)) ∈ φ.target := by
      have h := hF_map_sm.image_mem_toOpenPartialHomeomorph_target hF_fd hne_top
      rwa [h0_img] at h
    have hpre : ContinuousAt (fun lam : ℝ ↦ ((0 : ℝ), lam)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hpre.eventually (φ.open_target.mem_nhds hmem_tgt)] with lam hlam
    have hright : F_map (φ.symm (0, lam)) = (0, lam) := φ.right_inv hlam
    have heq_inv : locInv (0, lam) = φ.symm (0, lam) := rfl
    have h2 : (φ.symm (0, lam)).2 = lam := congr_arg Prod.snd hright
    have h1 : Φ (φ.symm (0, lam)) = 0 := congr_arg Prod.fst hright
    dsimp [y]; rw [heq_inv]
    rwa [← Prod.eta (φ.symm (0, lam)), h2] at h1
  have hy_deriv : HasDerivAt y (-β / a) 0 := by
    let g_curve : ℝ → ℝ × ℝ := fun lam ↦ (y lam, lam)
    have hd_y : DifferentiableAt ℝ y 0 :=
      (hy_smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
    have hcurve : HasDerivAt g_curve (deriv y 0, 1) 0 :=
      HasDerivAt.prodMk hd_y.hasDerivAt (hasDerivAt_id 0)
    have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) (g_curve 0) := by
      have hg0 : g_curve 0 = (0, 0) := by simp [g_curve, hy0]
      rw [hg0]; exact hΦ_diff.hasFDerivAt
    have hcomp : HasDerivAt (fun lam : ℝ ↦ Φ (y lam, lam))
        (fderiv ℝ Φ (0, 0) (deriv y 0, 1)) 0 := hΦ_at.comp_hasDerivAt 0 hcurve
    have hzero_d : HasDerivAt (fun lam : ℝ ↦ Φ (y lam, lam)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_zero
    have hlin_eq : a * deriv y 0 + β = 0 := by
      have huniq := hcomp.unique hzero_d
      have hd_split : (deriv y 0, (1 : ℝ)) =
          (deriv y 0) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hd_split, map_add, map_smul, map_smul, hΦ_y, hΦ_lam] at huniq
      simp only [smul_eq_mul, one_mul] at huniq; linarith
    have hval : deriv y 0 = -β / a := by
      apply mul_left_cancel₀ ha; rw [mul_div_cancel₀ _ ha]; linarith
    exact hval ▸ hd_y.hasDerivAt
  have hy_O2 : ((fun lam ↦ y lam - (-β / a) * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) := by
    have hc2 : ContDiffAt ℝ (2 : ℕ) y 0 := hy_smooth.of_le (by decide)
    obtain ⟨U, hU_mem, hU_cd⟩ := hc2.contDiffOn le_rfl (by simp)
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
    let B := Metric.ball (0 : ℝ) r
    have hconv : Convex ℝ B := convex_ball 0 r
    have h0_B : (0 : ℝ) ∈ B := Metric.mem_ball_self hr_pos
    have hB_nhds : B ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr_pos
    have hcd_B : ContDiffOn ℝ 2 y B := hU_cd.mono hball
    have ho_nhdsW := (taylor_isLittleO hconv h0_B hcd_B).isBigO
    rw [nhdsWithin_eq_nhds.mpr hB_nhds] at ho_nhdsW
    have hud : UniqueDiffOn ℝ B := Metric.isOpen_ball.uniqueDiffOn
    have hd1_eq : iteratedDerivWithin 1 y B 0 = -β / a := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud (hc2.of_le (by norm_num)) h0_B,
        iteratedDeriv_one, hy_deriv.deriv]
    let c2 : ℝ := ((2 : ℕ).factorial : ℝ)⁻¹ * iteratedDerivWithin 2 y B 0
    have hsum : ((fun lam : ℝ ↦ (y lam - taylorWithinEval y 2 B 0 lam) + c2 * lam ^ 2) =O[𝓝 0]
        fun lam : ℝ ↦ lam ^ 2) := by
      have ho' : ((fun lam : ℝ ↦ y lam - taylorWithinEval y 2 B 0 lam) =O[𝓝 0]
          fun lam : ℝ ↦ lam ^ 2) :=
        ho_nhdsW.congr' EventuallyEq.rfl (Eventually.of_forall fun lam ↦ by ring)
      exact ho'.add ((isBigO_refl (fun lam : ℝ ↦ lam ^ 2) (𝓝 0)).const_mul_left c2)
    refine hsum.congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
    simp only [taylor_within_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, iteratedDerivWithin_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      sub_zero, pow_one, Nat.factorial_one, smul_eq_mul, hy0, hd1_eq, c2]
    ring
  exact ⟨y, hy0, hy_smooth, hev_zero, hy_O2⟩

private theorem aux_ift_six_inputs
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ} {a b c d : ℝ}
    {u₀ u₁ u₂ v₀ v₁ v₂ : ℝ → ℝ} {U₀ U₁ U₂ V₀ V₁ V₂ : ℝ}
    (hF_smooth : ContDiff ℝ ∞ F)
    (hF0 : F (0, ((0, 0), (0, 0), (0, 0)), 0) = 0)
    (hF_sym : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam)))
    (hF_lin : HasFirstExAuxLinearPart F a b c d) (ha : a ≠ 0)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (hv₀ : ContDiff ℝ ∞ v₀) (hv₁ : ContDiff ℝ ∞ v₁) (hv₂ : ContDiff ℝ ∞ v₂)
    (hu₀0 : u₀ 0 = 0) (hu₁0 : u₁ 0 = 0) (hu₂0 : u₂ 0 = 0)
    (hv₀0 : v₀ 0 = 0) (hv₁0 : v₁ 0 = 0) (hv₂0 : v₂ 0 = 0)
    (du₀ : HasDerivAt u₀ U₀ 0) (du₁ : HasDerivAt u₁ U₁ 0) (du₂ : HasDerivAt u₂ U₂ 0)
    (dv₀ : HasDerivAt v₀ V₀ 0) (dv₁ : HasDerivAt v₁ V₁ 0) (dv₂ : HasDerivAt v₂ V₂ 0) :
    ∃ y : ℝ → ℝ, y 0 = 0 ∧ ContDiffAt ℝ ∞ y 0 ∧
      (∀ᶠ lam in 𝓝 0,
        F (y lam, ((u₀ lam, v₀ lam), (u₁ lam, v₁ lam), (u₂ lam, v₂ lam)), lam) = 0) ∧
      ((fun lam ↦ y lam - (-(b * (U₀ + U₁ + U₂) + c * (V₀ + V₁ + V₂) + d) / a) * lam) =O[𝓝 0]
        fun lam ↦ lam ^ 2) := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    F (p.1, ((u₀ p.2, v₀ p.2), (u₁ p.2, v₁ p.2), (u₂ p.2, v₂ p.2)), p.2)
  have hΦ_sm : ContDiff ℝ ∞ Φ :=
    hF_smooth.comp (contDiff_fst.prodMk
      ((((hu₀.comp contDiff_snd).prodMk (hv₀.comp contDiff_snd)).prodMk
        (((hu₁.comp contDiff_snd).prodMk (hv₁.comp contDiff_snd)).prodMk
          ((hu₂.comp contDiff_snd).prodMk (hv₂.comp contDiff_snd)))).prodMk contDiff_snd))
  have hΦ0 : Φ (0, 0) = 0 := by simp [Φ, hu₀0, hu₁0, hu₂0, hv₀0, hv₁0, hv₂0, hF0]
  have hF_diff : DifferentiableAt ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) :=
    (hF_smooth.contDiffAt.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
  have hd_Φ : DifferentiableAt ℝ Φ (0, 0) :=
    (hΦ_sm.contDiffAt.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
  have hΦ_y : fderiv ℝ Φ (0, 0) (1, 0) = a := by
    let c1 : ℝ → ℝ × ℝ := fun t ↦ (t, 0)
    have hc1 : HasDerivAt c1 (1, 0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hΦ_c1 : HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) (c1 0) := hd_Φ.hasFDerivAt
    have hray : HasDerivAt (Φ ∘ c1) (fderiv ℝ Φ (0, 0) (1, 0)) 0 := hΦ_c1.comp_hasDerivAt 0 hc1
    let cF : ℝ → ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ :=
      fun t ↦ (t, ((0, 0), (0, 0), (0, 0)), 0)
    have hcF : HasDerivAt cF (1, ((0, 0), (0, 0), (0, 0)), 0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ))
        (HasDerivAt.prodMk
          (hasDerivAt_const (0 : ℝ) (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))))
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hF_cF : HasFDerivAt F (fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0)) (cF 0) :=
      hF_diff.hasFDerivAt
    have hray_F : HasDerivAt (F ∘ cF)
        (fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (1, ((0, 0), (0, 0), (0, 0)), 0)) 0 :=
      hF_cF.comp_hasDerivAt 0 hcF
    have hfun : Φ ∘ c1 = F ∘ cF := by ext t; simp [Φ, c1, cF, hu₀0, hu₁0, hu₂0, hv₀0, hv₁0, hv₂0]
    exact (hray.unique (hfun ▸ hray_F)).trans (hasFirstExAuxLinearPart_iff.mp hF_lin).1
  have hΦ_lam : fderiv ℝ Φ (0, 0) (0, 1) = b * (U₀ + U₁ + U₂) + c * (V₀ + V₁ + V₂) + d := by
    let c2 : ℝ → ℝ × ℝ := fun t ↦ (0, t)
    have hc2 : HasDerivAt c2 (0, 1) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_id (0 : ℝ))
    have hΦ_c2 : HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) (c2 0) := hd_Φ.hasFDerivAt
    have hray : HasDerivAt (Φ ∘ c2) (fderiv ℝ Φ (0, 0) (0, 1)) 0 := hΦ_c2.comp_hasDerivAt 0 hc2
    let cF2 : ℝ → ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ :=
      fun t ↦ (0, ((u₀ t, v₀ t), (u₁ t, v₁ t), (u₂ t, v₂ t)), t)
    have hcurve : HasDerivAt cF2 (0, ((U₀, V₀), (U₁, V₁), (U₂, V₂)), 1) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        (HasDerivAt.prodMk
          (HasDerivAt.prodMk (HasDerivAt.prodMk du₀ dv₀)
            (HasDerivAt.prodMk (HasDerivAt.prodMk du₁ dv₁) (HasDerivAt.prodMk du₂ dv₂)))
          (hasDerivAt_id (0 : ℝ)))
    have hF_at : HasFDerivAt F (fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0)) (cF2 0) := by
      have hbase : cF2 0 = (0, ((0, 0), (0, 0), (0, 0)), 0) := by
        simp [cF2, hu₀0, hu₁0, hu₂0, hv₀0, hv₁0, hv₂0]
      rw [hbase]; exact hF_diff.hasFDerivAt
    have hray_F : HasDerivAt (F ∘ cF2)
        (fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0)
          (0, ((U₀, V₀), (U₁, V₁), (U₂, V₂)), 1)) 0 :=
      hF_at.comp_hasDerivAt 0 hcurve
    rw [hray.unique hray_F, fderiv_F_sym_pairs hF_diff (hF_sym 0) hF_lin]; ring
  exact scalar_ift_first_order hΦ_sm hΦ0 hΦ_y hΦ_lam ha

/-- **General IFT synchronous auxiliary branch theorem** (Section 2,
lines 263–277):
for any smooth pair-symmetric `F` with `F(0; 0) = 0`, linear coefficients `(a, b, c, d)` with
`a ≠ 0`, and any smooth synchronous core branch $x(\lambda) = D_0 \lambda + O(\lambda^2)$, the
auxiliary equilibrium equations for $y_0$ and $y_1$ coincide and admit a smooth
local solution
$y_0(\lambda) = y_1(\lambda) = \frac{-3 D_0 (b + c) - d}{a} \lambda + O(\lambda^2)$. -/
theorem exists_auxSyncBranch_of_a_ne_zero
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ} {a b c d D₀ : ℝ} {x : ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ F)
    (hF0 : F (0, ((0, 0), (0, 0), (0, 0)), 0) = 0)
    (hF_sym : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam)))
    (hF_lin : HasFirstExAuxLinearPart F a b c d) (ha : a ≠ 0)
    (hx_smooth : ContDiff ℝ ∞ x) (hx0 : x 0 = 0) (hx_deriv : HasDerivAt x D₀ 0) :
    ∃ y : ℝ → ℝ, y 0 = 0 ∧ ContDiffAt ℝ ∞ y 0 ∧
      (∀ᶠ lam in 𝓝 0,
        F (y lam, ((x lam, x lam), (x lam, x lam), (x lam, x lam)), lam) = 0) ∧
      ((fun lam ↦ y lam - ((-3 * D₀ * (b + c) - d) / a) * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) := by
  obtain ⟨y, hy0, hy_sm, hev, hy_O⟩ := aux_ift_six_inputs hF_smooth hF0 hF_sym hF_lin ha
    hx_smooth hx_smooth hx_smooth hx_smooth hx_smooth hx_smooth
    hx0 hx0 hx0 hx0 hx0 hx0 hx_deriv hx_deriv hx_deriv hx_deriv hx_deriv hx_deriv
  exact ⟨y, hy0, hy_sm, hev, hy_O.congr' (Eventually.of_forall fun lam ↦ by ring) EventuallyEq.rfl⟩

/-- **General IFT reluctant auxiliary branch theorem (Section 2, lines 279–299)**:
for any smooth pair-symmetric `F` with `F(0; 0) = 0`, linear coefficients `(a, b, c, d)` with
`a ≠ 0`, and any smooth core branch `(x_0, x_1, x_2)` with derivatives `(D_0, D_1, D_2)` at `0`,
the auxiliary equations admit local smooth solutions `y_0(λ)` and `y_1(λ)` satisfying BOTH
$y_0(\lambda) = \frac{-(b + c)(D_0 + D_1 + D_2) - d}{a}\lambda + O(\lambda^2)$ AND
$y_1(\lambda) = \frac{-(b + c)(D_0 + D_1 + D_2) - d}{a}\lambda + O(\lambda^2)$, so
$y_0(\lambda) - y_1(\lambda) = O(\lambda^2)$ automatically agrees up to first order! -/
theorem exists_auxReluctantBranch_of_a_ne_zero
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ} {a b c d D₀ D₁ D₂ : ℝ}
    {x₀ x₁ x₂ : ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ F)
    (hF0 : F (0, ((0, 0), (0, 0), (0, 0)), 0) = 0)
    (hF_sym : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam)))
    (hF_lin : HasFirstExAuxLinearPart F a b c d) (ha : a ≠ 0)
    (hx₀_sm : ContDiff ℝ ∞ x₀) (hx₁_sm : ContDiff ℝ ∞ x₁) (hx₂_sm : ContDiff ℝ ∞ x₂)
    (hx₀_0 : x₀ 0 = 0) (hx₁_0 : x₁ 0 = 0) (hx₂_0 : x₂ 0 = 0)
    (hx₀_d : HasDerivAt x₀ D₀ 0) (hx₁_d : HasDerivAt x₁ D₁ 0) (hx₂_d : HasDerivAt x₂ D₂ 0) :
    ∃ y₀ y₁ : ℝ → ℝ, y₀ 0 = 0 ∧ y₁ 0 = 0 ∧ ContDiffAt ℝ ∞ y₀ 0 ∧ ContDiffAt ℝ ∞ y₁ 0 ∧
      (∀ᶠ lam in 𝓝 0,
        F (y₀ lam, ((x₀ lam, x₁ lam), (x₁ lam, x₂ lam), (x₂ lam, x₀ lam)), lam) = 0 ∧
        F (y₁ lam, ((x₀ lam, x₂ lam), (x₁ lam, x₀ lam), (x₂ lam, x₁ lam)), lam) = 0) ∧
      ((fun lam ↦ y₀ lam - ((-(b + c) * (D₀ + D₁ + D₂) - d) / a) * lam) =O[𝓝 0]
        fun lam ↦ lam ^ 2) ∧
      ((fun lam ↦ y₁ lam - ((-(b + c) * (D₀ + D₁ + D₂) - d) / a) * lam) =O[𝓝 0]
        fun lam ↦ lam ^ 2) ∧
      ((fun lam ↦ y₀ lam - y₁ lam) =O[𝓝 0] fun lam ↦ lam ^ 2) := by
  obtain ⟨y₀, hy₀0, hy₀_sm, hev₀, hy₀_O⟩ := aux_ift_six_inputs hF_smooth hF0 hF_sym hF_lin ha
    hx₀_sm hx₁_sm hx₂_sm hx₁_sm hx₂_sm hx₀_sm hx₀_0 hx₁_0 hx₂_0 hx₁_0 hx₂_0 hx₀_0
    hx₀_d hx₁_d hx₂_d hx₁_d hx₂_d hx₀_d
  obtain ⟨y₁, hy₁0, hy₁_sm, hev₁, hy₁_O⟩ := aux_ift_six_inputs hF_smooth hF0 hF_sym hF_lin ha
    hx₀_sm hx₁_sm hx₂_sm hx₂_sm hx₀_sm hx₁_sm hx₀_0 hx₁_0 hx₂_0 hx₂_0 hx₀_0 hx₁_0
    hx₀_d hx₁_d hx₂_d hx₂_d hx₀_d hx₁_d
  have hy₀_O' : ((fun lam ↦ y₀ lam - ((-(b + c) * (D₀ + D₁ + D₂) - d) / a) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 2) :=
    hy₀_O.congr' (Eventually.of_forall fun lam ↦ by ring) EventuallyEq.rfl
  have hy₁_O' : ((fun lam ↦ y₁ lam - ((-(b + c) * (D₀ + D₁ + D₂) - d) / a) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 2) :=
    hy₁_O.congr' (Eventually.of_forall fun lam ↦ by ring) EventuallyEq.rfl
  have hdiff_O2 : ((fun lam ↦ y₀ lam - y₁ lam) =O[𝓝 0] fun lam ↦ lam ^ 2) :=
    (hy₀_O'.sub hy₁_O').congr' (Eventually.of_forall fun lam ↦ by ring) EventuallyEq.rfl
  exact ⟨y₀, y₁, hy₀0, hy₁0, hy₀_sm, hy₁_sm, hev₀.and hev₁, hy₀_O', hy₁_O', hdiff_O2⟩

/-! ### 2. Concrete Transcritical Realization & Cubic Reluctant Synchrony Breaking -/

/-- Concrete smooth core response
$G_{\mathrm{ex}}(X_0, X_1, X_2, \lambda) = -X_0 + X_1 - X_2 + \lambda + \lambda X_0 + X_0^2 - X_2^2$
realizing the Section 2 transcritical regime $A = -1, B = 1, C = -1$ ($A + B = 0$,
$A + B + C = -1 < 0$, $A + C = -2 < 0$), for which both the synchronous steady-state branch and
the reluctant steady-state branch have
closed-form rational core coordinates. -/
def firstExWitnessG (p : (Fin 3 → ℝ) × ℝ) : ℝ :=
  -p.1 0 + p.1 1 - p.1 2 + p.2 + p.2 * p.1 0 + (p.1 0) ^ 2 - (p.1 2) ^ 2

theorem firstExWitnessG_def (p : (Fin 3 → ℝ) × ℝ) :
    firstExWitnessG p =
      -p.1 0 + p.1 1 - p.1 2 + p.2 + p.2 * p.1 0 + (p.1 0) ^ 2 - (p.1 2) ^ 2 := by rfl

@[simp, grind =] theorem firstExWitnessG_apply (u : Fin 3 → ℝ) (lam : ℝ) :
    firstExWitnessG (u, lam) =
      -u 0 + u 1 - u 2 + lam + lam * u 0 + (u 0) ^ 2 - (u 2) ^ 2 := by rfl

/-- Concrete smooth pair-symmetric auxiliary response
$F_{\mathrm{ex}}(Y, ((X_0, X_1), (X_2, X_3), (X_4, X_5)), \lambda) =
-5 Y + 14 \lambda + (X_0 X_1^2 + X_2 X_3^2 + X_4 X_5^2)$ matching `\label{exampleFhype}` and
`\label{expressionsforFnnfG}` with $a = -5 < 0, b = c = 0, d = 14$. -/
def firstExWitnessF (q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ) : ℝ :=
  -5 * q.1 + 14 * q.2.2 + (q.2.1.1.1 * q.2.1.1.2 ^ 2 + q.2.1.2.1.1 * q.2.1.2.1.2 ^ 2 +
    q.2.1.2.2.1 * q.2.1.2.2.2 ^ 2)

theorem firstExWitnessF_def (q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ) :
    firstExWitnessF q = -5 * q.1 + 14 * q.2.2 +
      (q.2.1.1.1 * q.2.1.1.2 ^ 2 + q.2.1.2.1.1 * q.2.1.2.1.2 ^ 2 +
        q.2.1.2.2.1 * q.2.1.2.2.2 ^ 2) := by rfl

@[simp, grind =] theorem firstExWitnessF_apply (Y : ℝ) (p₀ p₁ p₂ : ℝ × ℝ) (lam : ℝ) :
    firstExWitnessF (Y, (p₀, p₁, p₂), lam) =
      -5 * Y + 14 * lam + (p₀.1 * p₀.2 ^ 2 + p₁.1 * p₁.2 ^ 2 + p₂.1 * p₂.2 ^ 2) := by rfl

/-- Smoothness (`C^∞`) of `firstExWitnessG`. -/
theorem contDiff_firstExWitnessG : ContDiff ℝ ∞ firstExWitnessG := by
  change ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ) × ℝ ↦
    -p.1 0 + p.1 1 - p.1 2 + p.2 + p.2 * p.1 0 + (p.1 0) ^ 2 - (p.1 2) ^ 2)
  have hu : ∀ c : Fin 3, ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 c) := fun c ↦
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) c).comp contDiff_fst
  exact ((((((hu 0).neg.add (hu 1)).sub (hu 2)).add contDiff_snd).add
    (contDiff_snd.mul (hu 0))).add ((hu 0).pow 2)).sub ((hu 2).pow 2)

/-- Smoothness (`C^∞`) of `firstExWitnessF`. -/
theorem contDiff_firstExWitnessF : ContDiff ℝ ∞ firstExWitnessF := by
  change ContDiff ℝ ∞ (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦
    -5 * q.1 + 14 * q.2.2 + (q.2.1.1.1 * q.2.1.1.2 ^ 2 + q.2.1.2.1.1 * q.2.1.2.1.2 ^ 2 +
      q.2.1.2.2.1 * q.2.1.2.2.2 ^ 2))
  have hp : ContDiff ℝ ∞ (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ q.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hlam : ContDiff ℝ ∞ (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ q.2.2) :=
    contDiff_snd.comp contDiff_snd
  have h01 := contDiff_fst.comp (contDiff_fst.comp hp)
  have h02 := contDiff_snd.comp (contDiff_fst.comp hp)
  have h11 := contDiff_fst.comp (contDiff_fst.comp (contDiff_snd.comp hp))
  have h12 := contDiff_snd.comp (contDiff_fst.comp (contDiff_snd.comp hp))
  have h21 := contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hp))
  have h22 := contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp hp))
  exact ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul hlam)).add
    (((h01.mul (h02.pow 2)).add (h11.mul (h12.pow 2))).add (h21.mul (h22.pow 2)))

/-- Pair-permutation symmetry of `firstExWitnessF`. -/
theorem isFirstExPairSymmetric_firstExWitnessF (lam : ℝ) :
    IsFirstExPairSymmetric (fun p ↦ firstExWitnessF (p.1, p.2, lam)) := by
  rw [isFirstExPairSymmetric_iff]
  intro Y p₀ p₁ p₂; simp only [firstExWitnessF_apply]; exact ⟨by ring, by ring⟩

/-- Concrete admissible parametric vector field on `firstExNet` realizing both the synchronous
steady-state branch and the reluctant synchrony-breaking steady-state
branch. -/
def firstExWitnessField : (AugNode (Fin 3) → ℝ) → ℝ → (AugNode (Fin 3) → ℝ) :=
  firstExParamScalarField firstExWitnessG firstExWitnessF

theorem firstExWitnessField_def :
    firstExWitnessField = firstExParamScalarField firstExWitnessG firstExWitnessF := by rfl

/-- Full parametric hypernetwork admissibility of `firstExWitnessField` on `firstExNet`. -/
theorem isAdmissibleParamScalarField_firstExWitnessField :
    firstExNet.IsAdmissibleParamScalarField (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet firstExWitnessField :=
  isAdmissibleParamScalarField_firstExNet contDiff_firstExWitnessG
    isFirstExPairSymmetric_firstExWitnessF contDiff_firstExWitnessF

/-- Shared scalar root $x(\lambda) = \frac{\lambda}{1 - \lambda} = \lambda + O(\lambda^2)$ of
$G_{\mathrm{ex}}(x, x, x, \lambda) = 0$ for $1 - \lambda \neq 0$. -/
noncomputable def firstExWitnessRoot0 (lam : ℝ) : ℝ := lam / (1 - lam)

/-- The **synchronous steady-state branch** (`\label{firstbranchs}` and lines 273–277):
$x_0(\lambda) = x_1(\lambda) = x_2(\lambda) = \frac{\lambda}{1 - \lambda}$ and
$y_0(\lambda) = y_1(\lambda) = \frac{14\lambda + 3 x(\lambda)^3}{5}$,
lying in `firstExPart012Aux`. -/
noncomputable def firstExSyncBranch (lam : ℝ) : AugNode (Fin 3) → ℝ :=
  let x0 := firstExWitnessRoot0 lam
  Sum.elim ![x0, x0, x0] ![(14 * lam + 3 * x0 ^ 3) / 5, (14 * lam + 3 * x0 ^ 3) / 5]

/-- Core components `(x_0(λ), x_1(λ), x_2(λ))` of the **reluctant steady-state branch**:
- $x_0(\lambda) = \frac{\lambda}{1 - \lambda} = \lambda + O(\lambda^2)$ ($D_0 = 1$),
- $x_1(\lambda) = -\lambda - x_0(\lambda) = -2\lambda + O(\lambda^2)$ ($D_1 = -2$),
- $x_2(\lambda) = \frac{\lambda + x_1(\lambda)}{2 - \lambda} = -\frac{1}{2}\lambda + O(\lambda^2)$
  ($D_2 = -\frac{1}{2}$). -/
noncomputable def firstExReluctantCore (lam : ℝ) : Fin 3 → ℝ :=
  let x0 := firstExWitnessRoot0 lam
  let x1 := -lam - x0
  ![x0, x1, (lam + x1) / (2 - lam)]

/-- The **reluctant steady-state branch** (`\label{secondbranchs}`, lines 295–299), along which
$x_0, x_1, x_2$ split at first order $O(\lambda)$
with pairwise distinct slopes $(D_0, D_1, D_2) = (1, -2, -1/2)$, while $y_0(\lambda)$ and
$y_1(\lambda)$ agree up to second order ($\frac{14}{5}\lambda + O(\lambda^3)$) and separate at
exact cubic order $y_0(\lambda) - y_1(\lambda) = \frac{27}{20}\lambda^3 + O(\lambda^4)$
(lines 316–317, Figure 3). -/
noncomputable def firstExReluctantBranch (lam : ℝ) : AugNode (Fin 3) → ℝ :=
  let x := firstExReluctantCore lam
  Sum.elim x
    ![(14 * lam + x 0 * x 1 ^ 2 + x 1 * x 2 ^ 2 + x 2 * x 0 ^ 2) / 5,
      (14 * lam + x 0 * x 2 ^ 2 + x 1 * x 0 ^ 2 + x 2 * x 1 ^ 2) / 5]

/-- For $|\lambda| < 1 / 2$, `firstExSyncBranch lam` is an exact synchronous equilibrium of
`firstExWitnessField` lying in the maximal polysynchrony subspace `firstExPart012Aux`. -/
theorem firstExSyncBranch_equilibrium {lam : ℝ} (hlam : |lam| < 1 / 2) :
    firstExWitnessField (firstExSyncBranch lam) lam = 0 ∧
      firstExSyncBranch lam ∈ polysynchronySubspace (AugNode (Fin 3)) firstExPart012Aux := by
  let x0 := firstExWitnessRoot0 lam
  let x : Fin 3 → ℝ := ![x0, x0, x0]
  let y : Fin 2 → ℝ := ![(14 * lam + 3 * x0 ^ 3) / 5, (14 * lam + 3 * x0 ^ 3) / 5]
  rcases firstExParamScalarField_components isFirstExPairSymmetric_firstExWitnessF x y lam with
    ⟨h0, h1, h2, h3, h4⟩
  have hden : 1 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
  have hroot : -x0 + x0 - x0 + lam + lam * x0 + x0 ^ 2 - x0 ^ 2 = 0 := by
    dsimp [x0, firstExWitnessRoot0]; field_simp [hden]; ring
  refine ⟨?_, mem_polysynchronySubspace_firstExPart012Aux_iff.mpr ⟨rfl, rfl, rfl⟩⟩
  change firstExParamScalarField firstExWitnessG firstExWitnessF (Sum.elim x y) lam = 0
  ext u; rcases u with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _, _⟩
  · change firstExParamScalarField _ _ _ _ (Sum.inl 0) = 0
    rw [h0]; simpa [firstExWitnessG_apply, x] using hroot
  · change firstExParamScalarField _ _ _ _ (Sum.inl 1) = 0
    rw [h1]; simpa [firstExWitnessG_apply, x] using hroot
  · change firstExParamScalarField _ _ _ _ (Sum.inl 2) = 0
    rw [h2]; simpa [firstExWitnessG_apply, x] using hroot
  · omega
  · change firstExParamScalarField _ _ _ _ (Sum.inr 0) = 0
    rw [h3, firstExWitnessF_apply]; dsimp [x, y]; ring
  · change firstExParamScalarField _ _ _ _ (Sum.inr 1) = 0
    rw [h4, firstExWitnessF_apply]; dsimp [x, y]; ring
  · omega

/-- For $|\lambda| < 1 / 2$, `firstExReluctantBranch lam` is an exact equilibrium of
`firstExWitnessField`: `firstExWitnessField (firstExReluctantBranch lam) lam = 0`. -/
theorem firstExReluctantBranch_equilibrium {lam : ℝ} (hlam : |lam| < 1 / 2) :
    firstExWitnessField (firstExReluctantBranch lam) lam = 0 := by
  let x := firstExReluctantCore lam
  let y : Fin 2 → ℝ :=
    ![(14 * lam + x 0 * x 1 ^ 2 + x 1 * x 2 ^ 2 + x 2 * x 0 ^ 2) / 5,
      (14 * lam + x 0 * x 2 ^ 2 + x 1 * x 0 ^ 2 + x 2 * x 1 ^ 2) / 5]
  rcases firstExParamScalarField_components isFirstExPairSymmetric_firstExWitnessF x y lam with
    ⟨h0, h1, h2, h3, h4⟩
  have hden1 : 1 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
  have hden2 : 2 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
  change firstExParamScalarField firstExWitnessG firstExWitnessF (Sum.elim x y) lam = 0
  ext u; rcases u with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _, _⟩
  · change firstExParamScalarField _ _ _ _ (Sum.inl 0) = 0
    rw [h0]; simp only [firstExWitnessG_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    dsimp [x, firstExReluctantCore, firstExWitnessRoot0]; field_simp [hden1]; ring
  · change firstExParamScalarField _ _ _ _ (Sum.inl 1) = 0
    rw [h1]; simp only [firstExWitnessG_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    dsimp [x, firstExReluctantCore, firstExWitnessRoot0]; field_simp [hden1]; ring
  · change firstExParamScalarField _ _ _ _ (Sum.inl 2) = 0
    rw [h2]; simp only [firstExWitnessG_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    dsimp [x, firstExReluctantCore, firstExWitnessRoot0]; field_simp [hden1, hden2]; ring
  · omega
  · change firstExParamScalarField _ _ _ _ (Sum.inr 0) = 0
    rw [h3, firstExWitnessF_apply]; dsimp [y]; ring
  · change firstExParamScalarField _ _ _ _ (Sum.inr 1) = 0
    rw [h4, firstExWitnessF_apply]; dsimp [y]; ring
  · omega

/-- Exact leading-order asymptotics along `firstExReluctantBranch` as $\lambda \to 0$
(`\label{secondbranchs}`, and Figure 3 / line 316):
- $x_0(\lambda) = \lambda + O(\lambda^2)$ ($D_0 = 1$),
- $x_1(\lambda) = -2\lambda + O(\lambda^2)$ ($D_1 = -2$),
- $x_2(\lambda) = -\frac{1}{2}\lambda + O(\lambda^2)$ ($D_2 = -\frac{1}{2}$),
- $y_0(\lambda) = \frac{14}{5}\lambda + O(\lambda^3)$ and
  $y_1(\lambda) = \frac{14}{5}\lambda + O(\lambda^3)$,
- $y_0(\lambda) - y_1(\lambda) = \frac{27}{20}\lambda^3 + O(\lambda^4)$
  (non-zero cubic splitting!). -/
theorem firstExReluctantBranch_asymptotics :
    ((fun lam : ℝ ↦ firstExReluctantBranch lam (Sum.inl 0) - 1 * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 2) ∧
    ((fun lam : ℝ ↦ firstExReluctantBranch lam (Sum.inl 1) - (-2) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 2) ∧
    ((fun lam : ℝ ↦ firstExReluctantBranch lam (Sum.inl 2) - (-1 / 2 : ℝ) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 2) ∧
    ((fun lam : ℝ ↦ firstExReluctantBranch lam (Sum.inr 0) - (14 / 5 : ℝ) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 3) ∧
    ((fun lam : ℝ ↦ firstExReluctantBranch lam (Sum.inr 1) - (14 / 5 : ℝ) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 3) ∧
    ((fun lam : ℝ ↦ (firstExReluctantBranch lam (Sum.inr 0) -
        firstExReluctantBranch lam (Sum.inr 1)) - (27 / 20 : ℝ) * lam ^ 3) =O[𝓝 0]
      fun lam ↦ lam ^ 4) := by
  have hmem : {lam : ℝ | |lam| < 1 / 2} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2)
  have hfrac1 : ContinuousAt (fun lam : ℝ ↦ 1 / (1 - lam)) 0 :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hfrac2 : ContinuousAt (fun lam : ℝ ↦ (-3 + lam) / (2 * (1 - lam) * (2 - lam))) 0 :=
    (continuousAt_const.add continuousAt_id).div
      (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id))).mul
        (continuousAt_const.sub continuousAt_id)) (by norm_num)
  let r0 : ℝ → ℝ := fun lam ↦ firstExReluctantBranch lam (Sum.inl 0) - 1 * lam
  let r1 : ℝ → ℝ := fun lam ↦ firstExReluctantBranch lam (Sum.inl 1) - (-2) * lam
  let r2 : ℝ → ℝ := fun lam ↦ firstExReluctantBranch lam (Sum.inl 2) - (-1 / 2 : ℝ) * lam
  have hr0_O : r0 =O[𝓝 0] fun lam : ℝ ↦ lam ^ 2 := by
    refine (hfrac1.isBigO.mul (isBigO_refl _ _)).congr' ?_
      (Eventually.of_forall fun lam ↦ one_mul (lam ^ 2))
    filter_upwards [hmem] with lam hlam
    have hd1 : 1 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
    change 1 / (1 - lam) * lam ^ 2 = lam / (1 - lam) - 1 * lam
    field_simp [hd1]; ring
  have hr1_O : r1 =O[𝓝 0] fun lam : ℝ ↦ lam ^ 2 :=
    hr0_O.neg_left.congr' (Eventually.of_forall fun lam ↦ by
      change -(lam / (1 - lam) - 1 * lam) = (-lam - lam / (1 - lam)) - (-2) * lam; ring)
      EventuallyEq.rfl
  have hr2_O : r2 =O[𝓝 0] fun lam : ℝ ↦ lam ^ 2 := by
    refine (hfrac2.isBigO.mul (isBigO_refl _ _)).congr' ?_
      (Eventually.of_forall fun lam ↦ one_mul (lam ^ 2))
    filter_upwards [hmem] with lam hlam
    have hd1 : 1 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
    have hd2 : 2 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
    change (-3 + lam) / (2 * (1 - lam) * (2 - lam)) * lam ^ 2 =
      (lam + (-lam - lam / (1 - lam))) / (2 - lam) - (-1 / 2 : ℝ) * lam
    field_simp [hd1, hd2]; ring
  let x0 : ℝ → ℝ := fun lam ↦ firstExReluctantBranch lam (Sum.inl 0)
  let x1 : ℝ → ℝ := fun lam ↦ firstExReluctantBranch lam (Sum.inl 1)
  let x2 : ℝ → ℝ := fun lam ↦ firstExReluctantBranch lam (Sum.inl 2)
  have hsq_O1 : (fun lam : ℝ ↦ lam ^ 2) =O[𝓝 0] fun lam : ℝ ↦ lam := by
    simpa [sq, one_mul] using (continuousAt_id.isBigO).mul (isBigO_refl (fun lam : ℝ ↦ lam) (𝓝 0))
  have hx0_O1 : x0 =O[𝓝 0] fun lam : ℝ ↦ lam :=
    ((isBigO_refl (fun lam : ℝ ↦ lam) (𝓝 0)).add (hr0_O.trans hsq_O1)).congr'
      (Eventually.of_forall fun lam ↦ by dsimp [r0]; ring) EventuallyEq.rfl
  have hx1_O1 : x1 =O[𝓝 0] fun lam : ℝ ↦ lam :=
    (((isBigO_refl (fun lam : ℝ ↦ lam) (𝓝 0)).const_mul_left (-2)).add (hr1_O.trans hsq_O1)).congr'
      (Eventually.of_forall fun lam ↦ by dsimp [r1]; ring) EventuallyEq.rfl
  have hx2_O1 : x2 =O[𝓝 0] fun lam : ℝ ↦ lam :=
    (((isBigO_refl (fun lam : ℝ ↦ lam) (𝓝 0)).const_mul_left (-1 / 2)).add
      (hr2_O.trans hsq_O1)).congr'
      (Eventually.of_forall fun lam ↦ by dsimp [r2]; ring) EventuallyEq.rfl
  have hmon_O3 : ∀ {p q : ℝ → ℝ}, (p =O[𝓝 0] fun lam ↦ lam) → (q =O[𝓝 0] fun lam ↦ lam) →
      ((fun lam ↦ p lam * q lam ^ 2) =O[𝓝 0] fun lam ↦ lam ^ 3) := by
    intro p q hp hq
    exact (hp.mul ((hq.mul hq).congr' (Eventually.of_forall fun lam ↦ (sq (q lam)).symm)
      (Eventually.of_forall fun lam ↦ (sq lam).symm))).congr' EventuallyEq.rfl
      (Eventually.of_forall fun lam ↦ by ring)
  have hy0_O3 : ((fun lam : ℝ ↦ firstExReluctantBranch lam (Sum.inr 0) - (14 / 5 : ℝ) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 3) :=
    ((((hmon_O3 hx0_O1 hx1_O1).add (hmon_O3 hx1_O1 hx2_O1)).add
      (hmon_O3 hx2_O1 hx0_O1)).const_mul_left (1 / 5)).congr'
      (Eventually.of_forall fun lam ↦ by
        change (1 / 5 : ℝ) * (x0 lam * x1 lam ^ 2 + x1 lam * x2 lam ^ 2 + x2 lam * x0 lam ^ 2) =
          (14 * lam + x0 lam * x1 lam ^ 2 + x1 lam * x2 lam ^ 2 + x2 lam * x0 lam ^ 2) / 5 -
            (14 / 5 : ℝ) * lam
        ring) EventuallyEq.rfl
  have hy1_O3 : ((fun lam : ℝ ↦ firstExReluctantBranch lam (Sum.inr 1) - (14 / 5 : ℝ) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 3) :=
    ((((hmon_O3 hx0_O1 hx2_O1).add (hmon_O3 hx1_O1 hx0_O1)).add
      (hmon_O3 hx2_O1 hx1_O1)).const_mul_left (1 / 5)).congr'
      (Eventually.of_forall fun lam ↦ by
        change (1 / 5 : ℝ) * (x0 lam * x2 lam ^ 2 + x1 lam * x0 lam ^ 2 + x2 lam * x1 lam ^ 2) =
          (14 * lam + x0 lam * x2 lam ^ 2 + x1 lam * x0 lam ^ 2 + x2 lam * x1 lam ^ 2) / 5 -
            (14 / 5 : ℝ) * lam
        ring) EventuallyEq.rfl
  have hdiff_O4 : ((fun lam : ℝ ↦ (firstExReluctantBranch lam (Sum.inr 0) -
      firstExReluctantBranch lam (Sum.inr 1)) - (27 / 20 : ℝ) * lam ^ 3) =O[𝓝 0]
      fun lam ↦ lam ^ 4) := by
    have hrat_cont : ContinuousAt
        (fun lam : ℝ ↦ (216 - 531 * lam + 473 * lam ^ 2 - 185 * lam ^ 3 + 27 * lam ^ 4) /
          (20 * (1 - lam) ^ 3 * (2 - lam) ^ 2)) 0 :=
      ((((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
          (continuousAt_const.mul (continuousAt_id.pow 2))).sub
          (continuousAt_const.mul (continuousAt_id.pow 3))).add
          (continuousAt_const.mul (continuousAt_id.pow 4))).div
        (((continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 3))).mul
          ((continuousAt_const.sub continuousAt_id).pow 2)) (by norm_num)
    refine (hrat_cont.isBigO.mul (isBigO_refl _ _)).congr' ?_
      (Eventually.of_forall fun lam ↦ one_mul (lam ^ 4))
    filter_upwards [hmem] with lam hlam
    have hd1 : 1 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
    have hd2 : 2 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
    change (216 - 531 * lam + 473 * lam ^ 2 - 185 * lam ^ 3 + 27 * lam ^ 4) /
        (20 * (1 - lam) ^ 3 * (2 - lam) ^ 2) * lam ^ 4 =
      ((14 * lam + (lam / (1 - lam)) * (-lam - lam / (1 - lam)) ^ 2 +
        (-lam - lam / (1 - lam)) * ((lam + (-lam - lam / (1 - lam))) / (2 - lam)) ^ 2 +
        ((lam + (-lam - lam / (1 - lam))) / (2 - lam)) * (lam / (1 - lam)) ^ 2) / 5 -
      (14 * lam + (lam / (1 - lam)) * ((lam + (-lam - lam / (1 - lam))) / (2 - lam)) ^ 2 +
        (-lam - lam / (1 - lam)) * (lam / (1 - lam)) ^ 2 +
        ((lam + (-lam - lam / (1 - lam))) / (2 - lam)) * (-lam - lam / (1 - lam)) ^ 2) / 5) -
      (27 / 20 : ℝ) * lam ^ 3
    field_simp [hd1, hd2]; ring
  exact ⟨hr0_O, hr1_O, hr2_O, hy0_O3, hy1_O3, hdiff_O4⟩

/-- **Main existence theorem of reluctant synchrony breaking on Figure 1**
(Section 2 & Example 3.3):
on the five-node augmented hypernetwork `firstExNet`, there exist a smooth admissible parametric
vector field `f`, a synchronous steady-state branch `z_sync(λ)`, and a
reluctant steady-state branch `z_rel(λ)` bifurcating from `0` at `λ = 0`
such that:
1. Both `z_sync(λ)` and `z_rel(λ)` are exact equilibria of `f(·, λ)` near `λ = 0`, with
   `z_sync(λ)` lying in the maximal polysynchrony subspace `firstExPart012Aux`.
2. Along `z_rel(λ)`, the core states split at linear order $O(\lambda)$ with pairwise distinct
   non-zero slopes $(1, -2, -1/2)$, while $y_0(\lambda)$ and $y_1(\lambda)$ agree to second order
   and separate at exact non-zero cubic order
   $y_0(\lambda) - y_1(\lambda) = \frac{27}{20}\lambda^3 + O(\lambda^4)$ (Figure 3), breaking
   every non-discrete robust synchrony subspace of `firstExNet` for small $\lambda \neq 0$. -/
theorem exists_reluctantSynchronyBreaking_firstExNet :
    ∃ (f : (AugNode (Fin 3) → ℝ) → ℝ → (AugNode (Fin 3) → ℝ))
      (z_sync z_rel : ℝ → AugNode (Fin 3) → ℝ),
      firstExNet.IsAdmissibleParamScalarField (augVRel ⊤) (augHRel firstExHRel)
        isTypeConsistent_firstExNet f ∧
      z_sync 0 = 0 ∧ z_rel 0 = 0 ∧
      (∀ᶠ lam in 𝓝 0, f (z_sync lam) lam = 0 ∧
        z_sync lam ∈ polysynchronySubspace (AugNode (Fin 3)) firstExPart012Aux) ∧
      (∀ᶠ lam in 𝓝 0, f (z_rel lam) lam = 0) ∧
      ((fun lam ↦ z_rel lam (Sum.inl 0) - 1 * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) ∧
      ((fun lam ↦ z_rel lam (Sum.inl 1) - (-2) * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) ∧
      ((fun lam ↦ z_rel lam (Sum.inl 2) - (-1 / 2 : ℝ) * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) ∧
      ((fun lam ↦ (z_rel lam (Sum.inr 0) - z_rel lam (Sum.inr 1)) -
          (27 / 20 : ℝ) * lam ^ 3) =O[𝓝 0] fun lam ↦ lam ^ 4) ∧
      (∀ᶠ lam in 𝓝[≠] (0 : ℝ), ∀ pRel : Setoid (AugNode (Fin 3)),
        firstExNet.IsRobustSynchrony (augVRel ⊤) (augHRel firstExHRel)
          isTypeConsistent_firstExNet pRel →
        pRel ≠ ⊥ → z_rel lam ∉ polysynchronySubspace (AugNode (Fin 3)) pRel) := by
  have hmem : {lam : ℝ | |lam| < 1 / 2} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2)
  rcases firstExReluctantBranch_asymptotics with ⟨hx0, hx1, hx2, _, _, hdiff⟩
  refine ⟨firstExWitnessField, firstExSyncBranch, firstExReluctantBranch,
    isAdmissibleParamScalarField_firstExWitnessField, ?_, ?_, ?_, ?_, hx0, hx1, hx2, hdiff, ?_⟩
  · ext (v | s); · fin_cases v <;> simp [firstExSyncBranch, firstExWitnessRoot0]
    · fin_cases s <;> simp [firstExSyncBranch, firstExWitnessRoot0]
  · ext (v | s)
    · fin_cases v <;> simp [firstExReluctantBranch, firstExReluctantCore, firstExWitnessRoot0]
    · fin_cases s <;> simp [firstExReluctantBranch, firstExReluctantCore, firstExWitnessRoot0]
  · filter_upwards [hmem] with lam hlam using firstExSyncBranch_equilibrium hlam
  · filter_upwards [hmem] with lam hlam using firstExReluctantBranch_equilibrium hlam
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hmem] with lam hlam hne pRel hrob hp_ne hz_mem
    have hneq01 : firstExReluctantBranch lam (Sum.inl 0) ≠
        firstExReluctantBranch lam (Sum.inl 1) := by
      have hd1 : 1 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
      have h1 := abs_lt.mp hlam
      change lam / (1 - lam) ≠ -lam - lam / (1 - lam)
      intro heq
      have hmul : lam * (3 - lam) = 0 := by
        have h := congr_arg (· * (1 - lam)) heq
        change (lam / (1 - lam)) * (1 - lam) = (-lam - lam / (1 - lam)) * (1 - lam) at h
        field_simp [hd1] at h; linarith
      rcases mul_eq_zero.mp hmul with rfl | h3
      · exact hne rfl
      · linarith
    rcases (isRobustSynchrony_firstExNet_iff pRel).mp hrob with rfl | rfl | rfl | rfl | rfl
    · exact hp_ne rfl
    · exact hneq01 (mem_polysynchronySubspace_firstExPart01_iff.mp hz_mem)
    · exact hneq01 (mem_polysynchronySubspace_firstExPart012_iff.mp hz_mem).1
    · exact hneq01 (mem_polysynchronySubspace_firstExPart01Aux_iff.mp hz_mem).1
    · exact hneq01 (mem_polysynchronySubspace_firstExPart012Aux_iff.mp hz_mem).1

end Papers.arxiv_2311_17186.Hypernetwork
