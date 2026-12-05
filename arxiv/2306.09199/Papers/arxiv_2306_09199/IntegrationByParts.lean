module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v1),
   https://arxiv.org/abs/2306.09199v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.Model
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Differentiation Under the Integral Sign, Integration by Parts, and Polynomial Bounds

Foundational Euclidean calculus and Bochner integral helpers on `EuclideanSpace ℝ (Fin d)` for
Giacomo Albi, Federica Ferrarese, and Claudia Totzeck,
*Kinetic based optimization enhanced by genetic dynamics* (`arXiv:2306.09199v1`):

1. **Dominated differentiation under the integral sign on `Ici 0`**:
   `hasDerivWithinAt_integral_Ici_of_dominated` and
   `integrable_of_hasDerivWithinAt_Ici_of_dominated`.
2. **Whole-space Euclidean integration by parts**:
   `integral_fderiv_single_eq_zero`, `integral_fderiv_coord_eq_neg`,
   `integral_mul_divergenceField_eq`, and `integral_mul_matrixDiffusionLaplacian_eq`.
3. **Diffusion bilinear trace identity**:
   `sum_fderiv2_diffusionMatrix_sq_eq` and `sum_fderiv2_followerDiffusionTensor_eq`.
4. **Regularity, continuity, and polynomial domination bounds**:
   `contDiff_followerDiffusionTensor_entry`, `contDiff_smul_sub_const`,
   `continuous_divergenceField`, `continuous_matrixDiffusionLaplacian`, `continuous_followerRHS`,
   `continuous_leaderRHS`, and `‖·‖`, `‖fderiv ·‖`, `‖fderiv² ·‖` bounds in terms of `1 + ‖x‖^k`
   for `k ≤ 4` / `k ≤ 3`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

private lemma integrable_finsetSum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Dominated differentiation under the integral sign on `Ici 0` -/

private lemma norm_sub_le_of_hasDerivWithinAt_Ici {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F F' : ℝ → EuclideanSpace ℝ (Fin d) → E}
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hF_deriv : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (fun u ↦ F u x) (F' s x) (Ici 0) s)
    {B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : ∀ s ∈ Metric.ball t δ ∩ Ici 0, ∀ x, ‖F' s x‖ ≤ B x)
    {s : ℝ} (hs : s ∈ Metric.ball t (min δ 1) ∩ Ici 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖F s x - F t x‖ ≤ B x * ‖s - t‖ :=
  ((convex_ball t (min δ 1)).inter (convex_Ici 0)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r (hr : r ∈ Metric.ball t (min δ 1) ∩ Ici 0) ↦
      (hF_deriv r hr.2 x).mono Set.inter_subset_right)
    (fun r (hr : r ∈ Metric.ball t (min δ 1) ∩ Ici 0) ↦
      hB r ⟨Metric.ball_subset_ball (min_le_left δ 1) hr.1, hr.2⟩ x)
    ⟨Metric.mem_ball_self (lt_min hδ zero_lt_one), ht⟩ hs

/-- Local integrability of `s ↦ F s` on a relative neighborhood of `t` in `Ici 0` under a
uniform integrable derivative bound on `Metric.ball t δ ∩ Ici 0`. -/
theorem integrable_of_hasDerivWithinAt_Ici_of_dominated {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ → EuclideanSpace ℝ (Fin d) → E} {t : ℝ} (ht : 0 ≤ t)
    (hF_meas : ∀ s, 0 ≤ s → AEStronglyMeasurable (F s) volume)
    (hF_int : Integrable (F t) volume)
    (hF_deriv : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (fun u ↦ F u x) (F' s x) (Ici 0) s)
    (h_dom : ∃ δ > 0, ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, Integrable B volume ∧
      ∀ s ∈ Metric.ball t δ ∩ Ici 0, ∀ x, ‖F' s x‖ ≤ B x) :
    ∃ δ₁ > 0, ∀ s ∈ Metric.ball t δ₁ ∩ Ici 0, Integrable (F s) volume := by
  obtain ⟨δ, hδ, B, hB_int, hB⟩ := h_dom
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs ↦ ?_⟩
  refine integrable_of_norm_sub_le (hF_meas s hs.2) hF_int hB_int (ae_of_all _ fun x ↦ ?_)
  rw [norm_sub_rev]
  have hB_nn : 0 ≤ B x := (norm_nonneg _).trans (hB t ⟨Metric.mem_ball_self hδ, ht⟩ x)
  exact (norm_sub_le_of_hasDerivWithinAt_Ici ht hδ hF_deriv hB hs x).trans
    (mul_le_of_le_one_right hB_nn ((Metric.mem_ball.mp hs.1).le.trans (min_le_right δ 1)))

/-- Differentiation under the integral sign within `Ici 0` at `t ≥ 0` under a local integrable
bound on the within-derivative `F'`. -/
theorem hasDerivWithinAt_integral_Ici_of_dominated {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ → EuclideanSpace ℝ (Fin d) → E} {t : ℝ} (ht : 0 ≤ t)
    (hF_meas : ∀ s, 0 ≤ s → AEStronglyMeasurable (F s) volume)
    (hF_int : Integrable (F t) volume)
    (hF_deriv : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (fun u ↦ F u x) (F' s x) (Ici 0) s)
    (hF'_meas : AEStronglyMeasurable (F' t) volume)
    (h_dom : ∃ δ > 0, ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, Integrable B volume ∧
      ∀ s ∈ Metric.ball t δ ∩ Ici 0, ∀ x, ‖F' s x‖ ≤ B x) :
    HasDerivWithinAt (fun s ↦ ∫ x, F s x ∂volume) (∫ x, F' t x ∂volume) (Ici 0) t := by
  obtain ⟨δ, hδ, B, hB_int, hB⟩ := h_dom
  let K : Set ℝ := Metric.ball t (min δ 1) ∩ Ici 0
  have hK_nhds : K ∈ 𝓝[Ici 0] t := mem_nhdsWithin.mpr
    ⟨Metric.ball t (min δ 1), Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hδ zero_lt_one), fun _ hr ↦ hr⟩
  have hU_mem : K ∩ (Ici 0 \ {t}) ∈ 𝓝[Ici 0 \ {t}] t :=
    Filter.inter_mem (nhdsWithin_mono t sdiff_subset hK_nhds) self_mem_nhdsWithin
  have hF_int_K (s : ℝ) (hs : s ∈ K) : Integrable (F s) volume := by
    refine integrable_of_norm_sub_le (hF_meas s hs.2) hF_int hB_int (ae_of_all _ fun x ↦ ?_)
    rw [norm_sub_rev]
    have hB_nn : 0 ≤ B x := (norm_nonneg _).trans (hB t ⟨Metric.mem_ball_self hδ, ht⟩ x)
    exact (norm_sub_le_of_hasDerivWithinAt_Ici ht hδ hF_deriv hB hs x).trans
      (mul_le_of_le_one_right hB_nn ((Metric.mem_ball.mp hs.1).le.trans (min_le_right δ 1)))
  have hF'_int : Integrable (F' t) volume :=
    hB_int.mono' hF'_meas (ae_of_all _ fun x ↦ hB t ⟨Metric.mem_ball_self hδ, ht⟩ x)
  rw [hasDerivWithinAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  have h_diff_eq :
      (fun s ↦ slope (fun u ↦ ∫ x, F u x ∂volume) t s - ∫ x, F' t x ∂volume) =ᶠ[𝓝[Ici 0 \ {t}] t]
        fun s ↦ ∫ x, (slope (fun u ↦ F u x) t s - F' t x) ∂volume := by
    filter_upwards [hU_mem] with s hs
    have hsl : Integrable (fun x ↦ slope (fun u ↦ F u x) t s) volume :=
      (((hF_int_K s hs.1).sub hF_int).smul (s - t)⁻¹).congr
        (ae_of_all _ fun x ↦ by simp [slope_def_module])
    have h_smul : (s - t)⁻¹ • ∫ x, (F s x - F t x) ∂volume =
        ∫ x, slope (fun u ↦ F u x) t s ∂volume := by
      rw [← integral_smul]
      simp only [slope_def_module]
    rw [slope_def_module, ← integral_sub (hF_int_K s hs.1) hF_int, h_smul,
      ← integral_sub hsl hF'_int]
  rw [tendsto_congr' h_diff_eq]
  have hzero_int : (0 : E) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : E) ∂volume := by simp
  rw [hzero_int]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * B x) ?_ ?_
    (hB_int.const_mul 2) (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [hU_mem] with s hs
    exact (((hF_meas s hs.1.2).sub (hF_meas t ht)).const_smul (s - t)⁻¹).sub hF'_meas
  · filter_upwards [hU_mem] with s hs
    refine ae_of_all _ fun x ↦ ?_
    have hne : ‖s - t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs.2.2)
    have hsl_le : ‖slope (fun u ↦ F u x) t s‖ ≤ B x := by
      rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, ← Real.norm_eq_abs (s - t)]
      calc ‖s - t‖⁻¹ * ‖F s x - F t x‖
        _ ≤ ‖s - t‖⁻¹ * (B x * ‖s - t‖) :=
              mul_le_mul_of_nonneg_left
                (norm_sub_le_of_hasDerivWithinAt_Ici ht hδ hF_deriv hB hs.1 x)
                (inv_nonneg.mpr (norm_nonneg _))
        _ = B x := by rw [← mul_assoc, mul_comm _ (B x), mul_assoc, inv_mul_cancel₀ hne, mul_one]
    have ht_le : ‖F' t x‖ ≤ B x := hB t ⟨Metric.mem_ball_self hδ, ht⟩ x
    exact (norm_sub_le _ _).trans (by linarith)
  · have htend : Tendsto (fun s ↦ slope (fun u ↦ F u x) t s - F' t x)
        (𝓝[Ici 0 \ {t}] t) (𝓝 (F' t x - F' t x)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (hF_deriv t ht x)).sub tendsto_const_nhds
    simpa only [sub_self] using htend

/-! ### 2–3. Whole-space Euclidean integration by parts -/

private lemma integral_deriv_eq_zero_of_integrable {h h' : ℝ → ℝ}
    (hderiv : ∀ u : ℝ, HasDerivAt h (h' u) u)
    (hh : Integrable h volume) (hh' : Integrable h' volume) :
    ∫ u : ℝ, h' u ∂volume = 0 := by
  have htop : Tendsto h atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun u _ ↦ hderiv u)
      hh'.integrableOn hh.integrableOn
  have hbot : Tendsto h atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun u _ ↦ hderiv u)
      hh'.integrableOn hh.integrableOn
  simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto hderiv hh' hbot htop

/-- Divergence-free directional integral identity: for any globally differentiable `H : ℝ^d → ℝ`
such that both `H` and `∂_{x_i} H` are integrable on `ℝ^d`, `∫ ∂_{x_i} H(x) dx = 0`. -/
theorem integral_fderiv_single_eq_zero {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (i : Fin d)
    (hH : Differentiable ℝ H) (hH_int : Integrable H volume)
    (hdH_int : Integrable (fun x ↦ fderiv ℝ H x (EuclideanSpace.single i (1 : ℝ))) volume) :
    ∫ x, fderiv ℝ H x (EuclideanSpace.single i (1 : ℝ)) ∂volume = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
      let eFin := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      let eLp := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
      let Ψ : (ℝ × (Fin n → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) := eFin.symm.trans eLp.symm
      have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume := by
        rw [← Measure.volume_eq_prod]
        exact (MeasureTheory.volume_preserving_piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ ℝ) i).symm.trans
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
      have hΨ_apply (t : ℝ) (y : Fin n → ℝ) :
          Ψ (t, y) =
            WithLp.toLp 2 (i.insertNth (0 : ℝ) y : Fin (n + 1) → ℝ) +
              t • EuclideanSpace.single i (1 : ℝ) := by
        change WithLp.toLp 2 (i.insertNth (t : ℝ) y : Fin (n + 1) → ℝ) = _
        ext k
        rcases eq_or_ne k i with rfl | hk
        · simp [EuclideanSpace.single]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [EuclideanSpace.single, Fin.succAbove_ne]
      let H' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
        fun x ↦ fderiv ℝ H x (EuclideanSpace.single i (1 : ℝ))
      have hH_prod : Integrable (H ∘ Ψ) (volume.prod volume) :=
        (hΨ_mp.integrable_comp_emb Ψ.measurableEmbedding).mpr hH_int
      have hH'_prod : Integrable (H' ∘ Ψ) (volume.prod volume) :=
        (hΨ_mp.integrable_comp_emb Ψ.measurableEmbedding).mpr hdH_int
      have hderiv (y : Fin n → ℝ) (t : ℝ) :
          HasDerivAt (fun τ : ℝ ↦ H (Ψ (τ, y))) (H' (Ψ (t, y))) t := by
        let x₀ := WithLp.toLp 2 (i.insertNth (0 : ℝ) y : Fin (n + 1) → ℝ)
        let eᵢ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i (1 : ℝ)
        have hline : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • eᵢ) eᵢ t := by
          simpa using ((hasDerivAt_id t).smul_const eᵢ).const_add x₀
        have hcomp : HasDerivAt (fun τ : ℝ ↦ H (x₀ + τ • eᵢ)) (H' (Ψ (t, y))) t := by
          have hAt := (hH (Ψ (t, y))).hasFDerivAt
          rw [hΨ_apply t y] at hAt
          simpa only [H', eᵢ, Function.comp_def, hΨ_apply t y] using hAt.comp_hasDerivAt t hline
        exact hcomp.congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ by dsimp only; rw [hΨ_apply τ y])
      rw [← hΨ_mp.integral_comp']
      change ∫ p : ℝ × (Fin n → ℝ), (H' ∘ Ψ) p ∂(volume.prod volume) = 0
      rw [integral_prod_symm (H' ∘ Ψ) hH'_prod]
      have hzero : (fun y : Fin n → ℝ ↦ ∫ t : ℝ, H' (Ψ (t, y)) ∂volume) =ᵐ[volume] 0 := by
        filter_upwards [hH_prod.prod_left_ae, hH'_prod.prod_left_ae] with y hy hy'
        exact integral_deriv_eq_zero_of_integrable (hderiv y) hy hy'
      simp only [Function.comp_apply, integral_congr_ae hzero, Pi.zero_apply, integral_zero]

/-- Coordinatewise integration by parts on `EuclideanSpace ℝ (Fin d)`:
`∫ φ(x) ∂_{x_i} F(x) dx = - ∫ ∂_{x_i} φ(x) F(x) dx`. -/
theorem integral_fderiv_coord_eq_neg {d : ℕ}
    {φ F : EuclideanSpace ℝ (Fin d) → ℝ} (i : Fin d)
    (hφ : Differentiable ℝ φ) (hF : Differentiable ℝ F)
    (h_prod : Integrable (fun x ↦ φ x * F x) volume)
    (h_φdF : Integrable (fun x ↦ φ x * fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))) volume)
    (h_dφF : Integrable (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) * F x) volume) :
    ∫ x, φ x * fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) ∂volume =
      - ∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) * F x ∂volume := by
  have hderiv_eq (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y ↦ φ y * F y) x (EuclideanSpace.single i (1 : ℝ)) =
        φ x * fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) +
          fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) * F x := by
    rw [show (fun y ↦ φ y * F y) = φ * F from rfl,
      ((hφ x).hasFDerivAt.mul (hF x).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hd_int : Integrable
      (fun x ↦ fderiv ℝ (fun y ↦ φ y * F y) x (EuclideanSpace.single i (1 : ℝ))) volume := by
    simp_rw [hderiv_eq]
    exact h_φdF.add h_dφF
  have hzero := integral_fderiv_single_eq_zero i (hφ.mul hF) h_prod hd_int
  have hzero' : ∫ x, (φ x * fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) +
      fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) * F x) ∂volume = 0 := by
    rw [← hzero]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (hderiv_eq x).symm)
  rw [integral_add h_φdF h_dφF] at hzero'
  linarith

/-! ### 4–5. Divergence and matrix diffusion Laplacian integration by parts -/

/-- Divergence-form integration by parts on `EuclideanSpace ℝ (Fin d)`:
`∫ φ(x) (∇_x · V(x)) dx = - ∫ Dφ(x)(V(x)) dx`. -/
theorem integral_mul_divergenceField_eq {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : Differentiable ℝ φ) (hV : Differentiable ℝ V)
    (h_int₁ : ∀ i : Fin d,
      Integrable (fun x ↦ φ x * inner ℝ (V x) (EuclideanSpace.single i (1 : ℝ))) volume)
    (h_int₂ : ∀ i : Fin d,
      Integrable (fun x ↦
        φ x * inner ℝ (fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ))) volume)
    (h_int₃ : ∀ i : Fin d,
      Integrable (fun x ↦
        fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) *
          inner ℝ (V x) (EuclideanSpace.single i (1 : ℝ))) volume) :
    ∫ x, φ x * divergenceField V x ∂volume = - ∫ x, fderiv ℝ φ x (V x) ∂volume := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hcoord_at (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      HasFDerivAt (fun y ↦ inner ℝ (V y) (e i)) ((innerSL ℝ (e i)).comp (fderiv ℝ V x)) x :=
    ((innerSL ℝ (e i)).hasFDerivAt.comp x (hV x).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ real_inner_comm _ _)
  have hcoord_fderiv (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y ↦ inner ℝ (V y) (e i)) x (e i) =
        inner ℝ (fderiv ℝ V x (e i)) (e i) := by
    rw [(hcoord_at i x).fderiv]
    simp only [ContinuousLinearMap.comp_apply, coe_innerSL_apply, real_inner_comm]
  have hibp (i : Fin d) :
      ∫ x, φ x * inner ℝ (fderiv ℝ V x (e i)) (e i) ∂volume =
        - ∫ x, fderiv ℝ φ x (e i) * inner ℝ (V x) (e i) ∂volume := by
    have h2' : Integrable
        (fun x ↦ φ x * fderiv ℝ (fun y ↦ inner ℝ (V y) (e i)) x (EuclideanSpace.single i 1))
        volume := by
      simpa only [hcoord_fderiv, e] using h_int₂ i
    simpa only [hcoord_fderiv, e] using integral_fderiv_coord_eq_neg i hφ
      (fun x ↦ (hcoord_at i x).differentiableAt) (h_int₁ i) h2' (h_int₃ i)
  have hlhs_eq :
      (fun x ↦ φ x * divergenceField V x) =
        fun x ↦ ∑ i : Fin d, φ x * inner ℝ (fderiv ℝ V x (e i)) (e i) := by
    funext x
    simp only [divergenceField_def, Finset.mul_sum, e]
  have hrhs_eq :
      (fun x ↦ fderiv ℝ φ x (V x)) =
        fun x ↦ ∑ i : Fin d, fderiv ℝ φ x (e i) * inner ℝ (V x) (e i) := by
    funext x
    have hbasis : V x = ∑ i : Fin d, inner ℝ (V x) (e i) • e i := by
      refine ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (V x)).symm.trans
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp [e, EuclideanSpace.basisFun_apply, real_inner_comm]
    conv_lhs => rw [hbasis, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hlhs_eq, hrhs_eq]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ h_int₂ i),
    integral_finsetSum Finset.univ (fun i _ ↦ h_int₃ i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hibp i

private lemma fderiv_fderiv_apply_eq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y w₁) x w₂ = fderiv ℝ (fderiv ℝ f) x w₁ w₂ := by
  have hdiff2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ f y w₁)
      ((ContinuousLinearMap.apply ℝ ℝ w₁).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ w₁).hasFDerivAt.comp x (hdiff2 x).hasFDerivAt
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq w₂ w₁

/-- Second-order integration by parts for `matrixDiffusionLaplacian A`:
`∫ φ(x) ∑_{i,j} ∂_{x_i x_j} A_{ij}(x) dx = ∫ ∑_{i,j} (∂_{x_i x_j} φ)(x) A_{ij}(x) dx`. -/
theorem integral_mul_matrixDiffusionLaplacian_eq {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA : ∀ i j : Fin d, ContDiff ℝ 2 (fun x ↦ A x i j))
    (h_int₀ : ∀ i j : Fin d, Integrable (fun x ↦ φ x * A x i j) volume)
    (h_int₁ : ∀ i j : Fin d,
      Integrable (fun x ↦
        φ x * fderiv ℝ (fun z ↦ A z i j) x (EuclideanSpace.single j (1 : ℝ))) volume)
    (h_int₂ : ∀ i j : Fin d,
      Integrable (fun x ↦
        fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) * A x i j) volume)
    (h_int₃ : ∀ i j : Fin d,
      Integrable (fun x ↦
        φ x * fderiv ℝ (fun y ↦
          fderiv ℝ (fun z ↦ A z i j) y (EuclideanSpace.single j (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ))) volume)
    (h_int₄ : ∀ i j : Fin d,
      Integrable (fun x ↦
        fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ (fun z ↦ A z i j) x (EuclideanSpace.single j (1 : ℝ))) volume)
    (h_int₅ : ∀ i j : Fin d,
      Integrable (fun x ↦
        fderiv ℝ (fderiv ℝ φ) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
          A x i j) volume) :
    ∫ x, φ x * matrixDiffusionLaplacian A x ∂volume =
      ∫ x, ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fderiv ℝ φ) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
          A x i j ∂volume := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hdφ_diff (i : Fin d) : Differentiable ℝ (fun y ↦ fderiv ℝ φ y (e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).differentiable.comp
      ((hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num))
  have hA_diff (i j : Fin d) : Differentiable ℝ (fun z ↦ A z i j) :=
    (hA i j).differentiable (by norm_num)
  have hdA_diff (i j : Fin d) :
      Differentiable ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).differentiable.comp
      (((hA i j).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        (by norm_num))
  have hterm (i j : Fin d) :
      ∫ x, φ x * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) x (e i) ∂volume =
        ∫ x, fderiv ℝ (fderiv ℝ φ) x (e i) (e j) * A x i j ∂volume := by
    have hibp1 := integral_fderiv_coord_eq_neg i hφ_diff (hdA_diff i j)
      (h_int₁ i j) (h_int₃ i j) (h_int₄ i j)
    have h_int₅' :
        Integrable (fun x ↦
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (e i)) x (e j) * A x i j) volume :=
      (h_int₅ i j).congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [fderiv_fderiv_apply_eq hφ x (e i) (e j)])
    have hibp2 :
        ∫ x, fderiv ℝ φ x (e i) * fderiv ℝ (fun z ↦ A z i j) x (e j) ∂volume =
          - ∫ x, fderiv ℝ (fderiv ℝ φ) x (e i) (e j) * A x i j ∂volume := by
      have h2 := integral_fderiv_coord_eq_neg j (hdφ_diff i) (hA_diff i j)
        (h_int₂ i j) (h_int₄ i j) h_int₅'
      exact h2.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [fderiv_fderiv_apply_eq hφ x (e i) (e j)])))
    have h0_eq :
        ∫ x, (φ x * A x i j +
          φ x * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) x (e i)) ∂volume =
          ∫ x, (φ x * A x i j + fderiv ℝ (fderiv ℝ φ) x (e i) (e j) * A x i j) ∂volume := by
      rw [integral_add (h_int₀ i j) (h_int₃ i j), integral_add (h_int₀ i j) (h_int₅ i j),
        hibp1, hibp2, neg_neg]
    rw [integral_add (h_int₀ i j) (h_int₃ i j), integral_add (h_int₀ i j) (h_int₅ i j)] at h0_eq
    exact add_left_cancel h0_eq
  have hlhs_eq :
      (fun x ↦ φ x * matrixDiffusionLaplacian A x) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
          φ x * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) x (e i) := by
    funext x
    simp only [matrixDiffusionLaplacian_def, Finset.mul_sum, e]
  rw [hlhs_eq,
    integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ h_int₃ i j)),
    integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ h_int₅ i j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun j _ ↦ h_int₃ i j),
    integral_finsetSum Finset.univ (fun j _ ↦ h_int₅ i j)]
  exact Finset.sum_congr rfl fun j _ ↦ hterm i j

/-! ### 6. Bilinear diffusion matrix square identity -/

private lemma diffusionMatrix_transpose {d : ℕ} (kind : DiffusionKind)
    (y : EuclideanSpace ℝ (Fin d)) :
    (diffusionMatrix kind y)ᵀ = diffusionMatrix kind y := by
  cases kind with
  | isotropic =>
      ext i j
      simp [ConsensusBased.isotropicDiffusionMatrix_def, Matrix.one_apply, eq_comm]
  | anisotropic =>
      ext i j
      simp only [Matrix.transpose_apply, diffusionMatrix_anisotropic,
        ConsensusBased.anisotropicDiffusionMatrix_def, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma toLp_mulVec_single_eq_sum {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    (k : Fin d) :
    WithLp.toLp 2 (D *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp) =
      ∑ i : Fin d, D i k • EuclideanSpace.single i (1 : ℝ) := by
  let v : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (D *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp)
  refine ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' v).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  congr 1
  change (D *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp) i = D i k
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]

/-- Bilinear diffusion contraction identity: for any continuous bilinear map
`B : ℝ^d →L[ℝ] ℝ^d →L[ℝ] ℝ`,
`∑_{i,j} B(e_i, e_j) (D(y)^2)_{ij} = ∑_i B(D(y) e_i, D(y) e_i)`. -/
theorem sum_fderiv2_diffusionMatrix_sq_eq {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (kind : DiffusionKind) (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ∑ j : Fin d,
      B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
        (diffusionMatrix kind y * diffusionMatrix kind y) i j =
      ∑ i : Fin d,
        B (WithLp.toLp 2 (diffusionMatrix kind y *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp))
          (WithLp.toLp 2 (diffusionMatrix kind y *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)) := by
  let D := diffusionMatrix kind y
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hsymm : ∀ a b : Fin d, D a b = D b a := fun a b ↦ by
    have ht := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M b a)
      (diffusionMatrix_transpose kind y)
    simpa [D] using ht
  have hcol (k : Fin d) :
      B (WithLp.toLp 2 (D *ᵥ (e k).ofLp)) (WithLp.toLp 2 (D *ᵥ (e k).ofLp)) =
        ∑ i : Fin d, ∑ j : Fin d, B (e i) (e j) * (D i k * D k j) := by
    rw [toLp_mulVec_single_eq_sum D k]
    conv_lhs => arg 1; rw [map_sum]
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp_rw [map_smul, smul_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm j k]
    ring
  change ∑ i : Fin d, ∑ j : Fin d, B (e i) (e j) * (D * D) i j =
    ∑ k : Fin d, B (WithLp.toLp 2 (D *ᵥ (e k).ofLp)) (WithLp.toLp 2 (D *ᵥ (e k).ofLp))
  simp_rw [hcol]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum]

/-- Specialization of `sum_fderiv2_diffusionMatrix_sq_eq` to
`followerDiffusionTensor kind xHat f₀`. -/
theorem sum_fderiv2_followerDiffusionTensor_eq {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (kind : DiffusionKind) (xHat : EuclideanSpace ℝ (Fin d))
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ∑ j : Fin d,
      B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
        followerDiffusionTensor kind xHat f₀ x i j =
      f₀ x * ∑ i : Fin d,
        B (WithLp.toLp 2
            (diffusionMatrix kind (xHat - x) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp))
          (WithLp.toLp 2
            (diffusionMatrix kind (xHat - x) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)) := by
  have hrew :
      (∑ i : Fin d, ∑ j : Fin d,
        B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
          followerDiffusionTensor kind xHat f₀ x i j) =
        f₀ x * ∑ i : Fin d, ∑ j : Fin d,
          B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
            (diffusionMatrix kind (xHat - x) * diffusionMatrix kind (xHat - x)) i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [followerDiffusionTensor_def, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hrew, sum_fderiv2_diffusionMatrix_sq_eq B kind (xHat - x)]

/-! ### 7. Regularity, continuity, and polynomial domination bounds -/

/-- Entrywise expansion of `diffusionMatrix .isotropic y * diffusionMatrix .isotropic y`. -/
lemma diffusionMatrix_sq_apply_isotropic {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    (diffusionMatrix .isotropic y * diffusionMatrix .isotropic y) i j =
      if i = j then ‖y‖ ^ 2 else 0 := by
  simp only [diffusionMatrix_isotropic, ConsensusBased.isotropicDiffusionMatrix_def,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij; ring
  · simp

/-- Entrywise expansion of `diffusionMatrix .anisotropic y * diffusionMatrix .anisotropic y`. -/
lemma diffusionMatrix_sq_apply_anisotropic {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    (diffusionMatrix .anisotropic y * diffusionMatrix .anisotropic y) i j =
      if i = j then y i ^ 2 else 0 := by
  simp only [diffusionMatrix_anisotropic, ConsensusBased.anisotropicDiffusionMatrix_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij; ring
  · rfl

/-- Smoothness (`ContDiff ℝ n`) of every entry of `D(xHat - x)^2` for both isotropic and
anisotropic diffusion. -/
theorem contDiff_diffusionMatrix_sq_sub_entry {d : ℕ} {n : WithTop ℕ∞}
    (kind : DiffusionKind) (xHat : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ContDiff ℝ n
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (diffusionMatrix kind (xHat - x) * diffusionMatrix kind (xHat - x)) i j) := by
  have hsub : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ xHat - x) :=
    contDiff_const.sub contDiff_id
  cases kind with
  | isotropic =>
      simp_rw [diffusionMatrix_sq_apply_isotropic]
      split_ifs
      · exact hsub.norm_sq (𝕜 := ℝ)
      · exact contDiff_const
  | anisotropic =>
      simp_rw [diffusionMatrix_sq_apply_anisotropic]
      split_ifs
      · let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
        exact (p.contDiff.comp hsub).pow 2
      · exact contDiff_const

/-- `C^2` regularity of every matrix entry of `followerDiffusionTensor kind xHat f₀` when
`ContDiff ℝ 2 f₀` (for both `.isotropic` and `.anisotropic`). -/
theorem contDiff_followerDiffusionTensor_entry {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : ContDiff ℝ 2 f₀) (i j : Fin d) :
    ContDiff ℝ 2 (fun x ↦ followerDiffusionTensor kind xHat f₀ x i j) := by
  simp only [followerDiffusionTensor_def, Matrix.smul_apply, smul_eq_mul]
  exact hf₀.mul (contDiff_diffusionMatrix_sq_sub_entry kind xHat i j)

/-- `C^n` regularity of the drift vector field `y ↦ f y • (c - y)` when `ContDiff ℝ n f`. -/
theorem contDiff_smul_sub_const {d : ℕ} {n : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (c : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (fun y ↦ f y • (c - y)) :=
  hf.smul (contDiff_const.sub contDiff_id)

/-- Continuity of `divergenceField V` whenever `ContDiff ℝ 1 V`. -/
theorem continuous_divergenceField {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ContDiff ℝ 1 V) :
    Continuous (divergenceField V) := by
  change Continuous (fun x ↦ divergenceField V x)
  simp_rw [divergenceField_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact Continuous.inner
    ((hV.continuous_fderiv (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const)
    continuous_const

/-- Continuity of `matrixDiffusionLaplacian A` whenever `∀ i j, ContDiff ℝ 2 (fun x ↦ A x i j)`. -/
theorem continuous_matrixDiffusionLaplacian {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j : Fin d, ContDiff ℝ 2 (fun x ↦ A x i j)) :
    Continuous (matrixDiffusionLaplacian A) := by
  change Continuous (fun x ↦ matrixDiffusionLaplacian A x)
  simp_rw [matrixDiffusionLaplacian_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have h1 : ContDiff ℝ 1
      (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (EuclideanSpace.single j (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      ((hA i j).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  exact (h1.continuous_fderiv (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const

/-- Continuity of `followerRHS` when transition rates are continuous, `ContDiff ℝ 2 f₀`, and
`Continuous f₁`. -/
theorem continuous_followerRHS {d : ℕ} (kind : DiffusionKind)
    {π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLF : Continuous π_LF) (hFL : Continuous π_FL)
    (ν_F σ_F : ℝ) (M₁ xHat : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : ContDiff ℝ 2 f₀) (hf₁ : Continuous f₁) :
    Continuous (followerRHS kind π_LF π_FL ν_F σ_F M₁ xHat f₀ f₁) := by
  change Continuous (fun x ↦ followerRHS kind π_LF π_FL ν_F σ_F M₁ xHat f₀ f₁ x)
  simp_rw [followerRHS_def, transitionFollower_def]
  have htrans : Continuous (fun x ↦ π_LF x * f₁ x - π_FL x * f₀ x) :=
    (hLF.mul hf₁).sub (hFL.mul hf₀.continuous)
  have hdiff :=
    continuous_matrixDiffusionLaplacian (contDiff_followerDiffusionTensor_entry kind xHat hf₀)
  have hdiv := continuous_divergenceField (contDiff_smul_sub_const (hf₀.of_le (by norm_num)) M₁)
  exact (htrans.add (continuous_const.mul hdiff)).sub (continuous_const.mul hdiv)

/-- Continuity of `leaderRHS` when transition rates are continuous, `Continuous f₀`, and
`ContDiff ℝ 1 f₁`. -/
theorem continuous_leaderRHS {d : ℕ}
    {π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLF : Continuous π_LF) (hFL : Continuous π_FL)
    (ν_L ρ₁ : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : Continuous f₀) (hf₁ : ContDiff ℝ 1 f₁) :
    Continuous (leaderRHS π_LF π_FL ν_L ρ₁ xHat f₀ f₁) := by
  change Continuous (fun x ↦ leaderRHS π_LF π_FL ν_L ρ₁ xHat f₀ f₁ x)
  simp_rw [leaderRHS_def, transitionLeader_def]
  have htrans : Continuous (fun x ↦ π_FL x * f₀ x - π_LF x * f₁ x) :=
    (hFL.mul hf₀).sub (hLF.mul hf₁.continuous)
  have hdiv := continuous_divergenceField (contDiff_smul_sub_const hf₁ xHat)
  exact htrans.sub (continuous_const.mul hdiv)

/-! #### Elementary polynomial domination helpers -/

/-- For `0 ≤ r` and `m ≤ n`, `r ^ m ≤ 1 + r ^ n`. -/
lemma pow_le_one_add_pow {r : ℝ} (hr : 0 ≤ r) {m n : ℕ} (hmn : m ≤ n) :
    r ^ m ≤ 1 + r ^ n := by
  rcases le_total r 1 with hr1 | hr1
  · exact (pow_le_one₀ hr hr1).trans (le_add_of_nonneg_right (pow_nonneg hr n))
  · exact (pow_le_pow_right₀ hr1 hmn).trans (le_add_of_nonneg_left zero_le_one)

private lemma opNorm_clm2_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] E →L[ℝ] F) (u v : E) :
    ‖B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ :=
  (B u).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v))

private lemma norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  linarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_add_le_poly {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    ‖c‖ + ‖x‖ ≤ (1 + ‖c‖) * (1 + ‖x‖ ^ k) := by
  have hx1 : ‖x‖ ≤ 1 + ‖x‖ ^ k := by
    simpa only [pow_one] using pow_le_one_add_pow (norm_nonneg x) hk
  have hc1 : ‖c‖ ≤ ‖c‖ * (1 + ‖x‖ ^ k) :=
    le_mul_of_one_le_right (norm_nonneg c) (le_add_of_nonneg_right (pow_nonneg (norm_nonneg x) k))
  have hexp : (1 + ‖c‖) * (1 + ‖x‖ ^ k) = (1 + ‖x‖ ^ k) + ‖c‖ * (1 + ‖x‖ ^ k) := by ring
  linarith

private lemma norm_sub_le_poly {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    ‖c - x‖ ≤ (1 + ‖c‖) * (1 + ‖x‖ ^ k) :=
  (norm_sub_le c x).trans (norm_add_le_poly c x hk)

private lemma norm_sub_sq_le_poly {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    (hk : 2 ≤ k) :
    ‖c - x‖ ^ 2 ≤ 4 * (1 + ‖c‖ ^ 2) * (1 + ‖x‖ ^ k) := by
  have h2 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ k := pow_le_one_add_pow (norm_nonneg x) hk
  have hsq := norm_sub_sq_le_two_mul c x
  have hexp : 4 * (1 + ‖c‖ ^ 2) * (1 + ‖x‖ ^ k) =
      4 + 4 * ‖x‖ ^ k + 4 * ‖c‖ ^ 2 + 4 * (‖c‖ ^ 2 * ‖x‖ ^ k) := by ring
  linarith [sq_nonneg ‖c‖, pow_nonneg (norm_nonneg x) k,
    mul_nonneg (sq_nonneg ‖c‖) (pow_nonneg (norm_nonneg x) k)]

private lemma one_add_sq_mul_one_add_le {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (hk : 3 ≤ k) :
    (1 + r ^ 2) * (1 + r) ≤ 4 * (1 + r ^ k) := by
  have h1 : r ≤ 1 + r ^ k := by simpa only [pow_one] using pow_le_one_add_pow hr (by omega : 1 ≤ k)
  have h2 : r ^ 2 ≤ 1 + r ^ k := pow_le_one_add_pow hr (by omega : 2 ≤ k)
  have h3 : r ^ 3 ≤ 1 + r ^ k := pow_le_one_add_pow hr hk
  have hexp : (1 + r ^ 2) * (1 + r) = 1 + r + r ^ 2 + r ^ 3 := by ring
  linarith [pow_nonneg hr k]

private lemma one_add_sq_mul_add_sq_le {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) {k : ℕ}
    (hk : 4 ≤ k) :
    (1 + r ^ 2) * (c + r ^ 2) ≤ 4 * (1 + c) * (1 + r ^ k) := by
  have h2 : r ^ 2 ≤ 1 + r ^ k := pow_le_one_add_pow hr (by omega : 2 ≤ k)
  have h4 : r ^ 4 ≤ 1 + r ^ k := pow_le_one_add_pow hr hk
  have hcr : c * r ^ 2 ≤ c * (1 + r ^ k) := mul_le_mul_of_nonneg_left h2 hc
  have hexp1 : (1 + r ^ 2) * (c + r ^ 2) = c + c * r ^ 2 + r ^ 2 + r ^ 4 := by ring
  have hexp2 : 4 * (1 + c) * (1 + r ^ k) = 4 + 4 * r ^ k + 4 * c + 4 * (c * r ^ k) := by ring
  have hcr2 : c * (1 + r ^ k) = c + c * r ^ k := by ring
  linarith [pow_nonneg hr k, mul_nonneg hc (pow_nonneg hr k)]

private lemma norm_sq_weight_add_le_poly {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    (hk : 3 ≤ k) :
    (1 + ‖x‖ ^ 2) * (‖c‖ + ‖x‖) ≤ 4 * (1 + ‖c‖) * (1 + ‖x‖ ^ k) := by
  have hcx : ‖c‖ + ‖x‖ ≤ (1 + ‖c‖) * (1 + ‖x‖) := by
    have hexp : (1 + ‖c‖) * (1 + ‖x‖) = 1 + ‖x‖ + ‖c‖ + ‖c‖ * ‖x‖ := by ring
    linarith [mul_nonneg (norm_nonneg c) (norm_nonneg x)]
  refine (mul_le_mul_of_nonneg_left hcx (by positivity)).trans ?_
  refine (by ring : (1 + ‖x‖ ^ 2) * ((1 + ‖c‖) * (1 + ‖x‖)) =
    (1 + ‖c‖) * ((1 + ‖x‖ ^ 2) * (1 + ‖x‖))).le.trans ?_
  exact (mul_le_mul_of_nonneg_left (one_add_sq_mul_one_add_le (norm_nonneg x) hk)
    (by positivity)).trans_eq (by ring)

private lemma norm_sq_weight_sub_sq_le_poly {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    (hk : 4 ≤ k) :
    (1 + ‖x‖ ^ 2) * ‖c - x‖ ^ 2 ≤ 8 * (1 + ‖c‖ ^ 2) * (1 + ‖x‖ ^ k) := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_mul c x) (by positivity)).trans ?_
  refine (by ring : (1 + ‖x‖ ^ 2) * (2 * (‖c‖ ^ 2 + ‖x‖ ^ 2)) =
    2 * ((1 + ‖x‖ ^ 2) * (‖c‖ ^ 2 + ‖x‖ ^ 2))).le.trans ?_
  exact (mul_le_mul_of_nonneg_left
    (one_add_sq_mul_add_sq_le (norm_nonneg x) (sq_nonneg _) hk) two_pos.le).trans_eq (by ring)

/-! #### Drift vector field `y ↦ f y • (c - y)` bounds -/

private lemma fderiv_smul_sub_const {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (c : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ f y • (c - y)) x =
      f x • (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) +
        (fderiv ℝ f x).smulRight (c - x) := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ c - y)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
    simpa using (hasFDerivAt_id x).const_sub c
  exact (hf.hasFDerivAt.smul hsub).fderiv

/-- Pointwise norm bound for `f x • (c - x)` in terms of `(1 + ‖x‖ ^ k) * |f x|` (`1 ≤ k`). -/
theorem norm_smul_sub_const_le_poly {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    ‖f x • (c - x)‖ ≤ (1 + ‖c‖) * ((1 + ‖x‖ ^ k) * |f x|) := by
  rw [norm_smul, Real.norm_eq_abs, mul_comm |f x|]
  exact (mul_le_mul_of_nonneg_right (norm_sub_le_poly c x hk) (abs_nonneg _)).trans_eq (by ring)

/-- Weighted `(1 + ‖x‖ ^ 2)` norm bound for `f x • (c - x)` (`3 ≤ k`, covering `k = 3` for
`f₁` and `k = 4` for `f₀`). -/
theorem norm_sq_weight_smul_sub_const_le_poly {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 3 ≤ k) :
    (1 + ‖x‖ ^ 2) * ‖f x • (c - x)‖ ≤ 4 * (1 + ‖c‖) * ((1 + ‖x‖ ^ k) * |f x|) := by
  rw [norm_smul, Real.norm_eq_abs]
  have h2 : (1 + ‖x‖ ^ 2) * ‖c - x‖ ≤ 4 * (1 + ‖c‖) * (1 + ‖x‖ ^ k) :=
    (mul_le_mul_of_nonneg_left (norm_sub_le c x) (by positivity)).trans
      (norm_sq_weight_add_le_poly c x hk)
  refine (by ring : (1 + ‖x‖ ^ 2) * (|f x| * ‖c - x‖) =
    ((1 + ‖x‖ ^ 2) * ‖c - x‖) * |f x|).le.trans ?_
  exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans_eq (by ring)

/-- Pointwise operator-norm bound for `fderiv ℝ (fun y ↦ f y • (c - y)) x`. -/
theorem norm_fderiv_smul_sub_const_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (c : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun y ↦ f y • (c - y)) x‖ ≤
      (‖c‖ + ‖x‖) * ‖fderiv ℝ f x‖ + |f x| := by
  rw [fderiv_smul_sub_const hf c]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖f x • (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))‖ ≤ |f x| := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have h2 : ‖(fderiv ℝ f x).smulRight (c - x)‖ ≤ (‖c‖ + ‖x‖) * ‖fderiv ℝ f x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul ((fderiv ℝ f x).le_opNorm v) (norm_sub_le c x)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  linarith

/-- Polynomial domination bound for `‖fderiv ℝ (fun y ↦ f y • (c - y)) x‖` (`1 ≤ k`). -/
theorem norm_fderiv_smul_sub_const_le_poly {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (c : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    ‖fderiv ℝ (fun y ↦ f y • (c - y)) x‖ ≤
      (1 + ‖c‖) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ f x‖) + |f x| := by
  have h := norm_fderiv_smul_sub_const_le hf c
  have hmul := mul_le_mul_of_nonneg_right (norm_add_le_poly c x hk) (norm_nonneg (fderiv ℝ f x))
  linarith

/-- Weighted `(1 + ‖x‖ ^ 2)` operator-norm bound for `fderiv ℝ (fun y ↦ f y • (c - y)) x`
(`3 ≤ k`, covering `k = 3` for `f₁` and `k = 4` for `f₀`). -/
theorem norm_sq_weight_fderiv_smul_sub_const_le_poly {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (c : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 3 ≤ k) :
    (1 + ‖x‖ ^ 2) * ‖fderiv ℝ (fun y ↦ f y • (c - y)) x‖ ≤
      4 * (1 + ‖c‖) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ f x‖) + (1 + ‖x‖ ^ 2) * |f x| := by
  have h := mul_le_mul_of_nonneg_left (norm_fderiv_smul_sub_const_le hf c)
    (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)
  have hmul : (1 + ‖x‖ ^ 2) * ((‖c‖ + ‖x‖) * ‖fderiv ℝ f x‖) ≤
      4 * (1 + ‖c‖) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ f x‖) :=
    (by ring : (1 + ‖x‖ ^ 2) * ((‖c‖ + ‖x‖) * ‖fderiv ℝ f x‖) =
      ((1 + ‖x‖ ^ 2) * (‖c‖ + ‖x‖)) * ‖fderiv ℝ f x‖).le.trans
      ((mul_le_mul_of_nonneg_right (norm_sq_weight_add_le_poly c x hk)
        (norm_nonneg (fderiv ℝ f x))).trans_eq (by ring))
  linarith

/-- Pointwise second-derivative operator-norm bound for `y ↦ f y • (c - y)` when
`ContDiff ℝ 2 f`. -/
theorem norm_fderiv2_smul_sub_const_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (c x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y • (c - y))) x‖ ≤
      (‖c‖ + ‖x‖) * ‖fderiv ℝ (fderiv ℝ f) x‖ + 2 * ‖fderiv ℝ f x‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hf_diff := hf.differentiable (by norm_num)
  have hf2_diff :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have hsub : HasFDerivAt (fun y : E ↦ c - y) (-ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).const_sub c
  have hL1 : HasFDerivAt (fun y : E ↦ f y • (-ContinuousLinearMap.id ℝ E))
      (f x • (0 : E →L[ℝ] E →L[ℝ] E) + (fderiv ℝ f x).smulRight (-ContinuousLinearMap.id ℝ E)) x :=
    (hf_diff x).hasFDerivAt.smul (hasFDerivAt_const (-ContinuousLinearMap.id ℝ E) x)
  have hL2 : HasFDerivAt (fun y : E ↦ (fderiv ℝ f y).smulRight (c - y))
      (((ContinuousLinearMap.smulRightL ℝ E E (fderiv ℝ f x)).comp
          (-ContinuousLinearMap.id ℝ E)) +
        (((ContinuousLinearMap.smulRightL ℝ E E).comp (fderiv ℝ (fderiv ℝ f) x)).flip
          (c - x))) x :=
    ((ContinuousLinearMap.smulRightL ℝ E E).hasFDerivAt.comp x
      (hf2_diff x).hasFDerivAt).clm_apply hsub
  have hsum : HasFDerivAt (fun y : E ↦ fderiv ℝ (fun z ↦ f z • (c - z)) y)
      ((f x • (0 : E →L[ℝ] E →L[ℝ] E) + (fderiv ℝ f x).smulRight (-ContinuousLinearMap.id ℝ E)) +
        (((ContinuousLinearMap.smulRightL ℝ E E (fderiv ℝ f x)).comp
            (-ContinuousLinearMap.id ℝ E)) +
          (((ContinuousLinearMap.smulRightL ℝ E E).comp (fderiv ℝ (fderiv ℝ f) x)).flip
            (c - x)))) x :=
    (hL1.add hL2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      rw [Pi.add_apply]
      dsimp only
      exact fderiv_smul_sub_const (hf_diff y) c)
  rw [hsum.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have heval :
      ((f x • (0 : E →L[ℝ] E →L[ℝ] E) + (fderiv ℝ f x).smulRight (-ContinuousLinearMap.id ℝ E)) +
        (((ContinuousLinearMap.smulRightL ℝ E E (fderiv ℝ f x)).comp
            (-ContinuousLinearMap.id ℝ E)) +
          (((ContinuousLinearMap.smulRightL ℝ E E).comp (fderiv ℝ (fderiv ℝ f) x)).flip
            (c - x)))) u v =
        fderiv ℝ (fderiv ℝ f) x u v • (c - x) - fderiv ℝ f x v • u - fderiv ℝ f x u • v := by
    simp only [add_apply, smul_zero, zero_add, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply]
    change (fderiv ℝ f x u • (-ContinuousLinearMap.id ℝ E)) v +
      ((fderiv ℝ f x).smulRight (-u) v + (fderiv ℝ (fderiv ℝ f) x u).smulRight (c - x) v) = _
    simp only [smul_apply, neg_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_neg]
    abel
  rw [heval]
  have h1 : ‖fderiv ℝ (fderiv ℝ f) x u v • (c - x)‖ ≤
      (‖c‖ + ‖x‖) * ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (opNorm_clm2_le (fderiv ℝ (fderiv ℝ f) x) u v) (norm_sub_le c x)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : ‖fderiv ℝ f x v • u‖ ≤ ‖fderiv ℝ f x‖ * ‖u‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ((fderiv ℝ f x).le_opNorm v) (norm_nonneg u)).trans_eq
      (by ring)
  have h3 : ‖fderiv ℝ f x u • v‖ ≤ ‖fderiv ℝ f x‖ * ‖u‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((fderiv ℝ f x).le_opNorm u) (norm_nonneg v)
  have hsub1 :
      ‖fderiv ℝ (fderiv ℝ f) x u v • (c - x) - fderiv ℝ f x v • u - fderiv ℝ f x u • v‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) x u v • (c - x) - fderiv ℝ f x v • u‖ +
          ‖fderiv ℝ f x u • v‖ :=
    norm_sub_le _ _
  have hsub2 :
      ‖fderiv ℝ (fderiv ℝ f) x u v • (c - x) - fderiv ℝ f x v • u‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) x u v • (c - x)‖ + ‖fderiv ℝ f x v • u‖ :=
    norm_sub_le _ _
  have hexp :
      ((‖c‖ + ‖x‖) * ‖fderiv ℝ (fderiv ℝ f) x‖ + 2 * ‖fderiv ℝ f x‖) * ‖u‖ * ‖v‖ =
        (‖c‖ + ‖x‖) * ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖v‖ +
          ‖fderiv ℝ f x‖ * ‖u‖ * ‖v‖ + ‖fderiv ℝ f x‖ * ‖u‖ * ‖v‖ := by ring
  linarith

/-- Polynomial domination bound for `‖fderiv ℝ (fderiv ℝ (fun y ↦ f y • (c - y))) x‖` (`1 ≤ k`). -/
theorem norm_fderiv2_smul_sub_const_le_poly {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (c x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y • (c - y))) x‖ ≤
      (1 + ‖c‖) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ (fderiv ℝ f) x‖) + 2 * ‖fderiv ℝ f x‖ := by
  have h := norm_fderiv2_smul_sub_const_le hf c x
  have hmul := mul_le_mul_of_nonneg_right (norm_add_le_poly c x hk)
    (norm_nonneg (fderiv ℝ (fderiv ℝ f) x))
  linarith

/-! #### Diffusion tensor `followerDiffusionTensor kind xHat f₀` bounds -/

private lemma norm_diffusionMatrix_sq_sub_entry_le {d : ℕ} (kind : DiffusionKind)
    (xHat x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ‖(diffusionMatrix kind (xHat - x) * diffusionMatrix kind (xHat - x)) i j‖ ≤
      ‖xHat - x‖ ^ 2 := by
  rw [Real.norm_eq_abs]
  cases kind with
  | isotropic =>
      simp only [diffusionMatrix_sq_apply_isotropic]
      split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]
      · rw [abs_zero]; exact sq_nonneg _
  | anisotropic =>
      simp only [diffusionMatrix_sq_apply_anisotropic]
      split_ifs
      · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (xHat - x) i) 2
      · rw [abs_zero]; exact sq_nonneg _

private lemma norm_fderiv_diffusionMatrix_sq_sub_entry_le {d : ℕ} (kind : DiffusionKind)
    (xHat x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
        (diffusionMatrix kind (xHat - z) * diffusionMatrix kind (xHat - z)) i j) x‖ ≤
      2 * ‖xHat - x‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsub : HasFDerivAt (fun z : E ↦ xHat - z) (-ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).const_sub xHat
  cases kind with
  | isotropic =>
      simp_rw [diffusionMatrix_sq_apply_isotropic]
      split_ifs
      · rw [hsub.norm_sq.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.id_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
          Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have h1 := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (xHat - x) (-v)) two_pos.le
        rw [norm_neg] at h1
        have hexp : 2 * (‖xHat - x‖ * ‖v‖) = 2 * ‖xHat - x‖ * ‖v‖ := by ring
        linarith
      · simp
  | anisotropic =>
      simp_rw [diffusionMatrix_sq_apply_anisotropic]
      split_ifs
      · let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
        have hp2 : HasFDerivAt (fun z : E ↦ (xHat - z) i ^ 2)
            ((2 * (xHat - x) i) • (p.comp (-ContinuousLinearMap.id ℝ E))) x := by
          have hraw : HasFDerivAt (fun z : E ↦ (xHat - z) i ^ 2)
              (((2 : ℕ) • p (xHat - x) ^ (2 - 1)) •
                (p.comp (-ContinuousLinearMap.id ℝ E))) x :=
            (p.hasFDerivAt.comp x hsub).pow 2
          have hdeq : ((2 : ℕ) • p (xHat - x) ^ (2 - 1)) •
              (p.comp (-ContinuousLinearMap.id ℝ E)) =
              (2 * (xHat - x) i) • (p.comp (-ContinuousLinearMap.id ℝ E)) := by
            congr 1
            change (2 : ℕ) • (xHat - x).ofLp i ^ (2 - 1) = 2 * (xHat - x).ofLp i
            simp only [Nat.add_one_sub_one, pow_one, two_smul]
            ring
          rwa [hdeq] at hraw
        rw [hp2.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.id_apply, p, smul_eq_mul, Real.norm_eq_abs,
          abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have hxi : 2 * |(xHat - x).ofLp i| ≤ 2 * ‖xHat - x‖ := by
          simpa only [Real.norm_eq_abs] using
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (xHat - x) i) two_pos.le
        have hvi : |(-v).ofLp i| ≤ ‖v‖ := by
          simpa only [Real.norm_eq_abs, norm_neg] using PiLp.norm_apply_le (-v) i
        change 2 * |(xHat - x).ofLp i| * |(-v).ofLp i| ≤ 2 * ‖xHat - x‖ * ‖v‖
        exact mul_le_mul hxi hvi (abs_nonneg _) (by positivity)
      · simp

private lemma norm_fderiv2_diffusionMatrix_sq_sub_entry_le {d : ℕ} (kind : DiffusionKind)
    (xHat x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ‖fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
        (diffusionMatrix kind (xHat - z) * diffusionMatrix kind (xHat - z)) i j)) x‖ ≤ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsub : HasFDerivAt (fun z : E ↦ xHat - z) (-ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).const_sub xHat
  cases kind with
  | isotropic =>
      simp_rw [diffusionMatrix_sq_apply_isotropic]
      split_ifs
      · have hd1 : fderiv ℝ (fun z : E ↦ ‖xHat - z‖ ^ 2) =
            fun z : E ↦ (2 : ℝ) • ((innerSL ℝ (xHat - z)).comp (-ContinuousLinearMap.id ℝ E)) := by
          funext z
          have hz : HasFDerivAt (fun w : E ↦ xHat - w) (-ContinuousLinearMap.id ℝ E) z := by
            simpa using (hasFDerivAt_id z).const_sub xHat
          rw [hz.norm_sq.fderiv]; ext v; simp [two_smul]
        let L : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
          (ContinuousLinearMap.compL ℝ E E ℝ).flip (-ContinuousLinearMap.id ℝ E)
        have hd2 : HasFDerivAt
            (fun z : E ↦ (2 : ℝ) • ((innerSL ℝ (xHat - z)).comp (-ContinuousLinearMap.id ℝ E)))
            ((2 : ℝ) • ((L.comp (innerSL ℝ (E := E))).comp (-ContinuousLinearMap.id ℝ E))) x :=
          ((L.comp (innerSL ℝ (E := E))).hasFDerivAt.comp x hsub).const_smul (2 : ℝ)
        rw [hd1, hd2.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun u ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [L, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.compL_apply, neg_apply, ContinuousLinearMap.id_apply,
          coe_innerSL_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have h1 := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (-u) (-v)) two_pos.le
        rw [norm_neg, norm_neg] at h1
        have hexp : 2 * (‖u‖ * ‖v‖) = 2 * ‖u‖ * ‖v‖ := by ring
        linarith
      · have hf0 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext y v; simp
        rw [hf0, (hasFDerivAt_const (0 : E →L[ℝ] ℝ) x).fderiv, norm_zero]
        exact zero_le_two
  | anisotropic =>
      simp_rw [diffusionMatrix_sq_apply_anisotropic]
      split_ifs
      · let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
        let q0 : E →L[ℝ] ℝ := p.comp (-ContinuousLinearMap.id ℝ E)
        have hd1 : fderiv ℝ (fun z : E ↦ (xHat - z) i ^ 2) =
            fun z : E ↦ (2 * (xHat - z) i) • q0 := by
          funext z
          have hz : HasFDerivAt (fun w : E ↦ xHat - w) (-ContinuousLinearMap.id ℝ E) z := by
            simpa using (hasFDerivAt_id z).const_sub xHat
          have hraw : HasFDerivAt (fun w : E ↦ (xHat - w) i ^ 2)
              (((2 : ℕ) • p (xHat - z) ^ (2 - 1)) •
                (p.comp (-ContinuousLinearMap.id ℝ E))) z :=
            (p.hasFDerivAt.comp z hz).pow 2
          have hdeq : ((2 : ℕ) • p (xHat - z) ^ (2 - 1)) •
              (p.comp (-ContinuousLinearMap.id ℝ E)) = (2 * (xHat - z) i) • q0 := by
            congr 1
            change (2 : ℕ) • (xHat - z).ofLp i ^ (2 - 1) = 2 * (xHat - z).ofLp i
            simp only [Nat.add_one_sub_one, pow_one, two_smul]
            ring
          rw [hdeq] at hraw
          exact hraw.fderiv
        have hcoeff : HasFDerivAt (fun z : E ↦ 2 * (xHat - z) i) ((2 : ℝ) • q0) x :=
          (p.hasFDerivAt.comp x hsub).const_mul 2
        have hd2 : HasFDerivAt (fun z : E ↦ (2 * (xHat - z) i) • q0)
            ((2 * (xHat - x) i) • (0 : E →L[ℝ] E →L[ℝ] ℝ) +
              ((2 : ℝ) • q0).smulRight q0) x :=
          hcoeff.smul (hasFDerivAt_const q0 x)
        rw [hd1, hd2.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun u ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [smul_apply, smul_zero, zero_add, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
          q0, p, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have hui : |(-u).ofLp i| ≤ ‖u‖ := by
          simpa only [Real.norm_eq_abs, norm_neg] using PiLp.norm_apply_le (-u) i
        have hvi : |(-v).ofLp i| ≤ ‖v‖ := by
          simpa only [Real.norm_eq_abs, norm_neg] using PiLp.norm_apply_le (-v) i
        change 2 * |(-u).ofLp i| * |(-v).ofLp i| ≤ 2 * ‖u‖ * ‖v‖
        exact mul_le_mul (mul_le_mul_of_nonneg_left hui two_pos.le) hvi
          (abs_nonneg _) (by positivity)
      · have hf0 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext y v; simp
        rw [hf0, (hasFDerivAt_const (0 : E →L[ℝ] ℝ) x).fderiv, norm_zero]
        exact zero_le_two

private lemma norm_fderiv_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun z ↦ f z * g z) x‖ ≤
      |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := by
  change ‖fderiv ℝ (f * g) x‖ ≤ _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma norm_fderiv2_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ f z * g z)) x‖ ≤
      |f x| * ‖fderiv ℝ (fderiv ℝ g) x‖ +
        2 * ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ +
        |g x| * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have hf_diff := hf.differentiable (by norm_num)
  have hg_diff := hg.differentiable (by norm_num)
  have hf2_diff :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have hg2_diff :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have hd1 : fderiv ℝ (fun z ↦ f z * g z) =
      fun z ↦ f z • fderiv ℝ g z + g z • fderiv ℝ f z := funext fun z ↦ by
    change fderiv ℝ (f * g) z = _
    exact ((hf_diff z).hasFDerivAt.mul (hg_diff z).hasFDerivAt).fderiv
  have hd2 : HasFDerivAt (fun z ↦ f z • fderiv ℝ g z + g z • fderiv ℝ f z)
      ((f x • fderiv ℝ (fderiv ℝ g) x + (fderiv ℝ f x).smulRight (fderiv ℝ g x)) +
        (g x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ g x).smulRight (fderiv ℝ f x))) x :=
    ((hf_diff x).hasFDerivAt.smul (hg2_diff x).hasFDerivAt).add
      ((hg_diff x).hasFDerivAt.smul (hf2_diff x).hasFDerivAt)
  rw [hd1, hd2.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have heval :
      ((f x • fderiv ℝ (fderiv ℝ g) x + (fderiv ℝ f x).smulRight (fderiv ℝ g x)) +
        (g x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ g x).smulRight (fderiv ℝ f x))) u v =
        f x * fderiv ℝ (fderiv ℝ g) x u v + fderiv ℝ f x u * fderiv ℝ g x v +
          fderiv ℝ g x u * fderiv ℝ f x v + g x * fderiv ℝ (fderiv ℝ f) x u v := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  rw [heval, Real.norm_eq_abs]
  have ha : |f x * fderiv ℝ (fderiv ℝ g) x u v| ≤
      |f x| * ‖fderiv ℝ (fderiv ℝ g) x‖ * ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (opNorm_clm2_le (fderiv ℝ (fderiv ℝ g) x) u v)
      (abs_nonneg _)).trans_eq (by ring)
  have hb : |fderiv ℝ f x u * fderiv ℝ g x v| ≤
      ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ * ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact (mul_le_mul ((fderiv ℝ f x).le_opNorm u) ((fderiv ℝ g x).le_opNorm v)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hc : |fderiv ℝ g x u * fderiv ℝ f x v| ≤
      ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ * ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact (mul_le_mul ((fderiv ℝ g x).le_opNorm u) ((fderiv ℝ f x).le_opNorm v)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hd : |g x * fderiv ℝ (fderiv ℝ f) x u v| ≤
      |g x| * ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (opNorm_clm2_le (fderiv ℝ (fderiv ℝ f) x) u v)
      (abs_nonneg _)).trans_eq (by ring)
  have htri1 :
      |f x * fderiv ℝ (fderiv ℝ g) x u v + fderiv ℝ f x u * fderiv ℝ g x v +
          fderiv ℝ g x u * fderiv ℝ f x v + g x * fderiv ℝ (fderiv ℝ f) x u v| ≤
        |f x * fderiv ℝ (fderiv ℝ g) x u v + fderiv ℝ f x u * fderiv ℝ g x v +
          fderiv ℝ g x u * fderiv ℝ f x v| + |g x * fderiv ℝ (fderiv ℝ f) x u v| :=
    abs_add_le _ _
  have htri2 :
      |f x * fderiv ℝ (fderiv ℝ g) x u v + fderiv ℝ f x u * fderiv ℝ g x v +
          fderiv ℝ g x u * fderiv ℝ f x v| ≤
        |f x * fderiv ℝ (fderiv ℝ g) x u v + fderiv ℝ f x u * fderiv ℝ g x v| +
          |fderiv ℝ g x u * fderiv ℝ f x v| :=
    abs_add_le _ _
  have htri3 :
      |f x * fderiv ℝ (fderiv ℝ g) x u v + fderiv ℝ f x u * fderiv ℝ g x v| ≤
        |f x * fderiv ℝ (fderiv ℝ g) x u v| + |fderiv ℝ f x u * fderiv ℝ g x v| :=
    abs_add_le _ _
  have hexp :
      (|f x| * ‖fderiv ℝ (fderiv ℝ g) x‖ + 2 * ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ +
          |g x| * ‖fderiv ℝ (fderiv ℝ f) x‖) * ‖u‖ * ‖v‖ =
        |f x| * ‖fderiv ℝ (fderiv ℝ g) x‖ * ‖u‖ * ‖v‖ +
          ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ * ‖u‖ * ‖v‖ +
          ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ * ‖u‖ * ‖v‖ +
          |g x| * ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖v‖ := by ring
  linarith

/-- Pointwise entry norm bound for `followerDiffusionTensor kind xHat f₀`. -/
theorem norm_followerDiffusionTensor_entry_le {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ‖followerDiffusionTensor kind xHat f₀ x i j‖ ≤ ‖xHat - x‖ ^ 2 * |f₀ x| := by
  simp only [followerDiffusionTensor_def, Matrix.smul_apply, smul_eq_mul, norm_mul,
    Real.norm_eq_abs]
  rw [mul_comm |f₀ x|]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using norm_diffusionMatrix_sq_sub_entry_le kind xHat x i j)
    (abs_nonneg _)

/-- Polynomial domination bound for `‖followerDiffusionTensor kind xHat f₀ x i j‖` (`2 ≤ k`). -/
theorem norm_followerDiffusionTensor_entry_le_poly {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) {k : ℕ} (hk : 2 ≤ k) :
    ‖followerDiffusionTensor kind xHat f₀ x i j‖ ≤
      4 * (1 + ‖xHat‖ ^ 2) * ((1 + ‖x‖ ^ k) * |f₀ x|) :=
  (norm_followerDiffusionTensor_entry_le kind xHat f₀ x i j).trans
    ((mul_le_mul_of_nonneg_right (norm_sub_sq_le_poly xHat x hk) (abs_nonneg _)).trans_eq
      (by ring))

/-- Weighted `(1 + ‖x‖ ^ 2)` entry norm bound for `followerDiffusionTensor kind xHat f₀`
(`4 ≤ k`). -/
theorem norm_sq_weight_followerDiffusionTensor_entry_le_poly {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) {k : ℕ} (hk : 4 ≤ k) :
    (1 + ‖x‖ ^ 2) * ‖followerDiffusionTensor kind xHat f₀ x i j‖ ≤
      8 * (1 + ‖xHat‖ ^ 2) * ((1 + ‖x‖ ^ k) * |f₀ x|) := by
  have h1 := norm_followerDiffusionTensor_entry_le kind xHat f₀ x i j
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  refine (by ring : (1 + ‖x‖ ^ 2) * (‖xHat - x‖ ^ 2 * |f₀ x|) =
    ((1 + ‖x‖ ^ 2) * ‖xHat - x‖ ^ 2) * |f₀ x|).le.trans ?_
  exact (mul_le_mul_of_nonneg_right (norm_sq_weight_sub_sq_le_poly xHat x hk)
    (abs_nonneg _)).trans_eq (by ring)

/-- Pointwise first-derivative operator-norm bound for entries of
`followerDiffusionTensor kind xHat f₀`. -/
theorem norm_fderiv_followerDiffusionTensor_entry_le {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf₀ : DifferentiableAt ℝ f₀ x) (i j : Fin d) :
    ‖fderiv ℝ (fun z ↦ followerDiffusionTensor kind xHat f₀ z i j) x‖ ≤
      2 * ‖xHat - x‖ * |f₀ x| + ‖xHat - x‖ ^ 2 * ‖fderiv ℝ f₀ x‖ := by
  have hrew : (fun z ↦ followerDiffusionTensor kind xHat f₀ z i j) =
      fun z ↦ f₀ z *
        (diffusionMatrix kind (xHat - z) * diffusionMatrix kind (xHat - z)) i j :=
    funext fun z ↦ by simp only [followerDiffusionTensor_def, Matrix.smul_apply, smul_eq_mul]
  rw [hrew]
  have hq_diff :=
    (contDiff_diffusionMatrix_sq_sub_entry (n := 1) kind xHat i j).differentiable
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hmul := norm_fderiv_mul_le hf₀ (hq_diff x)
  have hq0 := norm_diffusionMatrix_sq_sub_entry_le kind xHat x i j
  have hq1 := norm_fderiv_diffusionMatrix_sq_sub_entry_le kind xHat x i j
  rw [Real.norm_eq_abs] at hq0
  have ha : |f₀ x| * ‖fderiv ℝ (fun z ↦
      (diffusionMatrix kind (xHat - z) * diffusionMatrix kind (xHat - z)) i j) x‖ ≤
      2 * ‖xHat - x‖ * |f₀ x| :=
    (mul_le_mul_of_nonneg_left hq1 (abs_nonneg (f₀ x))).trans_eq (by ring)
  have hb := mul_le_mul_of_nonneg_right hq0 (norm_nonneg (fderiv ℝ f₀ x))
  linarith

/-- Polynomial domination bound for
`‖fderiv ℝ (fun z ↦ followerDiffusionTensor kind xHat f₀ z i j) x‖` (`2 ≤ k`). -/
theorem norm_fderiv_followerDiffusionTensor_entry_le_poly {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf₀ : DifferentiableAt ℝ f₀ x) (i j : Fin d)
    {k : ℕ} (hk : 2 ≤ k) :
    ‖fderiv ℝ (fun z ↦ followerDiffusionTensor kind xHat f₀ z i j) x‖ ≤
      2 * (1 + ‖xHat‖) * ((1 + ‖x‖ ^ k) * |f₀ x|) +
        4 * (1 + ‖xHat‖ ^ 2) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ f₀ x‖) := by
  have h := norm_fderiv_followerDiffusionTensor_entry_le kind xHat hf₀ i j
  have ha : 2 * ‖xHat - x‖ * |f₀ x| ≤ 2 * (1 + ‖xHat‖) * ((1 + ‖x‖ ^ k) * |f₀ x|) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_sub_le_poly xHat x (by omega : 1 ≤ k)) two_pos.le)
      (abs_nonneg _)).trans_eq (by ring)
  have hb : ‖xHat - x‖ ^ 2 * ‖fderiv ℝ f₀ x‖ ≤
      4 * (1 + ‖xHat‖ ^ 2) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ f₀ x‖) :=
    (mul_le_mul_of_nonneg_right (norm_sub_sq_le_poly xHat x hk)
      (norm_nonneg (fderiv ℝ f₀ x))).trans_eq (by ring)
  linarith

/-- Pointwise second-derivative operator-norm bound for entries of
`followerDiffusionTensor kind xHat f₀` when `ContDiff ℝ 2 f₀`. -/
theorem norm_fderiv2_followerDiffusionTensor_entry_le {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : ContDiff ℝ 2 f₀) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ followerDiffusionTensor kind xHat f₀ z i j)) x‖ ≤
      2 * |f₀ x| + 4 * ‖xHat - x‖ * ‖fderiv ℝ f₀ x‖ +
        ‖xHat - x‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) x‖ := by
  have hrew : (fun z ↦ followerDiffusionTensor kind xHat f₀ z i j) =
      fun z ↦ f₀ z *
        (diffusionMatrix kind (xHat - z) * diffusionMatrix kind (xHat - z)) i j :=
    funext fun z ↦ by simp only [followerDiffusionTensor_def, Matrix.smul_apply, smul_eq_mul]
  rw [hrew]
  have hmul := norm_fderiv2_mul_le hf₀ (contDiff_diffusionMatrix_sq_sub_entry kind xHat i j) x
  have hq0 := norm_diffusionMatrix_sq_sub_entry_le kind xHat x i j
  have hq1 := norm_fderiv_diffusionMatrix_sq_sub_entry_le kind xHat x i j
  have hq2 := norm_fderiv2_diffusionMatrix_sq_sub_entry_le kind xHat x i j
  rw [Real.norm_eq_abs] at hq0
  have ha : |f₀ x| * ‖fderiv ℝ (fderiv ℝ (fun z ↦
      (diffusionMatrix kind (xHat - z) * diffusionMatrix kind (xHat - z)) i j)) x‖ ≤
      2 * |f₀ x| :=
    (mul_le_mul_of_nonneg_left hq2 (abs_nonneg (f₀ x))).trans_eq (by ring)
  have hb : 2 * ‖fderiv ℝ f₀ x‖ * ‖fderiv ℝ (fun z ↦
      (diffusionMatrix kind (xHat - z) * diffusionMatrix kind (xHat - z)) i j) x‖ ≤
      4 * ‖xHat - x‖ * ‖fderiv ℝ f₀ x‖ :=
    (mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ 2 * ‖fderiv ℝ f₀ x‖)).trans_eq
      (by ring)
  have hc := mul_le_mul_of_nonneg_right hq0 (norm_nonneg (fderiv ℝ (fderiv ℝ f₀) x))
  linarith

/-- Polynomial domination bound for
`‖fderiv ℝ (fderiv ℝ (fun z ↦ followerDiffusionTensor kind xHat f₀ z i j)) x‖` (`2 ≤ k`). -/
theorem norm_fderiv2_followerDiffusionTensor_entry_le_poly {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : ContDiff ℝ 2 f₀) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d)
    {k : ℕ} (hk : 2 ≤ k) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ followerDiffusionTensor kind xHat f₀ z i j)) x‖ ≤
      2 * |f₀ x| +
        4 * (1 + ‖xHat‖) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ f₀ x‖) +
        4 * (1 + ‖xHat‖ ^ 2) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ (fderiv ℝ f₀) x‖) := by
  have h := norm_fderiv2_followerDiffusionTensor_entry_le kind xHat hf₀ x i j
  have hb : 4 * ‖xHat - x‖ * ‖fderiv ℝ f₀ x‖ ≤
      4 * (1 + ‖xHat‖) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ f₀ x‖) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_sub_le_poly xHat x (by omega : 1 ≤ k)) (by norm_num))
      (norm_nonneg (fderiv ℝ f₀ x))).trans_eq (by ring)
  have hc : ‖xHat - x‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) x‖ ≤
      4 * (1 + ‖xHat‖ ^ 2) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ (fderiv ℝ f₀) x‖) :=
    (mul_le_mul_of_nonneg_right (norm_sub_sq_le_poly xHat x hk)
      (norm_nonneg (fderiv ℝ (fderiv ℝ f₀) x))).trans_eq (by ring)
  linarith

/-- Weighted `(1 + ‖x‖ ^ 2)` second-derivative operator-norm bound for entries of
`followerDiffusionTensor kind xHat f₀` (`4 ≤ k`). -/
theorem norm_sq_weight_fderiv2_followerDiffusionTensor_entry_le_poly {d : ℕ}
    (kind : DiffusionKind) (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : ContDiff ℝ 2 f₀)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) {k : ℕ} (hk : 4 ≤ k) :
    (1 + ‖x‖ ^ 2) *
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ followerDiffusionTensor kind xHat f₀ z i j)) x‖ ≤
      4 * ((1 + ‖x‖ ^ k) * |f₀ x|) +
        16 * (1 + ‖xHat‖) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ f₀ x‖) +
        8 * (1 + ‖xHat‖ ^ 2) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ (fderiv ℝ f₀) x‖) := by
  have h := mul_le_mul_of_nonneg_left
    (norm_fderiv2_followerDiffusionTensor_entry_le kind xHat hf₀ x i j)
    (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)
  have h2 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ k := pow_le_one_add_pow (norm_nonneg x) (by omega : 2 ≤ k)
  have ha0 : (1 + ‖x‖ ^ 2) * 2 ≤ 4 * (1 + ‖x‖ ^ k) := by
    linarith [pow_nonneg (norm_nonneg x) k]
  have ha : (1 + ‖x‖ ^ 2) * (2 * |f₀ x|) ≤ 4 * ((1 + ‖x‖ ^ k) * |f₀ x|) := by
    calc (1 + ‖x‖ ^ 2) * (2 * |f₀ x|)
      _ = (1 + ‖x‖ ^ 2) * 2 * |f₀ x| := by ring
      _ ≤ 4 * (1 + ‖x‖ ^ k) * |f₀ x| := mul_le_mul_of_nonneg_right ha0 (abs_nonneg (f₀ x))
      _ = 4 * ((1 + ‖x‖ ^ k) * |f₀ x|) := by ring
  have hb : (1 + ‖x‖ ^ 2) * (4 * ‖xHat - x‖ * ‖fderiv ℝ f₀ x‖) ≤
      16 * (1 + ‖xHat‖) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ f₀ x‖) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_sub_le xHat x) (by norm_num))
      (norm_nonneg (fderiv ℝ f₀ x))) (by positivity)).trans ?_
    refine (by ring : (1 + ‖x‖ ^ 2) * (4 * (‖xHat‖ + ‖x‖) * ‖fderiv ℝ f₀ x‖) =
      4 * ((1 + ‖x‖ ^ 2) * (‖xHat‖ + ‖x‖)) * ‖fderiv ℝ f₀ x‖).le.trans ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_sq_weight_add_le_poly xHat x (by omega : 3 ≤ k))
        (by norm_num)) (norm_nonneg (fderiv ℝ f₀ x))).trans_eq (by ring)
  have hc : (1 + ‖x‖ ^ 2) * (‖xHat - x‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) x‖) ≤
      8 * (1 + ‖xHat‖ ^ 2) * ((1 + ‖x‖ ^ k) * ‖fderiv ℝ (fderiv ℝ f₀) x‖) :=
    (by ring : (1 + ‖x‖ ^ 2) * (‖xHat - x‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) x‖) =
      ((1 + ‖x‖ ^ 2) * ‖xHat - x‖ ^ 2) * ‖fderiv ℝ (fderiv ℝ f₀) x‖).le.trans
      ((mul_le_mul_of_nonneg_right (norm_sq_weight_sub_sq_le_poly xHat x hk)
        (norm_nonneg (fderiv ℝ (fderiv ℝ f₀) x))).trans_eq (by ring))
  linarith

end Papers.arxiv_2306_09199
