/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Ion Necoara, Dirk A. Lorenz,
   "Acceleration and restart for the randomized Bregman-Kaczmarz method", arXiv:2310.17338,
   https://arxiv.org/abs/2310.17338, DOI: https://doi.org/10.1016/j.laa.2024.07.009. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2310_17338.RegularityConditions
public import Papers.arxiv_2310_17338.SublinearRates

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# Global Dual Error Bounds, Polyak–Łojasiewicz Inequality, and Sparse Constants

Section 4.2 (error-bound part) and Section 2 Example 2.8(1) of Tondji, Necoara, and Lorenz,
*Acceleration and restart for the randomized Bregman-Kaczmarz method* (`arXiv:2310.17338`):

- Global dual Polyak–Łojasiewicz inequality and primal-dual error bound under calmness, linear
  regularity, and linear subdifferential growth
  (`Papers.arxiv_2310_17338.dual_error_bound_of_regularity`).
- Minimum nonzero entry magnitude `Papers.arxiv_2310_17338.absMinNz`, smallest positive
  singular value `Papers.arxiv_2310_17338.posSingValMin`, and nonzero column-submatrix minimum
  singular value `Papers.arxiv_2310_17338.tildeSigmaMin`.
- Explicit sparse $\ell_1 + \frac{1}{2}\|\cdot\|_2^2$ error bound constant
  `γ(x̂) = tildeσ_min(A)⁻² (|x̂|_{min} + 2λ) / |x̂|_{min}` via polyhedral active-cone
  decomposition (`Papers.arxiv_2310_17338.sparse_bregman_error_bound`), together with the general
  `x̂ = 0` case (`Papers.arxiv_2310_17338.sparse_bregman_error_bound_exists`) and
  non-strongly-convex PL witness (`Papers.arxiv_2310_17338.sparseDual_pl_and_not_strongConvex`).

## Main declarations

- `Papers.arxiv_2310_17338.dual_error_bound_of_regularity`
- `Papers.arxiv_2310_17338.absMinNz`, `Papers.arxiv_2310_17338.absMinNz_pos`,
  `Papers.arxiv_2310_17338.absMinNz_le`
- `Papers.arxiv_2310_17338.posSingValMin`, `Papers.arxiv_2310_17338.posSingValMin_pos`,
  `Papers.arxiv_2310_17338.posSingValMin_mul_norm_le`
- `Papers.arxiv_2310_17338.tildeSigmaMin`, `Papers.arxiv_2310_17338.tildeSigmaMin_pos`,
  `Papers.arxiv_2310_17338.tildeSigmaMin_mul_norm_le`
- `Papers.arxiv_2310_17338.sparse_bregman_error_bound`,
  `Papers.arxiv_2310_17338.sparse_bregman_error_bound_exists`,
  `Papers.arxiv_2310_17338.sparseDual_pl_and_not_strongConvex`

## Source correspondence

Corresponds to `arbk_new.tex` (Sections 2 & 4.2, lines 388–395
and 659–698):
- `\label{ex:pl_function}`(1)
- `\label{exmp:EBsparse}`, `\label{eq:pl_constant}`
- `\label{th:error_bounds_equality}`, `\label{eq:EB}`

## Formalization Notes

None in the error-bound inequalities (note that `\label{ex:pl_function}`(1) cites
`\label{eq:pl_constant}` for `\mu`, where `\label{eq:pl_constant}` computes `\gamma(\hat x)` and
the PL modulus is `\mu = (2\gamma(\hat x))^{-1}`).
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2310_17338

section GeneralErrorBound

private lemma exists_adjoint_lower_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
      (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ
    V ≠ ⊥ → ∃ c > 0, ∀ w ∈ V, c * ‖w‖ ≤ ‖(matrixCLM A).adjoint w‖ := by
  intro V hV
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  let S : Set (EuclideanSpace ℝ (Fin m)) := (V : Set _) ∩ sphere 0 1
  have hS_ne : S.Nonempty := ⟨‖v₀‖⁻¹ • v₀, V.smul_mem _ hv₀_mem,
    by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]⟩
  have hS_comp : IsCompact S :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).inter_left V.isClosed_of_finiteDimensional
  have hcont_adj :
      ContinuousOn (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖(matrixCLM A).adjoint y‖) S :=
    (continuous_norm.comp (matrixCLM A).adjoint.continuous).continuousOn
  obtain ⟨yS, hyS_mem, hyS_min⟩ := hS_comp.exists_isMinOn hS_ne hcont_adj
  let c : ℝ := ‖(matrixCLM A).adjoint yS‖
  have hc_pos : 0 < c := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hy_ker : yS ∈ LinearMap.ker (matrixCLM A).adjoint.toLinearMap := h0
    have hy_orth : yS ∈ (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ := hyS_mem.1
    have hy0 : yS = 0 := inner_self_eq_zero.mp (hy_orth yS hy_ker)
    have h1 : ‖yS‖ = 1 := mem_sphere_zero_iff_norm.mp hyS_mem.2
    rw [hy0, norm_zero] at h1
    norm_num at h1
  refine ⟨c, hc_pos, fun w hw ↦ ?_⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hu_mem : (‖w‖⁻¹ • w) ∈ S := ⟨V.smul_mem _ hw,
      by simp [norm_smul, inv_mul_cancel₀ hw_pos.ne']⟩
    have hmin : c ≤ ‖(matrixCLM A).adjoint (‖w‖⁻¹ • w)‖ := hyS_min hu_mem
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)] at hmin
    rw [mul_comm]
    exact (le_inv_mul_iff₀ hw_pos).mp hmin

private lemma dual_error_bound_bot {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ x₀, matrixCLM A x₀ = b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f)
    (hV : (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ = ⊥) :
    ∃ γ > 0, ∀ (x d : EuclideanSpace ℝ (Fin n)),
      d ∈ Optimization.hilbertSubdiff f x →
      d ∈ LinearMap.range (matrixCLM A).adjoint.toLinearMap →
      Optimization.subgradBregmanDiv f d (primalSol A b f) x ≤ γ * ‖matrixCLM A x - b‖ ^ 2 := by
  let xHat := primalSol A b f
  have hxHat_feas : matrixCLM A xHat = b := (primalSol_spec hσ A b hcons hf).1
  have hopt := exists_dualOpt_and_primalDual_eq hσ A b hcons hf
  obtain ⟨yOpt, hyOpt⟩ := hopt.1
  refine ⟨1, zero_lt_one, fun x d hd hrange ↦ ?_⟩
  have hadj0 : ∀ z : EuclideanSpace ℝ (Fin m), (matrixCLM A).adjoint z = 0 := fun z ↦ by
    have hz : z ∈ (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮᗮ := fun v hv ↦ by
      rw [hV, Submodule.mem_bot] at hv
      rw [hv, inner_zero_left]
    rwa [Submodule.orthogonal_orthogonal] at hz
  obtain ⟨y, hy_eq⟩ := hrange
  change (matrixCLM A).adjoint y = d at hy_eq
  rw [← hy_eq, hadj0 y] at hd ⊢
  have h0 : 0 ∈ dualOptSet A b f := by
    rw [hopt.2.2.1]
    have hsame : (matrixCLM A).adjoint yOpt = 0 := hadj0 yOpt
    have hb0 : b = 0 := by
      rw [← hxHat_feas]
      apply ext_inner_right ℝ
      intro z
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj0 z, inner_zero_right, inner_zero_left]
    have hbg := subgradBregmanDiv_eq_fenchelConjugate ((hopt.2.2.2 yOpt hyOpt).2) (y := xHat)
    rw [hsame, Optimization.subgradBregmanDiv_self, inner_zero_left, sub_zero] at hbg
    dsimp only [xHat] at hbg ⊢
    rw [hb0] at hbg ⊢
    rw [dualObj_apply, hadj0 0, inner_zero_left, sub_zero, conjReal_apply]
    linarith
  have hstat0 := hopt.2.2.2 0 h0
  rw [hadj0 0] at hstat0
  have hxeq : x = xHat :=
    ((mem_hilbertSubdiff_iff_conjGrad_eq hσ hf 0 x).mp hd).symm.trans hstat0.1.symm
  rw [hxeq, Optimization.subgradBregmanDiv_self]
  positivity

private lemma dual_error_bound_nontrivial {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ x₀, matrixCLM A x₀ = b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (hcalm : IsSubdiffCalmAt f (primalSol A b f))
    (hgrowth : HasLinearSubdiffGrowth f)
    (hreg : IsLinearlyRegular (Optimization.hilbertSubdiff f (primalSol A b f))
      (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin n))))
    (hV : (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ ≠ ⊥) :
    ∃ γ > 0, ∀ (x d : EuclideanSpace ℝ (Fin n)),
      d ∈ Optimization.hilbertSubdiff f x →
      d ∈ LinearMap.range (matrixCLM A).adjoint.toLinearMap →
      Optimization.subgradBregmanDiv f d (primalSol A b f) x ≤ γ * ‖matrixCLM A x - b‖ ^ 2 := by
  let xHat := primalSol A b f
  have hxHat_feas : matrixCLM A xHat = b := (primalSol_spec hσ A b hcons hf).1
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ
  obtain ⟨c, hc_pos, hlb⟩ := exists_adjoint_lower_bound A hV
  obtain ⟨ε, hε_pos, L, _, hcalm_pt⟩ := hcalm
  obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, hgrowth_pt⟩ := hgrowth
  obtain ⟨⟨d₀, hd₀⟩, ν, hν_pos, hreg_pt⟩ := hreg
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := Optimization.hilbertSubdiff f xHat
  let S₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin n)))
  have hS_ne : (S₁ ∩ S₂).Nonempty := ⟨d₀, hd₀⟩
  have hS₁₂_closed : IsClosed (S₁ ∩ S₂) :=
    (Optimization.isClosed_hilbertSubdiff f xHat).inter
      (LinearMap.range (matrixCLM A).adjoint.toLinearMap).isClosed_of_finiteDimensional
  let C : ℝ := max 1 (ν * max L (ρ₁ + (ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) / ε))
  refine ⟨C ^ 2 / (c ^ 2 * σ), by positivity, fun x d hd hd_range ↦ ?_⟩
  obtain ⟨dHat, hdHat_mem, hdHat_dist⟩ := hS₁₂_closed.exists_infDist_eq_dist hS_ne d
  have hreg_bd : ‖d - dHat‖ ≤ ν * Metric.infDist d S₁ := by
    have h := hreg_pt d
    rw [Metric.infDist_zero_of_mem hd_range, add_zero, hdHat_dist, dist_eq_norm] at h
    exact h
  have hd_diff_bd : ‖d - dHat‖ ≤ C * ‖x - xHat‖ := by
    have h1 : Metric.infDist d S₁ ≤
        max L (ρ₁ + (ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) / ε) * ‖x - xHat‖ := by
      by_cases hx : ‖x - xHat‖ ≤ ε
      · obtain ⟨s, hs, hs_bd⟩ := hcalm_pt x hx d hd
        exact ((Metric.infDist_le_dist_of_mem hs).trans_eq (dist_eq_norm d s)).trans
          (hs_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      · have hx_gt : ε < ‖x - xHat‖ := lt_of_not_ge hx
        have hinf : Metric.infDist d S₁ ≤ ‖d - d₀‖ :=
          (dist_eq_norm d d₀) ▸ Metric.infDist_le_dist_of_mem hd₀.1
        have hd_norm := hgrowth_pt x d hd
        have htri2 : ‖x‖ ≤ ‖x - xHat‖ + ‖xHat‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - xHat) xHat
        have hconst_bd : ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖ ≤
            ((ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) / ε) * ‖x - xHat‖ := by
          calc ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖
              ≤ (ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) * (‖x - xHat‖ / ε) :=
                le_mul_of_one_le_right (by positivity) ((one_le_div hε_pos).mpr hx_gt.le)
            _ = ((ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) / ε) * ‖x - xHat‖ := by ring
        have hbd_sum : ‖d - d₀‖ ≤ (ρ₁ + (ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) / ε) * ‖x - xHat‖ := by
          calc ‖d - d₀‖ ≤ ‖d‖ + ‖d₀‖ := norm_sub_le d d₀
            _ ≤ ρ₁ * ‖x‖ + ρ₂ + ‖d₀‖ := by linarith
            _ ≤ ρ₁ * (‖x - xHat‖ + ‖xHat‖) + ρ₂ + ‖d₀‖ := by
                linarith [mul_le_mul_of_nonneg_left htri2 hρ₁]
            _ = ρ₁ * ‖x - xHat‖ + (ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) := by ring
            _ ≤ ρ₁ * ‖x - xHat‖ + ((ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) / ε) * ‖x - xHat‖ := by linarith
            _ = (ρ₁ + (ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) / ε) * ‖x - xHat‖ := by ring
        exact hinf.trans (hbd_sum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (norm_nonneg _)))
    calc ‖d - dHat‖ ≤ ν * Metric.infDist d S₁ := hreg_bd
      _ ≤ ν * (max L (ρ₁ + (ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) / ε) * ‖x - xHat‖) :=
          mul_le_mul_of_nonneg_left h1 hν_pos.le
      _ = (ν * max L (ρ₁ + (ρ₁ * ‖xHat‖ + ρ₂ + ‖d₀‖) / ε)) * ‖x - xHat‖ := by ring
      _ ≤ C * ‖x - xHat‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  obtain ⟨z, hz⟩ := Submodule.sub_mem _ hd_range hdHat_mem.2
  let w := V.starProjection z
  have hw_V : w ∈ V := Submodule.starProjection_apply_mem V z
  have hw_adj : (matrixCLM A).adjoint w = d - dHat := by
    have hker : z - w ∈ LinearMap.ker (matrixCLM A).adjoint.toLinearMap := by
      have h : z - w ∈ (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮᗮ :=
        Submodule.sub_starProjection_mem_orthogonal z
      rwa [Submodule.orthogonal_orthogonal] at h
    have h0 : (matrixCLM A).adjoint (z - w) = 0 := hker
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm.trans hz
  have hw_norm : ‖w‖ ≤ (C / c) * ‖x - xHat‖ := by
    have h1 : c * ‖w‖ ≤ C * ‖x - xHat‖ := (hw_adj ▸ hlb w hw_V).trans hd_diff_bd
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h2
    exact h2.trans_eq (by ring)
  have hsym := Optimization.subgradBregmanDiv_symmetrized f d dHat xHat x
  have hbg1 := strongConvexOn_subgradBregmanDiv_ge hf hd (y := xHat)
  have hbg2 := strongConvexOn_subgradBregmanDiv_ge hf hdHat_mem.1 (y := x)
  rw [norm_sub_rev xHat x] at hbg2
  have hbg2_nn :=
    Optimization.subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff hdHat_mem.1 (u := x)
  have hinner_eq : ⟪dHat - d, xHat - x⟫_ℝ = ⟪w, matrixCLM A x - b⟫_ℝ := by
    calc ⟪dHat - d, xHat - x⟫_ℝ
        = ⟪d - dHat, x - xHat⟫_ℝ := by
          rw [show dHat - d = -(d - dHat) by abel, show xHat - x = -(x - xHat) by abel,
            inner_neg_left, inner_neg_right, neg_neg]
      _ = ⟪(matrixCLM A).adjoint w, x - xHat⟫_ℝ := by rw [hw_adj]
      _ = ⟪w, matrixCLM A (x - xHat)⟫_ℝ := by
          rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      _ = ⟪w, matrixCLM A x - b⟫_ℝ := by rw [map_sub, hxHat_feas]
  have hinner_bd : ⟪w, matrixCLM A x - b⟫_ℝ ≤ (C / c) * ‖x - xHat‖ * ‖matrixCLM A x - b‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _))
  have hx_err : ‖x - xHat‖ ≤ (C / (c * σ)) * ‖matrixCLM A x - b‖ := by
    by_cases hx0 : x = xHat
    · rw [hx0, sub_self, norm_zero]; positivity
    · have hx_pos : 0 < ‖x - xHat‖ := norm_sub_pos_iff.mpr hx0
      have hσ_sq : σ * ‖x - xHat‖ ^ 2 ≤ (C / c) * ‖x - xHat‖ * ‖matrixCLM A x - b‖ := by
        linarith [hbg1, hbg2, hsym, hinner_eq, hinner_bd]
      have hmul : (σ * ‖x - xHat‖) * ‖x - xHat‖ ≤
          ((C / c) * ‖matrixCLM A x - b‖) * ‖x - xHat‖ := by linarith [sq ‖x - xHat‖]
      have h2 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hmul hx_pos)
        (inv_nonneg.mpr hσ.le)
      rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul] at h2
      exact h2.trans_eq (by ring)
  calc Optimization.subgradBregmanDiv f d xHat x
      ≤ Optimization.subgradBregmanDiv f d xHat x +
          Optimization.subgradBregmanDiv f dHat x xHat := by linarith
    _ = ⟪w, matrixCLM A x - b⟫_ℝ := hsym.trans hinner_eq
    _ ≤ (C / c) * ‖x - xHat‖ * ‖matrixCLM A x - b‖ := hinner_bd
    _ ≤ (C / c) * ((C / (c * σ)) * ‖matrixCLM A x - b‖) * ‖matrixCLM A x - b‖ := by gcongr
    _ = (C ^ 2 / (c ^ 2 * σ)) * ‖matrixCLM A x - b‖ ^ 2 := by ring

/-- **Dual Polyak–Łojasiewicz inequality and global error bound**: for a consistent system
`A x = b` and `σ`-strongly convex `f : ℝ^n → ℝ` (`σ > 0`), if `∂f` is calm at `x̂ = primalSol`,
grows at most linearly, and `{∂f(x̂), range Aᵀ}` is linearly regular, then there exists `γ > 0`
such that `Ψ` satisfies the Polyak–Łojasiewicz inequality with modulus `(2 γ)⁻¹` and
`D_f^d(x, x̂) ≤ γ ‖A x - b‖₂²` for all `x : ℝ^n` and `d ∈ ∂f(x) ∩ range Aᵀ`. -/
theorem dual_error_bound_of_regularity {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ x₀, matrixCLM A x₀ = b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (hcalm : IsSubdiffCalmAt f (primalSol A b f))
    (hgrowth : HasLinearSubdiffGrowth f)
    (hreg : IsLinearlyRegular (Optimization.hilbertSubdiff f (primalSol A b f))
      (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin n)))) :
    let xHat := primalSol A b f
    ∃ γ : ℝ, 0 < γ ∧
      IsPolyakLojasiewiczOn (dualObj A b f) (dualGrad A b f) Set.univ
        (dualOptVal A b f) (1 / (2 * γ)) ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin n)),
        d ∈ Optimization.hilbertSubdiff f x →
        d ∈ LinearMap.range (matrixCLM A).adjoint.toLinearMap →
        Optimization.subgradBregmanDiv f d xHat x ≤ γ * ‖matrixCLM A x - b‖ ^ 2 := by
  intro xHat
  have hopt := exists_dualOpt_and_primalDual_eq hσ A b hcons hf
  obtain ⟨yOpt, hyOpt⟩ := hopt.1
  have hyOpt_val : dualObj A b f yOpt = dualOptVal A b f := by
    rw [hopt.2.1]; exact (hopt.2.2.1 yOpt).mp hyOpt
  have hlow : ∀ y : EuclideanSpace ℝ (Fin m), dualOptVal A b f ≤ dualObj A b f y := fun y ↦ by
    rw [hopt.2.1]
    exact weakDuality_primalDual hσ hf (primalSol_spec hσ A b hcons hf).1 y
  have hEB : ∃ γ > 0, ∀ (x d : EuclideanSpace ℝ (Fin n)),
      d ∈ Optimization.hilbertSubdiff f x →
      d ∈ LinearMap.range (matrixCLM A).adjoint.toLinearMap →
      Optimization.subgradBregmanDiv f d xHat x ≤ γ * ‖matrixCLM A x - b‖ ^ 2 := by
    by_cases hV : (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ = ⊥
    · exact dual_error_bound_bot hσ hcons hf hV
    · exact dual_error_bound_nontrivial hσ hcons hf hcalm hgrowth hreg hV
  obtain ⟨γ, hγ_pos, hEB_all⟩ := hEB
  refine ⟨γ, hγ_pos, ?_, hEB_all⟩
  refine ⟨by positivity, ⟨yOpt, Set.mem_univ yOpt, hyOpt_val⟩, fun y _ ↦ hlow y,
    hasFDerivAt_dualObj hσ A b hf, fun y _ ↦ ?_⟩
  have hsub := subgradBregmanDiv_eq_dualObj_sub hσ hcons hf y
  have hbd := hEB_all (conjGrad f ((matrixCLM A).adjoint y)) ((matrixCLM A).adjoint y)
    hsub.1 ⟨y, rfl⟩
  have hden : 1 / (2 * (1 / (2 * γ))) = γ := by field_simp [hγ_pos.ne']
  rw [hden, dualGrad_apply]
  linarith [hsub.2]

end GeneralErrorBound

section SparseErrorBound

variable {m n : ℕ}

/-- Minimum absolute value of nonzero coordinates of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def absMinNz (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun j : Fin n ↦ |x j|) '' {j : Fin n | x j ≠ 0})

/-- Defining formula for `Papers.arxiv_2310_17338.absMinNz`. -/
theorem absMinNz_def (x : EuclideanSpace ℝ (Fin n)) :
    absMinNz x = sInf ((fun j : Fin n ↦ |x j|) '' {j : Fin n | x j ≠ 0}) :=
  rfl

/-- Positivity of `absMinNz x` for nonzero `x`. -/
theorem absMinNz_pos {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < absMinNz x := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ x j ≠ 0)
  have hSne : S.Nonempty := by
    have hex : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (by ext i; exact h i)
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j₀, hj₀S, hj₀_min⟩ := S.exists_min_image (fun j ↦ |x j|) hSne
  have heq : absMinNz x = |x j₀| := by
    rw [absMinNz_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩
        ⟨j₀, (Finset.mem_filter.mp hj₀S).2, rfl⟩
    · refine le_csInf ⟨|x j₀|, j₀, (Finset.mem_filter.mp hj₀S).2, rfl⟩ ?_
      rintro _ ⟨j, hj, rfl⟩
      exact hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  rw [heq]
  exact abs_pos.mpr (Finset.mem_filter.mp hj₀S).2

/-- Every nonzero coordinate `x j ≠ 0` satisfies `absMinNz x ≤ |x j|`. -/
theorem absMinNz_le {x : EuclideanSpace ℝ (Fin n)} {j : Fin n} (hj : x j ≠ 0) :
    absMinNz x ≤ |x j| :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩ ⟨j, hj, rfl⟩

/-- Smallest positive singular value `σ⁺_{\min}(A)` of a matrix `A : Matrix ι κ ℝ`. -/
noncomputable def posSingValMin {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) : ℝ :=
  A.toEuclideanLin.singularValues (Module.finrank ℝ (LinearMap.range A.toEuclideanLin) - 1)

/-- Defining formula for `Papers.arxiv_2310_17338.posSingValMin`. -/
theorem posSingValMin_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) :
    posSingValMin A =
      A.toEuclideanLin.singularValues (Module.finrank ℝ (LinearMap.range A.toEuclideanLin) - 1) :=
  rfl

/-- Positivity of `posSingValMin A` when `A ≠ 0`. -/
theorem posSingValMin_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℝ} (hA : A ≠ 0) : 0 < posSingValMin A := by
  dsimp only [posSingValMin]
  have hT : A.toEuclideanLin ≠ 0 := fun h ↦ hA (Matrix.toEuclideanLin.injective (by simpa using h))
  have hrg : LinearMap.range A.toEuclideanLin ≠ ⊥ := by
    intro hr
    apply hT
    apply LinearMap.ext
    intro x
    have hx : A.toEuclideanLin x ∈ (⊥ : Submodule ℝ _) :=
      hr ▸ LinearMap.mem_range_self A.toEuclideanLin x
    simpa using hx
  have : Nontrivial (LinearMap.range A.toEuclideanLin) :=
    Submodule.nontrivial_iff_ne_bot.mpr hrg
  have hpos : 0 < Module.finrank ℝ (LinearMap.range A.toEuclideanLin) := Module.finrank_pos
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range]
  omega

/-- Lower norm bound `posSingValMin A * ‖w‖ ≤ ‖A.toEuclideanLin w‖` when `A.toEuclideanLin` is
injective. -/
theorem posSingValMin_mul_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (hInj : Function.Injective A.toEuclideanLin)
    (w : EuclideanSpace ℝ κ) :
    posSingValMin A * ‖w‖ ≤ ‖A.toEuclideanLin w‖ := by
  let T := A.toEuclideanLin
  have hrg : Module.finrank ℝ (LinearMap.range T) = Fintype.card κ := by
    rw [LinearMap.finrank_range_of_inj hInj, finrank_euclideanSpace]
  have hsym := T.isSymmetric_adjoint_comp_self
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ κ) = Fintype.card κ := finrank_euclideanSpace
  let b := hsym.eigenvectorBasis hfin
  have hnorm_w : ‖w‖ ^ 2 = ∑ i : Fin (Fintype.card κ), ⟪b i, w⟫_ℝ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right w).symm
  have hT_sq : ‖T w‖ ^ 2 = ⟪w, (LinearMap.adjoint T ∘ₗ T) w⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  have hrep : (LinearMap.adjoint T ∘ₗ T) w = ∑ i : Fin (Fintype.card κ),
      ((hsym.eigenvalues hfin i : ℝ) * ⟪b i, w⟫_ℝ) • b i := by
    conv_lhs => rw [← b.sum_repr' w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hsym.apply_eigenvectorBasis hfin, smul_smul]
    simp [b, mul_comm]
  have hsq : posSingValMin A ^ 2 * ‖w‖ ^ 2 ≤ ‖T w‖ ^ 2 := by
    rw [hT_sq, hrep, inner_sum]
    have hterm : ∀ i : Fin (Fintype.card κ),
        ⟪w, ((hsym.eigenvalues hfin i : ℝ) * ⟪b i, w⟫_ℝ) • b i⟫_ℝ =
          T.singularValues i.1 ^ 2 * ⟪b i, w⟫_ℝ ^ 2 := fun i ↦ by
      rw [real_inner_smul_right, real_inner_comm w (b i), T.sq_singularValues_fin hfin i]
      ring
    simp_rw [hterm, hnorm_w, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : posSingValMin A ≤ T.singularValues i.1 := by
      dsimp only [posSingValMin, T]
      rw [hrg]
      exact T.singularValues_antitone (Nat.le_pred_of_lt i.isLt)
    have hsq_i : posSingValMin A ^ 2 ≤ T.singularValues i.1 ^ 2 :=
      pow_le_pow_left₀ (T.singularValues_nonneg _) hle 2
    exact mul_le_mul_of_nonneg_right hsq_i (sq_nonneg _)
  have hnn : 0 ≤ posSingValMin A * ‖w‖ :=
    mul_nonneg (T.singularValues_nonneg _) (norm_nonneg w)
  exact (sq_le_sq₀ hnn (norm_nonneg _)).mp (by rw [mul_pow]; exact hsq)

/-- Minimum positive singular value across all nonzero column submatrices `A_J`:
`tildeσ_min(A) = min { σ^+_min(A_J) | J ⊆ [n], A_J ≠ 0 }`. -/
noncomputable def tildeSigmaMin (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf ((fun J : Finset (Fin n) ↦ posSingValMin (A.submatrix id (fun j : J ↦ j.1))) ''
    {J : Finset (Fin n) | A.submatrix id (fun j : J ↦ j.1) ≠ 0})

/-- Defining formula for `Papers.arxiv_2310_17338.tildeSigmaMin`. -/
theorem tildeSigmaMin_def (A : Matrix (Fin m) (Fin n) ℝ) :
    tildeSigmaMin A =
      sInf ((fun J : Finset (Fin n) ↦ posSingValMin (A.submatrix id (fun j : J ↦ j.1))) ''
        {J : Finset (Fin n) | A.submatrix id (fun j : J ↦ j.1) ≠ 0}) :=
  rfl

/-- Positivity of `tildeSigmaMin A` whenever `A ≠ 0`. -/
theorem tildeSigmaMin_pos {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) : 0 < tildeSigmaMin A := by
  let S : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun J : Finset (Fin n) ↦ A.submatrix id (fun j : J ↦ j.1) ≠ 0)
  have hSne : S.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hA ?_⟩⟩
    ext i j
    exact congrArg (fun M : Matrix (Fin m) (Finset.univ : Finset (Fin n)) ℝ ↦
      M i ⟨j, Finset.mem_univ j⟩) h0
  obtain ⟨J₀, hJ₀S, hJ₀_min⟩ := S.exists_min_image
    (fun J : Finset (Fin n) ↦ posSingValMin (A.submatrix id (fun j : J ↦ j.1))) hSne
  have hbdd : BddBelow ((fun J : Finset (Fin n) ↦
      posSingValMin (A.submatrix id (fun j : J ↦ j.1))) ''
      {J : Finset (Fin n) | A.submatrix id (fun j : J ↦ j.1) ≠ 0}) :=
    ⟨0, by rintro _ ⟨J, _, rfl⟩; exact LinearMap.singularValues_nonneg _ _⟩
  have heq : tildeSigmaMin A = posSingValMin (A.submatrix id (fun j : J₀ ↦ j.1)) := by
    rw [tildeSigmaMin_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd ⟨J₀, (Finset.mem_filter.mp hJ₀S).2, rfl⟩
    · refine le_csInf ⟨posSingValMin (A.submatrix id (fun j : J₀ ↦ j.1)),
        J₀, (Finset.mem_filter.mp hJ₀S).2, rfl⟩ ?_
      rintro _ ⟨J, hJ, rfl⟩
      exact hJ₀_min J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)
  rw [heq]
  exact posSingValMin_pos (Finset.mem_filter.mp hJ₀S).2

/-- Submatrix singular value lower bound on any nonempty linearly independent set of columns `J`:
`tildeSigmaMin A * ‖c‖ ≤ ‖∑ j ∈ J, c j • col_j(A)‖`. -/
theorem tildeSigmaMin_mul_norm_le {A : Matrix (Fin m) (Fin n) ℝ} {J : Finset (Fin n)}
    (hJne : J.Nonempty)
    (hJ : LinearIndependent ℝ (fun j : J ↦ (WithLp.toLp 2 (fun i : Fin m ↦ A i j.1))))
    (c : J → ℝ) :
    tildeSigmaMin A * Real.sqrt (∑ j : J, c j ^ 2) ≤
      ‖∑ j : J, c j • WithLp.toLp 2 (fun i : Fin m ↦ A i j.1)‖ := by
  let AJ : Matrix (Fin m) J ℝ := A.submatrix id (fun j : J ↦ j.1)
  have : Nonempty J := hJne.to_subtype
  have hAJ_ne : AJ ≠ 0 := by
    intro h0
    obtain ⟨j₀, hj₀⟩ := hJne
    have hcol0 : WithLp.toLp 2 (fun i : Fin m ↦ A i j₀) = 0 := by
      ext i
      exact congrArg (fun M : Matrix (Fin m) J ℝ ↦ M i ⟨j₀, hj₀⟩) h0
    exact (hJ.ne_zero ⟨j₀, hj₀⟩) hcol0
  have hAJ_inj : Function.Injective AJ.toEuclideanLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hlin : ∑ j : J, w j • WithLp.toLp 2 (fun i : Fin m ↦ A i j.1) = 0 := by
      ext i
      have hwi := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ EuclideanSpace.proj i z) hw
      simp only [map_zero, AJ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.proj_apply, Matrix.submatrix_apply, id_eq] at hwi
      change (∑ j : J, w j • WithLp.toLp 2 (fun k : Fin m ↦ A k j.1)) i = 0
      rw [show (∑ j : J, w j • WithLp.toLp 2 (fun k : Fin m ↦ A k j.1)) i =
          EuclideanSpace.proj i (∑ j : J, w j • WithLp.toLp 2 (fun k : Fin m ↦ A k j.1)) from
          rfl, map_sum]
      simp only [map_smul, PiLp.proj_apply, smul_eq_mul]
      simpa only [mul_comm] using hwi
    have hzero := (Fintype.linearIndependent_iff.mp hJ) w hlin
    ext j
    exact hzero j
  let w : EuclideanSpace ℝ J := WithLp.toLp 2 c
  have hw_norm : ‖w‖ = Real.sqrt (∑ j : J, c j ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [w, Real.norm_eq_abs, sq_abs]
  have hTw : AJ.toEuclideanLin w =
      ∑ j : J, c j • WithLp.toLp 2 (fun i : Fin m ↦ A i j.1) := by
    ext i
    change (AJ.toEuclideanLin w) i =
      EuclideanSpace.proj i (∑ j : J, c j • WithLp.toLp 2 (fun k : Fin m ↦ A k j.1))
    rw [map_sum]
    simp only [w, AJ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, map_smul,
      PiLp.proj_apply, smul_eq_mul, Matrix.submatrix_apply, id_eq]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hbd_sub : tildeSigmaMin A ≤ posSingValMin AJ := by
    rw [tildeSigmaMin_def]
    exact csInf_le ⟨0, by rintro _ ⟨K, _, rfl⟩; exact LinearMap.singularValues_nonneg _ _⟩
      ⟨J, hAJ_ne, rfl⟩
  have hmul := posSingValMin_mul_norm_le AJ hAJ_inj w
  rw [hw_norm, hTw] at hmul
  exact (mul_le_mul_of_nonneg_right hbd_sub (Real.sqrt_nonneg _)).trans hmul

private lemma sparse_coord_mono {lam : ℝ} {x₁ x₂ d₁ d₂ : ℝ}
    (h1 : d₁ ∈ Optimization.hilbertSubdiff (fun t : ℝ ↦ lam * |t| + (1 / 2 : ℝ) * t ^ 2) x₁)
    (h2 : d₂ ∈ Optimization.hilbertSubdiff (fun t : ℝ ↦ lam * |t| + (1 / 2 : ℝ) * t ^ 2) x₂) :
    0 ≤ (d₁ - d₂) * (x₁ - x₂) := by
  have h1' := (Optimization.mem_hilbertSubdiff_iff).mp h1 x₂
  have h2' := (Optimization.mem_hilbertSubdiff_iff).mp h2 x₁
  simp only [RCLike.inner_apply, conj_trivial] at h1' h2'
  linarith

private lemma sparse_coord_hilbertSubdiff {n : ℕ} {lam : ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hd : d ∈ Optimization.hilbertSubdiff (sparseBregmanObj lam) x)
    (j : Fin n) :
    d j ∈ Optimization.hilbertSubdiff (fun t : ℝ ↦ lam * |t| + (1 / 2 : ℝ) * t ^ 2) (x j) := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro t
  have hmem := (Optimization.mem_hilbertSubdiff_iff).mp hd
    (WithLp.toLp 2 (Function.update (fun i ↦ x i) j t))
  simp only [sparseBregmanObj_def, Optimization.weightedL1_def, EuclideanSpace.real_norm_sq_eq,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply] at hmem
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update (fun i ↦ x i) j t)
  have hz_abs : ∑ k : Fin n, |z k| - ∑ k : Fin n, |x k| = |t| - |x j| := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [z]
    · intro k _ hkj; simp [z, Function.update_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hz_sq : ∑ k : Fin n, (z k) ^ 2 - ∑ k : Fin n, (x k) ^ 2 = t ^ 2 - (x j) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [z]
    · intro k _ hkj; simp [z, Function.update_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hz_in : ∑ k : Fin n, (z k - x k) * d k = (t - x j) * d j := by
    rw [Finset.sum_eq_single j]
    · simp [z]
    · intro k _ hkj; simp [z, Function.update_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hm : lam * ∑ k : Fin n, |z k| - lam * ∑ k : Fin n, |x k| = lam * |t| - lam * |x j| := by
    rw [← mul_sub, hz_abs, mul_sub]
  simp only [RCLike.inner_apply, conj_trivial]
  change lam * |x j| + (1 / 2 : ℝ) * (x j) ^ 2 + (t - x j) * d j ≤
    lam * |t| + (1 / 2 : ℝ) * t ^ 2
  linarith

private lemma sparse_coord_upper_bound {lam xmin xh x d dh : ℝ}
    (hlam : 0 ≤ lam) (hxmin_pos : 0 < xmin) (hxmin_le : xh ≠ 0 → xmin ≤ |xh|)
    (hx : x = Real.softThreshold lam d)
    (hdh : dh = if 0 < xh then xh + lam else if xh < 0 then xh - lam else lam)
    (hlt : dh < d) :
    (d - dh) ^ 2 ≤ ((xmin + 2 * lam) / xmin) * ((d - dh) * (x - xh)) := by
  have hratio_ge : 1 ≤ (xmin + 2 * lam) / xmin := by
    rw [le_div_iff₀ hxmin_pos]; linarith
  have hpos_d : 0 < d - dh := sub_pos.mpr hlt
  suffices h : d - dh ≤ ((xmin + 2 * lam) / xmin) * (x - xh) by
    have hm := mul_le_mul_of_nonneg_left h hpos_d.le
    rw [← sq] at hm
    exact hm.trans_eq (by ring)
  rcases lt_trichotomy xh 0 with hxh_neg | rfl | hxh_pos
  · simp only [not_lt.mpr hxh_neg.le, ↓reduceIte, hxh_neg] at hdh
    have hxmin_xh : xmin ≤ -xh := by
      simpa [abs_of_neg hxh_neg] using hxmin_le hxh_neg.ne
    by_cases h1 : lam ≤ d
    · rw [hx, Real.softThreshold_of_ge hlam h1]
      have hdiff_pos : 0 < d - lam - xh := by linarith
      have hdiv_le : 2 * lam / (d - lam - xh) ≤ 2 * lam / xmin :=
        div_le_div_of_nonneg_left (by positivity) hxmin_pos (by linarith)
      have hid1 : d - dh = (d - lam - xh) + 2 * lam := by rw [hdh]; ring
      have hid2 : ((xmin + 2 * lam) / xmin) * (d - lam - xh) =
          (1 + 2 * lam / xmin) * (d - lam - xh) := by
        field_simp [hxmin_pos.ne']
      rw [hid1, hid2, add_mul, one_mul]
      have hmul : 2 * lam ≤ (2 * lam / xmin) * (d - lam - xh) := by
        calc 2 * lam = (2 * lam / (d - lam - xh)) * (d - lam - xh) := by
                rw [div_mul_cancel₀ _ hdiff_pos.ne']
          _ ≤ (2 * lam / xmin) * (d - lam - xh) :=
              mul_le_mul_of_nonneg_right hdiv_le hdiff_pos.le
      linarith
    · push Not at h1
      by_cases h2 : d ≤ -lam
      · rw [hx, Real.softThreshold_of_le_neg hlam h2, hdh]
        have hself : d - (xh - lam) = d + lam - xh := by ring
        rw [hself]
        exact le_mul_of_one_le_left (by linarith) hratio_ge
      · push Not at h2
        rw [hx, Real.softThreshold_of_abs_le (abs_le.mpr ⟨h2.le, h1.le⟩), zero_sub, hdh]
        have hbd1 : d - (xh - lam) ≤ -xh + 2 * lam := by linarith
        have hbd2 : (xmin + 2 * lam) / xmin * (-xh) = (-xh) + (2 * lam / xmin) * (-xh) := by
          field_simp [hxmin_pos.ne']; ring
        have hbd3 : 2 * lam ≤ (2 * lam / xmin) * (-xh) := by
          have hdiv : 1 ≤ (-xh) / xmin := (one_le_div hxmin_pos).mpr hxmin_xh
          calc 2 * lam ≤ (2 * lam) * ((-xh) / xmin) := le_mul_of_one_le_right (by positivity) hdiv
            _ = (2 * lam / xmin) * (-xh) := by ring
        linarith
  · simp only [lt_irrefl, ↓reduceIte] at hdh
    have hd_ge : lam ≤ d := by linarith [hdh]
    rw [hx, Real.softThreshold_of_ge hlam hd_ge, sub_zero, hdh]
    exact le_mul_of_one_le_left (by linarith) hratio_ge
  · simp only [hxh_pos, ↓reduceIte] at hdh
    have hd_ge : lam ≤ d := by linarith [hdh]
    rw [hx, Real.softThreshold_of_ge hlam hd_ge, hdh]
    have heq : d - (xh + lam) = d - lam - xh := by ring
    rw [heq]
    exact le_mul_of_one_le_left (by linarith) hratio_ge

private lemma sparse_coord_lower_bound {lam xmin xh x d dh : ℝ}
    (hlam : 0 ≤ lam) (hxmin_pos : 0 < xmin) (hxmin_le : xh ≠ 0 → xmin ≤ |xh|)
    (hx : x = Real.softThreshold lam d)
    (hdh : dh = if 0 < xh then xh + lam else if xh < 0 then xh - lam else -lam)
    (hlt : d < dh) :
    (d - dh) ^ 2 ≤ ((xmin + 2 * lam) / xmin) * ((d - dh) * (x - xh)) := by
  have hx_neg : -x = Real.softThreshold lam (-d) := by
    rw [hx, Real.softThreshold_neg]
  have hxmin_neg : -xh ≠ 0 → xmin ≤ |-xh| := fun h ↦ by
    rw [abs_neg]; exact hxmin_le (neg_ne_zero.mp h)
  have hdh_neg : -dh = if 0 < -xh then -xh + lam else if -xh < 0 then -xh - lam else lam := by
    rcases lt_trichotomy xh 0 with h | rfl | h
    · have h1 : 0 < -xh := neg_pos.mpr h
      simp only [not_lt.mpr h.le, ↓reduceIte, h] at hdh
      simp only [h1, ↓reduceIte, hdh]
      ring
    · simp only [lt_irrefl, ↓reduceIte, neg_zero] at hdh ⊢
      linarith
    · have h1 : ¬ 0 < -xh := by linarith
      have h2 : -xh < 0 := neg_lt_zero.mpr h
      simp only [h, ↓reduceIte] at hdh
      simp only [h1, h2, ↓reduceIte, hdh]
      ring
  have hup := sparse_coord_upper_bound hlam hxmin_pos hxmin_neg hx_neg hdh_neg (by linarith)
  have hsq : (d - dh) ^ 2 = (-d - (-dh)) ^ 2 := by ring
  have hmul : (d - dh) * (x - xh) = (-d - (-dh)) * (-x - (-xh)) := by ring
  rw [hsq, hmul]
  exact hup

private lemma sparse_dualOptSet_eq_polyhedron {m n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ x₀, matrixCLM A x₀ = b) :
    let xHat := primalSol A b (sparseBregmanObj lam)
    let l : Fin n → ℝ := fun j ↦
      if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else -lam
    let u : Fin n → ℝ := fun j ↦
      if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else lam
    let col : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
    let a : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin m) := Sum.elim col (fun j ↦ -col j)
    let b_box : Fin n ⊕ Fin n → ℝ := Sum.elim u (fun j ↦ -l j)
    {y : EuclideanSpace ℝ (Fin m) | ∀ idx, ⟪a idx, y⟫_ℝ ≤ b_box idx} =
      dualOptSet A b (sparseBregmanObj lam) := by
  intro xHat l u col a b_box
  have hf := strongConvexOn_sparseBregmanObj (n := n) hlam
  have hxHat_spec := primalSol_spec zero_lt_one A b hcons hf
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one A b hcons hf
  have hcol_adj : ∀ (j : Fin n) (y : EuclideanSpace ℝ (Fin m)),
      ⟪col j, y⟫_ℝ = ((matrixCLM A).adjoint y) j := fun j y ↦ by
    rw [matrixCLM_adjoint, matrixCLM_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [col, RCLike.inner_apply, Matrix.transpose_apply, mul_comm]
  ext y
  have hopt_sub : y ∈ dualOptSet A b (sparseBregmanObj lam) ↔
      (matrixCLM A).adjoint y ∈ Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat := by
    constructor
    · intro hy; exact (hopt.2.2.2 y hy).2
    · intro hsub
      have hgrad0 : dualGrad A b (sparseBregmanObj lam) y = 0 := by
        rw [dualGrad_apply]
        have hxeq : conjGrad (sparseBregmanObj lam) ((matrixCLM A).adjoint y) = xHat :=
          (mem_hilbertSubdiff_iff_conjGrad_eq zero_lt_one hf _ xHat).mp hsub
        rw [hxeq, hxHat_spec.1, sub_self]
      have hloc : IsMinOn (dualObj A b (sparseBregmanObj lam)) Set.univ y := fun z _ ↦ by
        have hconv := (convexOn_dualObj zero_lt_one A b hf).add_inner_le_of_hasFDerivAt
          (hasFDerivAt_dualObj zero_lt_one A b hf y) z
        rwa [hgrad0, inner_zero_left, add_zero] at hconv
      simpa [dualOptSet_def] using hloc
  rw [hopt_sub, sparseBregmanObj_subdiff_box_iff hlam]
  simp only [Set.mem_ofPred_eq, Sum.forall, a, b_box, Sum.elim_inl, Sum.elim_inr,
    inner_neg_left, neg_le_neg_iff, hcol_adj]
  exact ⟨fun ⟨hu, hl⟩ j ↦ ⟨hl j, hu j⟩, fun h ↦ ⟨fun j ↦ (h j).2, fun j ↦ (h j).1⟩⟩

private lemma sparse_active_cone_submatrix_decomp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y yStar : EuclideanSpace ℝ (Fin m)) (hy_ne : y ≠ yStar)
    {K : Finset (Fin n ⊕ Fin n)} {μ : Fin n ⊕ Fin n → ℝ}
    (hK_li : LinearIndependent ℝ (fun k : K ↦
      Sum.elim (fun j : Fin n ↦ WithLp.toLp 2 (fun i ↦ A i j))
        (fun j : Fin n ↦ -WithLp.toLp 2 (fun i ↦ A i j)) k.1))
    (hsumK : y - yStar = ∑ k ∈ K, μ k •
      Sum.elim (fun j : Fin n ↦ WithLp.toLp 2 (fun i ↦ A i j))
        (fun j : Fin n ↦ -WithLp.toLp 2 (fun i ↦ A i j)) k) :
    let col : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
    let J := Finset.univ.filter fun j : Fin n ↦ Sum.inl j ∈ K ∨ Sum.inr j ∈ K
    let sgn : Fin n → ℝ := fun j ↦ if Sum.inl j ∈ K then 1 else -1
    let coef : Fin n → ℝ := fun j ↦
      if Sum.inl j ∈ K then μ (Sum.inl j) else if Sum.inr j ∈ K then μ (Sum.inr j) else 0
    J.Nonempty ∧
      y - yStar = ∑ j ∈ J, (sgn j * coef j) • col j ∧
      LinearIndependent ℝ (fun j : J ↦ col j.1) := by
  let col : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
  let a : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin m) := Sum.elim col (fun j ↦ -col j)
  have hK_no_both : ∀ j : Fin n, ¬ (Sum.inl j ∈ K ∧ Sum.inr j ∈ K) := by
    intro j ⟨hl, hr⟩
    let g : K → ℝ := fun k ↦ if k.1 = Sum.inl j ∨ k.1 = Sum.inr j then 1 else 0
    have hg_sum : ∑ k : K, g k • a k.1 = 0 := by
      have hk1 : (⟨Sum.inl j, hl⟩ : K) ≠ ⟨Sum.inr j, hr⟩ := by simp
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨Sum.inl j, hl⟩ : K)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk1.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase (⟨Sum.inl j, hl⟩ : K)).erase ⟨Sum.inr j, hr⟩,
          g k • a k.1 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne1 : k.1 ≠ Sum.inl j := fun heq ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Subtype.ext heq)
        have hne2 : k.1 ≠ Sum.inr j := fun heq ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext heq)
        simp [g, hne1, hne2]
      rw [hrest, add_zero]
      simp [g, a]
    have h0 := (Fintype.linearIndependent_iff.mp hK_li) g hg_sum ⟨Sum.inl j, hl⟩
    simp [g] at h0
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ Sum.inl j ∈ K ∨ Sum.inr j ∈ K
  have hJ_ne : J.Nonempty := by
    by_contra hJe
    rw [Finset.not_nonempty_iff_eq_empty] at hJe
    have hK0 : K = ∅ := by
      ext idx
      simp only [Finset.notMem_empty, iff_false]
      intro hidx
      rcases idx with j | j
      · have hj : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hidx⟩
        simp [hJe] at hj
      · have hj : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hidx⟩
        simp [hJe] at hj
    rw [hK0, Finset.sum_empty] at hsumK
    exact hy_ne (sub_eq_zero.mp hsumK)
  let sgn : Fin n → ℝ := fun j ↦ if Sum.inl j ∈ K then 1 else -1
  let coef : Fin n → ℝ := fun j ↦
    if Sum.inl j ∈ K then μ (Sum.inl j) else if Sum.inr j ∈ K then μ (Sum.inr j) else 0
  have hsum_J : y - yStar = ∑ j ∈ J, (sgn j * coef j) • col j := by
    rw [hsumK]
    have hsplit : K = (J.filter (fun j ↦ Sum.inl j ∈ K)).image Sum.inl ∪
        (J.filter (fun j ↦ Sum.inr j ∈ K)).image Sum.inr := by
      ext idx
      rcases idx with j | j <;>
        (simp [J, Finset.mem_union, Finset.mem_image, Finset.mem_filter]; tauto)
    have hdisj : Disjoint ((J.filter (fun j ↦ Sum.inl j ∈ K)).image Sum.inl)
        ((J.filter (fun j ↦ Sum.inr j ∈ K)).image Sum.inr) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j₂, _, h⟩
      cases h
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h ↦ Sum.inl.inj h),
      Finset.sum_image (fun x _ y _ h ↦ Sum.inr.inj h)]
    have h1_eq : ∑ j ∈ J.filter (fun j ↦ Sum.inl j ∈ K), μ (Sum.inl j) • a (Sum.inl j) =
        ∑ j ∈ J.filter (fun j ↦ Sum.inl j ∈ K), (sgn j * coef j) • col j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjl := (Finset.mem_filter.mp hj).2
      simp [a, sgn, coef, hjl]
    have h2_eq : ∑ j ∈ J.filter (fun j ↦ Sum.inr j ∈ K), μ (Sum.inr j) • a (Sum.inr j) =
        ∑ j ∈ J.filter (fun j ↦ Sum.inr j ∈ K), (sgn j * coef j) • col j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr := (Finset.mem_filter.mp hj).2
      have hnot : Sum.inl j ∉ K := fun hjl ↦ hK_no_both j ⟨hjl, hjr⟩
      simp [a, sgn, coef, hnot, hjr, smul_neg]
    rw [h1_eq, h2_eq]
    have hJ_split : J = J.filter (fun j ↦ Sum.inl j ∈ K) ∪
        J.filter (fun j ↦ Sum.inr j ∈ K) := by
      ext j; simp only [J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hJ_disj : Disjoint (J.filter (fun j ↦ Sum.inl j ∈ K))
        (J.filter (fun j ↦ Sum.inr j ∈ K)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact hK_no_both j ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    rw [← Finset.sum_union hJ_disj, ← hJ_split]
  have hJ_li : LinearIndependent ℝ (fun j : J ↦ col j.1) := by
    let lift : J → K := fun j ↦
      if h : Sum.inl j.1 ∈ K then ⟨Sum.inl j.1, h⟩
      else ⟨Sum.inr j.1, ((Finset.mem_filter.mp j.2).2).resolve_left h⟩
    have hlift_inj : Function.Injective lift := by
      intro j₁ j₂ heq
      dsimp only [lift] at heq
      split_ifs at heq with h1 h2
      · exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val heq))
      · cases congrArg Subtype.val heq
      · cases congrArg Subtype.val heq
      · exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val heq))
    have hcomp : (fun j : J ↦ col j.1) = fun j : J ↦
        (if Sum.inl j.1 ∈ K then (1 : ℝ) else (-1 : ℝ)) • a (lift j).1 := by
      ext j i; dsimp only [lift]; split_ifs with h <;> simp [a]
    rw [hcomp]
    have hnz : ∀ j : J, (if Sum.inl j.1 ∈ K then (1 : ℝ) else (-1 : ℝ)) ≠ 0 := fun j ↦ by
      split_ifs <;> norm_num
    exact (hK_li.comp lift hlift_inj).units_smul (fun j ↦ Units.mk0 _ (hnz j))
  exact ⟨hJ_ne, hsum_J, hJ_li⟩

private lemma sparse_active_cone_submatrix_lb {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y yStar : EuclideanSpace ℝ (Fin m)) (d dHat : EuclideanSpace ℝ (Fin n))
    (hy : (matrixCLM A).adjoint y = d) (hyStar : (matrixCLM A).adjoint yStar = dHat)
    (hy_ne : y ≠ yStar) (hsig_pos : 0 < tildeSigmaMin A)
    {K : Finset (Fin n ⊕ Fin n)} {μ : Fin n ⊕ Fin n → ℝ}
    (hK_li : LinearIndependent ℝ (fun k : K ↦
      Sum.elim (fun j : Fin n ↦ WithLp.toLp 2 (fun i ↦ A i j))
        (fun j : Fin n ↦ -WithLp.toLp 2 (fun i ↦ A i j)) k.1))
    (hsumK : y - yStar = ∑ k ∈ K, μ k •
      Sum.elim (fun j : Fin n ↦ WithLp.toLp 2 (fun i ↦ A i j))
        (fun j : Fin n ↦ -WithLp.toLp 2 (fun i ↦ A i j)) k) :
    let J := Finset.univ.filter fun j : Fin n ↦ Sum.inl j ∈ K ∨ Sum.inr j ∈ K
    let sgn : Fin n → ℝ := fun j ↦ if Sum.inl j ∈ K then 1 else -1
    let coef : Fin n → ℝ := fun j ↦
      if Sum.inl j ∈ K then μ (Sum.inl j) else if Sum.inr j ∈ K then μ (Sum.inr j) else 0
    let Jpos := J.filter fun j ↦ 0 < sgn j * coef j * (d j - dHat j)
    tildeSigmaMin A ^ 2 * ‖y - yStar‖ ^ 2 ≤ ∑ j ∈ Jpos, (d j - dHat j) ^ 2 := by
  let col : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
  have hcol_adj : ∀ (j : Fin n) (w : EuclideanSpace ℝ (Fin m)),
      ⟪col j, w⟫_ℝ = ((matrixCLM A).adjoint w) j := fun j w ↦ by
    rw [matrixCLM_adjoint, matrixCLM_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [col, RCLike.inner_apply, Matrix.transpose_apply, mul_comm]
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ Sum.inl j ∈ K ∨ Sum.inr j ∈ K
  let sgn : Fin n → ℝ := fun j ↦ if Sum.inl j ∈ K then 1 else -1
  let coef : Fin n → ℝ := fun j ↦
    if Sum.inl j ∈ K then μ (Sum.inl j) else if Sum.inr j ∈ K then μ (Sum.inr j) else 0
  obtain ⟨hJ_ne, hsum_J, hJ_li⟩ :=
    sparse_active_cone_submatrix_decomp A y yStar hy_ne hK_li hsumK
  have hsig_bd := tildeSigmaMin_mul_norm_le hJ_ne hJ_li (fun j : J ↦ sgn j.1 * coef j.1)
  have hsum_J_coe : ∑ j : J, (sgn j.1 * coef j.1) • col j.1 = y - yStar := by
    rw [Finset.sum_coe_sort J (fun j ↦ (sgn j * coef j) • col j)]; exact hsum_J.symm
  rw [hsum_J_coe] at hsig_bd
  have hsq_coef : ∑ j : J, (sgn j.1 * coef j.1) ^ 2 = ∑ j ∈ J, coef j ^ 2 := by
    rw [← Finset.sum_coe_sort J (fun j ↦ coef j ^ 2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs2 : sgn j.1 ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    rw [mul_pow, hs2, one_mul]
  rw [hsq_coef] at hsig_bd
  let Jpos := J.filter fun j ↦ 0 < sgn j * coef j * (d j - dHat j)
  have hinner_yy : ‖y - yStar‖ ^ 2 = ∑ j ∈ J, (sgn j * coef j) * (d j - dHat j) := by
    rw [← real_inner_self_eq_norm_sq, show ⟪y - yStar, y - yStar⟫_ℝ =
        ⟪∑ j ∈ J, (sgn j * coef j) • col j, y - yStar⟫_ℝ by rw [← hsum_J], sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right, hcol_adj, hcol_adj, hy, hyStar]
  have hinner_le_Jpos : ‖y - yStar‖ ^ 2 ≤ ∑ j ∈ Jpos, (sgn j * coef j) * (d j - dHat j) := by
    rw [hinner_yy]
    have hsum := Finset.sum_sdiff
      (Finset.filter_subset (fun j ↦ 0 < sgn j * coef j * (d j - dHat j)) J)
      (f := fun j ↦ (sgn j * coef j) * (d j - dHat j))
    have hnonpos : ∑ j ∈ J \ Jpos, (sgn j * coef j) * (d j - dHat j) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj ↦ ?_
      have hjJ := (Finset.mem_sdiff.mp hj).1
      have hjnot := (Finset.mem_sdiff.mp hj).2
      simp only [Jpos, Finset.mem_filter, hjJ, true_and, not_lt] at hjnot
      exact hjnot
    linarith
  have hCS : ‖y - yStar‖ ^ 2 ≤ Real.sqrt (∑ j ∈ J, coef j ^ 2) *
      Real.sqrt (∑ j ∈ Jpos, (d j - dHat j) ^ 2) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Jpos (fun j ↦ sgn j * coef j) (fun j ↦ d j - dHat j)
    have hlhs_eq : ∑ j ∈ Jpos, (sgn j * coef j) ^ 2 ≤ ∑ j ∈ J, coef j ^ 2 := by
      have hsub : ∑ j ∈ Jpos, (sgn j * coef j) ^ 2 = ∑ j ∈ Jpos, coef j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hs2 : sgn j ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        rw [mul_pow, hs2, one_mul]
      rw [hsub]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        sq_nonneg _
    have h1 := Real.sqrt_le_sqrt hlhs_eq
    calc ‖y - yStar‖ ^ 2 ≤ ∑ j ∈ Jpos, (sgn j * coef j) * (d j - dHat j) := hinner_le_Jpos
      _ ≤ Real.sqrt (∑ j ∈ Jpos, (sgn j * coef j) ^ 2) *
            Real.sqrt (∑ j ∈ Jpos, (d j - dHat j) ^ 2) := hcs
      _ ≤ Real.sqrt (∑ j ∈ J, coef j ^ 2) *
            Real.sqrt (∑ j ∈ Jpos, (d j - dHat j) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hy_pos : 0 < ‖y - yStar‖ := norm_sub_pos_iff.mpr hy_ne
  have hsig_sq : tildeSigmaMin A * ‖y - yStar‖ ≤ Real.sqrt (∑ j ∈ Jpos, (d j - dHat j) ^ 2) := by
    have hcomb : tildeSigmaMin A * ‖y - yStar‖ ^ 2 ≤
        ‖y - yStar‖ * Real.sqrt (∑ j ∈ Jpos, (d j - dHat j) ^ 2) := by
      calc tildeSigmaMin A * ‖y - yStar‖ ^ 2
          ≤ tildeSigmaMin A * (Real.sqrt (∑ j ∈ J, coef j ^ 2) *
              Real.sqrt (∑ j ∈ Jpos, (d j - dHat j) ^ 2)) :=
            mul_le_mul_of_nonneg_left hCS hsig_pos.le
        _ = (tildeSigmaMin A * Real.sqrt (∑ j ∈ J, coef j ^ 2)) *
              Real.sqrt (∑ j ∈ Jpos, (d j - dHat j) ^ 2) := by ring
        _ ≤ ‖y - yStar‖ * Real.sqrt (∑ j ∈ Jpos, (d j - dHat j) ^ 2) :=
            mul_le_mul_of_nonneg_right hsig_bd (Real.sqrt_nonneg _)
    have hmul : (tildeSigmaMin A * ‖y - yStar‖) * ‖y - yStar‖ ≤
        Real.sqrt (∑ j ∈ Jpos, (d j - dHat j) ^ 2) * ‖y - yStar‖ := by linarith [sq ‖y - yStar‖]
    exact le_of_mul_le_mul_right hmul hy_pos
  have hsq := pow_le_pow_left₀ (mul_nonneg hsig_pos.le hy_pos.le) hsig_sq 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  exact hsq

private lemma sparse_bregman_error_bound_nonzero {m n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (hsig_pos : 0 < tildeSigmaMin A)
    (hxmin_pos : 0 < absMinNz (primalSol A b (sparseBregmanObj lam)))
    (x d : EuclideanSpace ℝ (Fin n))
    (hd : d ∈ Optimization.hilbertSubdiff (sparseBregmanObj lam) x)
    (hd_range : d ∈ LinearMap.range (matrixCLM A).adjoint.toLinearMap) :
    let f := sparseBregmanObj lam
    let xHat := primalSol A b f
    let γ := (tildeSigmaMin A ^ 2)⁻¹ * ((absMinNz xHat + 2 * lam) / absMinNz xHat)
    Optimization.subgradBregmanDiv f d xHat x ≤ γ * ‖matrixCLM A x - b‖ ^ 2 := by
  intro f xHat γ
  have hf := strongConvexOn_sparseBregmanObj (n := n) hlam
  have hxHat_spec := primalSol_spec zero_lt_one A b hcons hf
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one A b hcons hf
  obtain ⟨y, hy_eq⟩ := hd_range
  change (matrixCLM A).adjoint y = d at hy_eq
  have hx_eq : x = EuclideanSpace.softThreshold lam d := by
    have hc := (mem_hilbertSubdiff_iff_conjGrad_eq zero_lt_one hf d x).mp hd
    rw [conjGrad_sparseBregmanObj hlam] at hc
    exact hc.symm
  let l : Fin n → ℝ := fun j ↦
    if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else -lam
  let u : Fin n → ℝ := fun j ↦
    if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else lam
  let col : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
  let a : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin m) := Sum.elim col (fun j ↦ -col j)
  let b_box : Fin n ⊕ Fin n → ℝ := Sum.elim u (fun j ↦ -l j)
  let P : Set (EuclideanSpace ℝ (Fin m)) := {z | ∀ idx, ⟪a idx, z⟫_ℝ ≤ b_box idx}
  have hP_eq : P = dualOptSet A b f := sparse_dualOptSet_eq_polyhedron hlam hcons
  have hP_poly : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_halfspaceInter a b_box
  have hP_ne : P.Nonempty := hP_eq.symm ▸ hopt.1
  let yStar := GameTheory.hilbertProjection P hP_ne hP_poly.isClosed.isComplete hP_poly.convex y
  have hyStar_P : yStar ∈ P :=
    GameTheory.hilbertProjection_mem P hP_ne hP_poly.isClosed.isComplete hP_poly.convex y
  have hyStar_opt : yStar ∈ dualOptSet A b f := hP_eq ▸ hyStar_P
  let dHat := (matrixCLM A).adjoint yStar
  have hdHat_sub : dHat ∈ Optimization.hilbertSubdiff f xHat := (hopt.2.2.2 yStar hyStar_opt).2
  by_cases hy0 : y = yStar
  · have hzero : Optimization.subgradBregmanDiv f d xHat x = 0 := by
      have hbg := subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf y
      dsimp only at hbg
      have hxeq : conjGrad f ((matrixCLM A).adjoint y) = x :=
        (mem_hilbertSubdiff_iff_conjGrad_eq zero_lt_one hf _ x).mp (hy_eq ▸ hd)
      rw [hy_eq] at hxeq hbg
      rw [hxeq] at hbg
      have hval : dualObj A b f y = dualOptVal A b f := by
        rw [hy0, hopt.2.1]; exact (hopt.2.2.1 yStar).mp hyStar_opt
      rw [hval, sub_self] at hbg
      exact hbg.2
    rw [hzero]
    positivity
  · have hy_pos : 0 < ‖y - yStar‖ := norm_sub_pos_iff.mpr hy0
    have hcol_adj : ∀ (j : Fin n) (w : EuclideanSpace ℝ (Fin m)),
        ⟪col j, w⟫_ℝ = ((matrixCLM A).adjoint w) j := fun j w ↦ by
      rw [matrixCLM_adjoint, matrixCLM_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [col, RCLike.inner_apply, Matrix.transpose_apply, mul_comm]
    obtain ⟨c₀, hc₀_nn, hc₀_inact, hsum₀⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero a b_box hyStar_P
        (fun z hz ↦ GameTheory.inner_hilbertProjection_le_zero hP_ne
          hP_poly.isClosed.isComplete hP_poly.convex y hz)
    obtain ⟨K, μ, hK_li, hμ_nn, _, hμ_c₀, hsumK⟩ :=
      TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nn hsum₀
    have hnorm_diff_le :=
      sparse_active_cone_submatrix_lb A y yStar d dHat hy_eq rfl hy0 hsig_pos hK_li hsumK
    let J : Finset (Fin n) := Finset.univ.filter fun j ↦ Sum.inl j ∈ K ∨ Sum.inr j ∈ K
    let sgn : Fin n → ℝ := fun j ↦ if Sum.inl j ∈ K then 1 else -1
    let coef : Fin n → ℝ := fun j ↦
      if Sum.inl j ∈ K then μ (Sum.inl j) else if Sum.inr j ∈ K then μ (Sum.inr j) else 0
    let Jpos := J.filter fun j ↦ 0 < sgn j * coef j * (d j - dHat j)
    have hcoord_bd : ∀ j ∈ Jpos,
        (d j - dHat j) ^ 2 ≤ ((absMinNz xHat + 2 * lam) / absMinNz xHat) *
          ((d j - dHat j) * (x j - xHat j)) := fun j hj ↦ by
      have hjJ := (Finset.mem_filter.mp hj).1
      have hj_pos := (Finset.mem_filter.mp hj).2
      have hJ_mem := (Finset.mem_filter.mp hjJ).2
      have hxj_eq : x j = Real.softThreshold lam (d j) := by
        have hz := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hx_eq
        simpa [EuclideanSpace.softThreshold_apply] using hz
      by_cases hjl : Sum.inl j ∈ K
      · have hμ_pos : 0 < μ (Sum.inl j) := by
          by_contra h0
          have hle0 : μ (Sum.inl j) = 0 := le_antisymm (not_lt.mp h0) (hμ_nn _)
          simp [sgn, coef, hjl, hle0] at hj_pos
        have hc0_pos : 0 < c₀ (Sum.inl j) := by
          by_contra h0
          exact hμ_pos.ne' (hμ_c₀ _ (le_antisymm (not_lt.mp h0) (hc₀_nn _)))
        have hact : ⟪a (Sum.inl j), yStar⟫_ℝ = b_box (Sum.inl j) := by
          by_contra hne
          exact hc0_pos.ne' (hc₀_inact (Sum.inl j) (lt_of_le_of_ne (hyStar_P (Sum.inl j)) hne))
        have hdHat_eq : dHat j = u j := by simpa [a, b_box, dHat, hcol_adj] using hact
        have hdx_pos : dHat j < d j := by
          have h1 : 0 < μ (Sum.inl j) * (d j - dHat j) := by
            simpa [sgn, coef, hjl] using hj_pos
          linarith [pos_of_mul_pos_right h1 hμ_pos.le]
        exact sparse_coord_upper_bound hlam hxmin_pos (fun h ↦ absMinNz_le h)
          hxj_eq hdHat_eq hdx_pos
      · have hjr : Sum.inr j ∈ K := hJ_mem.resolve_left hjl
        have hμ_pos : 0 < μ (Sum.inr j) := by
          by_contra h0
          have hle0 : μ (Sum.inr j) = 0 := le_antisymm (not_lt.mp h0) (hμ_nn _)
          simp [sgn, coef, hjl, hjr, hle0] at hj_pos
        have hc0_pos : 0 < c₀ (Sum.inr j) := by
          by_contra h0
          exact hμ_pos.ne' (hμ_c₀ _ (le_antisymm (not_lt.mp h0) (hc₀_nn _)))
        have hact : ⟪a (Sum.inr j), yStar⟫_ℝ = b_box (Sum.inr j) := by
          by_contra hne
          exact hc0_pos.ne' (hc₀_inact (Sum.inr j) (lt_of_le_of_ne (hyStar_P (Sum.inr j)) hne))
        have hdHat_eq : dHat j = l j := by
          simp only [a, b_box, Sum.elim_inr, inner_neg_left, neg_inj, hcol_adj] at hact
          exact hact
        have hdx_lt : d j < dHat j := by
          have h1 : 0 < (-1) * μ (Sum.inr j) * (d j - dHat j) := by
            simpa [sgn, coef, hjl, hjr] using hj_pos
          have h3 : 0 < μ (Sum.inr j) * (dHat j - d j) := by linarith
          linarith [pos_of_mul_pos_right h3 hμ_pos.le]
        exact sparse_coord_lower_bound hlam hxmin_pos (fun h ↦ absMinNz_le h)
          hxj_eq hdHat_eq hdx_lt
    have hmono_coord : ∀ j : Fin n, 0 ≤ (d j - dHat j) * (x j - xHat j) := fun j ↦
      sparse_coord_mono (sparse_coord_hilbertSubdiff hd j) (sparse_coord_hilbertSubdiff hdHat_sub j)
    have hsum_bd : ∑ j ∈ Jpos, (d j - dHat j) ^ 2 ≤
        ((absMinNz xHat + 2 * lam) / absMinNz xHat) * ⟪d - dHat, x - xHat⟫_ℝ := by
      calc ∑ j ∈ Jpos, (d j - dHat j) ^ 2
          ≤ ∑ j ∈ Jpos, ((absMinNz xHat + 2 * lam) / absMinNz xHat) *
              ((d j - dHat j) * (x j - xHat j)) := Finset.sum_le_sum hcoord_bd
        _ = ((absMinNz xHat + 2 * lam) / absMinNz xHat) *
              ∑ j ∈ Jpos, (d j - dHat j) * (x j - xHat j) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((absMinNz xHat + 2 * lam) / absMinNz xHat) *
              ∑ j : Fin n, (d j - dHat j) * (x j - xHat j) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hmono_coord) (by positivity)
        _ = ((absMinNz xHat + 2 * lam) / absMinNz xHat) * ⟪d - dHat, x - xHat⟫_ℝ := by
            congr 1
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub,
              Pi.sub_apply]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hinner_xy : ⟪d - dHat, x - xHat⟫_ℝ = ⟪y - yStar, matrixCLM A x - b⟫_ℝ := by
      rw [← hy_eq]
      have hsub_adj : (matrixCLM A).adjoint y - dHat = (matrixCLM A).adjoint (y - yStar) := by
        dsimp only [dHat]; rw [← map_sub]
      rw [hsub_adj, real_inner_comm, ContinuousLinearMap.adjoint_inner_right, map_sub,
        hxHat_spec.1, real_inner_comm]
    have hinner_cs : ⟪d - dHat, x - xHat⟫_ℝ ≤ ‖y - yStar‖ * ‖matrixCLM A x - b‖ :=
      hinner_xy ▸ real_inner_le_norm _ _
    have hy_err : ‖y - yStar‖ ≤ γ * ‖matrixCLM A x - b‖ := by
      have h1 : tildeSigmaMin A ^ 2 * ‖y - yStar‖ ^ 2 ≤
          ((absMinNz xHat + 2 * lam) / absMinNz xHat) * (‖y - yStar‖ * ‖matrixCLM A x - b‖) :=
        hnorm_diff_le.trans (hsum_bd.trans (mul_le_mul_of_nonneg_left hinner_cs (by positivity)))
      have h2 : (tildeSigmaMin A ^ 2 * ‖y - yStar‖) * ‖y - yStar‖ ≤
          (((absMinNz xHat + 2 * lam) / absMinNz xHat) * ‖matrixCLM A x - b‖) * ‖y - yStar‖ := by
        linarith [show (tildeSigmaMin A ^ 2 * ‖y - yStar‖) * ‖y - yStar‖ =
            tildeSigmaMin A ^ 2 * ‖y - yStar‖ ^ 2 by ring]
      have h3 := le_of_mul_le_mul_right h2 hy_pos
      have hsig2 : 0 < tildeSigmaMin A ^ 2 := sq_pos_of_pos hsig_pos
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hsig2.le)
      rw [← mul_assoc, inv_mul_cancel₀ hsig2.ne', one_mul] at h4
      exact h4.trans_eq (by dsimp only [γ]; ring)
    have hsym := Optimization.subgradBregmanDiv_symmetrized f d dHat xHat x
    have hbg2_nn :=
      Optimization.subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff hdHat_sub (u := x)
    have hinner_sym : ⟪dHat - d, xHat - x⟫_ℝ = ⟪d - dHat, x - xHat⟫_ℝ := by
      rw [show dHat - d = -(d - dHat) by abel, show xHat - x = -(x - xHat) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
    calc Optimization.subgradBregmanDiv f d xHat x
        ≤ Optimization.subgradBregmanDiv f d xHat x +
            Optimization.subgradBregmanDiv f dHat x xHat := by linarith
      _ = ⟪d - dHat, x - xHat⟫_ℝ := hsym.trans hinner_sym
      _ ≤ ‖y - yStar‖ * ‖matrixCLM A x - b‖ := hinner_cs
      _ ≤ (γ * ‖matrixCLM A x - b‖) * ‖matrixCLM A x - b‖ :=
          mul_le_mul_of_nonneg_right hy_err (norm_nonneg _)
      _ = γ * ‖matrixCLM A x - b‖ ^ 2 := by ring

/-- **Explicit sparse Bregman error bound and PL constant**: for `f(x) = λ ‖x‖₁ + (1/2) ‖x‖₂²`
(`0 ≤ lam`), consistent `A x = b`, and nonzero primal solution `x̂ = primalSol A b f ≠ 0`, the dual
objective satisfies the PL inequality and the primal-dual error bound
`D_f^d(x, x̂) ≤ γ(x̂) ‖A x - b‖₂²` with explicit constant
`γ(x̂) = tildeσ_min(A)⁻² · (|x̂|_{min} + 2λ) / |x̂|_{min}`. -/
theorem sparse_bregman_error_bound {lam : ℝ} (hlam : 0 ≤ lam)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (hxHat_ne : primalSol A b (sparseBregmanObj lam) ≠ 0) :
    let f := sparseBregmanObj lam
    let xHat := primalSol A b f
    let γ := (tildeSigmaMin A ^ 2)⁻¹ * ((absMinNz xHat + 2 * lam) / absMinNz xHat)
    0 < γ ∧
      IsPolyakLojasiewiczOn (dualObj A b f) (dualGrad A b f) Set.univ
        (dualOptVal A b f) (1 / (2 * γ)) ∧
      ∀ (x d : EuclideanSpace ℝ (Fin n)),
        d ∈ Optimization.hilbertSubdiff f x →
        d ∈ LinearMap.range (matrixCLM A).adjoint.toLinearMap →
        Optimization.subgradBregmanDiv f d xHat x ≤ γ * ‖matrixCLM A x - b‖ ^ 2 := by
  intro f xHat γ
  have hf : StrongConvexOn Set.univ (1 : ℝ) f := strongConvexOn_sparseBregmanObj hlam
  have hxHat_spec := primalSol_spec zero_lt_one A b hcons hf
  have hA_ne : A ≠ 0 := by
    intro hA0
    have hb0 : b = 0 := by
      rw [← hxHat_spec.1]; ext i; simp [matrixCLM_apply, hA0]
    have hle := hxHat_spec.2 0 (by simp [hb0])
    have hf0 : f 0 = 0 := by simp [f, Optimization.weightedL1_zero]
    have hf_pos : 0 < f xHat := by
      have h1 := Optimization.weightedL1_nonneg hlam xHat
      have h2 : 0 < (1 / 2 : ℝ) * ‖xHat‖ ^ 2 := by
        have hxn : 0 < ‖xHat‖ := norm_pos_iff.mpr hxHat_ne
        positivity
      change 0 < Optimization.weightedL1 lam xHat + (1 / 2 : ℝ) * ‖xHat‖ ^ 2
      linarith
    linarith
  have hsig_pos : 0 < tildeSigmaMin A := tildeSigmaMin_pos hA_ne
  have hxmin_pos : 0 < absMinNz xHat := absMinNz_pos hxHat_ne
  have hγ_pos : 0 < γ := by positivity
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one A b hcons hf
  obtain ⟨yOpt, hyOpt⟩ := hopt.1
  have hEB : ∀ (x d : EuclideanSpace ℝ (Fin n)),
      d ∈ Optimization.hilbertSubdiff f x →
      d ∈ LinearMap.range (matrixCLM A).adjoint.toLinearMap →
      Optimization.subgradBregmanDiv f d xHat x ≤ γ * ‖matrixCLM A x - b‖ ^ 2 :=
    sparse_bregman_error_bound_nonzero hlam hcons hsig_pos hxmin_pos
  refine ⟨hγ_pos, ?_, hEB⟩
  refine ⟨by positivity, ⟨yOpt, Set.mem_univ yOpt, ?_⟩, fun y _ ↦ ?_,
    hasFDerivAt_dualObj zero_lt_one A b hf, fun y _ ↦ ?_⟩
  · rw [hopt.2.1]; exact (hopt.2.2.1 yOpt).mp hyOpt
  · rw [hopt.2.1]; exact weakDuality_primalDual zero_lt_one hf hxHat_spec.1 y
  · have hsub := subgradBregmanDiv_eq_dualObj_sub zero_lt_one hcons hf y
    have hbd := hEB (conjGrad f ((matrixCLM A).adjoint y)) ((matrixCLM A).adjoint y)
      hsub.1 ⟨y, rfl⟩
    have hden : 1 / (2 * (1 / (2 * γ))) = γ := by field_simp [hγ_pos.ne']
    rw [hden, dualGrad_apply]
    linarith [hsub.2]

/-- General sparse Bregman error bound (covering all `x̂`, including `x̂ = 0`) derived from the
regularity properties of `sparseBregmanObj lam`. -/
theorem sparse_bregman_error_bound_exists {lam : ℝ} (hlam : 0 ≤ lam)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ x₀, matrixCLM A x₀ = b) :
    let f := sparseBregmanObj lam
    let xHat := primalSol A b f
    ∃ γ : ℝ, 0 < γ ∧
      IsPolyakLojasiewiczOn (dualObj A b f) (dualGrad A b f) Set.univ
        (dualOptVal A b f) (1 / (2 * γ)) ∧
      ∀ (x d : EuclideanSpace ℝ (Fin n)),
        d ∈ Optimization.hilbertSubdiff f x →
        d ∈ LinearMap.range (matrixCLM A).adjoint.toLinearMap →
        Optimization.subgradBregmanDiv f d xHat x ≤ γ * ‖matrixCLM A x - b‖ ^ 2 := by
  have hf : StrongConvexOn Set.univ (1 : ℝ) (sparseBregmanObj lam : EuclideanSpace ℝ (Fin n) → ℝ) :=
    strongConvexOn_sparseBregmanObj hlam
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one A b hcons hf
  obtain ⟨yOpt, hyOpt⟩ := hopt.1
  have hne : (Optimization.hilbertSubdiff (sparseBregmanObj lam)
      (primalSol A b (sparseBregmanObj lam)) ∩
      (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set _)).Nonempty :=
    ⟨(matrixCLM A).adjoint yOpt, (hopt.2.2.2 yOpt hyOpt).2, yOpt, rfl⟩
  exact dual_error_bound_of_regularity zero_lt_one hcons hf
    (isSubdiffCalmAt_sparseBregmanObj hlam _)
    (hasLinearSubdiffGrowth_sparseBregmanObj hlam)
    (isLinearlyRegular_subdiff_sparseBregmanObj_range_adjoint hlam (matrixCLM A) hne)

/-- For `0 < m`, `0 < lam`, and any consistent linear system `A x = b`, the sparse dual function
`g(y) = (1/2) ‖S_lam(Aᵀ y)‖₂² - ⟪b, y⟫_ℝ` is NOT strongly convex for any `μ > 0`, yet satisfies
the Polyak–Łojasiewicz inequality globally. -/
theorem sparseDual_pl_and_not_strongConvex (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ x₀, matrixCLM A x₀ = b) :
    let g : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
      (1 / 2 : ℝ) * ‖EuclideanSpace.softThreshold lam (A.toEuclideanLin.adjoint y)‖ ^ 2 -
        ⟪b, y⟫_ℝ
    (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ g) ∧
      ∃ μ : ℝ, IsPolyakLojasiewiczOn g (dualGrad A b (sparseBregmanObj lam)) Set.univ
        (dualOptVal A b (sparseBregmanObj lam)) μ := by
  intro g
  refine ⟨fun μ hμ ↦ not_strongConvexOn_sparseDual hm hlam A b μ hμ, ?_⟩
  obtain ⟨γ, _, hpl, -⟩ := sparse_bregman_error_bound_exists hlam.le hcons
  have hadj : ∀ y : EuclideanSpace ℝ (Fin m),
      (matrixCLM A).adjoint y = A.toEuclideanLin.adjoint y := fun y ↦ by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪matrixCLM A x, y⟫_ℝ = ⟪x, A.toEuclideanLin.adjoint y⟫_ℝ
    rw [LinearMap.adjoint_inner_right]
    rfl
  have hgeq : dualObj A b (sparseBregmanObj lam) = g := by
    ext y
    rw [dualObj_apply, conjReal_sparseBregmanObj hlam.le, hadj]
  refine ⟨1 / (2 * γ), ?_⟩
  rwa [← hgeq]

end SparseErrorBound

end Papers.arxiv_2310_17338
