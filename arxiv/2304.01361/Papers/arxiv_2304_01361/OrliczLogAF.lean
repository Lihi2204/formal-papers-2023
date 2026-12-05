module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang-Jian Zhao, "Orlicz
   log-Aleksandrov-Fenchel inequality", arXiv:2304.01361 (v1), https://arxiv.org/abs/2304.01361.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01361.AreaMeasureSupport
public import Papers.arxiv_2304_01361.OrliczAleksandrovFenchel

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Orlicz Log-Aleksandrov--Fenchel Inequality

Formalizes the main theorem of Chang-Jian Zhao (`arXiv:2304.01361v1`, Section 1 equation `(1.4)`
and Section 4 Theorem 4.3, equations `(4.9)`--`(4.16)`), proving:
1. The logarithmic entropy / Hölder-limit inequality `(4.16)` (`orliczLogAF_entropy_bound`)
   together with dilate sufficiency (`orliczLogAF_entropy_bound_eq_of_smul`) and the exact
   almost-everywhere support-ratio constancy characterization
   (`orliczLogAF_entropy_bound_eq_iff_ae_const`).
2. **Theorem 4.3** (`orlicz_log_aleksandrovFenchel`, equations `(4.9)` and `(1.4)`): the Orlicz
   log-Aleksandrov--Fenchel inequality for $2 \le n$, $1 \le r \le n - 1$, $\varphi \in \Phi$, and
   convex bodies $L_1, \dots, L_n, K_n \subset \mathbb{R}^n$ containing the origin in their
   interior.
3. The specialization of Theorem 4.3 at $K_n = L_n$ to the classical Aleksandrov--Fenchel
   inequality `(1.8)` (`aleksandrovFenchel_of_orlicz_log_aleksandrovFenchel`).

## Source correspondence

Compiled source: `main.tex` (`arXiv:2304.01361v1`).
- Section 1 (`main.tex:100-121`), equations `(1.4)` and `(1.8)`.
- Section 4, Theorem 4.3 (`main.tex:312-406`), equations `(4.9)`--`(4.16)`.

## Formalization notes

- Equations `(1.4)` (`main.tex:101`) and `(4.9)` (`main.tex:312`) state $1 \le r \le n$, whereas
  the $n$-th argument of $V(L_i, \dots, L_i, L_{r+1}, \dots, L_{n-1}, K_n)$ is $K_n$, requiring
  $1 \le r \le n - 1$ (for $r = n$, $K_n$ disappears from the numerator and the inequality fails).
- Equation `(4.16)` (`main.tex:402`) states equality iff $K_n$ and $L_n$ are homothetic; the true
  equality condition is proportionality of support functions $h_{K_n} = c h_{L_n}$ (dilates
  $K_n = c L_n$ with $c > 0$). See `Papers/arxiv-2304.01361/README.md` (`## Formalization Notes`)
  and `Papers/arxiv-2304.01361/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Convex ConvexBody Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_01361

/-! ### Auxiliary continuity and normalized integral lemmas -/

section Helpers

private lemma continuous_sphere_log_orlicz_ratio {n : ℕ} {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1))) :=
  Real.continuousOn_log.comp_continuous (continuous_sphere_orlicz_ratio hφ h0K h0L) fun u ↦
    (hφ.pos_of_pos (innerSupportFun_div_pos h0K h0L u)).ne'

private lemma integral_inv_orlicz_normalized {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1))⁻¹
        ∂normalizedOrliczMultipleMixedVolumeMeasure φ C K L =
      mixedVolume (consBody L C) / orliczMultipleMixedVolume φ C L K := by
  rw [integral_normalizedOrliczMultipleMixedVolumeMeasure hn hφ hC h0K h0L,
    integral_orliczMultipleMixedVolumeMeasure_eq_mixedVolumeMeasure hφ C h0K h0L]
  have hcongr : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) *
        (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1))⁻¹ ∂mixedVolumeMeasure C L =
      ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (1 : ℝ) ∂mixedVolumeMeasure C L := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hpos := (hφ.pos_of_pos (innerSupportFun_div_pos h0K h0L u)).ne'
    exact mul_inv_cancel₀ hpos
  have : IsFiniteMeasure (mixedVolumeMeasure C L) :=
    instIsFiniteMeasureMixedVolumeMeasure C L
  rw [hcongr, integral_const, smul_eq_mul, mul_one]
  change (orliczMultipleMixedVolume φ C L K)⁻¹ * (mixedVolumeMeasure C L).real Set.univ = _
  rw [mixedVolumeMeasure_real_univ hn C h0L, div_eq_inv_mul]

end Helpers

/-! ### Section 4: Entropy / Hölder-limit inequality `(4.16)` and Theorem 4.3 `(4.9)` -/

section OrliczLogAleksandrovFenchel

/-- **Entropy / Hölder-limit inequality** (`main.tex:399-402`, eq. `(4.16)`):
for $1 \le n$, $\varphi \in \Phi$, and convex bodies $L_1, \dots, L_{n-1}, K_n, L_n$ containing
the origin in their interior,
$$\int_{S^{n-1}} \ln\left(\varphi\left(\frac{h_{K_n}(u)}{h_{L_n}(u)}\right)\right)
  d\bar{V}_\varphi(L_1, \dots, L_{n-1}, K_n, L_n)(u)
  \ge \ln\left(\frac{V_\varphi(L_1, \dots, L_{n-1}, L_n, K_n)}{V(L_1, \dots, L_n)}\right).$$ -/
theorem orliczLogAF_entropy_bound {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.log (orliczMultipleMixedVolume φ C L K / mixedVolume (consBody L C)) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1))
        ∂normalizedOrliczMultipleMixedVolumeMeasure φ C K L := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  let μ := normalizedOrliczMultipleMixedVolumeMeasure φ C K L
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_normalizedOrliczMultipleMixedVolumeMeasure hn hφ hC h0K h0L
  obtain ⟨rK, RK, hrK_pos, hrK_le, hK_bnd⟩ := exists_bounds_innerSupportFun_sphere hn h0K
  obtain ⟨rL, RL, hrL_pos, hrL_le, hL_bnd⟩ := exists_bounds_innerSupportFun_sphere hn h0L
  have hRK_pos : 0 < RK := lt_of_lt_of_le hrK_pos hrK_le
  have hRL_pos : 0 < RL := lt_of_lt_of_le hrL_pos hrL_le
  let a : ℝ := rK / RL
  let b : ℝ := RK / rL
  have ha_pos : 0 < a := div_pos hrK_pos hRL_pos
  have hab : a ≤ b := div_le_div₀ hRK_pos.le hrK_le hrL_pos hrL_le
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun u ↦ (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1))⁻¹
  have hf_cont : Continuous f :=
    (continuous_sphere_orlicz_ratio hφ h0K h0L).inv₀ fun u ↦
      (hφ.pos_of_pos (innerSupportFun_div_pos h0K h0L u)).ne'
  have hf_mem : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f u ∈ Set.Icc ((φ b)⁻¹) ((φ a)⁻¹) := by
    intro u
    have hgu : K.innerSupportFun u.1 / L.innerSupportFun u.1 ∈ Set.Icc a b :=
      ⟨div_le_div₀ (innerSupportFun_nonneg_of_zero_mem_interior h0K u) (hK_bnd u).1
         (innerSupportFun_pos_of_zero_mem_interior h0L u) (hL_bnd u).2,
       div_le_div₀ hRK_pos.le (hK_bnd u).2 hrL_pos (hL_bnd u).1⟩
    refine ⟨inv_anti₀ (hφ.pos_of_pos (innerSupportFun_div_pos h0K h0L u))
        (hφ.monotoneOn (le_of_lt (lt_of_lt_of_le ha_pos hgu.1)) hb_pos.le hgu.2),
      inv_anti₀ (hφ.pos_of_pos ha_pos)
        (hφ.monotoneOn ha_pos.le (le_of_lt (lt_of_lt_of_le ha_pos hgu.1)) hgu.1)⟩
  have hconc : StrictConcaveOn ℝ (Set.Icc ((φ b)⁻¹) ((φ a)⁻¹)) Real.log :=
    ⟨convex_Icc _ _, fun x hx y hy hxy u v hu hv huv ↦
      strictConcaveOn_log_Ioi.2
        (lt_of_lt_of_le (inv_pos.mpr (hφ.pos_of_pos hb_pos)) hx.1)
        (lt_of_lt_of_le (inv_pos.mpr (hφ.pos_of_pos hb_pos)) hy.1) hxy hu hv huv⟩
  have hcont_log : ContinuousOn Real.log (Set.Icc ((φ b)⁻¹) ((φ a)⁻¹)) :=
    Real.continuousOn_log.mono fun _ hx ↦
      (lt_of_lt_of_le (inv_pos.mpr (hφ.pos_of_pos hb_pos)) hx.1).ne'
  have hint_log_f : Integrable (Real.log ∘ f) μ := by
    have heq_fn : (Real.log ∘ f) =
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          - Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1)) :=
      funext fun u ↦ Real.log_inv _
    rw [heq_fn]
    exact ((continuous_sphere_log_orlicz_ratio hφ h0K h0L).neg).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hjensen := hconc.ae_eq_const_or_lt_map_average hcont_log isClosed_Icc
    (ae_of_all _ hf_mem)
    (hf_cont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
    hint_log_f
  have hlog_le : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Real.log (f u) ∂μ ≤
      Real.log (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u ∂μ) := by
    rw [average_eq_integral (μ := μ), average_eq_integral (μ := μ)] at hjensen
    rcases hjensen with hae | hlt
    · have hae_log : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Real.log (f u)) =ᵐ[μ]
          fun _ ↦ Real.log (∫ x, f x ∂μ) :=
        hae.mono fun u hu ↦ by simp [Function.const, hu]
      rw [integral_congr_ae hae_log, integral_const, probReal_univ, one_smul]
    · exact hlt.le
  have hlog_f : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Real.log (f u) ∂μ =
      - ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1)) ∂μ := by
    have hcongr : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Real.log (f u)) =
        fun u ↦ - Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1)) := by
      ext u; exact Real.log_inv _
    rw [hcongr, integral_neg]
  have hvL_pos : 0 < mixedVolume (consBody L C) :=
    mixedVolume_pos_of_nonempty_interior fun r ↦ by
      rcases r with ⟨_ | m, hm⟩
      · simpa [consBody_def] using ⟨0, h0L⟩
      · simpa [consBody_def] using ⟨0, hC _⟩
  have hvlk_pos : 0 < orliczMultipleMixedVolume φ C L K :=
    orliczMultipleMixedVolume_pos hn hφ hC h0L h0K
  dsimp only [μ] at hlog_le hlog_f
  rw [hlog_f, integral_inv_orlicz_normalized hn hφ hC h0K h0L,
    Real.log_div hvL_pos.ne' hvlk_pos.ne'] at hlog_le
  rw [Real.log_div hvlk_pos.ne' hvL_pos.ne']
  linarith

/-- **Dilate sufficiency for equality in `(4.16)`**: if $K_n = c L_n$ with $c > 0$, then equality
holds in `orliczLogAF_entropy_bound`. -/
theorem orliczLogAF_entropy_bound_eq_of_smul {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    {c : ℝ} (hc : 0 < c) :
    Real.log (orliczMultipleMixedVolume φ C L (c • L) / mixedVolume (consBody L C)) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (φ ((c • L).innerSupportFun u.1 / L.innerSupportFun u.1))
        ∂normalizedOrliczMultipleMixedVolumeMeasure φ C (c • L) L := by
  have h0cL := zero_mem_interior_smul h0L hc
  have : IsProbabilityMeasure (normalizedOrliczMultipleMixedVolumeMeasure φ C (c • L) L) :=
    isProbabilityMeasure_normalizedOrliczMultipleMixedVolumeMeasure hn hφ hC h0cL h0L
  have hratio : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (c • L).innerSupportFun u.1 / L.innerSupportFun u.1 = c := fun u ↦ by
    rw [innerSupportFun_smul hc.le, mul_div_cancel_right₀ _
      (innerSupportFun_pos_of_zero_mem_interior h0L u).ne']
  have hvol : orliczMultipleMixedVolume φ C L (c • L) =
      φ c * mixedVolume (consBody L C) := by
    rw [orliczMultipleMixedVolume_def, mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L C]
    simp_rw [hratio]
    have hcongr : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ c * L.innerSupportFun u.1 ∂mixedAreaMeasure C =
        φ c * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          L.innerSupportFun u.1 ∂mixedAreaMeasure C := integral_const_mul _ _
    rw [hcongr]; ring
  have hvL_pos : 0 < mixedVolume (consBody L C) :=
    mixedVolume_pos_of_nonempty_interior fun r ↦ by
      rcases r with ⟨_ | m, hm⟩
      · simpa [consBody_def] using ⟨0, h0L⟩
      · simpa [consBody_def] using ⟨0, hC _⟩
  rw [hvol, mul_div_cancel_right₀ _ hvL_pos.ne']
  simp_rw [hratio]
  rw [integral_const, probReal_univ, one_smul]

/-- **A.e.-proportionality characterization of equality in `(4.16)`**: equality holds in
`orliczLogAF_entropy_bound` if and only if $h_{K_n}(u) / h_{L_n}(u)$ is
$S(L_1, \dots, L_{n-1}; \cdot)$-almost everywhere equal to a positive constant $c > 0$ on
$S^{n-1}$. This specializes to positive dilates $K_n = c L_n$ when the mixed area measure
$S(L_1, \dots, L_{n-1}; \cdot)$ is not concentrated on any hyperplane and $K_n, L_n$ are
homothetic (or when $S(L_1, \dots, L_{n-1}; \cdot)$ has full support, such as
$L_1 = \dots = L_{n-1} = B^n$), whereas for general tuples $(L_1, \dots, L_{n-1})$—such as
polytopes with finitely supported mixed area measures—support-function ratios can be
$S(L_1, \dots, L_{n-1}; \cdot)$-a.e. constant without $K_n = c L_n$. -/
theorem orliczLogAF_entropy_bound_eq_iff_ae_const {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    (Real.log (orliczMultipleMixedVolume φ C L K / mixedVolume (consBody L C)) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1))
        ∂normalizedOrliczMultipleMixedVolumeMeasure φ C K L) ↔
      ∃ c : ℝ, 0 < c ∧
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          K.innerSupportFun u.1 / L.innerSupportFun u.1) =ᵐ[mixedAreaMeasure C]
          Function.const _ c := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  let μ := normalizedOrliczMultipleMixedVolumeMeasure φ C K L
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_normalizedOrliczMultipleMixedVolumeMeasure hn hφ hC h0K h0L
  have hvL_pos : 0 < mixedVolume (consBody L C) :=
    mixedVolume_pos_of_nonempty_interior fun r ↦ by
      rcases r with ⟨_ | m, hm⟩
      · simpa [consBody_def] using ⟨0, h0L⟩
      · simpa [consBody_def] using ⟨0, hC _⟩
  have hvlk_pos : 0 < orliczMultipleMixedVolume φ C L K :=
    orliczMultipleMixedVolume_pos hn hφ hC h0L h0K
  constructor
  · intro heq
    obtain ⟨rK, RK, hrK_pos, hrK_le, hK_bnd⟩ := exists_bounds_innerSupportFun_sphere hn h0K
    obtain ⟨rL, RL, hrL_pos, hrL_le, hL_bnd⟩ := exists_bounds_innerSupportFun_sphere hn h0L
    have hRK_pos : 0 < RK := lt_of_lt_of_le hrK_pos hrK_le
    have hRL_pos : 0 < RL := lt_of_lt_of_le hrL_pos hrL_le
    let a : ℝ := rK / RL
    let b : ℝ := RK / rL
    have ha_pos : 0 < a := div_pos hrK_pos hRL_pos
    have hab : a ≤ b := div_le_div₀ hRK_pos.le hrK_le hrL_pos hrL_le
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun u ↦ (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1))⁻¹
    have hf_cont : Continuous f :=
      (continuous_sphere_orlicz_ratio hφ h0K h0L).inv₀ fun u ↦
        (hφ.pos_of_pos (innerSupportFun_div_pos h0K h0L u)).ne'
    have hf_mem : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f u ∈ Set.Icc ((φ b)⁻¹) ((φ a)⁻¹) := by
      intro u
      have hgu : K.innerSupportFun u.1 / L.innerSupportFun u.1 ∈ Set.Icc a b :=
        ⟨div_le_div₀ (innerSupportFun_nonneg_of_zero_mem_interior h0K u) (hK_bnd u).1
           (innerSupportFun_pos_of_zero_mem_interior h0L u) (hL_bnd u).2,
         div_le_div₀ hRK_pos.le (hK_bnd u).2 hrL_pos (hL_bnd u).1⟩
      refine ⟨inv_anti₀ (hφ.pos_of_pos (innerSupportFun_div_pos h0K h0L u))
          (hφ.monotoneOn (le_of_lt (lt_of_lt_of_le ha_pos hgu.1)) hb_pos.le hgu.2),
        inv_anti₀ (hφ.pos_of_pos ha_pos)
          (hφ.monotoneOn ha_pos.le (le_of_lt (lt_of_lt_of_le ha_pos hgu.1)) hgu.1)⟩
    have hconc : StrictConcaveOn ℝ (Set.Icc ((φ b)⁻¹) ((φ a)⁻¹)) Real.log :=
      ⟨convex_Icc _ _, fun x hx y hy hxy u v hu hv huv ↦
        strictConcaveOn_log_Ioi.2
          (lt_of_lt_of_le (inv_pos.mpr (hφ.pos_of_pos hb_pos)) hx.1)
          (lt_of_lt_of_le (inv_pos.mpr (hφ.pos_of_pos hb_pos)) hy.1) hxy hu hv huv⟩
    have hcont_log : ContinuousOn Real.log (Set.Icc ((φ b)⁻¹) ((φ a)⁻¹)) :=
      Real.continuousOn_log.mono fun _ hx ↦
        (lt_of_lt_of_le (inv_pos.mpr (hφ.pos_of_pos hb_pos)) hx.1).ne'
    have hint_log_f : Integrable (Real.log ∘ f) μ := by
      have heq_fn : (Real.log ∘ f) =
          fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            - Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1)) :=
        funext fun u ↦ Real.log_inv _
      rw [heq_fn]
      exact ((continuous_sphere_log_orlicz_ratio hφ h0K h0L).neg).integrable_of_hasCompactSupport
        (μ := μ) (HasCompactSupport.of_compactSpace _)
    have hjensen := hconc.ae_eq_const_or_lt_map_average hcont_log isClosed_Icc
      (ae_of_all _ hf_mem)
      (hf_cont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
      hint_log_f
    rw [average_eq_integral (μ := μ), average_eq_integral (μ := μ)] at hjensen
    have hae_f : f =ᵐ[μ] Function.const _ (∫ u, f u ∂μ) := by
      rcases hjensen with hae | hlt
      · exact hae
      · exfalso
        have hlog_f : ∫ u, Real.log (f u) ∂μ =
            - ∫ u, Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1)) ∂μ := by
          have hcongr : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              Real.log (f u)) =
              fun u ↦ - Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1)) := by
            ext u; exact Real.log_inv _
          rw [hcongr, integral_neg]
        dsimp only [μ] at hlog_f hlt
        rw [hlog_f, integral_inv_orlicz_normalized hn hφ hC h0K h0L,
          Real.log_div hvL_pos.ne' hvlk_pos.ne'] at hlt
        rw [Real.log_div hvlk_pos.ne' hvL_pos.ne'] at heq
        linarith
    have hae_area : f =ᵐ[mixedAreaMeasure C] Function.const _ (∫ u, f u ∂μ) := by
      change ∀ᵐ u ∂μ, f u = Function.const _ (∫ v, f v ∂μ) u at hae_f
      change ∀ᵐ u ∂mixedAreaMeasure C, f u = Function.const _ (∫ v, f v ∂μ) u
      rw [ae_iff] at hae_f ⊢
      let Eset : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        {u | ¬ f u = Function.const _ (∫ v, f v ∂μ) u}
      have hE_meas : MeasurableSet Eset :=
        (isClosed_eq hf_cont continuous_const).isOpen_compl.measurableSet
      have hμE : μ Eset = 0 := hae_f
      let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦
        (orliczMultipleMixedVolume φ C L K)⁻¹ *
          ((n : ℝ)⁻¹ * φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) * L.innerSupportFun u.1)
      have hw_pos : ∀ u, 0 < w u := fun u ↦
        mul_pos (inv_pos.mpr hvlk_pos) (mul_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
          (hφ.pos_of_pos (innerSupportFun_div_pos h0K h0L u)))
          (innerSupportFun_pos_of_zero_mem_interior h0L u))
      have hw_cont : Continuous w :=
        continuous_const.mul ((continuous_const.mul
          (continuous_sphere_orlicz_ratio hφ h0K h0L)).mul
            (continuous_sphere_innerSupportFun L))
      have hset_int : ∫ u in Eset, w u ∂mixedAreaMeasure C = 0 := by
        have h1 : ∫ u in Eset, w u ∂mixedAreaMeasure C =
            ∫ u, Eset.indicator w u ∂mixedAreaMeasure C :=
          (integral_indicator hE_meas).symm
        have h2 : ∫ u, Eset.indicator w u ∂mixedAreaMeasure C =
            ∫ u, Eset.indicator (fun _ ↦ (1 : ℝ)) u ∂μ := by
          dsimp only [μ]
          rw [integral_normalizedOrliczMultipleMixedVolumeMeasure hn hφ hC h0K h0L,
            integral_orliczMultipleMixedVolumeMeasure hφ C h0K h0L, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          by_cases hu : u ∈ Eset <;> simp [hu, w, mul_assoc]
        have h3 : ∫ u, Eset.indicator (fun _ ↦ (1 : ℝ)) u ∂μ = 0 := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
          simp only [Measure.real, hμE, ENNReal.toReal_zero]
        linarith
      have h_eq_zero : ∀ᵐ u ∂(mixedAreaMeasure C).restrict Eset, w u = 0 :=
        (setIntegral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun u ↦ (hw_pos u).le)
          (hw_cont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn).mp hset_int
      rw [ae_restrict_iff' hE_meas, ae_iff] at h_eq_zero
      have hsub_null : Eset ⊆ {u | ¬ (u ∈ Eset → w u = 0)} := fun u hu h ↦
        (hw_pos u).ne' (h hu)
      exact measure_mono_null hsub_null h_eq_zero
    have hmass_pos : 0 < (mixedAreaMeasure C).real Set.univ :=
      mixedAreaMeasure_real_univ_pos_of_nonempty_interior hn fun j ↦ ⟨0, hC j⟩
    have hne_full : ({u | f u = ∫ v, f v ∂μ}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      change ∀ᵐ u ∂mixedAreaMeasure C, f u = Function.const _ (∫ v, f v ∂μ) u at hae_area
      dsimp only [Function.const] at hae_area
      rw [ae_iff] at hae_area
      have hcompl : {u | ¬ f u = ∫ v, f v ∂μ} = Set.univ := by
        ext u
        refine ⟨fun _ ↦ Set.mem_univ u, fun _ hu ↦ ?_⟩
        have hmem : u ∈ ({u | f u = ∫ v, f v ∂μ} : Set _) := hu
        rw [hempty] at hmem
        exact hmem
      rw [hcompl] at hae_area
      simp [Measure.real, hae_area] at hmass_pos
    obtain ⟨u0, hu0⟩ := hne_full
    refine ⟨K.innerSupportFun u0.1 / L.innerSupportFun u0.1,
      innerSupportFun_div_pos h0K h0L u0, hae_area.mono fun u hu ↦ ?_⟩
    have hinv_eq : (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1))⁻¹ =
        (φ (K.innerSupportFun u0.1 / L.innerSupportFun u0.1))⁻¹ := hu.trans hu0.symm
    have hφ_eq : φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) =
        φ (K.innerSupportFun u0.1 / L.innerSupportFun u0.1) := inv_injective hinv_eq
    exact hφ.strictMonoOn.injOn (innerSupportFun_div_pos h0K h0L u).le
      (innerSupportFun_div_pos h0K h0L u0).le hφ_eq
  · rintro ⟨c, hc, hae⟩
    have hvol : orliczMultipleMixedVolume φ C L K = φ c * mixedVolume (consBody L C) := by
      rw [orliczMultipleMixedVolume_def, mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L C]
      have hcongr : ∫ u, φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) *
          L.innerSupportFun u.1 ∂mixedAreaMeasure C =
          φ c * ∫ u, L.innerSupportFun u.1 ∂mixedAreaMeasure C := by
        rw [← integral_const_mul]
        refine integral_congr_ae (hae.mono fun u hu ↦ ?_)
        dsimp only [Function.const] at hu ⊢
        rw [hu]
      rw [hcongr]; ring
    have hae_μ : (fun u ↦ Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1))) =ᵐ[μ]
        fun _ ↦ Real.log (φ c) := by
      change μ {u | ¬ Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1)) =
          Real.log (φ c)} = 0
      let Eset : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        {u | ¬ K.innerSupportFun u.1 / L.innerSupportFun u.1 = c}
      have hE_meas : MeasurableSet Eset :=
        (isClosed_eq (continuous_sphere_innerSupportFun_div K h0L)
          continuous_const).isOpen_compl.measurableSet
      have hsub : {u | ¬ Real.log (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1)) =
          Real.log (φ c)} ⊆ Eset := fun u hu hcu ↦ hu (by simp [hcu])
      refine measure_mono_null hsub ?_
      have hμE_real : μ.real Eset = 0 := by
        have h1 : μ.real Eset = ∫ u, Eset.indicator (fun _ ↦ (1 : ℝ)) u ∂μ := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
        rw [h1]
        dsimp only [μ]
        rw [integral_normalizedOrliczMultipleMixedVolumeMeasure hn hφ hC h0K h0L,
          integral_orliczMultipleMixedVolumeMeasure hφ C h0K h0L]
        have hzero : ∫ u,
            ((n : ℝ)⁻¹ * φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) *
              L.innerSupportFun u.1) * Eset.indicator (fun _ ↦ (1 : ℝ)) u
            ∂mixedAreaMeasure C = 0 := by
          refine integral_eq_zero_of_ae ?_
          change ∀ᵐ u ∂mixedAreaMeasure C, K.innerSupportFun u.1 / L.innerSupportFun u.1 = c at hae
          refine hae.mono fun u hu ↦ ?_
          have hnot : u ∉ Eset := fun h ↦ h hu
          simp [Eset, hnot]
        rw [hzero, mul_zero]
      rwa [Measure.real, ENNReal.toReal_eq_zero_iff,
        or_iff_left (measure_ne_top μ Eset)] at hμE_real
    rw [hvol, mul_div_cancel_right₀ _ hvL_pos.ne', integral_congr_ae hae_μ, integral_const,
      probReal_univ, one_smul]

/-- **Orlicz log-Aleksandrov--Fenchel inequality** (`main.tex:312-315`, Theorem 4.3, eq. `(4.9)`
and `main.tex:100-104`, eq. `(1.4)`): for $2 \le n$, $1 \le r \le n - 1$, $\varphi \in \Phi$, and
convex bodies $L_1, \dots, L_n, K_n \subset \mathbb{R}^n$ containing the origin in their interior,
$$\int_{S^{n-1}} \ln\left(\varphi\left(\frac{h_{K_n}(u)}{h_{L_n}(u)}\right)\right)
  d\bar{V}_\varphi(L_1, \dots, L_{n-1}, K_n, L_n)(u)
  \ge \ln\left(\varphi\left(\frac{\prod_{i=1}^r
    V(L_i, \dots, L_i, L_{r+1}, \dots, L_{n-1}, K_n)^{1/r}}{V(L_1, \dots, L_n)}\right)\right).$$ -/
theorem orlicz_log_aleksandrovFenchel {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ n - 1)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L j : Set (EuclideanSpace ℝ (Fin n))))
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      fun j ↦ L ⟨j.1, by omega⟩
    let Ln : ConvexBody (EuclideanSpace ℝ (Fin n)) := L ⟨n - 1, by omega⟩
    Real.log (φ ((∏ i : Fin r,
        ConvexBody.mixedVolume (afSymmAppendBody r hr C K i) ^
          ((1 : ℝ) / (r : ℝ))) / ConvexBody.mixedVolume L)) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (φ (K.innerSupportFun u.1 / Ln.innerSupportFun u.1))
        ∂normalizedOrliczMultipleMixedVolumeMeasure φ C K Ln := by
  intro C Ln
  have hn1 : 1 ≤ n := by omega
  have hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set _) := fun j ↦ h0L _
  have h0Ln : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Ln : Set _) := h0L _
  have h_app_Ln : appendBody C Ln = L := by
    funext j
    rw [appendBody_def]
    dsimp only [C, Ln]
    split_ifs with hj
    · rfl
    · congr 1; ext; dsimp; omega
  have h_mv_cons : mixedVolume (consBody Ln C) = mixedVolume L := by
    rw [← mixedVolume_appendBody_eq_consBody hn1 C Ln, h_app_Ln]
  have horl := orlicz_aleksandrovFenchel hn hr1 hr hφ hC h0Ln h0K
  rw [h_app_Ln] at horl
  have hvL_pos : 0 < mixedVolume L := mixedVolume_pos_of_nonempty_interior fun j ↦ ⟨0, h0L j⟩
  have hφ_le : φ ((∏ i : Fin r,
      mixedVolume (afSymmAppendBody r hr C K i) ^
        ((1 : ℝ) / (r : ℝ))) / mixedVolume L) ≤
      orliczMultipleMixedVolume φ C Ln K / mixedVolume (consBody Ln C) := by
    rw [h_mv_cons, le_div_iff₀ hvL_pos, mul_comm]
    exact horl
  have hprod_pos : 0 < ∏ i : Fin r,
      mixedVolume (afSymmAppendBody r hr C K i) ^ ((1 : ℝ) / (r : ℝ)) := by
    refine Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos
      (mixedVolume_pos_of_nonempty_interior fun j ↦ ?_) _
    rw [afSymmAppendBody_def]
    dsimp only
    split_ifs <;> first | exact ⟨0, h0K⟩ | exact ⟨0, hC _⟩
  have hφ_pos : 0 < φ ((∏ i : Fin r,
      mixedVolume (afSymmAppendBody r hr C K i) ^ ((1 : ℝ) / (r : ℝ))) / mixedVolume L) :=
    hφ.pos_of_pos (div_pos hprod_pos hvL_pos)
  exact (Real.log_le_log hφ_pos hφ_le).trans (orliczLogAF_entropy_bound hn1 hφ hC h0K h0Ln)

/-- **Remark 1 (`main.tex:117-121`, eq. `(1.8)`)**: setting $K_n = L_n$ in Theorem 4.3 recovers
the classical Aleksandrov--Fenchel inequality `(1.8)` for $1 \le r \le n - 1$ directly from
`orlicz_log_aleksandrovFenchel`. -/
theorem aleksandrovFenchel_of_orlicz_log_aleksandrovFenchel {n r : ℕ} (hn : 2 ≤ n)
    (hr1 : 1 ≤ r) (hr : r ≤ n - 1)
    {L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L j : Set (EuclideanSpace ℝ (Fin n)))) :
    ∏ i : Fin r, mixedVolume (afSymmTuple r (by omega) L i) ≤ mixedVolume L ^ r := by
  let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun j ↦ L ⟨j.1, by omega⟩
  let Ln : ConvexBody (EuclideanSpace ℝ (Fin n)) := L ⟨n - 1, by omega⟩
  have h_app_Ln : appendBody C Ln = L := by
    funext j; rw [appendBody_def]; dsimp only [C, Ln]
    split_ifs <;> [rfl; (congr 1; ext; dsimp; omega)]
  have hlog :=
    orlicz_log_aleksandrovFenchel hn hr1 hr isOrliczFunction_id h0L (h0L ⟨n - 1, by omega⟩)
  dsimp only [id_eq] at hlog
  have hzero : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.log (Ln.innerSupportFun u.1 / Ln.innerSupportFun u.1)
      ∂normalizedOrliczMultipleMixedVolumeMeasure id C Ln Ln = 0 := by
    have hcongr : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.log (Ln.innerSupportFun u.1 / Ln.innerSupportFun u.1)) = fun _ ↦ 0 := by
      ext u
      rw [div_self (innerSupportFun_pos_of_zero_mem_interior (h0L ⟨n - 1, by omega⟩) u).ne',
        Real.log_one]
    rw [hcongr, integral_zero]
  rw [hzero] at hlog
  have hvL_pos : 0 < mixedVolume L := mixedVolume_pos_of_nonempty_interior fun j ↦ ⟨0, h0L j⟩
  have hprod_pos : 0 < ∏ i : Fin r,
      mixedVolume (afSymmAppendBody r hr C Ln i) ^ ((1 : ℝ) / (r : ℝ)) := by
    refine Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos
      (mixedVolume_pos_of_nonempty_interior fun j ↦ ?_) _
    rw [afSymmAppendBody_def]
    dsimp only
    split_ifs <;> exact ⟨0, h0L _⟩
  have hratio_le : (∏ i : Fin r,
      mixedVolume (afSymmAppendBody r hr C Ln i) ^ ((1 : ℝ) / (r : ℝ))) / mixedVolume L ≤ 1 := by
    rwa [Real.log_le_iff_le_exp (div_pos hprod_pos hvL_pos), Real.exp_zero] at hlog
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have h1 : (∏ i : Fin r, mixedVolume (afSymmTuple r (by omega) L i)) ^ ((1 : ℝ) / (r : ℝ)) ≤
      mixedVolume L := by
    rw [finset_prod_rpow_of_nonneg _ _ (fun _ _ ↦ ConvexBody.mixedVolume_nonneg _)]
    have hsymm : ∀ i : Fin r,
        afSymmTuple r (by omega) L i = afSymmAppendBody r hr C Ln i := fun i ↦ by
      rw [afSymmAppendBody_eq_afSymmTuple, h_app_Ln]
    simp_rw [hsymm]
    exact (div_le_one hvL_pos).mp hratio_le
  calc ∏ i : Fin r, mixedVolume (afSymmTuple r (by omega) L i)
      = ((∏ i : Fin r, mixedVolume (afSymmTuple r (by omega) L i)) ^
          ((1 : ℝ) / (r : ℝ))) ^ r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul
          (Finset.prod_nonneg fun _ _ ↦ ConvexBody.mixedVolume_nonneg _),
          one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    _ ≤ mixedVolume L ^ r :=
        pow_le_pow_left₀ (Real.rpow_nonneg
          (Finset.prod_nonneg fun _ _ ↦ ConvexBody.mixedVolume_nonneg _) _) h1 r

end OrliczLogAleksandrovFenchel

end Papers.arxiv_2304_01361
