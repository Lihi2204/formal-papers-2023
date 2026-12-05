/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Migorski, JC. Yao, SD. Zeng, "A class of
   elliptic quasi-variational-hemivariational inequalities with applications", arXiv:2309.04609,
   https://arxiv.org/abs/2309.04609, DOI: https://doi.org/10.1016/j.cam.2022.114871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04609.Semipermeability

/-!
# Clarke Nonsmooth Integral Functionals for Semipermeability Models (Section 5)

Continuation of `Papers.arxiv_2309_04609.Semipermeability` formalizing the Clarke nonsmooth
integral functionals used in Section 5 of *A Class of
Elliptic Quasi--Variational--Hemivariational Inequalities with Applications*
(`main.tex`, `arXiv:2309.04609v1`):

1. **Local Lipschitz continuity (`locallyLipschitz_clarkeIntegralFunctional`)**:
   proves `w ↦ ∫_Γ h(x, w(x)) dμ` is locally Lipschitz on `L²(μ)` under `(\ref{functionj})` /
   `(\ref{functionj2})`.
2. **Clarke directional derivative integral bound
(`clarkeDirDeriv_clarkeIntegralFunctional_le`)**: proves `j⁰(w; z) ≤ ∫_Γ h⁰(x, w(x); z(x)) dμ`
via Lebourg's mean-value theorem
   and Fatou's lemma.
3. **Subgradient growth bound (`norm_le_of_mem_clarkeSubdiff_clarkeIntegralFunctional`)**:
proves `‖ζ‖ ≤ c₀ √(2 μ(Γ)) + (c₁ √2) ‖w‖` for all `ζ ∈ ∂j(w)`.

`Theorem 3`, `Example` (lines 1672–1688), and `Theorem 4` are formalized in
`Papers.arxiv_2309_04609.SemipermeabilityApplications`.

## Main declarations

* `Papers.arxiv_2309_04609.clarkeIntegralFunctional`,
  `Papers.arxiv_2309_04609.locallyLipschitz_clarkeIntegralFunctional`,
  `Papers.arxiv_2309_04609.clarkeDirDeriv_clarkeIntegralFunctional_le`,
  `Papers.arxiv_2309_04609.norm_le_of_mem_clarkeSubdiff_clarkeIntegralFunctional`.

## Source correspondence

* `main.tex` (`arXiv:2309.04609v1`), Section 5 (`(\ref{functionj})`,
  `(\ref{functionj2})`, lines 1469–1494, 1568–1603,
  1728–1753).

## Formalization Notes

* None in this module; see `README.md#formalization-notes` for the three errata recorded for
  `arXiv:2309.04609v1`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2309_04609

section IntegralFunctionals

/-- Nonconvex Clarke integral functional `j(w) = ∫_Γ h(x, w(x)) dμ` (`\label{semij1}`, line 1569,
and line 1805). -/
def clarkeIntegralFunctional {α : Type*} [MeasurableSpace α] (μ : Measure α) (Γ : Set α)
    (h : α → ℝ → ℝ) (w : Lp ℝ 2 μ) : ℝ :=
  ∫ x, h x (w x) ∂(μ.restrict Γ)

private lemma abs_sub_le_of_clarkeSubdiff_growth {h : ℝ → ℝ} (hh_lip : LocallyLipschitz h)
    {c₀ c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hh_growth : ∀ (r : ℝ) (ζ : StrongDual ℝ ℝ),
      ζ ∈ TauCeti.clarkeSubdiff h r → ‖ζ‖ ≤ c₀ + c₁ * |r|) (r₁ r₂ : ℝ) :
    |h r₂ - h r₁| ≤ (c₀ + c₁ * (|r₁| + |r₂|)) * |r₂ - r₁| := by
  by_cases hr : r₁ = r₂
  · simp [hr]
  · obtain ⟨τ, hτ, ζ, hζ, heq⟩ :=
      TauCeti.lebourg_mvt isOpen_univ hh_lip.locallyLipschitzOn (subset_univ _) hr
    have hmid : |r₁ + τ • (r₂ - r₁)| ≤ |r₁| + |r₂| := by
      rw [smul_eq_mul]
      have h1 : r₁ + τ * (r₂ - r₁) = (1 - τ) * r₁ + τ * r₂ := by ring
      rw [h1]
      calc |(1 - τ) * r₁ + τ * r₂| ≤ |(1 - τ) * r₁| + |τ * r₂| := abs_add_le _ _
        _ = (1 - τ) * |r₁| + τ * |r₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hτ.2]), abs_of_nonneg hτ.1.le]
        _ ≤ 1 * |r₁| + 1 * |r₂| := by
            have hnn1 : 0 ≤ |r₁| := abs_nonneg _
            have hnn2 : 0 ≤ |r₂| := abs_nonneg _
            nlinarith [hτ.1, hτ.2]
        _ = |r₁| + |r₂| := by ring
    have hζ_norm : ‖ζ‖ ≤ c₀ + c₁ * (|r₁| + |r₂|) :=
      (hh_growth _ ζ hζ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmid hc₁))
    calc |h r₂ - h r₁| = |ζ (r₂ - r₁)| := by rw [heq]
      _ ≤ ‖ζ‖ * ‖r₂ - r₁‖ := ζ.le_opNorm _
      _ ≤ (c₀ + c₁ * (|r₁| + |r₂|)) * |r₂ - r₁| := by
          rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hζ_norm (abs_nonneg _)

/-- Local Lipschitz continuity of `j(w) = ∫_Γ h(x, w(x)) dμ` on `L²(μ)` (`line 1577`). -/
theorem locallyLipschitz_clarkeIntegralFunctional {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (Γ : Set α) {h : α → ℝ → ℝ}
    (hh_meas : ∀ r : ℝ, Measurable (fun x ↦ h x r))
    (hh_lip : ∀ᵐ x ∂(μ.restrict Γ), LocallyLipschitz (h x))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hh_growth : ∀ᵐ x ∂(μ.restrict Γ), ∀ (r : ℝ) (ζ : StrongDual ℝ ℝ),
      ζ ∈ TauCeti.clarkeSubdiff (h x) r → ‖ζ‖ ≤ c₀ + c₁ * |r|)
    {e_bar : α → ℝ} (he_mem : MemLp e_bar 2 μ)
    (he_int : Integrable (fun x ↦ h x (e_bar x)) (μ.restrict Γ)) :
    LocallyLipschitz (clarkeIntegralFunctional μ Γ h) := by
  let ν := μ.restrict Γ
  have hh_cont : ∀ᵐ x ∂ν, Continuous (h x) := hh_lip.mono fun _ hx ↦ hx.continuous
  have hint_all : ∀ w : Lp ℝ 2 μ, Integrable (fun x ↦ h x (w x)) ν := fun w ↦ by
    have hdom : Integrable (fun x ↦ |h x (e_bar x)| +
        (c₀ + c₁ * (|e_bar x| + |w x|)) * |w x - e_bar x|) ν := by
      have hm1 : MemLp (fun x ↦ c₀ + c₁ * (|e_bar x| + |w x|)) 2 ν :=
        (memLp_const c₀).add
          (((he_mem.restrict Γ).norm.add (Lp.memLp w |>.restrict Γ).norm).const_mul c₁)
      have hm2 : MemLp (fun x ↦ |w x - e_bar x|) 2 ν :=
        ((Lp.memLp w |>.restrict Γ).sub (he_mem.restrict Γ)).norm
      exact he_int.norm.add (hm1.integrable_mul hm2)
    refine hdom.mono'
      (aestronglyMeasurable_caratheodory hh_meas hh_cont
        ((Lp.memLp w).restrict Γ).aestronglyMeasurable) ?_
    filter_upwards [hh_lip, hh_growth] with x hxl hxg
    rw [Real.norm_eq_abs]
    have hsub := abs_sub_le_of_clarkeSubdiff_growth hxl hc₁ hxg (e_bar x) (w x)
    linarith [abs_sub_abs_le_abs_sub (h x (w x)) (h x (e_bar x))]
  intro w₀
  let L : ℝ≥0 := ⟨c₀ * Real.sqrt (ν.real Set.univ) + c₁ * (2 * ‖w₀‖ + 2), by positivity⟩
  refine ⟨L, Metric.ball w₀ 1, Metric.ball_mem_nhds w₀ zero_lt_one, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg L), ENNReal.ofReal_le_ofReal_iff (by positivity),
    Real.dist_eq, dist_eq_norm]
  have hw₁_norm : ‖w₁‖ ≤ ‖w₀‖ + 1 := by
    have h1 := norm_sub_norm_le w₁ w₀
    rw [Metric.mem_ball, dist_eq_norm] at hw₁
    linarith
  have hw₂_norm : ‖w₂‖ ≤ ‖w₀‖ + 1 := by
    have h1 := norm_sub_norm_le w₂ w₀
    rw [Metric.mem_ball, dist_eq_norm] at hw₂
    linarith
  have hm_w₁ : MemLp (fun x ↦ |w₁ x|) 2 ν := (Lp.memLp w₁ |>.restrict Γ).norm
  have hm_w₂ : MemLp (fun x ↦ |w₂ x|) 2 ν := (Lp.memLp w₂ |>.restrict Γ).norm
  have hm_diff : MemLp (fun x ↦ |w₂ x - w₁ x|) 2 ν :=
    ((Lp.memLp w₂ |>.restrict Γ).sub (Lp.memLp w₁ |>.restrict Γ)).norm
  have hm_fac : MemLp (fun x ↦ c₀ + c₁ * (|w₁ x| + |w₂ x|)) 2 ν :=
    (memLp_const c₀).add ((hm_w₁.add hm_w₂).const_mul c₁)
  have hnorm_w₁ : ‖hm_w₁.toLp (fun x ↦ |w₁ x|)‖ ≤ ‖w₁‖ := by
    refine sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have h1 : ∫ x, ⟪hm_w₁.toLp (fun y ↦ |w₁ y|) x,
        hm_w₁.toLp (fun y ↦ |w₁ y|) x⟫_ℝ ∂ν = ∫ x, w₁ x ^ 2 ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hm_w₁.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
    have h2 : ∫ x, ⟪w₁ x, w₁ x⟫_ℝ ∂μ = ∫ x, w₁ x ^ 2 ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
    rw [h1, h2]
    exact setIntegral_le_integral
      (Lp.memLp w₁).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hnorm_w₂ : ‖hm_w₂.toLp (fun x ↦ |w₂ x|)‖ ≤ ‖w₂‖ := by
    refine sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have h1 : ∫ x, ⟪hm_w₂.toLp (fun y ↦ |w₂ y|) x,
        hm_w₂.toLp (fun y ↦ |w₂ y|) x⟫_ℝ ∂ν = ∫ x, w₂ x ^ 2 ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hm_w₂.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
    have h2 : ∫ x, ⟪w₂ x, w₂ x⟫_ℝ ∂μ = ∫ x, w₂ x ^ 2 ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
    rw [h1, h2]
    exact setIntegral_le_integral
      (Lp.memLp w₂).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hnorm_diff : ‖hm_diff.toLp (fun x ↦ |w₂ x - w₁ x|)‖ ≤ ‖w₂ - w₁‖ := by
    refine sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have h1 : ∫ x, ⟪hm_diff.toLp (fun y ↦ |w₂ y - w₁ y|) x,
        hm_diff.toLp (fun y ↦ |w₂ y - w₁ y|) x⟫_ℝ ∂ν = ∫ x, (w₂ x - w₁ x) ^ 2 ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hm_diff.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
    have h2 : ∫ x, ⟪(w₂ - w₁) x, (w₂ - w₁) x⟫_ℝ ∂μ = ∫ x, (w₂ x - w₁ x) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub w₂ w₁] with x hx
      rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
    rw [h1, h2]
    exact setIntegral_le_integral
      ((Lp.memLp w₂).sub (Lp.memLp w₁)).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hnorm_fac : ‖hm_fac.toLp (fun x ↦ c₀ + c₁ * (|w₁ x| + |w₂ x|))‖ ≤ L := by
    have heq_lp : hm_fac.toLp (fun x ↦ c₀ + c₁ * (|w₁ x| + |w₂ x|)) =
        (memLp_const c₀).toLp (fun _ ↦ c₀) +
          c₁ • (hm_w₁.toLp (fun x ↦ |w₁ x|) + hm_w₂.toLp (fun x ↦ |w₂ x|)) := by
      ext
      filter_upwards [hm_fac.coeFn_toLp, (memLp_const c₀).coeFn_toLp,
        Lp.coeFn_add ((memLp_const c₀).toLp (fun _ ↦ c₀))
          (c₁ • (hm_w₁.toLp (fun x ↦ |w₁ x|) + hm_w₂.toLp (fun x ↦ |w₂ x|))),
        Lp.coeFn_smul c₁ (hm_w₁.toLp (fun x ↦ |w₁ x|) + hm_w₂.toLp (fun x ↦ |w₂ x|)),
        Lp.coeFn_add (hm_w₁.toLp (fun x ↦ |w₁ x|)) (hm_w₂.toLp (fun x ↦ |w₂ x|)),
        hm_w₁.coeFn_toLp, hm_w₂.coeFn_toLp] with y hy1 hy2 hy3 hy4 hy5 hy6 hy7
      rw [hy1, hy3, Pi.add_apply, hy2, hy4, Pi.smul_apply, smul_eq_mul, hy5, Pi.add_apply, hy6, hy7]
    rw [heq_lp]
    calc ‖(memLp_const c₀).toLp (fun _ ↦ c₀) +
            c₁ • (hm_w₁.toLp (fun x ↦ |w₁ x|) + hm_w₂.toLp (fun x ↦ |w₂ x|))‖
        ≤ ‖(memLp_const c₀).toLp (fun _ ↦ c₀)‖ +
            ‖c₁ • (hm_w₁.toLp (fun x ↦ |w₁ x|) + hm_w₂.toLp (fun x ↦ |w₂ x|))‖ := norm_add_le _ _
      _ ≤ c₀ * Real.sqrt (ν.real Set.univ) + c₁ * (‖w₁‖ + ‖w₂‖) := by
          rw [norm_toLp_const_L2, abs_of_nonneg hc₀, norm_smul, Real.norm_of_nonneg hc₁]
          have htri : ‖hm_w₁.toLp (fun x ↦ |w₁ x|) + hm_w₂.toLp (fun x ↦ |w₂ x|)‖ ≤ ‖w₁‖ + ‖w₂‖ :=
            (norm_add_le _ _).trans (add_le_add hnorm_w₁ hnorm_w₂)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htri hc₁)
      _ ≤ L := by
          change _ ≤ c₀ * Real.sqrt (ν.real Set.univ) + c₁ * (2 * ‖w₀‖ + 2)
          nlinarith
  dsimp only [clarkeIntegralFunctional]
  rw [abs_sub_comm, ← integral_sub (hint_all w₂) (hint_all w₁)]
  calc |∫ x, (h x (w₂ x) - h x (w₁ x)) ∂ν|
      ≤ ∫ x, ‖h x (w₂ x) - h x (w₁ x)‖ ∂ν := by
        simpa only [Real.norm_eq_abs] using abs_integral_le_integral_abs
    _ ≤ ∫ x, (c₀ + c₁ * (|w₁ x| + |w₂ x|)) * |w₂ x - w₁ x| ∂ν := by
        refine integral_mono_ae
          ((hint_all w₂).sub (hint_all w₁)).norm (hm_fac.integrable_mul hm_diff) ?_
        filter_upwards [hh_lip, hh_growth] with x hxl hxg
        rw [Real.norm_eq_abs]
        exact abs_sub_le_of_clarkeSubdiff_growth hxl hc₁ hxg (w₁ x) (w₂ x)
    _ ≤ |∫ x, (c₀ + c₁ * (|w₁ x| + |w₂ x|)) * |w₂ x - w₁ x| ∂ν| := le_abs_self _
    _ ≤ ‖hm_fac.toLp (fun x ↦ c₀ + c₁ * (|w₁ x| + |w₂ x|))‖ *
          ‖hm_diff.toLp (fun x ↦ |w₂ x - w₁ x|)‖ := abs_integral_mul_le_L2 hm_fac hm_diff
    _ ≤ L * ‖w₂ - w₁‖ := mul_le_mul hnorm_fac hnorm_diff (norm_nonneg _) (NNReal.coe_nonneg L)
    _ = L * ‖w₁ - w₂‖ := by rw [norm_sub_rev]

/-- Pointwise growth bound for the Clarke directional derivative from subgradient growth. -/
lemma abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth {f : ℝ → ℝ}
    (hf_lip : LocallyLipschitz f) {c₀ c₁ : ℝ}
    (hf_growth : ∀ (r : ℝ) (ζ : StrongDual ℝ ℝ),
      ζ ∈ TauCeti.clarkeSubdiff f r → ‖ζ‖ ≤ c₀ + c₁ * |r|) (r s : ℝ) :
    |TauCeti.clarkeDirDeriv f r s| ≤ (c₀ + c₁ * |r|) * |s| := by
  obtain ⟨ζ, hζ, hζs⟩ := TauCeti.exists_mem_clarkeSubdiff_apply_eq
    isOpen_univ hf_lip.locallyLipschitzOn (mem_univ r) s
  rw [← hζs]
  calc |ζ s| ≤ ‖ζ‖ * ‖s‖ := ζ.le_opNorm s
    _ ≤ (c₀ + c₁ * |r|) * |s| := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hf_growth r ζ hζ) (abs_nonneg s)

private lemma clarkeDirDeriv_real_eq_iInf_iSup_rat {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f)
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hf_growth : ∀ (r : ℝ) (ζ : StrongDual ℝ ℝ),
      ζ ∈ TauCeti.clarkeSubdiff f r → ‖ζ‖ ≤ c₀ + c₁ * |r|) (r s : ℝ) :
    TauCeti.clarkeDirDeriv f r s =
      ⨅ (n : ℕ), ⨆ (q : ℚ × ℚ),
        if |(q.1 : ℝ) - r| < 1 / ((n : ℝ) + 1) ∧ 0 < (q.2 : ℝ) ∧
            (q.2 : ℝ) < 1 / ((n : ℝ) + 1)
        then (f ((q.1 : ℝ) + (q.2 : ℝ) * s) - f q.1) / q.2
        else -((c₀ + c₁ * (2 * |r| + 2 + |s|)) * |s|) := by
  let B : ℝ := (c₀ + c₁ * (2 * |r| + 2 + |s|)) * |s|
  have hB_nn : 0 ≤ B := by positivity
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_le1 : ∀ n : ℕ, δ n ≤ 1 := fun n ↦ by
    dsimp [δ]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let P : ℕ → ℚ × ℚ → Prop := fun n q ↦ |(q.1 : ℝ) - r| < δ n ∧ 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < δ n
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (f (p.1 + p.2 * s) - f p.1) / p.2
  let g : ℕ → ℚ × ℚ → ℝ := fun n q ↦ if P n q then ψ (q.1, q.2) else -B
  have hbox_bound : ∀ {y t : ℝ}, |y - r| < 1 → 0 < t → t < 1 → -B ≤ ψ (y, t) ∧ ψ (y, t) ≤ B := by
    intro y t hy ht0 ht1
    have hy_le : |y| ≤ |r| + 1 := by
      have h1 : |y| - |r| ≤ |y - r| := abs_sub_abs_le_abs_sub y r
      linarith
    have hsum_le : |y + t * s| ≤ |r| + 1 + |s| := by
      calc |y + t * s| ≤ |y| + |t * s| := abs_add_le _ _
        _ = |y| + t * |s| := by rw [abs_mul, abs_of_pos ht0]
        _ ≤ (|r| + 1) + 1 * |s| :=
            add_le_add hy_le (mul_le_mul_of_nonneg_right ht1.le (abs_nonneg _))
        _ = |r| + 1 + |s| := by ring
    have hfac_le : c₀ + c₁ * (|y| + |y + t * s|) ≤ c₀ + c₁ * (2 * |r| + 2 + |s|) := by
      have hsum2 : |y| + |y + t * s| ≤ 2 * |r| + 2 + |s| := by linarith
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum2 hc₁)
    have habs_ψ : |ψ (y, t)| ≤ B := by
      dsimp only [ψ]
      rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      have hsub := abs_sub_le_of_clarkeSubdiff_growth hf_lip hc₁ hf_growth y (y + t * s)
      have hdiff : |y + t * s - y| = t * |s| := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos ht0]
      rw [hdiff] at hsub
      calc |f (y + t * s) - f y|
          ≤ (c₀ + c₁ * (|y| + |y + t * s|)) * (t * |s|) := hsub
        _ ≤ (c₀ + c₁ * (2 * |r| + 2 + |s|)) * (t * |s|) :=
            mul_le_mul_of_nonneg_right hfac_le (by positivity)
        _ = B * t := by dsimp [B]; ring
    exact abs_le.1 habs_ψ
  have hg_bounds : ∀ (n : ℕ) (q : ℚ × ℚ), -B ≤ g n q ∧ g n q ≤ B := by
    intro n q; dsimp only [g]; split_ifs with hq
    · exact hbox_bound (hq.1.trans_le (hδ_le1 n)) hq.2.1 (hq.2.2.trans_le (hδ_le1 n))
    · exact ⟨le_rfl, by linarith⟩
  let U : ℕ → ℝ := fun n ↦ ⨆ q : ℚ × ℚ, g n q
  have hU_bdd_above : ∀ n : ℕ, BddAbove (Set.range (g n)) := fun n ↦
    ⟨B, by rintro _ ⟨q, rfl⟩; exact (hg_bounds n q).2⟩
  have hU_ge : ∀ n : ℕ, -B ≤ U n := fun n ↦
    (hg_bounds n (0, 1)).1.trans (le_ciSup (hU_bdd_above n) (0, 1))
  have hU_bdd_below : BddBelow (Set.range U) := ⟨-B, by rintro _ ⟨n, rfl⟩; exact hU_ge n⟩
  change TauCeti.clarkeDirDeriv f r s = ⨅ n : ℕ, U n
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun n ↦ ?_
    rw [TauCeti.clarkeDirDeriv_eq_sInf]
    have hne : (𝓝 r ×ˢ 𝓝[>] (0 : ℝ)).NeBot := Filter.prod_neBot.2 ⟨inferInstance, inferInstance⟩
    refine csInf_le ⟨-B, fun a ha ↦ ?_⟩ ?_
    · obtain ⟨p, hpa, hp1, hp2_pos, hp2_lt⟩ := (ha.and (prod_mem_prod
        (Metric.ball_mem_nhds r (hδ_pos 0)) (Ioo_mem_nhdsGT (hδ_pos 0)))).exists
      rw [Metric.mem_ball, Real.dist_eq] at hp1
      have hlo := (hbox_bound (hp1.trans_le (hδ_le1 0)) hp2_pos (hp2_lt.trans_le (hδ_le1 0))).1
      have hpa' : ψ p ≤ a := by simpa only [ψ, smul_eq_mul] using hpa
      exact hlo.trans hpa'
    · filter_upwards [prod_mem_prod (Metric.ball_mem_nhds r (hδ_pos n))
        (Ioo_mem_nhdsGT (hδ_pos n))] with p ⟨hp1, hp2_pos, hp2_lt⟩
      have hp1' : |p.1 - r| < δ n := by simpa [Metric.mem_ball, Real.dist_eq] using hp1
      change ψ (p.1, p.2) ≤ U n
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hψ_cont : ContinuousAt ψ p :=
        (((hf_lip.continuous.comp (continuous_fst.add (continuous_snd.mul continuous_const))).sub
          (hf_lip.continuous.comp continuous_fst)).continuousAt.div continuousAt_snd
          (ne_of_gt hp2_pos))
      let W : Set (ℝ × ℝ) :=
        (Metric.ball r (δ n) ×ˢ Set.Ioo 0 (δ n)) ∩ ψ ⁻¹' Metric.ball (ψ p) ε
      have hW_nhds : W ∈ 𝓝 p := Filter.inter_mem
        ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hp1, hp2_pos, hp2_lt⟩)
        (hψ_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
      obtain ⟨q, hq_int⟩ := (Rat.denseRange_cast.prodMap Rat.denseRange_cast).exists_mem_open
        isOpen_interior ⟨p, mem_interior_iff_mem_nhds.2 hW_nhds⟩
      have hqW := interior_subset hq_int
      have hPq : P n q := by
        refine ⟨?_, hqW.1.2.1, hqW.1.2.2⟩
        simpa [Metric.mem_ball, Real.dist_eq] using hqW.1.1
      have hdist : dist (ψ (q.1, q.2)) (ψ p) < ε := hqW.2
      rw [Real.dist_eq, abs_lt] at hdist
      have hle_U : g n q ≤ U n := le_ciSup (hU_bdd_above n) q
      have hg_eq : g n q = ψ (q.1, q.2) := by simp [g, hPq]
      linarith
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hev := Filter.eventually_lt_of_limsup_lt
      (by simpa only [TauCeti.clarkeDirDeriv_def] using hb)
      (TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ hf_lip.locallyLipschitzOn
        (mem_univ r) s)
    rw [Filter.eventually_prod_iff] at hev
    rcases hev with ⟨P₁, hP₁, P₂, hP₂, hPQ⟩
    obtain ⟨δ₁, hδ₁, hP₁_sub⟩ := Metric.mem_nhds_iff.1 hP₁
    obtain ⟨δ₂, hδ₂, hP₂_sub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1 hP₂
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ₁ hδ₂)
    have hδn_lt : δ n < min δ₁ δ₂ := by simpa [δ, Nat.cast_add, Nat.cast_one] using hn
    let t₀ : ℝ := min (1 / 2) (min δ₁ δ₂ / 2)
    have ht₀_pos : 0 < t₀ := by positivity
    have ht₀_lt1 : t₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht₀_lt2 : t₀ < δ₂ :=
      (min_le_right _ _).trans_lt
        ((div_le_div_of_nonneg_right (min_le_right δ₁ δ₂) zero_le_two).trans_lt (half_lt_self hδ₂))
    have hB_le_b : -B ≤ b := by
      have hlo := (hbox_bound (by simp : |r - r| < 1) ht₀_pos ht₀_lt1).1
      have hlt : ψ (r, t₀) < b := by
        simpa only [ψ, smul_eq_mul] using
          hPQ (hP₁_sub (Metric.mem_ball_self hδ₁)) (hP₂_sub ⟨ht₀_pos, ht₀_lt2⟩)
      exact hlo.trans hlt.le
    refine (ciInf_le hU_bdd_below n).trans (ciSup_le fun q ↦ ?_)
    dsimp only [g]; split_ifs with hq
    · have hq1 : (q.1 : ℝ) ∈ Metric.ball r δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hq.1.trans (hδn_lt.trans_le (min_le_left _ _))
      have hq2 : (q.2 : ℝ) ∈ Set.Ioo 0 δ₂ :=
        ⟨hq.2.1, hq.2.2.trans (hδn_lt.trans_le (min_le_right _ _))⟩
      have hlt : ψ (q.1, q.2) < b := by
        simpa only [ψ, smul_eq_mul] using hPQ (hP₁_sub hq1) (hP₂_sub hq2)
      exact hlt.le
    · exact hB_le_b

/-- Integrability of `x ↦ h⁰(x, w(x); z(x))` on `Γ` for `w, z ∈ L²(μ)`. -/
lemma integrable_clarkeDirDeriv_comp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (Γ : Set α) {h : α → ℝ → ℝ}
    (hh_meas : ∀ r : ℝ, Measurable (fun x ↦ h x r))
    (hh_lip : ∀ᵐ x ∂(μ.restrict Γ), LocallyLipschitz (h x))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hh_growth : ∀ᵐ x ∂(μ.restrict Γ), ∀ (r : ℝ) (ζ : StrongDual ℝ ℝ),
      ζ ∈ TauCeti.clarkeSubdiff (h x) r → ‖ζ‖ ≤ c₀ + c₁ * |r|)
    (w z : Lp ℝ 2 μ) :
    Integrable (fun x ↦ TauCeti.clarkeDirDeriv (h x) (w x) (z x)) (μ.restrict Γ) := by
  let ν := μ.restrict Γ
  have hh_cont : ∀ᵐ x ∂ν, Continuous (h x) := hh_lip.mono fun _ hx ↦ hx.continuous
  let w₀ : α → ℝ := (Lp.aestronglyMeasurable w).mk w
  let z₀ : α → ℝ := (Lp.aestronglyMeasurable z).mk z
  have hw₀_meas : Measurable w₀ := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable
  have hz₀_meas : Measurable z₀ := (Lp.aestronglyMeasurable z).stronglyMeasurable_mk.measurable
  let approx : α → ℝ := fun x ↦
    ⨅ (n : ℕ), ⨆ (q : ℚ × ℚ),
      if |(q.1 : ℝ) - w₀ x| < 1 / ((n : ℝ) + 1) ∧ 0 < (q.2 : ℝ) ∧
          (q.2 : ℝ) < 1 / ((n : ℝ) + 1)
      then (h x ((q.1 : ℝ) + (q.2 : ℝ) * z₀ x) - h x q.1) / q.2
      else -((c₀ + c₁ * (2 * |w₀ x| + 2 + |z₀ x|)) * |z₀ x|)
  have happrox_aem : AEStronglyMeasurable approx ν := by
    classical
    refine (AEMeasurable.iInf fun n ↦ AEMeasurable.iSup fun q ↦ ?_).aestronglyMeasurable
    have harg : AEStronglyMeasurable (fun x ↦ (q.1 : ℝ) + (q.2 : ℝ) * z₀ x) ν :=
      (measurable_const.add (measurable_const.mul hz₀_meas)).aestronglyMeasurable
    have hnum : AEMeasurable (fun x ↦ (h x ((q.1 : ℝ) + (q.2 : ℝ) * z₀ x) - h x q.1) / q.2) ν :=
      ((aestronglyMeasurable_caratheodory hh_meas hh_cont harg).sub
        (hh_meas q.1).aestronglyMeasurable).aemeasurable.div_const (q.2 : ℝ)
    have hden : Measurable (fun x ↦ -((c₀ + c₁ * (2 * |w₀ x| + 2 + |z₀ x|)) * |z₀ x|)) :=
      ((measurable_const.add (measurable_const.mul
        ((measurable_const.mul hw₀_meas.norm).add measurable_const |>.add hz₀_meas.norm))).mul
        hz₀_meas.norm).neg
    have hS : MeasurableSet {x : α | |(q.1 : ℝ) - w₀ x| < 1 / ((n : ℝ) + 1) ∧
        0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1 / ((n : ℝ) + 1)} :=
      (measurableSet_lt (measurable_const.sub hw₀_meas).norm measurable_const).inter
        (MeasurableSet.const _)
    exact (@Measurable.ite _ _ _ _ _ _ _ (Classical.decPred _) hS
      hnum.measurable_mk hden).aemeasurable.congr
      (hnum.ae_eq_mk.symm.mono fun x hx ↦ by
        dsimp only
        split_ifs
        · exact hx
        · rfl)
  have hdir_meas : AEStronglyMeasurable
      (fun x ↦ TauCeti.clarkeDirDeriv (h x) (w x) (z x)) ν := by
    refine happrox_aem.congr ?_
    filter_upwards [hh_lip, hh_growth, ae_restrict_of_ae (Lp.aestronglyMeasurable w).ae_eq_mk,
      ae_restrict_of_ae (Lp.aestronglyMeasurable z).ae_eq_mk] with x hxl hxg hwx hzx
    dsimp only [approx]
    rw [hwx, hzx]
    exact (clarkeDirDeriv_real_eq_iInf_iSup_rat hxl hc₀ hc₁ hxg (w₀ x) (z₀ x)).symm
  have hdom : Integrable (fun x ↦ (c₀ + c₁ * |w x|) * |z x|) ν := by
    have hm1 : MemLp (fun x ↦ c₀ + c₁ * |w x|) 2 ν :=
      (memLp_const c₀).add ((Lp.memLp w |>.restrict Γ).norm.const_mul c₁)
    exact hm1.integrable_mul (Lp.memLp z |>.restrict Γ).norm
  refine hdom.mono' hdir_meas ?_
  filter_upwards [hh_lip, hh_growth] with x hxl hxg
  rw [Real.norm_eq_abs]
  exact abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hxl hxg (w x) (z x)

/-- Integral upper bound for the Clarke directional derivative (`\label{*}`, line 1581):
`j⁰(w; z) ≤ ∫_Γ h⁰(x, w(x); z(x)) dμ`. -/
theorem clarkeDirDeriv_clarkeIntegralFunctional_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (Γ : Set α) {h : α → ℝ → ℝ}
    (hh_meas : ∀ r : ℝ, Measurable (fun x ↦ h x r))
    (hh_lip : ∀ᵐ x ∂(μ.restrict Γ), LocallyLipschitz (h x))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hh_growth : ∀ᵐ x ∂(μ.restrict Γ), ∀ (r : ℝ) (ζ : StrongDual ℝ ℝ),
      ζ ∈ TauCeti.clarkeSubdiff (h x) r → ‖ζ‖ ≤ c₀ + c₁ * |r|)
    {e_bar : α → ℝ} (he_mem : MemLp e_bar 2 μ)
    (he_int : Integrable (fun x ↦ h x (e_bar x)) (μ.restrict Γ))
    (w z : Lp ℝ 2 μ) :
    TauCeti.clarkeDirDeriv (clarkeIntegralFunctional μ Γ h) w z ≤
      ∫ x, TauCeti.clarkeDirDeriv (h x) (w x) (z x) ∂(μ.restrict Γ) := by
  let ν := μ.restrict Γ
  let J := clarkeIntegralFunctional μ Γ h
  have hh_cont : ∀ᵐ x ∂ν, Continuous (h x) := hh_lip.mono fun _ hx ↦ hx.continuous
  have hint_all : ∀ u : Lp ℝ 2 μ, Integrable (fun x ↦ h x (u x)) ν := fun u ↦ by
    have hdom : Integrable (fun x ↦ |h x (e_bar x)| +
        (c₀ + c₁ * (|e_bar x| + |u x|)) * |u x - e_bar x|) ν := by
      have hm1 : MemLp (fun x ↦ c₀ + c₁ * (|e_bar x| + |u x|)) 2 ν :=
        (memLp_const c₀).add
          (((he_mem.restrict Γ).norm.add (Lp.memLp u |>.restrict Γ).norm).const_mul c₁)
      have hm2 : MemLp (fun x ↦ |u x - e_bar x|) 2 ν :=
        ((Lp.memLp u |>.restrict Γ).sub (he_mem.restrict Γ)).norm
      exact he_int.norm.add (hm1.integrable_mul hm2)
    refine hdom.mono'
      (aestronglyMeasurable_caratheodory hh_meas hh_cont
        ((Lp.memLp u).restrict Γ).aestronglyMeasurable) ?_
    filter_upwards [hh_lip, hh_growth] with x hxl hxg
    rw [Real.norm_eq_abs]
    have hsub := abs_sub_le_of_clarkeSubdiff_growth hxl hc₁ hxg (e_bar x) (u x)
    linarith [abs_sub_abs_le_abs_sub (h x (u x)) (h x (e_bar x))]
  have hJ_lip : LocallyLipschitz J :=
    locallyLipschitz_clarkeIntegralFunctional μ Γ hh_meas hh_lip hc₀ hc₁ hh_growth he_mem he_int
  have hb_up : IsBoundedUnder (· ≤ ·) (𝓝 w ×ˢ 𝓝[>] (0 : ℝ))
      (fun p : Lp ℝ 2 μ × ℝ ↦ (J (p.1 + p.2 • z) - J p.1) / p.2) :=
    TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ hJ_lip.locallyLipschitzOn (mem_univ w) z
  obtain ⟨b_lo, hb_lo⟩ := TauCeti.isBoundedUnder_ge_clarkeDirDeriv
    isOpen_univ hJ_lip.locallyLipschitzOn (mem_univ w) z
  have hc_up : IsCoboundedUnder (· ≤ ·) (𝓝 w ×ˢ 𝓝[>] (0 : ℝ))
      (fun p : Lp ℝ 2 μ × ℝ ↦ (J (p.1 + p.2 • z) - J p.1) / p.2) :=
    ⟨b_lo, fun a ha ↦ (hb_lo.and ha).exists.elim fun _ hx ↦ hx.1.trans hx.2⟩
  have hne : (𝓝 w ×ˢ 𝓝[>] (0 : ℝ)).NeBot := Filter.prod_neBot.2 ⟨inferInstance, inferInstance⟩
  obtain ⟨p, hq_lim, hp_lim⟩ := exists_seq_tendsto_limsup hc_up hb_up
  have hy_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 w) := tendsto_fst.comp hp_lim
  have ht_lim_within : Tendsto (fun n ↦ (p n).2) atTop (𝓝[>] (0 : ℝ)) := tendsto_snd.comp hp_lim
  have ht_pos : ∀ᶠ n in atTop, 0 < (p n).2 := (tendsto_nhdsWithin_iff.1 ht_lim_within).2
  have ht_le1 : ∀ᶠ n in atTop, (p n).2 ≤ 1 :=
    (ht_lim_within.mono_right nhdsWithin_le_nhds).eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ht_pos.and ht_le1)
  let y' : ℕ → Lp ℝ 2 μ := fun n ↦ (p (n + N₀)).1
  let t' : ℕ → ℝ := fun n ↦ (p (n + N₀)).2
  have ht'_pos : ∀ n, 0 < t' n := fun n ↦ (hN₀ (n + N₀) (Nat.le_add_left _ _)).1
  have ht'_le1 : ∀ n, t' n ≤ 1 := fun n ↦ (hN₀ (n + N₀) (Nat.le_add_left _ _)).2
  obtain ⟨ι, SLp, hι_mono, hι_ae⟩ := exists_subseq_ae_tendsto_and_dominated_L2
    (hy_lim.comp (tendsto_add_atTop_nat N₀))
  let y : ℕ → Lp ℝ 2 μ := fun k ↦ y' (ι k)
  let t : ℕ → ℝ := fun k ↦ t' (ι k)
  have ht_k_pos : ∀ k, 0 < t k := fun k ↦ ht'_pos (ι k)
  have ht_k_le1 : ∀ k, t k ≤ 1 := fun k ↦ ht'_le1 (ι k)
  have ht_k_lim : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    (ht_lim_within.comp (tendsto_add_atTop_nat N₀)).comp hι_mono.tendsto_atTop
  have hq_sub : Tendsto (fun k ↦ (J (y k + t k • z) - J (y k)) / t k) atTop
      (𝓝 (TauCeti.clarkeDirDeriv J w z)) := by
    rw [TauCeti.clarkeDirDeriv_def]
    exact (hq_lim.comp (tendsto_add_atTop_nat N₀)).comp hι_mono.tendsto_atTop
  let Q : ℕ → α → ℝ := fun k x ↦ (h x (y k x + t k * z x) - h x (y k x)) / t k
  let G : α → ℝ := fun x ↦ (c₀ + c₁ * (2 * SLp x + |z x|)) * |z x|
  have hG_int : Integrable G ν := by
    have hm1 : MemLp (fun x ↦ c₀ + c₁ * (2 * SLp x + |z x|)) 2 ν :=
      (memLp_const c₀).add
        (((Lp.memLp SLp |>.restrict Γ).const_mul 2
          |>.add (Lp.memLp z |>.restrict Γ).norm).const_mul c₁)
    exact hm1.integrable_mul (Lp.memLp z |>.restrict Γ).norm
  have hQ_int : ∀ k : ℕ, Integrable (Q k) ν := fun k ↦ by
    have hcongr : Q k =ᵐ[ν] fun x ↦ (h x ((y k + t k • z) x) - h x (y k x)) / t k := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (y k) (t k • z)),
        ae_restrict_of_ae (Lp.coeFn_smul (t k) z)] with x hx1 hx2
      dsimp only [Q]
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]
    exact (((hint_all (y k + t k • z)).sub (hint_all (y k))).div_const (t k)).congr hcongr.symm
  have hQ_eq_int : ∀ k : ℕ, ∫ x, Q k x ∂ν = (J (y k + t k • z) - J (y k)) / t k := fun k ↦ by
    have hcongr : Q k =ᵐ[ν] fun x ↦ (h x ((y k + t k • z) x) - h x (y k x)) / t k := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (y k) (t k • z)),
        ae_restrict_of_ae (Lp.coeFn_smul (t k) z)] with x hx1 hx2
      dsimp only [Q]
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]
    rw [integral_congr_ae hcongr, integral_div, integral_sub (hint_all _) (hint_all _)]
    rfl
  have hQ_bound_pt : ∀ (k : ℕ) {x : α}, LocallyLipschitz (h x) →
      (∀ (r : ℝ) (ζ : StrongDual ℝ ℝ),
        ζ ∈ TauCeti.clarkeSubdiff (h x) r → ‖ζ‖ ≤ c₀ + c₁ * |r|) →
      |y k x| ≤ SLp x → |Q k x| ≤ G x := by
    intro k x hxl hxg hx_le
    dsimp only [Q, G]
    have htk := ht_k_pos k
    have htk1 := ht_k_le1 k
    rw [abs_div, abs_of_pos htk, div_le_iff₀ htk]
    have hsub := abs_sub_le_of_clarkeSubdiff_growth hxl hc₁ hxg (y k x) (y k x + t k * z x)
    have hdiff_eq : |y k x + t k * z x - y k x| = t k * |z x| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos htk]
    rw [hdiff_eq] at hsub
    have hsum_le : |y k x| + |y k x + t k * z x| ≤ 2 * SLp x + |z x| := by
      have h2 : |y k x + t k * z x| ≤ SLp x + |z x| := by
        calc |y k x + t k * z x| ≤ |y k x| + |t k * z x| := abs_add_le _ _
          _ = |y k x| + t k * |z x| := by rw [abs_mul, abs_of_pos htk]
          _ ≤ SLp x + 1 * |z x| := add_le_add hx_le (mul_le_mul_of_nonneg_right htk1 (abs_nonneg _))
          _ = SLp x + |z x| := by ring
      linarith
    have hfac_le : c₀ + c₁ * (|y k x| + |y k x + t k * z x|) ≤ c₀ + c₁ * (2 * SLp x + |z x|) := by
      gcongr
    calc |h x (y k x + t k * z x) - h x (y k x)|
        ≤ (c₀ + c₁ * (|y k x| + |y k x + t k * z x|)) * (t k * |z x|) := hsub
      _ ≤ (c₀ + c₁ * (2 * SLp x + |z x|)) * (t k * |z x|) :=
          mul_le_mul_of_nonneg_right hfac_le (by positivity)
      _ = (c₀ + c₁ * (2 * SLp x + |z x|)) * |z x| * t k := by ring
  have hQ_bound : ∀ k : ℕ, ∀ᵐ x ∂ν, |Q k x| ≤ G x := fun k ↦ by
    filter_upwards [hh_lip, hh_growth, ae_restrict_of_ae hι_ae] with x hxl hxg ⟨hx_le, _⟩
    exact hQ_bound_pt k hxl hxg (hx_le k)
  have hQ_ls_le : ∀ᵐ x ∂ν,
      limsup (fun k ↦ Q k x) atTop ≤ TauCeti.clarkeDirDeriv (h x) (w x) (z x) := by
    filter_upwards [hh_lip, hh_growth, ae_restrict_of_ae hι_ae] with x hxl hxg ⟨hx_le, hx_lim⟩
    have hbdd_u : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ Q k x) :=
      ⟨G x, Filter.eventually_map.2
        (Eventually.of_forall fun k : ℕ ↦ (abs_le.1 (hQ_bound_pt k hxl hxg (hx_le k))).2)⟩
    have hcobdd_u : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ Q k x) := by
      refine ⟨-G x, fun a ha ↦ ?_⟩
      rw [Filter.eventually_map] at ha
      have hlo : ∀ᶠ k : ℕ in atTop, -G x ≤ Q k x := by
        filter_upwards with k
        exact (abs_le.1 (hQ_bound_pt k hxl hxg (hx_le k))).1
      obtain ⟨k, hk1, hk2⟩ := (ha.and hlo).exists
      exact hk2.trans hk1
    rw [limsup_le_iff hcobdd_u hbdd_u]
    intro b hb
    have hev_lt := Filter.eventually_lt_of_limsup_lt
      (by simpa only [TauCeti.clarkeDirDeriv_def] using hb)
      (TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ hxl.locallyLipschitzOn
        (mem_univ (w x)) (z x))
    have hpair_x : Tendsto (fun k ↦ (y k x, t k)) atTop (𝓝 (w x) ×ˢ 𝓝[>] (0 : ℝ)) :=
      hx_lim.prodMk ht_k_lim
    exact (hpair_x.eventually hev_lt).mono fun k hk ↦ by
      simpa only [Q, smul_eq_mul] using hk
  have hdir_int : Integrable (fun x ↦ TauCeti.clarkeDirDeriv (h x) (w x) (z x)) ν :=
    integrable_clarkeDirDeriv_comp μ Γ hh_meas hh_lip hc₀ hc₁ hh_growth w z
  let F : ℕ → α → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (G x - Q k x)
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) ν := fun k ↦
    (hG_int.sub (hQ_int k)).aemeasurable.ennreal_ofReal
  have hfatou : ∫⁻ x, liminf (fun k ↦ F k x) atTop ∂ν ≤ liminf (fun k ↦ ∫⁻ x, F k x ∂ν) atTop :=
    MeasureTheory.lintegral_liminf_le' hF_meas
  have hpoint : (fun x ↦ ENNReal.ofReal (G x - TauCeti.clarkeDirDeriv (h x) (w x) (z x))) ≤ᵐ[ν]
      fun x ↦ liminf (fun k ↦ F k x) atTop := by
    have hall_bd : ∀ᵐ x ∂ν, ∀ k : ℕ, |Q k x| ≤ G x := ae_all_iff.2 hQ_bound
    filter_upwards [hall_bd, hQ_ls_le] with x hxk hls
    have hbdd_neg : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ G x - Q k x) :=
      ⟨0, Filter.eventually_map.2
        (Eventually.of_forall fun k : ℕ ↦ by have := (abs_le.1 (hxk k)).2; linarith)⟩
    have hcobdd_neg : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ G x - Q k x) :=
      ⟨2 * G x, fun a ha ↦ by
        rw [Filter.eventually_map] at ha
        obtain ⟨k, hk1, hk2⟩ :=
          (ha.and (Eventually.of_forall fun k : ℕ ↦ (abs_le.1 (hxk k)).1)).exists
        linarith⟩
    have hliminf_ge : G x - TauCeti.clarkeDirDeriv (h x) (w x) (z x) ≤
        liminf (fun k ↦ G x - Q k x) atTop := by
      rw [le_liminf_iff hcobdd_neg hbdd_neg]
      intro a ha
      have hbdd_u : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ Q k x) :=
        ⟨G x, Filter.eventually_map.2 (Eventually.of_forall fun k : ℕ ↦ (abs_le.1 (hxk k)).2)⟩
      have hcobdd_u : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ Q k x) :=
        ⟨-G x, fun b hb ↦ by
          rw [Filter.eventually_map] at hb
          obtain ⟨k, hk1, hk2⟩ :=
            (hb.and (Eventually.of_forall fun k : ℕ ↦ (abs_le.1 (hxk k)).1)).exists
          exact hk2.trans hk1⟩
      have hlt_ls : limsup (fun k ↦ Q k x) atTop < G x - a := hls.trans_lt (by linarith)
      exact (Filter.eventually_lt_of_limsup_lt hlt_ls hbdd_u).mono fun k hk ↦ by linarith
    calc ENNReal.ofReal (G x - TauCeti.clarkeDirDeriv (h x) (w x) (z x))
        ≤ ENNReal.ofReal (liminf (fun k ↦ G x - Q k x) atTop) :=
          ENNReal.ofReal_le_ofReal hliminf_ge
      _ = liminf (fun k ↦ F k x) atTop :=
          Monotone.map_liminf_of_continuousAt (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
            (fun k ↦ G x - Q k x) ENNReal.continuous_ofReal.continuousAt hcobdd_neg hbdd_neg
  have hLHS : ∫⁻ x, ENNReal.ofReal (G x - TauCeti.clarkeDirDeriv (h x) (w x) (z x)) ∂ν =
      ENNReal.ofReal (∫ x, G x ∂ν - ∫ x, TauCeti.clarkeDirDeriv (h x) (w x) (z x) ∂ν) := by
    have hnn : ∀ᵐ x ∂ν, 0 ≤ G x - TauCeti.clarkeDirDeriv (h x) (w x) (z x) := by
      filter_upwards [hh_lip, hh_growth, ae_restrict_of_ae hι_ae] with x hxl hxg ⟨hx_le, hx_lim⟩
      have hw_le : |w x| ≤ SLp x :=
        le_of_tendsto (continuous_abs.tendsto (w x) |>.comp hx_lim) (Eventually.of_forall hx_le)
      have hdir_le :=
        (abs_le.1 (abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hxl hxg (w x) (z x))).2
      have hG_ge : (c₀ + c₁ * |w x|) * |z x| ≤ G x := by
        dsimp only [G]
        have hpos_w : 0 ≤ |w x| := abs_nonneg _
        have hpos_z : 0 ≤ |z x| := abs_nonneg _
        exact mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hc₁)) hpos_z
      linarith
    have hint_diff : Integrable (fun x ↦ G x - TauCeti.clarkeDirDeriv (h x) (w x) (z x)) ν :=
      hG_int.sub hdir_int
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff hnn, integral_sub hG_int hdir_int]
  have hRHS_eq : (fun k ↦ ∫⁻ x, F k x ∂ν) =
      fun k ↦ ENNReal.ofReal (∫ x, G x ∂ν - (J (y k + t k • z) - J (y k)) / t k) := by
    ext k
    have hnn : ∀ᵐ x ∂ν, 0 ≤ G x - Q k x :=
      (hQ_bound k).mono fun x hx ↦ by have := (abs_le.1 hx).2; linarith
    have hint_diff_k : Integrable (fun x ↦ G x - Q k x) ν := hG_int.sub (hQ_int k)
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff_k hnn,
      integral_sub hG_int (hQ_int k), hQ_eq_int k]
  have hRHS_lim : liminf (fun k ↦ ∫⁻ x, F k x ∂ν) atTop =
      ENNReal.ofReal (∫ x, G x ∂ν - TauCeti.clarkeDirDeriv J w z) := by
    rw [hRHS_eq]
    exact (ENNReal.continuous_ofReal.tendsto _ |>.comp
      (tendsto_const_nhds.sub hq_sub)).liminf_eq
  have h_enn : ENNReal.ofReal (∫ x, G x ∂ν - ∫ x, TauCeti.clarkeDirDeriv (h x) (w x) (z x) ∂ν) ≤
      ENNReal.ofReal (∫ x, G x ∂ν - TauCeti.clarkeDirDeriv J w z) := by
    rw [← hLHS, ← hRHS_lim]
    exact (lintegral_mono_ae hpoint).trans hfatou
  have h_nonneg_rhs : 0 ≤ ∫ x, G x ∂ν - TauCeti.clarkeDirDeriv J w z := by
    have h_each : ∀ k : ℕ, 0 ≤ ∫ x, G x ∂ν - (J (y k + t k • z) - J (y k)) / t k := fun k ↦ by
      rw [← hQ_eq_int k, ← integral_sub hG_int (hQ_int k)]
      have hnn_k : ∀ᵐ x ∂ν, 0 ≤ G x - Q k x :=
        (hQ_bound k).mono fun x hx ↦ by have := (abs_le.1 hx).2; linarith
      exact integral_nonneg_of_ae hnn_k
    exact ge_of_tendsto (tendsto_const_nhds.sub hq_sub) (Eventually.of_forall h_each)
  have h_sub_le := (ENNReal.ofReal_le_ofReal_iff h_nonneg_rhs).1 h_enn
  linarith

/-- Dual-norm growth bound for the Clarke subgradient (`\label{**}`, line 1585, and line 1602):
any `ζ ∈ ∂j(w)` satisfies `‖ζ‖ ≤ c₀ √(2 μ(Γ)) + (c₁ √2) ‖w‖`. -/
theorem norm_le_of_mem_clarkeSubdiff_clarkeIntegralFunctional {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (Γ : Set α) {h : α → ℝ → ℝ}
    (hh_meas : ∀ r : ℝ, Measurable (fun x ↦ h x r))
    (hh_lip : ∀ᵐ x ∂(μ.restrict Γ), LocallyLipschitz (h x))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hh_growth : ∀ᵐ x ∂(μ.restrict Γ), ∀ (r : ℝ) (ζ : StrongDual ℝ ℝ),
      ζ ∈ TauCeti.clarkeSubdiff (h x) r → ‖ζ‖ ≤ c₀ + c₁ * |r|)
    {e_bar : α → ℝ} (he_mem : MemLp e_bar 2 μ)
    (he_int : Integrable (fun x ↦ h x (e_bar x)) (μ.restrict Γ))
    {w : Lp ℝ 2 μ} {ζ : StrongDual ℝ (Lp ℝ 2 μ)}
    (hζ : ζ ∈ TauCeti.clarkeSubdiff (clarkeIntegralFunctional μ Γ h) w) :
    ‖ζ‖ ≤ c₀ * Real.sqrt (2 * (μ.restrict Γ).real Set.univ) + (c₁ * Real.sqrt 2) * ‖w‖ := by
  let ν := μ.restrict Γ
  let C : ℝ := c₀ * Real.sqrt (ν.real Set.univ) + c₁ * ‖w‖
  have hC_nn : 0 ≤ C := by positivity
  refine (ContinuousLinearMap.opNorm_le_bound ζ hC_nn fun z ↦ ?_).trans ?_
  · have hbound_dir : ∀ v : Lp ℝ 2 μ,
        TauCeti.clarkeDirDeriv (clarkeIntegralFunctional μ Γ h) w v ≤ C * ‖v‖ := fun v ↦ by
      have hm1 : MemLp (fun x ↦ c₀ + c₁ * |w x|) 2 ν :=
        (memLp_const c₀).add ((Lp.memLp w |>.restrict Γ).norm.const_mul c₁)
      have hm_w : MemLp (fun x ↦ |w x|) 2 ν := (Lp.memLp w |>.restrict Γ).norm
      have hm2 : MemLp (fun x ↦ |v x|) 2 ν := (Lp.memLp v |>.restrict Γ).norm
      have hint_dir := integrable_clarkeDirDeriv_comp μ Γ hh_meas hh_lip hc₀ hc₁ hh_growth w v
      have hnorm_w : ‖hm_w.toLp (fun x ↦ |w x|)‖ ≤ ‖w‖ := by
        refine sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        have h1 : ∫ x, ⟪hm_w.toLp (fun y ↦ |w y|) x,
            hm_w.toLp (fun y ↦ |w y|) x⟫_ℝ ∂ν = ∫ x, w x ^ 2 ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [hm_w.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
        have h2 : ∫ x, ⟪w x, w x⟫_ℝ ∂μ = ∫ x, w x ^ 2 ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
        rw [h1, h2]
        exact setIntegral_le_integral
          (Lp.memLp w).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hnorm_v : ‖hm2.toLp (fun x ↦ |v x|)‖ ≤ ‖v‖ := by
        refine sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        have h1 : ∫ x, ⟪hm2.toLp (fun y ↦ |v y|) x,
            hm2.toLp (fun y ↦ |v y|) x⟫_ℝ ∂ν = ∫ x, v x ^ 2 ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [hm2.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
        have h2 : ∫ x, ⟪v x, v x⟫_ℝ ∂μ = ∫ x, v x ^ 2 ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
        rw [h1, h2]
        exact setIntegral_le_integral
          (Lp.memLp v).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hnorm_m1 : ‖hm1.toLp (fun x ↦ c₀ + c₁ * |w x|)‖ ≤ C := by
        have heq_lp : hm1.toLp (fun x ↦ c₀ + c₁ * |w x|) =
            (memLp_const c₀).toLp (fun _ ↦ c₀) +
              c₁ • hm_w.toLp (fun x ↦ |w x|) := by
          ext
          filter_upwards [hm1.coeFn_toLp, (memLp_const c₀).coeFn_toLp,
            Lp.coeFn_add ((memLp_const c₀).toLp (fun _ ↦ c₀)) (c₁ • hm_w.toLp (fun x ↦ |w x|)),
            Lp.coeFn_smul c₁ (hm_w.toLp (fun x ↦ |w x|)),
            hm_w.coeFn_toLp] with y hy1 hy2 hy3 hy4 hy5
          rw [hy1, hy3, Pi.add_apply, hy2, hy4, Pi.smul_apply, smul_eq_mul, hy5]
        rw [heq_lp]
        calc ‖(memLp_const c₀).toLp (fun _ ↦ c₀) +
                c₁ • hm_w.toLp (fun x ↦ |w x|)‖
            ≤ ‖(memLp_const c₀).toLp (fun _ ↦ c₀)‖ +
                ‖c₁ • hm_w.toLp (fun x ↦ |w x|)‖ := norm_add_le _ _
          _ ≤ c₀ * Real.sqrt (ν.real Set.univ) + c₁ * ‖w‖ := by
              rw [norm_toLp_const_L2, abs_of_nonneg hc₀, norm_smul, Real.norm_of_nonneg hc₁]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_w hc₁)
      calc TauCeti.clarkeDirDeriv (clarkeIntegralFunctional μ Γ h) w v
          ≤ ∫ x, TauCeti.clarkeDirDeriv (h x) (w x) (v x) ∂ν :=
            clarkeDirDeriv_clarkeIntegralFunctional_le μ Γ hh_meas hh_lip hc₀ hc₁ hh_growth
              he_mem he_int w v
        _ ≤ ∫ x, (c₀ + c₁ * |w x|) * |v x| ∂ν := by
            refine integral_mono_ae hint_dir (hm1.integrable_mul hm2) ?_
            filter_upwards [hh_lip, hh_growth] with x hxl hxg
            exact (abs_le.1 (abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hxl hxg (w x) (v x))).2
        _ ≤ |∫ x, (c₀ + c₁ * |w x|) * |v x| ∂ν| := le_abs_self _
        _ ≤ ‖hm1.toLp (fun x ↦ c₀ + c₁ * |w x|)‖ * ‖hm2.toLp (fun x ↦ |v x|)‖ :=
            abs_integral_mul_le_L2 hm1 hm2
        _ ≤ C * ‖v‖ := mul_le_mul hnorm_m1 hnorm_v (norm_nonneg _) hC_nn
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hζ z).trans (hbound_dir z)⟩
    have hneg := (hζ (-z)).trans (hbound_dir (-z))
    rw [map_neg, norm_neg] at hneg
    linarith
  · dsimp only [C]
    have hsqrt1 : Real.sqrt (ν.real Set.univ) ≤ Real.sqrt (2 * ν.real Set.univ) :=
      Real.sqrt_le_sqrt (by linarith [measureReal_nonneg (μ := ν) (s := Set.univ)])
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have h1 : c₀ * Real.sqrt (ν.real Set.univ) ≤ c₀ * Real.sqrt (2 * ν.real Set.univ) :=
      mul_le_mul_of_nonneg_left hsqrt1 hc₀
    have h2 : c₁ * ‖w‖ ≤ (c₁ * Real.sqrt 2) * ‖w‖ := by
      calc c₁ * ‖w‖ = (c₁ * 1) * ‖w‖ := by ring
        _ ≤ (c₁ * Real.sqrt 2) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt2 hc₁) (norm_nonneg _)
    linarith

end IntegralFunctionals

end Papers.arxiv_2309_04609
