module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.CharPushforward

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distributional Weak Formulation of Global Lagrangian Solutions for `arXiv:2311.14528`

This module verifies that the global Lagrangian flow solution `(u_*, w_*)` constructed in
`exists_global_lagrangian_solution` satisfies the distributional weak formulation
`IsWeakNonlocalLwrSolution` of `\eqref{e:nlc}` against smooth compactly supported test functions:

* `lagrangian_isWeakNonlocalLwrSolution`: any global Lagrangian solution `(u, w)` satisfying the
  characteristic mass-conservation identity and Lipschitz velocity bounds is a weak solution.
* `exists_global_weak_lagrangian_solution`: packages global existence of weak Lagrangian solutions
  together with `0 ≤ u, w ≤ 1` (`\eqref{e:mp2}`, `\eqref{e:mp}`), joint Lipschitz regularity
  of `w`, and the characteristic ODE `\eqref{e:X}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

section LagrangianWeakPDE

/-- Any global Lagrangian solution `(u, w)` satisfies the distributional weak formulation
`IsWeakNonlocalLwrSolution ε V η u₀ u` of `\eqref{e:nlc}`. -/
theorem lagrangian_isWeakNonlocalLwrSolution {ε : ℝ} (_hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (_hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x : ℝ ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1)
    {u w : ℝ → ℝ → ℝ} {L_x M_V : ℝ} (hLx : 0 ≤ L_x)
    (hu_meas : AEStronglyMeasurable (uncurry u) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    (hu_props : ∀ t : ℝ, 0 ≤ t → AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y))
    (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |V (w t x)| ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |w t₁ x₁ - w t₂ x₂| ≤ L_x * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hX_time : ∀ t s y : ℝ, |charLine V w t y s - y| ≤ M_V * |t - s|) :
    IsWeakNonlocalLwrSolution ε V η u₀ u := by
  have hMV_nn : 0 ≤ M_V := (abs_nonneg _).trans (hw_bd 0 le_rfl 0)
  have hw_cont : Continuous (uncurry w) := by
    refine Metric.continuous_iff.mpr fun (t₀, x₀) δ hδ ↦ ?_
    let C := L_x * (1 + M_V) + 1
    have hC : 0 < C := by positivity
    refine ⟨δ / C, div_pos hδ hC, fun (t, x) hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
    rw [Real.dist_eq]
    calc |w t x - w t₀ x₀| ≤ L_x * (|x - x₀| + M_V * |t - t₀|) := hw_lip t t₀ x x₀
      _ ≤ L_x * (max |t - t₀| |x - x₀| + M_V * max |t - t₀| |x - x₀|) := by
          gcongr <;> [exact le_max_right _ _; exact le_max_left _ _]
      _ = L_x * (1 + M_V) * max |t - t₀| |x - x₀| := by ring
      _ ≤ C * max |t - t₀| |x - x₀| := by gcongr; dsimp [C]; linarith
      _ < C * (δ / C) := mul_lt_mul_of_pos_left (max_lt hdist.1 hdist.2) hC
      _ = δ := mul_div_cancel₀ δ hC.ne'
  have hw_sp : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_x * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw_lip τ τ x₁ x₂
  let wPos : ℝ → ℝ → ℝ := fun t x ↦ w (max t 0) x
  have hwPos_eq : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, wPos t x = w t x := fun t ht x ↦ by
    dsimp [wPos]; rw [max_eq_left ht]
  have hwPos_bd : ∀ t x : ℝ, |V (wPos t x)| ≤ M_V := fun t x ↦
    hw_bd (max t 0) (le_max_right t 0) x
  have hwPos_lip : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |wPos t₁ x₁ - wPos t₂ x₂| ≤ L_x * (|x₁ - x₂| + M_V * |t₁ - t₂|) := by
    intro t₁ t₂ x₁ x₂
    have hmax : |max t₁ 0 - max t₂ 0| ≤ |t₁ - t₂| := by
      rcases le_total t₁ 0 with h1 | h1 <;> rcases le_total t₂ 0 with h2 | h2
      · simp [max_eq_right h1, max_eq_right h2]
      · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2,
          abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1,
          abs_of_nonneg (by linarith)]
        linarith
      · simp [max_eq_left h1, max_eq_left h2]
    calc |wPos t₁ x₁ - wPos t₂ x₂|
        ≤ L_x * (|x₁ - x₂| + M_V * |max t₁ 0 - max t₂ 0|) := hw_lip (max t₁ 0) (max t₂ 0) x₁ x₂
      _ ≤ L_x * (|x₁ - x₂| + M_V * |t₁ - t₂|) := by gcongr
  have hwPos_cont : Continuous (uncurry wPos) :=
    hw_cont.comp ((continuous_fst.max continuous_const).prodMk continuous_snd)
  have hwPos_sp : ∀ τ x₁ x₂ : ℝ, |wPos τ x₁ - wPos τ x₂| ≤ L_x * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hwPos_lip τ τ x₁ x₂
  have hX_pos_eq : ∀ t s y : ℝ, 0 ≤ t → 0 ≤ s →
      charLine V wPos t y s = charLine V w t y s := fun t s y ht hs ↦
    charLine_eq_of_eq_on_nonneg hV_lip hwPos_cont hw_cont hwPos_sp hw_sp hwPos_eq ht hs y
  have hu_bdd : ∀ T : ℝ, 0 < T →
      ∃ M : ℝ, ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), |u p.1 p.2| ≤ M := by
    intro T _
    refine ⟨1, ?_⟩
    let uMk : ℝ × ℝ → ℝ := hu_meas.mk (uncurry u)
    have hu_eq_mk : uncurry u =ᵐ[volume.restrict (Ici (0 : ℝ) ×ˢ univ)] uMk := hu_meas.ae_eq_mk
    have hsub : Ici (0 : ℝ) ×ˢ (univ : Set ℝ) ⊇ Icc (0 : ℝ) T ×ˢ univ :=
      prod_mono Icc_subset_Ici_self Subset.rfl
    have hu_eq_T : uncurry u =ᵐ[volume.restrict (Icc (0 : ℝ) T ×ˢ univ)] uMk :=
      ae_restrict_of_ae_restrict_of_subset hsub hu_eq_mk
    have hvol : (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) T ×ˢ univ) =
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) T)).prod (volume : Measure ℝ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hmk_meas : Measurable uMk := hu_meas.stronglyMeasurable_mk.measurable
    have hprod_bd :
        ∀ᵐ p ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) T)).prod (volume : Measure ℝ),
          |uMk p| ≤ 1 := by
      have hset : MeasurableSet { p : ℝ × ℝ | |uMk p| ≤ 1 } :=
        measurableSet_le (continuous_abs.measurable.comp hmk_meas) measurable_const
      rw [Measure.ae_prod_iff_ae_ae hset]
      have hslice : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) T)),
          ∀ᵐ x ∂volume, uncurry u (t, x) = uMk (t, x) :=
        Measure.ae_ae_of_ae_prod (hvol ▸ hu_eq_T)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hslice] with t ht htslice
      filter_upwards [(hu_props t ht.1).2.1, htslice] with x hx heq
      rw [← heq]
      dsimp [uncurry]
      rw [abs_of_nonneg hx.1]
      exact hx.2
    rw [hvol]
    filter_upwards [hvol ▸ hu_eq_T, hprod_bd] with p heq hbd
    dsimp [uncurry] at heq
    rw [heq]
    exact hbd
  refine isWeakNonlocalLwrSolution_iff.mpr ⟨hu_meas, hu_bdd, fun φ hφ hsupp ↦ ?_⟩
  obtain ⟨T, R, hT_pos, hR_pos, hTR_sub⟩ :
      ∃ T R : ℝ, 0 < T ∧ 0 < R ∧ tsupport φ ⊆ Ioo (-T) T ×ˢ Ioo (-R) R := by
    obtain ⟨C, hC⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨max C 0 + 1, max C 0 + 1, by positivity, by positivity, fun p hp ↦ ?_⟩
    have hcb := hC hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs] at hcb
    exact ⟨⟨by linarith [(abs_le.mp hcb.1).1, le_max_left C 0],
        by linarith [(abs_le.mp hcb.1).2, le_max_left C 0]⟩,
      ⟨by linarith [(abs_le.mp hcb.2).1, le_max_left C 0],
        by linarith [(abs_le.mp hcb.2).2, le_max_left C 0]⟩⟩
  let M : ℝ := R + M_V * T
  have hM_ge : R ≤ M := by dsimp [M]; linarith [mul_nonneg hMV_nn hT_pos.le]
  let φ_t : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (1, 0)
  let φ_x : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (0, 1)
  have hφ_t_cont : Continuous φ_t :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hφ_x_cont : Continuous φ_x :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hφ_deriv_t : ∀ t x : ℝ, deriv (fun s ↦ φ (s, x)) t = φ_t (t, x) := fun t x ↦ by
    have hd : HasDerivAt (fun s ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact ((hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hd).deriv
  have hφ_deriv_x : ∀ t x : ℝ, deriv (fun y ↦ φ (t, y)) x = φ_x (t, x) := fun t x ↦ by
    have hd : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact ((hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x hd).deriv
  have hφ_out : ∀ p : ℝ × ℝ, p ∉ Ioo (-T) T ×ˢ Ioo (-R) R →
      φ p = 0 ∧ φ_t p = 0 ∧ φ_x p = 0 := fun p hp ↦ by
    have hev : φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm ↦ hp (hTR_sub hm)]
        with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hf0 : fderiv ℝ φ p = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hev]
      exact fderiv_const_apply (0 : ℝ)
    refine ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hTR_sub hm), ?_, ?_⟩ <;>
      simp [φ_t, φ_x, hf0]
  let F : ℝ × ℝ → ℝ := fun (t, y) ↦
    φ_t (t, charLine V wPos t y 0) +
      V (wPos t (charLine V wPos t y 0)) * φ_x (t, charLine V wPos t y 0)
  have hX_cont : Continuous (fun p : ℝ × ℝ ↦ charLine V wPos p.1 p.2 0) :=
    continuous_charLine_of_lip hV_lip hwPos_cont hwPos_sp hwPos_bd hLx
  have hF_cont : Continuous F := by
    have hVw : Continuous (fun p : ℝ × ℝ ↦ V (wPos p.1 (charLine V wPos p.1 p.2 0))) :=
      hV_lip.continuous.comp (hwPos_cont.comp (continuous_fst.prodMk hX_cont))
    exact (hφ_t_cont.comp (continuous_fst.prodMk hX_cont)).add
      (hVw.mul (hφ_x_cont.comp (continuous_fst.prodMk hX_cont)))
  have hF_deriv : ∀ t y : ℝ,
      HasDerivAt (fun s ↦ φ (s, charLine V wPos s y 0)) (F (t, y)) t := fun t y ↦ by
    have hdγ : HasDerivAt (fun s ↦ (s, charLine V wPos s y 0))
        (1, V (wPos t (charLine V wPos t y 0))) t :=
      (hasDerivAt_id t).prodMk (charLine_hasDerivAt_of_lip hV_lip hwPos_cont hwPos_sp y 0 t)
    have hcomp :=
      (hφ.differentiable (by simp) (t, charLine V wPos t y 0)).hasFDerivAt.comp_hasDerivAt t hdγ
    have hlin : (fderiv ℝ φ (t, charLine V wPos t y 0)) (1, V (wPos t (charLine V wPos t y 0))) =
        F (t, y) := by
      have hvec : ((1, V (wPos t (charLine V wPos t y 0))) : ℝ × ℝ) =
          ((1, 0) : ℝ × ℝ) + V (wPos t (charLine V wPos t y 0)) • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, smul_eq_mul]
    exact hlin ▸ hcomp
  have hslice_eq : ∀ t : ℝ, 0 ≤ t →
      (∫ x : ℝ, u t x *
          (deriv (fun s ↦ φ (s, x)) t +
            V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) =
        ∫ y in (-M)..M, u₀ y * F (t, y) := by
    intro t ht
    let ψ_t : ℝ → ℝ := fun x ↦ φ_t (t, x) + V (w t x) * φ_x (t, x)
    have hψ_cont : Continuous ψ_t :=
      (hφ_t_cont.comp (continuous_const.prodMk continuous_id)).add
        ((hV_lip.continuous.comp (hw_cont.comp (continuous_const.prodMk continuous_id))).mul
          (hφ_x_cont.comp (continuous_const.prodMk continuous_id)))
    have hψ_supp : HasCompactSupport ψ_t := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro x hx
      by_contra hnot
      have hnot_prod : (t, x) ∉ Ioo (-T) T ×ˢ Ioo (-R) R := fun hm ↦ hnot (Ioo_subset_Icc_self hm.2)
      obtain ⟨_, ht0, hx0⟩ := hφ_out (t, x) hnot_prod
      exact hx (by dsimp [ψ_t]; rw [ht0, hx0, mul_zero, add_zero])
    have hint_rewrite : (∫ x : ℝ, u t x *
        (deriv (fun s ↦ φ (s, x)) t +
          V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) =
        ∫ x : ℝ, u t x * ψ_t x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hφ_deriv_t, hφ_deriv_x, (hu_props t ht).2.2.1 x]
    rw [hint_rewrite]
    have hpush := integral_mul_eq_integral_comp_charLine hV_lip hw_cont hLx hw_sp
      hu₀_meas hu₀_bd (hu_props t ht).1 (hu_props t ht).2.1 (hu_props t ht).2.2.2 hψ_cont hψ_supp
    rw [hpush]
    have hX_congr : ∀ y : ℝ, charLine V w t y 0 = charLine V wPos t y 0 := fun y ↦
      (hX_pos_eq t 0 y ht le_rfl).symm
    have hF_congr : ∀ y : ℝ, ψ_t (charLine V w t y 0) = F (t, y) := fun y ↦ by
      dsimp [ψ_t, F]; rw [hX_congr y, hwPos_eq t ht]
    rcases le_or_gt t T with htT | htT
    · have hF_out : ∀ y : ℝ, y ∉ Ioc (-M) M → F (t, y) = 0 := fun y hy ↦ by
        have hnot : (t, charLine V wPos t y 0) ∉ Ioo (-T) T ×ˢ Ioo (-R) R := by
          intro hm
          have hX := hX_time t 0 y
          rw [hX_congr y, sub_zero, abs_of_nonneg ht] at hX
          have h1 : |charLine V wPos t y 0| < R := abs_lt.mpr hm.2
          have h2 : |y| - |charLine V wPos t y 0| ≤ |charLine V wPos t y 0 - y| := by
            simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub y (charLine V wPos t y 0)
          have hlt_M : |y| < M := by
            calc |y| ≤ |charLine V wPos t y 0| + |charLine V wPos t y 0 - y| := by linarith
              _ < R + M_V * T := by nlinarith
          exact hy ⟨(abs_lt.mp hlt_M).1, (abs_lt.mp hlt_M).2.le⟩
        obtain ⟨_, ht0, hx0⟩ := hφ_out (t, charLine V wPos t y 0) hnot
        dsimp [F]; rw [ht0, hx0, mul_zero, add_zero]
      have heq_ind : (fun y : ℝ ↦ u₀ y * ψ_t (charLine V w t y 0)) =
          (Ioc (-M) M).indicator (fun y ↦ u₀ y * F (t, y)) := by
        ext y; by_cases hy : y ∈ Ioc (-M) M
        · rw [Set.indicator_of_mem hy, hF_congr y]
        · rw [Set.indicator_of_notMem hy, hF_congr y, hF_out y hy, mul_zero]
      rw [heq_ind, integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (by linarith [hM_ge, hR_pos])]
    · have hzeroL : ∫ y : ℝ, u₀ y * ψ_t (charLine V w t y 0) = 0 := by
        have h0 : ∀ y, ψ_t (charLine V w t y 0) = 0 := fun y ↦ by
          have hnot : (t, charLine V w t y 0) ∉ Ioo (-T) T ×ˢ Ioo (-R) R := fun hm ↦
            by linarith [hm.1.2, htT]
          obtain ⟨_, ht0, hx0⟩ := hφ_out (t, charLine V w t y 0) hnot
          dsimp [ψ_t]; rw [ht0, hx0, mul_zero, add_zero]
        simp only [h0, mul_zero, integral_zero]
      have hzeroR : ∫ y in (-M)..M, u₀ y * F (t, y) = 0 := by
        have h0 : ∀ y, F (t, y) = 0 := fun y ↦ by
          have hnot : (t, charLine V wPos t y 0) ∉ Ioo (-T) T ×ˢ Ioo (-R) R := fun hm ↦
            by linarith [hm.1.2, htT]
          obtain ⟨_, ht0, hx0⟩ := hφ_out (t, charLine V wPos t y 0) hnot
          dsimp [F]; rw [ht0, hx0, mul_zero, add_zero]
        simp only [h0, mul_zero, intervalIntegral.integral_zero]
      rw [hzeroL, hzeroR]
  have houter_eq : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
        (deriv (fun s ↦ φ (s, x)) t +
          V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) =
      ∫ t in (0 : ℝ)..T, ∫ y in (-M)..M, u₀ y * F (t, y) := by
    have hcongr : ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (deriv (fun s ↦ φ (s, x)) t +
            V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x) =
        ∫ t in Ioi (0 : ℝ),
          (Ioc (0 : ℝ) T).indicator (fun t ↦ ∫ y in (-M)..M, u₀ y * F (t, y)) t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hslice_eq t ht.le]
      by_cases ht_le : t ≤ T
      · rw [Set.indicator_of_mem (⟨ht, ht_le⟩ : t ∈ Ioc 0 T)]
      · rw [Set.indicator_of_notMem (fun hm : t ∈ Ioc 0 T ↦ ht_le hm.2)]
        have htT : T < t := lt_of_not_ge ht_le
        have h0 : ∀ y, F (t, y) = 0 := fun y ↦ by
          have hnot : (t, charLine V wPos t y 0) ∉ Ioo (-T) T ×ˢ Ioo (-R) R := fun hm ↦
            by linarith [hm.1.2, htT]
          obtain ⟨_, ht0, hx0⟩ := hφ_out (t, charLine V wPos t y 0) hnot
          dsimp [F]; rw [ht0, hx0, mul_zero, add_zero]
        simp only [h0, mul_zero, intervalIntegral.integral_zero]
    rw [hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self, intervalIntegral.integral_of_le hT_pos.le]
  rw [houter_eq, intervalIntegral.integral_of_le hT_pos.le]
  have hcongr_inner : (∫ t in Ioc (0 : ℝ) T, ∫ y in (-M)..M, u₀ y * F (t, y)) =
      ∫ t in Ioc (0 : ℝ) T, ∫ y in Ioc (-M) M, u₀ y * F (t, y) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith [hM_ge, hR_pos])]
  rw [hcongr_inner]
  have hprod_int : Integrable (uncurry fun t y ↦ u₀ y * F (t, y))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (-M) M))) := by
    let μT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
    let μM : Measure ℝ := volume.restrict (Ioc (-M) M)
    have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
    have : IsFiniteMeasure μM := ⟨by simp [μM]⟩
    obtain ⟨C_F, hC_F⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := T) |>.prod
        (isCompact_Icc (a := -M) (b := M))).exists_bound_of_continuousOn
        (f := F) hF_cont.continuousOn
    refine (integrable_const C_F).mono'
      (((hu₀_meas.restrict (s := Ioc (-M) M)).comp_snd (μ := μT)).mul
        hF_cont.aestronglyMeasurable) ?_
    have hprod_mem : ∀ᵐ p : ℝ × ℝ ∂(μT.prod μM), p ∈ Icc 0 T ×ˢ Icc (-M) M := by
      have h1 : ∀ᵐ t ∂μT, t ∈ Icc 0 T := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Ioc_subset_Icc_self ht
      have h2 : ∀ᵐ y ∂μM, y ∈ Icc (-M) M := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact Ioc_subset_Icc_self hy
      exact (Measure.ae_prod_iff_ae_ae
        ((measurableSet_Icc.prod measurableSet_Icc) :
          MeasurableSet (Icc 0 T ×ˢ Icc (-M) M))).mpr
        (h1.mono fun _ ht ↦ h2.mono fun _ hy ↦ ⟨ht, hy⟩)
    have hu₀_prod : ∀ᵐ p : ℝ × ℝ ∂(μT.prod μM), 0 ≤ u₀ p.2 ∧ u₀ p.2 ≤ 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := μM)).ae (ae_restrict_of_ae hu₀_bd)
    filter_upwards [hprod_mem, hu₀_prod] with p hp hbd
    have hFb : |F p| ≤ C_F := by simpa [Real.norm_eq_abs] using hC_F p hp
    change |u₀ p.2 * F (p.1, p.2)| ≤ C_F
    rw [abs_mul, abs_of_nonneg hbd.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hbd.2).trans hFb
  rw [integral_integral_swap hprod_int]
  have hinner_ftc : ∀ y ∈ Ioc (-M) M,
      ∫ t in Ioc (0 : ℝ) T, u₀ y * F (t, y) = -(u₀ y * φ (0, y)) := by
    intro y _
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hT_pos.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := T)
      (f := fun s ↦ φ (s, charLine V wPos s y 0)) (f' := fun s ↦ F (s, y))
      (fun s _ ↦ hF_deriv s y)
      ((hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable)
    have hftc' : ∫ s in (0 : ℝ)..T, F (s, y) =
        φ (T, charLine V wPos T y 0) - φ (0, charLine V wPos 0 y 0) := hftc
    rw [hftc', charLine_self]
    have hT0 : φ (T, charLine V wPos T y 0) = 0 := by
      have hnot : (T, charLine V wPos T y 0) ∉ Ioo (-T) T ×ˢ Ioo (-R) R := fun hm ↦
        lt_irrefl T hm.1.2
      exact (hφ_out (T, charLine V wPos T y 0) hnot).1
    rw [hT0, zero_sub, mul_neg]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner_ftc, integral_neg]
  have h0_eq : ∫ y in Ioc (-M) M, u₀ y * φ (0, y) = ∫ y : ℝ, u₀ y * φ (0, y) := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ioc (-M) M
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hnot : (0, y) ∉ Ioo (-T) T ×ˢ Ioo (-R) R := fun hm ↦
        hy ⟨by linarith [hm.2.1, hM_ge], by linarith [hm.2.2, hM_ge]⟩
      dsimp only
      rw [(hφ_out (0, y) hnot).1, mul_zero]
  rw [h0_eq, neg_add_cancel]

/-- Global Lagrangian solutions `(u_*, w_*)` from `exists_global_lagrangian_solution` satisfy
`IsWeakNonlocalLwrSolution`. -/
theorem exists_global_weak_lagrangian_solution {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1) :
    ∃ u w : ℝ → ℝ → ℝ,
      IsWeakNonlocalLwrSolution ε V η u₀ u ∧
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1) ∧
      (∀ t₁ t₂ x₁ x₂ : ℝ,
        |w t₁ x₁ - w t₂ x₂| ≤ (8 * kernelBound η / ε) *
          (|x₁ - x₂| + picardVelBound V K_V * |t₁ - t₂|)) ∧
      (∀ t s y : ℝ,
        charLine V w t y s = y + ∫ τ in s..t, V (w τ (charLine V w τ y s))) := by
  obtain ⟨u, w, hu_meas, hu_props, hw_bd, hw_lip, _, _, hX_ode, hX_time, _, _⟩ :=
    exists_global_lagrangian_solution hε hV_lip hV_anti hη hu₀_meas hu₀_bd
  let L_x : ℝ := 8 * kernelBound η / ε
  let M_V : ℝ := picardVelBound V K_V
  have hLx : 0 ≤ L_x := div_nonneg (mul_nonneg (by norm_num) (kernelBound_nonneg η)) hε.le
  have hV_bd : ∀ τ : ℝ, 0 ≤ τ → ∀ x : ℝ, |V (w τ x)| ≤ M_V := fun τ hτ x ↦ by
    have h01 := hw_bd τ hτ x
    have hV := hV_lip.dist_le_mul (w τ x) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg h01.1] at hV
    calc |V (w τ x)| = |(V (w τ x) - V 0) + V 0| := by ring_nf
      _ ≤ |V (w τ x) - V 0| + |V 0| := abs_add_le _ _
      _ ≤ (K_V : ℝ) * 1 + |V 0| := by
          gcongr; exact hV.trans (by nlinarith [K_V.coe_nonneg])
      _ ≤ M_V := by dsimp [M_V]; rw [picardVelBound_def]; linarith [K_V.coe_nonneg]
  have hweak : IsWeakNonlocalLwrSolution ε V η u₀ u :=
    lagrangian_isWeakNonlocalLwrSolution hε hV_lip hη hu₀_meas hu₀_bd hLx
      hu_meas hu_props hV_bd hw_lip hX_time
  exact ⟨u, w, hweak, fun t ht ↦ (hu_props t ht).2.1, fun t ht ↦ (hu_props t ht).2.2.1,
    hw_bd, hw_lip, hX_ode⟩

end LagrangianWeakPDE

end Papers.arxiv_2311_14528
