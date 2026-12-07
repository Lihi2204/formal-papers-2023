/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v3),
   https://arxiv.org/abs/2305.15659v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_15659.Defs
public import Papers.arxiv_2305_15659.WarmupSAMModel
public import Papers.arxiv_2305_15659.WarmupSAMBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Full-Neighborhood Warm-Up Exit Counterexample for Empirical Risk (Theorem 2)

This module constructs a globally `C^∞` empirical risk counterexample `samF` (`n = 2`) with
globally `samHessBound`-Lipschitz gradients for `samF` and every sample loss `samFi i`, exact
unique local-minima set `XStar = {(0, 0)}`, full `LocalMinimaNeighborhood`, `SmoothnessBounds`,
`EmpiricalRiskLoss`, and `SampleSmoothnessBounds` on `Metric.thickening samZeta {(0, 0)}`, and
global `Remark 2` nonvanishing sample gradients along every reachable trajectory with discrete
signs `σ ∈ {-1, 1}`, whose first warm-up gradient-descent step exits `Metric.thickening samZeta
{(0, 0)}` into an invariant forward cone where `samOutput` remains forever and admits no negative
gradient-flow limit.

## Main declarations

- `Papers.arxiv_2305_15659.fullThickening_sam_warmup_exit_counterexample`: certifies that
  shrinking the initialization neighborhood from `Metric.thickening ζ XStar` to
  `Metric.thickening ζ₀ XStar` (`ζ₀ ∈ (0, ζ)`) is also necessary for `Theorem 2`
  (`main_ICML.tex:642--644`).
-/

open Filter Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section WarmupSAMExit

private lemma norm_sq_E2 (x : SAME2) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private noncomputable def samZeta : ℝ :=
  1 - 1 / (2 * samHessBound ^ 2)

private lemma samZeta_bounds : 99 / 100 < samZeta ∧ samZeta < 1 := by
  have hb : 3000 ≤ samHessBound := samHessBound_ge_3000
  have h1 : 1 / (2 * samHessBound ^ 2) < 1 / 100 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h2 : (0 : ℝ) < 1 / (2 * samHessBound ^ 2) := by positivity
  dsimp [samZeta]; constructor <;> linarith

private noncomputable def samX0 : SAME2 :=
  (1 - 1 / samHessBound ^ 2) • !₂[(4 / 5 : ℝ), 3 / 5]

private lemma samX0_norm_eq : ‖samX0‖ = 1 - 1 / samHessBound ^ 2 := by
  have hb : 3000 ≤ samHessBound := samHessBound_ge_3000
  have hr0 : 0 ≤ 1 - 1 / samHessBound ^ 2 := by
    have : 1 / samHessBound ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  have hu : ‖(!₂[(4 / 5 : ℝ), 3 / 5] : SAME2)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_E2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  rw [samX0, norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg hr0, mul_one]

private lemma samX0_mem_thickening : samX0 ∈ Metric.thickening samZeta {(0 : SAME2)} := by
  rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right, samX0_norm_eq]
  have hb : 3000 ≤ samHessBound := samHessBound_ge_3000
  have : (0 : ℝ) < 1 / (2 * samHessBound ^ 2) := by positivity
  have hhalf : 1 / (2 * samHessBound ^ 2) = (1 / 2 : ℝ) * (1 / samHessBound ^ 2) := by ring
  dsimp [samZeta]; linarith

private def ForwardCone (z : SAME2) : Prop :=
  1 + 10 / samHessBound ^ 2 ≤ ‖z‖ ^ 2 ∧ (70 / 100 : ℝ) * ‖z‖ ≤ z.ofLp 0

private lemma forwardCone_notMem {z : SAME2} (hz : ForwardCone z) :
    z ∉ Metric.thickening samZeta {(0 : SAME2)} := by
  rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right, not_lt]
  have hPos : (0 : ℝ) < 10 / samHessBound ^ 2 := by
    have := samHessBound_ge_3000; positivity
  have hz1 : 1 < ‖z‖ := by nlinarith [hz.1, norm_nonneg z]
  linarith [samZeta_bounds.2]

private noncomputable def mkSamSmoothnessBounds (g : SAME2 → ℝ) (hg_cd : ContDiff ℝ ∞ g)
    (hg_lip : ∀ x y : SAME2, ‖gradient g x - gradient g y‖ ≤ samHessBound * ‖x - y‖) :
    SmoothnessBounds g (fun _ : SAME2 ↦ (0 : SAME2)) {(0 : SAME2)} samZeta :=
  let L := (InnerProductSpace.toDual ℝ SAME2).symm.toContinuousLinearMap
  have g_cd : ContDiff ℝ ∞ (gradient g) := by
    have heq : gradient g = fun y ↦ L (fderiv ℝ g y) := by
      ext y; simp [L, ← toDual_gradient]
    rw [heq]; exact L.contDiff.comp (hg_cd.fderiv_right (m := ∞) (by simp))
  let h3_bdd : BddAbove ((fun x : SAME2 ↦ ‖fderiv ℝ (fderiv ℝ (gradient g)) x‖) ''
      Metric.closedBall 0 1) :=
    (isCompact_closedBall (0 : SAME2) 1).bddAbove_image
      ((g_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
        (by simp)).continuous.norm.continuousOn
  let h4_bdd : BddAbove ((fun x : SAME2 ↦
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient g))) x‖) '' Metric.closedBall 0 1) :=
    (isCompact_closedBall (0 : SAME2) 1).bddAbove_image
      (((g_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
        (by simp)).fderiv_right (m := ∞) (by simp)).continuous.norm.continuousOn
  let B3 : ℝ := max 1 (sSup ((fun x : SAME2 ↦ ‖fderiv ℝ (fderiv ℝ (gradient g)) x‖) ''
      Metric.closedBall 0 1))
  let B4 : ℝ := max 1 (sSup ((fun x : SAME2 ↦
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient g))) x‖) '' Metric.closedBall 0 1))
  { beta := samHessBound
    beta_pos := by have := samHessBound_ge_3000; linarith
    lipschitz_gradient x _ y _ := hg_lip x y
    boundDPhi := 1
    bound_dPhi_pos := one_pos
    norm_fderiv_Phi_le _ _ := by simp
    boundD2Phi := 1
    bound_d2Phi_pos := one_pos
    lipschitz_fderiv_Phi _ _ _ _ := by simp [norm_nonneg]
    boundD3f := B3
    bound_d3f_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    norm_fderiv2_gradient_le x hx := by
      rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right] at hx
      exact (le_csSup h3_bdd ⟨x, Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; linarith [samZeta_bounds.2]), rfl⟩).trans (le_max_right _ _)
    boundD4f := B4
    bound_d4f_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    lipschitz_fderiv2_gradient x hx y hy := by
      rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right] at hx hy
      exact (convex_closedBall (0 : SAME2) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (((g_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
          (by simp)).differentiable (by decide)).differentiableAt)
        (fun z hz ↦ (le_csSup h4_bdd ⟨z, hz, rfl⟩).trans (le_max_right _ _))
        (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [samZeta_bounds.2]))
        (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [samZeta_bounds.2])) }

private lemma samAnnulus_compact :
    IsCompact (Metric.closedBall (0 : SAME2) samZeta \ Metric.ball (0 : SAME2) (1 / 2)) :=
  (isCompact_closedBall (0 : SAME2) samZeta).diff isOpen_ball

private lemma samAnnulus_nonempty :
    (Metric.closedBall (0 : SAME2) samZeta \ Metric.ball (0 : SAME2) (1 / 2)).Nonempty := by
  refine ⟨!₂[(1 / 2 : ℝ), 0], ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), norm_sq_E2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 0 ^ 2) = 1 / 2 := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num)]
    linarith [samZeta_bounds.1]
  · rw [Metric.mem_ball, dist_zero_right, not_lt, ← Real.sqrt_sq (norm_nonneg _), norm_sq_E2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 0 ^ 2) = 1 / 2 := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num)]
    linarith

private noncomputable def samAnnulusMinGrad : ℝ :=
  (samAnnulus_compact.exists_isMinOn samAnnulus_nonempty
    contDiff_gradient_samF.continuous.norm.continuousOn).choose |> fun x ↦ ‖gradient samF x‖

private lemma samAnnulusMinGrad_spec :
    0 < samAnnulusMinGrad ∧
      ∀ x ∈ Metric.closedBall (0 : SAME2) samZeta \ Metric.ball (0 : SAME2) (1 / 2),
        samAnnulusMinGrad ≤ ‖gradient samF x‖ := by
  let h := samAnnulus_compact.exists_isMinOn samAnnulus_nonempty
    contDiff_gradient_samF.continuous.norm.continuousOn
  have hmem : h.choose ∈ Metric.closedBall (0 : SAME2) samZeta \ Metric.ball (0 : SAME2) (1 / 2) :=
    h.choose_spec.1
  have hne : h.choose ≠ 0 := fun h0 ↦ by
    have := hmem.2; rw [h0, Metric.mem_ball, dist_self] at this; exact this (by norm_num)
  have hlt1 : ‖h.choose‖ < 1 := by
    have hb := hmem.1; rw [Metric.mem_closedBall, dist_zero_right] at hb
    linarith [samZeta_bounds.2]
  have hpos_in := samF_inner_pos_of_ball hne hlt1
  have hpos_g : 0 < ‖gradient samF h.choose‖ := by
    by_contra h0
    have hz : gradient samF h.choose = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
    rw [hz, inner_zero_right] at hpos_in; exact lt_irrefl 0 hpos_in
  exact ⟨hpos_g, fun x hx ↦ h.choose_spec.2 hx⟩

private noncomputable def samAnnulusMinInner : ℝ :=
  let hc : Continuous (fun x : SAME2 ↦ ⟪x, gradient samF x⟫) :=
    continuous_id.inner contDiff_gradient_samF.continuous
  (samAnnulus_compact.exists_isMinOn samAnnulus_nonempty hc.continuousOn).choose |>
    fun x ↦ ⟪x, gradient samF x⟫

private lemma samAnnulusMinInner_spec :
    0 < samAnnulusMinInner ∧
      ∀ x ∈ Metric.closedBall (0 : SAME2) samZeta \ Metric.ball (0 : SAME2) (1 / 2),
        samAnnulusMinInner ≤ ⟪x, gradient samF x⟫ := by
  let hc : Continuous (fun x : SAME2 ↦ ⟪x, gradient samF x⟫) :=
    continuous_id.inner contDiff_gradient_samF.continuous
  let h := samAnnulus_compact.exists_isMinOn samAnnulus_nonempty hc.continuousOn
  have hmem := h.choose_spec.1
  have hne : h.choose ≠ 0 := fun h0 ↦ by
    have := hmem.2; rw [h0, Metric.mem_ball, dist_self] at this; exact this (by norm_num)
  have hlt1 : ‖h.choose‖ < 1 := by
    have hb := hmem.1; rw [Metric.mem_closedBall, dist_zero_right] at hb
    linarith [samZeta_bounds.2]
  exact ⟨samF_inner_pos_of_ball hne hlt1, fun x hx ↦ h.choose_spec.2 hx⟩

private noncomputable def samBallMaxVal : ℝ :=
  max 1 (sSup (samF '' Metric.closedBall (0 : SAME2) 1))

private lemma samBallMaxVal_spec :
    1 ≤ samBallMaxVal ∧ ∀ x ∈ Metric.closedBall (0 : SAME2) 1, samF x ≤ samBallMaxVal := by
  have hbdd : BddAbove (samF '' Metric.closedBall (0 : SAME2) 1) :=
    (isCompact_closedBall (0 : SAME2) 1).bddAbove_image contDiff_samF.continuous.continuousOn
  exact ⟨le_max_left _ _, fun x hx ↦ (le_csSup hbdd ⟨x, hx, rfl⟩).trans (le_max_right _ _)⟩

private noncomputable def samAlpha : ℝ :=
  min (1 / 32000000000 : ℝ) (samAnnulusMinGrad ^ 2 / (2 * samBallMaxVal))

private lemma samAlpha_pos : 0 < samAlpha :=
  lt_min (by norm_num) (div_pos (pow_pos samAnnulusMinGrad_spec.1 2)
    (by linarith [samBallMaxVal_spec.1]))

private lemma localMinimaNeighborhood_samF :
    LocalMinimaNeighborhood samF (fun _ : SAME2 ↦ (0 : SAME2))
      {(0 : SAME2)} samZeta samAlpha where
  zeta_pos := by linarith [samZeta_bounds.1]
  alpha_pos := samAlpha_pos
  xStar_nonempty := ⟨0, Set.mem_singleton 0⟩
  gradient_eq_zero_of_mem x hx := by rw [Set.mem_singleton_iff.mp hx, gradient_samF_zero]
  contDiffOn_f := (contDiff_samF.of_le (by simp)).contDiffOn
  contDiffOn_Phi := contDiff_const.contDiffOn
  Phi_mem_xStar _ _ := Set.mem_singleton 0
  Phi_idem _ _ := rfl
  Phi_eq_self_of_mem x hx := (Set.mem_singleton_iff.mp hx).symm
  gradientFlow_in_neighborhood x hx := by
    rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right] at hx
    have hV_lip : LipschitzWith ⟨samHessBound, by have := samHessBound_ge_3000; linarith⟩
        (fun z : SAME2 ↦ -gradient samF z) := by
      refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
      rw [dist_neg_neg, dist_eq_norm, dist_eq_norm]
      exact lipschitz_gradient_samF_global z w
    let V : SAME2 → SAME2 := fun z ↦ -gradient samF z
    let γ : ℝ → SAME2 := ODE.globalSolution V hV_lip x
    have hγ0 : γ 0 = x := ODE.globalSolution_zero V hV_lip x
    have hγ_ode : ∀ t : ℝ, HasDerivAt γ (V (γ t)) t := ODE.hasDerivAt_globalSolution V hV_lip x
    have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply V hV_lip x
    have hball_invariant : ∀ t ≥ 0, ‖γ t‖ < samZeta := by
      let r : ℝ := (‖x‖ + samZeta) / 2
      have hxr : ‖x‖ < r := by dsimp [r]; linarith
      have hrζ : r < samZeta := by dsimp [r]; linarith
      have hle_r : ∀ t ≥ 0, ‖γ t‖ ≤ r := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨T, hT0, hT⟩
        let K : Set ℝ := Icc 0 T ∩ {t | r ≤ ‖γ t‖}
        have hK_ne : K.Nonempty := ⟨T, ⟨⟨hT0, le_rfl⟩, hT.le⟩⟩
        have hK_cp : IsCompact K :=
          isCompact_Icc.inter_right (isClosed_le continuous_const hγ_cont.norm)
        let t0 := sInf K
        have ht0_mem : t0 ∈ K := hK_cp.sInf_mem hK_ne
        have ht0_ge0 : 0 ≤ t0 := ht0_mem.1.1
        have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_ge0 fun h0 ↦ by
          have hmem : r ≤ ‖γ t0‖ := ht0_mem.2
          rw [← h0, hγ0] at hmem; linarith
        have ht0_le : ∀ s ∈ Ico 0 t0, ‖γ s‖ < r := fun s hs ↦ by
          by_contra hs_ge
          have hmem : s ∈ K := ⟨⟨hs.1, hs.2.le.trans ht0_mem.1.2⟩, not_lt.mp hs_ge⟩
          exact absurd (csInf_le hK_cp.bddBelow hmem) (not_le.mpr hs.2)
        have h_all : ∀ s ∈ Icc 0 t0, ‖γ s‖ ≤ r := fun s hs ↦ by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · by_contra hgt
            push Not at hgt
            have hev : ∀ᶠ u in 𝓝 t0, r < ‖γ u‖ :=
              hγ_cont.norm.continuousAt.eventually (lt_mem_nhds hgt)
            rcases (Metric.mem_nhds_iff.mp hev) with ⟨δ, hδ_pos, hδ_sub⟩
            let u := max 0 (t0 - δ / 2)
            have hu_mem : u ∈ Ico 0 t0 :=
              ⟨le_max_left _ _, by dsimp [u]; exact max_lt ht0_pos (by linarith)⟩
            have hu_dist : dist u t0 < δ := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_mem.2)]
              dsimp [u]; linarith [le_max_right (0 : ℝ) (t0 - δ / 2)]
            exact absurd (hδ_sub hu_dist) (not_lt.mpr (ht0_le u hu_mem).le)
          · exact (ht0_le s ⟨hs.1, hlt⟩).le
        have h_anti : AntitoneOn (fun t : ℝ ↦ ‖γ t‖ ^ 2) (Icc 0 t0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t0)
            ((hγ_cont.norm.pow 2).continuousOn) ?_ ?_
          · rw [interior_Icc]
            exact fun t _ ↦ ((hγ_ode t).norm_sq).differentiableAt.differentiableWithinAt
          · rw [interior_Icc]
            intro t ht
            rw [((hγ_ode t).norm_sq).deriv]
            have hlt1 : ‖γ t‖ < 1 :=
              (h_all t ⟨ht.1.le, ht.2.le⟩).trans_lt (hrζ.trans samZeta_bounds.2)
            have hnn : 0 ≤ ⟪γ t, gradient samF (γ t)⟫ := by
              by_cases h0 : γ t = 0
              · simp [h0]
              · exact (samF_inner_pos_of_ball h0 hlt1).le
            dsimp [V]; rw [inner_neg_right]; linarith
        have hsq : ‖γ t0‖ ^ 2 ≤ ‖γ 0‖ ^ 2 :=
          h_anti ⟨le_rfl, ht0_ge0⟩ ⟨ht0_ge0, le_rfl⟩ ht0_ge0
        rw [hγ0] at hsq
        have hr_le : r ≤ ‖γ t0‖ := ht0_mem.2
        nlinarith [norm_nonneg x, norm_nonneg (γ t0)]
      exact fun t ht ↦ (hle_r t ht).trans_lt hrζ
    have hγ_ball : ∀ t ≥ 0, γ t ∈ Metric.ball (0 : SAME2) samZeta := fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right]; exact hball_invariant t ht
    refine ⟨γ, hγ0, fun t _ ↦ hγ_ode t,
      fun t ht ↦ by simpa [Metric.thickening_singleton] using hγ_ball t ht, ?_⟩
    let cK : ℝ := min (1 / 4000000 : ℝ) samAnnulusMinInner
    have hcK_pos : 0 < cK := lt_min (by norm_num) samAnnulusMinInner_spec.1
    have h_inner_lb : ∀ t ≥ 0, cK * ‖γ t‖ ^ 2 ≤ ⟪γ t, gradient samF (γ t)⟫ := fun t ht ↦ by
      have hz := hball_invariant t ht
      by_cases hhalf : ‖γ t‖ ≤ 1 / 2
      · have hs := (samF_small_ball_bounds hhalf).1
        have hc1 : cK ≤ 1 / 4000000 := min_le_left _ _
        nlinarith [sq_nonneg ‖γ t‖]
      · have hmem : γ t ∈ Metric.closedBall (0 : SAME2) samZeta \ Metric.ball (0 : SAME2) (1 / 2) :=
          ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.le),
            by rw [Metric.mem_ball, dist_zero_right]; exact fun hlt ↦ hhalf hlt.le⟩
        have hi := samAnnulusMinInner_spec.2 (γ t) hmem
        have hc2 : cK ≤ samAnnulusMinInner := min_le_right _ _
        have hr1 : ‖γ t‖ ^ 2 ≤ 1 := by nlinarith [hz.trans samZeta_bounds.2, norm_nonneg (γ t)]
        calc cK * ‖γ t‖ ^ 2 ≤ samAnnulusMinInner * 1 :=
              mul_le_mul hc2 hr1 (sq_nonneg _) samAnnulusMinInner_spec.1.le
          _ = samAnnulusMinInner := mul_one _
          _ ≤ ⟪γ t, gradient samF (γ t)⟫ := hi
    let ψ : ℝ → ℝ := fun t ↦ ‖γ t‖ ^ 2 * Real.exp ((2 * cK) * t)
    have hψ_anti : AntitoneOn ψ (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (((hγ_cont.norm.pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn) ?_ ?_
      · rw [interior_Ici]
        intro t _
        exact (((hγ_ode t).norm_sq).mul
          (((hasDerivAt_id' t).const_mul (2 * cK)).exp)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        have ht' : (0 : ℝ) < t := by simpa [interior_Ici] using ht
        have hd : HasDerivAt ψ
            (2 * ⟪γ t, V (γ t)⟫ * Real.exp ((2 * cK) * t) +
              ‖γ t‖ ^ 2 * (Real.exp ((2 * cK) * t) * ((2 * cK) * 1))) t :=
          (((hγ_ode t).norm_sq).mul
            (((hasDerivAt_id' t).const_mul (2 * cK)).exp)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        rw [hd.deriv]
        have hg := h_inner_lb t ht'.le
        have hexp : 0 ≤ Real.exp ((2 * cK) * t) := (Real.exp_pos _).le
        have hid_d : 2 * ⟪γ t, V (γ t)⟫ * Real.exp ((2 * cK) * t) +
            ‖γ t‖ ^ 2 * (Real.exp ((2 * cK) * t) * ((2 * cK) * 1)) =
            (2 * ⟪γ t, -gradient samF (γ t)⟫ + (2 * cK) * ‖γ t‖ ^ 2) *
              Real.exp ((2 * cK) * t) := by
          simp only [V]; ring
        rw [hid_d]
        refine mul_nonpos_of_nonpos_of_nonneg ?_ hexp
        rw [inner_neg_right]; linarith
    have hbound : ∀ t ≥ 0, ‖γ t‖ ^ 2 ≤ ‖x‖ ^ 2 * Real.exp (-(2 * cK) * t) := fun t ht ↦ by
      have hle : ψ t ≤ ψ 0 := hψ_anti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
      simp only [ψ, hγ0, mul_zero, Real.exp_zero, mul_one] at hle
      rw [neg_mul, Real.exp_neg]
      exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr hle
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.sqrt (‖x‖ ^ 2 * Real.exp (-(2 * cK) * t)))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -(2 * cK) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      have hmul : Tendsto (fun t : ℝ ↦ ‖x‖ ^ 2 * Real.exp (-(2 * cK) * t)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hmul
      simpa only [Function.comp_def, Real.sqrt_zero] using hsqrt
    filter_upwards [(hexp0.eventually (gt_mem_nhds hε)), eventually_ge_atTop (0 : ℝ)]
      with t hlt ht
    have hsq : ‖γ t‖ ≤ Real.sqrt (‖x‖ ^ 2 * Real.exp (-(2 * cK) * t)) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hbound t ht)
    simpa [dist_zero_right] using hsq.trans_lt hlt
  local_pl x hx := by
    rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right] at hx
    rw [samF_zero, sub_zero]
    by_cases hhalf : ‖x‖ ≤ 1 / 2
    · by_cases hx0 : x = 0
      · simp [hx0, samF_zero, gradient_samF_zero]
      · have ⟨hin, hval⟩ := samF_small_ball_bounds hhalf
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hcs : ⟪x, gradient samF x⟫ ≤ ‖x‖ * ‖gradient samF x‖ := real_inner_le_norm x _
        have hg_lb : (1 / 4000000 : ℝ) * ‖x‖ ≤ ‖gradient samF x‖ := by
          nlinarith [mul_le_mul_of_nonneg_left hcs (inv_pos.mpr hpos).le]
        have hsq_lb : (1 / 16000000000000 : ℝ) * ‖x‖ ^ 2 ≤ ‖gradient samF x‖ ^ 2 := by
          nlinarith [norm_nonneg x, norm_nonneg (gradient samF x)]
        have ha_le : samAlpha ≤ 1 / 32000000000 := min_le_left _ _
        have hinv_le : (16000000000 : ℝ) ≤ 1 / (2 * samAlpha) := by
          rw [show (16000000000 : ℝ) = 1 / (2 * (1 / 32000000000)) by norm_num]
          exact one_div_le_one_div_of_le (by linarith [samAlpha_pos]) (by linarith)
        calc samF x ≤ (1 / 1000 : ℝ) * ‖x‖ ^ 2 := hval
          _ ≤ 16000000000 * ‖gradient samF x‖ ^ 2 := by linarith
          _ ≤ (1 / (2 * samAlpha)) * ‖gradient samF x‖ ^ 2 := by
              exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
    · have hmem : x ∈ Metric.closedBall (0 : SAME2) samZeta \ Metric.ball (0 : SAME2) (1 / 2) :=
        ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.le),
          by rw [Metric.mem_ball, dist_zero_right]; exact fun hlt ↦ hhalf hlt.le⟩
      have hmem1 : x ∈ Metric.closedBall (0 : SAME2) 1 :=
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [samZeta_bounds.2])
      have hf_le := samBallMaxVal_spec.2 x hmem1
      have hg_ge := samAnnulusMinGrad_spec.2 x hmem
      have hg_pos := samAnnulusMinGrad_spec.1
      have ha_le : samAlpha ≤ samAnnulusMinGrad ^ 2 / (2 * samBallMaxVal) := min_le_right _ _
      have hm_pos : 0 < samBallMaxVal := by linarith [samBallMaxVal_spec.1]
      have hinv_le : samBallMaxVal / samAnnulusMinGrad ^ 2 ≤ 1 / (2 * samAlpha) := by
        rw [div_le_div_iff₀ (pow_pos hg_pos 2) (by linarith [samAlpha_pos])]
        have h2 := mul_le_mul_of_nonneg_left ha_le (by positivity : 0 ≤ 2 * samBallMaxVal)
        rw [mul_div_cancel₀ _ (by positivity)] at h2
        linarith
      calc samF x ≤ samBallMaxVal := hf_le
        _ = (samBallMaxVal / samAnnulusMinGrad ^ 2) * samAnnulusMinGrad ^ 2 := by
            field_simp [hg_pos.ne']
        _ ≤ (1 / (2 * samAlpha)) * ‖gradient samF x‖ ^ 2 := by
            exact mul_le_mul hinv_le (pow_le_pow_left₀ hg_pos.le hg_ge 2)
              (sq_nonneg _) (by have := samAlpha_pos; positivity)

private lemma empiricalRiskLoss_samF :
    EmpiricalRiskLoss 2 samP samY samEll samFi samF {(0 : SAME2)} where
  n_pos := by decide
  fi_eq i x := samFi_eq_ell i x
  f_eq x := samF_eq_avg_fi x
  ell_min y0 z := by
    rw [samEll_def, samEll_def, sub_self, zero_pow two_ne_zero, mul_zero]; positivity
  ell_deriv_eq_zero y0 := by
    have hd : HasDerivAt (fun z : ℝ ↦ samEll z y0) (y0 - y0) y0 := by
      have h := ((hasDerivAt_id' y0).sub_const y0).pow 2 |>.const_mul (1 / 2 : ℝ)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        rw [samEll_def]; rfl)).congr_deriv ?_
      ring
    rw [hd.deriv, sub_self]
  ell_second_deriv_pos y0 := by
    have heq : deriv (fun z : ℝ ↦ samEll z y0) = fun z : ℝ ↦ z - y0 := by
      ext z
      have h := ((hasDerivAt_id' z).sub_const y0).pow 2 |>.const_mul (1 / 2 : ℝ)
      exact ((h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        rw [samEll_def]; rfl)).congr_deriv (by ring)).deriv
    rw [heq, ((hasDerivAt_id' y0).sub_const y0).deriv]
    exact zero_lt_one
  xStar_eq := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl i
      rw [samP_def, samPsiIn_def, samPsiR_zero_of_le (by simp), zero_mul, sub_zero,
        one_mul, zero_mul, add_zero, samQ_def, samY_def]
      simp
    · intro hp
      have hf0 : samF x = 0 := by
        rw [samF_def]
        have h0 : samP 0 x = 0 := by rw [hp 0, samY_def]
        have h1 : samP 1 x = 0 := by rw [hp 1, samY_def]
        simp [h0, h1]
      have hmin : IsLocalMin samF x :=
        Filter.Eventually.of_forall fun y ↦ by rw [hf0]; exact samF_nonneg y
      exact (isLocalMin_samF_iff x).mp hmin
  gradient_p_ne_zero x hx i := by
    rw [Set.mem_singleton_iff.mp hx]
    exact gradient_samP_ne_zero_of_ball i (Metric.mem_ball_self zero_lt_one)

private noncomputable def samUnitGrad (i : Fin 2) (z : SAME2) : SAME2 :=
  (‖gradient (samP i) z‖⁻¹) • gradient (samP i) z

private lemma contDiff_gradient_samP (i : Fin 2) : ContDiff ℝ ∞ (gradient (samP i)) := by
  let L := (InnerProductSpace.toDual ℝ SAME2).symm.toContinuousLinearMap
  have heq : gradient (samP i) = fun y ↦ L (fderiv ℝ (samP i) y) := by
    ext y; simp [L, ← toDual_gradient]
  rw [heq]; exact L.contDiff.comp ((contDiff_samP i).fderiv_right (m := ∞) (by simp))

private lemma contDiffOn_samUnitGrad (i : Fin 2) :
    ContDiffOn ℝ 1 (samUnitGrad i) (Metric.ball (0 : SAME2) 1) := by
  intro z hz
  have hne := gradient_samP_ne_zero_of_ball i hz
  have hg : ContDiffAt ℝ 1 (gradient (samP i)) z :=
    ((contDiff_gradient_samP i).contDiffAt).of_le (by simp)
  have hnorm : ContDiffAt ℝ 1 (fun w ↦ ‖gradient (samP i) w‖) z := hg.norm ℝ hne
  exact ((hnorm.inv (norm_ne_zero_iff.mpr hne)).smul hg).contDiffWithinAt

private noncomputable def sampleSmoothnessBounds_samF :
    SampleSmoothnessBounds 2 samP samY samEll samFi
      (mkSamSmoothnessBounds samF contDiff_samF lipschitz_gradient_samF_global) where
  contDiffOn_fi i := ((contDiff_samFi i).of_le (by simp)).contDiffOn
  contDiffOn_p i := ((contDiff_samP i).of_le (by simp)).contDiffOn
  contDiff_ell i := by
    have heq : (fun z : ℝ ↦ samEll z (samY i)) = fun z : ℝ ↦ (1 / 2 : ℝ) * (z - samY i) ^ 2 := by
      ext z; rw [samEll_def]
    rw [heq]
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  sampleBounds i :=
    mkSamSmoothnessBounds (samFi i) (contDiff_samFi i) (lipschitz_gradient_samFi_global i)
  beta_sample_le _ := le_rfl
  boundDu :=
    let b0 := sSup ((fun z : SAME2 ↦ ‖fderiv ℝ (samUnitGrad 0) z‖) ''
      Metric.closedBall (0 : SAME2) samZeta)
    let b1 := sSup ((fun z : SAME2 ↦ ‖fderiv ℝ (samUnitGrad 1) z‖) ''
      Metric.closedBall (0 : SAME2) samZeta)
    max 1 (max b0 b1)
  bound_du_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  differentiableAt_unitGrad_p i x hx := by
    rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right] at hx
    have hx1 : x ∈ Metric.ball (0 : SAME2) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [samZeta_bounds.2]
    exact ((contDiffOn_samUnitGrad i).differentiableOn (by decide)).differentiableAt
      (isOpen_ball.mem_nhds hx1)
  norm_fderiv_unitGrad_p_le i x hx := by
    rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right] at hx
    have hsub : Metric.closedBall (0 : SAME2) samZeta ⊆ Metric.ball (0 : SAME2) 1 := by
      intro w hw; rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]; linarith [samZeta_bounds.2]
    have hcont : ContinuousOn (fun z : SAME2 ↦ ‖fderiv ℝ (samUnitGrad i) z‖)
        (Metric.closedBall (0 : SAME2) samZeta) :=
      (((contDiffOn_samUnitGrad i).continuousOn_fderiv_of_isOpen isOpen_ball
        (by simp)).mono hsub).norm
    have hbdd : BddAbove ((fun z : SAME2 ↦ ‖fderiv ℝ (samUnitGrad i) z‖) ''
        Metric.closedBall (0 : SAME2) samZeta) :=
      (isCompact_closedBall (0 : SAME2) samZeta).bddAbove_image hcont
    have hmem : x ∈ Metric.closedBall (0 : SAME2) samZeta :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.le)
    have hle := le_csSup hbdd ⟨x, hmem, rfl⟩
    fin_cases i
    · exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma exp_one_le_three_aux : Real.exp (1 : ℝ) ≤ 3 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
  rw [hf3, hf4, hf5] at h
  have ha : |(1 : ℝ)| = 1 := abs_one
  rw [ha] at h
  linarith [(abs_le.mp h).2]

private lemma samX0_step_exit :
    let x1 := samX0 - (1 / samHessBound) • gradient samF samX0
    (13 ≤ ‖gradient samF samX0‖ ^ 2) ∧
      (∀ i : Fin 2, gradient (samFi i) samX0 ≠ 0) ∧
      ForwardCone x1 := by
  have hb : 3000 ≤ samHessBound := samHessBound_ge_3000
  have hb2_pos : 0 < samHessBound ^ 2 := by positivity
  set r0 := 1 - 1 / samHessBound ^ 2
  have h100 : 1 / samHessBound ^ 2 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hb2_pos (by norm_num)]; nlinarith only [hb]
  have hr0_lo : 99 / 100 ≤ r0 := by dsimp [r0]; linarith only [h100]
  have hr0_lt : r0 < 1 := by
    have h0_pos : 0 < 1 / samHessBound ^ 2 := by positivity
    dsimp [r0]; linarith only [h0_pos]
  have hnorm : ‖samX0‖ = r0 := samX0_norm_eq
  have hnorm_sq : ‖samX0‖ ^ 2 = r0 ^ 2 := by rw [hnorm]
  have hlo : 60 / 100 < ‖samX0‖ ^ 2 := by rw [hnorm_sq]; nlinarith only [hr0_lo]
  have hhi : ‖samX0‖ ^ 2 < 1 := by rw [hnorm_sq]; nlinarith only [hr0_lo, hr0_lt]
  have hx0_c : samX0.ofLp 0 = (4 / 5 : ℝ) * r0 ∧ samX0.ofLp 1 = (3 / 5 : ℝ) * r0 := by
    simp only [samX0, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, r0]
    exact ⟨by ring, by ring⟩
  have hcos : (68 / 100 : ℝ) * ‖samX0‖ < samX0.ofLp 0 := by
    rw [hnorm, hx0_c.1]; linarith only [hr0_lo]
  obtain ⟨hfi, hgrad⟩ := samF_cone_in_grad hlo hhi hcos
  set Q := samX0.ofLp 0 ^ 2 + 11 * samX0.ofLp 1 ^ 2
  set e := Real.exp (-‖samX0‖ ^ 2)
  set u := samUExact samX0
  have hQ_eq : Q = (23 / 5 : ℝ) * r0 ^ 2 := by
    dsimp [Q]; rw [hx0_c.1, hx0_c.2]; ring
  have hr0_sq_lo : (99 / 100 : ℝ) ^ 2 ≤ r0 ^ 2 := by nlinarith only [hr0_lo]
  have hr0_sq_hi : r0 ^ 2 ≤ 1 := by nlinarith only [hr0_lo, hr0_lt]
  have hQ_bnd : 45 / 10 ≤ Q ∧ Q ≤ 46 / 10 := by
    rw [hQ_eq]; constructor <;> nlinarith only [hr0_sq_lo, hr0_sq_hi]
  have he_bnd : 1 / 3 ≤ e ∧ e ≤ 1 := by
    dsimp [e]
    constructor
    · have hexp_le : Real.exp (‖samX0‖ ^ 2) ≤ 3 :=
        (Real.exp_le_exp.mpr hhi.le).trans exp_one_le_three_aux
      rw [Real.exp_neg, ← one_div]
      exact (one_div_le_one_div_of_le (Real.exp_pos _) hexp_le).trans' (by norm_num)
    · exact Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg ‖samX0‖])
  have hu_eq : u = Q * e := by
    dsimp [u, Q, e]; rw [samUExact_def, norm_sq_E2]
  have hu_lo : 3 / 2 ≤ u := by rw [hu_eq]; nlinarith only [hQ_bnd.1, he_bnd.1]
  have hu_hi : u ≤ 46 / 10 := by rw [hu_eq]; nlinarith only [hQ_bnd.2, he_bnd.2]
  have hg_sq : 13 ≤ ‖gradient samF samX0‖ ^ 2 := by
    rw [norm_sq_E2, hgrad]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hue : 1 / 2 ≤ u * e := by nlinarith only [hu_lo, he_bnd.1]
    have hcoeff : 1 ≤ 4 * (u * e) ^ 2 := by nlinarith only [hue]
    have hq0 : (35 / 10 : ℝ) ^ 2 ≤ (1 - Q) ^ 2 := by nlinarith only [hQ_bnd.1]
    have hq1 : (64 / 10 : ℝ) ^ 2 ≤ (11 - Q) ^ 2 := by nlinarith only [hQ_bnd.2]
    have hx0_sq : (4 / 5 : ℝ) ^ 2 * (99 / 100 : ℝ) ^ 2 ≤ samX0.ofLp 0 ^ 2 := by
      rw [hx0_c.1]; nlinarith only [hr0_sq_lo]
    have hx1_sq : (3 / 5 : ℝ) ^ 2 * (99 / 100 : ℝ) ^ 2 ≤ samX0.ofLp 1 ^ 2 := by
      rw [hx0_c.2]; nlinarith only [hr0_sq_lo]
    have hterm0 : (35 / 10 : ℝ) ^ 2 * ((4 / 5 : ℝ) ^ 2 * (99 / 100 : ℝ) ^ 2) ≤
        samX0.ofLp 0 ^ 2 * (1 - Q) ^ 2 := by
      rw [mul_comm (samX0.ofLp 0 ^ 2)]
      exact mul_le_mul hq0 hx0_sq (by positivity) (by positivity)
    have hterm1 : (64 / 10 : ℝ) ^ 2 * ((3 / 5 : ℝ) ^ 2 * (99 / 100 : ℝ) ^ 2) ≤
        samX0.ofLp 1 ^ 2 * (11 - Q) ^ 2 := by
      rw [mul_comm (samX0.ofLp 1 ^ 2)]
      exact mul_le_mul hq1 hx1_sq (by positivity) (by positivity)
    have hinner : 13 ≤ samX0.ofLp 0 ^ 2 * (1 - Q) ^ 2 + samX0.ofLp 1 ^ 2 * (11 - Q) ^ 2 := by
      linarith only [hterm0, hterm1]
    calc 13 ≤ 1 * (samX0.ofLp 0 ^ 2 * (1 - Q) ^ 2 + samX0.ofLp 1 ^ 2 * (11 - Q) ^ 2) := by
          linarith only [hinner]
      _ ≤ 4 * (u * e) ^ 2 *
          (samX0.ofLp 0 ^ 2 * (1 - Q) ^ 2 + samX0.ofLp 1 ^ 2 * (11 - Q) ^ 2) := by
          exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (2 * u * samX0.ofLp 0 * (1 - Q) * e) ^ 2 +
          (2 * u * samX0.ofLp 1 * (11 - Q) * e) ^ 2 := by ring
  have hne : ∀ i : Fin 2, gradient (samFi i) samX0 ≠ 0 := fun i h0 ↦ by
    rw [hfi i] at h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hg_sq; linarith only [hg_sq]
  refine ⟨hg_sq, hne, ?_, ?_⟩
  · have h_in : ⟪samX0, gradient samF samX0⟫ = 2 * u ^ 2 * (1 - ‖samX0‖ ^ 2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, hgrad]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : 2 * u * samX0.ofLp 0 * (1 - Q) * e * samX0.ofLp 0 +
          2 * u * samX0.ofLp 1 * (11 - Q) * e * samX0.ofLp 1 =
          2 * u * (Q * e) * (1 - (samX0.ofLp 0 ^ 2 + samX0.ofLp 1 ^ 2)) := by
        dsimp [Q]; ring
      rw [← hu_eq, ← norm_sq_E2] at hid
      have hid2 : 2 * u * u * (1 - ‖samX0‖ ^ 2) = 2 * u ^ 2 * (1 - ‖samX0‖ ^ 2) := by ring
      linarith only [hid, hid2]
    have hnorm_sub : ‖samX0 - (1 / samHessBound) • gradient samF samX0‖ ^ 2 =
        ‖samX0‖ ^ 2 - (2 / samHessBound) * ⟪samX0, gradient samF samX0⟫ +
          (1 / samHessBound ^ 2) * ‖gradient samF samX0‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / samHessBound)]
      ring
    have hin_ub :
        (2 / samHessBound) * ⟪samX0, gradient samF samX0⟫ ≤ 1 / (10 * samHessBound ^ 2) := by
      rw [h_in, hnorm_sq]
      have h1mr : 1 - r0 ^ 2 ≤ 2 / samHessBound ^ 2 := by
        dsimp [r0]
        have : 0 ≤ (1 / samHessBound ^ 2) ^ 2 := sq_nonneg _
        linarith only [this, show 1 - (1 - 1 / samHessBound ^ 2) ^ 2 =
          2 / samHessBound ^ 2 - (1 / samHessBound ^ 2) ^ 2 by ring]
      have hu2 : u ^ 2 ≤ 25 := by nlinarith only [hu_lo, hu_hi]
      have h2u : 2 * u ^ 2 ≤ 50 := by linarith only [hu2]
      have h1mr_nn : 0 ≤ 1 - r0 ^ 2 := by nlinarith only [hr0_lo, hr0_lt]
      have h1 : 2 * u ^ 2 * (1 - r0 ^ 2) ≤ 100 / samHessBound ^ 2 := by
        calc 2 * u ^ 2 * (1 - r0 ^ 2) ≤ 50 * (2 / samHessBound ^ 2) :=
              mul_le_mul h2u h1mr h1mr_nn (by norm_num)
          _ = 100 / samHessBound ^ 2 := by ring
      have h2 : (2 / samHessBound) * (100 / samHessBound ^ 2) ≤ 1 / (10 * samHessBound ^ 2) := by
        rw [show (2 / samHessBound) * (100 / samHessBound ^ 2) =
            200 / (samHessBound * samHessBound ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hb, hb2_pos]
      calc (2 / samHessBound) * (2 * u ^ 2 * (1 - r0 ^ 2))
          ≤ (2 / samHessBound) * (100 / samHessBound ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 / (10 * samHessBound ^ 2) := h2
    have hr2_lb : 1 - 2 / samHessBound ^ 2 ≤ ‖samX0‖ ^ 2 := by
      rw [hnorm_sq]; dsimp [r0]
      have hid : (1 - 1 / samHessBound ^ 2) ^ 2 =
          1 - 2 / samHessBound ^ 2 + (1 / samHessBound ^ 2) ^ 2 := by ring
      linarith only [hid, sq_nonneg (1 / samHessBound ^ 2)]
    rw [hnorm_sub]
    have hcomp : 1 + 10 / samHessBound ^ 2 ≤
        (1 - 2 / samHessBound ^ 2) - 1 / (10 * samHessBound ^ 2) + 13 / samHessBound ^ 2 := by
      rw [show (1 - 2 / samHessBound ^ 2) - 1 / (10 * samHessBound ^ 2) + 13 / samHessBound ^ 2 =
          1 + 109 * (1 / (10 * samHessBound ^ 2)) by ring,
        show 1 + 10 / samHessBound ^ 2 = 1 + 100 * (1 / (10 * samHessBound ^ 2)) by ring]
      linarith only [show (0 : ℝ) < 1 / (10 * samHessBound ^ 2) by positivity]
    have hgrad_sc :
        13 / samHessBound ^ 2 ≤ (1 / samHessBound ^ 2) * ‖gradient samF samX0‖ ^ 2 := by
      rw [show 13 / samHessBound ^ 2 = (1 / samHessBound ^ 2) * 13 by ring]
      exact mul_le_mul_of_nonneg_left hg_sq (by positivity)
    linarith only [hr2_lb, hin_ub, hcomp, hgrad_sc]
  · set a : ℝ := 1 - 2 * u * (1 - Q) * e / samHessBound
    set b : ℝ := 1 - 2 * u * (11 - Q) * e / samHessBound
    have hu_nn : 0 ≤ u := by linarith only [hu_lo]
    have he_nn : 0 ≤ e := by linarith only [he_bnd.1]
    have ha_ge : 1 ≤ a := by
      dsimp [a]
      have hq_nn : 0 ≤ Q - 1 := by linarith only [hQ_bnd.1]
      have hpos : 0 ≤ 2 * u * (Q - 1) * e := by positivity
      have hneg : 2 * u * (1 - Q) * e ≤ 0 := by linarith only [hpos]
      have hd : 2 * u * (1 - Q) * e / samHessBound ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hneg (by linarith only [hb])
      linarith only [hd]
    have hb_bounds : 0 < b ∧ b ≤ 1 := by
      dsimp [b]
      have hq_nn : 0 ≤ 11 - Q := by linarith only [hQ_bnd.2]
      have hpos : 0 ≤ 2 * u * (11 - Q) * e := by positivity
      have hq_hi : 11 - Q ≤ 65 / 10 := by linarith only [hQ_bnd.1]
      have h1 : 2 * u * (11 - Q) ≤ 2 * (46 / 10) * (65 / 10) := by
        nlinarith only [hu_hi, hu_nn, hq_hi, hq_nn]
      have hhi_p : 2 * u * (11 - Q) * e ≤ 65 := by nlinarith only [h1, he_bnd.2, he_nn]
      have hd_le : 2 * u * (11 - Q) * e / samHessBound < 1 := by
        rw [div_lt_one (by linarith only [hb])]; linarith only [hb, hhi_p]
      have hd_nn : 0 ≤ 2 * u * (11 - Q) * e / samHessBound :=
        div_nonneg hpos (by linarith only [hb])
      exact ⟨by linarith only [hd_le], by linarith only [hd_nn]⟩
    have hc_eq : (samX0 - (1 / samHessBound) • gradient samF samX0).ofLp 0 = a * samX0.ofLp 0 ∧
        (samX0 - (1 / samHessBound) • gradient samF samX0).ofLp 1 = b * samX0.ofLp 1 := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad,
        Matrix.cons_val_zero, Matrix.cons_val_one, a, b]
      exact ⟨by ring, by ring⟩
    set x1 := samX0 - (1 / samHessBound) • gradient samF samX0
    have hx1_0_nn : 0 ≤ x1.ofLp 0 := by
      have hx0_nn : 0 ≤ samX0.ofLp 0 := by rw [hx0_c.1]; nlinarith only [hr0_lo]
      rw [hc_eq.1]; nlinarith only [ha_ge, hx0_nn]
    have hsq_in : (70 / 100 : ℝ) ^ 2 * ‖x1‖ ^ 2 ≤ x1.ofLp 0 ^ 2 := by
      rw [norm_sq_E2, hc_eq.1, hc_eq.2, hx0_c.1, hx0_c.2]
      have hba : b ^ 2 ≤ a ^ 2 := by nlinarith only [ha_ge, hb_bounds.1, hb_bounds.2]
      have hsum : b ^ 2 * ((3 / 5 : ℝ) * r0) ^ 2 ≤ a ^ 2 * ((3 / 5 : ℝ) * r0) ^ 2 :=
        mul_le_mul_of_nonneg_right hba (sq_nonneg _)
      have hid1 : (70 / 100 : ℝ) ^ 2 * (a ^ 2 * ((4 / 5 : ℝ) * r0) ^ 2 +
          a ^ 2 * ((3 / 5 : ℝ) * r0) ^ 2) = (49 / 100 : ℝ) * (a ^ 2 * r0 ^ 2) := by ring
      have hid2 : a ^ 2 * ((4 / 5 : ℝ) * r0) ^ 2 = (64 / 100 : ℝ) * (a ^ 2 * r0 ^ 2) := by ring
      have ha2r2_nn : 0 ≤ a ^ 2 * r0 ^ 2 := by positivity
      nlinarith only [hsum, hid1, hid2, ha2r2_nn]
    have hsqrt_le := Real.sqrt_le_sqrt hsq_in
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hsqrt_le
    exact hsqrt_le

private lemma cone_scale_preserve {z w : SAME2} {a b : ℝ} (ha : 0 < a) (hb_nn : 0 ≤ b)
    (hba : b ≤ a) (h0_nn : 0 ≤ z.ofLp 0) (hc : (70 / 100 : ℝ) * ‖z‖ ≤ z.ofLp 0)
    (hw0 : w.ofLp 0 = a * z.ofLp 0) (hw1 : w.ofLp 1 = b * z.ofLp 1) :
    (70 / 100 : ℝ) * ‖w‖ ≤ w.ofLp 0 := by
  have hb_sq : b ^ 2 ≤ a ^ 2 := by nlinarith only [ha, hb_nn, hba]
  have hzc : (49 / 100 : ℝ) * ‖z‖ ^ 2 ≤ z.ofLp 0 ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hc 2
    nlinarith only [h1]
  have hz_xy : (49 / 100 : ℝ) * z.ofLp 1 ^ 2 ≤ (51 / 100 : ℝ) * z.ofLp 0 ^ 2 := by
    rw [norm_sq_E2] at hzc; linarith only [hzc]
  have hw_in : (70 / 100 : ℝ) ^ 2 * ‖w‖ ^ 2 ≤ w.ofLp 0 ^ 2 := by
    rw [norm_sq_E2, hw0, hw1]
    have h1 : (49 / 100 : ℝ) * (b ^ 2 * z.ofLp 1 ^ 2) ≤
        (49 / 100 : ℝ) * (a ^ 2 * z.ofLp 1 ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb_sq (sq_nonneg _)) (by norm_num)
    nlinarith only [h1, mul_le_mul_of_nonneg_left hz_xy (sq_nonneg a)]
  have hw0_nn : 0 ≤ w.ofLp 0 := by rw [hw0]; positivity
  have hsqrt := Real.sqrt_le_sqrt hw_in
  rwa [Real.sqrt_sq hw0_nn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

private noncomputable def samBMax : ℝ :=
  min (1 / 1000) (1 / (20 * samHessBound ^ 2))

private lemma samBMax_pos : 0 < samBMax :=
  lt_min (by norm_num) (by have := samHessBound_ge_3000; positivity)

private lemma forwardCone_samStep_invariant {z : SAME2} (hz : ForwardCone z)
    {η ρ eps0 : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρ_le : ρ ≤ samBMax)
    (heps0 : 0 < eps0) (heps0_le : eps0 ≤ samBMax)
    (sample : Fin 2 × ℝ) (hσ : sample.2 ∈ ({-1, 1} : Set ℝ)) :
    (∀ i : Fin 2, gradient (samFi i) z ≠ 0) ∧
      ForwardCone (samStep samF samFi η (1 / samHessBound) ρ eps0 z sample) := by
  have hb : 3000 ≤ samHessBound := samHessBound_ge_3000
  have hb2_pos : 0 < samHessBound ^ 2 := by positivity
  have hz1_sq : 1 < ‖z‖ ^ 2 := by
    have : (0 : ℝ) < 10 / samHessBound ^ 2 := by positivity
    linarith only [hz.1, this]
  have hz_pos : 0 < ‖z‖ := by nlinarith only [hz1_sq, norm_nonneg z]
  have hz0_nn : 0 ≤ z.ofLp 0 := by nlinarith only [hz.2, hz_pos]
  have hcos68 : (68 / 100 : ℝ) * ‖z‖ < z.ofLp 0 := by nlinarith only [hz.2, hz_pos]
  have hcos50 : (50 / 100 : ℝ) * ‖z‖ < z.ofLp 0 := by nlinarith only [hz.2, hz_pos]
  by_cases hmid : ‖z‖ ^ 2 ≤ 190 / 100
  · obtain ⟨hfi, ⟨c0, c1, hc0, hc1, hc01, hgrad⟩, hin⟩ :=
      samF_cone_mid_grad hz1_sq.le hmid hcos68
    have hin_lb := hin hz.1
    have hz_lt2 : ‖z‖ < 2 := by nlinarith only [hmid, norm_nonneg z]
    have hcs : -⟪z, gradient samF z⟫ ≤ ‖z‖ * ‖gradient samF z‖ := by
      simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-z) (gradient samF z)
    have hgrad_gt : eps0 < ‖gradient samF z‖ := by
      have hbmax_le : samBMax ≤ 1 / (20 * samHessBound ^ 2) := min_le_right _ _
      have h20 : (1 / (10 * samHessBound ^ 2) : ℝ) = 2 * (1 / (20 * samHessBound ^ 2)) := by ring
      have h1 : 1 / (20 * samHessBound ^ 2) < ‖gradient samF z‖ := by
        have h1_pos : (0 : ℝ) < 1 / (20 * samHessBound ^ 2) := by positivity
        by_contra hle
        rw [not_lt] at hle
        have hlt : ‖z‖ * ‖gradient samF z‖ < 2 * (1 / (20 * samHessBound ^ 2)) :=
          calc ‖z‖ * ‖gradient samF z‖ ≤ ‖z‖ * (1 / (20 * samHessBound ^ 2)) :=
                mul_le_mul_of_nonneg_left hle (norm_nonneg _)
            _ < 2 * (1 / (20 * samHessBound ^ 2)) :=
                mul_lt_mul_of_pos_right hz_lt2 h1_pos
        linarith only [hin_lb, hcs, h20, hlt]
      linarith only [heps0_le, hbmax_le, h1]
    have hne : ∀ i : Fin 2, gradient (samFi i) z ≠ 0 := fun i h0 ↦ by
      rw [hfi i] at h0; rw [h0, norm_zero] at hgrad_gt; linarith only [heps0, hgrad_gt]
    refine ⟨hne, ?_⟩
    rw [samStep_of_gt hgrad_gt]
    set z' := z - (1 / samHessBound) • gradient samF z
    have hnorm_sq' : ‖z‖ ^ 2 ≤ ‖z'‖ ^ 2 := by
      dsimp [z']
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / samHessBound)]
      have hin_pos : 0 < -⟪z, gradient samF z⟫ := by
        have h10 : (0 : ℝ) < 1 / (10 * samHessBound ^ 2) := by positivity
        linarith only [hin_lb, h10]
      have h2_pos : 0 < (2 / samHessBound) * (-⟪z, gradient samF z⟫) :=
        mul_pos (by positivity) hin_pos
      have heq : ‖z‖ ^ 2 - 2 * (1 / samHessBound * ⟪z, gradient samF z⟫) +
          (1 / samHessBound * ‖gradient samF z‖) ^ 2 =
          ‖z‖ ^ 2 + (2 / samHessBound) * (-⟪z, gradient samF z⟫) +
          (1 / samHessBound * ‖gradient samF z‖) ^ 2 := by ring
      rw [heq]
      nlinarith only [h2_pos, sq_nonneg (1 / samHessBound * ‖gradient samF z‖)]
    refine ⟨hz.1.trans hnorm_sq', ?_⟩
    set a := 1 - c0 / samHessBound
    set b := 1 - c1 / samHessBound
    have ha_pos : 0 < a := by
      dsimp [a]
      have : c0 / samHessBound ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith only [hb])]; linarith only [(abs_le.mp hc0).2]
      linarith only [this]
    have hb_nn : 0 ≤ b := by
      dsimp [b]
      have : c1 / samHessBound ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith only [hb])]; linarith only [(abs_le.mp hc1).2]
      linarith only [this]
    have hba : b ≤ a := by
      dsimp [a, b]
      linarith only [div_le_div_of_nonneg_right hc01 (by linarith only [hb] : 0 ≤ samHessBound)]
    have hw0 : z'.ofLp 0 = a * z.ofLp 0 := by
      simp only [z', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad,
        Matrix.cons_val_zero, a]; ring
    have hw1 : z'.ofLp 1 = b * z.ofLp 1 := by
      simp only [z', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad,
        Matrix.cons_val_one, Matrix.cons_val_zero, b]; ring
    exact cone_scale_preserve ha_pos hb_nn hba hz0_nn hz.2 hw0 hw1
  · have hrad : 180 / 100 < ‖z‖ ^ 2 := by linarith only [not_le.mp hmid]
    obtain ⟨hfi, hgrad⟩ := samF_rad_out_grad hrad hcos50
    have htl := samTl_bounds_out z
    have hs_pos : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    set cz : ℝ := (1 / 20 : ℝ) * samTl z / (Real.sqrt (1 + ‖z‖ ^ 2)) ^ 3
    have hcz_pos : 0 < cz := div_pos (by linarith only [htl.1]) (pow_pos hs_pos 3)
    have hgrad_cz : gradient samF z = (-cz) • z := by
      rw [hgrad]; dsimp [cz]; congr 1; ring
    have hne : ∀ i : Fin 2, gradient (samFi i) z ≠ 0 := fun i h0 ↦ by
      rw [hfi i, hgrad_cz, smul_eq_zero] at h0
      rcases h0 with h_c | h_z
      · linarith only [hcz_pos, h_c]
      · rw [h_z, norm_zero] at hz_pos; exact lt_irrefl 0 hz_pos
    refine ⟨hne, ?_⟩
    have hstep_scale : ∃ α : ℝ, 0 < α ∧
        samStep samF samFi η (1 / samHessBound) ρ eps0 z sample = (1 + α) • z := by
      by_cases hle : ‖gradient samF z‖ ≤ eps0
      · rw [samStep_of_le hle]
        have hgi : gradient (samFi sample.1) z = (-cz) • z := by rw [hfi, hgrad_cz]
        have hdir : (‖gradient (samFi sample.1) z‖⁻¹) • gradient (samFi sample.1) z =
            (-‖z‖⁻¹) • z := by
          rw [hgi, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hcz_pos, smul_smul,
            mul_inv_rev]
          have : ((‖z‖⁻¹ * cz⁻¹) * -cz) = -‖z‖⁻¹ := by field_simp [hcz_pos.ne']
          rw [this]
        set y := z + (ρ * sample.2) •
          ((‖gradient (samFi sample.1) z‖⁻¹) • gradient (samFi sample.1) z)
        set μ := 1 - (ρ * sample.2) / ‖z‖
        have hy_eq : y = μ • z := by
          dsimp [y, μ]; rw [hdir, smul_smul]; module
        have hσ_abs : |sample.2| ≤ 1 := by
          rcases hσ with h | h <;> rw [h] <;> norm_num
        have hρ_1000 : ρ ≤ 1 / 1000 := hρ_le.trans (min_le_left _ _)
        have hμ_lo : 99 / 100 < μ := by
          have h1 : |ρ * sample.2| ≤ 1 / 1000 := by
            rw [abs_mul]; nlinarith only [hρ, hρ_1000, hσ_abs, abs_of_pos hρ]
          have h2 : (ρ * sample.2) / ‖z‖ ≤ 1 / 1000 := by
            rw [div_le_iff₀ hz_pos]
            have h1_le : 1 ≤ ‖z‖ := by nlinarith only [hz1_sq, norm_nonneg z]
            linarith only [(abs_le.mp h1).2, h1_le]
          dsimp [μ]; linarith only [h2]
        have hy_rad : 180 / 100 < ‖y‖ ^ 2 := by
          rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hμ_lo]), mul_pow]
          have h19 : 190 / 100 < ‖z‖ ^ 2 := not_le.mp hmid
          nlinarith only [hμ_lo, h19, sq_nonneg ‖z‖]
        have hy_cos : (50 / 100 : ℝ) * ‖y‖ < y.ofLp 0 := by
          rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hμ_lo]),
            PiLp.smul_apply, smul_eq_mul]
          nlinarith only [hμ_lo, hcos50]
        obtain ⟨hfiy, hgrady⟩ := samF_rad_out_grad hy_rad hy_cos
        have hproj0 : projPerp (gradient samF z) (gradient (samFi sample.1) y) = 0 := by
          rw [hfiy, hgrady, hy_eq, smul_smul, hgrad_cz]
          set ctop : ℝ :=
            -(1 / 20 : ℝ) * samTl (μ • z) / (Real.sqrt (1 + ‖μ • z‖ ^ 2)) ^ 3 * μ
          set k := ctop / (-cz)
          have hkeq : ctop • z = k • ((-cz) • z) := by
            rw [smul_smul]; dsimp [k]; congr 1; field_simp [hcz_pos.ne']
          rw [hkeq, projPerp_smul, projPerp_self, smul_zero]
        refine ⟨η * cz, mul_pos hη hcz_pos, ?_⟩
        change z - η • (gradient samF z +
          projPerp (gradient samF z) (gradient (samFi sample.1) y)) = _
        rw [hproj0, add_zero, hgrad_cz]
        module
      · rw [samStep_of_gt (not_le.mp hle), hgrad_cz]
        refine ⟨cz / samHessBound, div_pos hcz_pos (by linarith only [hb]), ?_⟩
        module
    rcases hstep_scale with ⟨α, hα_pos, hstep_eq⟩
    rw [hstep_eq]
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hα_pos])]
      have hle : ‖z‖ ≤ (1 + α) * ‖z‖ := by nlinarith only [hα_pos, norm_nonneg z]
      have hsq := pow_le_pow_left₀ (norm_nonneg z) hle 2
      linarith only [hz.1, hsq]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hα_pos]),
        PiLp.smul_apply, smul_eq_mul]
      nlinarith only [hα_pos, hz.2]

private lemma not_isGradientFlowLimit_of_forwardCone {x xStar : SAME2} (hx : ForwardCone x) :
    ¬ IsGradientFlowLimit samF x xStar := by
  rintro ⟨γ, hγ0, hγ_ode, hγ_lim⟩
  have hγ_cont : ContinuousOn γ (Ici 0) := fun t ht ↦
    (hγ_ode t ht).continuousAt.continuousWithinAt
  have hb : 3000 ≤ samHessBound := samHessBound_ge_3000
  have hb2_pos : 0 < samHessBound ^ 2 := by positivity
  let U : Set SAME2 := {w : SAME2 | 1 + 5 / samHessBound ^ 2 < ‖w‖ ^ 2 ∧
    (69 / 100 : ℝ) * ‖w‖ < w.ofLp 0}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_norm.pow 2)).inter
      (isOpen_lt (continuous_const.mul continuous_norm)
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous))
  have hx_U : x ∈ U := by
    have h5 : 10 / samHessBound ^ 2 = 2 * (5 / samHessBound ^ 2) := by ring
    have h5_pos : (0 : ℝ) < 5 / samHessBound ^ 2 := by positivity
    have h1 : 1 + 5 / samHessBound ^ 2 < ‖x‖ ^ 2 := by linarith only [hx.1, h5, h5_pos]
    have h0 : 0 < ‖x‖ := by nlinarith only [h1, h5_pos, norm_nonneg x]
    exact ⟨h1, by nlinarith only [hx.2, h0]⟩
  have h_inU : ∀ t ≥ 0, γ t ∈ U := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨T, hT0, hT⟩
    let K : Set ℝ := Icc 0 T ∩ (γ ⁻¹' Uᶜ)
    have hK_ne : K.Nonempty := ⟨T, ⟨⟨hT0, le_rfl⟩, hT⟩⟩
    have hK_closed : IsClosed K :=
      (hγ_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        hU_open.isClosed_compl
    have hK_cp : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed inter_subset_left
    let t0 := sInf K
    have ht0_mem : t0 ∈ K := hK_cp.sInf_mem hK_ne
    have ht0_ge0 : 0 ≤ t0 := ht0_mem.1.1
    have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_ge0 fun h0 ↦ by
      have hmem : ¬ γ t0 ∈ U := ht0_mem.2
      rw [← h0, hγ0] at hmem
      exact hmem hx_U
    have ht0_in : ∀ s ∈ Ico 0 t0, γ s ∈ U := fun s hs ↦ by
      by_contra hnot_s
      have hmem : s ∈ K := ⟨⟨hs.1, hs.2.le.trans ht0_mem.1.2⟩, hnot_s⟩
      exact absurd (csInf_le hK_cp.bddBelow hmem) (not_le.mpr hs.2)
    have h_bar : ∀ s ∈ Icc 0 t0, 1 + 5 / samHessBound ^ 2 ≤ ‖γ s‖ ^ 2 ∧
        (69 / 100 : ℝ) * ‖γ s‖ ≤ (γ s).ofLp 0 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hlim : Tendsto γ (𝓝[<] t0) (𝓝 (γ t0)) :=
          (hγ_ode t0 ht0_ge0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hIoo : Ioo (0 : ℝ) t0 ∈ 𝓝[<] t0 := Ioo_mem_nhdsLT ht0_pos
        have hr2_le : 1 + 5 / samHessBound ^ 2 ≤ ‖γ t0‖ ^ 2 := by
          refine ge_of_tendsto (hlim.norm.pow 2) ?_
          filter_upwards [hIoo] with u hu
          exact (ht0_in u ⟨hu.1.le, hu.2⟩).1.le
        have hcos_le : (69 / 100 : ℝ) * ‖γ t0‖ ≤ (γ t0).ofLp 0 := by
          refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hlim.norm)
            ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.tendsto.comp hlim) ?_
          filter_upwards [hIoo] with u hu
          exact (ht0_in u ⟨hu.1.le, hu.2⟩).2.le
        exact ⟨hr2_le, hcos_le⟩
      · have hsU := ht0_in s ⟨hs.1, hlt⟩
        exact ⟨hsU.1.le, hsU.2.le⟩
    have h_cone_ok : ∀ s ∈ Icc 0 t0,
        1 < ‖γ s‖ ^ 2 ∧ (68 / 100 : ℝ) * ‖γ s‖ < (γ s).ofLp 0 ∧ 0 < (γ s).ofLp 0 := fun s hs ↦ by
      have ⟨hb1, hb2⟩ := h_bar s hs
      have h5_pos : (0 : ℝ) < 5 / samHessBound ^ 2 := by positivity
      have h1 : 1 < ‖γ s‖ ^ 2 := by linarith only [hb1, h5_pos]
      have hpos : 0 < ‖γ s‖ := by nlinarith only [h1, norm_nonneg (γ s)]
      have h2 : (68 / 100 : ℝ) * ‖γ s‖ < (γ s).ofLp 0 := by nlinarith only [hb2, hpos]
      exact ⟨h1, h2, by nlinarith only [h2, hpos]⟩
    have h_mono : MonotoneOn (fun s : ℝ ↦ ‖γ s‖ ^ 2) (Icc 0 t0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
        ((hγ_cont.mono Icc_subset_Ici_self).norm.pow 2) ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ ((hγ_ode s hs.1.le).norm_sq).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [((hγ_ode s hs.1.le).norm_sq).deriv]
        have ⟨h1, h2, _⟩ := h_cone_ok s ⟨hs.1.le, hs.2.le⟩
        have hpos : 0 < ‖γ s‖ := by nlinarith only [h1, norm_nonneg (γ s)]
        have hin := samF_cone_inner_neg h1 (by nlinarith only [h2, hpos])
        rw [inner_neg_right]; linarith only [hin]
    have h_grad_diag : ∀ w : SAME2, 1 < ‖w‖ ^ 2 → (68 / 100 : ℝ) * ‖w‖ < w.ofLp 0 →
        ∃ c0 c1 : ℝ, c0 ≤ c1 ∧ gradient samF w = !₂[c0 * w.ofLp 0, c1 * w.ofLp 1] :=
      fun w hw1 hw2 ↦ by
        have hw_pos : 0 < ‖w‖ := by nlinarith only [hw1, norm_nonneg w]
        by_cases hmid : ‖w‖ ^ 2 ≤ 190 / 100
        · obtain ⟨_, ⟨c0, c1, _, _, hc01, hg⟩, _⟩ := samF_cone_mid_grad hw1.le hmid hw2
          exact ⟨c0, c1, hc01, hg⟩
        · obtain ⟨_, hg⟩ := samF_rad_out_grad (x := w)
            (by linarith only [not_le.mp hmid]) (by nlinarith only [hw2, hw_pos])
          set c := -(1 / 20 : ℝ) * samTl w / (Real.sqrt (1 + ‖w‖ ^ 2)) ^ 3
          refine ⟨c, c, le_rfl, ?_⟩
          rw [hg]; ext i; fin_cases i <;> simp [c]
    have h_cont_ratio : ContinuousOn (fun s : ℝ ↦ (γ s).ofLp 1 ^ 2 / (γ s).ofLp 0 ^ 2)
        (Icc 0 t0) := by
      have hc0 : ContinuousOn (fun s : ℝ ↦ (γ s).ofLp 0 ^ 2) (Icc 0 t0) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn
          (hγ_cont.mono Icc_subset_Ici_self)).pow 2)
      have hc1 : ContinuousOn (fun s : ℝ ↦ (γ s).ofLp 1 ^ 2) (Icc 0 t0) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn
          (hγ_cont.mono Icc_subset_Ici_self)).pow 2)
      exact hc1.div hc0 fun s hs h0 ↦ by
        have hpos := (h_cone_ok s hs).2.2
        rw [sq_eq_zero_iff] at h0; linarith only [hpos, h0]
    have h_deriv_ratio : ∀ s ∈ Ioo 0 t0,
        HasDerivAt (fun u : ℝ ↦ (γ u).ofLp 1 ^ 2 / (γ u).ofLp 0 ^ 2)
          ((2 * (γ s).ofLp 1 * (-gradient samF (γ s)).ofLp 1 * (γ s).ofLp 0 ^ 2 -
            (γ s).ofLp 1 ^ 2 * (2 * (γ s).ofLp 0 * (-gradient samF (γ s)).ofLp 0)) /
            ((γ s).ofLp 0 ^ 2) ^ 2) s := fun s hs ↦ by
      have hd0 : HasDerivAt (fun u : ℝ ↦ (γ u).ofLp 0 ^ 2)
          (2 * (γ s).ofLp 0 * (-gradient samF (γ s)).ofLp 0) s := by
        have hp := ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivAt s
          (hγ_ode s hs.1.le)).pow 2
        refine hp.congr_deriv ?_
        simp only [Function.comp_def, PiLp.proj_apply]; ring
      have hd1 : HasDerivAt (fun u : ℝ ↦ (γ u).ofLp 1 ^ 2)
          (2 * (γ s).ofLp 1 * (-gradient samF (γ s)).ofLp 1) s := by
        have hp := ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivAt s
          (hγ_ode s hs.1.le)).pow 2
        refine hp.congr_deriv ?_
        simp only [Function.comp_def, PiLp.proj_apply]; ring
      have h0_ne : (γ s).ofLp 0 ^ 2 ≠ 0 :=
        pow_ne_zero 2 (h_cone_ok s ⟨hs.1.le, hs.2.le⟩).2.2.ne'
      exact hd1.div hd0 h0_ne
    have h_anti : AntitoneOn (fun s : ℝ ↦ (γ s).ofLp 1 ^ 2 / (γ s).ofLp 0 ^ 2) (Icc 0 t0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t0) h_cont_ratio ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (h_deriv_ratio s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(h_deriv_ratio s hs).deriv]
        have ⟨h1, h2, _⟩ := h_cone_ok s ⟨hs.1.le, hs.2.le⟩
        obtain ⟨c0, c1, hc01, hg⟩ := h_grad_diag (γ s) h1 h2
        have hg0 : (-gradient samF (γ s)).ofLp 0 = -c0 * (γ s).ofLp 0 := by
          simp [hg]
        have hg1 : (-gradient samF (γ s)).ofLp 1 = -c1 * (γ s).ofLp 1 := by
          simp [hg]
        rw [hg0, hg1]
        have hnum_eq : 2 * (γ s).ofLp 1 * (-c1 * (γ s).ofLp 1) * (γ s).ofLp 0 ^ 2 -
            (γ s).ofLp 1 ^ 2 * (2 * (γ s).ofLp 0 * (-c0 * (γ s).ofLp 0)) =
            2 * (γ s).ofLp 0 ^ 2 * (γ s).ofLp 1 ^ 2 * (c0 - c1) := by ring
        rw [hnum_eq]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc01)
    have ht0_r2 : 1 + 5 / samHessBound ^ 2 < ‖γ t0‖ ^ 2 := by
      have hm := h_mono ⟨le_rfl, ht0_ge0⟩ ⟨ht0_ge0, le_rfl⟩ ht0_ge0
      dsimp only at hm; rw [hγ0] at hm
      have h5 : 10 / samHessBound ^ 2 = 2 * (5 / samHessBound ^ 2) := by ring
      have h5_pos : (0 : ℝ) < 5 / samHessBound ^ 2 := by positivity
      linarith only [hx.1, hm, h5, h5_pos]
    have ht0_cos : (69 / 100 : ℝ) * ‖γ t0‖ < (γ t0).ofLp 0 := by
      have ha := h_anti ⟨le_rfl, ht0_ge0⟩ ⟨ht0_ge0, le_rfl⟩ ht0_ge0
      dsimp only at ha; rw [hγ0] at ha
      have hx0_pos : 0 < x.ofLp 0 := by
        have h10 : (0 : ℝ) < 10 / samHessBound ^ 2 := by positivity
        have hpos : 0 < ‖x‖ := by nlinarith only [hx.1, h10, norm_nonneg x]
        nlinarith only [hx.2, hpos]
      have hx_rat : x.ofLp 1 ^ 2 / x.ofLp 0 ^ 2 ≤ 51 / 49 := by
        have hx_sq : (49 / 100 : ℝ) * ‖x‖ ^ 2 ≤ x.ofLp 0 ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hx.2 2
          nlinarith only [this]
        rw [norm_sq_E2] at hx_sq
        rw [div_le_iff₀ (pow_pos hx0_pos 2)]
        linarith only [hx_sq]
      have ht0_0_pos : 0 < (γ t0).ofLp 0 := (h_cone_ok t0 ⟨ht0_ge0, le_rfl⟩).2.2
      have ht0_rat : (γ t0).ofLp 1 ^ 2 ≤ (51 / 49 : ℝ) * (γ t0).ofLp 0 ^ 2 := by
        have ht_le : (γ t0).ofLp 1 ^ 2 / (γ t0).ofLp 0 ^ 2 ≤ 51 / 49 := ha.trans hx_rat
        rwa [div_le_iff₀ (pow_pos ht0_0_pos 2)] at ht_le
      have h70_sq : (70 / 100 : ℝ) ^ 2 * ‖γ t0‖ ^ 2 ≤ (γ t0).ofLp 0 ^ 2 := by
        rw [norm_sq_E2]; linarith only [ht0_rat]
      have h70 : (70 / 100 : ℝ) * ‖γ t0‖ ≤ (γ t0).ofLp 0 := by
        have hsq := Real.sqrt_le_sqrt h70_sq
        rwa [Real.sqrt_sq ht0_0_pos.le, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hsq
      have hpos : 0 < ‖γ t0‖ := by
        have h1 := (h_cone_ok t0 ⟨ht0_ge0, le_rfl⟩).1
        nlinarith only [h1, norm_nonneg (γ t0)]
      linarith only [h70, hpos]
    exact absurd ⟨ht0_r2, ht0_cos⟩ ht0_mem.2
  have h_mono_all : MonotoneOn (fun t : ℝ ↦ ‖γ t‖ ^ 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hγ_cont.norm.pow 2) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ ((hγ_ode t ht.le).norm_sq).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [((hγ_ode t ht.le).norm_sq).deriv]
      have hu := h_inU t ht.le
      have h5_pos : (0 : ℝ) < 5 / samHessBound ^ 2 := by positivity
      have h1 : 1 < ‖γ t‖ ^ 2 := by linarith only [hu.1, h5_pos]
      have hpos : 0 < ‖γ t‖ := by nlinarith only [h1, norm_nonneg (γ t)]
      have hin := samF_cone_inner_neg h1 (by nlinarith only [hu.2, hpos])
      rw [inner_neg_right]; linarith only [hin]
  have h_all_cone : ∀ t ≥ 0, 1 + 10 / samHessBound ^ 2 ≤ ‖γ t‖ ^ 2 ∧
      (68 / 100 : ℝ) * ‖γ t‖ < (γ t).ofLp 0 := fun t ht ↦ by
    have hm := h_mono_all (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
    dsimp only at hm; rw [hγ0] at hm
    have hu := h_inU t ht
    have h5_pos : (0 : ℝ) < 5 / samHessBound ^ 2 := by positivity
    have hpos : 0 < ‖γ t‖ := by nlinarith only [hu.1, h5_pos, norm_nonneg (γ t)]
    exact ⟨hx.1.trans hm, by nlinarith only [hu.2, hpos]⟩
  rw [Metric.tendsto_nhds] at hγ_lim
  rcases eventually_atTop.mp (hγ_lim 1 one_pos) with ⟨Tb, hTb⟩
  let Tb' := max 0 Tb
  have hbd_on : BddAbove ((fun t ↦ ‖γ t‖) '' Icc 0 Tb') :=
    (isCompact_Icc.image_of_continuousOn (hγ_cont.mono Icc_subset_Ici_self).norm).bddAbove
  let R0 := sSup ((fun t ↦ ‖γ t‖) '' Icc 0 Tb')
  let R := max 2 (max R0 (‖xStar‖ + 1))
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have h_le_R : ∀ t ≥ 0, ‖γ t‖ ≤ R := fun t ht ↦ by
    by_cases ht_le : t ≤ Tb'
    · exact (le_csSup hbd_on ⟨t, ⟨ht, ht_le⟩, rfl⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have ht_gt : Tb ≤ t := (le_max_right (0 : ℝ) Tb).trans (not_le.mp ht_le).le
      have hd := hTb t ht_gt
      have htri : ‖γ t‖ ≤ ‖xStar‖ + dist (γ t) xStar := by
        simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' (γ t) xStar
      exact (by linarith only [hd, htri] : ‖γ t‖ ≤ ‖xStar‖ + 1).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  let c : ℝ := min (1 / (5 * samHessBound ^ 2))
    ((1 / 200 : ℝ) * (190 / 100) / (Real.sqrt (1 + R ^ 2)) ^ 3)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  let T_large : ℝ := R ^ 2 / c + 1
  have hT_pos : 0 < T_large := by positivity
  have h_cont_on : ContinuousOn (fun s : ℝ ↦ ‖γ s‖ ^ 2) (Icc 0 T_large) :=
    (hγ_cont.mono Icc_subset_Ici_self).norm.pow 2
  have h_deriv_ge : ∀ t ∈ Ioo 0 T_large,
      c ≤ 2 * ⟪γ t, -gradient samF (γ t)⟫ := fun t ht ↦ by
    have ⟨hr_lb, hc_gt⟩ := h_all_cone t ht.1.le
    have hR := h_le_R t ht.1.le
    by_cases hmid : ‖γ t‖ ^ 2 ≤ 190 / 100
    · have h10_pos : (0 : ℝ) < 10 / samHessBound ^ 2 := by positivity
      have h1 : 1 ≤ ‖γ t‖ ^ 2 := by linarith only [hr_lb, h10_pos]
      have hin := (samF_cone_mid_grad h1 hmid hc_gt).2.2 hr_lb
      have hc1 : c ≤ 1 / (5 * samHessBound ^ 2) := min_le_left _ _
      have h5_eq : (2 : ℝ) * (1 / (10 * samHessBound ^ 2)) = 1 / (5 * samHessBound ^ 2) := by ring
      rw [inner_neg_right]; linarith only [hin, hc1, h5_eq]
    · have hrad : 180 / 100 < ‖γ t‖ ^ 2 := by linarith only [not_le.mp hmid]
      have hpos : 0 < ‖γ t‖ := by nlinarith only [hrad, norm_nonneg (γ t)]
      obtain ⟨_, hgrad⟩ := samF_rad_out_grad (x := γ t) hrad (by nlinarith only [hc_gt, hpos])
      have htl := samTl_bounds_out (γ t)
      have hs_le : Real.sqrt (1 + ‖γ t‖ ^ 2) ≤ Real.sqrt (1 + R ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith only [hR, norm_nonneg (γ t)])
      have hs_pos : 0 < Real.sqrt (1 + ‖γ t‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hs3_le : (Real.sqrt (1 + ‖γ t‖ ^ 2)) ^ 3 ≤ (Real.sqrt (1 + R ^ 2)) ^ 3 :=
        pow_le_pow_left₀ hs_pos.le hs_le 3
      have hs3_pos : 0 < (Real.sqrt (1 + ‖γ t‖ ^ 2)) ^ 3 := pow_pos hs_pos 3
      have hin_eq : -⟪γ t, gradient samF (γ t)⟫ =
          (1 / 20 : ℝ) * samTl (γ t) * ‖γ t‖ ^ 2 / (Real.sqrt (1 + ‖γ t‖ ^ 2)) ^ 3 := by
        rw [hgrad, inner_smul_right, real_inner_self_eq_norm_sq]; ring
      have h19 : 190 / 100 ≤ ‖γ t‖ ^ 2 := (not_le.mp hmid).le
      have hquot : (1 / 400 : ℝ) * (190 / 100) / (Real.sqrt (1 + R ^ 2)) ^ 3 ≤
          (1 / 20 : ℝ) * samTl (γ t) * ‖γ t‖ ^ 2 / (Real.sqrt (1 + ‖γ t‖ ^ 2)) ^ 3 := by
        have hnum : (1 / 400 : ℝ) * (190 / 100) ≤ (1 / 20 : ℝ) * samTl (γ t) * ‖γ t‖ ^ 2 := by
          have h1 : (1 / 400 : ℝ) ≤ (1 / 20 : ℝ) * samTl (γ t) := by linarith only [htl.1]
          nlinarith only [h1, h19]
        exact div_le_div₀ (by positivity) hnum hs3_pos hs3_le
      have hc2 : c ≤ (1 / 200 : ℝ) * (190 / 100) / (Real.sqrt (1 + R ^ 2)) ^ 3 := min_le_right _ _
      have h2_eq : 2 * ((1 / 400 : ℝ) * (190 / 100) / (Real.sqrt (1 + R ^ 2)) ^ 3) =
          (1 / 200 : ℝ) * (190 / 100) / (Real.sqrt (1 + R ^ 2)) ^ 3 := by ring
      rw [inner_neg_right, hin_eq]; linarith only [hquot, hc2, h2_eq]
  rcases exists_hasDerivAt_eq_slope (fun s : ℝ ↦ ‖γ s‖ ^ 2)
      (fun t ↦ 2 * ⟪γ t, -gradient samF (γ t)⟫) hT_pos h_cont_on
      (fun t ht ↦ (hγ_ode t ht.1.le).norm_sq) with ⟨ξ, hξ, hslope⟩
  have hξ_ge := h_deriv_ge ξ hξ
  have hdiv : c ≤ (‖γ T_large‖ ^ 2 - ‖γ 0‖ ^ 2) / T_large := by
    rw [hslope] at hξ_ge; simpa using hξ_ge
  have hlb_T : R ^ 2 < ‖γ T_large‖ ^ 2 := by
    have hmul : c * T_large ≤ ‖γ T_large‖ ^ 2 - ‖γ 0‖ ^ 2 := (le_div_iff₀ hT_pos).mp hdiv
    have h0_nn : 0 ≤ ‖γ 0‖ ^ 2 := sq_nonneg _
    have hct : R ^ 2 < c * T_large := by
      dsimp [T_large]
      rw [mul_add, mul_div_cancel₀ _ hc_pos.ne']
      linarith only [hc_pos]
    linarith only [hmul, h0_nn, hct]
  have hub_T : ‖γ T_large‖ ^ 2 ≤ R ^ 2 := by
    have h := h_le_R T_large hT_pos.le
    nlinarith only [h, hR_ge2, norm_nonneg (γ T_large)]
  linarith only [hlb_T, hub_T]

/-- Counterexample certifying that `Theorem 2` (`main_ICML.tex:642--644`) also cannot hold for
arbitrary `x₀ ∈ Metric.thickening ζ XStar` even when `f` and every sample loss `fᵢ` are globally
`C^∞` with globally `β`-Lipschitz gradients on `ℝ²`, `XStar = {(0, 0)}` is the exact set of all
local minima of `f`, `LocalMinimaNeighborhood`, `SmoothnessBounds`, `EmpiricalRiskLoss`, and
`SampleSmoothnessBounds` all hold on `Metric.thickening ζ XStar`, and `Remark 2` holds along every
reachable trajectory of length `T' ≤ T + 1` with `σ ∈ {-1, 1}`: starting from `samX0 ∈
Metric.thickening samZeta {(0, 0)}`, the first warm-up step exits `Metric.thickening samZeta
{(0, 0)}` into the invariant forward cone where `samOutput` remains forever and admits no negative
gradient-flow limit. -/
theorem fullThickening_sam_warmup_exit_counterexample :
    ∃ (n : ℕ) (p : Fin n → SAME2 → ℝ) (y : Fin n → ℝ) (ell : ℝ → ℝ → ℝ)
      (fi : Fin n → SAME2 → ℝ) (f : SAME2 → ℝ) (Φ : SAME2 → SAME2)
      (XStar : Set SAME2) (ζ α : ℝ)
      (_ : LocalMinimaNeighborhood f Φ XStar ζ α)
      (sb : SmoothnessBounds f Φ XStar ζ)
      (_ : EmpiricalRiskLoss n p y ell fi f XStar)
      (_ : SampleSmoothnessBounds n p y ell fi sb)
      (x0 : SAME2),
      ContDiff ℝ ∞ f ∧
      (∀ i : Fin n, ContDiff ℝ ∞ (fi i)) ∧
      (∀ i : Fin n, ContDiff ℝ ∞ (p i)) ∧
      (∀ x y : SAME2, ‖gradient f x - gradient f y‖ ≤ sb.beta * ‖x - y‖) ∧
      (∀ i : Fin n, ∀ x y : SAME2, ‖gradient (fi i) x - gradient (fi i) y‖ ≤ sb.beta * ‖x - y‖) ∧
      (∀ x : SAME2, IsLocalMin f x ↔ x ∈ XStar) ∧
      x0 ∈ Metric.thickening ζ XStar ∧
      x0 - (1 / sb.beta) • gradient f x0 ∉ Metric.thickening ζ XStar ∧
      (∃ b_max > (0 : ℝ), ∀ ⦃η ρ eps0 : ℝ⦄,
        0 < η → 0 < ρ → ρ ≤ b_max → 0 < eps0 → eps0 ≤ b_max →
        ∀ ⦃T : ℕ⦄, 0 < T →
          (∀ (T' : ℕ), T' ≤ T + 1 → ∀ (samples : Fin T' → Fin n × ℝ),
            (∀ s : Fin T', (samples s).2 ∈ ({-1, 1} : Set ℝ)) →
            ∀ t (ht : t ≤ T') (i : Fin n),
              gradient (fi i) (samIterate f fi η (1 / sb.beta) ρ eps0 x0 samples t ht) ≠ 0) ∧
          (∀ path : SAMSampleSpace n T,
            (∀ s : Fin T, (path.1 s).2 ∈ ({-1, 1} : Set ℝ)) →
            samOutput f fi η (1 / sb.beta) ρ eps0 x0 T path ∉ Metric.thickening ζ XStar ∧
            ∀ xStar : SAME2, ¬ IsGradientFlowLimit f
              (samOutput f fi η (1 / sb.beta) ρ eps0 x0 T path) xStar)) := by
  let sb := mkSamSmoothnessBounds samF contDiff_samF lipschitz_gradient_samF_global
  have ⟨hg_sq, hne0, hcone1⟩ := samX0_step_exit
  have hx1_notMem : samX0 - (1 / sb.beta) • gradient samF samX0 ∉
      Metric.thickening samZeta {(0 : SAME2)} := forwardCone_notMem hcone1
  refine ⟨2, samP, samY, samEll, samFi, samF, fun _ ↦ 0, {(0 : SAME2)}, samZeta, samAlpha,
    localMinimaNeighborhood_samF, sb, empiricalRiskLoss_samF, sampleSmoothnessBounds_samF, samX0,
    contDiff_samF, contDiff_samFi, contDiff_samP, lipschitz_gradient_samF_global,
    lipschitz_gradient_samFi_global, fun x ↦ by simp [isLocalMin_samF_iff], samX0_mem_thickening,
    hx1_notMem, samBMax, samBMax_pos, ?_⟩
  intro η ρ eps0 hη hρ hρ_le heps0 heps0_le T hT
  have hgt0 : eps0 < ‖gradient samF samX0‖ := by
    have hbmax_le : samBMax ≤ 1 / 1000 := min_le_left _ _
    have hnorm3 : 3 < ‖gradient samF samX0‖ := by
      nlinarith only [hg_sq, norm_nonneg (gradient samF samX0)]
    linarith only [heps0_le, hbmax_le, hnorm3]
  have hstep0 : ∀ sample : Fin 2 × ℝ,
      samStep samF samFi η (1 / sb.beta) ρ eps0 samX0 sample =
        samX0 - (1 / samHessBound) • gradient samF samX0 := fun sample ↦
    samStep_of_gt hgt0 sample
  have hiter_cone : ∀ {T' : ℕ} (samples : Fin T' → Fin 2 × ℝ),
      (∀ s : Fin T', (samples s).2 ∈ ({-1, 1} : Set ℝ)) →
      ∀ t (ht : t ≤ T'), 1 ≤ t →
        ForwardCone (samIterate samF samFi η (1 / sb.beta) ρ eps0 samX0 samples t ht) := by
    intro T' samples hs t ht ht1
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one ht1)) with
        rfl | ht_pos
      · rw [samIterate_succ, samIterate_zero, hstep0]; exact hcone1
      · rw [samIterate_succ]
        exact (forwardCone_samStep_invariant (ih (Nat.le_of_succ_le ht) ht_pos)
          hη hρ hρ_le heps0 heps0_le _ (hs ⟨t, Nat.lt_of_succ_le ht⟩)).2
  refine ⟨?_, ?_⟩
  · intro T' _ samples hs t ht i
    by_cases ht0 : t = 0
    · subst ht0; rw [samIterate_zero]; exact hne0 i
    · have hcone := hiter_cone samples hs t ht (Nat.pos_of_ne_zero ht0)
      exact (forwardCone_samStep_invariant hcone hη hρ hρ_le heps0 heps0_le (0, 1)
        (Or.inr rfl)).1 i
  · intro path hpath
    have hcone := hiter_cone path.1 hpath (path.2.val + 1) (Nat.succ_le_of_lt path.2.isLt)
      (Nat.succ_pos _)
    rw [samOutput_def]
    exact ⟨forwardCone_notMem hcone, fun xStar ↦ not_isGradientFlowLimit_of_forwardCone hcone⟩

end WarmupSAMExit

end Papers.arxiv_2305_15659

end
