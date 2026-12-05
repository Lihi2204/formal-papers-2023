module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some generalizations of
   Hadamard's inversion theorem beyond differentiability", arXiv:2309.12277v1,
   https://arxiv.org/abs/2309.12277v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12277.Defs

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Separation.InvFunOn

/-!
# Covering, Arutyunov–Zhukovskiy Global Inversion, and Strict Estimator Stability

Formalization of Section 2.1 (`Pall2.tex:359-605`) of Amos Uderzo, *"On some generalizations of
Hadamard's inversion theorem beyond differentiability"* (`arXiv:2309.12277`, `Pall2.tex`):

1. **Covering and linear openness (`def:acover`, `rem:lopenacov`)**: comparison between
   `lopBound` and `covBound`, and Ekeland-based globalization from pointwise `coveringAt` to
   `isAlphaCovering` and uniform `isLinearlyOpenAtRateAround`.
2. **Arutyunov–Zhukovskiy global inversion (`thm:AruZhu`)**: global bijectivity, `Homeomorph`, and
   `α⁻¹`-Lipschitz inverse for continuous, locally injective, pointwise `α`-covering maps on
   proper normed spaces (including finite-dimensional real normed spaces).
3. **Strict first-order approximations (`ex:strapprox`)**: strict Fréchet derivatives and strong
   Bouligand directional derivatives as strict first-order approximations.
4. **Strict `μ`-estimator properties (`rem:strmuestpro`)**: Lipschitz equivalence under
   `isStrictMuEstimator`, concrete non-locally-Lipschitz witness, literal counterexample to the
   erroneous `0`-estimator remark (`Pall2.tex:563-565`), and sharp constant/self repairs.
5. **Linear openness stability (`pro:lopenest`)**: quotient-based counterexample on `ℝ` showing
   that `pro:lopenest` fails without locally closed graph (`Pall2.tex:582-598`), and the sharp
   Picard-iteration repair assuming `hasLocallyClosedGraphAt h xBar` and `ContinuousAt h xBar`.

## Main declarations

- `Papers.«arxiv-2309.12277».coveringAt_of_lt_lopBound`, `lopBound_le_covBound`,
  `coveringAt_of_isLinearlyOpenAtRateAround`, `isAlphaCovering_of_forall_coveringAt`,
  `ball_subset_image_ball_of_forall_coveringAt`, `ofReal_le_lopBound_of_forall_coveringAt`
- `Papers.«arxiv-2309.12277».globallyInvertible_of_continuous_locallyInjective_coveringAt`,
  `Papers.«arxiv-2309.12277».homeomorph_of_continuous_locallyInjective_coveringAt`
- `Papers.«arxiv-2309.12277».isStrictFirstOrderApprox_of_hasStrictFDerivAt`,
  `Papers.«arxiv-2309.12277».isStrictFirstOrderApprox_bouligand`
- `Papers.«arxiv-2309.12277».rem_strmuestpro_i_lipBound_lt_top_iff`,
  `Papers.«arxiv-2309.12277».rem_strmuestpro_ii_zero_counterexample`,
  `Papers.«arxiv-2309.12277».rem_strmuestpro_ii_const_repairs`,
  `Papers.«arxiv-2309.12277».rem_strmuestpro_ii_self`
- `Papers.«arxiv-2309.12277».pro_lopenest_counterexample_without_closedGraph`,
  `Papers.«arxiv-2309.12277».isLinearlyOpenAtRateAround_of_isStrictMuEstimator`,
  `Papers.«arxiv-2309.12277».isLinearlyOpenAround_of_isStrictMuEstimator`

## Source correspondence

Corresponds to Definition `\ref{def:acover}`, Theorem `\ref{thm:AruZhu}`, Remark
`\ref{rem:lopenacov}`, Example `\ref{ex:strapprox}`, Remark `\ref{rem:strmuestpro}`, and
Proposition `\ref{pro:lopenest}` of `Pall2.tex` (`arXiv:2309.12277`). See
`README.md ## Formalization Notes` for notes on `rem:strmuestpro` `(ii)` and `pro:lopenest`.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_12277

/-! ### 1. Covering and Globalization (`def:acover`, `rem:lopenacov`) -/

section CoveringAndGlobalization

variable {E F : Type*}

section BasicCovering

variable [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Linear openness around `xBar` at rate `α'` implies `coveringAt α f xBar` for every
`0 < α < α'`, without requiring continuity or properness. -/
theorem coveringAt_of_isLinearlyOpenAtRateAround_lt {α α' : ℝ} {f : E → F} {xBar : E}
    (hα : 0 < α) (hlt : α < α') (hopen : isLinearlyOpenAtRateAround α' f xBar) :
    coveringAt α f xBar := by
  rw [isLinearlyOpenAtRateAround_iff] at hopen
  obtain ⟨_, U, hU, V, hV, hinc⟩ := hopen
  obtain ⟨δ, hδ, hVball⟩ := Metric.mem_nhds_iff.mp hV
  rw [coveringAt_iff]
  refine ⟨hα, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε (δ / (2 * α))
  have hr_pos : 0 < r := lt_min hε (div_pos hδ (by positivity))
  refine ⟨r, ⟨hr_pos, min_le_left _ _⟩, fun y hy ↦ ?_⟩
  rw [mem_closedBall] at hy
  have hyV : y ∈ V := hVball <| mem_ball.mpr <| hy.trans_lt <| by
    have hmul : α * r ≤ δ / 2 := by
      calc α * r ≤ α * (δ / (2 * α)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hα.le
        _ = δ / 2 := by field_simp [hα.ne']
    linarith
  have hyB : y ∈ Metric.ball (f xBar) (α' * r) :=
    mem_ball.mpr (hy.trans_lt (mul_lt_mul_of_pos_right hlt hr_pos))
  obtain ⟨z, hzB, hfz⟩ := hinc xBar (mem_of_mem_nhds hU) r hr_pos ⟨hyB, hyV⟩
  exact ⟨z, ball_subset_closedBall hzB, hfz⟩

/-- Every positive `α` strictly below `lopBound f xBar` satisfies `coveringAt α f xBar`
(`Pall2.tex`, Remark `\ref{rem:lopenacov}`). -/
theorem coveringAt_of_lt_lopBound {α : ℝ} {f : E → F} {xBar : E} (hα : 0 < α)
    (hlt : ENNReal.ofReal α < lopBound f xBar) : coveringAt α f xBar := by
  obtain ⟨β, _, hα_lt, hlt_lop⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hβ_pos : 0 < β := by
    by_contra! hle
    rw [ENNReal.ofReal_eq_zero.mpr hle] at hα_lt
    exact not_lt_zero hα_lt
  have hlt' : α < β := (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mp hα_lt
  exact coveringAt_of_isLinearlyOpenAtRateAround_lt hα hlt'
    (isLinearlyOpenAtRateAround_of_lt_lopBound (hα.trans hlt') hlt_lop)

/-- Exact linear openness bound is bounded above by the covering bound:
`lopBound f xBar ≤ covBound f xBar` (`Pall2.tex`, Remark `\ref{rem:lopenacov}`). -/
theorem lopBound_le_covBound (f : E → F) (xBar : E) : lopBound f xBar ≤ covBound f xBar := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · exact zero_le
  · have hc_top : c ≠ ⊤ := hc.ne_top
    have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_top
    rw [← ENNReal.ofReal_toReal hc_top] at hc ⊢
    exact ofReal_le_covBound (coveringAt_of_lt_lopBound hc_pos hc)

/-- Open-ball covering inclusion deduced from `isAlphaCovering α f`. -/
theorem ball_subset_image_ball_of_isAlphaCovering {α : ℝ} {f : E → F} (hcov : isAlphaCovering α f)
    (x : E) {r : ℝ} (hr : 0 < r) : Metric.ball (f x) (α * r) ⊆ f '' Metric.ball x r := by
  rw [isAlphaCovering_iff] at hcov
  intro y hy
  rw [mem_ball] at hy
  let r' : ℝ := max (dist y (f x) / α) (r / 2)
  have hr'_pos : 0 < r' := lt_max_of_lt_right (half_pos hr)
  have hr'_lt : r' < r := max_lt ((div_lt_iff₀' hcov.1).mpr hy) (half_lt_self hr)
  have hy_cl : y ∈ Metric.closedBall (f x) (α * r') := by
    rw [mem_closedBall]
    have hle : dist y (f x) / α ≤ r' := le_max_left _ _
    exact (div_le_iff₀' hcov.1).mp hle
  obtain ⟨z, hz_cl, hfz⟩ := hcov.2 x hr'_pos.le hy_cl
  exact ⟨z, Metric.closedBall_subset_ball hr'_lt hz_cl, hfz⟩

/-- Under local continuity, properness of the domain, and real normed structure on the codomain,
`isLinearlyOpenAtRateAround α f xBar` implies `coveringAt α f xBar` at the exact same rate `α`.
-/
theorem coveringAt_of_isLinearlyOpenAtRateAround [ProperSpace E] [NormedSpace ℝ F] {α : ℝ}
    {f : E → F} {xBar : E} (hf : ∃ U ∈ 𝓝 xBar, ContinuousOn f U)
    (hopen : isLinearlyOpenAtRateAround α f xBar) : coveringAt α f xBar := by
  obtain ⟨U₀, hU₀, hf_cont⟩ := hf
  rw [isLinearlyOpenAtRateAround_iff] at hopen
  obtain ⟨hα, U, hU, V, hV, hinc⟩ := hopen
  obtain ⟨δU, hδU, hUball⟩ := Metric.mem_nhds_iff.mp hU₀
  obtain ⟨δV, hδV, hVball⟩ := Metric.mem_nhds_iff.mp hV
  rw [coveringAt_iff]
  refine ⟨hα, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε (min (δU / 2) (δV / (2 * α)))
  have hr_pos : 0 < r := lt_min hε (lt_min (half_pos hδU) (div_pos hδV (by positivity)))
  refine ⟨r, ⟨hr_pos, min_le_left _ _⟩, fun y hy ↦ ?_⟩
  have hr_U : r < δU := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδU))
  have hr_V : α * r ≤ δV / 2 := by
    calc α * r ≤ α * (δV / (2 * α)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hα.le
      _ = δV / 2 := by field_simp [hα.ne']
  have hxU : xBar ∈ U := mem_of_mem_nhds hU
  have hcl_sub : Metric.closedBall xBar r ⊆ U₀ :=
    (Metric.closedBall_subset_ball hr_U).trans hUball
  have hcomp_img : IsCompact (f '' Metric.closedBall xBar r) :=
    (isCompact_closedBall xBar r).image_of_continuousOn (hf_cont.mono hcl_sub)
  have hcl_img : IsClosed (f '' Metric.closedBall xBar r) := hcomp_img.isClosed
  have hsub_open : Metric.ball (f xBar) (α * r) ⊆ f '' Metric.closedBall xBar r := by
    intro w hw
    have hwV : w ∈ V := hVball <| mem_ball.mpr <| (mem_ball.mp hw).trans_le (by linarith)
    obtain ⟨z, hzB, hfz⟩ := hinc xBar hxU r hr_pos ⟨hw, hwV⟩
    exact ⟨z, ball_subset_closedBall hzB, hfz⟩
  have hcl_ball : closure (Metric.ball (f xBar) (α * r)) = Metric.closedBall (f xBar) (α * r) :=
    closure_ball (f xBar) (mul_pos hα hr_pos).ne'
  rw [← hcl_ball] at hy
  exact hcl_img.closure_subset_iff.mpr hsub_open hy

end BasicCovering

section Globalization

variable [NormedAddCommGroup E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise `α`-covering everywhere for a continuous map implies global `isAlphaCovering α f`
via the quantitative two-parameter Ekeland variational principle (`Pall2.tex`, Remark
`\ref{rem:lopenacov}`, citing `\cite[Lemma 4.2]{AruZhu19}`). -/
theorem isAlphaCovering_of_forall_coveringAt {α : ℝ} {f : E → F} (hf : Continuous f)
    (hcov : ∀ x : E, coveringAt α f x) : isAlphaCovering α f := by
  have hα : 0 < α := (coveringAt_iff.mp (hcov 0)).1
  rw [isAlphaCovering_iff]
  refine ⟨hα, fun x r hr y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [mul_zero, Metric.closedBall_zero] at hy
    exact ⟨x, mem_closedBall_self le_rfl, (mem_singleton_iff.mp hy).symm⟩
  · let φ : E → ℝ := fun z ↦ dist (f z) y
    have hφ_cont : Continuous φ := (hf.dist continuous_const)
    have hφ_bdd : BddBelow (range φ) := ⟨0, forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
    have hinf_nn : 0 ≤ ⨅ z, φ z := le_ciInf fun _ ↦ dist_nonneg
    have hx_le : φ x ≤ (⨅ z, φ z) + α * r := by
      have hy_dist : φ x ≤ α * r := by simpa [φ, dist_comm] using mem_closedBall.mp hy
      linarith
    obtain ⟨z₀, -, hz₀_ball, hz₀_min⟩ := TauCeti.ekeland_two_param hφ_cont.lowerSemicontinuous
      hφ_bdd (mul_pos hα hr_pos) hr_pos hx_le
    rw [mul_div_cancel_right₀ α hr_pos.ne'] at hz₀_min
    by_cases hfz : f z₀ = y
    · exact ⟨z₀, mem_closedBall.mpr hz₀_ball, hfz⟩
    · exfalso
      have hφz₀_pos : 0 < φ z₀ := dist_pos.mpr hfz
      obtain ⟨t, ht, hsub⟩ := (coveringAt_iff.mp (hcov z₀)).2 (φ z₀ / α) (div_pos hφz₀_pos hα)
      have ht_pos : 0 < t := ht.1
      have hαt_le : α * t ≤ φ z₀ := (le_div_iff₀' hα).mp ht.2
      let c : ℝ := (α * t) / ‖y - f z₀‖
      have hynorm_eq : ‖y - f z₀‖ = φ z₀ := by simp [φ, dist_eq_norm, norm_sub_rev]
      have hc_pos : 0 < c := div_pos (mul_pos hα ht_pos) (hynorm_eq ▸ hφz₀_pos)
      have hc_le : c ≤ 1 := (div_le_one (hynorm_eq ▸ hφz₀_pos)).mpr (hynorm_eq ▸ hαt_le)
      let w : F := f z₀ + c • (y - f z₀)
      have hw_ball : w ∈ Metric.closedBall (f z₀) (α * t) := by
        rw [mem_closedBall, dist_eq_norm, show w - f z₀ = c • (y - f z₀) by simp [w],
          norm_smul, Real.norm_of_nonneg hc_pos.le,
          div_mul_cancel₀ _ (hynorm_eq ▸ hφz₀_pos).ne']
      obtain ⟨z₁, hz₁_ball, hfz₁⟩ := hsub hw_ball
      have hz₁_ne : z₁ ≠ z₀ := by
        intro heq
        have hw_eq : w = f z₀ := by rw [← hfz₁, heq]
        have hdist0 : dist w (f z₀) = 0 := by rw [hw_eq, dist_self]
        have hdist_eq : dist w (f z₀) = α * t := by
          rw [dist_eq_norm, show w - f z₀ = c • (y - f z₀) by simp [w],
            norm_smul, Real.norm_of_nonneg hc_pos.le,
            div_mul_cancel₀ _ (hynorm_eq ▸ hφz₀_pos).ne']
        linarith [mul_pos hα ht_pos]
      have hφz₁ : φ z₁ = φ z₀ - α * t := by
        have hwy : w - y = (1 - c) • (f z₀ - y) := by
          calc w - y = (f z₀ - y) + c • (y - f z₀) := by dsimp [w]; abel
            _ = (f z₀ - y) + -(c • (f z₀ - y)) := by rw [← neg_sub (f z₀) y, smul_neg]
            _ = (1 - c) • (f z₀ - y) := by rw [sub_smul, one_smul]; abel
        calc φ z₁ = ‖w - y‖ := by simp [φ, dist_eq_norm, hfz₁]
          _ = (1 - c) * ‖f z₀ - y‖ := by
              rw [hwy, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc_le)]
          _ = φ z₀ - α * t := by
              have hc_mul : c * ‖f z₀ - y‖ = α * t := by
                dsimp [c]
                rw [norm_sub_rev (f z₀) y]
                exact div_mul_cancel₀ _ (hynorm_eq ▸ hφz₀_pos).ne'
              rw [sub_mul, one_mul, hc_mul, ← dist_eq_norm]
      have hstrict := hz₀_min z₁ hz₁_ne
      have hdist_le : dist z₁ z₀ ≤ t := mem_closedBall.mp hz₁_ball
      linarith [mul_le_mul_of_nonneg_left hdist_le hα.le]

/-- Open-ball covering inclusion for continuous maps that are pointwise `α`-covering everywhere. -/
theorem ball_subset_image_ball_of_forall_coveringAt {α : ℝ} {f : E → F} (hf : Continuous f)
    (hcov : ∀ x : E, coveringAt α f x) (x : E) {r : ℝ} (hr : 0 < r) :
    Metric.ball (f x) (α * r) ⊆ f '' Metric.ball x r :=
  ball_subset_image_ball_of_isAlphaCovering (isAlphaCovering_of_forall_coveringAt hf hcov) x hr

/-- Global pointwise `α`-covering for a continuous map implies `isLinearlyOpenAtRateAround α f x`
at every point (`Pall2.tex`, Remark `\ref{rem:lopenacov}`). -/
theorem isLinearlyOpenAtRateAround_of_forall_coveringAt {α : ℝ} {f : E → F} (hf : Continuous f)
    (hcov : ∀ z : E, coveringAt α f z) (x : E) : isLinearlyOpenAtRateAround α f x := by
  have hα : 0 < α := (coveringAt_iff.mp (hcov 0)).1
  have halp := isAlphaCovering_of_forall_coveringAt hf hcov
  rw [isLinearlyOpenAtRateAround_iff]
  refine ⟨hα, Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, fun z _ r hr ↦ ?_⟩
  rw [inter_univ]
  exact ball_subset_image_ball_of_isAlphaCovering halp z hr

/-- Global pointwise `α`-covering for a continuous map implies `ENNReal.ofReal α ≤ lopBound f x`
at every point (`Pall2.tex`, Remark `\ref{rem:lopenacov}`). -/
theorem ofReal_le_lopBound_of_forall_coveringAt {α : ℝ} {f : E → F} (hf : Continuous f)
    (hcov : ∀ z : E, coveringAt α f z) (x : E) : ENNReal.ofReal α ≤ lopBound f x :=
  ofReal_le_lopBound (isLinearlyOpenAtRateAround_of_forall_coveringAt hf hcov x)

end Globalization

end CoveringAndGlobalization

/-! ### 2. Arutyunov–Zhukovskiy Global Inversion Theorem (`thm:AruZhu`) -/

section ArutyunovZhukovskiy

variable {E F : Type*}

private lemma norm_mul_le_of_injOn_ball [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α ρ : ℝ} {f : E → F} {z w : E} (hα : 0 < α)
    (hball : ∀ x : E, ∀ r > (0 : ℝ), Metric.ball (f x) (α * r) ⊆ f '' Metric.ball x r)
    (hinj : Set.InjOn f (Metric.ball z ρ)) (hw : w ∈ Metric.ball z ρ) :
    α * ‖z - w‖ ≤ ‖f z - f w‖ := by
  by_contra! hlt
  have hdiv_lt : ‖f z - f w‖ / α < ‖z - w‖ := (div_lt_iff₀' hα).mpr hlt
  let r : ℝ := (‖f z - f w‖ / α + ‖z - w‖) / 2
  have hr_pos : 0 < r := by
    have h0 : 0 ≤ ‖f z - f w‖ / α := div_nonneg (norm_nonneg _) hα.le
    dsimp [r]; linarith
  have hfw_ball : f w ∈ Metric.ball (f z) (α * r) := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact (div_lt_iff₀' hα).mp (by dsimp [r]; linarith)
  obtain ⟨z', hz'_ball, hfz'⟩ := hball z r hr_pos hfw_ball
  have hz'_mem : z' ∈ Metric.ball z ρ := by
    have hdist : ‖z - w‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw
    exact Metric.ball_subset_ball ((by dsimp [r]; linarith : r ≤ ‖z - w‖).trans hdist.le) hz'_ball
  rw [hinj hz'_mem hw hfz', Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz'_ball
  dsimp [r] at hz'_ball; linarith

private lemma exists_pos_injOn_ball_of_isCompact [NormedAddCommGroup E] {f : E → F}
    (hinj : isLocallyInjective f) {K : Set E} (hK : IsCompact K) :
    ∃ ρ > (0 : ℝ), ∀ z ∈ K, Set.InjOn f (Metric.ball z ρ) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  · rw [isLocallyInjective_iff] at hinj
    have hrad : ∀ z : E, ∃ r : ℝ, 0 < r ∧ Set.InjOn f (Metric.ball z (2 * r)) := fun z ↦ by
      obtain ⟨U, hU, hUinj⟩ := hinj z
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
      exact ⟨δ / 2, half_pos hδ,
        hUinj.mono (by simpa only [mul_div_cancel₀ δ (by norm_num : (2 : ℝ) ≠ 0)] using hball)⟩
    choose rad hrad_pos hrad_inj using hrad
    obtain ⟨S, hcov⟩ := hK.elim_finite_subcover (fun z ↦ Metric.ball z (rad z))
      (fun _ ↦ isOpen_ball) (fun z _ ↦ mem_iUnion.mpr ⟨z, mem_ball_self (hrad_pos z)⟩)
    have hSne : S.Nonempty := by obtain ⟨a, haS, _⟩ := mem_iUnion₂.mp (hcov hx₀); exact ⟨a, haS⟩
    refine ⟨S.inf' hSne rad, (Finset.lt_inf'_iff hSne).mpr fun a _ ↦ hrad_pos a, fun z hzK ↦ ?_⟩
    obtain ⟨a, haS, hza⟩ := mem_iUnion₂.mp (hcov hzK)
    have hρ_le : S.inf' hSne rad ≤ rad a := Finset.inf'_le rad haS
    refine (hrad_inj a).mono fun w hw ↦ ?_
    rw [Metric.mem_ball] at hw hza ⊢; linarith [dist_triangle w z a]

private lemma path_dist_lt_of_f_dist_lt [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α ρ : ℝ} {f : E → F} {γ₁ γ₂ : ℝ → E} (hα : 0 < α) (hρ : 0 < ρ)
    (hball : ∀ x : E, ∀ r > (0 : ℝ), Metric.ball (f x) (α * r) ⊆ f '' Metric.ball x r)
    (hγ₁ : ContinuousOn γ₁ (Set.Icc 0 1)) (hγ₂ : ContinuousOn γ₂ (Set.Icc 0 1))
    (h0 : γ₁ 0 = γ₂ 0)
    (hinj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn f (Metric.ball (γ₁ t) ρ))
    (hfdist : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f (γ₁ t) - f (γ₂ t)‖ < α * (ρ / 2)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ₁ t) (γ₂ t) < ρ / 2 := by
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  let d : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ dist (γ₁ t.1) (γ₂ t.1)
  have hd_cont : Continuous d := hγ₁.domRestrict.dist hγ₂.domRestrict
  let S : Set (Set.Icc (0 : ℝ) 1) := {t | d t < ρ / 2}
  let T : Set (Set.Icc (0 : ℝ) 1) := {t | d t ≤ ρ / 2}
  have hST : S = T := Set.ext fun t ↦ ⟨fun (ht : d t < ρ / 2) ↦ ht.le, fun (ht : d t ≤ ρ / 2) ↦ by
    have hmem : γ₂ t.1 ∈ Metric.ball (γ₁ t.1) ρ := by
      simpa [d, Metric.mem_ball, dist_comm] using ht.trans_lt (half_lt_self hρ)
    have hineq := norm_mul_le_of_injOn_ball hα hball (hinj t.1 t.2) hmem
    have hflt := hfdist t.1 t.2
    change dist (γ₁ t.1) (γ₂ t.1) < ρ / 2; rw [dist_eq_norm]; nlinarith⟩
  have hS_univ : S = Set.univ := IsClopen.eq_univ
    ⟨hST ▸ isClosed_le hd_cont continuous_const, isOpen_lt hd_cont continuous_const⟩
    ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, by simp [S, d, h0, half_pos hρ]⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ∈ S := hS_univ.symm ▸ Set.mem_univ _
  exact hmem

private lemma abs_clamp_sub_le (x y : ℝ) : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (max 0 (min 1 x)), abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  have hle : max 0 (min 1 x) ≤ max 0 (min 1 y) := max_le_max_left 0 (min_le_min_left 1 hxy)
  rw [abs_sub_comm (max 0 (min 1 x)), abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hxy)]
  rcases le_total y 0 with hy0 | hy0
  · simp [min_le_iff.mpr (Or.inr (hxy.trans hy0)), min_le_iff.mpr (Or.inr hy0)]; linarith
  · rcases le_total x 0 with hx0 | hx0
    · have h1 : max 0 (min 1 x) = 0 := max_eq_left (min_le_of_right_le hx0)
      have h2 : max 0 (min 1 y) ≤ y := max_le hy0 (min_le_right 1 y)
      linarith
    · rcases le_total x 1 with hx1 | hx1
      · have h1 : max 0 (min 1 x) = x := by rw [min_eq_right hx1, max_eq_right hx0]
        have h2 : max 0 (min 1 y) ≤ y := max_le hy0 (min_le_right 1 y)
        linarith
      · rw [min_eq_left hx1, min_eq_left (hx1.trans hxy), max_eq_right zero_le_one]; linarith

private lemma exists_lipschitz_loop_approx [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → E} (hc : ContinuousOn c (Set.Icc 0 1)) {y : E} (hc0 : c 0 = y) (hc1 : c 1 = y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℝ → E) (L : ℝ), 0 ≤ L ∧
      (∀ t₁ t₂ : ℝ, dist (p t₁) (p t₂) ≤ L * dist t₁ t₂) ∧
      p 0 = y ∧ p 1 = y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p t - c t‖ < ε := by
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    (Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hc)) ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hδ
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hinvM_lt : 1 / (M : ℝ) < δ := by simpa [M] using hM₀
  let w : ℕ → E := fun k ↦ c (((k + 1 : ℕ) : ℝ) / M) - c ((k : ℝ) / M)
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min 1 s)
  let p : ℝ → E := fun t ↦ y + ∑ k ∈ Finset.range M, clamp ((M : ℝ) * t - k) • w k
  let L : ℝ := ∑ k ∈ Finset.range M, (M : ℝ) * ‖w k‖
  have hp_lip : ∀ t₁ t₂ : ℝ, dist (p t₁) (p t₂) ≤ L * dist t₁ t₂ := fun t₁ t₂ ↦ by
    rw [dist_eq_norm, show p t₁ - p t₂ = ∑ k ∈ Finset.range M,
      (clamp ((M : ℝ) * t₁ - k) - clamp ((M : ℝ) * t₂ - k)) • w k by
      simp only [p, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_smul]]
    calc ‖∑ k ∈ Finset.range M, (clamp ((M : ℝ) * t₁ - k) - clamp ((M : ℝ) * t₂ - k)) • w k‖
        ≤ ∑ k ∈ Finset.range M,
            |clamp ((M : ℝ) * t₁ - k) - clamp ((M : ℝ) * t₂ - k)| * ‖w k‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ k ∈ Finset.range M, ((M : ℝ) * dist t₁ t₂) * ‖w k‖ := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right ((abs_clamp_sub_le _ _).trans_eq (by
            rw [show ((M : ℝ) * t₁ - k) - ((M : ℝ) * t₂ - k) = (M : ℝ) * (t₁ - t₂) by ring,
              abs_mul, abs_of_pos hM_pos, Real.dist_eq])) (norm_nonneg _)
      _ = L * dist t₁ t₂ := by
          simp only [L, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hp0 : p 0 = y := by
    have hsum : ∑ k ∈ Finset.range M, clamp ((M : ℝ) * 0 - k) • w k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [clamp]
        rw [max_eq_left (min_le_of_right_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])),
          zero_smul]
    dsimp only [p]; rw [hsum, add_zero]
  have hp1 : p 1 = y := by
    have hsum : ∑ k ∈ Finset.range M, clamp ((M : ℝ) * 1 - k) • w k =
        ∑ k ∈ Finset.range M, w k := Finset.sum_congr rfl fun k hk ↦ by
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (Finset.mem_range.mp hk)
      push_cast at hcast
      rw [show clamp ((M : ℝ) * 1 - k) = 1 from by
        dsimp [clamp]; rw [min_eq_left (by linarith), max_eq_right zero_le_one], one_smul]
    dsimp only [p]; rw [hsum]; dsimp only [w]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ c ((k : ℝ) / M)) M, div_self hM_pos.ne',
      Nat.cast_zero, zero_div, hc1, hc0, sub_self, add_zero]
  refine ⟨p, L, Finset.sum_nonneg fun _ _ ↦ by positivity, hp_lip, hp0, hp1, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · rw [hp1, hc1, sub_self, norm_zero]; exact hε
  · let j : ℕ := Nat.floor ((M : ℝ) * t)
    have hMt_nn : 0 ≤ (M : ℝ) * t := mul_nonneg hM_pos.le ht.1
    have hj_lt : j < M := Nat.cast_lt.mp ((Nat.floor_le hMt_nn).trans_lt (by nlinarith))
    have hj_le : (j : ℝ) ≤ (M : ℝ) * t := Nat.floor_le hMt_nn
    have hlt_j1 : (M : ℝ) * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    let θ : ℝ := (M : ℝ) * t - j
    have hθ_nn : 0 ≤ θ := sub_nonneg.mpr hj_le
    have hθ_lt : θ < 1 := sub_lt_iff_lt_add'.mpr hlt_j1
    have hfirst : ∑ k ∈ Finset.range j, clamp ((M : ℝ) * t - k) • w k = c ((j : ℝ) / M) - y := by
      have h1 : ∑ k ∈ Finset.range j, clamp ((M : ℝ) * t - k) • w k =
          ∑ k ∈ Finset.range j, w k := Finset.sum_congr rfl fun k hk ↦ by
        have hkj : ((k + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_range.mp hk)
        push_cast at hkj
        rw [show clamp ((M : ℝ) * t - k) = 1 from by
          dsimp [clamp]; rw [min_eq_left (by linarith), max_eq_right zero_le_one], one_smul]
      rw [h1]; dsimp only [w]
      rw [Finset.sum_range_sub (fun k : ℕ ↦ c ((k : ℝ) / M)) j, Nat.cast_zero, zero_div, hc0]
    have hlast : ∑ k ∈ Finset.Ico (j + 1) M, clamp ((M : ℝ) * t - k) • w k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        rw [show clamp ((M : ℝ) * t - k) = 0 from
          max_eq_left (min_le_of_right_le (by linarith)), zero_smul]
    have hp_eq : p t = (1 - θ) • c ((j : ℝ) / M) + θ • c (((j + 1 : ℕ) : ℝ) / M) := by
      have hw (s : ℝ) (a b : E) : y + (a - y + s • (b - a)) = (1 - s) • a + s • b := by
        rw [smul_sub, sub_smul, one_smul]; abel
      dsimp only [p]
      rw [← Finset.sum_range_add_sum_Ico _ hj_lt.le, Finset.sum_eq_sum_Ico_succ_bot hj_lt,
        hfirst, hlast, add_zero, show clamp ((M : ℝ) * t - j) = θ from by
          dsimp [clamp, θ]; rw [min_eq_right hθ_lt.le, max_eq_right hθ_nn]]
      exact hw θ _ _
    have hj_dist : dist ((j : ℝ) / M) t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀' hM_pos).mpr hj_le)), neg_sub]
      calc t - (j : ℝ) / M = ((M : ℝ) * t - j) / M := by field_simp [hM_pos.ne']
        _ < 1 / M := div_lt_div_of_pos_right hθ_lt hM_pos
        _ < δ := hinvM_lt
    have hj1_dist : dist (((j + 1 : ℕ) : ℝ) / M) t < δ := by
      have hj1_gt : t < ((j + 1 : ℕ) : ℝ) / M := by rw [lt_div_iff₀' hM_pos]; push_cast; linarith
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hj1_gt)]
      calc ((j + 1 : ℕ) : ℝ) / M - t = ((j : ℝ) + 1 - (M : ℝ) * t) / M := by
            push_cast; field_simp [hM_pos.ne']
        _ ≤ 1 / M := div_le_div_of_nonneg_right (by linarith) hM_pos.le
        _ < δ := hinvM_lt
    have hc_j : ‖c ((j : ℝ) / M) - c t‖ < ε := by
      simpa [dist_eq_norm] using hδ_prop _ ⟨by positivity,
        (div_le_one hM_pos).mpr (Nat.cast_le.mpr hj_lt.le)⟩ _ ht hj_dist
    have hc_j1 : ‖c (((j + 1 : ℕ) : ℝ) / M) - c t‖ < ε := by
      simpa [dist_eq_norm] using hδ_prop _ ⟨by positivity,
        (div_le_one hM_pos).mpr (Nat.cast_le.mpr hj_lt)⟩ _ ht hj1_dist
    have hdiff : p t - c t = (1 - θ) • (c ((j : ℝ) / M) - c t) +
        θ • (c (((j + 1 : ℕ) : ℝ) / M) - c t) := by
      rw [hp_eq, smul_sub, smul_sub]; simp only [sub_smul, one_smul]; abel
    rw [hdiff]
    calc ‖(1 - θ) • (c ((j : ℝ) / M) - c t) + θ • (c (((j + 1 : ℕ) : ℝ) / M) - c t)‖
        ≤ (1 - θ) * ‖c ((j : ℝ) / M) - c t‖ + θ * ‖c (((j + 1 : ℕ) : ℝ) / M) - c t‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ_lt.le),
            Real.norm_of_nonneg hθ_nn]
      _ < (1 - θ) * ε + θ * ε := by
          rcases eq_or_lt_of_le hθ_nn with hθ0 | hθ_pos
          · rw [← hθ0]; simpa using hc_j
          · exact add_lt_add_of_le_of_lt
              (mul_le_mul_of_nonneg_left hc_j.le (sub_nonneg.mpr hθ_lt.le))
              (mul_lt_mul_of_pos_left hc_j1 hθ_pos)
      _ = ε := by ring

private lemma exists_continuousOn_lift_of_lipschitz [NormedAddCommGroup E] [ProperSpace E]
    {α L ρ₁ : ℝ} {f : E → E} (hα : 0 < α) (hL : 0 ≤ L) (hρ₁ : 0 < ρ₁)
    (hcov : ∀ x : E, ∀ r ≥ (0 : ℝ), Metric.closedBall (f x) (α * r) ⊆ f '' Metric.closedBall x r)
    (hf : Continuous f) (x₁ : E)
    (hinjK : ∀ z ∈ Metric.closedBall x₁ (L / α + 1), Set.InjOn f (Metric.ball z ρ₁))
    {p : ℝ → E} (hp_cont : ContinuousOn p (Set.Icc 0 1))
    (hp_lip : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      dist (p t₁) (p t₂) ≤ L * dist t₁ t₂)
    (hp0 : p 0 = f x₁) :
    ∃ γ : ℝ → E, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = x₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, f (γ t) = p t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x₁ (L / α + 1)) := by
  let r₀ : ℝ := min (ρ₁ / 3) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by norm_num)
  have hr₀_lt_rho : r₀ < ρ₁ := (min_le_left _ _).trans_lt (by linarith)
  have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hr₀_pos (by positivity : 0 < L / α + 1))
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_lt : L / ((N : ℝ) * α) < r₀ := by
    have hinvN : 1 / (N : ℝ) < r₀ / (L / α + 1) := by simpa [N] using hN₀
    calc L / ((N : ℝ) * α) = (L / α) * (1 / (N : ℝ)) := by ring
      _ ≤ (L / α + 1) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (L / α + 1) * (r₀ / (L / α + 1)) := mul_lt_mul_of_pos_left hinvN (by positivity)
      _ = r₀ := mul_div_cancel₀ r₀ (by positivity)
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ γ : ℝ → E, ContinuousOn γ (Set.Icc 0 ((k : ℝ) / N)) ∧ γ 0 = x₁ ∧
        (∀ t ∈ Set.Icc 0 ((k : ℝ) / N), f (γ t) = p t) ∧
        (∀ t ∈ Set.Icc 0 ((k : ℝ) / N), γ t ∈ Metric.closedBall x₁ (L / α + 1)) ∧
        dist (γ ((k : ℝ) / N)) x₁ ≤ ((k : ℝ) / N) * (L / α) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ x₁, continuousOn_const, rfl, fun t ht ↦ ?_,
        fun _ _ ↦ by rw [Metric.mem_closedBall, dist_self]; positivity, by simp⟩
      have ht0 : t = 0 := by simp only [Nat.cast_zero, zero_div, Set.mem_Icc] at ht; linarith
      rw [ht0, hp0]
    | succ k ih =>
      obtain ⟨γk, hγk_cont, hγk0, hγk_f, hγk_K, hγk_end⟩ := ih (Nat.le_of_succ_le hk)
      let a : ℝ := (k : ℝ) / N
      let b : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have ha_nn : 0 ≤ a := by positivity
      have hab : a < b := by
        dsimp [a, b]; rw [div_lt_div_iff_of_pos_right hN_pos]; push_cast; linarith
      have hb_le : b ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
      let zk : E := γk a
      have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_nn, hab.le.trans hb_le⟩
      have hzk_f : f zk = p a := hγk_f a ⟨ha_nn, le_rfl⟩
      have hzk_dist : dist zk x₁ ≤ L / α := hγk_end.trans <| by
        simpa using mul_le_mul_of_nonneg_right ha_Icc.2 (div_nonneg hL hα.le)
      have hzk_inj : Set.InjOn f (Metric.closedBall zk r₀) :=
        (hinjK zk (by rw [Metric.mem_closedBall]; linarith)).mono
          (Metric.closedBall_subset_ball hr₀_lt_rho)
      have hinv_cont := ContinuousOn.continuousOn_invFunOn_image_of_isCompact hf.continuousOn
        (isCompact_closedBall zk r₀) Subset.rfl hzk_inj (by simp)
      let seg : ℝ → E := fun t ↦ Function.invFunOn f (Metric.closedBall zk r₀) (p t)
      have hstep_nn : 0 ≤ L / ((N : ℝ) * α) := div_nonneg hL (by positivity)
      have hp_mem : ∀ t ∈ Set.Icc a b, p t ∈ f '' Metric.closedBall zk (L / ((N : ℝ) * α)) :=
        fun t ht ↦ hcov zk (L / ((N : ℝ) * α)) hstep_nn <| Metric.mem_closedBall.mpr <| by
          have hdist_ta : dist t a ≤ 1 / N := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            have hba : b - a = 1 / N := by dsimp [a, b]; push_cast; ring
            linarith [ht.2]
          rw [hzk_f]
          calc dist (p t) (p a) ≤ L * dist t a :=
                hp_lip t ⟨ha_nn.trans ht.1, ht.2.trans hb_le⟩ a ha_Icc
            _ ≤ L * (1 / N) := mul_le_mul_of_nonneg_left hdist_ta hL
            _ = α * (L / ((N : ℝ) * α)) := by field_simp [hα.ne']
      have hp_sub_r₀ : ∀ t ∈ Set.Icc a b, p t ∈ f '' Metric.closedBall zk r₀ := fun t ht ↦
        image_mono (Metric.closedBall_subset_closedBall hstep_lt.le) (hp_mem t ht)
      have hseg_cont : ContinuousOn seg (Set.Icc a b) :=
        hinv_cont.comp (hp_cont.mono fun t ht ↦ ⟨ha_nn.trans ht.1, ht.2.trans hb_le⟩) hp_sub_r₀
      have hseg_mem : ∀ t ∈ Set.Icc a b, seg t ∈ Metric.closedBall zk r₀ :=
        fun t ht ↦ Function.invFunOn_mem (hp_sub_r₀ t ht)
      have hseg_f : ∀ t ∈ Set.Icc a b, f (seg t) = p t :=
        fun t ht ↦ Function.invFunOn_eq (hp_sub_r₀ t ht)
      have hseg_a : seg a = zk := hzk_inj (hseg_mem a ⟨le_rfl, hab.le⟩)
        (Metric.mem_closedBall_self hr₀_pos.le) ((hseg_f a ⟨le_rfl, hab.le⟩).trans hzk_f.symm)
      have hseg_b_dist : dist (seg b) zk ≤ L / ((N : ℝ) * α) := by
        obtain ⟨z', hz'_ball, hfz'⟩ := hp_mem b ⟨hab.le, le_rfl⟩
        rw [hzk_inj (hseg_mem b ⟨hab.le, le_rfl⟩)
          (Metric.closedBall_subset_closedBall hstep_lt.le hz'_ball)
          ((hseg_f b ⟨hab.le, le_rfl⟩).trans hfz'.symm)]
        exact Metric.mem_closedBall.mp hz'_ball
      let γ : ℝ → E := fun t ↦ if t ≤ a then γk t else seg t
      have hIcc_eq : Set.Icc (0 : ℝ) b = Set.Icc 0 a ∪ Set.Icc a b := by
        ext t; simp only [Set.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨h0, hb⟩ ↦ (le_or_gt t a).imp (fun ha ↦ ⟨h0, ha⟩) (fun ha ↦ ⟨ha.le, hb⟩),
          Or.rec (fun ⟨h0, ha⟩ ↦ ⟨h0, ha.trans hab.le⟩) (fun ⟨ha, hb⟩ ↦ ⟨ha_nn.trans ha, hb⟩)⟩
      have hγ_0a : Set.EqOn γ γk (Set.Icc 0 a) := fun t ht ↦ by simp [γ, ht.2]
      have hγ_ab : Set.EqOn γ seg (Set.Icc a b) := fun t ht ↦ by
        dsimp [γ]; split_ifs with hta
        · rw [le_antisymm hta ht.1]; exact hseg_a.symm
        · rfl
      refine ⟨γ, hIcc_eq ▸ (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
          ⟨hγk_cont.congr hγ_0a, hseg_cont.congr hγ_ab⟩,
        by simp [γ, ha_nn, hγk0], fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
      · rcases (hIcc_eq ▸ ht) with ht0a | htab
        · rw [hγ_0a ht0a]; exact hγk_f t ht0a
        · rw [hγ_ab htab]; exact hseg_f t htab
      · rcases (hIcc_eq ▸ ht) with ht0a | htab
        · rw [hγ_0a ht0a]; exact hγk_K t ht0a
        · rw [hγ_ab htab, Metric.mem_closedBall]
          calc dist (seg t) x₁ ≤ dist (seg t) zk + dist zk x₁ := dist_triangle _ _ _
            _ ≤ r₀ + L / α := add_le_add (Metric.mem_closedBall.mp (hseg_mem t htab)) hzk_dist
            _ ≤ L / α + 1 := by linarith
      · rw [hγ_ab ⟨hab.le, le_rfl⟩]
        calc dist (seg b) x₁ ≤ dist (seg b) zk + dist zk x₁ := dist_triangle _ _ _
          _ ≤ L / ((N : ℝ) * α) + a * (L / α) := add_le_add hseg_b_dist hγk_end
          _ = b * (L / α) := by dsimp [a, b]; push_cast; field_simp [hN_pos.ne', hα.ne']; ring
  obtain ⟨γ, hγ_cont, hγ0, hγ_f, hγ_K, _⟩ := hind N le_rfl
  rw [div_self hN_pos.ne'] at hγ_cont hγ_f hγ_K
  exact ⟨γ, hγ_cont, hγ0, hγ_f, hγ_K⟩

/-- **Arutyunov–Zhukovskiy global inversion theorem** (`Pall2.tex`, Theorem `\ref{thm:AruZhu}`,
global `isAlphaCovering` formulation): on a proper real normed space `E`, every continuous,
locally injective, `α`-covering map `f : E → E` is globally invertible with `α⁻¹`-Lipschitz
inverse. -/
theorem globallyInvertible_of_continuous_locallyInjective_isAlphaCovering
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {α : ℝ} {f : E → E}
    (hf : Continuous f) (hinj : isLocallyInjective f) (hcov : isAlphaCovering α f) :
    ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
      LipschitzWith (Real.toNNReal α⁻¹) finv := by
  have hα : 0 < α := (isAlphaCovering_iff.mp hcov).1
  have hcov_cl := (isAlphaCovering_iff.mp hcov).2
  have hball : ∀ x : E, ∀ r > (0 : ℝ), Metric.ball (f x) (α * r) ⊆ f '' Metric.ball x r :=
    fun x _ hr ↦ ball_subset_image_ball_of_isAlphaCovering hcov x hr
  have hsurj : Function.Surjective f := fun y ↦ by
    let r : ℝ := (dist y (f 0) + 1) / α
    have hy_ball : y ∈ Metric.ball (f 0) (α * r) := by
      rw [Metric.mem_ball, show α * r = dist y (f 0) + 1 by dsimp [r]; field_simp [hα.ne']]
      linarith
    obtain ⟨x, _, hfx⟩ := hball 0 r (div_pos (by positivity) hα) hy_ball
    exact ⟨x, hfx⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ hfx_eq ↦ by
    let y : E := f x₁
    have hx₂_y : f x₂ = y := hfx_eq.symm
    let γ₀ : ℝ → E := fun t ↦ (1 - t) • x₁ + t • x₂
    have hγ₀_cont : Continuous γ₀ := by fun_prop
    have hγ₀0 : γ₀ 0 = x₁ := by simp [γ₀]
    have hγ₀1 : γ₀ 1 = x₂ := by simp [γ₀]
    obtain ⟨ρ₀, hρ₀, hinjK₀⟩ := exists_pos_injOn_ball_of_isCompact hinj
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hγ₀_cont)
    obtain ⟨p₀, L, hL, hp₀_lip, hp₀0, hp₀1, hp₀_approx⟩ :=
      exists_lipschitz_loop_approx (hf.comp hγ₀_cont).continuousOn
        (by rw [hγ₀0] : f (γ₀ 0) = y) (by simp [hγ₀1, hx₂_y] : f (γ₀ 1) = y)
        (by positivity : 0 < α * (ρ₀ / 2))
    let K : Set E := Metric.closedBall x₁ (L / α + 1)
    obtain ⟨ρ₁, hρ₁, hinjK⟩ := exists_pos_injOn_ball_of_isCompact hinj (isCompact_closedBall _ _)
    let H : ℝ → ℝ → E := fun s t ↦ (1 - s) • p₀ t + s • y
    have hp₀_cont : Continuous p₀ := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L)
      fun t₁ t₂ ↦ by simpa [Real.coe_toNNReal L hL] using hp₀_lip t₁ t₂).continuous
    have hH_cont : ∀ s : ℝ, ContinuousOn (H s) (Set.Icc 0 1) :=
      fun s ↦ ((continuous_const.smul hp₀_cont).add continuous_const).continuousOn
    have hH_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
          dist (H s t₁) (H s t₂) ≤ L * dist t₁ t₂ := fun s hs t₁ _ t₂ _ ↦ by
      rw [dist_eq_norm, show H s t₁ - H s t₂ = (1 - s) • (p₀ t₁ - p₀ t₂) by
        dsimp [H]; rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
      calc (1 - s) * ‖p₀ t₁ - p₀ t₂‖ ≤ 1 * ‖p₀ t₁ - p₀ t₂‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg _)
        _ ≤ L * dist t₁ t₂ := by rw [one_mul, ← dist_eq_norm]; exact hp₀_lip t₁ t₂
    have hH0 : ∀ s : ℝ, H s 0 = f x₁ := fun s ↦ by
      dsimp [H, y]; rw [hp₀0, ← add_smul, sub_add_cancel, one_smul]
    have hH1 : ∀ s : ℝ, H s 1 = y := fun s ↦ by
      dsimp [H]; rw [hp₀1, ← add_smul, sub_add_cancel, one_smul]
    have hlifts : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ γ : ℝ → E, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = x₁ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, f (γ t) = H s t) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K) :=
      fun s hs ↦ exists_continuousOn_lift_of_lipschitz hα hL hρ₁ hcov_cl hf x₁ hinjK
        (hH_cont s) (hH_lip s hs) (hH0 s)
    let γs : Set.Icc (0 : ℝ) 1 → (ℝ → E) := fun s ↦ (hlifts s.1 s.2).choose
    have hγs_cont (s : Set.Icc (0 : ℝ) 1) := (hlifts s.1 s.2).choose_spec.1
    have hγs_0 (s : Set.Icc (0 : ℝ) 1) := (hlifts s.1 s.2).choose_spec.2.1
    have hγs_f (s : Set.Icc (0 : ℝ) 1) := (hlifts s.1 s.2).choose_spec.2.2.1
    have hγs_K (s : Set.Icc (0 : ℝ) 1) := (hlifts s.1 s.2).choose_spec.2.2.2
    let s0 : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let s1 : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
    have hγ_s0_eq : γs s0 1 = x₂ := by
      have hdist := path_dist_lt_of_f_dist_lt hα hρ₀ hball hγ₀_cont.continuousOn (hγs_cont s0)
        (by rw [hγ₀0, hγs_0]) (fun t ht ↦ hinjK₀ (γ₀ t) (mem_image_of_mem γ₀ ht))
        (fun t ht ↦ by rw [hγs_f s0 t ht]; simpa [H, s0, norm_sub_rev] using hp₀_approx t ht)
      have hmem1 : γs s0 1 ∈ Metric.ball x₂ ρ₀ := hγ₀1 ▸ Metric.ball_subset_ball
        (half_le_self hρ₀.le) (by simpa [dist_comm] using hdist 1 (right_mem_Icc.mpr zero_le_one))
      exact (hγ₀1 ▸ hinjK₀ (γ₀ 1) (mem_image_of_mem γ₀ (right_mem_Icc.mpr zero_le_one)))
        hmem1 (Metric.mem_ball_self hρ₀)
        (by rw [hγs_f s0 1 (right_mem_Icc.mpr zero_le_one), hH1, hx₂_y])
    have hγ_s1_eq : γs s1 1 = x₁ := by
      have hdist := path_dist_lt_of_f_dist_lt hα hρ₁ hball continuousOn_const (hγs_cont s1)
        (by rw [hγs_0]) (fun _ _ ↦ hinjK x₁ (Metric.mem_closedBall_self (by positivity)))
        (fun t ht ↦ by
          rw [hγs_f s1 t ht]; dsimp only [H, s1, y]
          rw [sub_self, zero_smul, zero_add, one_smul, sub_self, norm_zero]; positivity)
      have hmem1 : γs s1 1 ∈ Metric.ball x₁ ρ₁ := Metric.ball_subset_ball
        (half_le_self hρ₁.le) (by simpa [dist_comm] using hdist 1 (right_mem_Icc.mpr zero_le_one))
      exact (hinjK x₁ (Metric.mem_closedBall_self (by positivity)))
        hmem1 (Metric.mem_ball_self hρ₁) (by rw [hγs_f s1 1 (right_mem_Icc.mpr zero_le_one), hH1])
    let Mbd : ℝ := L + ‖y‖ + 1
    have hMbd_pos : 0 < Mbd := by positivity
    have hp₀_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p₀ t - y‖ < Mbd := fun t ht ↦ by
      have h1 := hp₀_lip t 0
      rw [hp₀0, dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at h1
      calc ‖p₀ t - y‖ ≤ L * t := h1
        _ ≤ L * 1 := mul_le_mul_of_nonneg_left ht.2 hL
        _ < Mbd := by linarith [norm_nonneg y]
    let endpoint : Set.Icc (0 : ℝ) 1 → E := fun s ↦ γs s 1
    have hloc_const : IsLocallyConstant endpoint := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro s
      let δs : ℝ := (α * (ρ₁ / 2)) / Mbd
      have hδs : 0 < δs := div_pos (by positivity) hMbd_pos
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds s hδs) fun s' hs' ↦ ?_
      have hdist_s : |s.1 - s'.1| < δs := by
        simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hs'
      have hdist := path_dist_lt_of_f_dist_lt hα hρ₁ hball (hγs_cont s) (hγs_cont s')
        (by rw [hγs_0, hγs_0]) (fun t ht ↦ hinjK (γs s t) (hγs_K s t ht))
        (fun t ht ↦ by
          rw [hγs_f s t ht, hγs_f s' t ht, show H s.1 t - H s'.1 t = (s'.1 - s.1) • (p₀ t - y)
            by dsimp [H]; simp only [sub_smul, one_smul, smul_sub]; abel,
            norm_smul, Real.norm_eq_abs, abs_sub_comm]
          calc |s.1 - s'.1| * ‖p₀ t - y‖ ≤ |s.1 - s'.1| * Mbd :=
                mul_le_mul_of_nonneg_left (hp₀_bd t ht).le (abs_nonneg _)
            _ < δs * Mbd := mul_lt_mul_of_pos_right hdist_s hMbd_pos
            _ = α * (ρ₁ / 2) := div_mul_cancel₀ _ hMbd_pos.ne')
      have hmem1 : γs s' 1 ∈ Metric.ball (γs s 1) ρ₁ := Metric.ball_subset_ball
        (half_le_self hρ₁.le) (by simpa [dist_comm] using hdist 1 (right_mem_Icc.mpr zero_le_one))
      exact (hinjK (γs s 1) (hγs_K s 1 (right_mem_Icc.mpr zero_le_one))
        (Metric.mem_ball_self hρ₁) hmem1
        (by rw [hγs_f s 1 (right_mem_Icc.mpr zero_le_one),
          hγs_f s' 1 (right_mem_Icc.mpr zero_le_one), hH1, hH1])).symm
    have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    exact (hγ_s0_eq.symm.trans ((hloc_const.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ s0) (Set.mem_univ s1)).trans hγ_s1_eq)).symm
  let finv : E → E := Function.invFun f
  have hleft : Function.LeftInverse finv f := Function.leftInverse_invFun hf_inj
  have hright : Function.RightInverse finv f := Function.rightInverse_invFun hsurj
  refine ⟨finv, hleft, hright, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.coe_toNNReal α⁻¹ (inv_nonneg.mpr hα.le)]
  have hmul : α * dist (finv y₁) (finv y₂) ≤ dist y₁ y₂ := by
    by_contra! hlt
    have hdiv_lt0 : dist y₁ y₂ / α < dist (finv y₁) (finv y₂) := (div_lt_iff₀' hα).mpr hlt
    let r : ℝ := (dist y₁ y₂ / α + dist (finv y₁) (finv y₂)) / 2
    have hr_pos : 0 < r := by
      have h0 : 0 ≤ dist y₁ y₂ / α := div_nonneg dist_nonneg hα.le
      dsimp [r]; linarith
    have hy₂_ball : y₂ ∈ Metric.ball (f (finv y₁)) (α * r) := by
      rw [hright y₁, Metric.mem_ball, dist_comm]
      exact (div_lt_iff₀' hα).mp (by dsimp [r]; linarith)
    obtain ⟨z, hz_ball, hfz⟩ := hball (finv y₁) r hr_pos hy₂_ball
    rw [hf_inj (hfz.trans (hright y₂).symm), Metric.mem_ball, dist_comm] at hz_ball
    linarith [show r < dist (finv y₁) (finv y₂) by dsimp [r]; linarith]
  calc dist (finv y₁) (finv y₂) = α⁻¹ * (α * dist (finv y₁) (finv y₂)) := by field_simp [hα.ne']
    _ ≤ α⁻¹ * dist y₁ y₂ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)

/-- **Arutyunov–Zhukovskiy global inversion theorem** (`Pall2.tex`, Theorem `\ref{thm:AruZhu}`):
on a proper real normed space `E` (including every finite-dimensional real normed space), if
`f : E → E` is continuous, locally injective, and `α`-covering at every `x : E`, then `f` admits
a global inverse `finv : E → E` that is `α⁻¹`-Lipschitz. -/
theorem globallyInvertible_of_continuous_locallyInjective_coveringAt
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {α : ℝ} {f : E → E}
    (hf : Continuous f) (hinj : isLocallyInjective f) (hcov : ∀ x : E, coveringAt α f x) :
    ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
      LipschitzWith (Real.toNNReal α⁻¹) finv :=
  globallyInvertible_of_continuous_locallyInjective_isAlphaCovering hf hinj
    (isAlphaCovering_of_forall_coveringAt hf hcov)

/-- Homeomorphism form of `thm:AruZhu` (`Pall2.tex:389-412, 420`): under the hypotheses of
`globallyInvertible_of_continuous_locallyInjective_coveringAt`, `f` is a global homeomorphism
`E ≃ₜ E` with `α⁻¹`-Lipschitz inverse. -/
theorem homeomorph_of_continuous_locallyInjective_coveringAt
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {α : ℝ} {f : E → E}
    (hf : Continuous f) (hinj : isLocallyInjective f) (hcov : ∀ x : E, coveringAt α f x) :
    ∃ e : E ≃ₜ E, (e : E → E) = f ∧ LipschitzWith (Real.toNNReal α⁻¹) e.symm := by
  obtain ⟨finv, hleft, hright, hlip⟩ :=
    globallyInvertible_of_continuous_locallyInjective_coveringAt hf hinj hcov
  let eqv : E ≃ E := ⟨f, finv, hleft, hright⟩
  let e : E ≃ₜ E := ⟨eqv, hf, hlip.continuous⟩
  exact ⟨e, rfl, hlip⟩

end ArutyunovZhukovskiy

/-! ### 3. Strict First-Order Approximations (`ex:strapprox`) -/

section StrictFirstOrderApprox

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every strict Fréchet derivative gives a strict first-order approximation
(`Pall2.tex`, Example `\ref{ex:strapprox}`). -/
theorem isStrictFirstOrderApprox_of_hasStrictFDerivAt {f : E → F} {L : E →L[ℝ] F} {xBar : E}
    (hf : HasStrictFDerivAt f L xBar) :
    isStrictFirstOrderApprox f (fun x ↦ f xBar + L (x - xBar)) xBar := by
  rw [isStrictFirstOrderApprox_iff]
  refine ⟨by simp, lipBound_eq_zero_iff.mpr fun ε hε ↦ ?_⟩
  have hbd : ∀ᶠ p : E × E in 𝓝 (xBar, xBar),
      ‖f p.1 - f p.2 - L (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖ := hf.isLittleO.bound hε
  rw [nhds_prod_eq] at hbd
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := Filter.mem_prod_iff.mp hbd
  rw [isLocallyLipschitzWithAt_iff]
  refine ⟨hε.le, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have heq : (f - fun x ↦ f xBar + L (x - xBar)) x₁ -
      (f - fun x ↦ f xBar + L (x - xBar)) x₂ = f x₁ - f x₂ - L (x₁ - x₂) := by
    simp only [Pi.sub_apply]
    calc (f x₁ - (f xBar + L (x₁ - xBar))) - (f x₂ - (f xBar + L (x₂ - xBar)))
        = (f x₁ - f x₂) - (L (x₁ - xBar) - L (x₂ - xBar)) := by abel
      _ = (f x₁ - f x₂) - L ((x₁ - xBar) - (x₂ - xBar)) := by rw [← map_sub]
      _ = f x₁ - f x₂ - L (x₁ - x₂) := by rw [sub_sub_sub_cancel_right]
  exact heq ▸ hsub (Set.mk_mem_prod hx₁.1 hx₂.2)

/-- Every strict Fréchet derivative gives a strict `μ`-estimator for every `μ ≥ 0`. -/
theorem isStrictMuEstimator_of_hasStrictFDerivAt {f : E → F} {L : E →L[ℝ] F} {xBar : E}
    {μ : ℝ} (hμ : 0 ≤ μ) (hf : HasStrictFDerivAt f L xBar) :
    isStrictMuEstimator μ f (fun x ↦ f xBar + L (x - xBar)) xBar :=
  (isStrictFirstOrderApprox_of_hasStrictFDerivAt hf).isStrictMuEstimator hμ

/-- Any positively homogeneous map `d` making `x ↦ f xBar + d (x - xBar)` a strict first-order
approximation of `f` at `xBar` is automatically the right-hand directional derivative of `f` at
`xBar` in every direction `v` (`Pall2.tex`, Example `\ref{ex:strapprox}`). -/
theorem hasDerivWithinAt_of_isStrictFirstOrderApprox_posHom {f d : E → F} {xBar : E}
    (hd : isPositivelyHomogeneous d)
    (ha : isStrictFirstOrderApprox f (fun x ↦ f xBar + d (x - xBar)) xBar) (v : E) :
    HasDerivWithinAt (fun t : ℝ ↦ f (xBar + t • v)) (d v) (Set.Ioi 0) 0 := by
  rw [isPositivelyHomogeneous_iff] at hd; rw [isStrictFirstOrderApprox_iff] at ha
  have hd0 : d 0 = 0 := by simpa using hd 0 le_rfl 0
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (lt_irrefl (0 : ℝ)),
    Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let ε' : ℝ := ε / (‖v‖ + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨_, U, hU, hbd⟩ := isLocallyLipschitzWithAt_iff.mp (lipBound_eq_zero_iff.mp ha.2 ε' hε')
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r / (‖v‖ + 1), div_pos hr (by positivity), fun t (ht_pos : 0 < t) ht_dist ↦ ?_⟩
  have hxt_mem : xBar + t • v ∈ U := hrU <| mem_ball.mpr <| by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_lt : t < r / (‖v‖ + 1) := by
      simpa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] using ht_dist
    calc t * ‖v‖ ≤ (r / (‖v‖ + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right ht_lt.le (norm_nonneg v)
      _ < (r / (‖v‖ + 1)) * (‖v‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hr (by positivity))
      _ = r := div_mul_cancel₀ r (by positivity)
  have hineq := hbd (xBar + t • v) hxt_mem xBar (mem_of_mem_nhds hU)
  simp only [Pi.sub_apply, add_sub_cancel_left, sub_self, hd0, add_zero, sub_zero] at hineq
  rw [hd t ht_pos.le v, norm_smul, Real.norm_of_nonneg ht_pos.le] at hineq
  rw [dist_eq_norm, slope_def_module, sub_zero, zero_smul, add_zero, show
    t⁻¹ • (f (xBar + t • v) - f xBar) - d v = t⁻¹ • (f (xBar + t • v) - (f xBar + t • d v)) by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]; abel,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
  calc t⁻¹ * ‖f (xBar + t • v) - (f xBar + t • d v)‖
      ≤ t⁻¹ * (ε' * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr ht_pos.le)
    _ = ε' * ‖v‖ := by field_simp [ht_pos.ne']
    _ < ε' * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε'
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Strong Bouligand differentiability (`Pall2.tex:532-543`, `[FacPan03, Def. 3.1.2]`):
if `f` is locally Lipschitz around `xBar`, `d` is positively homogeneous, and
`lipBound (f - (fun x ↦ f xBar + d (x - xBar))) xBar = 0`, then `x ↦ f xBar + d (x - xBar)` is a
strict first-order approximation of `f` at `xBar` and `d v` is the directional derivative of `f`
at `xBar` in every direction `v`. -/
theorem isStrictFirstOrderApprox_bouligand {f d : E → F} {xBar : E}
    (_hlip : lipBound f xBar < ⊤) (hd : isPositivelyHomogeneous d)
    (happrox : lipBound (f - fun x ↦ f xBar + d (x - xBar)) xBar = 0) :
    isStrictFirstOrderApprox f (fun x ↦ f xBar + d (x - xBar)) xBar ∧
      ∀ v : E, HasDerivWithinAt (fun t : ℝ ↦ f (xBar + t • v)) (d v) (Set.Ioi 0) 0 := by
  have hd0 : d 0 = 0 := by simpa using (isPositivelyHomogeneous_iff.mp hd) 0 le_rfl 0
  have ha : isStrictFirstOrderApprox f (fun x ↦ f xBar + d (x - xBar)) xBar :=
    isStrictFirstOrderApprox_iff.mpr ⟨by simp [hd0], happrox⟩
  exact ⟨ha, hasDerivWithinAt_of_isStrictFirstOrderApprox_posHom hd ha⟩

end StrictFirstOrderApprox

/-! ### 4. Remark `rem:strmuestpro`: Properties, Erratum 1 Disproof, and Sharp Repairs -/

section RemarkStrmUestPro

section GeneralMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Negating a function preserves `lipBound`. -/
theorem lipBound_neg (f : E → F) (xBar : E) : lipBound (-f) xBar = lipBound f xBar := by
  have hiff (ℓ : ℝ) : isLocallyLipschitzWithAt ℓ (-f) xBar ↔ isLocallyLipschitzWithAt ℓ f xBar := by
    simp only [isLocallyLipschitzWithAt_iff, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  simp only [lipBound_def, hiff]

/-- If `lipBound (f - h) xBar < ⊤`, then `h` is locally Lipschitz around `xBar` iff `f` is. -/
theorem lipBound_lt_top_iff_of_lipBound_sub_lt_top {f h : E → F} {xBar : E}
    (hsub : lipBound (f - h) xBar < ⊤) : lipBound h xBar < ⊤ ↔ lipBound f xBar < ⊤ := by
  have hsub_rev : lipBound (h - f) xBar < ⊤ := by
    rwa [show h - f = -(f - h) by ext x; simp, lipBound_neg]
  refine ⟨fun hh ↦ ?_, fun hf ↦ ?_⟩
  · have hle : lipBound f xBar ≤ lipBound h xBar + lipBound (h - f) xBar := by
      simpa only [show h - (h - f) = f by ext x; simp] using lipBound_sub_le_add h (h - f) xBar
    exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hh, hsub_rev⟩)
  · have hle : lipBound h xBar ≤ lipBound f xBar + lipBound (f - h) xBar := by
      simpa only [show f - (f - h) = h by ext x; simp] using lipBound_sub_le_add f (f - h) xBar
    exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hsub⟩)

/-- `Pall2.tex`, Remark `\ref{rem:strmuestpro}` `(i)`: if `h` is a strict `μ`-estimator of `f` at
`xBar`, then `h` is locally Lipschitz around `xBar` iff `f` is. -/
theorem rem_strmuestpro_i_lipBound_lt_top_iff {μ : ℝ} {f h : E → F} {xBar : E}
    (hest : isStrictMuEstimator μ f h xBar) : lipBound h xBar < ⊤ ↔ lipBound f xBar < ⊤ :=
  lipBound_lt_top_iff_of_lipBound_sub_lt_top
    ((isStrictMuEstimator_iff.mp hest).2.2.trans_lt ENNReal.ofReal_lt_top)

/-- Concrete non-locally-Lipschitz witness for `rem:strmuestpro` `(i)` (`Pall2.tex:554-557`):
`x ↦ √|x|` fails to be locally Lipschitz at `0` (`lipBound = ⊤`), yet admits a strict `0`-estimator
at `0`. -/
theorem rem_strmuestpro_i_nonLip_admits_estimator :
    let f : ℝ → ℝ := fun x ↦ Real.sqrt |x|
    lipBound f 0 = ⊤ ∧ ∃ h : ℝ → ℝ, isStrictMuEstimator 0 f h 0 ∧ lipBound h 0 = ⊤ := by
  intro f
  have htop : lipBound f 0 = ⊤ := lipBound_eq_top_iff.mpr fun ⟨ℓ, hℓ⟩ ↦ by
    obtain ⟨hℓ0, U, hU, hlip⟩ := isLocallyLipschitzWithAt_iff.mp hℓ
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    let c : ℝ := min (δ / 2) (1 / (4 * (ℓ + 1) ^ 2))
    have hc_pos : 0 < c := lt_min (half_pos hδ) (div_pos one_pos (by positivity))
    have hc_lt : c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hcU : c ∈ U := hball <| mem_ball.mpr <| by
      simpa [Real.dist_eq, sub_zero, abs_of_pos hc_pos] using hc_lt
    have hineq := hlip c hcU 0 (mem_of_mem_nhds hU)
    simp only [f, abs_zero, Real.sqrt_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hc_pos,
      abs_of_nonneg (Real.sqrt_nonneg c)] at hineq
    have hsqrt_le : Real.sqrt c ≤ 1 / (2 * (ℓ + 1)) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq <| by
        rw [show (1 / (4 * (ℓ + 1) ^ 2) : ℝ) = (1 / (2 * (ℓ + 1))) ^ 2 by field_simp; ring,
          Real.sqrt_sq (by positivity)]
    have hmul : Real.sqrt c * (2 * (ℓ + 1)) ≤ 1 := calc
      Real.sqrt c * (2 * (ℓ + 1)) ≤ (1 / (2 * (ℓ + 1))) * (2 * (ℓ + 1)) := by gcongr
      _ = 1 := by field_simp
    have h2 : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc_pos.le).symm
    nlinarith [Real.sqrt_pos.mpr hc_pos]
  refine ⟨htop, f, isStrictMuEstimator_iff.mpr ⟨le_rfl, rfl, ?_⟩, htop⟩
  rw [sub_self, show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, lipBound_const]; exact zero_le

/-- Sharp repair of `rem:strmuestpro` `(ii)` (`Pall2.tex:563-565`): whenever `0 ≤ μ` and
`lipBound f xBar ≤ ENNReal.ofReal μ`, the constant map `x ↦ f xBar` is a strict `μ`-estimator
of `f` at `xBar`. -/
theorem rem_strmuestpro_ii_const_repairs {f : E → F} {xBar : E} {μ : ℝ} (hμ : 0 ≤ μ)
    (hlip : lipBound f xBar ≤ ENNReal.ofReal μ) :
    isStrictMuEstimator μ f (fun _ ↦ f xBar) xBar := by
  rw [isStrictMuEstimator_iff]
  refine ⟨hμ, rfl, ?_⟩
  simpa only [show f - (fun _ ↦ f xBar) = fun x ↦ f x + (-f xBar) by ext x; simp [sub_eq_add_neg],
    lipBound_congr_add_const] using hlip

/-- Sharp repair when `f xBar = 0`: `0` is a strict `μ`-estimator of `f` at `xBar` for every
`μ ≥ lipBound f xBar` (replacing the erroneous inequality `μ < lip(f; xBar)` in `Pall2.tex:565`).
-/
theorem rem_strmuestpro_ii_zero_repair {f : E → F} {xBar : E} {μ : ℝ} (hμ : 0 ≤ μ)
    (hf0 : f xBar = 0) (hlip : lipBound f xBar ≤ ENNReal.ofReal μ) :
    isStrictMuEstimator μ f (fun _ ↦ 0) xBar := by
  simpa only [hf0] using rem_strmuestpro_ii_const_repairs hμ hlip

/-- Unconditional self-estimator (`Pall2.tex:565-567`): every map `f` admits itself as a strict
`μ`-estimator at `xBar` for all `μ ≥ 0`. -/
theorem rem_strmuestpro_ii_self (f : E → F) (xBar : E) {μ : ℝ} (hμ : 0 ≤ μ) :
    isStrictMuEstimator μ f f xBar := by
  rw [isStrictMuEstimator_iff]; refine ⟨hμ, rfl, ?_⟩
  rw [sub_self, show (0 : E → F) = fun _ ↦ 0 from rfl, lipBound_const]; exact zero_le

/-- Literal counterexample to `rem:strmuestpro` `(ii)` (`Pall2.tex:563-565`):
1. For `id : ℝ → ℝ` at `0`, `lipBound id 0 = 1`, so `1 / 2 < lip(id; 0)`, yet `fun _ ↦ 0` is not
   a strict `(1 / 2)`-estimator of `id` at `0`.
2. For `x ↦ x + 1` at `0`, `lipBound = 1 < ⊤`, yet `fun _ ↦ 0` fails to be a strict `μ`-estimator
   for every `μ : ℝ` (including `0 ≤ μ < 1`) because `f 0 ≠ 0`. -/
theorem rem_strmuestpro_ii_zero_counterexample :
    (lipBound (id : ℝ → ℝ) 0 = 1 ∧ ENNReal.ofReal (1 / 2 : ℝ) < lipBound (id : ℝ → ℝ) 0 ∧
      ¬ isStrictMuEstimator (1 / 2) (id : ℝ → ℝ) (fun _ ↦ 0) 0) ∧
    (lipBound (fun x : ℝ ↦ x + 1) 0 = 1 ∧
      ∀ μ : ℝ, ¬ isStrictMuEstimator μ (fun x : ℝ ↦ x + 1) (fun _ ↦ 0) 0) := by
  have hid_eq : lipBound (id : ℝ → ℝ) 0 = 1 := le_antisymm
    (by simpa only [ENNReal.ofReal_one] using lipBound_le_ofReal
          (isLocallyLipschitzWithAt_iff.mpr
            ⟨zero_le_one, Set.univ, Filter.univ_mem, fun x₁ _ x₂ _ ↦ by simp⟩))
    (by
      rw [lipBound_def]; refine le_sInf fun q ⟨ℓ, hℓ, hq⟩ ↦ hq ▸ ?_
      obtain ⟨hℓ0, U, hU, hlip⟩ := isLocallyLipschitzWithAt_iff.mp hℓ
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
      have hmem : δ / 2 ∈ U := hball <| mem_ball.mpr <| by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
      have hineq := hlip (δ / 2) hmem 0 (mem_of_mem_nhds hU)
      simp only [id_eq, sub_zero, Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hineq
      have h1le : 1 ≤ ℓ := by by_contra! hlt; nlinarith [half_pos hδ]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h1le)
  have hid_not : ¬ isStrictMuEstimator (1 / 2) (id : ℝ → ℝ) (fun _ ↦ 0) 0 := by
    rw [isStrictMuEstimator_iff]; rintro ⟨_, _, hle⟩
    rw [show (id - fun _ : ℝ ↦ (0 : ℝ)) = id by ext x; simp, hid_eq] at hle; norm_num at hle
  have hshift_eq : lipBound (fun x : ℝ ↦ x + 1) 0 = 1 := by
    rw [show (fun x : ℝ ↦ x + 1) = fun x ↦ id x + (1 : ℝ) from rfl,
      lipBound_congr_add_const, hid_eq]
  have hshift_not : ∀ μ : ℝ, ¬ isStrictMuEstimator μ (fun x : ℝ ↦ x + 1) (fun _ ↦ 0) 0 :=
    fun μ h ↦ by rw [isStrictMuEstimator_iff] at h; norm_num at h
  refine ⟨⟨hid_eq, ?_, hid_not⟩, hshift_eq, hshift_not⟩
  rw [hid_eq]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)

end GeneralMetric

end RemarkStrmUestPro

/-! ### 5. Proposition `pro:lopenest`: Erratum 2 Counterexample and Sharp Repairs -/

section PropositionLopenest

private lemma exists_rat_linear_surj_one_eq_zero :
    ∃ φ ψ : ℝ →ₗ[ℚ] ℝ, φ 1 = 0 ∧ ∀ y : ℝ, φ (ψ y) = y := by
  classical
  have hs : LinearIndepOn ℚ id ({1} : Set ℝ) :=
    (linearIndepOn_singleton_iff ℚ).mpr one_ne_zero
  let b : Module.Basis (hs.extend (Set.subset_univ ({1} : Set ℝ))) ℚ ℝ :=
    Module.Basis.extend hs
  let ι := hs.extend (Set.subset_univ ({1} : Set ℝ))
  let i₀ : ι := ⟨1, hs.subset_extend (Set.subset_univ _) rfl⟩
  have hbi₀ : b i₀ = 1 := Module.Basis.extend_apply_self hs i₀
  have hinf : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro hfin
    let e : ℝ ≃ (ι → ℚ) := b.repr.toEquiv.trans Finsupp.equivFunOnFinite
    exact Cardinal.not_countable_real
      (Set.countable_univ_iff.mpr (e.countable_iff.mpr inferInstance))
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  obtain ⟨e', he'_ne⟩ : ∃ e' : ℕ ↪ ι, ∀ n : ℕ, e' n ≠ i₀ := by
    by_cases h : ∃ n₀, emb n₀ = i₀
    · obtain ⟨n₀, hn₀⟩ := h
      refine ⟨⟨fun n ↦ emb (n + n₀ + 1), fun a b hab ↦ by
        have := emb.injective hab; omega⟩, fun n heq ↦ ?_⟩
      rw [← hn₀] at heq; have := emb.injective heq; omega
    · exact ⟨emb, fun n heq ↦ h ⟨n, heq⟩⟩
  let g : ι → ℝ := fun j ↦
    if j = i₀ then 0 else if j = e' 0 then b i₀
    else if h : ∃ n, e' (n + 1) = j then b (e' h.choose) else b j
  let shift : ι → ι := fun i ↦
    if i = i₀ then e' 0 else if h : ∃ n, e' n = i then e' (h.choose + 1) else i
  have hg_shift : ∀ i : ι, g (shift i) = b i := by
    intro i; by_cases hi : i = i₀
    · subst hi; dsimp [shift, g]; rw [ite_eq_left rfl, ite_eq_right (he'_ne 0), ite_eq_left rfl]
    · by_cases hex : ∃ n, e' n = i
      · have hsh : shift i = e' (hex.choose + 1) := by
          dsimp [shift]; rw [ite_eq_right hi, dite_eq_left hex]
        rw [hsh]; dsimp [g]
        have hne1 : e' (hex.choose + 1) ≠ e' 0 := fun h0 ↦ by have := e'.injective h0; omega
        have hex' : ∃ n, e' (n + 1) = e' (hex.choose + 1) := ⟨hex.choose, rfl⟩
        rw [ite_eq_right (he'_ne _), ite_eq_right hne1, dite_eq_left hex']
        have hidx : hex'.choose = hex.choose := by have := e'.injective hex'.choose_spec; omega
        rw [hidx, hex.choose_spec]
      · have hsh : shift i = i := by dsimp [shift]; rw [ite_eq_right hi, dite_eq_right hex]
        rw [hsh]; dsimp [g]
        rw [ite_eq_right hi, ite_eq_right (fun h0 ↦ hex ⟨0, h0.symm⟩),
          dite_eq_right (fun ⟨n, hn⟩ ↦ hex ⟨n + 1, hn⟩)]
  let φ : ℝ →ₗ[ℚ] ℝ := b.constr ℚ g
  let ψ : ℝ →ₗ[ℚ] ℝ := b.constr ℚ (fun i ↦ b (shift i))
  have hφ1 : φ 1 = 0 := by rw [← hbi₀]; exact (b.constr_basis (S := ℚ) g i₀).trans (ite_eq_left rfl)
  have hcomp : φ.comp ψ = LinearMap.id := b.ext fun i ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ψ, φ, Module.Basis.constr_basis]
    exact hg_shift i
  exact ⟨φ, ψ, hφ1, fun y ↦ LinearMap.congr_fun hcomp y⟩

private lemma exists_sub_Icc_avoid (a b p : ℝ) (hab : a < b) :
    ∃ a' b' : ℝ, a' < b' ∧ Set.Icc a' b' ⊆ Set.Ioo a b ∧ p ∉ Set.Icc a' b' := by
  let m : ℝ := (a + b) / 2
  have hm : m = (a + b) / 2 := rfl
  by_cases hp : p ≤ m
  · exact ⟨(m + b) / 2, (m + 3 * b) / 4, by linarith,
      fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩, fun h ↦ by linarith [h.1]⟩
  · exact ⟨(3 * a + m) / 4, (a + m) / 2, by linarith,
      fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩, fun h ↦ by linarith [h.2]⟩

/-- Literal disproof of `Pall2.tex`, Proposition `\ref{pro:lopenest}` (`Pall2.tex:582-598`)
without a locally closed graph assumption on `h`: on `ℝ → ℝ`, there exist `f` and `h` with
`isStrictMuEstimator (1 / 2) f h 0` and `lopBound h 0 = ⊤ > ENNReal.ofReal (1 / 2)`, yet
`¬ isLinearlyOpenAround f 0`. -/
theorem pro_lopenest_counterexample_without_closedGraph :
    ∃ f h : ℝ → ℝ, isStrictMuEstimator (1 / 2) f h 0 ∧ lopBound h 0 = ⊤ ∧
      ENNReal.ofReal (1 / 2 : ℝ) < lopBound h 0 ∧ ¬ isLinearlyOpenAround f 0 := by
  classical
  obtain ⟨φ, ψ, hφ1, hφψ⟩ := exists_rat_linear_surj_one_eq_zero
  let h : ℝ → ℝ := fun x ↦ if x = 0 then 0
    else if ∃ k : ℕ, φ x = (1 / 2) * x + 1 / (k + 1 : ℝ) then (1 / 2) * x - 1 else φ x
  let f : ℝ → ℝ := fun x ↦ h x - (1 / 2) * x
  have hest : isStrictMuEstimator (1 / 2) f h 0 := by
    rw [isStrictMuEstimator_iff]
    refine ⟨by norm_num, by simp [f, h], lipBound_le_ofReal (isLocallyLipschitzWithAt_iff.mpr
      ⟨by norm_num, Set.univ, Filter.univ_mem, fun x₁ _ x₂ _ ↦ ?_⟩)⟩
    rw [show (f - h) x₁ - (f - h) x₂ = -(1 / 2) * (x₁ - x₂) by simp only [Pi.sub_apply, f]; ring,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.norm_eq_abs]
  have hhit : ∀ a b y : ℝ, a < b → ∃ x ∈ Set.Ioo a b, h x = y := fun a b y hab ↦ by
    obtain ⟨a₁, b₁, hab₁, hsub₁, h0_not⟩ := exists_sub_Icc_avoid a b 0 hab
    obtain ⟨a₂, b₂, hab₂, hsub₂, h2y_not⟩ := exists_sub_Icc_avoid a₁ b₁ (2 * y) hab₁
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2 * (y - 1 / (k + 1 : ℝ)) ∉ Set.Icc a₂ b₂ := by
      by_cases hlt : 2 * y < a₂
      · exact ⟨0, fun k _ hk ↦ by
          have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
          linarith [hk.1]⟩
      · have hgt : b₂ < 2 * y := lt_of_not_ge fun hle ↦ h2y_not ⟨le_of_not_gt hlt, hle⟩
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by linarith : 0 < (2 * y - b₂) / 2)
        exact ⟨K, fun k hk hm ↦ by
          have : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
          linarith [hm.2]⟩
    let x₀ : ℝ := ψ y
    obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn (by linarith : a₂ - x₀ < (a₂ + b₂) / 2 - x₀)
    obtain ⟨δq, hδq_lo, hδq_hi⟩ := exists_rat_btwn
      (div_pos (sub_pos.mpr hab₂) (by positivity : (0 : ℝ) < 2 * (K + 1 : ℝ)))
    let pts : ℕ → ℝ := fun i ↦ x₀ + ((q₀ + (i : ℚ) * δq : ℚ) : ℝ)
    have hpts_inj : Function.Injective pts := fun i j hij ↦ by
      have h1 : ((q₀ + (i : ℚ) * δq : ℚ) : ℝ) = ((q₀ + (j : ℚ) * δq : ℚ) : ℝ) := by linarith
      exact Nat.cast_injective
        (mul_right_cancel₀ (Rat.cast_pos.mp hδq_lo).ne' (add_left_cancel (Rat.cast_injective h1)))
    have hpts_mem : ∀ i ∈ Finset.range (K + 1), pts i ∈ Set.Icc a₂ b₂ := fun i hi ↦ by
      have hi_le : (i : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hδq_pos : (0 : ℝ) < δq := hδq_lo
      dsimp [pts]; push_cast
      have hnn : 0 ≤ (i : ℝ) * (δq : ℝ) := mul_nonneg (Nat.cast_nonneg i) hδq_pos.le
      have hmul : (i : ℝ) * (δq : ℝ) < (b₂ - a₂) / 2 := calc
        (i : ℝ) * (δq : ℝ) ≤ K * (δq : ℝ) := mul_le_mul_of_nonneg_right hi_le hδq_pos.le
        _ < (K + 1 : ℝ) * ((b₂ - a₂) / (2 * (K + 1 : ℝ))) := by
            have : (K : ℝ) < K + 1 := lt_add_one _; nlinarith
        _ = (b₂ - a₂) / 2 := by field_simp [(by positivity : (K : ℝ) + 1 ≠ 0)]
      exact ⟨by linarith, by linarith⟩
    have hpts_φ : ∀ i : ℕ, φ (pts i) = y := fun i ↦ by
      let q : ℚ := q₀ + (i : ℚ) * δq
      change φ (x₀ + (q : ℝ)) = y
      have hq_smul : (q : ℝ) = q • (1 : ℝ) := by simp [Rat.smul_def]
      rw [map_add, hφψ, hq_smul, map_smul, hφ1, smul_zero, add_zero]
    let Spts : Finset ℝ := (Finset.range (K + 1)).image pts
    let Sbad : Finset ℝ := (Finset.range K).image (fun k : ℕ ↦ 2 * (y - 1 / (k + 1 : ℝ)))
    have hex_good : ∃ x ∈ Spts, x ∉ Sbad := by
      have h1 : Spts.card = K + 1 := by
        rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_range]
      have h2 : Sbad.card ≤ K := Finset.card_image_le.trans (Finset.card_range K).le
      by_contra! hsub; have := Finset.card_le_card hsub; omega
    obtain ⟨x, hx_pts, hx_nbad⟩ := hex_good
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx_pts
    have hx_Icc : pts i ∈ Set.Icc a₂ b₂ := hpts_mem i hi
    have hx_nform : ¬ ∃ k : ℕ, φ (pts i) = (1 / 2) * pts i + 1 / (k + 1 : ℝ) := by
      rintro ⟨k, hk⟩; rw [hpts_φ i] at hk
      have hxeq : pts i = 2 * (y - 1 / (k + 1 : ℝ)) := by linarith
      have hk_lt : k < K := by by_contra! hge; exact hK k hge (hxeq ▸ hx_Icc)
      exact hx_nbad (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hxeq.symm⟩)
    refine ⟨pts i, hsub₁ (Set.Ioo_subset_Icc_self (hsub₂ hx_Icc)), ?_⟩
    have hx_ne0 : pts i ≠ 0 := fun h0 ↦ h0_not (h0 ▸ Set.Ioo_subset_Icc_self (hsub₂ hx_Icc))
    dsimp [h]; rw [ite_eq_right hx_ne0, ite_eq_right hx_nform, hpts_φ i]
  have hopen_all : ∀ α : ℝ, 0 < α → isLinearlyOpenAtRateAround α h 0 := fun α hα ↦
    isLinearlyOpenAtRateAround_iff.mpr ⟨hα, Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem,
      fun x _ r hr y _ ↦ by
        obtain ⟨z, hz, hhz⟩ := hhit (x - r) (x + r) y (by linarith)
        exact ⟨z, Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1],
          by linarith [hz.2]⟩), hhz⟩⟩
  have hlop_top : lopBound h 0 = ⊤ := le_antisymm le_top <|
    le_of_forall_lt_imp_le_of_dense fun c hc ↦ by
      rcases eq_or_ne c 0 with rfl | hc0
      · exact zero_le
      · simpa only [ENNReal.ofReal_toReal hc.ne_top] using
          ofReal_le_lopBound (hopen_all c.toReal (ENNReal.toReal_pos hc0 hc.ne_top))
  have hf_not : ¬ isLinearlyOpenAround f 0 := by
    rw [isLinearlyOpenAround_iff]
    rintro ⟨α, hα⟩; rw [isLinearlyOpenAtRateAround_iff] at hα
    obtain ⟨hα_pos, U, hU, V, hV, hinc⟩ := hα
    obtain ⟨δ, hδ, hVball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hδ hα_pos)
    let y : ℝ := 1 / (k + 1 : ℝ)
    have hy_pos : 0 < y := by positivity
    have hf0 : f 0 = 0 := by simp [f, h]
    have hy_ball : y ∈ Metric.ball (f 0) (α * 1) := by
      rw [hf0, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos, mul_one]
      exact hk.trans_le (min_le_right _ _)
    have hy_V : y ∈ V := hVball <| Metric.mem_ball.mpr <| by
      rw [hf0, Real.dist_eq, sub_zero, abs_of_pos hy_pos]; exact hk.trans_le (min_le_left _ _)
    obtain ⟨x, _, hfx⟩ := hinc 0 (mem_of_mem_nhds hU) 1 one_pos ⟨hy_ball, hy_V⟩
    dsimp [f, h] at hfx
    split_ifs at hfx with hx0 hex <;> [linarith; linarith; exact hex ⟨k, by linarith⟩]
  refine ⟨f, h, hest, hlop_top, ?_, hf_not⟩
  rw [hlop_top]; exact ENNReal.ofReal_lt_top

private lemma continuousAt_sub_of_isStrictMuEstimator {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : ℝ} {f h : E → F} {xBar : E}
    (hest : isStrictMuEstimator μ f h xBar) : ContinuousAt (f - h) xBar := by
  have hh := isStrictMuEstimator_iff.mp hest
  exact continuousAt_of_isLocallyLipschitzWithAt <|
    isLocallyLipschitzWithAt_of_lipBound_lt (by linarith [hh.1])
      (hh.2.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hh.1])).mpr (lt_add_one μ)))

private lemma picard_solve_of_isStrictMuEstimator {E F : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [NormedAddCommGroup F] {μ α : ℝ} {f h : E → F} {xBar : E}
    (hα : 0 < α) (hest : isStrictMuEstimator μ f h xBar)
    (hlop : ENNReal.ofReal (α + μ) < lopBound h xBar)
    (hgraph : hasLocallyClosedGraphAt h xBar) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar (δ / 2), ∀ y : F,
      ‖y - h xBar‖ ≤ η / 2 → ‖y - f x‖ ≤ α * (δ / 2) →
        ∃ z : E, dist z x ≤ ‖y - f x‖ / α ∧ f z = y := by
  rw [isStrictMuEstimator_iff] at hest
  obtain ⟨hμ, hfx_eq, hlip_bd⟩ := hest
  obtain ⟨β, _, hlt_lo, hlt_hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlop
  have hβ_pos : 0 < β := by
    by_contra! hle; rw [ENNReal.ofReal_eq_zero.mpr hle] at hlt_lo; exact not_lt_zero hlt_lo
  have hlt_β : α + μ < β := (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mp hlt_lo
  obtain ⟨_, Uh, hUh, Vh, hVh, hinc_h⟩ :=
    isLinearlyOpenAtRateAround_iff.mp (isLinearlyOpenAtRateAround_of_lt_lopBound hβ_pos hlt_hi)
  let ℓ : ℝ := μ + (β - (α + μ)) / 2
  have hℓ_pos : 0 < ℓ := by dsimp [ℓ]; linarith
  have hμ_lt_ℓ : μ < ℓ := by dsimp [ℓ]; linarith
  have hℓ_lt_β : ℓ < β := by dsimp [ℓ]; linarith
  let θ : ℝ := ℓ / β
  have hθ_pos : 0 < θ := div_pos hℓ_pos hβ_pos
  have hθ_lt : θ < 1 := (div_lt_one hβ_pos).mpr hℓ_lt_β
  have hβ_sub : α < β * (1 - θ) := by
    rw [show β * (1 - θ) = β - ℓ by dsimp [θ]; field_simp [hβ_pos.ne']]; dsimp [ℓ]; linarith
  obtain ⟨_, Ulip, hUlip, hlip_bd'⟩ := isLocallyLipschitzWithAt_iff.mp <|
    isLocallyLipschitzWithAt_of_lipBound_lt hℓ_pos.le
      (hlip_bd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hℓ_pos).mpr hμ_lt_ℓ))
  obtain ⟨W, hW, hWcl⟩ := hasLocallyClosedGraphAt_iff.mp hgraph
  rw [nhds_prod_eq] at hW
  obtain ⟨W₁, hW₁, W₂, hW₂, hWsub⟩ := Filter.mem_prod_iff.mp hW
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hUh (Filter.inter_mem hUlip hW₁))
  obtain ⟨η₀, hη₀, hη₀_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hVh hW₂)
  let δ : ℝ := min (δ₀ / 2) (η₀ / (8 * ℓ))
  let η : ℝ := η₀ / 2
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (div_pos hη₀ (by positivity))
  have hη_pos : 0 < η := half_pos hη₀
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hη_lt_η₀ : η < η₀ := half_lt_self hη₀
  have hℓδ_le : ℓ * δ ≤ η / 4 := by
    calc ℓ * δ ≤ ℓ * (η₀ / (8 * ℓ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hℓ_pos.le
      _ = η / 4 := by dsimp [η]; field_simp [hℓ_pos.ne']; ring
  refine ⟨δ, hδ_pos, η, hη_pos, fun x hx y hy_bar hy_fx ↦ ?_⟩
  let d : ℝ := ‖y - f x‖
  rcases eq_or_lt_of_le (norm_nonneg (y - f x)) with hd0 | hd_pos
  · exact ⟨x, by rw [dist_self]; positivity, by
      rw [← sub_eq_zero, ← norm_eq_zero, norm_sub_rev]; exact hd0.symm⟩
  · let r₀ : ℝ := (1 - θ) * (d / α)
    have hr₀_pos : 0 < r₀ := mul_pos (sub_pos.mpr hθ_lt) (div_pos hd_pos hα)
    have hd_lt_βr₀ : d < β * r₀ := by
      rw [show β * r₀ = (β * (1 - θ)) * (d / α) by dsimp [r₀]; ring]
      calc d = α * (d / α) := (mul_div_cancel₀ d hα.ne').symm
        _ < (β * (1 - θ)) * (d / α) := mul_lt_mul_of_pos_right hβ_sub (div_pos hd_pos hα)
    have hd_div_le : d / α ≤ δ / 2 := (div_le_iff₀' hα).mpr hy_fx
    have h1m_le (k : ℕ) : (1 - θ ^ k) * (d / α) ≤ d / α :=
      (mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hθ_pos.le k))
        (div_nonneg hd_pos.le hα.le)).trans_eq (one_mul _)
    let Inv (k : ℕ) (z : E) : Prop :=
      dist z x ≤ (1 - θ ^ k) * (d / α) ∧ ‖y - f z‖ < β * (θ ^ k * r₀)
    have hz_in_dom : ∀ {k : ℕ} {z : E}, Inv k z → z ∈ Metric.closedBall xBar δ := fun hz ↦
      Metric.mem_closedBall.mpr <| calc dist _ xBar ≤ dist _ x + dist x xBar := dist_triangle _ _ _
        _ ≤ d / α + δ / 2 := add_le_add (hz.1.trans (h1m_le _)) (Metric.mem_closedBall.mp hx)
        _ ≤ δ := by linarith
    have hstep : ∀ (k : ℕ) (z : E), Inv k z →
        ∃ z' : E, Inv (k + 1) z' ∧ dist z' z < θ ^ k * r₀ ∧
          h z' = y - (f z - h z) ∧ z' ∈ Metric.closedBall xBar δ ∧
          h z' ∈ Metric.closedBall (h xBar) η := fun k z hz ↦ by
      have hz_dom := hz_in_dom hz
      have hz_mem := hδ₀_ball (Metric.closedBall_subset_ball hδ_lt_δ₀ hz_dom)
      let w : F := y - (f z - h z)
      have hw_ball : w ∈ Metric.ball (h z) (β * (θ ^ k * r₀)) := by
        rw [Metric.mem_ball, dist_eq_norm, show w - h z = y - f z by dsimp [w]; abel]; exact hz.2
      have hw_cl : w ∈ Metric.closedBall (h xBar) η := by
        rw [Metric.mem_closedBall, dist_eq_norm,
          show w - h xBar = (y - h xBar) - ((f - h) z - (f - h) xBar) by
            simp only [Pi.sub_apply, w, hfx_eq]; abel]
        calc ‖(y - h xBar) - ((f - h) z - (f - h) xBar)‖
            ≤ ‖y - h xBar‖ + ‖(f - h) z - (f - h) xBar‖ := norm_sub_le _ _
          _ ≤ η / 2 + ℓ * ‖z - xBar‖ :=
              add_le_add hy_bar (hlip_bd' z hz_mem.2.1 xBar (mem_of_mem_nhds hUlip))
          _ ≤ η / 2 + ℓ * δ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz_dom) hℓ_pos.le)
          _ ≤ η / 2 + η / 4 := add_le_add le_rfl hℓδ_le
          _ ≤ η := by linarith
      obtain ⟨z', hz'_ball, hhz'⟩ := hinc_h z hz_mem.1 (θ ^ k * r₀) (by positivity)
        ⟨hw_ball, (hη₀_ball (Metric.closedBall_subset_ball hη_lt_η₀ hw_cl)).1⟩
      have hdist_z'z : dist z' z < θ ^ k * r₀ := Metric.mem_ball.mp hz'_ball
      have hdist_z'x : dist z' x ≤ (1 - θ ^ (k + 1)) * (d / α) := calc
        dist z' x ≤ dist z' z + dist z x := dist_triangle z' z x
        _ ≤ θ ^ k * r₀ + (1 - θ ^ k) * (d / α) := add_le_add hdist_z'z.le hz.1
        _ = (1 - θ ^ (k + 1)) * (d / α) := by dsimp [r₀]; ring
      have hz'_dom : z' ∈ Metric.closedBall xBar δ := Metric.mem_closedBall.mpr <|
        calc dist z' xBar ≤ dist z' x + dist x xBar := dist_triangle z' x xBar
          _ ≤ d / α + δ / 2 :=
              add_le_add (hdist_z'x.trans (h1m_le (k + 1))) (Metric.mem_closedBall.mp hx)
          _ ≤ δ := by linarith
      have hnorm_yfz' : ‖y - f z'‖ < β * (θ ^ (k + 1) * r₀) := by
        rw [show y - f z' = (f - h) z - (f - h) z' by
          change y - f z' = (f z - h z) - (f z' - h z'); rw [hhz']; dsimp [w]; abel]
        calc ‖(f - h) z - (f - h) z'‖ ≤ ℓ * ‖z - z'‖ := hlip_bd' z hz_mem.2.1 z'
              (hδ₀_ball (Metric.closedBall_subset_ball hδ_lt_δ₀ hz'_dom)).2.1
          _ = ℓ * dist z' z := by rw [dist_eq_norm, norm_sub_rev]
          _ < ℓ * (θ ^ k * r₀) := mul_lt_mul_of_pos_left hdist_z'z hℓ_pos
          _ = β * (θ ^ (k + 1) * r₀) := by
              rw [show ℓ = θ * β by dsimp [θ]; field_simp [hβ_pos.ne']]; ring
      exact ⟨z', ⟨hdist_z'x, hnorm_yfz'⟩, hdist_z'z, hhz', hz'_dom, hhz'.symm ▸ hw_cl⟩
    have hseq_exists : ∃ z : ℕ → E, (∀ k : ℕ, Inv k (z k)) ∧
        ∀ k : ℕ, dist (z (k + 1)) (z k) < θ ^ k * r₀ ∧
          h (z (k + 1)) = y - (f (z k) - h (z k)) ∧ z (k + 1) ∈ Metric.closedBall xBar δ ∧
          h (z (k + 1)) ∈ Metric.closedBall (h xBar) η := by
      let seq : ∀ k : ℕ, {z : E // Inv k z} :=
        Nat.rec ⟨x, ⟨by simp, by simpa [pow_zero, one_mul] using hd_lt_βr₀⟩⟩ fun k sk ↦
          ⟨(hstep k sk.1 sk.2).choose, (hstep k sk.1 sk.2).choose_spec.1⟩
      exact ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2,
        fun k ↦ (hstep k (seq k).1 (seq k).2).choose_spec.2⟩
    obtain ⟨z, hz_inv, hz_step⟩ := hseq_exists
    have hz_cauchy : CauchySeq z := cauchySeq_of_le_geometric θ r₀ hθ_lt fun k ↦ by
      rw [dist_comm, mul_comm]; exact (hz_step k).1.le
    obtain ⟨zStar, hzStar⟩ := cauchySeq_tendsto_of_complete hz_cauchy
    have hzStar_dist : dist zStar x ≤ d / α :=
      (Metric.isClosed_closedBall (x := x) (ε := d / α)).mem_of_tendsto hzStar
        (Filter.Eventually.of_forall fun k ↦ (hz_inv k).1.trans (h1m_le k))
    have hzStar_dom : zStar ∈ Metric.closedBall xBar δ := Metric.mem_closedBall.mpr <|
      calc dist zStar xBar ≤ dist zStar x + dist x xBar := dist_triangle zStar x xBar
        _ ≤ d / α + δ / 2 := add_le_add hzStar_dist (Metric.mem_closedBall.mp hx)
        _ ≤ δ := by linarith
    have hzStar_lip : zStar ∈ Ulip :=
      (hδ₀_ball (Metric.closedBall_subset_ball hδ_lt_δ₀ hzStar_dom)).2.1
    have hfh_tend : Tendsto (fun k ↦ (f - h) (z k)) atTop (𝓝 ((f - h) zStar)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzStar (ε / ℓ) (div_pos hε hℓ_pos)
      refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_eq_norm]
      calc ‖(f - h) (z k) - (f - h) zStar‖ ≤ ℓ * ‖z k - zStar‖ := hlip_bd' (z k)
            (hδ₀_ball (Metric.closedBall_subset_ball hδ_lt_δ₀ (hz_in_dom (hz_inv k)))).2.1
            zStar hzStar_lip
        _ < ℓ * (ε / ℓ) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN k hk) hℓ_pos
        _ = ε := mul_div_cancel₀ ε hℓ_pos.ne'
    have hlim_mem := hWcl.mem_of_tendsto ((hzStar.comp (tendsto_add_atTop_nat 1)).prodMk_nhds
        ((tendsto_const_nhds.sub hfh_tend).congr fun k ↦ (hz_step k).2.1.symm))
      (Filter.Eventually.of_forall fun k ↦
        ⟨rfl, hWsub ⟨(hδ₀_ball (Metric.closedBall_subset_ball hδ_lt_δ₀ (hz_step k).2.2.1)).2.2,
          (hη₀_ball (Metric.closedBall_subset_ball hη_lt_η₀ (hz_step k).2.2.2)).2⟩⟩)
    refine ⟨zStar, hzStar_dist, ?_⟩
    rw [← sub_add_cancel (f zStar) (h zStar), add_comm]
    exact (sub_eq_iff_eq_add.mp hlim_mem.1).symm

/-- Sharp `coveringAt` conclusion for `pro:lopenest` (`Pall2.tex:596-597`) without continuity
of `h` at `xBar`, using only completeness of `E` and `hasLocallyClosedGraphAt h xBar`. -/
theorem coveringAt_of_isStrictMuEstimator {E F : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [NormedAddCommGroup F] {μ α : ℝ} {f h : E → F} {xBar : E} (hα : 0 < α)
    (hest : isStrictMuEstimator μ f h xBar) (hlop : ENNReal.ofReal (α + μ) < lopBound h xBar)
    (hgraph : hasLocallyClosedGraphAt h xBar) : coveringAt α f xBar := by
  obtain ⟨δ, hδ, η, hη, hsolve⟩ := picard_solve_of_isStrictMuEstimator hα hest hlop hgraph
  have hfx_eq : h xBar = f xBar := (isStrictMuEstimator_iff.mp hest).2.1
  rw [coveringAt_iff]; refine ⟨hα, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε (min (δ / 2) (η / (2 * α)))
  have hr_pos : 0 < r := lt_min hε (lt_min (half_pos hδ) (div_pos hη (by positivity)))
  refine ⟨r, ⟨hr_pos, min_le_left _ _⟩, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall] at hy
  have hy_η : ‖y - h xBar‖ ≤ η / 2 := by
    rw [hfx_eq, ← dist_eq_norm]
    calc dist y (f xBar) ≤ α * r := hy
      _ ≤ α * (η / (2 * α)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hα.le
      _ = η / 2 := by field_simp [hα.ne']
  have hy_δ : ‖y - f xBar‖ ≤ α * (δ / 2) := by
    rw [← dist_eq_norm]
    exact hy.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hα.le)
  obtain ⟨z, hz_dist, hfz⟩ :=
    hsolve xBar (Metric.mem_closedBall_self (half_pos hδ).le) y hy_η hy_δ
  exact ⟨z, Metric.mem_closedBall.mpr
    (hz_dist.trans (by rw [← dist_eq_norm]; exact (div_le_iff₀' hα).mpr hy)), hfz⟩

/-- Sharp rate-specific `isLinearlyOpenAtRateAround` repair of `Pall2.tex`, Proposition
`\ref{pro:lopenest}` (`Pall2.tex:582-598`): adding `hasLocallyClosedGraphAt h xBar` and
`ContinuousAt h xBar` yields `isLinearlyOpenAtRateAround α f xBar`. -/
theorem isLinearlyOpenAtRateAround_of_isStrictMuEstimator {E F : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [NormedAddCommGroup F] {μ α : ℝ} {f h : E → F} {xBar : E} (hα : 0 < α)
    (hest : isStrictMuEstimator μ f h xBar) (hlop : ENNReal.ofReal (α + μ) < lopBound h xBar)
    (hgraph : hasLocallyClosedGraphAt h xBar) (hcont : ContinuousAt h xBar) :
    isLinearlyOpenAtRateAround α f xBar := by
  obtain ⟨δ, hδ, η, hη, hsolve⟩ := picard_solve_of_isStrictMuEstimator hα hest hlop hgraph
  have hfx_eq : h xBar = f xBar := (isStrictMuEstimator_iff.mp hest).2.1
  have hf_cont : ContinuousAt f xBar := by
    simpa [sub_add_cancel] using (continuousAt_sub_of_isStrictMuEstimator hest).add hcont
  let m : ℝ := min (η / 2) (α * (δ / 2))
  have hm_pos : 0 < m := lt_min (half_pos hη) (mul_pos hα (half_pos hδ))
  obtain ⟨δ₁, hδ₁, hf_ball⟩ := Metric.continuousAt_iff.mp hf_cont (m / 2) (half_pos hm_pos)
  rw [isLinearlyOpenAtRateAround_iff]
  refine ⟨hα, Metric.ball xBar (min (δ / 2) δ₁),
    Metric.ball_mem_nhds xBar (lt_min (half_pos hδ) hδ₁),
    Metric.ball (f xBar) (m / 2), Metric.ball_mem_nhds (f xBar) (half_pos hm_pos),
    fun x hx r hr y ⟨hy_ball, hy_V⟩ ↦ ?_⟩
  have hy_dist : dist y (f xBar) < m / 2 := Metric.mem_ball.mp hy_V
  have hy_η : ‖y - h xBar‖ ≤ η / 2 := by
    rw [hfx_eq, ← dist_eq_norm]
    exact hy_dist.le.trans ((half_le_self hm_pos.le).trans (min_le_left _ _))
  have hdist_yfx : dist y (f x) < m := by
    calc dist y (f x) ≤ dist y (f xBar) + dist (f xBar) (f x) := dist_triangle _ _ _
      _ < m / 2 + m / 2 := add_lt_add hy_dist (by
          simpa [dist_comm] using
            hf_ball (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hx)))
      _ = m := add_halves m
  obtain ⟨z, hz_dist, hfz⟩ := hsolve x
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hx)) y hy_η
    (by rw [← dist_eq_norm]; exact hdist_yfx.le.trans (min_le_right _ _))
  exact ⟨z, Metric.mem_ball.mpr (hz_dist.trans_lt (by
    rw [← dist_eq_norm]; exact (div_lt_iff₀' hα).mpr (Metric.mem_ball.mp hy_ball))), hfz⟩

/-- Sharp repair of `Pall2.tex`, Proposition `\ref{pro:lopenest}` (`Pall2.tex:582-598`): adding
`hasLocallyClosedGraphAt h xBar` and `ContinuousAt h xBar` yields `isLinearlyOpenAround f xBar`
and `lopBound h xBar - ENNReal.ofReal μ ≤ lopBound f xBar`. -/
theorem isLinearlyOpenAround_of_isStrictMuEstimator {E F : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [NormedAddCommGroup F] {μ : ℝ} {f h : E → F} {xBar : E}
    (hest : isStrictMuEstimator μ f h xBar) (hlop : ENNReal.ofReal μ < lopBound h xBar)
    (hgraph : hasLocallyClosedGraphAt h xBar) (hcont : ContinuousAt h xBar) :
    isLinearlyOpenAround f xBar ∧ lopBound h xBar - ENNReal.ofReal μ ≤ lopBound f xBar := by
  have hμ : 0 ≤ μ := (isStrictMuEstimator_iff.mp hest).1
  obtain ⟨q, _, hμq, hqlop⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlop
  have hq_pos : 0 < q := by
    by_contra! hle; rw [ENNReal.ofReal_eq_zero.mpr hle] at hμq; exact not_lt_zero hμq
  have hμ_lt_q : μ < q := (ENNReal.ofReal_lt_ofReal_iff hq_pos).mp hμq
  let α₀ : ℝ := (q - μ) / 2
  have hα₀ : 0 < α₀ := half_pos (sub_pos.mpr hμ_lt_q)
  have hα₀_lt : ENNReal.ofReal (α₀ + μ) < lopBound h xBar :=
    ((ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr (by dsimp [α₀]; linarith)).trans hqlop
  refine ⟨isLinearlyOpenAround_iff.mpr
    ⟨α₀, isLinearlyOpenAtRateAround_of_isStrictMuEstimator hα₀ hest hα₀_lt hgraph hcont⟩, ?_⟩
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · exact zero_le
  · have hadd_lt : c + ENNReal.ofReal μ < lopBound h xBar := by
      by_contra! hle; exact absurd (tsub_le_iff_right.mpr hle) hc.not_ge
    rw [← ENNReal.ofReal_toReal hc.ne_top] at hadd_lt ⊢
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hμ] at hadd_lt
    exact ofReal_le_lopBound (isLinearlyOpenAtRateAround_of_isStrictMuEstimator
      (ENNReal.toReal_pos hc0 hc.ne_top) hest hadd_lt hgraph hcont)

/-- Variant of `isLinearlyOpenAround_of_isStrictMuEstimator` assuming `ContinuousAt f xBar`
instead of `ContinuousAt h xBar` (since `f - h` is locally Lipschitz around `xBar`). -/
theorem isLinearlyOpenAround_of_isStrictMuEstimator_of_continuousAt_f {E F : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] [NormedAddCommGroup F] {μ : ℝ} {f h : E → F}
    {xBar : E} (hest : isStrictMuEstimator μ f h xBar)
    (hlop : ENNReal.ofReal μ < lopBound h xBar) (hgraph : hasLocallyClosedGraphAt h xBar)
    (hf_cont : ContinuousAt f xBar) :
    isLinearlyOpenAround f xBar ∧ lopBound h xBar - ENNReal.ofReal μ ≤ lopBound f xBar :=
  isLinearlyOpenAround_of_isStrictMuEstimator hest hlop hgraph
    (by simpa [sub_sub_cancel] using hf_cont.sub (continuousAt_sub_of_isStrictMuEstimator hest))

/-- Variant of `isLinearlyOpenAround_of_isStrictMuEstimator` assuming `h` is continuous on a
neighborhood of `xBar` (which implies both `hasLocallyClosedGraphAt h xBar` and
`ContinuousAt h xBar`). -/
theorem isLinearlyOpenAround_of_isStrictMuEstimator_of_continuousOn_nhds {E F : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] [NormedAddCommGroup F] {μ : ℝ} {f h : E → F}
    {xBar : E} (hest : isStrictMuEstimator μ f h xBar)
    (hlop : ENNReal.ofReal μ < lopBound h xBar) (hcont : ∃ U ∈ 𝓝 xBar, ContinuousOn h U) :
    isLinearlyOpenAround f xBar ∧ lopBound h xBar - ENNReal.ofReal μ ≤ lopBound f xBar := by
  obtain ⟨U, hU, hc⟩ := hcont
  exact isLinearlyOpenAround_of_isStrictMuEstimator hest hlop
    (hasLocallyClosedGraphAt_of_continuousOn_nhds hU hc) (hc.continuousAt hU)

end PropositionLopenest

end Papers.arxiv_2309_12277
