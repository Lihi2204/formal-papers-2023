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

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Papers.arxiv_2309_12277.Defs

import PaperLib.Analysis.Variational.Ekeland
import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Regular Coderivative Covering, Scalarization, Lipschitz, and Clarke Jacobian Bridges

Helper bridges connecting Hilbert-space regular coderivatives
(`VariationalAnalysis.innerRegularCoderivative`) to linear openness
(`isLinearlyOpenAtRateAround`, `lopBound`), Fréchet subdifferentials of inner scalarizations
(`VariationalAnalysis.innerFrechetSubdiff`), Lipschitz bounds on open convex sets and balls via
Lebourg's nonsmooth mean value theorem, and Clarke generalized Jacobian inclusions
(`VariationalAnalysis.clarkeJacobian`).

## Main declarations

- `Papers.«arxiv-2309.12277».isLinearlyOpenAtRateAround_of_innerRegularCoderivative_bound`
- `Papers.«arxiv-2309.12277».ofReal_le_lopBound_of_innerRegularCoderivative_bound`
- `Papers.«arxiv-2309.12277».mem_innerRegularCoderivative_of_mem_innerFrechetSubdiff_inner`
- `Papers.«arxiv-2309.12277».mem_innerRegularCoderivative_iff_mem_innerFrechetSubdiff_inner`
- `Papers.«arxiv-2309.12277».lipschitzOnWith_of_isOpen_convex_of_innerRegularCoderivative_bound`
- `Papers.«arxiv-2309.12277».lipschitzOnWith_ball_of_innerRegularCoderivative_bound`
- `Papers.«arxiv-2309.12277».exists_mem_clarkeJacobian_comp_eq_of_mem_innerRegularCoderivative`,
  `inv_le_norm_of_mem_innerRegularCoderivative_of_clarkeJacobian_rightInv`

## Source correspondence

Supports the coderivative scalarization formula (`Pall2.tex:1554-1557`), linear-openness
estimation from regular coderivatives in Section 3 (`pro:scadslop`) and Section 4, and
Pourciau's Clarke-Jacobian global inversion theorem (`thm:Pourciau`, `Pall2.tex:266-290`).
-/

public section

namespace Papers.arxiv_2309_12277

open Filter Metric Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

/-! ### 1. Regular-Coderivative Linear Openness Criterion -/

section CoveringFromCoderivative

private lemma hasFDerivAt_norm_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {z : H} (hz : z ≠ 0) :
    HasFDerivAt (fun x : H ↦ ‖x‖) (innerSL ℝ (‖z‖⁻¹ • z)) z := by
  have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hz)
  have hsq : HasFDerivAt (fun x : H ↦ ‖x‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hcomp : HasFDerivAt (fun x : H ↦ Real.sqrt (‖x‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖z‖ ^ 2))) • (2 • innerSL ℝ z)) z :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hsq
  have heq : (fun x : H ↦ Real.sqrt (‖x‖ ^ 2)) = fun x : H ↦ ‖x‖ := by
    ext x; exact Real.sqrt_sq (norm_nonneg x)
  rw [heq, Real.sqrt_sq (norm_nonneg z)] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    inner_smul_left, RCLike.conj_to_real]
  field_simp [norm_ne_zero_iff.2 hz]
  ring

private lemma hasFDerivAt_regSqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₀ z₁ : E) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    HasFDerivAt (fun x : E ↦ Real.sqrt (‖x - z₀‖ ^ 2 + ε₀ ^ 4))
      (innerSL ℝ ((Real.sqrt (‖z₁ - z₀‖ ^ 2 + ε₀ ^ 4))⁻¹ • (z₁ - z₀))) z₁ := by
  have hpos : 0 < ‖z₁ - z₀‖ ^ 2 + ε₀ ^ 4 := by positivity
  have hinner : HasFDerivAt (fun x : E ↦ ‖x - z₀‖ ^ 2 + ε₀ ^ 4)
      (2 • innerSL ℝ (z₁ - z₀)) z₁ :=
    (((hasStrictFDerivAt_norm_sq (z₁ - z₀)).hasFDerivAt.comp z₁
      ((hasFDerivAt_id z₁).sub_const z₀)).add_const (ε₀ ^ 4)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z₁ hinner).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    inner_smul_left, RCLike.conj_to_real]
  field_simp [(Real.sqrt_pos.2 hpos).ne']
  ring

/-- Finite-dimensional regular-coderivative covering criterion: if `f : E → F` is continuous on
a neighborhood `U` of `x₀` (`E` finite-dimensional) and every unit-sphere regular coderivative
vector `u ∈ innerRegularCoderivative (fun t ↦ {f t}) z (f z) w` (`z ∈ U`, `‖w‖ = 1`) has norm
at least `c > 0`, then `f` is linearly open around `x₀` at every rate `α ∈ (0, c)`. -/
theorem isLinearlyOpenAtRateAround_of_innerRegularCoderivative_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x₀ : E} {U : Set E} (hU : U ∈ 𝓝 x₀) (hf_cont : ContinuousOn f U)
    {c : ℝ} (hc : 0 < c)
    (hbd : ∀ z ∈ U, ∀ w ∈ Metric.sphere (0 : F) 1,
      ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) w,
        c ≤ ‖u‖)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < c) :
    isLinearlyOpenAtRateAround α f x₀ := by
  rw [isLinearlyOpenAtRateAround_iff]
  rcases subsingleton_or_nontrivial F with hsub | _
  · refine ⟨hα_pos, Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, ?_⟩
    intro x _ r hr y _
    exact ⟨x, Metric.mem_ball_self hr, Subsingleton.elim _ _⟩
  · obtain ⟨R, hR, hball_U⟩ := Metric.mem_nhds_iff.1 hU
    let r₁ : ℝ := R / 2
    have hr₁ : 0 < r₁ := half_pos hR
    have hcb_U : Metric.closedBall x₀ r₁ ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball_U
    have hf_x₀ : ContinuousAt f x₀ := hf_cont.continuousAt hU
    obtain ⟨δ₁, hδ₁, hcont_δ₁⟩ :=
      Metric.continuousAt_iff.1 hf_x₀ ((α / 4) * (r₁ / 2)) (by positivity)
    let δ : ℝ := min δ₁ (r₁ / 4)
    have hδ : 0 < δ := lt_min hδ₁ (by positivity)
    let U₀ : Set E := Metric.ball x₀ δ
    let V₀ : Set F := Metric.ball (f x₀) ((α / 4) * (r₁ / 2))
    refine ⟨hα_pos, U₀, Metric.ball_mem_nhds x₀ hδ, V₀,
      Metric.ball_mem_nhds (f x₀) (by positivity), ?_⟩
    intro x hxU r hr y ⟨hy_fx, hy_V₀⟩
    let ρ : ℝ := min r (r₁ / 2)
    have hρ : 0 < ρ := lt_min hr (half_pos hr₁)
    have hcb_x_sub : Metric.closedBall x ρ ⊆ U := fun z hz ↦ by
      refine hcb_U (Metric.mem_closedBall.2 ?_)
      have hzx : dist z x ≤ r₁ / 2 := (Metric.mem_closedBall.1 hz).trans (min_le_right _ _)
      have hxx₀ : dist x x₀ < r₁ / 4 := (Metric.mem_ball.1 hxU).trans_le (min_le_right _ _)
      linarith [dist_triangle z x x₀]
    have hfx_y_lt : ‖f x - y‖ < α * ρ := by
      have h1 : dist (f x) (f x₀) < (α / 4) * (r₁ / 2) :=
        hcont_δ₁ ((Metric.mem_ball.1 hxU).trans_le (min_le_left _ _))
      have h2 : dist y (f x₀) < (α / 4) * (r₁ / 2) := Metric.mem_ball.1 hy_V₀
      have h3 : dist (f x) y < α * (r₁ / 2) := by
        have htri := dist_triangle (f x) (f x₀) y
        rw [dist_comm (f x₀) y] at htri
        have hsum : dist (f x) (f x₀) + dist y (f x₀) < α * (r₁ / 2) := by
          have hpos : 0 < α * (r₁ / 2) := by positivity
          calc dist (f x) (f x₀) + dist y (f x₀)
              < (α / 4) * (r₁ / 2) + (α / 4) * (r₁ / 2) := add_lt_add h1 h2
            _ = (α * (r₁ / 2)) / 2 := by ring
            _ < α * (r₁ / 2) := half_lt_self hpos
        exact htri.trans_lt hsum
      rw [← dist_eq_norm]
      rcases le_or_gt r (r₁ / 2) with hle | hgt
      · dsimp [ρ]; rw [min_eq_left hle]
        simpa [dist_comm] using Metric.mem_ball.1 hy_fx
      · dsimp [ρ]; rw [min_eq_right hgt.le]
        exact h3
    by_cases hfx_eq : f x = y
    · exact ⟨x, Metric.mem_ball_self hr, hfx_eq⟩
    · have hε_pos : 0 < ‖f x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hfx_eq)
      let α₁ : ℝ := (α + c) / 2
      have hα_lt_α₁ : α < α₁ := by dsimp [α₁]; linarith
      have hα₁_lt_c : α₁ < c := by dsimp [α₁]; linarith
      have hα₁_pos : 0 < α₁ := hα_pos.trans hα_lt_α₁
      let φ : E → ℝ := fun z ↦ ‖f z - y‖
      have hφ_cont : ContinuousOn φ (Metric.closedBall x ρ) :=
        ((hf_cont.mono hcb_x_sub).sub continuousOn_const).norm
      have hφ_bdd : BddBelow (φ '' Metric.closedBall x ρ) :=
        ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
      let ε : ℝ := ‖f x - y‖
      let lam : ℝ := ε / α₁
      have hlam_pos : 0 < lam := div_pos hε_pos hα₁_pos
      have hlam_lt : lam < ρ := by
        rw [div_lt_iff₀ hα₁_pos]
        exact hfx_y_lt.trans ((mul_lt_mul_of_pos_right hα_lt_α₁ hρ).trans_eq (mul_comm α₁ ρ))
      have hsInf_nn : 0 ≤ sInf (φ '' Metric.closedBall x ρ) :=
        le_csInf ⟨φ x, mem_image_of_mem φ (Metric.mem_closedBall_self hρ.le)⟩
          (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)
      obtain ⟨z₀, hz₀_cb, hle_ek, hdist_ek, hstrict_ek⟩ :=
        TauCeti.ekeland_on_isComplete (isCompact_closedBall x ρ).isComplete
          hφ_cont.lowerSemicontinuousOn hφ_bdd hε_pos hlam_pos
          (Metric.mem_closedBall_self hρ.le) (by dsimp [φ, ε]; linarith)
      have hz₀_ball_r : z₀ ∈ Metric.ball x r :=
        Metric.mem_ball.2 (hdist_ek.trans_lt (hlam_lt.trans_le (min_le_left _ _)))
      by_cases hfz₀_eq : f z₀ = y
      · exact ⟨z₀, hz₀_ball_r, hfz₀_eq⟩
      · exfalso
        have hz₀_ball_ρ : z₀ ∈ Metric.ball x ρ :=
          Metric.mem_ball.2 (hdist_ek.trans_lt hlam_lt)
        let r₀ : ℝ := (ρ - dist z₀ x) / 2
        have hr₀ : 0 < r₀ := half_pos (sub_pos.2 (Metric.mem_ball.1 hz₀_ball_ρ))
        have hcb_z₀_sub : Metric.closedBall z₀ r₀ ⊆ Metric.ball x ρ := fun z hz ↦ by
          rw [Metric.mem_ball]
          have h1 : dist z z₀ ≤ r₀ := Metric.mem_closedBall.1 hz
          dsimp [r₀] at h1
          linarith [dist_triangle z z₀ x, Metric.mem_ball.1 hz₀_ball_ρ]
        have hcb_z₀_U : Metric.closedBall z₀ r₀ ⊆ U := fun z hz ↦
          hcb_x_sub (Metric.ball_subset_closedBall (hcb_z₀_sub hz))
        have hz₀_U_nhds : U ∈ 𝓝 z₀ :=
          Filter.mem_of_superset (Metric.closedBall_mem_nhds z₀ hr₀) hcb_z₀_U
        have hfy_pos : 0 < ‖f z₀ - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hfz₀_eq)
        obtain ⟨r₂, hr₂, hcont_r₂⟩ :=
          Metric.continuousAt_iff.1 (hf_cont.continuousAt hz₀_U_nhds) (‖f z₀ - y‖ / 2)
            (half_pos hfy_pos)
        let ε₀ : ℝ :=
          min ((c - α₁) / (2 * r₀)) (min ((r₀ / 2) ^ 2 / α₁) (r₂ ^ 2 / α₁)) / 2
        have hε₀ : 0 < ε₀ := by
          have h1 : 0 < (c - α₁) / (2 * r₀) := div_pos (sub_pos.2 hα₁_lt_c) (by positivity)
          have h2 : 0 < (r₀ / 2) ^ 2 / α₁ := div_pos (sq_pos_of_pos (half_pos hr₀)) hα₁_pos
          have h3 : 0 < r₂ ^ 2 / α₁ := div_pos (sq_pos_of_pos hr₂) hα₁_pos
          positivity
        have hε₀_1 : 2 * ε₀ * r₀ < c - α₁ := by
          have hle : ε₀ < (c - α₁) / (2 * r₀) :=
            (half_lt_self (lt_min (div_pos (sub_pos.2 hα₁_lt_c) (by positivity))
              (lt_min (div_pos (sq_pos_of_pos (half_pos hr₀)) hα₁_pos)
                (div_pos (sq_pos_of_pos hr₂) hα₁_pos)))).trans_le (min_le_left _ _)
          have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * r₀)).1 hle
          linarith
        have hε₀_2 : α₁ * ε₀ < (r₀ / 2) ^ 2 := by
          have hle : ε₀ < (r₀ / 2) ^ 2 / α₁ :=
            ((half_lt_self (lt_min (div_pos (sub_pos.2 hα₁_lt_c) (by positivity))
              (lt_min (div_pos (sq_pos_of_pos (half_pos hr₀)) hα₁_pos)
                (div_pos (sq_pos_of_pos hr₂) hα₁_pos)))).trans_le (min_le_right _ _)).trans_le
              (min_le_left _ _)
          rwa [mul_comm, ← lt_div_iff₀ hα₁_pos]
        have hε₀_3 : α₁ * ε₀ < r₂ ^ 2 := by
          have hle : ε₀ < r₂ ^ 2 / α₁ :=
            ((half_lt_self (lt_min (div_pos (sub_pos.2 hα₁_lt_c) (by positivity))
              (lt_min (div_pos (sq_pos_of_pos (half_pos hr₀)) hα₁_pos)
                (div_pos (sq_pos_of_pos hr₂) hα₁_pos)))).trans_le (min_le_right _ _)).trans_le
              (min_le_right _ _)
          rwa [mul_comm, ← lt_div_iff₀ hα₁_pos]
        let Φ : E × F → ℝ := fun p ↦
          ‖p.2 - y‖ + α₁ * Real.sqrt (‖p.1 - z₀‖ ^ 2 + ε₀ ^ 4) + ε₀ * ‖p.1 - z₀‖ ^ 2
        let ψ : E → ℝ := fun z ↦ Φ (z, f z)
        have hψ_cont : ContinuousOn ψ (Metric.closedBall z₀ r₀) := by
          have hf_sub : ContinuousOn f (Metric.closedBall z₀ r₀) := hf_cont.mono hcb_z₀_U
          have h1 : ContinuousOn (fun z ↦ ‖f z - y‖) (Metric.closedBall z₀ r₀) :=
            (hf_sub.sub continuousOn_const).norm
          have h2 : Continuous (fun z : E ↦ α₁ * Real.sqrt (‖z - z₀‖ ^ 2 + ε₀ ^ 4)) :=
            continuous_const.mul
              (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).sqrt
          have h3 : Continuous (fun z : E ↦ ε₀ * ‖z - z₀‖ ^ 2) :=
            continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
          exact fun z hz ↦
            ((h1 z hz).add h2.continuousAt.continuousWithinAt).add
              h3.continuousAt.continuousWithinAt
        obtain ⟨z₁, hz₁_cb, hz₁_min⟩ := (isCompact_closedBall z₀ r₀).exists_isMinOn
          ⟨z₀, Metric.mem_closedBall_self hr₀.le⟩ hψ_cont
        have hz₁_le_z₀ : ψ z₁ ≤ ψ z₀ := hz₁_min (Metric.mem_closedBall_self hr₀.le)
        have hψz₀ : ψ z₀ = ‖f z₀ - y‖ + α₁ * ε₀ ^ 2 := by
          have hsq : Real.sqrt (ε₀ ^ 4) = ε₀ ^ 2 := by
            rw [show ε₀ ^ 4 = (ε₀ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ε₀)]
          simp [ψ, Φ, hsq]
        have hek_z₁ : ‖f z₀ - y‖ ≤ ‖f z₁ - y‖ + α₁ * ‖z₁ - z₀‖ := by
          by_cases hzz : z₁ = z₀
          · simp [hzz]
          · have hdiv : ε / lam = α₁ := by
              dsimp [lam]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ α₁ hε_pos.ne']
            have hlt := hstrict_ek z₁ (Metric.ball_subset_closedBall (hcb_z₀_sub hz₁_cb)) hzz
            rw [hdiv, dist_eq_norm] at hlt
            exact hlt.le
        have hsqrt_ge : ‖z₁ - z₀‖ ≤ Real.sqrt (‖z₁ - z₀‖ ^ 2 + ε₀ ^ 4) := by
          calc ‖z₁ - z₀‖ = Real.sqrt (‖z₁ - z₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖z₁ - z₀‖ ^ 2 + ε₀ ^ 4) :=
                Real.sqrt_le_sqrt (by linarith [pow_nonneg hε₀.le 4])
        have hε_sq : ε₀ * ‖z₁ - z₀‖ ^ 2 ≤ α₁ * ε₀ ^ 2 := by
          have h1 : α₁ * ‖z₁ - z₀‖ ≤ α₁ * Real.sqrt (‖z₁ - z₀‖ ^ 2 + ε₀ ^ 4) :=
            mul_le_mul_of_nonneg_left hsqrt_ge hα₁_pos.le
          rw [hψz₀] at hz₁_le_z₀
          dsimp [ψ, Φ] at hz₁_le_z₀
          linarith
        have hz₁_sq_le : ‖z₁ - z₀‖ ^ 2 ≤ α₁ * ε₀ := by
          have hpow : α₁ * ε₀ ^ 2 = ε₀ * (α₁ * ε₀) := by ring
          rw [hpow] at hε_sq
          exact (mul_le_mul_iff_right₀ hε₀).1 hε_sq
        have hz₁_lt_half : ‖z₁ - z₀‖ < r₀ / 2 := by
          rw [← Real.sqrt_sq (norm_nonneg (z₁ - z₀)), ← Real.sqrt_sq (half_pos hr₀).le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (hz₁_sq_le.trans_lt hε₀_2)
        have hz₁_ball : z₁ ∈ Metric.ball z₀ r₀ :=
          Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hz₁_lt_half.trans (half_lt_self hr₀))
        have hz₁_lt_r₂ : ‖z₁ - z₀‖ < r₂ := by
          rw [← Real.sqrt_sq (norm_nonneg (z₁ - z₀)), ← Real.sqrt_sq hr₂.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (hz₁_sq_le.trans_lt hε₀_3)
        have hfz₁_ne : f z₁ ≠ y := by
          have hfc := hcont_r₂ (by rwa [dist_eq_norm])
          rw [dist_eq_norm] at hfc
          intro heq
          rw [heq, norm_sub_rev y (f z₀)] at hfc
          linarith
        have hloc_min :
            IsLocalMinOn Φ (SetValuedMap.graph (fun t ↦ {f t})) (z₁, f z₁) := by
          have hW_nhds : Metric.ball z₀ r₀ ×ˢ (Set.univ : Set F) ∈ 𝓝 (z₁, f z₁) := by
            rw [nhds_prod_eq]
            exact Filter.prod_mem_prod (Metric.isOpen_ball.mem_nhds hz₁_ball) univ_mem
          filter_upwards [nhdsWithin_le_nhds hW_nhds, self_mem_nhdsWithin] with ⟨p₁, p₂⟩ hpW hpG
          change p₂ = f p₁ at hpG
          change Φ (z₁, f z₁) ≤ Φ (p₁, p₂)
          rw [hpG]
          exact hz₁_min (Metric.ball_subset_closedBall hpW.1)
        let w : F := ‖f z₁ - y‖⁻¹ • (f z₁ - y)
        have hw_sphere : w ∈ Metric.sphere (0 : F) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
          exact inv_mul_cancel₀ (norm_pos_iff.2 (sub_ne_zero.2 hfz₁_ne)).ne'
        let s₁ : ℝ := Real.sqrt (‖z₁ - z₀‖ ^ 2 + ε₀ ^ 4)
        have hs₁_pos : 0 < s₁ := Real.sqrt_pos.2 (by positivity)
        let g₁ : E := (α₁ / s₁) • (z₁ - z₀)
        let g₂ : E := (2 * ε₀) • (z₁ - z₀)
        have hd_snd : HasFDerivAt (fun p : E × F ↦ ‖p.2 - y‖)
            ((innerSL ℝ w).comp (.snd ℝ E F)) (z₁, f z₁) :=
          (hasFDerivAt_norm_of_ne_zero (sub_ne_zero.2 hfz₁_ne)).comp (z₁, f z₁)
            ((hasFDerivAt_snd (𝕜 := ℝ)).sub_const y)
        have hd_fst₁ : HasFDerivAt (fun p : E × F ↦ α₁ * Real.sqrt (‖p.1 - z₀‖ ^ 2 + ε₀ ^ 4))
            ((innerSL ℝ g₁).comp (.fst ℝ E F)) (z₁, f z₁) :=
          (((hasFDerivAt_regSqrt z₀ z₁ hε₀).const_mul α₁).comp (z₁, f z₁)
            (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv
            (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [g₁, s₁, div_eq_mul_inv, mul_smul])
        have hd_fst₂ : HasFDerivAt (fun p : E × F ↦ ε₀ * ‖p.1 - z₀‖ ^ 2)
            ((innerSL ℝ g₂).comp (.fst ℝ E F)) (z₁, f z₁) :=
          ((((hasStrictFDerivAt_norm_sq (z₁ - z₀)).hasFDerivAt.comp z₁
            ((hasFDerivAt_id z₁).sub_const z₀)).const_mul ε₀).comp (z₁, f z₁)
            (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv
            (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
                smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
                ContinuousLinearMap.id_apply, g₂, inner_smul_left, RCLike.conj_to_real]
              ring)
        have hd_Φ : HasFDerivAt Φ
            ((innerSL ℝ (g₁ + g₂)).comp (.fst ℝ E F) + (innerSL ℝ w).comp (.snd ℝ E F))
            (z₁, f z₁) :=
          ((hd_snd.add hd_fst₁).add hd_fst₂).congr_fderiv
            (ContinuousLinearMap.ext fun v ↦ by simp; ring)
        have hcone := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
          (x := (z₁, f z₁)) rfl hloc_min hd_Φ
        have hmem_coder : -(g₁ + g₂) ∈
            VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z₁ (f z₁) w := by
          rw [VariationalAnalysis.mem_innerRegularCoderivative_iff,
            VariationalAnalysis.mem_regularCoderivative_iff]
          have heq :
              (innerSL ℝ (-(g₁ + g₂))).comp (.fst ℝ E F) - (innerSL ℝ w).comp (.snd ℝ E F) =
              -((innerSL ℝ (g₁ + g₂)).comp (.fst ℝ E F) + (innerSL ℝ w).comp (.snd ℝ E F)) := by
            refine ContinuousLinearMap.ext fun v ↦ ?_
            simp
            ring
          rw [heq]
          exact hcone
        have hc_le : c ≤ ‖-(g₁ + g₂)‖ :=
          hbd z₁ (hcb_z₀_U hz₁_cb) w hw_sphere (-(g₁ + g₂)) hmem_coder
        have hg₁_le : ‖g₁‖ ≤ α₁ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα₁_pos.le hs₁_pos.le)]
          have hle_s₁ : ‖z₁ - z₀‖ ≤ s₁ := by
            calc ‖z₁ - z₀‖ = Real.sqrt (‖z₁ - z₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ ≤ s₁ := Real.sqrt_le_sqrt (by linarith [pow_nonneg hε₀.le 4])
          calc (α₁ / s₁) * ‖z₁ - z₀‖ ≤ (α₁ / s₁) * s₁ :=
                mul_le_mul_of_nonneg_left hle_s₁ (div_nonneg hα₁_pos.le hs₁_pos.le)
            _ = α₁ := div_mul_cancel₀ α₁ hs₁_pos.ne'
        have hg₂_le : ‖g₂‖ ≤ 2 * ε₀ * r₀ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hz₁_lt_half.le.trans (half_le_self hr₀.le))
            (mul_nonneg zero_le_two hε₀.le)
        have hlt_c : ‖-(g₁ + g₂)‖ < c := by
          rw [norm_neg]
          calc ‖g₁ + g₂‖ ≤ ‖g₁‖ + ‖g₂‖ := norm_add_le g₁ g₂
            _ ≤ α₁ + 2 * ε₀ * r₀ := add_le_add hg₁_le hg₂_le
            _ < c := by linarith
        exact hlt_c.not_ge hc_le

/-- Exact `ENNReal` linear-openness lower bound `ENNReal.ofReal c ≤ lopBound f x₀` under a
uniform lower bound `c > 0` on the unit-sphere regular coderivative of `f` near `x₀`. -/
theorem ofReal_le_lopBound_of_innerRegularCoderivative_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x₀ : E} {U : Set E} (hU : U ∈ 𝓝 x₀) (hf_cont : ContinuousOn f U)
    {c : ℝ} (hc : 0 < c)
    (hbd : ∀ z ∈ U, ∀ w ∈ Metric.sphere (0 : F) 1,
      ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) w,
        c ≤ ‖u‖) :
    ENNReal.ofReal c ≤ lopBound f x₀ := by
  refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq0
  · exact zero_le
  · have hq_top : q ≠ ⊤ := (hq.trans_le le_top).ne
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hq_lt : q.toReal < c :=
      (ENNReal.ofReal_lt_ofReal_iff hc).mp (by rwa [ENNReal.ofReal_toReal hq_top])
    rw [← ENNReal.ofReal_toReal hq_top]
    exact ofReal_le_lopBound
      (isLinearlyOpenAtRateAround_of_innerRegularCoderivative_bound
        hU hf_cont hc hbd hq_pos hq_lt)

end CoveringFromCoderivative

/-! ### 2. Scalarized Representation of the Regular Coderivative -/

section ScalarizedCoderivative

/-- Any Fréchet subgradient of the inner scalarization `z ↦ ⟪w, f z⟫_ℝ` at `x` belongs to the
regular coderivative `innerRegularCoderivative (fun z ↦ {f z}) x (f x) w`, without Lipschitz
hypotheses. -/
theorem mem_innerRegularCoderivative_of_mem_innerFrechetSubdiff_inner
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x u : E} {w : F}
    (hu : u ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x) :
    u ∈ VariationalAnalysis.innerRegularCoderivative (fun z ↦ {f z}) x (f x) w := by
  rw [VariationalAnalysis.mem_innerRegularCoderivative_iff,
    VariationalAnalysis.mem_regularCoderivative_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine ⟨rfl, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hfre⟩ :=
    (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hu).2.2 ε hε
  refine ⟨δ, hδ, fun ⟨z, y⟩ hy hnorm ↦ ?_⟩
  change y = f z at hy
  subst hy
  have hfst : ‖z - x‖ ≤ ‖(z, f z) - (x, f x)‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hf := hfre z (hfst.trans_lt hnorm)
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hf
  change ⟪u, z - x⟫_ℝ - ⟪w, f z - f x⟫_ℝ ≤ ε * ‖(z, f z) - (x, f x)‖
  rw [inner_sub_right w (f z) (f x)]
  linarith [mul_le_mul_of_nonneg_left hfst hε.le]

/-- Scalarized representation of the regular coderivative (`Pall2.tex:1554-1557`): when `f` is
locally Lipschitz at `x`, `u ∈ innerRegularCoderivative (fun z ↦ {f z}) x (f x) w` if and only
if `u ∈ innerFrechetSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x`. -/
theorem mem_innerRegularCoderivative_iff_mem_innerFrechetSubdiff_inner
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x u : E} (hf : VariationalAnalysis.LocallyLipschitzAt f x) (w : F) :
    u ∈ VariationalAnalysis.innerRegularCoderivative (fun z ↦ {f z}) x (f x) w ↔
      u ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x := by
  refine ⟨fun hu ↦ ?_, mem_innerRegularCoderivative_of_mem_innerFrechetSubdiff_inner⟩
  obtain ⟨K, U, hU, hLip⟩ := VariationalAnalysis.locallyLipschitzAt_iff.1 hf
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU
  rw [VariationalAnalysis.mem_innerRegularCoderivative_iff,
    VariationalAnalysis.mem_regularCoderivative_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hu
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  let ε' : ℝ := ε / (1 + (K : ℝ))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, hball⟩ := hu.2 ε' hε'
  let δ : ℝ := min r₁ (δ₁ / (1 + (K : ℝ)))
  have hδ : 0 < δ := lt_min hr₁ (div_pos hδ₁ (by positivity))
  refine ⟨δ, hδ, fun z hzx ↦ ?_⟩
  have hz_U : z ∈ U :=
    hball₁ (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hzx.trans_le (min_le_left _ _)))
  have hx_U : x ∈ U := mem_of_mem_nhds hU
  have hFz : ‖f z - f x‖ ≤ (K : ℝ) * ‖z - x‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul z hz_U x hx_U
  have hprod_le : ‖(z, f z) - (x, f x)‖ ≤ (1 + (K : ℝ)) * ‖z - x‖ := by
    rw [Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) (by linarith [K.coe_nonneg]))
      (hFz.trans (by nlinarith [norm_nonneg (z - x)]))
  have hprod_lt : ‖(z, f z) - (x, f x)‖ < δ₁ := hprod_le.trans_lt <| by
    have h1 : (1 + (K : ℝ)) * ‖z - x‖ < (1 + (K : ℝ)) * (δ₁ / (1 + (K : ℝ))) :=
      mul_lt_mul_of_pos_left (hzx.trans_le (min_le_right _ _)) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  have hcs := hball (z, f z) rfl hprod_lt
  change ⟪u, z - x⟫_ℝ - ⟪w, f z - f x⟫_ℝ ≤ ε' * ‖(z, f z) - (x, f x)‖ at hcs
  have hε_prod : ε' * ‖(z, f z) - (x, f x)‖ ≤ ε * ‖z - x‖ := by
    calc ε' * ‖(z, f z) - (x, f x)‖ ≤ ε' * ((1 + (K : ℝ)) * ‖z - x‖) :=
          mul_le_mul_of_nonneg_left hprod_le hε'.le
      _ = ε * ‖z - x‖ := by
          dsimp [ε']
          rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  rw [inner_sub_right w (f z) (f x)] at hcs
  linarith

end ScalarizedCoderivative

/-! ### 3. Lipschitz Bounds from Regular Coderivatives -/

section LipschitzFromCoderivative

/-- On an open convex set `U ⊆ E` (`E` finite-dimensional), if `H : E → F` is locally Lipschitz on
`U` and every unit-sphere regular coderivative element `u ∈ D̂* H(y)(w)` (`y ∈ U`, `‖w‖ = 1`) has
`‖u‖ ≤ L` (`0 ≤ L`), then `H` is `L`-Lipschitz on `U`. -/
theorem lipschitzOnWith_of_isOpen_convex_of_innerRegularCoderivative_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {H : E → F} {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hH : LocallyLipschitzOn U H) {L : ℝ} (hL : 0 ≤ L)
    (hbd : ∀ y ∈ U, ∀ w ∈ Metric.sphere (0 : F) 1,
      ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {H t}) y (H y) w,
        ‖u‖ ≤ L) :
    LipschitzOnWith ⟨L, hL⟩ H U := by
  refine lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖H x - H y‖ ≤ L * ‖x - y‖
  by_cases hHxy : H x = H y
  · rw [hHxy, sub_self, norm_zero]
    exact mul_nonneg hL (norm_nonneg _)
  · have hxy_ne : y ≠ x := fun heq ↦ hHxy (congrArg H heq.symm)
    let d : F := H x - H y
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hHxy)
    let w : F := ‖d‖⁻¹ • d
    have hw_sphere : w ∈ Metric.sphere (0 : F) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ hd_pos.ne'
    let φ : E → ℝ := fun z ↦ ⟪w, H z⟫_ℝ
    have hφ_lip : ∀ z ∈ segment ℝ y x, VariationalAnalysis.IsLocallyLipschitzAt φ z := by
      intro z hz
      have hzU : z ∈ U := hU_conv.segment_subset hy hx hz
      obtain ⟨K, t, ht, hlip⟩ := hH hzU
      rw [hU_open.nhdsWithin_eq hzU] at ht
      exact VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.1
        ((innerSL ℝ w).hasStrictFDerivAt.locallyLipschitzAt.comp (hlip.locallyLipschitzAt ht))
    obtain ⟨z, hz_open, g, hg, hmv⟩ :=
      VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq hxy_ne hφ_lip
    have hzU : z ∈ U := hU_conv.openSegment_subset hy hx hz_open
    have hz_lip : VariationalAnalysis.IsLocallyLipschitzAt φ z :=
      hφ_lip z (openSegment_subset_segment ℝ y x hz_open)
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hz_lip] at hg
    have hg_le : ‖g‖ ≤ L := by
      have hmem_cb : g ∈ Metric.closedBall (0 : E) L := by
        refine convexHull_min (fun u hu ↦ ?_) (convex_closedBall (0 : E) L) hg
        rw [Metric.mem_closedBall, dist_zero_right]
        obtain ⟨_, _, un, dn, hdn_mem, hun_lim, _, hdn_lim⟩ :=
          VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 hu
        obtain ⟨N, hN⟩ :=
          eventually_atTop.1 (hun_lim.eventually (hU_open.mem_nhds hzU))
        refine le_of_tendsto (hdn_lim.comp (tendsto_add_atTop_nat N)).norm
          (eventually_atTop.2 ⟨0, fun n _ ↦ ?_⟩)
        have hcoder := mem_innerRegularCoderivative_of_mem_innerFrechetSubdiff_inner
          (hdn_mem (n + N))
        exact hbd (un (n + N)) (hN (n + N) (Nat.le_add_left N n)) w hw_sphere
          (dn (n + N)) hcoder
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem_cb
    have hnorm_eq : ‖H x - H y‖ = φ x - φ y := by
      dsimp [φ, w, d]
      rw [← inner_sub_right, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hd_pos.ne']
    calc ‖H x - H y‖ = φ x - φ y := hnorm_eq
      _ = ⟪g, x - y⟫_ℝ := hmv
      _ ≤ ‖g‖ * ‖x - y‖ := real_inner_le_norm g (x - y)
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)

/-- Specialization of `lipschitzOnWith_of_isOpen_convex_of_innerRegularCoderivative_bound` to an
open ball `Metric.ball y₀ r`. -/
theorem lipschitzOnWith_ball_of_innerRegularCoderivative_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {H : E → F} {y₀ : E} {r : ℝ} (hH : LocallyLipschitzOn (Metric.ball y₀ r) H)
    {L : ℝ} (hL : 0 ≤ L)
    (hbd : ∀ y ∈ Metric.ball y₀ r, ∀ w ∈ Metric.sphere (0 : F) 1,
      ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {H t}) y (H y) w,
        ‖u‖ ≤ L) :
    LipschitzOnWith ⟨L, hL⟩ H (Metric.ball y₀ r) :=
  lipschitzOnWith_of_isOpen_convex_of_innerRegularCoderivative_bound
    Metric.isOpen_ball (convex_ball y₀ r) hH hL hbd

end LipschitzFromCoderivative

/-! ### 4. Clarke Generalized Jacobian Coderivative Inclusion -/

section ClarkeJacobianCoderivative

/-- If `f : E → F` is locally Lipschitz at `x` between finite-dimensional real inner product
spaces, then any `u ∈ innerRegularCoderivative (fun z ↦ {f z}) x (f x) w` factors as
`innerSL ℝ u = (innerSL ℝ w).comp M` for some `M ∈ clarkeJacobian f x`. -/
theorem exists_mem_clarkeJacobian_comp_eq_of_mem_innerRegularCoderivative
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x u : E} {w : F} (hf : VariationalAnalysis.LocallyLipschitzAt f x)
    (hu : u ∈ VariationalAnalysis.innerRegularCoderivative (fun z ↦ {f z}) x (f x) w) :
    ∃ M ∈ VariationalAnalysis.clarkeJacobian f x, (innerSL ℝ w).comp M = innerSL ℝ u := by
  have hfre := (mem_innerRegularCoderivative_iff_mem_innerFrechetSubdiff_inner hf w).1 hu
  have hclk := VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff
    (fun z ↦ ⟪w, f z⟫_ℝ) x hfre
  obtain ⟨_, U, hU, hLip⟩ := VariationalAnalysis.locallyLipschitzAt_iff.1 hf
  have hcomp : (innerSL ℝ w ∘ f) = fun z ↦ ⟪w, f z⟫_ℝ := rfl
  rw [← hcomp, VariationalAnalysis.clarkeSubdiff_comp_eq_of_hasStrictFDerivAt hU hLip
    (innerSL ℝ w).hasStrictFDerivAt] at hclk
  exact hclk

/-- Pourciau-type regular-coderivative norm lower bound: if `f : E → F` is locally Lipschitz at
`x` and every `M ∈ clarkeJacobian f x` admits a continuous linear right inverse `M_inv` with
`‖M_inv‖ ≤ κ` (`0 < κ`), then `κ⁻¹ ≤ ‖u‖` for every `w ∈ Metric.sphere (0 : F) 1` and
`u ∈ innerRegularCoderivative (fun z ↦ {f z}) x (f x) w`. -/
theorem inv_le_norm_of_mem_innerRegularCoderivative_of_clarkeJacobian_rightInv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x u : E} {w : F} {κ : ℝ} (hf : VariationalAnalysis.LocallyLipschitzAt f x)
    (hw : w ∈ Metric.sphere (0 : F) 1) (hκ : 0 < κ)
    (hinv : ∀ M ∈ VariationalAnalysis.clarkeJacobian f x,
      ∃ M_inv : F →L[ℝ] E, M.comp M_inv = ContinuousLinearMap.id ℝ F ∧ ‖M_inv‖ ≤ κ)
    (hu : u ∈ VariationalAnalysis.innerRegularCoderivative (fun z ↦ {f z}) x (f x) w) :
    κ⁻¹ ≤ ‖u‖ := by
  obtain ⟨M, hM, hMeq⟩ := exists_mem_clarkeJacobian_comp_eq_of_mem_innerRegularCoderivative hf hu
  obtain ⟨M_inv, hright, hnorm⟩ := hinv M hM
  have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  have heval := DFunLike.congr_fun hMeq (M_inv w)
  have hleft : ((innerSL ℝ w).comp M) (M_inv w) = 1 := by
    have hMw : M (M_inv w) = w := DFunLike.congr_fun hright w
    simp [hMw, hw_norm]
  have hright_bd : (innerSL ℝ u) (M_inv w) ≤ ‖u‖ * κ := by
    calc (innerSL ℝ u) (M_inv w) = ⟪u, M_inv w⟫_ℝ := rfl
      _ ≤ ‖u‖ * ‖M_inv w‖ := real_inner_le_norm u (M_inv w)
      _ ≤ ‖u‖ * (‖M_inv‖ * ‖w‖) := mul_le_mul_of_nonneg_left (M_inv.le_opNorm w) (norm_nonneg _)
      _ ≤ ‖u‖ * (κ * 1) := by
          rw [hw_norm]; exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
      _ = ‖u‖ * κ := by ring
  have h1 : 1 ≤ ‖u‖ * κ := by linarith
  exact (inv_le_iff_one_le_mul₀' hκ).2 (by linarith)

end ClarkeJacobianCoderivative

end Papers.arxiv_2309_12277
