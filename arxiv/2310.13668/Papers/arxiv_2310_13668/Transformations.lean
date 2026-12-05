module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Alexandrov

/-!
# Transformation Classes, Calculus Prerequisites, and Continuity

This module formalizes the reference integration/differentiation theorems (Appendix B),
concave/convex redistribution (Section A.3), and fundamental continuity, one-sided derivative,
Taylor-bound (`eq:linquad`), and concavity properties of $\mathcal{S}$ (Section 2) from
C. Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v1`.
-/

public section

namespace Papers.arxiv_2310_13668

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

noncomputable section

/-! ### Reference results (Appendix B) -/

section ReferenceResults

/-- Lemma `lmm:integration` (i): a monotone function on `[a, b]` is differentiable almost
everywhere with nonnegative derivative, `deriv F` is interval integrable on `a..b`, and
`∫ x in a..b, deriv F x ≤ F b - F a`. -/
theorem monotoneOn_ae_diff_and_integral_deriv_le {a b : ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hF : MonotoneOn F (Icc a b)) :
    (∀ᵐ x ∂volume.restrict (Icc a b), DifferentiableAt ℝ F x ∧ 0 ≤ deriv F x) ∧
      IntervalIntegrable (deriv F) volume a b ∧
      (∫ x in a..b, deriv F x) ≤ F b - F a := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hF_u : MonotoneOn F (uIcc a b) := hu ▸ hF
  refine ⟨?_, hF_u.intervalIntegrable_deriv, ?_⟩
  · rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hF.ae_differentiableWithinAt_of_mem] with x hdiff hx
    refine ⟨(hdiff (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2), ?_⟩
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hF.derivWithin_nonneg
  · have hmem := hF_u.intervalIntegral_deriv_mem_uIcc
    have hsub : 0 ≤ F b - F a :=
      sub_nonneg.2 (hF (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le)
    rw [uIcc_of_le hsub, mem_Icc] at hmem
    exact hmem.2

/-- Lemma `lmm:integration` (ii): an absolutely continuous function on `[a, b]` is differentiable
almost everywhere, `deriv F` is interval integrable, and `∫ x in a..b, deriv F x = F b - F a`. -/
theorem absolutelyContinuous_ae_diff_and_integral_deriv_eq {a b : ℝ} {F : ℝ → ℝ}
    (hab : a ≤ b) (hF : AbsolutelyContinuousOnInterval F a b) :
    (∀ᵐ x ∂volume.restrict (Icc a b), DifferentiableAt ℝ F x) ∧
      IntervalIntegrable (deriv F) volume a b ∧
      (∫ x in a..b, deriv F x) = F b - F a := by
  refine ⟨?_, hF.intervalIntegrable_deriv, hF.integral_deriv_eq_sub⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hF.ae_differentiableAt] with x hx hmem
  exact hx (uIcc_of_le hab ▸ hmem)

/-- Lemma `thm:alexandrov` (i): Rademacher's theorem on finite-dimensional Euclidean spaces. -/
theorem rademacher_euclidean {k n : ℕ} {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x := by
  filter_upwards [(locallyLipschitzOn_univ.2 hf).ae_differentiableAt_of_mem isOpen_univ]
    with x hx using hx trivial

/-- Lemma `thm:alexandrov` (ii): Alexandrov's second-order differentiability theorem for convex
functions on finite-dimensional Euclidean spaces. -/
theorem alexandrov_euclidean {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf : ConvexOn ℝ univ f) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x ∧
      ∃! A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
        A.IsPositive ∧
          (fun x' ↦ f x' - f x - ⟪gradient f x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
            =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := by
  filter_upwards [hf.ae_existsUnique_isPositive_isLittleO] with x hx using hx trivial

end ReferenceResults

/-! ### Concave/convex redistribution and subadditivity (Section A.3) -/

section Redistribution

private lemma convexOn_redistri_step {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {a b z : ℝ} (hba : b ≤ a) (hz0 : 0 ≤ z) (hzb : z ≤ b) :
    f a + f b ≤ f (a + z) + f (b - z) := by
  rcases hz0.eq_or_lt with rfl | hz
  · simp
  have hD : 0 < a - b + 2 * z := by linarith
  set t₁ : ℝ := (a - b + z) / (a - b + 2 * z)
  set t₂ : ℝ := z / (a - b + 2 * z)
  have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) hD.le
  have ht₂ : 0 ≤ t₂ := div_nonneg hz.le hD.le
  have hsum : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; field_simp [hD.ne']; ring
  have haz : a + z ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith)
  have hbz : b - z ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith)
  have ha_eq : t₁ * (a + z) + t₂ * (b - z) = a := by dsimp [t₁, t₂]; field_simp [hD.ne']; ring
  have hb_eq : t₂ * (a + z) + t₁ * (b - z) = b := by dsimp [t₁, t₂]; field_simp [hD.ne']; ring
  have h1 := hf.2 haz hbz ht₁ ht₂ hsum
  have h2 := hf.2 haz hbz ht₂ ht₁ (by linarith)
  simp only [smul_eq_mul] at h1 h2
  rw [ha_eq] at h1; rw [hb_eq] at h2
  have hadd : f a + f b ≤ (t₁ + t₂) * (f (a + z) + f (b - z)) := by linarith
  rwa [hsum, one_mul] at hadd

/-- Lemma `lmm:aux:redistri` (ii): for convex `f` on `[0, ∞)` and `0 ≤ b ≤ a`,
`x ↦ f (a + x) + f (b - x)` is nondecreasing on `[0, b]`. -/
theorem convexOn_redistri_monotone {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    MonotoneOn (fun x ↦ f (a + x) + f (b - x)) (Icc 0 b) := by
  intro x hx y hy hxy
  rcases hb.eq_or_lt with rfl | _
  · obtain rfl : x = 0 := le_antisymm hx.2 hx.1
    obtain rfl : y = 0 := le_antisymm hy.2 hy.1
    rfl
  have h0 : 0 ≤ a + x := add_nonneg ha hx.1
  have h1 : 0 ≤ b - x := sub_nonneg.2 hx.2
  have hstep := convexOn_redistri_step hf (a := a + x) (b := b - x) (z := y - x)
    (by linarith [h0, h1, hba, hx.1]) (sub_nonneg.2 hxy) (by linarith [hy.2])
  have heq1 : a + x + (y - x) = a + y := by ring
  have heq2 : b - x - (y - x) = b - y := by ring
  rwa [heq1, heq2] at hstep

/-- Lemma `lmm:aux:redistri` (i), part 1: for concave `f` on `[0, ∞)` and `0 ≤ b ≤ a`,
`x ↦ f (a + x) + f (b - x)` is nonincreasing on `[0, b]`. -/
theorem concaveOn_redistri_antitone {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    AntitoneOn (fun x ↦ f (a + x) + f (b - x)) (Icc 0 b) := by
  intro x hx y hy hxy
  have hmono := convexOn_redistri_monotone hf.neg ha hb hba hx hy hxy
  simp only [Pi.neg_apply] at hmono
  linarith

/-- Lemma `lmm:aux:redistri` (i), part 2: every concave function `f` on `[0, ∞)` with `0 ≤ f 0`
is subadditive on `[0, ∞)`. -/
theorem concave_subadditive_of_nonneg {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (hf0 : 0 ≤ f 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f (x + y) ≤ f x + f y := by
  wlog hyx : y ≤ x
  · rw [add_comm x y, add_comm (f x) (f y)]; exact this hf hf0 hy hx (le_of_not_ge hyx)
  have hanti :=
    concaveOn_redistri_antitone hf hx hy hyx (left_mem_Icc.2 hy) (right_mem_Icc.2 hy) hy
  simp only [add_zero, sub_zero, sub_self] at hanti; linarith

end Redistribution

/-! ### Continuity, one-sided derivatives, Taylor bounds, and concavity for $\mathcal{S}$ -/

section ClassSProperties

private lemma tauDeriv_monotoneOn_Ioi {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    MonotoneOn (tauDeriv τ) (Ioi 0) := by
  have hmono : MonotoneOn (deriv τ) (Ioi 0) :=
    (ConvexOn.subset hτ.convex (Ioi_subset_Ici le_rfl) (convex_Ioi 0)).monotoneOn_deriv hτ.diff
  intro x hx y hy hxy
  rw [tauDeriv_of_pos hx, tauDeriv_of_pos hy]
  exact hmono hx hy hxy

private lemma tauDeriv_nonneg_of_pos {τ : ℝ → ℝ} (hτ : IsClassS τ) {x : ℝ} (hx : 0 < x) :
    0 ≤ tauDeriv τ x := by
  rw [tauDeriv_of_pos hx, ← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
  exact hτ.mono.derivWithin_nonneg

private lemma tendsto_tauDeriv_nhdsGT_zero {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    Tendsto (tauDeriv τ) (𝓝[>] 0) (𝓝 (tauDeriv τ 0)) := by
  have hmono : MonotoneOn (deriv τ) (Ioi 0) :=
    (ConvexOn.subset hτ.convex (Ioi_subset_Ici le_rfl) (convex_Ioi 0)).monotoneOn_deriv hτ.diff
  have hbdd : BddBelow (deriv τ '' Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← tauDeriv_of_pos hx]
    exact tauDeriv_nonneg_of_pos hτ hx
  have htend := tendsto_nhds_limUnder ⟨_, hmono.tendsto_nhdsGT hbdd⟩
  rw [← tauDeriv_zero τ] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (tauDeriv_of_pos hx).symm

/-- Nonnegativity of `tauDeriv τ` on `[0, ∞)` for `τ ∈ S`. -/
theorem tauDeriv_nonneg {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    ∀ x ∈ Ici 0, 0 ≤ tauDeriv τ x := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.1 hx) with rfl | hpos
  · refine ge_of_tendsto (tendsto_tauDeriv_nhdsGT_zero hτ) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact tauDeriv_nonneg_of_pos hτ hy
  · exact tauDeriv_nonneg_of_pos hτ hpos

/-- Monotonicity of `tauDeriv τ` on `[0, ∞)` for `τ ∈ S`. -/
theorem tauDeriv_monotoneOn {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    MonotoneOn (tauDeriv τ) (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (mem_Ici.1 hx) with rfl | hxp
  · rcases eq_or_lt_of_le (mem_Ici.1 hy) with rfl | hyp
    · rfl
    · refine le_of_tendsto (tendsto_tauDeriv_nhdsGT_zero hτ) ?_
      filter_upwards [Ioo_mem_nhdsGT hyp] with z hz
      exact tauDeriv_monotoneOn_Ioi hτ hz.1 hyp hz.2.le
  · exact tauDeriv_monotoneOn_Ioi hτ hxp (hxp.trans_le hxy) hxy

/-- Lemma `lmm:tran:continuous` (i), part 1: every `τ ∈ S` is continuous on `[0, ∞)`. -/
theorem continuousOn_of_isClassS {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    ContinuousOn τ (Ici 0) := by
  refine hτ.convex.continuousOn_Ici ?_
  have hup : Tendsto (fun x : ℝ ↦ τ 0 + x * (τ 1 - τ 0)) (𝓝[Ici 0] 0) (𝓝 (τ 0)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ τ 0 + x * (τ 1 - τ 0)) 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hτ.mono (mem_Ici.2 le_rfl) hx hx
  · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] 0 := by
      rw [mem_nhdsWithin]
      exact ⟨Iio 1, isOpen_Iio, by norm_num, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
    filter_upwards [hmem] with x hx
    have hconv := hτ.convex.2 (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one)
      (sub_nonneg.2 hx.2) hx.1 (by ring)
    simp only [smul_eq_mul, mul_one, mul_zero, zero_add] at hconv
    linarith

/-- Lemma `lmm:tran:continuous` (i), part 2: for every `τ ∈ S`, `tauDeriv τ` is continuous on
`[0, ∞)`. -/
theorem continuousOn_tauDeriv_of_isClassS {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    ContinuousOn (tauDeriv τ) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.1 hx) with rfl | hpos
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.1 (tendsto_tauDeriv_nhdsGT_zero hτ) ε hε
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.1 hy) with rfl | hypos
    · simpa using hε
    · exact hball hypos hdist
  · have hc : ContinuousWithinAt (deriv τ) (interior (Ioi 0)) x :=
      hτ.concaveDeriv.continuousOn_interior x (by simpa [interior_Ioi] using hpos)
    rw [interior_Ioi] at hc
    have hcAt : ContinuousAt (deriv τ) x := hc.continuousAt (Ioi_mem_nhds hpos)
    have heq : tauDeriv τ =ᶠ[𝓝 x] deriv τ :=
      eventually_of_mem (Ioi_mem_nhds hpos) fun y hy ↦ tauDeriv_of_pos hy
    exact (hcAt.congr heq.symm).continuousWithinAt

/-- For `τ ∈ S`, `tauDeriv τ` is interval integrable on `[a, b]` whenever `0 ≤ a ≤ b`. -/
lemma intervalIntegrable_tauDeriv {τ : ℝ → ℝ} (hτ : IsClassS τ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (tauDeriv τ) volume a b :=
  ((continuousOn_tauDeriv_of_isClassS hτ).mono
    fun _ (hx : _ ∈ Icc a b) ↦ ha.trans hx.1).intervalIntegrable_of_Icc hab

/-- Concavity of `tauDeriv τ` extends from `(0, ∞)` to `[0, ∞)` for `τ ∈ S`. -/
theorem tauDeriv_concaveOn {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    ConcaveOn ℝ (Ici 0) (tauDeriv τ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      a * tauDeriv τ (x + t) + b * tauDeriv τ (y + t) ≤ tauDeriv τ (a * x + b * y + t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hxt : x + t ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith [mem_Ici.1 hx, mem_Ioi.1 ht])
    have hyt : y + t ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith [mem_Ici.1 hy, mem_Ioi.1 ht])
    have hzt : a * (x + t) + b * (y + t) ∈ Ioi (0 : ℝ) := by
      have hb1 := mul_nonneg hb (mem_Ioi.1 hyt).le
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb_eq : b = 1 := by linarith
        simpa [hb_eq] using hyt
      · exact mem_Ioi.2 (by linarith [mul_pos ha_pos (mem_Ioi.1 hxt), hb1])
    have hconc := hτ.concaveDeriv.2 hxt hyt ha hb hab
    simp only [smul_eq_mul] at hconc
    have heq : a * (x + t) + b * (y + t) = a * x + b * y + t := by
      rw [show a * (x + t) + b * (y + t) = a * x + b * y + (a + b) * t by ring, hab, one_mul]
    rwa [← tauDeriv_of_pos hxt, ← tauDeriv_of_pos hyt, ← tauDeriv_of_pos hzt, heq] at hconc
  have hcont := continuousOn_tauDeriv_of_isClassS hτ
  have htend (z : ℝ) (hz : z ∈ Ici (0 : ℝ)) :
      Tendsto (fun t : ℝ ↦ tauDeriv τ (z + t)) (𝓝[>] 0) (𝓝 (tauDeriv τ z)) := by
    refine (hcont z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : ContinuousAt (fun t : ℝ ↦ z + t) 0 :=
        (continuous_const.add continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mem_Ici.2 (by linarith [mem_Ici.1 hz, mem_Ioi.1 ht])
  have hleft := ((htend x hx).const_mul a).add ((htend y hy).const_mul b)
  have hright := htend (a * x + b * y) (convex_Ici (0 : ℝ) hx hy ha hb hab)
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto hleft hright hle

/-- Every `τ ∈ S` has derivative `tauDeriv τ x` at every `x > 0`. -/
theorem hasDerivAt_of_isClassS {τ : ℝ → ℝ} (hτ : IsClassS τ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt τ (tauDeriv τ x) x := by
  rw [tauDeriv_of_pos hx]; exact (hτ.diff x hx).hasDerivAt

private lemma hasDerivWithinAt_neg_tauDeriv_right {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x : ℝ} (hx : 0 < x) :
    HasRightDerivAt (tauDeriv τ) (-derivWithin (fun y ↦ -tauDeriv τ y) (Ioi x) x) x := by
  have hconv : ConvexOn ℝ (Ici 0) (fun y ↦ -tauDeriv τ y) := (tauDeriv_concaveOn hτ).neg
  have hx_int : x ∈ interior (Ici (0 : ℝ)) := by simpa [interior_Ici] using hx
  have hd := (hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hx_int).neg
  rw [show (-fun y : ℝ ↦ -tauDeriv τ y) = tauDeriv τ from funext fun _ ↦ neg_neg _] at hd
  exact hasRightDerivAt_iff.2 hd

private lemma hasDerivWithinAt_neg_tauDeriv_left {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x : ℝ} (hx : 0 < x) :
    HasLeftDerivAt (tauDeriv τ) (-derivWithin (fun y ↦ -tauDeriv τ y) (Iio x) x) x := by
  have hconv : ConvexOn ℝ (Ici 0) (fun y ↦ -tauDeriv τ y) := (tauDeriv_concaveOn hτ).neg
  have hx_int : x ∈ interior (Ici (0 : ℝ)) := by simpa [interior_Ici] using hx
  have hd := (hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hx_int).neg
  rw [show (-fun y : ℝ ↦ -tauDeriv τ y) = tauDeriv τ from funext fun _ ↦ neg_neg _] at hd
  exact hasLeftDerivAt_iff.2 hd

/-- Lemma `lmm:tran:continuous` (ii): `tauDeriv τ` has right derivative `tauRightSecondDeriv τ x`
at every `x > 0`. -/
theorem hasRightDerivAt_tauDeriv {τ : ℝ → ℝ} (hτ : IsClassS τ) {x : ℝ} (hx : 0 < x) :
    HasRightDerivAt (tauDeriv τ) (tauRightSecondDeriv τ x) x := by
  have hd := hasDerivWithinAt_neg_tauDeriv_right hτ hx
  have heq : tauRightSecondDeriv τ x = -derivWithin (fun y ↦ -tauDeriv τ y) (Ioi x) x := by
    rw [tauRightSecondDeriv_def]; exact hd.rightDeriv_eq
  rwa [heq]

/-- Lemma `lmm:tran:continuous` (ii): `tauDeriv τ` has left derivative `tauLeftSecondDeriv τ x`
at every `x > 0`. -/
theorem hasLeftDerivAt_tauDeriv {τ : ℝ → ℝ} (hτ : IsClassS τ) {x : ℝ} (hx : 0 < x) :
    HasLeftDerivAt (tauDeriv τ) (tauLeftSecondDeriv τ x) x := by
  have hd := hasDerivWithinAt_neg_tauDeriv_left hτ hx
  have heq : tauLeftSecondDeriv τ x = -derivWithin (fun y ↦ -tauDeriv τ y) (Iio x) x := by
    rw [tauLeftSecondDeriv_def]; exact hd.leftDeriv_eq
  rwa [heq]

/-- Lemma `lmm:tran:continuous` (ii): `tauRightSecondDeriv τ` is nonincreasing on `(0, ∞)`. -/
theorem tauRightSecondDeriv_antitoneOn {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    AntitoneOn (tauRightSecondDeriv τ) (Ioi 0) := by
  have hmono := (tauDeriv_concaveOn hτ).neg.monotoneOn_rightDeriv
  rw [interior_Ici] at hmono
  intro x hx y hy hxy
  simp only [tauRightSecondDeriv_def, (hasDerivWithinAt_neg_tauDeriv_right hτ hx).rightDeriv_eq,
    (hasDerivWithinAt_neg_tauDeriv_right hτ hy).rightDeriv_eq]
  exact neg_le_neg (hmono hx hy hxy)

/-- Lemma `lmm:tran:continuous` (ii): `tauLeftSecondDeriv τ` is nonincreasing on `(0, ∞)`. -/
theorem tauLeftSecondDeriv_antitoneOn {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    AntitoneOn (tauLeftSecondDeriv τ) (Ioi 0) := by
  have hmono := (tauDeriv_concaveOn hτ).neg.monotoneOn_leftDeriv
  rw [interior_Ici] at hmono
  intro x hx y hy hxy
  simp only [tauLeftSecondDeriv_def, (hasDerivWithinAt_neg_tauDeriv_left hτ hx).leftDeriv_eq,
    (hasDerivWithinAt_neg_tauDeriv_left hτ hy).leftDeriv_eq]
  exact neg_le_neg (hmono hx hy hxy)

/-- Lemma `lmm:tran:continuous` (ii): `tauRightSecondDeriv τ x ≤ tauLeftSecondDeriv τ x` for all
`x > 0`. -/
theorem tauRightSecondDeriv_le_tauLeftSecondDeriv {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x : ℝ} (hx : 0 < x) :
    tauRightSecondDeriv τ x ≤ tauLeftSecondDeriv τ x := by
  have hx_int : x ∈ interior (Ici (0 : ℝ)) := by simpa [interior_Ici] using hx
  have hle := (tauDeriv_concaveOn hτ).neg.leftDeriv_le_rightDeriv_of_mem_interior hx_int
  simp only [tauRightSecondDeriv_def, tauLeftSecondDeriv_def,
    (hasDerivWithinAt_neg_tauDeriv_right hτ hx).rightDeriv_eq,
    (hasDerivWithinAt_neg_tauDeriv_left hτ hx).leftDeriv_eq]
  exact neg_le_neg hle

/-- Nonnegativity of `tauRightSecondDeriv τ x` on `(0, ∞)`. -/
theorem tauRightSecondDeriv_nonneg {τ : ℝ → ℝ} (hτ : IsClassS τ) {x : ℝ} (hx : 0 < x) :
    0 ≤ tauRightSecondDeriv τ x := by
  rw [tauRightSecondDeriv_def, rightDeriv_def]
  exact ((tauDeriv_monotoneOn hτ).mono (Ioi_subset_Ici hx.le)).derivWithin_nonneg

/-- Fundamental theorem of calculus for `τ ∈ S`: `∫ x in a..b, tauDeriv τ x = τ b - τ a` for
`0 ≤ a ≤ b`. -/
theorem integral_tauDeriv_eq_sub {τ : ℝ → ℝ} (hτ : IsClassS τ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, tauDeriv τ x) = τ b - τ a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((continuousOn_of_isClassS hτ).mono fun _ (hx : _ ∈ Icc a b) ↦ ha.trans hx.1)
    (fun _ hx ↦ hasDerivAt_of_isClassS hτ (ha.trans_lt hx.1))
    (intervalIntegrable_tauDeriv hτ ha hab)

/-- Lemma `lmm:tran:continuous` (iii): the right-hand derivative of `τ ∈ S` at `0` exists and
equals `tauDeriv τ 0`. -/
theorem hasRightDerivAt_zero_of_isClassS {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    HasRightDerivAt τ (tauDeriv τ 0) 0 := by
  rw [hasRightDerivAt_iff, hasDerivWithinAt_iff_tendsto_slope]
  simp only [mem_Ioi, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_tauDeriv_nhdsGT_zero hτ) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    rw [slope_def_field, sub_zero, ← integral_tauDeriv_eq_sub hτ le_rfl hh_pos.le]
    have h0 : ∫ _ in (0 : ℝ)..h, tauDeriv τ 0 = tauDeriv τ 0 * h := by simp [smul_eq_mul, mul_comm]
    have hle := intervalIntegral.integral_mono_on hh_pos.le intervalIntegrable_const
      (intervalIntegrable_tauDeriv hτ le_rfl hh_pos.le)
      fun x hx ↦ tauDeriv_monotoneOn hτ (mem_Ici.2 le_rfl) hx.1 hx.1
    rw [h0] at hle; exact (le_div_iff₀ hh_pos).2 hle
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    rw [slope_def_field, sub_zero, ← integral_tauDeriv_eq_sub hτ le_rfl hh_pos.le]
    have hh' : ∫ _ in (0 : ℝ)..h, tauDeriv τ h = tauDeriv τ h * h := by simp [smul_eq_mul, mul_comm]
    have hle := intervalIntegral.integral_mono_on hh_pos.le
      (intervalIntegrable_tauDeriv hτ le_rfl hh_pos.le) intervalIntegrable_const
      fun x hx ↦ tauDeriv_monotoneOn hτ hx.1 hh_pos.le hx.2
    rw [hh'] at hle; exact (div_le_iff₀ hh_pos).2 hle

/-- Lemma `lmm:tran:continuous` (iii): `rightDeriv τ 0 = tauDeriv τ 0` for `τ ∈ S`. -/
theorem rightDeriv_zero_of_isClassS {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    rightDeriv τ 0 = tauDeriv τ 0 :=
  (hasRightDerivAt_zero_of_isClassS hτ).rightDeriv_eq

/-- For `τ ∈ S` and `x ≥ 0`, `x * tauRightSecondDeriv τ x ≤ tauDeriv τ x - tauDeriv τ 0`. -/
theorem mul_tauRightSecondDeriv_le_tauDeriv {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x : ℝ} (hx : 0 ≤ x) :
    x * tauRightSecondDeriv τ x ≤ tauDeriv τ x - tauDeriv τ 0 := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  have hmono : MonotoneOn (tauDeriv τ) (Icc 0 x) := (tauDeriv_monotoneOn hτ).mono fun _ hz ↦ hz.1
  obtain ⟨hdiff, hint, hle⟩ := monotoneOn_ae_diff_and_integral_deriv_le hx_pos hmono
  have hae : (fun _ : ℝ ↦ tauRightSecondDeriv τ x) ≤ᵐ[volume.restrict (Icc 0 x)]
      deriv (tauDeriv τ) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    have h1 := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hdiff
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with z hz hzoo
    have hrd : HasRightDerivAt (tauDeriv τ) (deriv (tauDeriv τ) z) z := by
      rw [hasRightDerivAt_iff]; exact hz.1.hasDerivAt.hasDerivWithinAt
    rw [← hrd.rightDeriv_eq, ← tauRightSecondDeriv_def]
    exact tauRightSecondDeriv_antitoneOn hτ hzoo.1 hx_pos hzoo.2.le
  have hconst : ∫ _ in (0 : ℝ)..x, tauRightSecondDeriv τ x = x * tauRightSecondDeriv τ x := by
    simp [smul_eq_mul]
  have hm := intervalIntegral.integral_mono_ae_restrict hx_pos.le intervalIntegrable_const hint hae
  rw [hconst] at hm; exact hm.trans hle

/-- Supporting-line bound for `tauDeriv τ`: for `x₀ > 0` and `u ≥ 0`,
`tauDeriv τ u ≤ tauDeriv τ x₀ + tauRightSecondDeriv τ x₀ * (u - x₀)`. -/
theorem tauDeriv_le_linear_tauRightSecondDeriv {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x₀ u : ℝ} (hx₀ : 0 < x₀) (hu : 0 ≤ u) :
    tauDeriv τ u ≤ tauDeriv τ x₀ + tauRightSecondDeriv τ x₀ * (u - x₀) := by
  rcases lt_trichotomy u x₀ with hlt | rfl | hgt
  · have hl := (tauDeriv_concaveOn hτ).neg.slope_le_of_hasDerivWithinAt_Iio hu hx₀.le hlt
      (hasLeftDerivAt_iff.1 (hasLeftDerivAt_tauDeriv hτ hx₀)).neg
    rw [slope_def_field] at hl; simp only [Pi.neg_apply] at hl
    have hpos : 0 < x₀ - u := sub_pos.2 hlt
    have hdiv : tauLeftSecondDeriv τ x₀ ≤ (tauDeriv τ x₀ - tauDeriv τ u) / (x₀ - u) := by
      rw [show (-tauDeriv τ x₀ - -tauDeriv τ u) / (x₀ - u) =
        -((tauDeriv τ x₀ - tauDeriv τ u) / (x₀ - u)) by ring] at hl
      linarith
    have hle1 := (le_div_iff₀ hpos).1 hdiv
    have hle2 := mul_le_mul_of_nonneg_right
      (tauRightSecondDeriv_le_tauLeftSecondDeriv hτ hx₀) hpos.le
    linarith
  · simp
  · have hr := (tauDeriv_concaveOn hτ).neg.le_slope_of_hasDerivWithinAt_Ioi hx₀.le hu hgt
      (hasRightDerivAt_iff.1 (hasRightDerivAt_tauDeriv hτ hx₀)).neg
    rw [slope_def_field] at hr; simp only [Pi.neg_apply] at hr
    have hpos : 0 < u - x₀ := sub_pos.2 hgt
    have hdiv : (tauDeriv τ u - tauDeriv τ x₀) / (u - x₀) ≤ tauRightSecondDeriv τ x₀ := by
      rw [show (-tauDeriv τ u - -tauDeriv τ x₀) / (u - x₀) =
        -((tauDeriv τ u - tauDeriv τ x₀) / (u - x₀)) by ring] at hr
      linarith
    linarith [(div_le_iff₀ hpos).1 hdiv]

/-- Equation `eq:linquad` (general form for `τ ∈ S` with `tauRightSecondDeriv τ x₀`): for
`x₀ > 0` and `x ≥ 0`, `τ x₀ + x * tauDeriv τ x₀ ≤ τ (x₀ + x)` and
`τ (x₀ + x) ≤ τ x₀ + x * tauDeriv τ x₀ + (1 / 2) * x ^ 2 * tauRightSecondDeriv τ x₀`. -/
theorem tau_add_le_quadratic_tauRightSecondDeriv {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 ≤ x) :
    τ x₀ + x * tauDeriv τ x₀ ≤ τ (x₀ + x) ∧
      τ (x₀ + x) ≤ τ x₀ + x * tauDeriv τ x₀ + (1 / 2 : ℝ) * x ^ 2 * tauRightSecondDeriv τ x₀ := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  constructor
  · have hslope := hτ.convex.le_slope_of_hasDerivAt hx₀.le (by change 0 ≤ x₀ + x; linarith)
      (by linarith) (hasDerivAt_of_isClassS hτ hx₀)
    rw [slope_def_field, add_sub_cancel_left] at hslope
    linarith [(le_div_iff₀ hx_pos).1 hslope]
  · let L : ℝ → ℝ := fun u ↦ tauDeriv τ x₀ + tauRightSecondDeriv τ x₀ * (u - x₀)
    let P : ℝ → ℝ :=
      fun u ↦ tauDeriv τ x₀ * (u - x₀) + (1 / 2 : ℝ) * tauRightSecondDeriv τ x₀ * (u - x₀) ^ 2
    have hP_deriv : ∀ u : ℝ, HasDerivAt P (L u) u := fun u ↦ by
      have h1 := ((hasDerivAt_id u).sub_const x₀).const_mul (tauDeriv τ x₀)
      have h2 := (((hasDerivAt_id u).sub_const x₀).pow 2).const_mul
        ((1 / 2 : ℝ) * tauRightSecondDeriv τ x₀)
      exact (h1.add h2).congr_deriv (by dsimp [L]; ring)
    have hint_L : IntervalIntegrable L volume x₀ (x₀ + x) :=
      (by fun_prop : Continuous L).intervalIntegrable x₀ (x₀ + x)
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_tauDeriv hτ hx₀.le (by linarith)) hint_L
      fun u hu ↦ tauDeriv_le_linear_tauRightSecondDeriv hτ hx₀ (by linarith [hx₀, hu.1])
    rw [integral_tauDeriv_eq_sub hτ hx₀.le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hP_deriv u) hint_L] at hmono
    rw [show P x₀ = 0 by simp [P],
      show P (x₀ + x) = x * tauDeriv τ x₀ + (1 / 2 : ℝ) * x ^ 2 * tauRightSecondDeriv τ x₀ by
        dsimp [P]; ring,
      sub_zero] at hmono
    linarith

/-- Lemma `lmm:tranconcave` (i), part 1: subadditivity of `tauDeriv τ` on `[0, ∞)`. -/
theorem tauDeriv_add_le {τ : ℝ → ℝ} (hτ : IsClassS τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tauDeriv τ (x + y) ≤ tauDeriv τ x + tauDeriv τ y :=
  concave_subadditive_of_nonneg (tauDeriv_concaveOn hτ) (tauDeriv_nonneg hτ 0 le_rfl) hx hy

/-- Lemma `lmm:tranconcave` (i), part 2:
`tauDeriv τ x + tauDeriv τ y ≤ 2 * tauDeriv τ ((x + y) / 2)`. -/
theorem tauDeriv_le_two_mul_tauDeriv_half {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tauDeriv τ x + tauDeriv τ y ≤ 2 * tauDeriv τ ((x + y) / 2) := by
  have hconc := (tauDeriv_concaveOn hτ).2 (mem_Ici.2 hx) (mem_Ici.2 hy)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hxy : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
  rw [hxy] at hconc; linarith

/-- Lemma `lmm:tranconcave` (ii), part 1: for `0 ≤ a ≤ 1` and `0 ≤ x`,
`a * tauDeriv τ x ≤ tauDeriv τ (a * x)`. -/
theorem le_tauDeriv_smul_of_le_one {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 ≤ x) :
    a * tauDeriv τ x ≤ tauDeriv τ (a * x) := by
  have hconc := (tauDeriv_concaveOn hτ).2 (mem_Ici.2 le_rfl) (mem_Ici.2 hx)
    (sub_nonneg.2 ha1) ha0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hconc
  linarith [mul_nonneg (sub_nonneg.2 ha1) (tauDeriv_nonneg hτ 0 le_rfl)]

/-- Lemma `lmm:tranconcave` (ii), part 2: for `1 ≤ a` and `0 ≤ x`,
`tauDeriv τ (a * x) ≤ a * tauDeriv τ x`. -/
theorem tauDeriv_smul_le_of_one_le {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    tauDeriv τ (a * x) ≤ a * tauDeriv τ x := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hinv := le_tauDeriv_smul_of_le_one hτ (inv_nonneg.2 ha_pos.le) (inv_le_one_of_one_le₀ ha)
    (mul_nonneg ha_pos.le hx)
  rw [inv_mul_cancel_left₀ ha_pos.ne'] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv ha_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul] at hmul

/-- Lemma `lmm:tranconcave` (iii): for `0 ≤ x ≤ y`, `x * tauDeriv τ y ≤ y * tauDeriv τ x`. -/
theorem mul_tauDeriv_le_of_le {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * tauDeriv τ y ≤ y * tauDeriv τ x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [zero_mul]
    exact mul_nonneg (le_trans le_rfl hxy) (tauDeriv_nonneg hτ 0 le_rfl)
  · have ha : 1 ≤ y / x := (one_le_div hx_pos).2 hxy
    have hscale := tauDeriv_smul_le_of_one_le hτ ha hx
    rw [div_mul_cancel₀ _ hx_pos.ne'] at hscale
    have hmul := mul_le_mul_of_nonneg_left hscale hx_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hx_pos.ne'] at hmul

end ClassSProperties

end

end Papers.arxiv_2310_13668
