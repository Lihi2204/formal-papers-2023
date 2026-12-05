module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "The existence of
   ground state solutions for nonlinear p-Laplacian equations on lattice graphs",
   arXiv:2310.08119, https://arxiv.org/abs/2310.08119v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Normed.Lp.Dual

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smoothness of the `ℓᵖ` norm for `1 < p < ∞`

This file develops the signed power function `r ↦ |r|^(p - 2) * r`, a general criterion upgrading
continuous Gateaux differentiability along rays to Fréchet differentiability and `C¹` regularity on
real normed spaces, and the `C¹` smoothness and Fréchet derivative of `x ↦ (1 / p) * ‖x‖^p` on
real `ℓᵖ` sequence spaces `lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)` for `1 < p < ∞`.

## Main declarations

* `Papers.arxiv_2310_08119.signedRpow`: the signed power `|r| ^ (p - 2) * r`.
* `Papers.arxiv_2310_08119.hasDerivAt_abs_rpow`: derivative of `t ↦ |t| ^ p` for `1 < p`.
* `Papers.arxiv_2310_08119.hasFDerivAt_of_hasDerivAt_zero_of_continuous`,
  `Papers.arxiv_2310_08119.contDiffOn_one_of_hasDerivAt_zero_of_continuousOn`,
  `Papers.arxiv_2310_08119.contDiff_one_of_hasDerivAt_zero_of_continuous`:
  continuous Gateaux derivative implies Fréchet differentiability and `C¹` regularity.
* `Papers.arxiv_2310_08119.lpConjExp`,
  `Papers.arxiv_2310_08119.holderConjugate_ofReal_lpConjExp`:
  Hölder conjugate exponent `p / (p - 1)` in `ℝ` and `ℝ≥0∞`.
* `Papers.arxiv_2310_08119.lpSignedRpow`, `Papers.arxiv_2310_08119.lpNormDeriv`:
  coordinatewise signed `(p - 1)`-power in `ℓ^{p/(p-1)}` and the corresponding dual functional on
  `ℓᵖ`.
* `Papers.arxiv_2310_08119.hasDerivAt_one_div_mul_lpNorm_rpow_ray`,
  `Papers.arxiv_2310_08119.hasFDerivAt_one_div_mul_lpNorm_rpow`,
  `Papers.arxiv_2310_08119.contDiff_one_div_mul_lpNorm_rpow`:
  directional derivative, Fréchet derivative, and `C¹` regularity of `(1 / p) * ‖x‖ ^ p` on `ℓᵖ`.
* `Papers.arxiv_2310_08119.tsum_abs_rpow_holder_le`:
  Hölder inequality for `∑' i, |x i| ^ (p - 1) * |y i|`.

## Source correspondence

Self-contained real-sequence `ℓᵖ` differentiability prerequisites supporting the $C^1$ regularity
proof of $\phi(u) = \frac{1}{p}\|u\|^p$ in Section 3 of
`p-laplacian.tex` (lines 529--534).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2310_08119

/-! ### Signed real powers and 1D derivatives -/

/-- The signed real power `|r| ^ (p - 2) * r`, equal to `|r| ^ (p - 1) * Real.sign r` for
`1 < p` and vanishing at `0`. -/
def signedRpow (p r : ℝ) : ℝ := |r| ^ (p - 2) * r

/-- Unfolding formula for `signedRpow`. -/
theorem signedRpow_def (p r : ℝ) : signedRpow p r = |r| ^ (p - 2) * r := rfl

/-- At `r = 0`, `signedRpow p 0` vanishes for every exponent `p`. -/
@[simp]
theorem signedRpow_zero (p : ℝ) : signedRpow p 0 = 0 := by
  simp [signedRpow]

/-- `signedRpow p` is an odd function. -/
@[simp]
theorem signedRpow_neg (p r : ℝ) : signedRpow p (-r) = -signedRpow p r := by
  simp [signedRpow, abs_neg, mul_neg]

/-- At `p = 2`, `signedRpow 2` is the identity. -/
@[simp]
theorem signedRpow_two (r : ℝ) : signedRpow 2 r = r := by
  simp [signedRpow]

/-- Multiplying `signedRpow p r` by `r` recovers `|r| ^ p` when `1 < p`. -/
theorem signedRpow_mul_self {p : ℝ} (hp : 1 < p) (r : ℝ) : signedRpow p r * r = |r| ^ p := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hpos : 0 < |r| := abs_pos.mpr hr
    have hrr : r * r = |r| ^ (2 : ℝ) := by
      calc r * r = r ^ 2 := (sq r).symm
        _ = |r| ^ 2 := (sq_abs r).symm
        _ = |r| ^ (2 : ℝ) := (Real.rpow_two |r|).symm
    calc signedRpow p r * r = |r| ^ (p - 2) * (r * r) := by rw [signedRpow, mul_assoc]
      _ = |r| ^ (p - 2) * |r| ^ (2 : ℝ) := by rw [hrr]
      _ = |r| ^ ((p - 2) + 2) := (Real.rpow_add hpos _ _).symm
      _ = |r| ^ p := by ring_nf

/-- For `1 < p`, `|signedRpow p r| = |r| ^ (p - 1)`. -/
theorem abs_signedRpow {p : ℝ} (hp : 1 < p) (r : ℝ) : |signedRpow p r| = |r| ^ (p - 1) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
  · have hpos : 0 < |r| := abs_pos.mpr hr
    calc |signedRpow p r|
        = |(|r| ^ (p - 2))| * |r| := abs_mul _ _
      _ = |r| ^ (p - 2) * |r| ^ (1 : ℝ) := by
          rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _), Real.rpow_one]
      _ = |r| ^ ((p - 2) + 1) := (Real.rpow_add hpos _ _).symm
      _ = |r| ^ (p - 1) := by ring_nf

/-- `signedRpow p r` equals `|r| ^ (p - 1) * Real.sign r` for every `p, r : ℝ`. -/
theorem signedRpow_eq_rpow_sub_one_mul_sign (p r : ℝ) :
    signedRpow p r = |r| ^ (p - 1) * Real.sign r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hpos : 0 < -r := neg_pos.mpr hr
    rw [Real.sign_of_neg hr, mul_neg_one, signedRpow, abs_of_neg hr]
    calc (-r) ^ (p - 2) * r = -((-r) ^ (p - 2) * (-r)) := by ring
      _ = -((-r) ^ (p - 2) * (-r) ^ (1 : ℝ)) := by rw [Real.rpow_one]
      _ = -((-r) ^ ((p - 2) + 1)) := by rw [← Real.rpow_add hpos]
      _ = -((-r) ^ (p - 1)) := by ring_nf
  · simp
  · rw [Real.sign_of_pos hr, mul_one, signedRpow, abs_of_pos hr]
    calc r ^ (p - 2) * r = r ^ (p - 2) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((p - 2) + 1) := (Real.rpow_add hr _ _).symm
      _ = r ^ (p - 1) := by ring_nf

/-- Raising `|signedRpow p r|` to the conjugate power `p / (p - 1)` gives `|r| ^ p`. -/
theorem abs_signedRpow_rpow_conj {p : ℝ} (hp : 1 < p) (r : ℝ) :
    |signedRpow p r| ^ (p / (p - 1)) = |r| ^ p := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [abs_signedRpow hp r, ← Real.rpow_mul (abs_nonneg r), mul_div_cancel₀ _ hp1]

/-- For `1 < p`, `signedRpow p` is continuous on `ℝ`. -/
theorem continuous_signedRpow {p : ℝ} (hp : 1 < p) : Continuous (signedRpow p) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · rw [ContinuousAt, signedRpow_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le
    have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using hcont.tendsto 0
    refine h0.congr fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_signedRpow hp t]
  · refine (ContinuousAt.mul ?_ continuousAt_id)
    exact continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hr))

/-- For `1 < p`, `t ↦ |t| ^ p` is differentiable at every `a : ℝ` with derivative
`p * signedRpow p a`. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * signedRpow p a) a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 a] fun t : ℝ ↦ (-t) ^ p := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio ha] with t ht
      rw [abs_of_neg ht]
    have hlin : HasDerivAt (fun t : ℝ ↦ -t) (-1) a := (hasDerivAt_id a).neg
    refine ((hlin.rpow_const (Or.inl (neg_ne_zero.mpr ha.ne))).congr_deriv ?_).congr_of_eventuallyEq
      hev
    rw [signedRpow_eq_rpow_sub_one_mul_sign, Real.sign_of_neg ha, abs_of_neg ha]
    ring
  · rw [signedRpow_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero,
      tendsto_zero_iff_norm_tendsto_zero]
    have hsub : 0 < p - 1 := sub_pos.mpr hp
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hsub.le
    refine (by simpa [Real.zero_rpow hsub.ne'] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have htabs : 0 < |t| := abs_pos.mpr ht
    simp only [zero_add, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
      smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg htabs.le p)]
    rw [← Real.rpow_neg_one, ← Real.rpow_add htabs, neg_add_eq_sub]
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 a] fun t : ℝ ↦ t ^ p := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi ha] with t ht
      rw [abs_of_pos ht]
    refine ((hasDerivAt_id a).rpow_const (Or.inl ha.ne')).congr_deriv ?_ |>.congr_of_eventuallyEq
      hev
    rw [signedRpow_eq_rpow_sub_one_mul_sign, Real.sign_of_pos ha, abs_of_pos ha]
    dsimp [id]
    ring_nf

/-- For `1 < p`, `t ↦ |a + t * b| ^ p` is differentiable at every `t₀ : ℝ` with derivative
`p * signedRpow p (a + t₀ * b) * b`. -/
theorem hasDerivAt_abs_add_mul_rpow_at {p : ℝ} (hp : 1 < p) (a b t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |a + t * b| ^ p) (p * signedRpow p (a + t₀ * b) * b) t₀ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b t₀ := by
    simpa using (hasDerivAt_const t₀ a).fun_add ((hasDerivAt_id t₀).mul_const b)
  exact (hasDerivAt_abs_rpow hp (a + t₀ * b)).comp t₀ hlin

/-- For `1 < p`, `t ↦ |a + t * b| ^ p` is differentiable at `0` with derivative
`p * signedRpow p a * b`. -/
theorem hasDerivAt_abs_add_mul_rpow {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |a + t * b| ^ p) (p * signedRpow p a * b) 0 := by
  simpa using hasDerivAt_abs_add_mul_rpow_at hp a b 0

/-! ### Continuous Gateaux differentiability implies `C¹` -/

section GateauxToFrechet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function on an open subset of a real normed space that admits directional
derivatives along every ray matching a continuous linear-map field `L` is Fréchet differentiable at
each point of continuity of `L`. -/
theorem hasFDerivAt_of_hasDerivAt_zero_of_continuous {U : Set E} (hU : IsOpen U) {x : E}
    (hx : x ∈ U) {f : E → ℝ} {L : E → (E →L[ℝ] ℝ)} (hL : ContinuousAt L x)
    (hf : ∀ y ∈ U, ∀ h : E, HasDerivAt (fun t : ℝ ↦ f (y + t • h)) (L y h) 0) :
    HasFDerivAt f (L x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hball_mem : U ∩ L ⁻¹' Metric.ball (L x) c ∈ 𝓝 x :=
    Filter.inter_mem (hU.mem_nhds hx) (hL.preimage_mem_nhds (Metric.ball_mem_nhds (L x) hc))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hball_mem
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, fun h hh ↦ ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Metric.ball x r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)
      _ = ‖h‖ := one_mul _
      _ < r := by simpa [dist_zero_right] using hh
  let g : ℝ → ℝ := fun t ↦ f (x + t • h) - t * L x h
  have hg_deriv : ∀ t₀ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((L (x + t₀ • h) - L x) h) (Icc (0 : ℝ) 1) t₀ := by
    intro t₀ ht₀
    have hz : x + t₀ • h ∈ U := (hr_sub (hseg t₀ ht₀)).1
    have hshift : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := by
      simpa using (hasDerivAt_id t₀).fun_sub (hasDerivAt_const t₀ t₀)
    have hray : HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (L (x + t₀ • h) h) t₀ := by
      have hcomp := (hf (x + t₀ • h) hz h).scomp_of_eq t₀ hshift (sub_self t₀).symm
      have hfun : ((fun t : ℝ ↦ f (x + t₀ • h + t • h)) ∘ fun t : ℝ ↦ t - t₀) =
          fun t : ℝ ↦ f (x + t • h) := by
        ext t
        simp only [Function.comp_apply]
        rw [add_assoc, ← add_smul, add_sub_cancel]
      rw [hfun, one_smul] at hcomp
      exact hcomp
    have hlin : HasDerivAt (fun t : ℝ ↦ t * L x h) (L x h) t₀ := by
      simpa using (hasDerivAt_id t₀).mul_const (L x h)
    exact (hray.fun_sub hlin).hasDerivWithinAt
  have hg_bound : ∀ t₀ ∈ Ico (0 : ℝ) 1, ‖(L (x + t₀ • h) - L x) h‖ ≤ c * ‖h‖ := fun t₀ ht₀ ↦ by
    have hLt : ‖L (x + t₀ • h) - L x‖ < c := by
      rw [← dist_eq_norm]
      exact (hr_sub (hseg t₀ (Ico_subset_Icc_self ht₀))).2
    exact ((L (x + t₀ • h) - L x).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hLt.le (norm_nonneg h))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hg_bound
  rw [sub_right_comm]
  simpa [g] using hmvt

/-- Continuous directional differentiability on an open subset of a real normed space implies
`C¹` regularity and identifies the Fréchet derivative on that open set. -/
theorem contDiffOn_one_of_hasDerivAt_zero_of_continuousOn {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} {L : E → (E →L[ℝ] ℝ)} (hL : ContinuousOn L U)
    (hf : ∀ y ∈ U, ∀ h : E, HasDerivAt (fun t : ℝ ↦ f (y + t • h)) (L y h) 0) :
    ContDiffOn ℝ 1 f U ∧ ∀ y ∈ U, fderiv ℝ f y = L y := by
  have hfderiv : ∀ y ∈ U, HasFDerivAt f (L y) y := fun y hy ↦
    hasFDerivAt_of_hasDerivAt_zero_of_continuous hU hy (hL.continuousAt (hU.mem_nhds hy)) hf
  have heq : ∀ y ∈ U, fderiv ℝ f y = L y := fun y hy ↦ (hfderiv y hy).fderiv
  refine ⟨?_, heq⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun y hy ↦ (hfderiv y hy).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact hL.congr fun y hy ↦ heq y hy

/-- Continuous directional differentiability on the whole real normed space implies `ContDiff ℝ 1`
and identifies `fderiv ℝ f`. -/
theorem contDiff_one_of_hasDerivAt_zero_of_continuous {f : E → ℝ} {L : E → (E →L[ℝ] ℝ)}
    (hL : Continuous L)
    (hf : ∀ y : E, ∀ h : E, HasDerivAt (fun t : ℝ ↦ f (y + t • h)) (L y h) 0) :
    ContDiff ℝ 1 f ∧ ∀ x : E, fderiv ℝ f x = L x := by
  have h := contDiffOn_one_of_hasDerivAt_zero_of_continuousOn isOpen_univ
    hL.continuousOn (fun y _ h ↦ hf y h)
  exact ⟨contDiffOn_univ.mp h.1, fun x ↦ h.2 x (mem_univ x)⟩

end GateauxToFrechet

/-! ### Hölder duality and `C¹` smoothness on `lp` -/

/-- The Hölder conjugate exponent `p / (p - 1)` of `p : ℝ`. -/
def lpConjExp (p : ℝ) : ℝ := p / (p - 1)

/-- Unfolding formula for `lpConjExp`. -/
theorem lpConjExp_def (p : ℝ) : lpConjExp p = p / (p - 1) := rfl

/-- For `1 < p`, the conjugate exponent `lpConjExp p` is strictly greater than `1`. -/
theorem one_lt_lpConjExp {p : ℝ} (hp : 1 < p) : 1 < lpConjExp p := by
  rw [lpConjExp, one_lt_div (sub_pos.mpr hp)]
  linarith

/-- For `1 < p`, the conjugate exponent `lpConjExp p` is positive. -/
theorem lpConjExp_pos {p : ℝ} (hp : 1 < p) : 0 < lpConjExp p :=
  zero_lt_one.trans (one_lt_lpConjExp hp)

/-- Real Hölder conjugacy of `p` and `lpConjExp p` for `1 < p`. -/
theorem real_holderConjugate_lpConjExp {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (lpConjExp p) :=
  Real.HolderConjugate.conjExponent hp

/-- Extended real Hölder conjugacy of `ENNReal.ofReal (lpConjExp p)` and `ENNReal.ofReal p`. -/
theorem holderConjugate_ofReal_lpConjExp {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal (lpConjExp p)).HolderConjugate (ENNReal.ofReal p) :=
  (real_holderConjugate_lpConjExp hp).symm.ennrealOfReal

/-- `Fact (1 ≤ ENNReal.ofReal p)` deduced from `1 < p`. -/
theorem fact_one_le_ofReal {p : ℝ} (hp : 1 < p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.mpr hp.le⟩

/-- `Fact (1 ≤ ENNReal.ofReal (lpConjExp p))` deduced from `1 < p`. -/
theorem fact_one_le_ofReal_lpConjExp {p : ℝ} (hp : 1 < p) :
    Fact (1 ≤ ENNReal.ofReal (lpConjExp p)) :=
  ⟨ENNReal.one_le_ofReal.mpr (one_lt_lpConjExp hp).le⟩

/-- Coordinatewise signed `(p - 1)`-power map from `ℓᵖ` to `ℓ^{p/(p-1)}`. -/
def lpSignedRpow (ι : Type*) {p : ℝ} (hp : 1 < p)
    (x : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal (lpConjExp p)) where
  val i := signedRpow p (x i)
  property := by
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
      rw [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]
      exact zero_lt_one.trans hp
    refine memℓp_gen ?_
    have hx := (lp.memℓp x).summable hp_pos
    refine hx.congr fun i ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ENNReal.toReal_ofReal (zero_lt_one.trans hp).le,
      ENNReal.toReal_ofReal (lpConjExp_pos hp).le]
    exact (abs_signedRpow_rpow_conj hp (x i)).symm

/-- Coordinate evaluation of `lpSignedRpow`. -/
@[simp]
theorem lpSignedRpow_apply {ι : Type*} {p : ℝ} (hp : 1 < p)
    (x : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) (i : ι) :
    lpSignedRpow ι hp x i = signedRpow p (x i) := rfl

/-- The `ℓ^{p/(p-1)}` norm of `lpSignedRpow ι hp x` equals `‖x‖ ^ (p - 1)`. -/
theorem norm_lpSignedRpow {ι : Type*} {p : ℝ} (hp : 1 < p)
    (x : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    ‖lpSignedRpow ι hp x‖ = ‖x‖ ^ (p - 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq_pos : 0 < lpConjExp p := lpConjExp_pos hp
  have hq_toReal : (ENNReal.ofReal (lpConjExp p)).toReal = lpConjExp p :=
    ENNReal.toReal_ofReal hq_pos.le
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hq_toReal_pos : 0 < (ENNReal.ofReal (lpConjExp p)).toReal := by
    rw [hq_toReal]; exact hq_pos
  have hp_toReal_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [hp_toReal]; exact hp_pos
  rw [lp.norm_eq_tsum_rpow hq_toReal_pos, hq_toReal]
  have hnx : ‖x‖ ^ p = ∑' i, ‖x i‖ ^ p := by
    simpa [hp_toReal] using lp.norm_rpow_eq_tsum hp_toReal_pos x
  have htsum : (∑' i, ‖lpSignedRpow ι hp x i‖ ^ lpConjExp p) = ‖x‖ ^ p := by
    rw [hnx]
    refine tsum_congr fun i ↦ ?_
    rw [lpSignedRpow_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_signedRpow_rpow_conj hp (x i)
  rw [htsum, ← Real.rpow_mul (lp.norm_nonneg' x)]
  congr 1
  rw [lpConjExp]
  field_simp [hp_pos.ne', hp1_ne]

private theorem abs_add_rpow_le {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    |a + b| ^ r ≤ 2 ^ r * (|a| ^ r + |b| ^ r) := by
  have htri : |a + b| ≤ 2 * max |a| |b| := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ max |a| |b| + max |a| |b| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |a| |b| := (two_mul _).symm
  have hmax : (max |a| |b|) ^ r ≤ |a| ^ r + |b| ^ r := by
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) r)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) r)
  calc |a + b| ^ r ≤ (2 * max |a| |b|) ^ r := Real.rpow_le_rpow (abs_nonneg _) htri hr
    _ = 2 ^ r * (max |a| |b|) ^ r := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ 2 ^ r * (|a| ^ r + |b| ^ r) := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- The map `lpSignedRpow ι hp : ℓᵖ → ℓ^{p/(p-1)}` is continuous. -/
theorem continuous_lpSignedRpow {ι : Type*} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (lpConjExp p))] :
    Continuous (lpSignedRpow ι hp) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  set q : ℝ := lpConjExp p
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := lpConjExp_pos hp
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hq_toReal_pos : 0 < (ENNReal.ofReal q).toReal := by rw [hq_toReal]; exact hq_pos
  have hp_toReal_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hp_toReal]; exact hp_pos
  have hx_sum : Summable (fun i : ι ↦ |x i| ^ p) := by
    simpa [Real.norm_eq_abs, hp_toReal] using (lp.memℓp x).summable hp_toReal_pos
  set C : ℝ := 2 ^ q * (2 ^ p + 1)
  have hC_pos : 0 < C := by positivity
  have hεq : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
  have htail_ev : ∀ᶠ s : Finset ι in atTop,
      ∑' i : ↑(sᶜ : Set ι), |x i| ^ p < (ε ^ q / 3) / C :=
    (tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun i ↦ |x i| ^ p))).2 _ (by positivity)
  obtain ⟨s, hs⟩ := htail_ev.exists
  have hfin_cont : ContinuousAt
      (fun y : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p) ↦
        ∑ i ∈ s, |signedRpow p (y i) - signedRpow p (x i)| ^ q) x := by
    refine (continuous_finsetSum s fun i _ ↦ ?_).continuousAt
    have hev : Continuous (fun y : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p) ↦ y i) :=
      (lp.lipschitzWith_one_eval (ENNReal.ofReal p) i).continuous
    have hdiff : Continuous (fun y : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p) ↦
        signedRpow p (y i) - signedRpow p (x i)) :=
      ((continuous_signedRpow hp).comp hev).sub continuous_const
    exact (continuous_abs.comp hdiff).rpow_const (fun _ ↦ Or.inr hq_pos.le)
  have hfin_ev : ∀ᶠ y in 𝓝 x,
      ∑ i ∈ s, |signedRpow p (y i) - signedRpow p (x i)| ^ q < ε ^ q / 3 := by
    have h0 : (∑ i ∈ s, |signedRpow p (x i) - signedRpow p (x i)| ^ q) = 0 := by
      simp [Real.zero_rpow hq_pos.ne']
    rw [ContinuousAt, h0] at hfin_cont
    exact hfin_cont (Iio_mem_nhds (by positivity))
  have hnorm_cont : ContinuousAt
      (fun y : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p) ↦ 2 ^ (q + p) * ‖y - x‖ ^ p) x := by
    have h1 : Continuous (fun y : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p) ↦ ‖y - x‖) :=
      (continuous_id.sub continuous_const).norm
    exact (continuous_const.mul (h1.rpow_const fun _ ↦ Or.inr hp_pos.le)).continuousAt
  have hnorm_ev : ∀ᶠ y in 𝓝 x, 2 ^ (q + p) * ‖y - x‖ ^ p < ε ^ q / 3 := by
    have h0 : 2 ^ (q + p) * ‖x - x‖ ^ p = 0 := by
      simp [Real.zero_rpow hp_pos.ne']
    rw [ContinuousAt, h0] at hnorm_cont
    exact hnorm_cont (Iio_mem_nhds (by positivity))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hfin_ev.and hnorm_ev)
  refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
  obtain ⟨hy_fin, hy_norm⟩ := hδ hy
  rw [dist_eq_norm]
  rw [← Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hq_pos]
  have hnorm_diff_eq : ‖lpSignedRpow ι hp y - lpSignedRpow ι hp x‖ ^ q =
      ∑' i : ι, ‖(lpSignedRpow ι hp y - lpSignedRpow ι hp x) i‖ ^ q := by
    simpa [hq_toReal] using
      lp.norm_rpow_eq_tsum hq_toReal_pos (lpSignedRpow ι hp y - lpSignedRpow ι hp x)
  rw [hnorm_diff_eq]
  have hsum_diff : Summable (fun i : ι ↦ |signedRpow p (y i) - signedRpow p (x i)| ^ q) := by
    simpa [lp.coeFn_sub, lpSignedRpow_apply, Real.norm_eq_abs, hq_toReal] using
      (lp.memℓp (lpSignedRpow ι hp y - lpSignedRpow ι hp x)).summable hq_toReal_pos
  have hyx_sum : Summable (fun i : ι ↦ |y i - x i| ^ p) := by
    simpa [lp.coeFn_sub, Real.norm_eq_abs, hp_toReal] using
      (lp.memℓp (y - x)).summable hp_toReal_pos
  have hterm_le : ∀ i : ι, |signedRpow p (y i) - signedRpow p (x i)| ^ q ≤
      2 ^ (q + p) * |y i - x i| ^ p + C * |x i| ^ p := fun i ↦ by
    have hq_eq : q = p / (p - 1) := rfl
    have h1 : |signedRpow p (y i) - signedRpow p (x i)| ^ q ≤
        2 ^ q * (|y i| ^ p + |x i| ^ p) := by
      calc |signedRpow p (y i) - signedRpow p (x i)| ^ q
          = |signedRpow p (y i) + (-signedRpow p (x i))| ^ q := by rw [sub_eq_add_neg]
        _ ≤ 2 ^ q * (|signedRpow p (y i)| ^ q + |-signedRpow p (x i)| ^ q) :=
            abs_add_rpow_le hq_pos.le _ _
        _ = 2 ^ q * (|y i| ^ p + |x i| ^ p) := by
            rw [abs_neg, hq_eq, abs_signedRpow_rpow_conj hp (y i),
              abs_signedRpow_rpow_conj hp (x i)]
    have h2 : |y i| ^ p ≤ 2 ^ p * (|y i - x i| ^ p + |x i| ^ p) := by
      simpa [sub_add_cancel] using abs_add_rpow_le hp_pos.le (y i - x i) (x i)
    calc |signedRpow p (y i) - signedRpow p (x i)| ^ q
        ≤ 2 ^ q * (|y i| ^ p + |x i| ^ p) := h1
      _ ≤ 2 ^ q * (2 ^ p * (|y i - x i| ^ p + |x i| ^ p) + |x i| ^ p) := by
          gcongr
      _ = 2 ^ (q + p) * |y i - x i| ^ p + C * |x i| ^ p := by
          rw [Real.rpow_add two_pos]; simp only [C]; ring
  have htail_le : ∑' i : ↑(sᶜ : Set ι), |signedRpow p (y i) - signedRpow p (x i)| ^ q ≤
      2 ^ (q + p) * ‖y - x‖ ^ p + C * ∑' i : ↑(sᶜ : Set ι), |x i| ^ p := by
    have hsum1 : Summable (fun i : ↑(sᶜ : Set ι) ↦ 2 ^ (q + p) * |y i - x i| ^ p) :=
      (hyx_sum.subtype _).mul_left _
    have hsum2 : Summable (fun i : ↑(sᶜ : Set ι) ↦ C * |x i| ^ p) :=
      (hx_sum.subtype _).mul_left _
    have hmaj_sum : Summable (fun i : ↑(sᶜ : Set ι) ↦
        2 ^ (q + p) * |y i - x i| ^ p + C * |x i| ^ p) := hsum1.add hsum2
    calc ∑' i : ↑(sᶜ : Set ι), |signedRpow p (y i) - signedRpow p (x i)| ^ q
        ≤ ∑' i : ↑(sᶜ : Set ι), (2 ^ (q + p) * |y i - x i| ^ p + C * |x i| ^ p) :=
          (hsum_diff.subtype _).tsum_le_tsum (fun i ↦ hterm_le i) hmaj_sum
      _ = 2 ^ (q + p) * (∑' i : ↑(sᶜ : Set ι), |y i - x i| ^ p) +
            C * (∑' i : ↑(sᶜ : Set ι), |x i| ^ p) := by
          rw [hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left]
      _ ≤ 2 ^ (q + p) * ‖y - x‖ ^ p + C * ∑' i : ↑(sᶜ : Set ι), |x i| ^ p := by
          gcongr
          calc ∑' i : ↑(sᶜ : Set ι), |y i - x i| ^ p
              ≤ ∑ i ∈ s, |y i - x i| ^ p + ∑' i : ↑(sᶜ : Set ι), |y i - x i| ^ p :=
                le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
            _ = ∑' i : ι, |y i - x i| ^ p := hyx_sum.sum_add_tsum_compl
            _ = ‖y - x‖ ^ p := by
                have hyx_norm : ‖y - x‖ ^ p = ∑' i, ‖(y - x) i‖ ^ p := by
                  simpa [hp_toReal] using lp.norm_rpow_eq_tsum hp_toReal_pos (y - x)
                rw [hyx_norm]
                simp [Real.norm_eq_abs]
  have htail_lt : C * ∑' i : ↑(sᶜ : Set ι), |x i| ^ p < ε ^ q / 3 := by
    calc C * ∑' i : ↑(sᶜ : Set ι), |x i| ^ p
        < C * ((ε ^ q / 3) / C) := mul_lt_mul_of_pos_left hs hC_pos
      _ = ε ^ q / 3 := mul_div_cancel₀ _ hC_pos.ne'
  calc ∑' i : ι, ‖(lpSignedRpow ι hp y - lpSignedRpow ι hp x) i‖ ^ q
      = ∑' i : ι, |signedRpow p (y i) - signedRpow p (x i)| ^ q := by
        refine tsum_congr fun i ↦ ?_
        simp [Real.norm_eq_abs]
    _ = ∑ i ∈ s, |signedRpow p (y i) - signedRpow p (x i)| ^ q +
          ∑' i : ↑(sᶜ : Set ι), |signedRpow p (y i) - signedRpow p (x i)| ^ q :=
        hsum_diff.sum_add_tsum_compl.symm
    _ ≤ ∑ i ∈ s, |signedRpow p (y i) - signedRpow p (x i)| ^ q +
          (2 ^ (q + p) * ‖y - x‖ ^ p + C * ∑' i : ↑(sᶜ : Set ι), |x i| ^ p) :=
        add_le_add le_rfl htail_le
    _ < ε ^ q / 3 + (ε ^ q / 3 + ε ^ q / 3) := by linarith
    _ = ε ^ q := by ring

/-- Hölder inequality for `|x i| ^ (p - 1) * |y i|` on `ℓᵖ`. -/
theorem tsum_abs_rpow_holder_le {ι : Type*} {p : ℝ} (hp : 1 < p)
    (x y : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    Summable (fun i ↦ |x i| ^ (p - 1) * |y i|) ∧
      ∑' i, |x i| ^ (p - 1) * |y i| ≤ ‖x‖ ^ (p - 1) * ‖y‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < lpConjExp p := lpConjExp_pos hp
  have hpq : (ENNReal.ofReal (lpConjExp p)).toReal.HolderConjugate (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hp_pos.le]
    exact (real_holderConjugate_lpConjExp hp).symm
  have h := lp.tsum_mul_le_mul_norm hpq (lpSignedRpow ι hp x) y
  have heq : (fun i ↦ ‖lpSignedRpow ι hp x i‖ * ‖y i‖) = fun i ↦ |x i| ^ (p - 1) * |y i| := by
    ext i
    rw [lpSignedRpow_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_signedRpow hp (x i)]
  rw [heq, norm_lpSignedRpow] at h
  exact h

/-- Summability of `i ↦ signedRpow p (x i) * y i` for `x, y ∈ ℓᵖ`. -/
theorem summable_signedRpow_mul {ι : Type*} {p : ℝ} (hp : 1 < p)
    (x y : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    Summable (fun i ↦ signedRpow p (x i) * y i) := by
  refine ((tsum_abs_rpow_holder_le hp x y).1.congr fun i ↦ ?_).of_abs
  rw [abs_mul, abs_signedRpow hp (x i)]

/-- Continuous linear functional on `ℓᵖ` given by pairing with `lpSignedRpow ι hp x`,
representing the Fréchet derivative of `(1 / p) * ‖x‖ ^ p`. -/
def lpNormDeriv (ι : Type*) {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p) →L[ℝ] ℝ :=
  have : Fact (1 ≤ ENNReal.ofReal (lpConjExp p)) := fact_one_le_ofReal_lpConjExp hp
  have := holderConjugate_ofReal_lpConjExp hp
  lp.dualEquiv ℝ ι (ENNReal.ofReal (lpConjExp p)) (ENNReal.ofReal p)
    ENNReal.ofReal_ne_top (lpSignedRpow ι hp x)

/-- Evaluation formula for `lpNormDeriv`. -/
@[simp]
theorem lpNormDeriv_apply {ι : Type*} {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x y : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    lpNormDeriv ι hp x y = ∑' i, signedRpow p (x i) * y i := by
  have : Fact (1 ≤ ENNReal.ofReal (lpConjExp p)) := fact_one_le_ofReal_lpConjExp hp
  have := holderConjugate_ofReal_lpConjExp hp
  rw [lpNormDeriv, lp.dualEquiv_apply]
  simp only [lpSignedRpow_apply]

/-- Operator norm of `lpNormDeriv ι hp x` equals `‖x‖ ^ (p - 1)`. -/
theorem norm_lpNormDeriv {ι : Type*} {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    ‖lpNormDeriv ι hp x‖ = ‖x‖ ^ (p - 1) := by
  have : Fact (1 ≤ ENNReal.ofReal (lpConjExp p)) := fact_one_le_ofReal_lpConjExp hp
  have := holderConjugate_ofReal_lpConjExp hp
  rw [lpNormDeriv, (lp.dualEquiv ℝ ι (ENNReal.ofReal (lpConjExp p)) (ENNReal.ofReal p)
    ENNReal.ofReal_ne_top).norm_map, norm_lpSignedRpow]

/-- `lpNormDeriv ι hp` depends continuously on `x ∈ ℓᵖ`. -/
theorem continuous_lpNormDeriv {ι : Type*} {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    Continuous (lpNormDeriv ι hp) := by
  have : Fact (1 ≤ ENNReal.ofReal (lpConjExp p)) := fact_one_le_ofReal_lpConjExp hp
  have := holderConjugate_ofReal_lpConjExp hp
  exact (lp.dualEquiv ℝ ι (ENNReal.ofReal (lpConjExp p)) (ENNReal.ofReal p)
    ENNReal.ofReal_ne_top).continuous.comp (continuous_lpSignedRpow hp)

/-- Directional derivative along every ray `t ↦ x + t • y` of `(1 / p) * ‖⬝‖ ^ p` at `t = 0`. -/
theorem hasDerivAt_one_div_mul_lpNorm_rpow_ray {ι : Type*} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (x y : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    HasDerivAt (fun t : ℝ ↦ (1 / p) * ‖x + t • y‖ ^ p) (lpNormDeriv ι hp x y) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff, Metric.tendsto_nhds]
  intro ε hε
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hp_toReal_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hp_toReal]; exact hp_pos
  let xyAbs : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p) := lp.toNorm x + lp.toNorm y
  have hxy_sum : Summable (fun i : ι ↦ (|x i| + |y i|) ^ (p - 1) * |y i|) := by
    have h := (tsum_abs_rpow_holder_le hp xyAbs y).1
    refine h.congr fun i ↦ ?_
    have hval : xyAbs i = |x i| + |y i| := by
      simp [xyAbs, Real.norm_eq_abs]
    rw [hval, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  have hx_sum : Summable (fun i : ι ↦ |x i| ^ (p - 1) * |y i|) :=
    (tsum_abs_rpow_holder_le hp x y).1
  let M : ι → ℝ := fun i ↦ p * ((|x i| + |y i|) ^ (p - 1) + |x i| ^ (p - 1)) * |y i|
  have hM_sum : Summable M := by
    simpa [M, mul_add, add_mul, mul_assoc] using (hxy_sum.add hx_sum).mul_left p
  have htail_ev : ∀ᶠ s : Finset ι in atTop, ∑' i : ↑(sᶜ : Set ι), M i < ε / 2 :=
    (tendsto_order.1 (tendsto_tsum_compl_atTop_zero M)).2 _ (by positivity)
  obtain ⟨s, hs⟩ := htail_ev.exists
  let d : ι → ℝ → ℝ := fun i t ↦
    t⁻¹ * ((1 / p) * (|x i + t * y i| ^ p - |x i| ^ p)) - signedRpow p (x i) * y i
  have hd_tendsto : ∀ i ∈ s, Tendsto (fun t ↦ d i t) (𝓝[≠] 0) (𝓝 0) := fun i _ ↦ by
    have h1 := ((hasDerivAt_abs_add_mul_rpow hp (x i) (y i)).const_mul (1 / p))
    have hderiv : (1 / p) * (p * signedRpow p (x i) * y i) = signedRpow p (x i) * y i := by
      field_simp [hp_ne]
    rw [hderiv, hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ht : t ≠ 0)
    simp [d, mul_sub]
  have hfin_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖∑ i ∈ s, d i t‖ < ε / 2 := by
    have hsum_t : Tendsto (fun t ↦ ∑ i ∈ s, d i t) (𝓝[≠] 0) (𝓝 0) := by
      simpa using tendsto_finsetSum s fun i hi ↦ hd_tendsto i hi
    filter_upwards [(Metric.tendsto_nhds.mp hsum_t) (ε / 2) (by positivity)] with t ht
    simpa [dist_zero_right] using ht
  have hball_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| ≤ 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
    simpa [Real.norm_eq_abs] using ht
  filter_upwards [self_mem_nhdsWithin, hfin_ev, hball_ev] with t (ht : t ≠ 0) ht_fin ht_ball
  have hx_rpow_sum : Summable (fun i : ι ↦ |x i| ^ p) := by
    simpa [Real.norm_eq_abs, hp_toReal] using (lp.memℓp x).summable hp_toReal_pos
  have hxt_rpow_sum : Summable (fun i : ι ↦ |x i + t * y i| ^ p) := by
    refine ((lp.memℓp (x + t • y)).summable hp_toReal_pos).congr fun i ↦ ?_
    change ‖(x + t • y) i‖ ^ (ENNReal.ofReal p).toReal = |x i + t * y i| ^ p
    rw [hp_toReal, Real.norm_eq_abs]
    rfl
  have hterm_sum : Summable (fun i : ι ↦ d i t) := by
    have hdiff_sum : Summable (fun i : ι ↦
        t⁻¹ * ((1 / p) * (|x i + t * y i| ^ p - |x i| ^ p))) :=
      ((hxt_rpow_sum.sub hx_rpow_sum).mul_left (1 / p)).mul_left t⁻¹
    exact hdiff_sum.sub (summable_signedRpow_mul hp x y)
  have hslope_eq : t⁻¹ • ((1 / p) * ‖x + (0 + t) • y‖ ^ p - (1 / p) * ‖x + (0 : ℝ) • y‖ ^ p) -
      lpNormDeriv ι hp x y = ∑' i, d i t := by
    have hnorm_xt : ‖x + (0 + t) • y‖ ^ p = ∑' i, |x i + t * y i| ^ p := by
      have h1 : ‖x + t • y‖ ^ p = ∑' i, ‖(x + t • y) i‖ ^ p := by
        simpa [hp_toReal] using lp.norm_rpow_eq_tsum hp_toReal_pos (x + t • y)
      rw [zero_add, h1]
      refine tsum_congr fun i ↦ ?_
      rw [Real.norm_eq_abs]
      rfl
    have hnorm_x : ‖x + (0 : ℝ) • y‖ ^ p = ∑' i, |x i| ^ p := by
      have h1 : ‖x‖ ^ p = ∑' i, ‖x i‖ ^ p := by
        simpa [hp_toReal] using lp.norm_rpow_eq_tsum hp_toReal_pos x
      rw [zero_smul, add_zero, h1]
      simp [Real.norm_eq_abs]
    rw [smul_eq_mul, hnorm_xt, hnorm_x, ← mul_sub, ← hxt_rpow_sum.tsum_sub hx_rpow_sum,
      ← tsum_mul_left, ← tsum_mul_left, lpNormDeriv_apply,
      ← (((hxt_rpow_sum.sub hx_rpow_sum).mul_left (1 / p)).mul_left t⁻¹).tsum_sub
        (summable_signedRpow_mul hp x y)]
  have hbound : ∀ i : ι, |d i t| ≤ M i := fun i ↦ by
    let φ : ℝ → ℝ := fun u ↦ (1 / p) * |x i + u * y i| ^ p
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (signedRpow p (x i + u * y i) * y i) u := fun u ↦ by
      have h := (hasDerivAt_abs_add_mul_rpow_at hp (x i) (y i) u).const_mul (1 / p)
      have hcoef : (1 / p) * (p * signedRpow p (x i + u * y i) * y i) =
          signedRpow p (x i + u * y i) * y i := by
        field_simp [hp_ne]
      exact hcoef ▸ h
    have hmvt : ∃ c : ℝ, |c| ≤ 1 ∧
        t⁻¹ * ((1 / p) * (|x i + t * y i| ^ p - |x i| ^ p)) =
          signedRpow p (x i + c * y i) * y i := by
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
          (fun u ↦ signedRpow p (x i + u * y i) * y i) ht_neg
          (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hφ_deriv u)
        refine ⟨c, ?_, ?_⟩
        · have hc_abs : |c| ≤ |t| := by
            rw [abs_of_neg ht_neg, abs_of_neg hc.2]
            linarith [hc.1]
          exact hc_abs.trans ht_ball
        · have hdiff : (φ 0 - φ t) / (0 - t) =
              t⁻¹ * ((1 / p) * (|x i + t * y i| ^ p - |x i| ^ p)) := by
            simp only [φ, zero_mul, add_zero, zero_sub]
            field_simp [ht]
            ring
          exact (hslope.trans hdiff).symm
      · exact absurd rfl ht
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
          (fun u ↦ signedRpow p (x i + u * y i) * y i) ht_pos
          (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hφ_deriv u)
        refine ⟨c, ?_, ?_⟩
        · have hc_abs : |c| ≤ |t| := by
            rw [abs_of_pos ht_pos, abs_of_pos hc.1]
            exact hc.2.le
          exact hc_abs.trans ht_ball
        · have hdiff : (φ t - φ 0) / (t - 0) =
              t⁻¹ * ((1 / p) * (|x i + t * y i| ^ p - |x i| ^ p)) := by
            simp only [φ, zero_mul, add_zero, sub_zero]
            field_simp [ht]
          exact (hslope.trans hdiff).symm
    obtain ⟨c, hc1, hcmvt⟩ := hmvt
    have hxc : |x i + c * y i| ≤ |x i| + |y i| := by
      calc |x i + c * y i| ≤ |x i| + |c * y i| := abs_add_le _ _
        _ = |x i| + |c| * |y i| := by rw [abs_mul]
        _ ≤ |x i| + 1 * |y i| := by gcongr
        _ = |x i| + |y i| := by rw [one_mul]
    have hd_abs : |d i t| ≤ ((|x i| + |y i|) ^ (p - 1) + |x i| ^ (p - 1)) * |y i| := by
      calc |d i t| = |(signedRpow p (x i + c * y i) - signedRpow p (x i)) * y i| := by
            simp only [d, hcmvt, sub_mul]
        _ = |signedRpow p (x i + c * y i) - signedRpow p (x i)| * |y i| := abs_mul _ _
        _ ≤ (|signedRpow p (x i + c * y i)| + |signedRpow p (x i)|) * |y i| := by
            gcongr
            exact abs_sub_le _ 0 _ |>.trans (by simp)
        _ = (|x i + c * y i| ^ (p - 1) + |x i| ^ (p - 1)) * |y i| := by
            rw [abs_signedRpow hp, abs_signedRpow hp]
        _ ≤ ((|x i| + |y i|) ^ (p - 1) + |x i| ^ (p - 1)) * |y i| := by
            gcongr
    have hM_ge : ((|x i| + |y i|) ^ (p - 1) + |x i| ^ (p - 1)) * |y i| ≤ M i := by
      have h1 : 1 * (((|x i| + |y i|) ^ (p - 1) + |x i| ^ (p - 1)) * |y i|) ≤
          p * (((|x i| + |y i|) ^ (p - 1) + |x i| ^ (p - 1)) * |y i|) :=
        mul_le_mul_of_nonneg_right hp.le (by positivity)
      simpa [M, one_mul, mul_assoc] using h1
    exact hd_abs.trans hM_ge
  rw [dist_zero_right, hslope_eq, ← hterm_sum.sum_add_tsum_compl (s := s)]
  have hterm_abs_sum : Summable (fun i : ↑(sᶜ : Set ι) ↦ ‖d i t‖) :=
    (hterm_sum.subtype _).abs.congr fun i ↦ (Real.norm_eq_abs _).symm
  have htail_norm : ‖∑' i : ↑(sᶜ : Set ι), d i t‖ < ε / 2 := by
    calc ‖∑' i : ↑(sᶜ : Set ι), d i t‖
        ≤ ∑' i : ↑(sᶜ : Set ι), ‖d i t‖ := norm_tsum_le_tsum_norm hterm_abs_sum
      _ ≤ ∑' i : ↑(sᶜ : Set ι), M i :=
          hterm_abs_sum.tsum_le_tsum (fun i ↦ by simpa [Real.norm_eq_abs] using hbound i)
            (hM_sum.subtype _)
      _ < ε / 2 := hs
  calc ‖∑ i ∈ s, d i t + ∑' i : ↑(sᶜ : Set ι), d i t‖
      ≤ ‖∑ i ∈ s, d i t‖ + ‖∑' i : ↑(sᶜ : Set ι), d i t‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add ht_fin htail_norm
    _ = ε := add_halves ε

/-- Fréchet differentiability of `x ↦ (1 / p) * ‖x‖ ^ p` on `ℓᵖ` for `1 < p < ∞`. -/
theorem hasFDerivAt_one_div_mul_lpNorm_rpow {ι : Type*} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (x : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    HasFDerivAt (fun z : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p) ↦ (1 / p) * ‖z‖ ^ p)
      (lpNormDeriv ι hp x) x :=
  hasFDerivAt_of_hasDerivAt_zero_of_continuous isOpen_univ (mem_univ x)
    (continuous_lpNormDeriv hp).continuousAt
    (fun y _ h ↦ hasDerivAt_one_div_mul_lpNorm_rpow_ray hp y h)

/-- Identification of the Fréchet derivative of `x ↦ (1 / p) * ‖x‖ ^ p` on `ℓᵖ`. -/
theorem fderiv_one_div_mul_lpNorm_rpow {ι : Type*} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (x : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    fderiv ℝ (fun z : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p) ↦ (1 / p) * ‖z‖ ^ p) x =
      lpNormDeriv ι hp x :=
  (hasFDerivAt_one_div_mul_lpNorm_rpow hp x).fderiv

/-- `x ↦ (1 / p) * ‖x‖ ^ p` is `C¹` on `lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)` for
`1 < p < ∞`. -/
theorem contDiff_one_div_mul_lpNorm_rpow {ι : Type*} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ContDiff ℝ 1 (fun x : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p) ↦ (1 / p) * ‖x‖ ^ p) :=
  (contDiff_one_of_hasDerivAt_zero_of_continuous (continuous_lpNormDeriv hp)
    (fun y h ↦ hasDerivAt_one_div_mul_lpNorm_rpow_ray hp y h)).1

end Papers.arxiv_2310_08119
