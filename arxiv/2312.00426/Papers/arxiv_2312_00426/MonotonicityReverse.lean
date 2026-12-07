module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426,
   https://arxiv.org/abs/2312.00426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_00426.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2312_00426.HypergeometricIdentities
import Papers.arxiv_2312_00426.IntegralRepresentations
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Non-Monotonicity of the Lommel Kernel Outside the Sharp Region (`arXiv:2312.00426`)

Sturm--Liouville / Picone oscillation arguments and boundary sign-change asymptotics proving that
for `-1 / 2 < μ` and `LommelAdmissible μ ν`, outside the sharp monotonicity region the derivative
`deriv (lommelKernel μ ν)` changes sign on `(0, 1)`, so `lommelKernel μ ν` is neither monotone nor
antitone on `(0, 1)`.

## Main declarations

* `Papers.arxiv_2312_00426.deriv_lommelKernel_eq_goursat`: derivative of `lommelKernel μ ν` on
  `(0, 1)` expressed via Goursat's quadratic transformation for `μ ≠ 1 / 2`.
* `Papers.arxiv_2312_00426.deriv_lommelKernel_half_eq_goursat`: derivative of
  `lommelKernel (1 / 2) ν` on `(0, 1)` expressed via Euler's and Goursat's transformations.
* `Papers.arxiv_2312_00426.exists_deriv_pos_and_neg_of_outside_sharp_region`: sign change of
  `deriv (lommelKernel μ ν)` on `(0, 1)` whenever `(μ, ν)` lies outside the sharp monotonic
  region.
* `Papers.arxiv_2312_00426.not_monotonic_lommelKernel_of_outside_sharp_region`: non-monotonicity
  of `lommelKernel μ ν` on `(0, 1)` outside the sharp monotonic region.

## Source correspondence

* `Lommel.tex:367-379`: converse direction (necessity of the
  sharp monotonicity conditions on `(μ, ν)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped Nat Real

namespace Papers.arxiv_2312_00426

/-! ### 1. Goursat Derivative Identities and Analytic ODE Positivity -/

/-- Derivative formula for `lommelKernel μ ν` on `(0, 1)` via Goursat's quadratic transformation
when `-1 / 2 < μ` and `μ ≠ 1 / 2`. -/
theorem deriv_lommelKernel_eq_goursat {μ : ℝ} (hμ : -1 / 2 < μ) (hμ_ne : μ ≠ 1 / 2) (ν : ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (lommelKernel μ ν) t =
      ((1 - 2 * μ) /
        (2 * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2))) *
        (t * ((1 + t) / 2) ^ (μ - 3 / 2) / (1 - t) ^ (3 / 2 - μ)) *
        ordinaryHypergeometric ((μ + |ν|) / 2) ((μ - |ν|) / 2) (μ - 1 / 2) (1 - t ^ 2) := by
  have hμ_reg : ∀ n : ℕ, μ - 1 / 2 + n ≠ 0 := fun n ↦ by
    rcases n with _ | k
    · simpa [sub_eq_zero] using hμ_ne
    · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; linarith
  have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rw [deriv_lommelKernel_eq hμ_reg ν ht']
  have hx : (1 - t) / 2 ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg := ordinaryHypergeometric_goursat_quadratic_mul μ ν hμ_reg hx
  have h4x : 4 * ((1 - t) / 2) * (1 - (1 - t) / 2) = 1 - t ^ 2 := by ring
  have h1_2x : 1 - 2 * ((1 - t) / 2) = t := by ring
  have h1_x : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
  rw [h4x, h1_2x, h1_x] at hg
  rw [hg]
  have habs :
      ordinaryHypergeometric ((μ + ν) / 2) ((μ - ν) / 2) (μ - 1 / 2) (1 - t ^ 2) =
        ordinaryHypergeometric ((μ + |ν|) / 2) ((μ - |ν|) / 2) (μ - 1 / 2) (1 - t ^ 2) := by
    rcases le_or_gt 0 ν with hν | hν
    · rw [abs_of_nonneg hν]
    · rw [abs_of_neg hν, ordinaryHypergeometric_symm]; congr 1; ring
  rw [habs]; ring

/-- Derivative formula for `lommelKernel (1 / 2) ν` on `(0, 1)` via Euler's and Goursat's
transformations. -/
theorem deriv_lommelKernel_half_eq_goursat (ν : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (lommelKernel (1 / 2) ν) t =
      ((ν ^ 2 - 1 / 4) /
        (2 * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) 1 ((1 : ℝ) / 2))) *
        t * ordinaryHypergeometric (5 / 4 + |ν| / 2) (5 / 4 - |ν| / 2) 2 (1 - t ^ 2) := by
  have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hd := (hasDerivAt_lommelKernel_eq_add_one (by norm_num : (-1 / 2 : ℝ) < 1 / 2) ν ht').deriv
  rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_zero, mul_one] at hd
  simp only [neg_zero, zero_mul, zero_sub] at hd
  have hx_lt : |(1 - t) / 2| < 1 := by rw [abs_of_pos (by linarith [ht.2])]; linarith [ht.1]
  have hc2 : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have heuler := Real.ordinaryHypergeometric_euler_transform (3 / 2 + ν) (3 / 2 - ν) hc2 hx_lt
  rw [show (2 : ℝ) - (3 / 2 + ν) - (3 / 2 - ν) = -1 by ring,
    show (2 : ℝ) - (3 / 2 + ν) = 1 / 2 - ν by ring,
    show (2 : ℝ) - (3 / 2 - ν) = 1 / 2 + ν by ring,
    show 1 - (1 - t) / 2 = (1 + t) / 2 by ring,
    ordinaryHypergeometric_symm (1 / 2 - ν) (1 / 2 + ν) 2 ((1 - t) / 2)] at heuler
  have hx : (1 - t) / 2 ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg := ordinaryHypergeometric_goursat_quadratic_mul (5 / 2) ν
    (fun n ↦ by positivity) hx
  rw [show (5 / 2 : ℝ) - 1 / 2 = 2 by norm_num, show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num,
    Real.rpow_one, show 4 * ((1 - t) / 2) * (1 - (1 - t) / 2) = 1 - t ^ 2 by ring,
    show 1 - 2 * ((1 - t) / 2) = t by ring, show 1 - (1 - t) / 2 = (1 + t) / 2 by ring,
    show (5 / 2 + ν) / 2 = 5 / 4 + ν / 2 by ring,
    show (5 / 2 - ν) / 2 = 5 / 4 - ν / 2 by ring] at hg
  have h1pt_pos : (0 : ℝ) < (1 + t) / 2 := by linarith [ht.1]
  have hrpow_cancel : ((1 + t) / 2) ^ (-1 : ℝ) * ((1 + t) / 2) = 1 := by
    rw [Real.rpow_neg_one]; exact inv_mul_cancel₀ h1pt_pos.ne'
  have heq_hg :
      ordinaryHypergeometric (3 / 2 + ν) (3 / 2 - ν) 2 ((1 - t) / 2) =
        t * ordinaryHypergeometric (5 / 4 + |ν| / 2) (5 / 4 - |ν| / 2) 2 (1 - t ^ 2) := by
    rw [heuler, hg]
    have habs :
        ordinaryHypergeometric (5 / 4 + ν / 2) (5 / 4 - ν / 2) 2 (1 - t ^ 2) =
          ordinaryHypergeometric (5 / 4 + |ν| / 2) (5 / 4 - |ν| / 2) 2 (1 - t ^ 2) := by
      rcases le_or_gt 0 ν with hν | hν
      · rw [abs_of_nonneg hν]
      · rw [abs_of_neg hν, ordinaryHypergeometric_symm]; congr 1 <;> ring
    rw [habs]
    linear_combination (t * ordinaryHypergeometric (5 / 4 + |ν| / 2)
      (5 / 4 - |ν| / 2) 2 (1 - t ^ 2)) * hrpow_cancel
  rw [hd, heq_hg]; ring

private lemma ordinaryHypergeometric_pos_of_nonneg {a b c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ordinaryHypergeometric a b c u) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < ordinaryHypergeometric a b c u := by
  let y : ℝ → ℝ := ordinaryHypergeometric a b c
  intro u₀ hu₀
  refine lt_of_le_of_ne (hnn u₀ hu₀) (Ne.symm ?_)
  intro hy0
  have han : AnalyticOnNhd ℝ y (Metric.ball 0 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c
  have hu₀_ball : u₀ ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hu₀.1]; exact hu₀.2
  have hmin : IsLocalMin y u₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hu₀] with u hu
    have : y u₀ = 0 := hy0
    linarith [show (0 : ℝ) ≤ y u from hnn u hu]
  have hy1 : deriv y u₀ = 0 := hmin.deriv_eq_zero
  have hy_all : ∀ n : ℕ, iteratedDeriv n y u₀ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | m
      · exact hy0
      · rw [Nat.zero_add, iteratedDeriv_one]; exact hy1
      · have hode_ev :
            (fun u : ℝ ↦ (u - u ^ 2) * deriv (deriv y) u + (c - (a + b + 1) * u) * deriv y u -
              a * b * y u) =ᶠ[𝓝 u₀] 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hu₀_ball] with u hu
          rw [Metric.mem_ball, dist_zero_right] at hu
          have hode := ordinaryHypergeometric_ode a b hc hu
          change u * (1 - u) * deriv (deriv y) u + (c - (a + b + 1) * u) * deriv y u -
            a * b * y u = 0 at hode
          simpa only [mul_sub, mul_one, sq, Pi.zero_apply] using hode
        have hiter0 :
            iteratedDeriv m (fun u : ℝ ↦ (u - u ^ 2) * deriv (deriv y) u +
              (c - (a + b + 1) * u) * deriv y u - a * b * y u) u₀ = 0 := by
          rw [hode_ev.iteratedDeriv_eq m]; simp
        have hy_cd : ContDiffAt ℝ m y u₀ := (han u₀ hu₀_ball).contDiffAt.of_le le_top
        have hy1_cd : ContDiffAt ℝ m (deriv y) u₀ :=
          (han.deriv u₀ hu₀_ball).contDiffAt.of_le le_top
        have hy2_cd : ContDiffAt ℝ m (deriv (deriv y)) u₀ :=
          (han.deriv.deriv u₀ hu₀_ball).contDiffAt.of_le le_top
        have hq_cd : ContDiffAt ℝ m (fun u : ℝ ↦ u - u ^ 2) u₀ :=
          (contDiffAt_id.sub (contDiffAt_id.pow 2)).of_le le_top
        have hl_cd : ContDiffAt ℝ m (fun u : ℝ ↦ c - (a + b + 1) * u) u₀ :=
          (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).of_le le_top
        rw [iteratedDeriv_fun_sub ((hq_cd.mul hy2_cd).add (hl_cd.mul hy1_cd))
            (contDiffAt_const.mul hy_cd),
          iteratedDeriv_fun_add (hq_cd.mul hy2_cd) (hl_cd.mul hy1_cd),
          iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hq_cd hy2_cd,
          iteratedDeriv_fun_mul hl_cd hy1_cd] at hiter0
        have hT1 :
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
                iteratedDeriv i (fun u : ℝ ↦ u - u ^ 2) u₀ *
                iteratedDeriv (m - i) (deriv (deriv y)) u₀ =
              (u₀ - u₀ ^ 2) * iteratedDeriv (m + 2) y u₀ := by
          have hterm : ∀ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * iteratedDeriv i (fun u : ℝ ↦ u - u ^ 2) u₀ *
                iteratedDeriv (m - i) (deriv (deriv y)) u₀ =
              if i = 0 then (u₀ - u₀ ^ 2) * iteratedDeriv (m + 2) y u₀ else 0 := by
            intro i hi
            rcases eq_or_ne i 0 with rfl | hi0
            · simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul,
                iteratedDeriv_zero, Nat.sub_zero]
              rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
            · have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [← iteratedDeriv_succ', ← iteratedDeriv_succ',
                ih (m - i + 2) (by omega), mul_zero]
              simp [hi0]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
        have hT2 :
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
                iteratedDeriv i (fun u : ℝ ↦ c - (a + b + 1) * u) u₀ *
                iteratedDeriv (m - i) (deriv y) u₀ = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [← iteratedDeriv_succ', ih (m - i + 1) (by omega), mul_zero]
        have hT3 : iteratedDeriv m y u₀ = 0 := ih m (by omega)
        rw [hT1, hT2, hT3, add_zero, mul_zero, sub_zero] at hiter0
        have hu_ne : u₀ - u₀ ^ 2 ≠ 0 := by
          have : 0 < u₀ * (1 - u₀) := mul_pos hu₀.1 (sub_pos.mpr hu₀.2)
          nlinarith
        exact (mul_eq_zero.mp hiter0).resolve_left hu_ne
  have hord_top : analyticOrderAt y u₀ = ⊤ := by
    cases h : analyticOrderAt y u₀ with
    | top => rfl
    | coe n =>
      exfalso
      have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt y u₀ :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han u₀ hu₀_ball)).mpr
          fun i _ ↦ hy_all i
      rw [h] at hle
      exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp hle)
  have hev_zero : y =ᶠ[𝓝 u₀] 0 := analyticOrderAt_eq_top.mp hord_top
  have hy_eq : Set.EqOn y 0 (Metric.ball 0 1) :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
      hu₀_ball hev_zero
  have hy_zero := hy_eq (Metric.mem_ball_self zero_lt_one)
  simp only [y, ordinaryHypergeometric_zero, Pi.zero_apply, one_ne_zero] at hy_zero

private lemma exists_pos_near_zero (a b c : ℝ) :
    ∃ u₁ ∈ Set.Ioo (0 : ℝ) 1, 0 < ordinaryHypergeometric a b c u₁ := by
  have hy_cont0 : ContinuousAt (ordinaryHypergeometric a b c : ℝ → ℝ) 0 :=
    ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c) 0
      (Metric.mem_ball_self zero_lt_one)).continuousAt
  have hev : ∀ᶠ u : ℝ in 𝓝 0, 0 < ordinaryHypergeometric a b c u :=
    (tendsto_order.1 hy_cont0.tendsto).1 0 (by rw [ordinaryHypergeometric_zero]; exact zero_lt_one)
  obtain ⟨u₁, hu1_pos, ⟨hu1_lo, hu1_hi⟩⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨u₁, ⟨hu1_lo, hu1_hi⟩, hu1_pos⟩

/-! ### 2. Sturm--Liouville / Picone Oscillation Inequalities on `(0, 1)` -/

private lemma sturm_liouville_hypergeometric {a b c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (habc : a + b + 1 = c + 3 / 2) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ ↦ s ^ c * (1 - s) ^ (3 / 2 : ℝ) * deriv (ordinaryHypergeometric a b c) s)
      (a * b * (u ^ (c - 1) * (1 - u) ^ (1 / 2 : ℝ) * ordinaryHypergeometric a b c u)) u := by
  let y : ℝ → ℝ := ordinaryHypergeometric a b c
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hu_ball : ‖u‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hu0]; exact hu.2
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  have hmem : u ∈ Metric.ball (0 : ℝ) 1 := by rw [Metric.mem_ball, dist_zero_right]; exact hu_ball
  have hyd : HasDerivAt (deriv y) (deriv (deriv y) u) u := by
    have hev : deriv y =ᶠ[𝓝 u]
        fun s ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) s := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with s hs
      rw [Metric.mem_ball, dist_zero_right] at hs
      exact deriv_ordinaryHypergeometric a b hc hs
    have h1 := ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hu_ball).const_mul
      (a * b / c)).congr_of_eventuallyEq hev
    rwa [← h1.deriv] at h1
  have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ c) (c * u ^ (c - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu0.ne') (p := c)
  have hp2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (3 / 2 : ℝ))
      (-(3 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ)) u := by
    have h := ((hasDerivAt_id u).const_sub (1 : ℝ)).rpow_const (Or.inl h1u.ne') (p := 3 / 2)
    refine h.congr_deriv ?_
    simp only [id_eq]; rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring
  have hpow_u : u ^ c = u * u ^ (c - 1) := by
    calc u ^ c = u ^ (1 + (c - 1)) := by ring_nf
      _ = u ^ (1 : ℝ) * u ^ (c - 1) := Real.rpow_add hu0 1 (c - 1)
      _ = u * u ^ (c - 1) := by rw [Real.rpow_one]
  have hpow_1u : (1 - u) ^ (3 / 2 : ℝ) = (1 - u) * (1 - u) ^ (1 / 2 : ℝ) := by
    calc (1 - u) ^ (3 / 2 : ℝ) = (1 - u) ^ (1 + (1 / 2 : ℝ)) := by ring_nf
      _ = (1 - u) ^ (1 : ℝ) * (1 - u) ^ (1 / 2 : ℝ) := Real.rpow_add h1u 1 (1 / 2)
      _ = (1 - u) * (1 - u) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
  have hode := ordinaryHypergeometric_ode a b hc hu_ball
  rw [habc] at hode
  refine ((hp1.mul hp2).mul hyd).congr_deriv ?_
  calc (c * u ^ (c - 1) * (1 - u) ^ (3 / 2 : ℝ) +
          u ^ c * (-(3 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ))) * deriv y u +
        u ^ c * (1 - u) ^ (3 / 2 : ℝ) * deriv (deriv y) u
      = u ^ (c - 1) * (1 - u) ^ (1 / 2 : ℝ) *
          (u * (1 - u) * deriv (deriv y) u + (c - (c + 3 / 2) * u) * deriv y u) := by
        rw [hpow_u, hpow_1u]; ring
    _ = _ := by
        have hode' : u * (1 - u) * deriv (deriv y) u + (c - (c + 3 / 2) * u) * deriv y u =
            a * b * y u := by linear_combination hode
        rw [hode']; ring

private lemma picone_interval_ineq {a b c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (habc : a + b + 1 = c + 3 / 2) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (hy_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < ordinaryHypergeometric a b c u)
    {w w' : ℝ → ℝ} (hw : ∀ u ∈ Set.Icc α β, HasDerivAt w (w' u) u)
    (hw'_cont : ContinuousOn w' (Set.Icc α β)) :
    let y : ℝ → ℝ := ordinaryHypergeometric a b c
    let p : ℝ → ℝ := fun u ↦ u ^ c * (1 - u) ^ (3 / 2 : ℝ)
    let q : ℝ → ℝ := fun u ↦ u ^ (c - 1) * (1 - u) ^ (1 / 2 : ℝ);
    -(a * b) * (∫ u in α..β, q u * w u ^ 2) ≤
      (∫ u in α..β, p u * w' u ^ 2) +
        (p α * w α ^ 2 * deriv y α / y α - p β * w β ^ 2 * deriv y β / y β) := by
  intro y p q
  let F : ℝ → ℝ := fun u ↦ p u * w u ^ 2 * deriv y u / y u
  have hp_pos : ∀ u ∈ Set.Icc α β, 0 < p u := fun u hu ↦
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hα hu.1) _)
      (Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt hu.2 hβ)) _)
  have hy_mem_Ioo : ∀ u ∈ Set.Icc α β, u ∈ Set.Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨lt_of_lt_of_le hα hu.1, lt_of_le_of_lt hu.2 hβ⟩
  have hF_deriv : ∀ u ∈ Set.Icc α β,
      HasDerivAt F (p u * w' u ^ 2 + a * b * (q u * w u ^ 2) -
        p u * (w' u - w u * deriv y u / y u) ^ 2) u := by
    intro u hu
    have hu_oo := hy_mem_Ioo u hu
    have hyu_pos : 0 < y u := hy_pos u hu_oo
    have hu_ball : ‖u‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hu_oo.1]; exact hu_oo.2
    have hpy' : HasDerivAt (fun s ↦ p s * deriv y s) (a * b * (q u * y u)) u :=
      sturm_liouville_hypergeometric hc habc hu_oo
    have hy_d : HasDerivAt y (deriv y u) u := by
      have h := hasDerivAt_ordinaryHypergeometric a b hc hu_ball
      rwa [← h.deriv] at h
    have hrat_d : HasDerivAt (fun s ↦ w s ^ 2 / y s)
        ((2 * w u * w' u * y u - w u ^ 2 * deriv y u) / y u ^ 2) u := by
      refine (((hasDerivAt_pow 2 (w u)).comp u (hw u hu)).fun_div hy_d hyu_pos.ne').congr_deriv ?_
      simp
    have hF_eq : F = fun s ↦ (p s * deriv y s) * (w s ^ 2 / y s) := by
      ext s; dsimp only [F]; ring
    rw [hF_eq]
    refine (hpy'.mul hrat_d).congr_deriv ?_
    field_simp [hyu_pos.ne']
    ring
  have hw_cont : ContinuousOn w (Set.Icc α β) := fun u hu ↦
    (hw u hu).continuousAt.continuousWithinAt
  have hp_cont : ContinuousOn p (Set.Icc α β) :=
    (ContinuousOn.rpow_const (s := Set.Icc α β) continuousOn_id fun u hu ↦
      Or.inl (lt_of_lt_of_le hα hu.1).ne').mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun u (hu : u ∈ Set.Icc α β) ↦
        Or.inl (sub_pos.mpr (lt_of_le_of_lt hu.2 hβ)).ne')
  have hq_cont : ContinuousOn q (Set.Icc α β) :=
    (ContinuousOn.rpow_const (s := Set.Icc α β) continuousOn_id fun u hu ↦
      Or.inl (lt_of_lt_of_le hα hu.1).ne').mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun u (hu : u ∈ Set.Icc α β) ↦
        Or.inl (sub_pos.mpr (lt_of_le_of_lt hu.2 hβ)).ne')
  have hy_cont : ContinuousOn y (Set.Icc α β) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c).continuousOn.mono fun u hu ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le hα hu.1)]
      exact lt_of_le_of_lt hu.2 hβ
  have hy'_cont : ContinuousOn (deriv y) (Set.Icc α β) := by
    have h1 : ContinuousOn
        (fun u ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) u) (Set.Icc α β) :=
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (a + 1) (b + 1) (c + 1)).continuousOn.mono
        fun u hu ↦ by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
            abs_of_pos (lt_of_lt_of_le hα hu.1)]
          exact lt_of_le_of_lt hu.2 hβ).const_mul _
    refine h1.congr fun u hu ↦ ?_
    have hu_ball : ‖u‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hα hu.1)]
      exact lt_of_le_of_lt hu.2 hβ
    dsimp only [y]; exact deriv_ordinaryHypergeometric a b hc hu_ball
  have hint_pw : IntervalIntegrable (fun u ↦ p u * w' u ^ 2) volume α β :=
    (hp_cont.mul (hw'_cont.pow 2)).intervalIntegrable_of_Icc hαβ
  have hint_qw : IntervalIntegrable (fun u ↦ q u * w u ^ 2) volume α β :=
    (hq_cont.mul (hw_cont.pow 2)).intervalIntegrable_of_Icc hαβ
  have hint_sq : IntervalIntegrable (fun u ↦ p u * (w' u - w u * deriv y u / y u) ^ 2)
      volume α β :=
    (hp_cont.mul ((hw'_cont.sub ((hw_cont.mul hy'_cont).div hy_cont fun u hu ↦
      (hy_pos u (hy_mem_Ioo u hu)).ne')).pow 2)).intervalIntegrable_of_Icc hαβ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hF_deriv u (by rwa [Set.uIcc_of_le hαβ] at hu))
    ((hint_pw.add (hint_qw.const_mul (a * b))).sub hint_sq)
  rw [intervalIntegral.integral_sub (hint_pw.add (hint_qw.const_mul (a * b))) hint_sq,
    intervalIntegral.integral_add hint_pw (hint_qw.const_mul (a * b)),
    intervalIntegral.integral_const_mul] at hftc
  have hsq_nn : 0 ≤ ∫ u in α..β, p u * (w' u - w u * deriv y u / y u) ^ 2 :=
    intervalIntegral.integral_nonneg hαβ fun u hu ↦ mul_nonneg (hp_pos u hu).le (sq_nonneg _)
  have hdiff : F β - F α ≤
      (∫ u in α..β, p u * w' u ^ 2) + a * b * ∫ u in α..β, q u * w u ^ 2 := by
    linarith
  dsimp only [F] at hdiff; linarith

private lemma tendsto_rpow_mul_deriv_div_self {a b c m : ℝ} (hm : 0 < m)
    (hc : ∀ n : ℕ, c + n ≠ 0) :
    Tendsto
      (fun δ : ℝ ↦ δ ^ m * (1 - δ) ^ (3 / 2 : ℝ) *
        deriv (ordinaryHypergeometric a b c) δ / ordinaryHypergeometric a b c δ)
      (𝓝[>] 0) (𝓝 0) := by
  let y : ℝ → ℝ := ordinaryHypergeometric a b c
  have hp0 : Tendsto (fun δ : ℝ ↦ δ ^ m * (1 - δ) ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ δ ^ m) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hm.ne'] using
        (Real.continuousAt_rpow_const 0 m (Or.inr hm.le)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ (1 - δ) ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      have hc2 : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ (3 / 2 : ℝ)) 0 :=
        (Real.continuousAt_rpow_const (1 - (0 : ℝ)) (3 / 2) (Or.inl (by norm_num))).comp
          (continuousAt_const.sub continuousAt_id)
      simpa using hc2.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1.mul h2
  have hy'0 : Tendsto (deriv y) (𝓝[>] 0) (𝓝 (a * b / c)) := by
    have hct : ContinuousAt (fun δ ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1)
        (c + 1) δ) 0 :=
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (a + 1) (b + 1) (c + 1) 0
        (Metric.mem_ball_self zero_lt_one)).continuousAt).const_mul _
    have hct' : Tendsto (fun δ ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1)
        (c + 1) δ) (𝓝[>] 0) (𝓝 (a * b / c)) := by
      simpa [ordinaryHypergeometric_zero] using hct.tendsto.mono_left nhdsWithin_le_nhds
    have hev : deriv y =ᶠ[𝓝[>] 0]
        fun δ ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) δ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      exact deriv_ordinaryHypergeometric a b hc
        (by rw [Real.norm_eq_abs, abs_of_pos hδ.1]; exact hδ.2)
    exact hct'.congr' (hev.mono fun _ h ↦ h.symm)
  have hy0' : Tendsto y (𝓝[>] 0) (𝓝 1) := by
    have hct := ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c) 0
      (Metric.mem_ball_self zero_lt_one)).continuousAt
    simpa [y, ordinaryHypergeometric_zero] using hct.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv :
      Tendsto (fun δ : ℝ ↦ δ ^ m * (1 - δ) ^ (3 / 2 : ℝ) * deriv y δ / y δ)
        (𝓝[>] 0) (𝓝 (0 * (a * b / c) / 1)) :=
    ((hp0.mul hy'0).div hy0' one_ne_zero).congr fun _ ↦ rfl
  simpa [y, zero_mul, zero_div] using hdiv

private lemma picone_cutoff_ineq {a b c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (habc : a + b + 1 = c + 3 / 2) (hlam_nn : 0 ≤ -(a * b)) {δ ε M : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (hδε : δ ≤ 1 - 2 * ε) (hε_lt : ε < 1 / 4)
    (hM : ∀ u ∈ Set.Icc (1 - 2 * ε) (1 - ε), u ^ c ≤ M) (hM_nn : 0 ≤ M)
    (hy_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < ordinaryHypergeometric a b c u)
    {w₀ w₀' : ℝ → ℝ} (hw₀ : ∀ u ∈ Set.Icc δ (1 - 2 * ε), HasDerivAt w₀ (w₀' u) u)
    (hw₀'_cont : ContinuousOn w₀' (Set.Icc δ (1 - 2 * ε))) (hw₀_bd : w₀ (1 - 2 * ε) ^ 2 ≤ 1) :
    let y : ℝ → ℝ := ordinaryHypergeometric a b c
    let p : ℝ → ℝ := fun u ↦ u ^ c * (1 - u) ^ (3 / 2 : ℝ)
    let q : ℝ → ℝ := fun u ↦ u ^ (c - 1) * (1 - u) ^ (1 / 2 : ℝ);
    -(a * b) * (∫ u in δ..(1 - 2 * ε), q u * w₀ u ^ 2) ≤
      (∫ u in δ..(1 - 2 * ε), p u * w₀' u ^ 2) +
        (2 ^ (3 / 2 : ℝ) * M * ε ^ (1 / 2 : ℝ)) +
        p δ * w₀ δ ^ 2 * deriv y δ / y δ := by
  intro y p q
  have h1 := picone_interval_ineq hc habc hδ hδε (by linarith) hy_pos hw₀ hw₀'_cont
  have h2 := picone_interval_ineq hc habc (by linarith : 0 < 1 - 2 * ε)
    (by linarith : 1 - 2 * ε ≤ 1 - ε) (by linarith : 1 - ε < 1) hy_pos
    (w := fun u ↦ w₀ (1 - 2 * ε) * ((1 - ε - u) / ε))
    (w' := fun _ ↦ -(w₀ (1 - 2 * ε) / ε))
    (fun u _ ↦ ((((hasDerivAt_id u).const_sub (1 - ε)).div_const ε).const_mul
      (w₀ (1 - 2 * ε))).congr_deriv (by ring))
    continuousOn_const
  dsimp only at h1 h2
  have h2_zero :
      p (1 - ε) * (w₀ (1 - 2 * ε) * ((1 - ε - (1 - ε)) / ε)) ^ 2 *
        deriv y (1 - ε) / y (1 - ε) = 0 := by simp
  have hmatch : w₀ (1 - 2 * ε) * ((1 - ε - (1 - 2 * ε)) / ε) = w₀ (1 - 2 * ε) := by
    field_simp [hε.ne']; ring
  rw [h2_zero, sub_zero, hmatch] at h2
  have h2_nn : 0 ≤ -(a * b) *
      ∫ u in (1 - 2 * ε)..(1 - ε), q u * (w₀ (1 - 2 * ε) * ((1 - ε - u) / ε)) ^ 2 := by
    refine mul_nonneg hlam_nn (intervalIntegral.integral_nonneg (by linarith) fun u hu ↦ ?_)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)
      (Real.rpow_nonneg (by linarith [hu.2]) _)) (sq_nonneg _)
  have hp_upper : ∫ u in (1 - 2 * ε)..(1 - ε), p u * (-(w₀ (1 - 2 * ε) / ε)) ^ 2 ≤
      2 ^ (3 / 2 : ℝ) * M * ε ^ (1 / 2 : ℝ) := by
    have hle : ∀ u ∈ Set.Icc (1 - 2 * ε) (1 - ε),
        p u * (-(w₀ (1 - 2 * ε) / ε)) ^ 2 ≤ M * (2 * ε) ^ (3 / 2 : ℝ) / ε ^ 2 := by
      intro u hu
      have h1uc : (1 - u) ^ (3 / 2 : ℝ) ≤ (2 * ε) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith [hu.2]) (by linarith [hu.1]) (by norm_num)
      have hp_le : p u ≤ M * (2 * ε) ^ (3 / 2 : ℝ) :=
        mul_le_mul (hM u hu) h1uc (Real.rpow_nonneg (by linarith [hu.2]) _) hM_nn
      have hsq : (-(w₀ (1 - 2 * ε) / ε)) ^ 2 ≤ (ε ^ 2)⁻¹ := by
        rw [neg_sq, div_pow, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) hw₀_bd
      calc p u * (-(w₀ (1 - 2 * ε) / ε)) ^ 2
          ≤ (M * (2 * ε) ^ (3 / 2 : ℝ)) * (ε ^ 2)⁻¹ :=
            mul_le_mul hp_le hsq (sq_nonneg _) (by positivity)
        _ = M * (2 * ε) ^ (3 / 2 : ℝ) / ε ^ 2 := by rw [← div_eq_mul_inv]
    have hint1 : IntervalIntegrable (fun u ↦ p u * (-(w₀ (1 - 2 * ε) / ε)) ^ 2)
        volume (1 - 2 * ε) (1 - ε) :=
      (((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
        Or.inl (by dsimp; rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.1])).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
          Or.inl (by dsimp; rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.2]))).mul
        continuousOn_const).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint1
      intervalIntegrable_const hle
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (1 - ε) - (1 - 2 * ε) = ε by ring] at hmono
    refine hmono.trans_eq ?_
    rw [Real.mul_rpow two_pos.le hε.le]
    have hε_pow : ε * (ε ^ (3 / 2 : ℝ) / ε ^ 2) = ε ^ (1 / 2 : ℝ) := by
      have h32 : ε ^ (3 / 2 : ℝ) = ε * ε ^ (1 / 2 : ℝ) := by
        calc ε ^ (3 / 2 : ℝ) = ε ^ (1 + (1 / 2 : ℝ)) := by ring_nf
          _ = ε ^ (1 : ℝ) * ε ^ (1 / 2 : ℝ) := Real.rpow_add hε 1 (1 / 2)
          _ = ε * ε ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      rw [h32]; field_simp [hε.ne']
    calc ε * (M * (2 ^ (3 / 2 : ℝ) * ε ^ (3 / 2 : ℝ)) / ε ^ 2)
        = 2 ^ (3 / 2 : ℝ) * M * (ε * (ε ^ (3 / 2 : ℝ) / ε ^ 2)) := by ring
      _ = 2 ^ (3 / 2 : ℝ) * M * ε ^ (1 / 2 : ℝ) := by rw [hε_pow]
  dsimp only [y, p, q] at h1 h2 h2_nn hp_upper ⊢
  linarith

private lemma integral_subinterval_le {f : ℝ → ℝ} {a a' b' b : ℝ} (ha : a ≤ a') (hab : a' ≤ b')
    (hb : b' ≤ b) (hf_int : IntervalIntegrable f volume a b)
    (hf_nn : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    ∫ x in a'..b', f x ≤ ∫ x in a..b, f x := by
  have h1 : IntervalIntegrable f volume a a' := hf_int.mono_set (by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (ha.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc_right (hab.trans hb))
  have h2 : IntervalIntegrable f volume a' b := hf_int.mono_set (by
    rw [Set.uIcc_of_le (hab.trans hb), Set.uIcc_of_le (ha.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc_left ha)
  have h3 : IntervalIntegrable f volume a' b' := h2.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hab.trans hb)]
    exact Set.Icc_subset_Icc_right hb)
  have h4 : IntervalIntegrable f volume b' b := h2.mono_set (by
    rw [Set.uIcc_of_le hb, Set.uIcc_of_le (hab.trans hb)]
    exact Set.Icc_subset_Icc_left hab)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hs2 := intervalIntegral.integral_add_adjacent_intervals h3 h4
  have hnn1 : 0 ≤ ∫ x in a..a', f x :=
    intervalIntegral.integral_nonneg ha fun x hx ↦ hf_nn x ⟨hx.1, hx.2.trans (hab.trans hb)⟩
  have hnn2 : 0 ≤ ∫ x in b'..b, f x :=
    intervalIntegral.integral_nonneg hb fun x hx ↦ hf_nn x ⟨(ha.trans hab).trans hx.1, hx.2⟩
  linarith

private lemma integral_subinterval_ge_sub {f : ℝ → ℝ} {a a' b' b : ℝ} (ha : a ≤ a')
    (hab : a' ≤ b') (hb : b' ≤ b) (hf_int : IntervalIntegrable f volume a b)
    (hf_le1 : ∀ x ∈ Set.Icc a b, f x ≤ 1) :
    (∫ x in a..b, f x) - ((a' - a) + (b - b')) ≤ ∫ x in a'..b', f x := by
  have h1 : IntervalIntegrable f volume a a' := hf_int.mono_set (by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (ha.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc_right (hab.trans hb))
  have h2 : IntervalIntegrable f volume a' b := hf_int.mono_set (by
    rw [Set.uIcc_of_le (hab.trans hb), Set.uIcc_of_le (ha.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc_left ha)
  have h3 : IntervalIntegrable f volume a' b' := h2.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hab.trans hb)]
    exact Set.Icc_subset_Icc_right hb)
  have h4 : IntervalIntegrable f volume b' b := h2.mono_set (by
    rw [Set.uIcc_of_le hb, Set.uIcc_of_le (hab.trans hb)]
    exact Set.Icc_subset_Icc_left hab)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hs2 := intervalIntegral.integral_add_adjacent_intervals h3 h4
  have hle1 : ∫ x in a..a', f x ≤ a' - a := by
    have h := intervalIntegral.integral_mono_on ha h1 intervalIntegrable_const
      fun x hx ↦ hf_le1 x ⟨hx.1, hx.2.trans (hab.trans hb)⟩
    simpa using h
  have hle2 : ∫ x in b'..b, f x ≤ b - b' := by
    have h := intervalIntegral.integral_mono_on hb h4 intervalIntegrable_const
      fun x hx ↦ hf_le1 x ⟨(ha.trans hab).trans hx.1, hx.2⟩
    simpa using h
  linarith

private lemma exists_pos_and_neg_of_sturm_liouville_pos_c {a b c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ n : ℕ, c + n ≠ 0) (habc : a + b + 1 = c + 3 / 2) (hab_neg : a * b < 0) :
    (∃ u₁ ∈ Set.Ioo (0 : ℝ) 1, 0 < ordinaryHypergeometric a b c u₁) ∧
      (∃ u₂ ∈ Set.Ioo (0 : ℝ) 1, ordinaryHypergeometric a b c u₂ < 0) := by
  refine ⟨exists_pos_near_zero a b c, ?_⟩
  by_contra hno
  push Not at hno
  have hy_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < ordinaryHypergeometric a b c u :=
    ordinaryHypergeometric_pos_of_nonneg hc hno
  let q : ℝ → ℝ := fun u ↦ u ^ (c - 1) * (1 - u) ^ (1 / 2 : ℝ)
  let I0 : ℝ := ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), q u
  have hq_cont : ContinuousOn q (Set.Icc (1 / 4 : ℝ) (1 / 2 : ℝ)) :=
    (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by dsimp; linarith [hu.1])).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
        Or.inl (by dsimp; linarith [hu.2]))
  have hI0_pos : 0 < I0 :=
    intervalIntegral.integral_pos (by norm_num) hq_cont
      (fun u hu ↦ (mul_pos (Real.rpow_pos_of_pos (by linarith [hu.1]) _)
        (Real.rpow_pos_of_pos (by linarith [hu.2]) _)).le)
      ⟨3 / 8, ⟨by norm_num, by norm_num⟩, mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (by norm_num) _)⟩
  let lam : ℝ := -(a * b)
  have hlam_pos : 0 < lam := neg_pos.mpr hab_neg
  let η : ℝ := lam * I0 / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨ε, hε_bd, ⟨hε_pos, hε_lt⟩⟩ := by
    have hlim : Tendsto (fun ε : ℝ ↦ 2 ^ (3 / 2 : ℝ) * 1 * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h :=
        ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul ((2 : ℝ) ^ (3 / 2 : ℝ) * 1)
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_assoc] using h
    exact (((tendsto_order.1 hlim).2 η hη_pos).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))).exists
  have hp_lim := tendsto_rpow_mul_deriv_div_self (a := a) (b := b) (c := c) hc_pos hc
  obtain ⟨δ, hδ_bd, ⟨hδ_pos, hδ_lt⟩⟩ :=
    (((tendsto_order.1 hp_lim).2 η hη_pos).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hineq := picone_cutoff_ineq hc habc hlam_pos.le hδ_pos hε_pos (by linarith) (by linarith)
    (M := 1) (fun u hu ↦ Real.rpow_le_one (by linarith [hu.1]) (by linarith [hu.2]) hc_pos.le)
    zero_le_one hy_pos (w₀ := fun _ ↦ 1) (w₀' := fun _ ↦ 0)
    (fun _ _ ↦ hasDerivAt_const _ _) continuousOn_const (by norm_num)
  have hI_lower : I0 ≤ ∫ u in δ..(1 - 2 * ε), q u * (1 : ℝ) ^ 2 := by
    simp only [one_pow, mul_one]
    have hq_int : IntervalIntegrable q volume δ (1 - 2 * ε) :=
      ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
        Or.inl (by dsimp; rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.1])).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
          Or.inl (by
            dsimp; rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.2]))).intervalIntegrable
    exact integral_subinterval_le hδ_lt.le (by norm_num) (by linarith) hq_int fun u hu ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _) (Real.rpow_nonneg (by linarith [hu.2]) _)
  have h0_rhs : ∫ u in δ..(1 - 2 * ε), (u ^ c * (1 - u) ^ (3 / 2 : ℝ)) * (0 : ℝ) ^ 2 = 0 := by simp
  dsimp only at hineq
  rw [h0_rhs, zero_add] at hineq
  have hLHS : 2 * η ≤ -(a * b) * ∫ u in δ..(1 - 2 * ε), (u ^ (c - 1) * (1 - u) ^ (1 / 2 : ℝ)) *
      (1 : ℝ) ^ 2 := by
    have hI_lower' :
        I0 ≤ ∫ u in δ..(1 - 2 * ε), (u ^ (c - 1) * (1 - u) ^ (1 / 2 : ℝ)) * (1 : ℝ) ^ 2 :=
      hI_lower
    have := mul_le_mul_of_nonneg_left hI_lower' hlam_pos.le
    dsimp only [lam, η] at this ⊢; linarith
  have hδ_bd' : (δ ^ c * (1 - δ) ^ (3 / 2 : ℝ)) * (1 : ℝ) ^ 2 *
      deriv (ordinaryHypergeometric a b c) δ / ordinaryHypergeometric a b c δ < η := by
    simpa only [one_pow, mul_one] using hδ_bd
  linarith

private lemma exists_pos_and_neg_of_sturm_liouville_neg_c {a b c : ℝ} (hc_lo : -1 < c)
    (hc_hi : c < 0) (habc : a + b + 1 = c + 3 / 2) (hlam_gap : 3 / 2 * (1 - c) < -(a * b)) :
    (∃ u₁ ∈ Set.Ioo (0 : ℝ) 1, 0 < ordinaryHypergeometric a b c u₁) ∧
      (∃ u₂ ∈ Set.Ioo (0 : ℝ) 1, ordinaryHypergeometric a b c u₂ < 0) := by
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by
    rcases n with _ | k
    · rw [Nat.cast_zero, add_zero]; exact hc_hi.ne
    · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith
  refine ⟨exists_pos_near_zero a b c, ?_⟩
  by_contra hno
  push Not at hno
  have hy_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < ordinaryHypergeometric a b c u :=
    ordinaryHypergeometric_pos_of_nonneg hc hno
  let f1 : ℝ → ℝ := fun u ↦ u ^ (-c) * (1 - u) ^ (3 / 2 : ℝ)
  let f2 : ℝ → ℝ := fun u ↦ u ^ (1 - c) * (1 - u) ^ (1 / 2 : ℝ)
  let I1 : ℝ := ∫ u in (0 : ℝ)..1, f1 u
  let I2 : ℝ := ∫ u in (0 : ℝ)..1, f2 u
  have hf1_cont : ContinuousOn f1 (Set.Icc (0 : ℝ) 1) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith)).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hf2_cont : ContinuousOn f2 (Set.Icc (0 : ℝ) 1) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith)).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hI2_pos : 0 < I2 :=
    intervalIntegral.integral_pos zero_lt_one hf2_cont
      (fun u hu ↦ mul_nonneg (Real.rpow_nonneg hu.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (by norm_num) _)⟩
  have hibp : (1 - c) * I1 = 3 / 2 * I2 := by
    let G : ℝ → ℝ := fun u ↦ u ^ (1 - c) * (1 - u) ^ (3 / 2 : ℝ)
    have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) :=
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith)).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num))
    have hG_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G ((1 - c) * f1 u - 3 / 2 * f2 u) u := by
      intro u hu
      have hd1 := Real.hasDerivAt_rpow_const (Or.inl hu.1.ne') (p := 1 - c)
      have hd2 := ((hasDerivAt_id u).const_sub (1 : ℝ)).rpow_const (Or.inl (sub_pos.mpr hu.2).ne')
        (p := 3 / 2)
      refine (hd1.mul hd2).congr_deriv ?_
      simp only [id_eq]
      rw [show (1 - c) - 1 = -c by ring, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      dsimp only [f1, f2]; ring
    have ha_tend : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
      exact (hG_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
        (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
    have hb_tend : Tendsto G (𝓝[<] 1) (𝓝 (G 1)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
      exact (hG_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
        (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hG_deriv
      ((hf1_cont.intervalIntegrable_of_Icc zero_le_one).const_mul (1 - c) |>.sub
        ((hf2_cont.intervalIntegrable_of_Icc zero_le_one).const_mul (3 / 2))) ha_tend hb_tend
    have hG0 : G 0 = 0 := by simp [G, Real.zero_rpow (by linarith : 1 - c ≠ 0)]
    have hG1 : G 1 = 0 := by simp [G, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    rw [hG0, hG1, sub_zero, intervalIntegral.integral_sub
        ((hf1_cont.intervalIntegrable_of_Icc zero_le_one).const_mul (1 - c))
        ((hf2_cont.intervalIntegrable_of_Icc zero_le_one).const_mul (3 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    linarith
  let lam : ℝ := -(a * b)
  have hlam_pos : 0 < lam := by linarith
  have hgap : (1 - c) ^ 2 * I1 < lam * I2 := by
    have h1 : (1 - c) ^ 2 * I1 = (3 / 2 * (1 - c)) * I2 := by
      calc (1 - c) ^ 2 * I1 = (1 - c) * ((1 - c) * I1) := by ring
        _ = (1 - c) * (3 / 2 * I2) := by rw [hibp]
        _ = (3 / 2 * (1 - c)) * I2 := by ring
    rw [h1]; exact mul_lt_mul_of_pos_right hlam_gap hI2_pos
  let η : ℝ := (lam * I2 - (1 - c) ^ 2 * I1) / 4
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  obtain ⟨ε, ⟨hε_bd1, hε_bd2⟩, ⟨hε_pos, hε_lt⟩⟩ := by
    have hlim : Tendsto (fun ε : ℝ ↦ 2 ^ (3 / 2 : ℝ) * 2 ^ (-c) * ε ^ (1 / 2 : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      have h :=
        ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul ((2 : ℝ) ^ (3 / 2 : ℝ) * 2 ^ (-c))
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_assoc] using h
    have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * lam * ε < η := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos hη_pos (by positivity : 0 < 2 * lam))] with ε hε
      exact (lt_div_iff₀' (by positivity)).mp hε.2
    exact ((((tendsto_order.1 hlim).2 η hη_pos).and hev2).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))).exists
  have hp_lim_raw := tendsto_rpow_mul_deriv_div_self (a := a) (b := b) (c := c) (m := 2 - c)
    (by linarith) hc
  let w0 : ℝ → ℝ := fun u ↦ u ^ (1 - c)
  let w0' : ℝ → ℝ := fun u ↦ (1 - c) * u ^ (-c)
  have hp_lim : Tendsto (fun δ : ℝ ↦ (δ ^ c * (1 - δ) ^ (3 / 2 : ℝ)) * w0 δ ^ 2 *
      deriv (ordinaryHypergeometric a b c) δ / ordinaryHypergeometric a b c δ) (𝓝[>] 0) (𝓝 0) := by
    refine hp_lim_raw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    dsimp only [w0]
    rw [← Real.rpow_natCast (δ ^ (1 - c)) 2, ← Real.rpow_mul hδ.le]
    have hpow : δ ^ c * δ ^ ((1 - c) * ((2 : ℕ) : ℝ)) = δ ^ (2 - c) := by
      rw [← Real.rpow_add hδ]; congr 1; push_cast; ring
    have hleft : (δ ^ c * (1 - δ) ^ (3 / 2 : ℝ)) * δ ^ ((1 - c) * ((2 : ℕ) : ℝ)) =
        δ ^ (2 - c) * (1 - δ) ^ (3 / 2 : ℝ) := by
      linear_combination (1 - δ) ^ (3 / 2 : ℝ) * hpow
    rw [hleft]
  have hδ_lt_min : 0 < min (1 / 4 : ℝ) (η / lam) := lt_min (by norm_num) (div_pos hη_pos hlam_pos)
  obtain ⟨δ, hδ_bd, ⟨hδ_pos, hδ_lt⟩⟩ :=
    (((tendsto_order.1 hp_lim).2 η hη_pos).and (Ioo_mem_nhdsGT hδ_lt_min)).exists
  have hδ14 : δ < 1 / 4 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_lam : lam * δ < η := (lt_div_iff₀' hlam_pos).mp (lt_of_lt_of_le hδ_lt (min_le_right _ _))
  have hineq := picone_cutoff_ineq hc habc hlam_pos.le hδ_pos hε_pos (by linarith) (by linarith)
    (M := 2 ^ (-c)) (fun u hu ↦ by
      have heq : (2 : ℝ) ^ (-c) = (1 / 2 : ℝ) ^ c := by
        rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
      rw [heq]; exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.1]) hc_hi.le)
    (by positivity) hy_pos (w₀ := w0) (w₀' := w0')
    (fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hδ_pos hu.1).ne')
      (p := 1 - c)).congr_deriv (by rw [show (1 - c) - 1 = -c by ring]))
    ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
      Or.inl (by dsimp; exact (lt_of_lt_of_le hδ_pos hu.1).ne')).const_mul _)
    (by
      have h1 : w0 (1 - 2 * ε) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
      have h2 : 0 ≤ w0 (1 - 2 * ε) := Real.rpow_nonneg (by linarith) _
      nlinarith)
  have h1_main : ∫ u in δ..(1 - 2 * ε), (u ^ (c - 1) * (1 - u) ^ (1 / 2 : ℝ)) * w0 u ^ 2 =
      ∫ u in δ..(1 - 2 * ε), f2 u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
    dsimp only [w0, f2]
    rw [← Real.rpow_natCast (u ^ (1 - c)) 2, ← Real.rpow_mul hu_pos.le]
    have hpow : u ^ (c - 1) * u ^ ((1 - c) * ((2 : ℕ) : ℝ)) = u ^ (1 - c) := by
      rw [← Real.rpow_add hu_pos]; congr 1; push_cast; ring
    linear_combination (1 - u) ^ (1 / 2 : ℝ) * hpow
  have h1_rhs_main : ∫ u in δ..(1 - 2 * ε), (u ^ c * (1 - u) ^ (3 / 2 : ℝ)) * w0' u ^ 2 =
      (1 - c) ^ 2 * ∫ u in δ..(1 - 2 * ε), f1 u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
    dsimp only [w0', f1]
    rw [mul_pow, ← Real.rpow_natCast (u ^ (-c)) 2, ← Real.rpow_mul hu_pos.le]
    have hpow : u ^ c * u ^ (-c * ((2 : ℕ) : ℝ)) = u ^ (-c) := by
      rw [← Real.rpow_add hu_pos]; congr 1; push_cast; ring
    linear_combination (1 - c) ^ 2 * (1 - u) ^ (3 / 2 : ℝ) * hpow
  have hI1_le : ∫ u in δ..(1 - 2 * ε), f1 u ≤ I1 :=
    integral_subinterval_le hδ_pos.le (by linarith) (by linarith)
      (hf1_cont.intervalIntegrable_of_Icc zero_le_one) fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
  have hI2_lower : I2 - (δ + 2 * ε) ≤ ∫ u in δ..(1 - 2 * ε), f2 u := by
    have hsub := integral_subinterval_ge_sub hδ_pos.le (by linarith : δ ≤ 1 - 2 * ε) (by linarith)
      (hf2_cont.intervalIntegrable_of_Icc zero_le_one) fun u hu ↦
      (mul_le_mul (Real.rpow_le_one hu.1 hu.2 (by linarith))
        (Real.rpow_le_one (sub_nonneg.mpr hu.2) (by linarith [hu.1]) (by norm_num))
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _) zero_le_one).trans_eq (mul_one 1)
    dsimp only [I2]; linarith
  dsimp only at hineq
  rw [h1_main, h1_rhs_main] at hineq
  have h1 : (1 - c) ^ 2 * ∫ u in δ..(1 - 2 * ε), f1 u ≤ (1 - c) ^ 2 * I1 :=
    mul_le_mul_of_nonneg_left hI1_le (sq_nonneg _)
  have h2 : lam * (I2 - (δ + 2 * ε)) ≤ -(a * b) * ∫ u in δ..(1 - 2 * ε), f2 u :=
    mul_le_mul_of_nonneg_left hI2_lower hlam_pos.le
  dsimp only [η] at hδ_bd hδ_lam hε_bd1 hε_bd2 ⊢
  linarith

/-! ### 3. Sign Change via Boundary Asymptotics as `u → 1⁻` -/

private lemma exists_pos_and_neg_of_tendsto_one_sub_sqrt_neg {μ ν : ℝ} (hμ_lo : -1 / 2 < μ)
    (hμ_hi : μ < 1 / 2)
    (hband : |ν| < |μ| ∨ (μ + 2 < |ν| ∧ |ν| < μ + 4)) :
    (∃ u₁ ∈ Set.Ioo (0 : ℝ) 1,
      0 < ordinaryHypergeometric ((μ + |ν|) / 2) ((μ - |ν|) / 2) (μ - 1 / 2) u₁) ∧
      (∃ u₂ ∈ Set.Ioo (0 : ℝ) 1,
        ordinaryHypergeometric ((μ + |ν|) / 2) ((μ - |ν|) / 2) (μ - 1 / 2) u₂ < 0) := by
  set a : ℝ := (μ + |ν|) / 2
  set b : ℝ := (μ - |ν|) / 2
  set c : ℝ := μ - 1 / 2
  let y : ℝ → ℝ := ordinaryHypergeometric a b c
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by
    rcases n with _ | k
    · exact ne_of_lt (by dsimp [c]; linarith)
    · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; dsimp [c]; push_cast; linarith
  have hcab : c - a - b = -(1 / 2 : ℝ) := by dsimp [a, b, c]; ring
  have hcab' : 0 < c - (c - a) - (c - b) := by dsimp [a, b, c]; linarith
  have hlim_euler :
      Tendsto (fun u : ℝ ↦ (1 - u) ^ (1 / 2 : ℝ) * y u) (𝓝[<] 1)
        (𝓝 (Real.Gamma c * Real.Gamma (1 / 2) / (Real.Gamma a * Real.Gamma b))) := by
    have hlim := Real.tendsto_ordinaryHypergeometric_one_left (a := c - a) (b := c - b) (c := c)
      hc hcab'
    rw [show c - (c - a) - (c - b) = 1 / 2 by dsimp [a, b, c]; ring,
      show c - (c - a) = a by ring, show c - (c - b) = b by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    have he := Real.ordinaryHypergeometric_euler_transform a b hc
      (by rw [abs_of_pos hu.1]; exact hu.2)
    rw [hcab] at he
    have hrp : (1 - u) ^ (1 / 2 : ℝ) * (1 - u) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add (sub_pos.mpr hu.2), add_neg_cancel, Real.rpow_zero]
    change ordinaryHypergeometric (c - a) (c - b) c u = (1 - u) ^ (1 / 2 : ℝ) * y u
    rw [show y u = (1 - u) ^ (-(1 / 2 : ℝ)) * ordinaryHypergeometric (c - a) (c - b) c u from he]
    linear_combination ordinaryHypergeometric (c - a) (c - b) c u * hrp.symm
  have hGc_neg : Real.Gamma c < 0 := by
    have hG1 : 0 < Real.Gamma (c + 1) := Real.Gamma_pos_of_pos (by dsimp [c]; linarith)
    have hrec : Real.Gamma (c + 1) = c * Real.Gamma c := Real.Gamma_add_one (by dsimp [c]; linarith)
    have hc_neg : c < 0 := by dsimp [c]; linarith
    have hmul : 0 < (-c) * (-Real.Gamma c) := by linarith
    linarith [pos_of_mul_pos_right hmul (by linarith)]
  have hGab_pos : 0 < Real.Gamma a * Real.Gamma b := by
    rcases hband with hlt | ⟨hlo, hhi⟩
    · rcases le_or_gt 0 μ with hμ0 | hμ0
      · have hlt' : |ν| < μ := by simpa [abs_of_nonneg hμ0] using hlt
        exact mul_pos (Real.Gamma_pos_of_pos (by dsimp [a]; linarith [abs_nonneg ν]))
          (Real.Gamma_pos_of_pos (by dsimp [b]; linarith))
      · have hlt' : |ν| < -μ := by simpa [abs_of_neg hμ0] using hlt
        have ha_lo : -1 < a := by dsimp [a]; linarith [abs_nonneg ν]
        have ha_hi : a < 0 := by dsimp [a]; linarith
        have hb_lo : -1 < b := by dsimp [b]; linarith
        have hb_hi : b < 0 := by dsimp [b]; linarith [abs_nonneg ν]
        have hGa : Real.Gamma a < 0 := by
          have h1 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
          have h2 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha_hi.ne
          nlinarith
        have hGb : Real.Gamma b < 0 := by
          have h1 : 0 < Real.Gamma (b + 1) := Real.Gamma_pos_of_pos (by linarith)
          have h2 : Real.Gamma (b + 1) = b * Real.Gamma b := Real.Gamma_add_one hb_hi.ne
          nlinarith
        exact mul_pos_of_neg_of_neg hGa hGb
    · have ha_pos : 0 < a := by dsimp [a]; linarith
      have hb_lo : -2 < b := by dsimp [b]; linarith
      have hb_hi : b < -1 := by dsimp [b]; linarith
      have hGb_pos : 0 < Real.Gamma b := by
        have hb2 : 0 < Real.Gamma (b + 2) := Real.Gamma_pos_of_pos (by linarith)
        have hrec1 : Real.Gamma (b + 2) = (b + 1) * Real.Gamma (b + 1) := by
          rw [show b + 2 = (b + 1) + 1 by ring]; exact Real.Gamma_add_one (by linarith)
        have hrec0 : Real.Gamma (b + 1) = b * Real.Gamma b := Real.Gamma_add_one (by linarith)
        rw [hrec1, hrec0] at hb2
        have hmul : 0 < (b * (b + 1)) * Real.Gamma b := by linarith
        exact pos_of_mul_pos_right hmul (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le
      exact mul_pos (Real.Gamma_pos_of_pos ha_pos) hGb_pos
  have hL_neg : Real.Gamma c * Real.Gamma (1 / 2) / (Real.Gamma a * Real.Gamma b) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hGc_neg (Real.Gamma_pos_of_pos (by norm_num)))
      hGab_pos
  obtain ⟨u₂, hu2_neg, ⟨hu2_lo, hu2_hi⟩⟩ :=
    (((tendsto_order.1 hlim_euler).2 0 hL_neg).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hy2_neg : y u₂ < 0 :=
    have hpos : 0 < (1 - u₂) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hu2_hi) _
    by nlinarith
  exact ⟨exists_pos_near_zero a b c, u₂, ⟨hu2_lo, hu2_hi⟩, hy2_neg⟩

/-! ### 4. Sign Change of `deriv (lommelKernel μ ν)` and Non-Monotonicity -/

private lemma exists_deriv_pos_and_neg_from_goursat {μ ν : ℝ} (hμ : -1 / 2 < μ)
    (hadm : LommelAdmissible μ ν) (hμ_ne : μ ≠ 1 / 2)
    (h1 : ∃ u₁ ∈ Set.Ioo (0 : ℝ) 1,
      0 < ordinaryHypergeometric ((μ + |ν|) / 2) ((μ - |ν|) / 2) (μ - 1 / 2) u₁)
    (h2 : ∃ u₂ ∈ Set.Ioo (0 : ℝ) 1,
      ordinaryHypergeometric ((μ + |ν|) / 2) ((μ - |ν|) / 2) (μ - 1 / 2) u₂ < 0) :
    (∃ t₁ ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (lommelKernel μ ν) t₁) ∧
      (∃ t₂ ∈ Set.Ioo (0 : ℝ) 1, deriv (lommelKernel μ ν) t₂ < 0) := by
  set D : ℝ := ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2)
  have hD_ne : D ≠ 0 := (ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible hμ ν).mpr hadm
  set C : ℝ := (1 - 2 * μ) / (2 * D)
  have hμ2 : 1 - 2 * μ ≠ 0 := fun h ↦ hμ_ne (by linarith)
  have hC_ne : C ≠ 0 := div_ne_zero hμ2 (mul_ne_zero two_ne_zero hD_ne)
  have hfactor : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      0 < t * ((1 + t) / 2) ^ (μ - 3 / 2) / (1 - t) ^ (3 / 2 - μ) := fun {t} ht ↦
    div_pos (mul_pos ht.1 (Real.rpow_pos_of_pos (by linarith [ht.1]) _))
      (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
  have hpick : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, 1 - t ^ 2 = u := fun {u} hu ↦
    ⟨Real.sqrt (1 - u), ⟨Real.sqrt_pos.mpr (sub_pos.mpr hu.2),
      by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith [hu.1]⟩,
      by rw [Real.sq_sqrt (sub_pos.mpr hu.2).le]; ring⟩
  obtain ⟨u₁, hu₁_mem, hu₁_pos⟩ := h1
  obtain ⟨u₂, hu₂_mem, hu₂_neg⟩ := h2
  obtain ⟨t₁, ht₁_mem, ht₁_sq⟩ := hpick hu₁_mem
  obtain ⟨t₂, ht₂_mem, ht₂_sq⟩ := hpick hu₂_mem
  have hd1 := deriv_lommelKernel_eq_goursat hμ hμ_ne ν ht₁_mem
  have hd2 := deriv_lommelKernel_eq_goursat hμ hμ_ne ν ht₂_mem
  rw [ht₁_sq] at hd1; rw [ht₂_sq] at hd2
  rcases lt_or_gt_of_ne hC_ne with hC_neg | hC_pos
  · refine ⟨⟨t₂, ht₂_mem, ?_⟩, ⟨t₁, ht₁_mem, ?_⟩⟩
    · rw [hd2]; exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hC_neg (hfactor ht₂_mem)) hu₂_neg
    · rw [hd1]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hC_neg (hfactor ht₁_mem)) hu₁_pos
  · refine ⟨⟨t₁, ht₁_mem, ?_⟩, ⟨t₂, ht₂_mem, ?_⟩⟩
    · rw [hd1]; exact mul_pos (mul_pos hC_pos (hfactor ht₁_mem)) hu₁_pos
    · rw [hd2]; exact mul_neg_of_pos_of_neg (mul_pos hC_pos (hfactor ht₂_mem)) hu₂_neg

/-- Whenever `-1 / 2 < μ`, `LommelAdmissible μ ν`, and `(μ, ν)` lies outside the sharp
monotonicity region, `deriv (lommelKernel μ ν)` takes both strictly positive and strictly
negative values on `(0, 1)`. -/
theorem exists_deriv_pos_and_neg_of_outside_sharp_region {μ ν : ℝ} (hμ : -1 / 2 < μ)
    (hadm : LommelAdmissible μ ν)
    (hout : ¬ ((1 / 2 < μ ∧ |ν| ≤ μ) ∨ (μ = 1 / 2 ∧ |ν| ≤ 5 / 2) ∨
      (μ < 1 / 2 ∧ |μ| ≤ |ν| ∧ |ν| ≤ μ + 2))) :
    (∃ t₁ ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (lommelKernel μ ν) t₁) ∧
      (∃ t₂ ∈ Set.Ioo (0 : ℝ) 1, deriv (lommelKernel μ ν) t₂ < 0) := by
  rcases lt_trichotomy μ (1 / 2) with hμ_lt | rfl | hμ_gt
  · have hcase : |ν| < |μ| ∨ μ + 2 < |ν| := by
      by_contra hcon; push Not at hcon; exact hout (Or.inr (Or.inr ⟨hμ_lt, hcon.1, hcon.2⟩))
    rcases hcase with hlt | hgt
    · have h := exists_pos_and_neg_of_tendsto_one_sub_sqrt_neg hμ hμ_lt (Or.inl hlt)
      exact exists_deriv_pos_and_neg_from_goursat hμ hadm hμ_lt.ne h.1 h.2
    · by_cases h4 : |ν| < μ + 4
      · have h := exists_pos_and_neg_of_tendsto_one_sub_sqrt_neg hμ hμ_lt (Or.inr ⟨hgt, h4⟩)
        exact exists_deriv_pos_and_neg_from_goursat hμ hadm hμ_lt.ne h.1 h.2
      · have hge4 : μ + 4 ≤ |ν| := not_lt.mp h4
        have hgap : 3 / 2 * (1 - (μ - 1 / 2)) < -((μ + |ν|) / 2 * ((μ - |ν|) / 2)) := by
          have hsq : (μ + 4) ^ 2 ≤ ν ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (by linarith) hge4 2
          nlinarith
        have hsl := exists_pos_and_neg_of_sturm_liouville_neg_c (a := (μ + |ν|) / 2)
          (b := (μ - |ν|) / 2) (c := μ - 1 / 2) (by linarith) (by linarith) (by ring) hgap
        exact exists_deriv_pos_and_neg_from_goursat hμ hadm hμ_lt.ne hsl.1 hsl.2
  · have hν_gt : 5 / 2 < |ν| := by
      by_contra hcon; exact hout (Or.inr (Or.inl ⟨rfl, not_lt.mp hcon⟩))
    have hD_ne : ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) 1 ((1 : ℝ) / 2) ≠ 0 := by
      have hadm' := (ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible hμ ν).mpr hadm
      rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hadm'
    have hsq : (5 / 2 : ℝ) ^ 2 < ν ^ 2 := by
      simpa [sq_abs] using pow_lt_pow_left₀ hν_gt (by norm_num) two_ne_zero
    have hC_ne : (ν ^ 2 - 1 / 4) /
        (2 * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) 1 ((1 : ℝ) / 2)) ≠ 0 :=
      div_ne_zero (by linarith) (mul_ne_zero two_ne_zero hD_ne)
    obtain ⟨⟨u₁, hu₁_mem, hu₁_pos⟩, ⟨u₂, hu₂_mem, hu₂_neg⟩⟩ :=
      exists_pos_and_neg_of_sturm_liouville_pos_c (a := 5 / 4 + |ν| / 2) (b := 5 / 4 - |ν| / 2)
        (c := 2) two_pos (fun n ↦ by positivity) (by ring) (by nlinarith)
    have hpick : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, 1 - t ^ 2 = u := fun {u} hu ↦
      ⟨Real.sqrt (1 - u), ⟨Real.sqrt_pos.mpr (sub_pos.mpr hu.2),
        by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith [hu.1]⟩,
        by rw [Real.sq_sqrt (sub_pos.mpr hu.2).le]; ring⟩
    obtain ⟨t₁, ht₁_mem, ht₁_sq⟩ := hpick hu₁_mem
    obtain ⟨t₂, ht₂_mem, ht₂_sq⟩ := hpick hu₂_mem
    have hd1 := deriv_lommelKernel_half_eq_goursat ν ht₁_mem
    have hd2 := deriv_lommelKernel_half_eq_goursat ν ht₂_mem
    rw [ht₁_sq] at hd1; rw [ht₂_sq] at hd2
    rcases lt_or_gt_of_ne hC_ne with hC_neg | hC_pos
    · refine ⟨⟨t₂, ht₂_mem, ?_⟩, ⟨t₁, ht₁_mem, ?_⟩⟩
      · rw [hd2]; exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hC_neg ht₂_mem.1) hu₂_neg
      · rw [hd1]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hC_neg ht₁_mem.1) hu₁_pos
    · refine ⟨⟨t₁, ht₁_mem, ?_⟩, ⟨t₂, ht₂_mem, ?_⟩⟩
      · rw [hd1]; exact mul_pos (mul_pos hC_pos ht₁_mem.1) hu₁_pos
      · rw [hd2]; exact mul_neg_of_pos_of_neg (mul_pos hC_pos ht₂_mem.1) hu₂_neg
  · have hν_gt : μ < |ν| := by
      by_contra hcon; exact hout (Or.inl ⟨hμ_gt, not_lt.mp hcon⟩)
    have hc : ∀ n : ℕ, (μ - 1 / 2) + n ≠ 0 := fun n ↦ by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hab_neg : ((μ + |ν|) / 2) * ((μ - |ν|) / 2) < 0 := by
      have h1 : 0 < μ + |ν| := by linarith [abs_nonneg ν]
      have h2 : μ - |ν| < 0 := by linarith
      nlinarith
    have hsl := exists_pos_and_neg_of_sturm_liouville_pos_c (a := (μ + |ν|) / 2)
      (b := (μ - |ν|) / 2) (c := μ - 1 / 2) (by linarith) hc (by ring) hab_neg
    exact exists_deriv_pos_and_neg_from_goursat hμ hadm hμ_gt.ne' hsl.1 hsl.2

private lemma not_monotoneOn_of_deriv_neg {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hf_diff : DifferentiableAt ℝ f t) (hd_neg : deriv f t < 0) :
    ¬ MonotoneOn f (Set.Ioo 0 1) := by
  intro hmono
  have hslope : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ * (f s - f t)) (𝓝[≠] t) (𝓝 (deriv f t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt).congr
      fun s ↦ by simp [slope_def_field, div_eq_inv_mul]
  have hev : ∀ᶠ s : ℝ in 𝓝[>] t, (s - t)⁻¹ * (f s - f t) < 0 :=
    (tendsto_order.1 (hslope.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx))).2 0 hd_neg
  obtain ⟨s, hs_neg, ⟨hs_gt, hs_lt⟩⟩ := (hev.and (Ioo_mem_nhdsGT ht.2)).exists
  have hle : f t ≤ f s := hmono ht ⟨ht.1.trans hs_gt, hs_lt⟩ hs_gt.le
  have hnn : 0 ≤ (s - t)⁻¹ * (f s - f t) :=
    mul_nonneg (inv_pos.mpr (sub_pos.mpr hs_gt)).le (sub_nonneg.mpr hle)
  linarith

private lemma not_antitoneOn_of_deriv_pos {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hf_diff : DifferentiableAt ℝ f t) (hd_pos : 0 < deriv f t) :
    ¬ AntitoneOn f (Set.Ioo 0 1) := by
  intro hanti
  have hslope : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ * (f s - f t)) (𝓝[≠] t) (𝓝 (deriv f t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt).congr
      fun s ↦ by simp [slope_def_field, div_eq_inv_mul]
  have hev : ∀ᶠ s : ℝ in 𝓝[>] t, 0 < (s - t)⁻¹ * (f s - f t) :=
    (tendsto_order.1 (hslope.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx))).1 0 hd_pos
  obtain ⟨s, hs_pos, ⟨hs_gt, hs_lt⟩⟩ := (hev.and (Ioo_mem_nhdsGT ht.2)).exists
  have hle : f s ≤ f t := hanti ht ⟨ht.1.trans hs_gt, hs_lt⟩ hs_gt.le
  have hnp : (s - t)⁻¹ * (f s - f t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (sub_pos.mpr hs_gt)).le (sub_nonpos.mpr hle)
  linarith

/-- Whenever `-1 / 2 < μ`, `LommelAdmissible μ ν`, and `(μ, ν)` lies outside the sharp
monotonicity region, `lommelKernel μ ν` is neither monotone nor antitone on `(0, 1)`. -/
theorem not_monotonic_lommelKernel_of_outside_sharp_region {μ ν : ℝ} (hμ : -1 / 2 < μ)
    (hadm : LommelAdmissible μ ν)
    (hout : ¬ ((1 / 2 < μ ∧ |ν| ≤ μ) ∨ (μ = 1 / 2 ∧ |ν| ≤ 5 / 2) ∨
      (μ < 1 / 2 ∧ |μ| ≤ |ν| ∧ |ν| ≤ μ + 2))) :
    ¬ MonotoneOn (lommelKernel μ ν) (Set.Ioo 0 1) ∧
      ¬ AntitoneOn (lommelKernel μ ν) (Set.Ioo 0 1) := by
  obtain ⟨⟨t₁, ht₁, hd₁⟩, ⟨t₂, ht₂, hd₂⟩⟩ :=
    exists_deriv_pos_and_neg_of_outside_sharp_region hμ hadm hout
  have hdiff1 : DifferentiableAt ℝ (lommelKernel μ ν) t₁ :=
    (hasDerivAt_lommelKernel_eq_add_one hμ ν ⟨by linarith [ht₁.1], ht₁.2⟩).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (lommelKernel μ ν) t₂ :=
    (hasDerivAt_lommelKernel_eq_add_one hμ ν ⟨by linarith [ht₂.1], ht₂.2⟩).differentiableAt
  exact ⟨not_monotoneOn_of_deriv_neg ht₂ hdiff2 hd₂,
    not_antitoneOn_of_deriv_pos ht₁ hdiff1 hd₁⟩

end Papers.arxiv_2312_00426

end
