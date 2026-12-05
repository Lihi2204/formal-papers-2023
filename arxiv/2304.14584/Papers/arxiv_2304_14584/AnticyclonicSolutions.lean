module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark, "Analysing the
   impact of bottom friction on shallow water waves over idealised bottom topographies",
   arXiv:2304.14584 (v1), https://arxiv.org/abs/2304.14584, DOI:
   https://doi.org/10.1080/03091929.2023.2204430. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14584.Defs
public import Papers.arxiv_2304_14584.AnticyclonicADM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Anticyclonic Finite-Escape and Exponentially Growing Solutions (Section 3.2)

Formalization of Theorems 5-7 (`thm:anticyclonic_finite_escape_u`,
`thm:anticyclonic_finite_escape_v`, and `thm:theorem_exp_grow`) of Chang Liu and Antwan D. Clark,
*Analysing the impact of bottom friction on shallow water waves over idealised bottom
topographies* (`arXiv:2304.14584v1`).

## Main declarations

* Linear homogeneous ODE uniqueness and escape-interval helpers: `eq_zero_of_hasDerivAt_linear`,
  `cos_pos_of_mem_escape_Ioo`, `cos_ne_zero_of_mem_escape_Ioo`, `zero_mem_escape_Ioo`.
* Theorem 5 (Condition V finite-escape anticyclonic vortices):
  `thm5_anticyclonic_finite_escape_u_on`, `thm5_anticyclonic_finite_escape_u`, `thm5_ode_unique`,
  `thm5_anticyclonic_finite_escape_u_unique`, `thm5_anticyclonic_finite_escape_u_adm`,
  `thm5_finite_escape_blowup`.
* Theorem 6 (Condition VI finite-escape anticyclonic vortices, using the repaired `tan_v` system):
  `thm6_anticyclonic_finite_escape_v_on`, `thm6_anticyclonic_finite_escape_v`, `thm6_ode_unique`,
  `thm6_anticyclonic_finite_escape_v_unique`, `thm6_anticyclonic_finite_escape_v_adm`,
  `thm6_finite_escape_blowup`.
* Theorem 4 ADM-series counterexample: `thm4_printed_ode_adm_counterexample`.
* Theorem 7 (Condition VII exponentially growing height): `thm7_adm_components`, `thm7_exp_grow`,
  `thm7_condVII`, `thm7_exp_grow_unique`.
* Non-vacuity witnesses: `thm5_nonvacuous`, `thm6_nonvacuous`, `thm7_nonvacuous`.

## Source correspondence

Formalizes Section 3.2, Theorems 5-7 (`thm:anticyclonic_finite_escape_u`,
`thm:anticyclonic_finite_escape_v`, `thm:theorem_exp_grow`) of
`main.tex` (`arXiv:2304.14584v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Theorem 6 uses the sharp repaired `tan_v` ODE
from `AnticyclonicADM.lean` (`+ tauBar * hTil₀ t`), and `thm4_printed_ode_adm_counterexample`
exhibits an ADM series under Condition VI refuting the printed fourth ODE in `eq:ODE_tan_v`.
-/

public section

namespace Papers.arxiv_2304_14584

open Filter
open scoped Topology

/-! ### 1. Linear Homogeneous ODE Uniqueness and Escape-Interval Helpers -/

private lemma eq_zero_of_hasDerivAt_linear_Icc {b : ℝ} (hb : 0 ≤ b) {a y : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc 0 b))
    (hy : ∀ s ∈ Set.Icc 0 b, HasDerivAt y (a s * y s) s) (hy0 : y 0 = 0) :
    y b = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ha.norm
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun s hs ↦ (hy s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hy s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) hy0
    (fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩)
        (norm_nonneg _))
    b ⟨hb, le_rfl⟩

/-- Uniqueness for scalar linear homogeneous ODEs on an order-connected domain containing `0`:
if `a` is continuous on `T`, `y'(t) = a(t) y(t)` for all `t ∈ T`, and `y 0 = 0`, then `y = 0` on
`T`. -/
theorem eq_zero_of_hasDerivAt_linear {T : Set ℝ} (hT : T.OrdConnected) (h0 : (0 : ℝ) ∈ T)
    {a y : ℝ → ℝ} (ha : ContinuousOn a T) (hy : ∀ t ∈ T, HasDerivAt y (a t * y t) t)
    (hy0 : y 0 = 0) : ∀ t ∈ T, y t = 0 := by
  intro t ht
  by_cases hsign : 0 ≤ t
  · have hsub : Set.Icc 0 t ⊆ T := hT.out h0 ht
    exact eq_zero_of_hasDerivAt_linear_Icc hsign (ha.mono hsub) (fun s hs ↦ hy s (hsub hs)) hy0
  · have hsub : Set.Icc t 0 ⊆ T := hT.out ht h0
    have hmap : ∀ s ∈ Set.Icc 0 (-t), -s ∈ T := fun s hs ↦
      hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ha' : ContinuousOn (fun s ↦ -a (-s)) (Set.Icc 0 (-t)) :=
      (ha.comp continuous_neg.continuousOn fun s hs ↦ hmap s hs).neg
    have hy' : ∀ s ∈ Set.Icc 0 (-t), HasDerivAt (fun r ↦ y (-r)) (-a (-s) * y (-s)) s :=
      fun s hs ↦ ((hy (-s) (hmap s hs)).comp s (hasDerivAt_id' s).neg).congr_deriv (by ring)
    simpa using eq_zero_of_hasDerivAt_linear_Icc (by linarith) ha' hy' (by simpa using hy0)

/-- Cosine of `fBar * t` is strictly positive on the symmetric finite-escape interval. -/
theorem cos_pos_of_mem_escape_Ioo {fBar t : ℝ}
    (ht : t ∈ Set.Ioo (-(Real.pi / (2 * |fBar|))) (Real.pi / (2 * |fBar|))) :
    0 < Real.cos (fBar * t) := by
  by_cases hf : fBar = 0
  · simp [hf] at ht
  · have hfa : 0 < |fBar| := abs_pos.mpr hf
    have habs : |fBar * t| < Real.pi / 2 := by
      rw [abs_mul]
      calc |fBar| * |t| < |fBar| * (Real.pi / (2 * |fBar|)) :=
            mul_lt_mul_of_pos_left (abs_lt.mpr ht) hfa
        _ = Real.pi / 2 := by field_simp [hfa.ne']
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp habs)

/-- Cosine of `fBar * t` does not vanish on the symmetric finite-escape interval. -/
theorem cos_ne_zero_of_mem_escape_Ioo {fBar t : ℝ}
    (ht : t ∈ Set.Ioo (-(Real.pi / (2 * |fBar|))) (Real.pi / (2 * |fBar|))) :
    Real.cos (fBar * t) ≠ 0 :=
  (cos_pos_of_mem_escape_Ioo ht).ne'

/-- When `fBar ≠ 0`, the symmetric finite-escape interval has positive half-width and contains
`0`. -/
theorem zero_mem_escape_Ioo {fBar : ℝ} (hf : fBar ≠ 0) :
    0 < Real.pi / (2 * |fBar|) ∧
    (0 : ℝ) ∈ Set.Ioo (-(Real.pi / (2 * |fBar|))) (Real.pi / (2 * |fBar|)) := by
  have hw : 0 < Real.pi / (2 * |fBar|) :=
    div_pos Real.pi_pos (mul_pos two_pos (abs_pos.mpr hf))
  exact ⟨hw, neg_lt_zero.mpr hw, hw⟩

private lemma hasDerivAt_tan_mul {fBar t : ℝ} (hc : Real.cos (fBar * t) ≠ 0) :
    HasDerivAt (fun s ↦ Real.tan (fBar * s)) (fBar * (1 + Real.tan (fBar * t) ^ 2)) t := by
  have hd := (Real.hasDerivAt_tan hc).comp t ((hasDerivAt_id' t).const_mul fBar)
  refine hd.congr_deriv ?_
  generalize hθ : fBar * t = θ at hc ⊢
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  rw [add_comm (Real.cos θ ^ 2), Real.sin_sq_add_cos_sq θ]
  ring

private lemma hasDerivAt_exp_div_cos {fBar tauBar hInit t : ℝ} (hc : Real.cos (fBar * t) ≠ 0) :
    HasDerivAt (fun s ↦ hInit * Real.exp (tauBar * s) / Real.cos (fBar * s))
      ((hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)) *
        (fBar * Real.tan (fBar * t) + tauBar)) t := by
  have hnum : HasDerivAt (fun s ↦ hInit * Real.exp (tauBar * s))
      (hInit * (Real.exp (tauBar * t) * tauBar)) t :=
    (((hasDerivAt_id' t).const_mul tauBar).exp.const_mul hInit).congr_deriv (by ring)
  have hden : HasDerivAt (fun s ↦ Real.cos (fBar * s)) (-Real.sin (fBar * t) * fBar) t :=
    ((hasDerivAt_id' t).const_mul fBar).cos.congr_deriv (by ring)
  refine (hnum.fun_div hden hc).congr_deriv ?_
  generalize hθ : fBar * t = θ at hc ⊢
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  ring

private lemma isSWESolutionOn_congr_open {F fBar tauBar : ℝ} {D : ℝ → ℝ → ℝ} {T : Set ℝ}
    (hTo : IsOpen T) {u₁ u₂ v₁ v₂ h₁ h₂ : ℝ → ℝ → ℝ → ℝ}
    (hu : ∀ t ∈ T, ∀ x y, u₁ x y t = u₂ x y t)
    (hv : ∀ t ∈ T, ∀ x y, v₁ x y t = v₂ x y t)
    (hh : ∀ t ∈ T, ∀ x y, h₁ x y t = h₂ x y t)
    (hsol : IsSWESolutionOn F fBar tauBar D T u₁ v₁ h₁) :
    IsSWESolutionOn F fBar tauBar D T u₂ v₂ h₂ := by
  rw [isSWESolutionOn_iff] at hsol ⊢
  have hfx : ∀ {f₁ f₂ : ℝ → ℝ → ℝ → ℝ} {t}, (∀ x y, f₁ x y t = f₂ x y t) →
      (fun a b ↦ f₁ a b t) = fun a b ↦ f₂ a b t := fun hf ↦
    funext fun a ↦ funext fun b ↦ hf a b
  refine ⟨fun x y t ht ↦ ?_, fun x y t ht ↦ ?_⟩
  · have h1 := hsol.1 x y t ht
    rw [← hfx (hu t ht), ← hfx (hv t ht), ← hfx (hh t ht)]
    exact h1
  · obtain ⟨hdu, hdv, hdh⟩ := hsol.2 x y t ht
    have hev {f₁ f₂ : ℝ → ℝ → ℝ → ℝ} (hf : ∀ s ∈ T, ∀ a b, f₁ a b s = f₂ a b s) :
        (fun s ↦ f₁ x y s) =ᶠ[𝓝 t] fun s ↦ f₂ x y s :=
      Filter.mem_of_superset (hTo.mem_nhds ht) fun s hs ↦ hf s hs x y
    rw [← hfx (hu t ht), ← hfx (hv t ht), ← hfx (hh t ht)]
    refine ⟨(hdu.congr_of_eventuallyEq (hev hu).symm).congr_deriv ?_,
      (hdv.congr_of_eventuallyEq (hev hv).symm).congr_deriv ?_,
      (hdh.congr_of_eventuallyEq (hev hh).symm).congr_deriv ?_⟩
    · simp only [hu t ht, hv t ht]
    · simp only [hu t ht, hv t ht]
    · simp only [hu t ht, hv t ht, hh t ht]

private lemma tendsto_mul_escape {fBar : ℝ} :
    (fBar < 0 → Tendsto (fun t ↦ fBar * t) (𝓝[<] (Real.pi / (2 * |fBar|)))
      (𝓝[>] (-(Real.pi / 2)))) ∧
    (0 < fBar → Tendsto (fun t ↦ fBar * t) (𝓝[<] (Real.pi / (2 * |fBar|)))
      (𝓝[<] (Real.pi / 2))) := by
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · have habs : |fBar| = -fBar := abs_of_neg hneg
    have hcalc : fBar * (Real.pi / (2 * |fBar|)) = -(Real.pi / 2) := by
      rw [habs]; field_simp [hneg.ne]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hcalc]
      exact (continuous_const_mul fBar).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change -(Real.pi / 2) < fBar * t
      rw [← hcalc]
      exact mul_lt_mul_of_neg_left ht hneg
  · have habs : |fBar| = fBar := abs_of_pos hpos
    have hcalc : fBar * (Real.pi / (2 * |fBar|)) = Real.pi / 2 := by
      rw [habs]; field_simp [hpos.ne']
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hcalc]
      exact (continuous_const_mul fBar).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change fBar * t < Real.pi / 2
      rw [← hcalc]
      exact mul_lt_mul_of_pos_left ht hpos

private lemma tendsto_abs_tan_escape {fBar : ℝ} (hf : fBar ≠ 0) :
    Tendsto (fun t ↦ |Real.tan (fBar * t)|) (𝓝[<] (Real.pi / (2 * |fBar|))) atTop := by
  rcases lt_or_gt_of_ne hf with hneg | hpos
  · exact tendsto_atTop_mono (fun t ↦ neg_le_abs _)
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_tan_neg_pi_div_two.comp
        (tendsto_mul_escape.1 hneg)))
  · exact tendsto_atTop_mono (fun t ↦ le_abs_self _)
      (Real.tendsto_tan_pi_div_two.comp (tendsto_mul_escape.2 hpos))

private lemma tendsto_abs_exp_div_cos_escape {fBar tauBar hInit : ℝ}
    (hf : fBar ≠ 0) (hh : hInit ≠ 0) :
    Tendsto (fun t ↦ |hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)|)
      (𝓝[<] (Real.pi / (2 * |fBar|))) atTop := by
  have hcos_gt : Tendsto (fun t ↦ Real.cos (fBar * t))
      (𝓝[<] (Real.pi / (2 * |fBar|))) (𝓝[>] 0) := by
    rcases lt_or_gt_of_ne hf with hneg | hpos
    · exact Real.tendsto_cos_neg_pi_div_two.comp (tendsto_mul_escape.1 hneg)
    · exact Real.tendsto_cos_pi_div_two.comp (tendsto_mul_escape.2 hpos)
  have habs_inv : Tendsto (fun t ↦ |Real.cos (fBar * t)|⁻¹)
      (𝓝[<] (Real.pi / (2 * |fBar|))) atTop :=
    tendsto_atTop_mono (fun t ↦ by rw [← abs_inv]; exact le_abs_self _)
      (tendsto_inv_nhdsGT_zero.comp hcos_gt)
  have hnum : Tendsto (fun t ↦ |hInit * Real.exp (tauBar * t)|)
      (𝓝[<] (Real.pi / (2 * |fBar|)))
      (𝓝 (|hInit * Real.exp (tauBar * (Real.pi / (2 * |fBar|)))|)) :=
    (Continuous.abs (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const_mul tauBar)))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (hnum.pos_mul_atTop (abs_pos.mpr (mul_ne_zero hh (Real.exp_ne_zero _)))
    habs_inv).congr fun t ↦ ?_
  rw [abs_div, div_eq_mul_inv]

/-! ### 2. Theorem 5: Finite-Escape Anticyclonic Solution for Condition V -/

/-- Exact shallow-water solution for Condition V on any domain `T` where `cos (fBar * t) ≠ 0`,
matching the initial data and anticyclonic initial vorticity `-fBar`. -/
theorem thm5_anticyclonic_finite_escape_u_on (F fBar tauBar hInit : ℝ) {T : Set ℝ}
    (hcos : ∀ t ∈ T, Real.cos (fBar * t) ≠ 0) :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ fBar * y - tauBar * x
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
      -fBar * y * Real.tan (fBar * t) + tauBar * x * Real.tan (fBar * t)
    let h : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)
    (∀ x y, u x y 0 = condV_u₀ fBar tauBar x y ∧
      v x y 0 = condV_v₀ x y ∧ h x y 0 = condV_h₀ hInit x y) ∧
    (∀ x y, vorticity (fun a b ↦ u a b 0) (fun a b ↦ v a b 0) x y = -fBar) ∧
    IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T u v h := by
  intro u v h
  have hode : ∀ t ∈ T,
      HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-0 * (-fBar * Real.tan (fBar * t)) - tauBar * 0) t ∧
      HasDerivAt (fun s ↦ tauBar * Real.tan (fBar * s))
        (fBar * tauBar - (tauBar * Real.tan (fBar * t)) * (-fBar * Real.tan (fBar * t))) t ∧
      HasDerivAt (fun s ↦ -fBar * Real.tan (fBar * s))
        (-fBar * (tauBar * Real.tan (fBar * t)) - (-fBar * Real.tan (fBar * t)) ^ 2 -
          fBar ^ 2 - tauBar * (-fBar * Real.tan (fBar * t))) t ∧
      HasDerivAt (fun s ↦ hInit * Real.exp (tauBar * s) / Real.cos (fBar * s))
        (-(hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)) *
          (-fBar * Real.tan (fBar * t)) +
          tauBar * (hInit * Real.exp (tauBar * t) / Real.cos (fBar * t))) t := fun t ht ↦
    ⟨(hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring),
      ((hasDerivAt_tan_mul (hcos t ht)).const_mul tauBar).congr_deriv (by ring),
      ((hasDerivAt_tan_mul (hcos t ht)).const_mul (-fBar)).congr_deriv (by ring),
      (hasDerivAt_exp_div_cos (hInit := hInit) (tauBar := tauBar) (hcos t ht)).congr_deriv
        (by ring)⟩
  have hsol := (swe_iff_ode_tan_u F fBar tauBar T (fun _ ↦ 0)
    (fun t ↦ tauBar * Real.tan (fBar * t)) (fun t ↦ -fBar * Real.tan (fBar * t))
    (fun t ↦ hInit * Real.exp (tauBar * t) / Real.cos (fBar * t))).mpr hode
  rw [show (fun x y t ↦ 0 + tauBar * Real.tan (fBar * t) * x +
      -fBar * Real.tan (fBar * t) * y) = v from by ext x y t; simp only [v]; ring] at hsol
  refine ⟨fun x y ↦ by simp [u, v, h], fun x y ↦ ?_, hsol⟩
  rw [show (fun a b ↦ u a b 0) = condV_u₀ fBar tauBar from (condV_u₀_def fBar tauBar).symm,
    show (fun a b ↦ v a b 0) = condV_v₀ from by ext a b; simp [v]]
  exact vorticity_condV fBar tauBar x y

/-- Exact shallow-water solution for Condition V on the symmetric finite-escape interval
`(-π / (2 * |fBar|), π / (2 * |fBar|))` when `fBar ≠ 0`. -/
theorem thm5_anticyclonic_finite_escape_u {F fBar tauBar hInit : ℝ} (hf : fBar ≠ 0) :
    let T : Set ℝ := Set.Ioo (-(Real.pi / (2 * |fBar|))) (Real.pi / (2 * |fBar|))
    let u : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ fBar * y - tauBar * x
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
      -fBar * y * Real.tan (fBar * t) + tauBar * x * Real.tan (fBar * t)
    let h : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)
    0 < Real.pi / (2 * |fBar|) ∧ (0 : ℝ) ∈ T ∧
    (∀ x y, u x y 0 = condV_u₀ fBar tauBar x y ∧
      v x y 0 = condV_v₀ x y ∧ h x y 0 = condV_h₀ hInit x y) ∧
    (∀ x y, vorticity (fun a b ↦ u a b 0) (fun a b ↦ v a b 0) x y = -fBar) ∧
    IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T u v h := by
  obtain ⟨hw, h0⟩ := zero_mem_escape_Ioo hf
  obtain ⟨hinit, hvort, hsol⟩ := thm5_anticyclonic_finite_escape_u_on F fBar tauBar hInit
    (fun _ ht ↦ cos_ne_zero_of_mem_escape_Ioo ht)
  exact ⟨hw, h0, hinit, hvort, hsol⟩

/-- Uniqueness of the reduced ODE system for Condition V on any order-connected domain
containing `0` where `cos (fBar * t) ≠ 0`. -/
theorem thm5_ode_unique {fBar tauBar hInit : ℝ} {T' : Set ℝ} (hT : T'.OrdConnected)
    (h0 : (0 : ℝ) ∈ T') (hcos : ∀ t ∈ T', Real.cos (fBar * t) ≠ 0)
    {vTil₀ vTilx vTily hTil₀ : ℝ → ℝ}
    (hode : ∀ t ∈ T',
      HasDerivAt vTil₀ (-vTil₀ t * vTily t - tauBar * vTil₀ t) t ∧
      HasDerivAt vTilx (fBar * tauBar - vTilx t * vTily t) t ∧
      HasDerivAt vTily (-fBar * vTilx t - vTily t ^ 2 - fBar ^ 2 - tauBar * vTily t) t ∧
      HasDerivAt hTil₀ (-hTil₀ t * vTily t + tauBar * hTil₀ t) t)
    (hv0 : vTil₀ 0 = 0) (hvx0 : vTilx 0 = 0) (hvy0 : vTily 0 = 0) (hh0 : hTil₀ 0 = hInit) :
    ∀ t ∈ T', vTil₀ t = 0 ∧ vTilx t = tauBar * Real.tan (fBar * t) ∧
      vTily t = -fBar * Real.tan (fBar * t) ∧
      hTil₀ t = hInit * Real.exp (tauBar * t) / Real.cos (fBar * t) := by
  have hc_vy : ContinuousOn vTily T' := fun t ht ↦
    (hode t ht).2.2.1.continuousAt.continuousWithinAt
  have hvTil0 : ∀ t ∈ T', vTil₀ t = 0 :=
    eq_zero_of_hasDerivAt_linear hT h0 (a := fun t ↦ -vTily t - tauBar)
      (hc_vy.neg.sub continuousOn_const) (fun t ht ↦ (hode t ht).1.congr_deriv (by ring)) hv0
  have hq : ∀ t ∈ T', fBar * vTilx t + tauBar * vTily t = 0 :=
    eq_zero_of_hasDerivAt_linear hT h0 (a := fun t ↦ -vTily t - tauBar)
      (hc_vy.neg.sub continuousOn_const)
      (fun t ht ↦ (((hode t ht).2.1.const_mul fBar).fun_add
        ((hode t ht).2.2.1.const_mul tauBar)).congr_deriv (by ring))
      (by simp [hvx0, hvy0])
  have hz : ∀ t ∈ T', vTily t * Real.cos (fBar * t) + fBar * Real.sin (fBar * t) = 0 := by
    refine eq_zero_of_hasDerivAt_linear hT h0 (a := fun t ↦ -vTily t) hc_vy.neg
      (fun t ht ↦ ?_) (by simp [hvy0])
    have h1 := (hode t ht).2.2.1.fun_mul (((hasDerivAt_id' t).const_mul fBar).cos)
    have h2 := (((hasDerivAt_id' t).const_mul fBar).sin).const_mul fBar
    have hfv : fBar * vTilx t = -(tauBar * vTily t) := eq_neg_of_add_eq_zero_left (hq t ht)
    refine (h1.fun_add h2).congr_deriv ?_
    calc (-fBar * vTilx t - vTily t ^ 2 - fBar ^ 2 - tauBar * vTily t) * Real.cos (fBar * t) +
          vTily t * (-Real.sin (fBar * t) * (fBar * 1)) +
          fBar * (Real.cos (fBar * t) * (fBar * 1))
        = (-(fBar * vTilx t) - vTily t ^ 2 - fBar ^ 2 - tauBar * vTily t) *
            Real.cos (fBar * t) - fBar * vTily t * Real.sin (fBar * t) +
            fBar ^ 2 * Real.cos (fBar * t) := by ring
      _ = -vTily t * (vTily t * Real.cos (fBar * t) + fBar * Real.sin (fBar * t)) := by
            rw [hfv]; ring
  have hvTily : ∀ t ∈ T', vTily t = -fBar * Real.tan (fBar * t) := fun t ht ↦ by
    have hzt := hz t ht
    have hc := hcos t ht
    rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; linarith
  have hw : ∀ t ∈ T', vTilx t - tauBar * Real.tan (fBar * t) = 0 :=
    eq_zero_of_hasDerivAt_linear hT h0 (a := fun t ↦ -vTily t) hc_vy.neg
      (fun t ht ↦ ((hode t ht).2.1.fun_sub
        ((hasDerivAt_tan_mul (hcos t ht)).const_mul tauBar)).congr_deriv
          (by rw [hvTily t ht]; ring))
      (by simp [hvx0])
  have hk : ∀ t ∈ T', hTil₀ t - hInit * Real.exp (tauBar * t) / Real.cos (fBar * t) = 0 :=
    eq_zero_of_hasDerivAt_linear hT h0 (a := fun t ↦ -vTily t + tauBar)
      (hc_vy.neg.add continuousOn_const)
      (fun t ht ↦ ((hode t ht).2.2.2.fun_sub (hasDerivAt_exp_div_cos
        (hInit := hInit) (tauBar := tauBar) (hcos t ht))).congr_deriv
          (by rw [hvTily t ht]; ring))
      (by simp [hh0])
  exact fun t ht ↦ ⟨hvTil0 t ht, sub_eq_zero.mp (hw t ht), hvTily t ht, sub_eq_zero.mp (hk t ht)⟩

/-- Uniqueness of Condition V affine shallow-water solutions on any order-connected domain
containing `0` where `cos (fBar * t) ≠ 0`. -/
theorem thm5_anticyclonic_finite_escape_u_unique {F fBar tauBar hInit : ℝ} {T' : Set ℝ}
    (hT : T'.OrdConnected) (h0 : (0 : ℝ) ∈ T') (hcos : ∀ t ∈ T', Real.cos (fBar * t) ≠ 0)
    {vTil₀ vTilx vTily hTil₀ : ℝ → ℝ}
    (hsol : IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T'
      (fun x y _ ↦ fBar * y - tauBar * x)
      (fun x y t ↦ vTil₀ t + vTilx t * x + vTily t * y) (fun _ _ t ↦ hTil₀ t))
    (hv0 : vTil₀ 0 = 0) (hvx0 : vTilx 0 = 0) (hvy0 : vTily 0 = 0) (hh0 : hTil₀ 0 = hInit) :
    ∀ t ∈ T', vTil₀ t = 0 ∧ vTilx t = tauBar * Real.tan (fBar * t) ∧
      vTily t = -fBar * Real.tan (fBar * t) ∧
      hTil₀ t = hInit * Real.exp (tauBar * t) / Real.cos (fBar * t) :=
  thm5_ode_unique hT h0 hcos
    ((swe_iff_ode_tan_u F fBar tauBar T' vTil₀ vTilx vTily hTil₀).mp hsol)
    hv0 hvx0 hvy0 hh0

private lemma tsum_pow_at_zero (a : ℕ → ℝ) : (∑' n : ℕ, a n * (0 : ℝ) ^ n) = a 0 := by
  rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
  simp

private lemma tanUODECoeffRec_hasSum_on_escape {fBar tauBar hInit : ℝ} (hf : fBar ≠ 0)
    {B Bx By C : ℕ → ℝ} (hinit : B 0 = 0 ∧ Bx 0 = 0 ∧ By 0 = 0 ∧ C 0 = hInit)
    (hrec : IsTanUODECoeffRec fBar tauBar B Bx By C) :
    let R := Real.pi / (2 * |fBar|)
    ∀ t ∈ Set.Ioo (-R) R,
      HasSum (fun n ↦ B n * t ^ n) 0 ∧
      HasSum (fun n ↦ Bx n * t ^ n) (tauBar * Real.tan (fBar * t)) ∧
      HasSum (fun n ↦ By n * t ^ n) (-fBar * Real.tan (fBar * t)) ∧
      HasSum (fun n ↦ C n * t ^ n) (hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)) := by
  intro R t ht
  obtain ⟨hw, h0T⟩ := zero_mem_escape_Ioo hf
  obtain ⟨ax, ay, c, hps⟩ := exists_tan_and_exp_div_cos_powerSeries fBar tauBar hInit hf
  let b₀ : ℕ → ℝ := fun _ ↦ 0
  have hb₀ : ∀ s ∈ Set.Ioo (-R) R, HasSum (fun n ↦ b₀ n * s ^ n) 0 := fun s _ ↦ by
    simp [b₀]
  have hb_rec : IsTanUODECoeffRec fBar tauBar b₀ ax ay c := by
    refine isTanUODECoeffRec_of_hasDerivAt_tsum isOpen_Ioo h0T
      (fun s hs ↦ (hb₀ s hs).summable)
      (fun s hs ↦ (hps s hs).1.summable)
      (fun s hs ↦ (hps s hs).2.1.summable)
      (fun s hs ↦ (hps s hs).2.2.summable)
      fun s hs ↦ ?_
    have hc : Real.cos (fBar * s) ≠ 0 := cos_ne_zero_of_mem_escape_Ioo hs
    have hev₀ : (fun τ ↦ ∑' n, b₀ n * τ ^ n) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.of_forall fun τ ↦ by simp [b₀]
    have hev₁ : (fun τ ↦ ∑' n, ax n * τ ^ n) =ᶠ[𝓝 s] fun τ ↦ tauBar * Real.tan (fBar * τ) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦ (hps τ hτ).1.tsum_eq
    have hev₂ : (fun τ ↦ ∑' n, ay n * τ ^ n) =ᶠ[𝓝 s] fun τ ↦ -fBar * Real.tan (fBar * τ) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦ (hps τ hτ).2.1.tsum_eq
    have hev₃ : (fun τ ↦ ∑' n, c n * τ ^ n) =ᶠ[𝓝 s]
        fun τ ↦ hInit * Real.exp (tauBar * τ) / Real.cos (fBar * τ) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦ (hps τ hτ).2.2.tsum_eq
    have hd₃ : HasDerivAt (fun τ ↦ hInit * Real.exp (tauBar * τ) / Real.cos (fBar * τ))
        ((hInit * Real.exp (tauBar * s) / Real.cos (fBar * s)) *
          (fBar * Real.tan (fBar * s) + tauBar)) s :=
      hasDerivAt_exp_div_cos (hInit := hInit) (tauBar := tauBar) hc
    rw [(hb₀ s hs).tsum_eq, (hps s hs).1.tsum_eq, (hps s hs).2.1.tsum_eq,
      (hps s hs).2.2.tsum_eq]
    exact ⟨((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev₀).congr_deriv (by ring),
      (((hasDerivAt_tan_mul hc).const_mul tauBar).congr_of_eventuallyEq hev₁).congr_deriv
        (by ring),
      (((hasDerivAt_tan_mul hc).const_mul (-fBar)).congr_of_eventuallyEq hev₂).congr_deriv
        (by ring),
      (hd₃.congr_of_eventuallyEq hev₃).congr_deriv (by ring)⟩
  have h0_eq : B 0 = b₀ 0 ∧ Bx 0 = ax 0 ∧ By 0 = ay 0 ∧ C 0 = c 0 := by
    have hs0 := hps 0 h0T
    have hax0 : ax 0 = 0 := by
      have h1 := hs0.1.tsum_eq
      rw [tsum_pow_at_zero] at h1
      simpa using h1
    have hay0 : ay 0 = 0 := by
      have h1 := hs0.2.1.tsum_eq
      rw [tsum_pow_at_zero] at h1
      simpa using h1
    have hc0 : c 0 = hInit := by
      have h1 := hs0.2.2.tsum_eq
      rw [tsum_pow_at_zero] at h1
      simpa using h1
    exact ⟨hinit.1, hinit.2.1.trans hax0.symm, hinit.2.2.1.trans hay0.symm,
      hinit.2.2.2.trans hc0.symm⟩
  have hcoeff := eq_of_isTanUODECoeffRec hrec hb_rec h0_eq
  refine ⟨(hb₀ t ht).congr_fun fun n ↦ by rw [(hcoeff n).1],
    (hps t ht).1.congr_fun fun n ↦ by rw [(hcoeff n).2.1],
    (hps t ht).2.1.congr_fun fun n ↦ by rw [(hcoeff n).2.2.1],
    (hps t ht).2.2.congr_fun fun n ↦ by rw [(hcoeff n).2.2.2]⟩

/-- Theorem 5 (`thm:anticyclonic_finite_escape_u`) via ADM series: unconditionally from `IsADMSeq`
for Condition V and `fBar ≠ 0`, on `T = (-π / (2 * |fBar|), π / (2 * |fBar|))` all three ADM
series converge pointwise, match the closed-form finite-escape solution and anticyclonic initial
vorticity `-fBar`, and satisfy `IsSWESolutionOn` on `T`. -/
theorem thm5_anticyclonic_finite_escape_u_adm {F fBar tauBar hInit : ℝ} (hf : fBar ≠ 0)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0)
      (condV_u₀ fBar tauBar) condV_v₀ (condV_h₀ hInit) uSeq vSeq hSeq) :
    let T : Set ℝ := Set.Ioo (-(Real.pi / (2 * |fBar|))) (Real.pi / (2 * |fBar|))
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, uSeq n x y t
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, vSeq n x y t
    let h : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, hSeq n x y t
    0 < Real.pi / (2 * |fBar|) ∧ (0 : ℝ) ∈ T ∧
    (∀ x y t, t ∈ T →
      Summable (fun n ↦ uSeq n x y t) ∧
      Summable (fun n ↦ vSeq n x y t) ∧
      Summable (fun n ↦ hSeq n x y t)) ∧
    (∀ t ∈ T, ∀ x y,
      u x y t = fBar * y - tauBar * x ∧
      v x y t = -fBar * y * Real.tan (fBar * t) + tauBar * x * Real.tan (fBar * t) ∧
      h x y t = hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)) ∧
    (∀ x y, vorticity (fun a b ↦ u a b 0) (fun a b ↦ v a b 0) x y = -fBar) ∧
    IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T u v h := by
  intro T u v h
  have hic := condV_satisfies_tan_u_ic fBar tauBar hInit
  obtain ⟨B, Bx, By, C, hinit, hrec, hu0_seq, hu_pos, hv_seq, hh_seq⟩ :=
    admSeq_tan_u_coeffs hadm hic.1 hic.2.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1
      hic.2.2.2.2.2.1 hic.2.2.2.2.2.2.1 hic.2.2.2.2.2.2.2
  have hinit0 : B 0 = 0 ∧ Bx 0 = 0 ∧ By 0 = 0 ∧ C 0 = hInit :=
    ⟨by simpa using hinit.1, by simp [hinit.2.1, condV_v₀_def],
      by simp [hinit.2.2.1, condV_v₀_def], by simpa using hinit.2.2.2⟩
  have hseries := tanUODECoeffRec_hasSum_on_escape hf hinit0 hrec
  have hv_hasSum : ∀ x y t, t ∈ T →
      HasSum (fun n ↦ vSeq n x y t)
        (-fBar * y * Real.tan (fBar * t) + tauBar * x * Real.tan (fBar * t)) := by
    intro x y t ht
    obtain ⟨hB, hBx, hBy, _⟩ := hseries t ht
    have hcomb : HasSum (fun n ↦ vSeq n x y t)
        (0 + (tauBar * Real.tan (fBar * t) * x + -fBar * Real.tan (fBar * t) * y)) :=
      (hB.add ((hBx.mul_right x).add (hBy.mul_right y))).congr_fun fun n ↦ by
        rw [hv_seq]; ring
    rwa [show (0 + (tauBar * Real.tan (fBar * t) * x + -fBar * Real.tan (fBar * t) * y) : ℝ) =
        -fBar * y * Real.tan (fBar * t) + tauBar * x * Real.tan (fBar * t) by ring] at hcomb
  have hh_hasSum : ∀ x y t, t ∈ T →
      HasSum (fun n ↦ hSeq n x y t) (hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)) :=
    fun x y t ht ↦ (hseries t ht).2.2.2.congr_fun fun n ↦ hh_seq n x y t
  have hu_hasSum : ∀ x y t, HasSum (fun n ↦ uSeq n x y t) (fBar * y - tauBar * x) := by
    intro x y t
    rw [← hu0_seq x y t]
    exact hasSum_single 0 fun n hn ↦ hu_pos n (Nat.pos_of_ne_zero hn) x y t
  have hu_eq : ∀ t ∈ T, ∀ x y, u x y t = fBar * y - tauBar * x :=
    fun t _ x y ↦ (hu_hasSum x y t).tsum_eq
  have hv_eq : ∀ t ∈ T, ∀ x y,
      v x y t = -fBar * y * Real.tan (fBar * t) + tauBar * x * Real.tan (fBar * t) :=
    fun t ht x y ↦ (hv_hasSum x y t ht).tsum_eq
  have hh_eq : ∀ t ∈ T, ∀ x y, h x y t = hInit * Real.exp (tauBar * t) / Real.cos (fBar * t) :=
    fun t ht x y ↦ (hh_hasSum x y t ht).tsum_eq
  obtain ⟨hw, h0T, _, hvort_exact, hsol_exact⟩ :=
    thm5_anticyclonic_finite_escape_u (F := F) (tauBar := tauBar) (hInit := hInit) hf
  have hsol : IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T u v h :=
    isSWESolutionOn_congr_open isOpen_Ioo
      (fun t ht x y ↦ (hu_eq t ht x y).symm)
      (fun t ht x y ↦ (hv_eq t ht x y).symm)
      (fun t ht x y ↦ (hh_eq t ht x y).symm) hsol_exact
  have hvort : ∀ x y, vorticity (fun a b ↦ u a b 0) (fun a b ↦ v a b 0) x y = -fBar := by
    intro x y
    rw [show (fun a b ↦ u a b 0) = fun a b ↦ fBar * b - tauBar * a from
        funext fun a ↦ funext fun b ↦ hu_eq 0 h0T a b,
      show (fun a b ↦ v a b 0) = fun a b ↦
          -fBar * b * Real.tan (fBar * 0) + tauBar * a * Real.tan (fBar * 0) from
        funext fun a ↦ funext fun b ↦ hv_eq 0 h0T a b]
    exact hvort_exact x y
  exact ⟨hw, h0T,
    fun x y t ht ↦ ⟨(hu_hasSum x y t).summable, (hv_hasSum x y t ht).summable,
      (hh_hasSum x y t ht).summable⟩,
    fun t ht x y ↦ ⟨hu_eq t ht x y, hv_eq t ht x y, hh_eq t ht x y⟩,
    hvort, hsol⟩

/-- Finite-escape blowup for Condition V: the interval `(-π / (2 * |fBar|), π / (2 * |fBar|))`
has positive half-width and non-vanishing cosine, while `|tan (fBar * t)|`, `|v(x, y, t)|` (for
`fBar * y - tauBar * x ≠ 0`), and `|h(x, y, t)|` (for `hInit ≠ 0`) diverge to `+∞` as `t`
approaches the escape time from below. -/
theorem thm5_finite_escape_blowup {fBar tauBar hInit : ℝ} (hf : fBar ≠ 0) :
    0 < Real.pi / (2 * |fBar|) ∧
    (∀ t ∈ Set.Ioo (-(Real.pi / (2 * |fBar|))) (Real.pi / (2 * |fBar|)),
      Real.cos (fBar * t) ≠ 0) ∧
    Tendsto (fun t ↦ |Real.tan (fBar * t)|) (𝓝[<] (Real.pi / (2 * |fBar|))) atTop ∧
    (hInit ≠ 0 → Tendsto (fun t ↦ |hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)|)
      (𝓝[<] (Real.pi / (2 * |fBar|))) atTop) ∧
    (∀ x y, fBar * y - tauBar * x ≠ 0 →
      Tendsto (fun t ↦ |-fBar * y * Real.tan (fBar * t) + tauBar * x * Real.tan (fBar * t)|)
        (𝓝[<] (Real.pi / (2 * |fBar|))) atTop) ∧
    (0 < fBar →
      Tendsto (fun t ↦ |Real.tan (fBar * t)|) (𝓝[<] (Real.pi / (2 * fBar))) atTop ∧
      (hInit ≠ 0 → Tendsto (fun t ↦ |hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)|)
        (𝓝[<] (Real.pi / (2 * fBar))) atTop)) := by
  have htan := tendsto_abs_tan_escape hf
  refine ⟨(zero_mem_escape_Ioo hf).1, fun _ ht ↦ cos_ne_zero_of_mem_escape_Ioo ht,
    htan, fun hh ↦ tendsto_abs_exp_div_cos_escape hf hh, fun x y hxy ↦ ?_, fun hpos ↦ ?_⟩
  · refine ((tendsto_const_nhds (x := |fBar * y - tauBar * x|)).pos_mul_atTop
      (abs_pos.mpr hxy) htan).congr fun t ↦ ?_
    rw [← abs_mul, ← abs_neg]; congr 1; ring
  · rw [show Real.pi / (2 * fBar) = Real.pi / (2 * |fBar|) by rw [abs_of_pos hpos]]
    exact ⟨htan, fun hh ↦ tendsto_abs_exp_div_cos_escape hf hh⟩

/-! ### 3. Theorem 6: Finite-Escape Anticyclonic Solution for Condition VI -/

/-- Exact shallow-water solution for Condition VI on any domain `T` where `cos (fBar * t) ≠ 0`,
matching the initial data and anticyclonic initial vorticity `-fBar` via the repaired `tan_v`
ODE system. -/
theorem thm6_anticyclonic_finite_escape_v_on (F fBar tauBar hInit : ℝ) {T : Set ℝ}
    (hcos : ∀ t ∈ T, Real.cos (fBar * t) ≠ 0) :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
      -fBar * x * Real.tan (fBar * t) - tauBar * y * Real.tan (fBar * t)
    let v : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ -fBar * x - tauBar * y
    let h : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)
    (∀ x y, u x y 0 = condVI_u₀ x y ∧
      v x y 0 = condVI_v₀ fBar tauBar x y ∧ h x y 0 = condVI_h₀ hInit x y) ∧
    (∀ x y, vorticity (fun a b ↦ u a b 0) (fun a b ↦ v a b 0) x y = -fBar) ∧
    IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T u v h := by
  intro u v h
  have hode : ∀ t ∈ T,
      HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-0 * (-fBar * Real.tan (fBar * t)) - tauBar * 0) t ∧
      HasDerivAt (fun s ↦ -fBar * Real.tan (fBar * s))
        (-((-fBar * Real.tan (fBar * t)) ^ 2) + fBar * (-tauBar * Real.tan (fBar * t)) -
          fBar ^ 2 - tauBar * (-fBar * Real.tan (fBar * t))) t ∧
      HasDerivAt (fun s ↦ -tauBar * Real.tan (fBar * s))
        (-(-tauBar * Real.tan (fBar * t)) * (-fBar * Real.tan (fBar * t)) - tauBar * fBar) t ∧
      HasDerivAt (fun s ↦ hInit * Real.exp (tauBar * s) / Real.cos (fBar * s))
        (-(hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)) *
          (-fBar * Real.tan (fBar * t)) +
          tauBar * (hInit * Real.exp (tauBar * t) / Real.cos (fBar * t))) t := fun t ht ↦
    ⟨(hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring),
      ((hasDerivAt_tan_mul (hcos t ht)).const_mul (-fBar)).congr_deriv (by ring),
      ((hasDerivAt_tan_mul (hcos t ht)).const_mul (-tauBar)).congr_deriv (by ring),
      (hasDerivAt_exp_div_cos (hInit := hInit) (tauBar := tauBar) (hcos t ht)).congr_deriv
        (by ring)⟩
  have hsol := (swe_iff_ode_tan_v F fBar tauBar T (fun _ ↦ 0)
    (fun t ↦ -fBar * Real.tan (fBar * t)) (fun t ↦ -tauBar * Real.tan (fBar * t))
    (fun t ↦ hInit * Real.exp (tauBar * t) / Real.cos (fBar * t))).mpr hode
  rw [show (fun x y t ↦ 0 + -fBar * Real.tan (fBar * t) * x +
      -tauBar * Real.tan (fBar * t) * y) = u from by ext x y t; simp only [u]; ring] at hsol
  refine ⟨fun x y ↦ by simp [u, v, h], fun x y ↦ ?_, hsol⟩
  rw [show (fun a b ↦ u a b 0) = condVI_u₀ from by ext a b; simp [u],
    show (fun a b ↦ v a b 0) = condVI_v₀ fBar tauBar from (condVI_v₀_def fBar tauBar).symm]
  exact vorticity_condVI fBar tauBar x y

/-- Exact shallow-water solution for Condition VI on the symmetric finite-escape interval
`(-π / (2 * |fBar|), π / (2 * |fBar|))` when `fBar ≠ 0`. -/
theorem thm6_anticyclonic_finite_escape_v {F fBar tauBar hInit : ℝ} (hf : fBar ≠ 0) :
    let T : Set ℝ := Set.Ioo (-(Real.pi / (2 * |fBar|))) (Real.pi / (2 * |fBar|))
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
      -fBar * x * Real.tan (fBar * t) - tauBar * y * Real.tan (fBar * t)
    let v : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ -fBar * x - tauBar * y
    let h : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)
    0 < Real.pi / (2 * |fBar|) ∧ (0 : ℝ) ∈ T ∧
    (∀ x y, u x y 0 = condVI_u₀ x y ∧
      v x y 0 = condVI_v₀ fBar tauBar x y ∧ h x y 0 = condVI_h₀ hInit x y) ∧
    (∀ x y, vorticity (fun a b ↦ u a b 0) (fun a b ↦ v a b 0) x y = -fBar) ∧
    IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T u v h := by
  obtain ⟨hw, h0⟩ := zero_mem_escape_Ioo hf
  obtain ⟨hinit, hvort, hsol⟩ := thm6_anticyclonic_finite_escape_v_on F fBar tauBar hInit
    (fun _ ht ↦ cos_ne_zero_of_mem_escape_Ioo ht)
  exact ⟨hw, h0, hinit, hvort, hsol⟩

/-- Uniqueness of the repaired reduced ODE system for Condition VI on any order-connected domain
containing `0` where `cos (fBar * t) ≠ 0`, proved via `(x, y) ↔ (y, x)`, `fBar ↦ -fBar` duality
from `thm5_ode_unique`. -/
theorem thm6_ode_unique {fBar tauBar hInit : ℝ} {T' : Set ℝ} (hT : T'.OrdConnected)
    (h0 : (0 : ℝ) ∈ T') (hcos : ∀ t ∈ T', Real.cos (fBar * t) ≠ 0)
    {uTil₀ uTilx uTily hTil₀ : ℝ → ℝ}
    (hode : ∀ t ∈ T',
      HasDerivAt uTil₀ (-uTil₀ t * uTilx t - tauBar * uTil₀ t) t ∧
      HasDerivAt uTilx (-uTilx t ^ 2 + fBar * uTily t - fBar ^ 2 - tauBar * uTilx t) t ∧
      HasDerivAt uTily (-uTily t * uTilx t - tauBar * fBar) t ∧
      HasDerivAt hTil₀ (-hTil₀ t * uTilx t + tauBar * hTil₀ t) t)
    (hu0 : uTil₀ 0 = 0) (hux0 : uTilx 0 = 0) (huy0 : uTily 0 = 0) (hh0 : hTil₀ 0 = hInit) :
    ∀ t ∈ T', uTil₀ t = 0 ∧ uTilx t = -fBar * Real.tan (fBar * t) ∧
      uTily t = -tauBar * Real.tan (fBar * t) ∧
      hTil₀ t = hInit * Real.exp (tauBar * t) / Real.cos (fBar * t) := by
  have hres := thm5_ode_unique (fBar := -fBar) (tauBar := tauBar) (hInit := hInit) hT h0
    (fun t ht ↦ by simpa [neg_mul, Real.cos_neg] using hcos t ht)
    (fun t ht ↦ let ⟨h1, h2, h3, h4⟩ := hode t ht
      ⟨h1, h3.congr_deriv (by ring), h2.congr_deriv (by ring), h4⟩)
    hu0 huy0 hux0 hh0
  intro t ht
  obtain ⟨hu0t, huyt, huxt, hht⟩ := hres t ht
  simp only [neg_mul, Real.tan_neg, Real.cos_neg] at huyt huxt hht
  exact ⟨hu0t, by linarith, by linarith, hht⟩

/-- Uniqueness of Condition VI affine shallow-water solutions on any order-connected domain
containing `0` where `cos (fBar * t) ≠ 0`. -/
theorem thm6_anticyclonic_finite_escape_v_unique {F fBar tauBar hInit : ℝ} {T' : Set ℝ}
    (hT : T'.OrdConnected) (h0 : (0 : ℝ) ∈ T') (hcos : ∀ t ∈ T', Real.cos (fBar * t) ≠ 0)
    {uTil₀ uTilx uTily hTil₀ : ℝ → ℝ}
    (hsol : IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T'
      (fun x y t ↦ uTil₀ t + uTilx t * x + uTily t * y)
      (fun x y _ ↦ -fBar * x - tauBar * y) (fun _ _ t ↦ hTil₀ t))
    (hu0 : uTil₀ 0 = 0) (hux0 : uTilx 0 = 0) (huy0 : uTily 0 = 0) (hh0 : hTil₀ 0 = hInit) :
    ∀ t ∈ T', uTil₀ t = 0 ∧ uTilx t = -fBar * Real.tan (fBar * t) ∧
      uTily t = -tauBar * Real.tan (fBar * t) ∧
      hTil₀ t = hInit * Real.exp (tauBar * t) / Real.cos (fBar * t) :=
  thm6_ode_unique hT h0 hcos
    ((swe_iff_ode_tan_v F fBar tauBar T' uTil₀ uTilx uTily hTil₀).mp hsol)
    hu0 hux0 huy0 hh0

/-- Theorem 6 (`thm:anticyclonic_finite_escape_v`) via ADM series: unconditionally from `IsADMSeq`
for Condition VI and `fBar ≠ 0`, on `T = (-π / (2 * |fBar|), π / (2 * |fBar|))` all three ADM
series converge pointwise, match the closed-form finite-escape solution and anticyclonic initial
vorticity `-fBar`, and satisfy `IsSWESolutionOn` on `T`. -/
theorem thm6_anticyclonic_finite_escape_v_adm {F fBar tauBar hInit : ℝ} (hf : fBar ≠ 0)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0)
      condVI_u₀ (condVI_v₀ fBar tauBar) (condVI_h₀ hInit) uSeq vSeq hSeq) :
    let T : Set ℝ := Set.Ioo (-(Real.pi / (2 * |fBar|))) (Real.pi / (2 * |fBar|))
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, uSeq n x y t
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, vSeq n x y t
    let h : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, hSeq n x y t
    0 < Real.pi / (2 * |fBar|) ∧ (0 : ℝ) ∈ T ∧
    (∀ x y t, t ∈ T →
      Summable (fun n ↦ uSeq n x y t) ∧
      Summable (fun n ↦ vSeq n x y t) ∧
      Summable (fun n ↦ hSeq n x y t)) ∧
    (∀ t ∈ T, ∀ x y,
      u x y t = -fBar * x * Real.tan (fBar * t) - tauBar * y * Real.tan (fBar * t) ∧
      v x y t = -fBar * x - tauBar * y ∧
      h x y t = hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)) ∧
    (∀ x y, vorticity (fun a b ↦ u a b 0) (fun a b ↦ v a b 0) x y = -fBar) ∧
    IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T u v h := by
  intro T u v h
  have hic := condVI_satisfies_tan_v_ic fBar tauBar hInit
  obtain ⟨A, Ax, Ay, C, hinit, hrec, hv0_seq, hv_pos, hu_seq, hh_seq⟩ :=
    admSeq_tan_v_coeffs hadm hic.1 hic.2.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1
      hic.2.2.2.2.2.1 hic.2.2.2.2.2.2.1 hic.2.2.2.2.2.2.2
  have hinit0 : A 0 = 0 ∧ Ay 0 = 0 ∧ Ax 0 = 0 ∧ C 0 = hInit :=
    ⟨by simpa using hinit.1, by simp [hinit.2.2.1, condVI_u₀_def],
      by simp [hinit.2.1, condVI_u₀_def], by simpa using hinit.2.2.2⟩
  have hseries := tanUODECoeffRec_hasSum_on_escape (neg_ne_zero.mpr hf) hinit0 hrec
  have hu_hasSum : ∀ x y t, t ∈ T →
      HasSum (fun n ↦ uSeq n x y t)
        (-fBar * x * Real.tan (fBar * t) - tauBar * y * Real.tan (fBar * t)) := by
    intro x y t ht
    have ht' : t ∈ Set.Ioo (-(Real.pi / (2 * |-fBar|))) (Real.pi / (2 * |-fBar|)) := by
      simpa [T, abs_neg] using ht
    obtain ⟨hA, hAy, hAx, _⟩ := hseries t ht'
    have hcomb : HasSum (fun n ↦ uSeq n x y t)
        (0 + (- -fBar * Real.tan (-fBar * t) * x + tauBar * Real.tan (-fBar * t) * y)) :=
      (hA.add ((hAx.mul_right x).add (hAy.mul_right y))).congr_fun fun n ↦ by
        rw [hu_seq]; ring
    rwa [show (0 + (- -fBar * Real.tan (-fBar * t) * x + tauBar * Real.tan (-fBar * t) * y) : ℝ) =
        -fBar * x * Real.tan (fBar * t) - tauBar * y * Real.tan (fBar * t) by
      simp only [neg_mul, Real.tan_neg]; ring] at hcomb
  have hh_hasSum : ∀ x y t, t ∈ T →
      HasSum (fun n ↦ hSeq n x y t) (hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)) := by
    intro x y t ht
    have ht' : t ∈ Set.Ioo (-(Real.pi / (2 * |-fBar|))) (Real.pi / (2 * |-fBar|)) := by
      simpa [T, abs_neg] using ht
    have hc := (hseries t ht').2.2.2.congr_fun fun n ↦ hh_seq n x y t
    simpa only [neg_mul, Real.cos_neg] using hc
  have hv_hasSum : ∀ x y t, HasSum (fun n ↦ vSeq n x y t) (-fBar * x - tauBar * y) := by
    intro x y t
    rw [← hv0_seq x y t]
    exact hasSum_single 0 fun n hn ↦ hv_pos n (Nat.pos_of_ne_zero hn) x y t
  have hu_eq : ∀ t ∈ T, ∀ x y,
      u x y t = -fBar * x * Real.tan (fBar * t) - tauBar * y * Real.tan (fBar * t) :=
    fun t ht x y ↦ (hu_hasSum x y t ht).tsum_eq
  have hv_eq : ∀ t ∈ T, ∀ x y, v x y t = -fBar * x - tauBar * y :=
    fun t _ x y ↦ (hv_hasSum x y t).tsum_eq
  have hh_eq : ∀ t ∈ T, ∀ x y, h x y t = hInit * Real.exp (tauBar * t) / Real.cos (fBar * t) :=
    fun t ht x y ↦ (hh_hasSum x y t ht).tsum_eq
  obtain ⟨hw, h0T, _, hvort_exact, hsol_exact⟩ :=
    thm6_anticyclonic_finite_escape_v (F := F) (tauBar := tauBar) (hInit := hInit) hf
  have hsol : IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T u v h :=
    isSWESolutionOn_congr_open isOpen_Ioo
      (fun t ht x y ↦ (hu_eq t ht x y).symm)
      (fun t ht x y ↦ (hv_eq t ht x y).symm)
      (fun t ht x y ↦ (hh_eq t ht x y).symm) hsol_exact
  have hvort : ∀ x y, vorticity (fun a b ↦ u a b 0) (fun a b ↦ v a b 0) x y = -fBar := by
    intro x y
    rw [show (fun a b ↦ u a b 0) = fun a b ↦
          -fBar * a * Real.tan (fBar * 0) - tauBar * b * Real.tan (fBar * 0) from
        funext fun a ↦ funext fun b ↦ hu_eq 0 h0T a b,
      show (fun a b ↦ v a b 0) = fun a b ↦ -fBar * a - tauBar * b from
        funext fun a ↦ funext fun b ↦ hv_eq 0 h0T a b]
    exact hvort_exact x y
  exact ⟨hw, h0T,
    fun x y t ht ↦ ⟨(hu_hasSum x y t ht).summable, (hv_hasSum x y t).summable,
      (hh_hasSum x y t ht).summable⟩,
    fun t ht x y ↦ ⟨hu_eq t ht x y, hv_eq t ht x y, hh_eq t ht x y⟩,
    hvort, hsol⟩

/-- Finite-escape blowup for Condition VI: the interval `(-π / (2 * |fBar|), π / (2 * |fBar|))`
has positive half-width and non-vanishing cosine, while `|tan (fBar * t)|`, `|u(x, y, t)|` (for
`fBar * x + tauBar * y ≠ 0`), and `|h(x, y, t)|` (for `hInit ≠ 0`) diverge to `+∞` as `t`
approaches the escape time from below. -/
theorem thm6_finite_escape_blowup {fBar tauBar hInit : ℝ} (hf : fBar ≠ 0) :
    0 < Real.pi / (2 * |fBar|) ∧
    (∀ t ∈ Set.Ioo (-(Real.pi / (2 * |fBar|))) (Real.pi / (2 * |fBar|)),
      Real.cos (fBar * t) ≠ 0) ∧
    Tendsto (fun t ↦ |Real.tan (fBar * t)|) (𝓝[<] (Real.pi / (2 * |fBar|))) atTop ∧
    (hInit ≠ 0 → Tendsto (fun t ↦ |hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)|)
      (𝓝[<] (Real.pi / (2 * |fBar|))) atTop) ∧
    (∀ x y, fBar * x + tauBar * y ≠ 0 →
      Tendsto (fun t ↦ |-fBar * x * Real.tan (fBar * t) - tauBar * y * Real.tan (fBar * t)|)
        (𝓝[<] (Real.pi / (2 * |fBar|))) atTop) ∧
    (0 < fBar →
      Tendsto (fun t ↦ |Real.tan (fBar * t)|) (𝓝[<] (Real.pi / (2 * fBar))) atTop ∧
      (hInit ≠ 0 → Tendsto (fun t ↦ |hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)|)
        (𝓝[<] (Real.pi / (2 * fBar))) atTop)) := by
  have htan := tendsto_abs_tan_escape hf
  refine ⟨(zero_mem_escape_Ioo hf).1, fun _ ht ↦ cos_ne_zero_of_mem_escape_Ioo ht,
    htan, fun hh ↦ tendsto_abs_exp_div_cos_escape hf hh, fun x y hxy ↦ ?_, fun hpos ↦ ?_⟩
  · refine ((tendsto_const_nhds (x := |fBar * x + tauBar * y|)).pos_mul_atTop
      (abs_pos.mpr hxy) htan).congr fun t ↦ ?_
    rw [← abs_mul, ← abs_neg]; congr 1; ring
  · rw [show Real.pi / (2 * fBar) = Real.pi / (2 * |fBar|) by rw [abs_of_pos hpos]]
    exact ⟨htan, fun hh ↦ tendsto_abs_exp_div_cos_escape hf hh⟩

/-- ADM-series counterexample refuting the printed fourth ODE in `eq:ODE_tan_v` (`main.tex:772`)
of Theorem 4 (`thm:ADM_order_n_tan_v`): for `F = 1, fBar = 1, tauBar = 1, hInit = 1` under
Condition VI (`u₀ = 0`, `v₀(x,y) = -x - y`, `h₀ = 1`), the canonical ADM sequence `admSeq`
satisfies `IsADMSeq` and all hypotheses of Lemma 4 / Theorem 4, converges on
`T = (-π / 2, π / 2)` (`0 ∈ T`) to the `tan_v` ansatz with `uTilx t = -tan t` and
`hTil₀ t = exp t / cos t`, solves `IsSWESolutionOn` on `T`, and satisfies `HasDerivAt hTil₀ 1 0`
while `-hTil₀ 0 * uTilx 0 = 0 ≠ 1`. -/
theorem thm4_printed_ode_adm_counterexample :
    let u₀ := condVI_u₀; let v₀ := condVI_v₀ 1 1; let h₀ := condVI_h₀ 1
    let adm := admSeq 1 1 1 (fun _ _ ↦ 0) u₀ v₀ h₀
    let uSeq := fun n ↦ (adm n).1; let vSeq := fun n ↦ (adm n).2.1
    let hSeq := fun n ↦ (adm n).2.2
    let u := fun x y t ↦ ∑' n, uSeq n x y t; let v := fun x y t ↦ ∑' n, vSeq n x y t
    let h := fun x y t ↦ ∑' n, hSeq n x y t
    let T : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    let uTilx : ℝ → ℝ := fun t ↦ -Real.tan t
    let hTil₀ : ℝ → ℝ := fun t ↦ h 0 0 t
    (0 : ℝ) ∈ T ∧
    IsADMSeq 1 1 1 (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq ∧
    (∀ x y, v₀ x y = -1 * x - 1 * y) ∧
    ContDiff ℝ 2 (Function.uncurry u₀) ∧ ContDiff ℝ 1 (Function.uncurry h₀) ∧
    (∀ x y, dx (dx u₀) x y = 0) ∧ (∀ x y, dy (dy u₀) x y = 0) ∧
    (∀ x y, dx (dy u₀) x y = 0) ∧ (∀ x y, dx h₀ x y = 0) ∧ (∀ x y, dy h₀ x y = 0) ∧
    (∀ x y t, t ∈ T → Summable (fun n ↦ uSeq n x y t) ∧
      Summable (fun n ↦ vSeq n x y t) ∧ Summable (fun n ↦ hSeq n x y t)) ∧
    (∀ t ∈ T, ∀ x y, u x y t = uTilx t * x + uTilx t * y ∧ v x y t = -x - y ∧
      h x y t = hTil₀ t) ∧
    IsSWESolutionOn 1 1 1 (fun _ _ ↦ 0) T u v h ∧
    HasDerivAt hTil₀ 1 0 ∧ -hTil₀ 0 * uTilx 0 = 0 ∧ ¬ HasDerivAt hTil₀ (-hTil₀ 0 * uTilx 0) 0 := by
  intro u₀ v₀ h₀ adm uSeq vSeq hSeq u v h T uTilx hTil₀
  have hadm := isADMSeq_admSeq 1 1 1 (fun _ _ ↦ 0) u₀ v₀ h₀
  obtain ⟨hv, hcu, hch, hxx, hyy, hxy, hx, hy⟩ := condVI_satisfies_tan_v_ic 1 1 1
  obtain ⟨_, h0T', hsum, hvals, _, hsol⟩ :=
    thm6_anticyclonic_finite_escape_v_adm (F := 1) (fBar := 1) (tauBar := 1) (hInit := 1)
      one_ne_zero hadm
  have hT_eq : Set.Ioo (-(Real.pi / (2 * |(1 : ℝ)|))) (Real.pi / (2 * |(1 : ℝ)|)) = T := by
    simp [T]
  rw [hT_eq] at h0T' hsum hvals hsol
  have hh_eq : ∀ t ∈ T, hTil₀ t = Real.exp t / Real.cos t := fun t ht ↦ by
    simpa [hTil₀] using (hvals t ht 0 0).2.2
  have hev : hTil₀ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ Real.exp t / Real.cos t :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds h0T') hh_eq
  have hd_exp : HasDerivAt (fun t ↦ Real.exp t / Real.cos t) 1 0 := by
    simpa using (hasDerivAt_exp_div_cos (fBar := 1) (tauBar := 1) (hInit := 1)
      (t := 0) (by simp)).congr_deriv (by simp)
  have hd0 : HasDerivAt hTil₀ 1 0 := hd_exp.congr_of_eventuallyEq hev
  have h0_val : -hTil₀ 0 * uTilx 0 = 0 := by simp [uTilx]
  refine ⟨h0T', hadm, hv, hcu, hch, hxx, hyy, hxy, hx, hy, hsum, fun t ht x y ↦ ?_, hsol,
    hd0, h0_val, fun hb ↦ one_ne_zero (hd0.unique (by rwa [h0_val] at hb))⟩
  obtain ⟨hu_t, hv_t, hh_t⟩ := hvals t ht x y
  dsimp only at hu_t hv_t hh_t
  dsimp only [u, v, h, uSeq, vSeq, hSeq, adm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hu_t]; dsimp [uTilx]; ring
  · rw [hv_t]; ring
  · rw [hh_t, hh_eq t ht]; simp

/-! ### 4. Theorem 7: Exponentially Growing Free-Surface Height for Condition VII -/

private lemma integral_linear_pow_div_factorial (c t : ℝ) (n : ℕ) :
    ∫ s in (0 : ℝ)..t, c * ((c * s) ^ n / (n.factorial : ℝ)) =
      (c * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ (c * r) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (c * ((c * s) ^ n / (n.factorial : ℝ))) s := by
    intro s _
    refine (((hasDerivAt_pow (n + 1) (c * s)).comp s
      ((hasDerivAt_id' s).const_mul c)).div_const ((n + 1).factorial : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    field_simp [hfac, hn1]
  have hcont : Continuous (fun s : ℝ ↦ c * ((c * s) ^ n / (n.factorial : ℝ))) :=
    continuous_const.mul (((continuous_const.mul continuous_id).pow n).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp [zero_pow (Nat.succ_ne_zero n)]

private lemma affine_second_partials_zero (a b c : ℝ) :
    let f : ℝ → ℝ → ℝ := fun x y ↦ a + b * x + c * y
    ContDiff ℝ 2 (Function.uncurry f) ∧
    (∀ x y, dx (dx f) x y = 0) ∧ (∀ x y, dy (dy f) x y = 0) ∧
    (∀ x y, dx (dy f) x y = 0) := by
  intro f
  refine ⟨contDiff_affine a b c, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [show dx f = fun _ _ ↦ b from funext fun s ↦ funext (dx_affine a b c s), dx_const]
  · rw [show dy f = fun _ _ ↦ c from funext fun s ↦ funext (dy_affine a b c s), dy_const]
  · rw [show dy f = fun _ _ ↦ c from funext fun s ↦ funext (dy_affine a b c s), dx_const]

/-- Exact closed-form evaluation of every Adomian component `(u_n, v_n, h_n)` under Condition VII
with flat bottom topography `D = 0`. -/
theorem thm7_adm_components {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ∀ x y, u₀ x y = fBar * y - tauBar * x)
    (hv₀ : ∀ x y, v₀ x y = -fBar * x - tauBar * y)
    (hh₀ : ContDiff ℝ 1 (Function.uncurry h₀))
    (hh_x : ∀ x y, dx h₀ x y = 0) (hh_y : ∀ x y, dy h₀ x y = 0) :
    (∀ x y t, uSeq 0 x y t = fBar * y - tauBar * x) ∧
    (∀ n x y t, uSeq (n + 1) x y t = 0) ∧
    (∀ x y t, vSeq 0 x y t = -fBar * x - tauBar * y) ∧
    (∀ n x y t, vSeq (n + 1) x y t = 0) ∧
    (∀ n x y t, hSeq n x y t = h₀ 0 0 * ((2 * tauBar * t) ^ n / (n.factorial : ℝ))) := by
  have hv₀_aff : v₀ = fun x y ↦ 0 + (-fBar) * x + (-tauBar) * y := by ext x y; rw [hv₀]; ring
  have hu₀_aff : u₀ = fun x y ↦ 0 + (-tauBar) * x + fBar * y := by ext x y; rw [hu₀]; ring
  obtain ⟨hv_cd, hv_xx, hv_yy, hv_xy⟩ := affine_second_partials_zero 0 (-fBar) (-tauBar)
  obtain ⟨hu_cd, hu_xx, hu_yy, hu_xy⟩ := affine_second_partials_zero 0 (-tauBar) fBar
  rw [← hv₀_aff] at hv_cd hv_xx hv_yy hv_xy
  rw [← hu₀_aff] at hu_cd hu_xx hu_yy hu_xy
  have hl3 := (lemma3_partialDeriv_coeff_tan_u hadm hu₀ hv_cd hh₀ hv_xx hv_yy hv_xy hh_x hh_y).1
  have hl4 := (lemma4_partialDeriv_coeff_tan_v hadm hv₀ hu_cd hh₀ hu_xx hu_yy hu_xy hh_x hh_y).1
  have hrec := (isADMSeq_iff F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq).mp hadm
  have hh₀_const : ∀ x y, h₀ x y = h₀ 0 0 := eq_const_of_dx_dy_eq_zero hh₀ hh_x hh_y
  have hu0 : ∀ x y t, uSeq 0 x y t = fBar * y - tauBar * x :=
    fun x y t ↦ by rw [(hrec.1 x y t).1, hu₀]
  have hv0 : ∀ x y t, vSeq 0 x y t = -fBar * x - tauBar * y :=
    fun x y t ↦ by rw [(hrec.1 x y t).2.1, hv₀]
  have hu_succ : ∀ n x y t, uSeq (n + 1) x y t = 0 := fun n ↦ hl3 (n + 1) (Nat.succ_pos n)
  have hv_succ : ∀ n x y t, vSeq (n + 1) x y t = 0 := fun n ↦ hl4 (n + 1) (Nat.succ_pos n)
  have hh_eq : ∀ n x y t, hSeq n x y t = h₀ 0 0 * ((2 * tauBar * t) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero => intro x y t; simp [(hrec.1 x y t).2.2, hh₀_const]
    | succ n ih =>
      intro x y t
      rw [(hrec.2 n x y t).2.2]
      have hint_eq : ∀ s : ℝ,
          dx (fun x' y' ↦ adomianPoly uSeq hSeq n x' y' s) x y +
            dy (fun x' y' ↦ adomianPoly vSeq hSeq n x' y' s) x y +
            dx (fun x' y' ↦ uSeq n x' y' s * 0) x y +
            dy (fun x' y' ↦ vSeq n x' y' s * 0) x y =
          -(h₀ 0 0 * (2 * tauBar * ((2 * tauBar * s) ^ n / (n.factorial : ℝ)))) := by
        intro s
        set c := h₀ 0 0 * ((2 * tauBar * s) ^ n / (n.factorial : ℝ))
        have hsum_single (a : ℕ → ℝ → ℝ → ℝ → ℝ) (ha_succ : ∀ k x' y' r, a (k + 1) x' y' r = 0)
            (x' y' : ℝ) : adomianPoly a hSeq n x' y' s = a 0 x' y' s * c := by
          rw [adomianPoly_apply, Finset.sum_eq_single 0 (fun j _ hne ↦ by
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
              rw [ha_succ k x' y' s, zero_mul])
            (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hmem),
            Nat.sub_zero, ih]
        have hdx_ad : dx (fun x' y' ↦ adomianPoly uSeq hSeq n x' y' s) x y = -tauBar * c := by
          rw [show (fun x' y' ↦ adomianPoly uSeq hSeq n x' y' s) =
              fun x' y' ↦ 0 + (-tauBar * c) * x' + (fBar * c) * y' from by
            ext x' y'; rw [hsum_single uSeq hu_succ, hu0]; ring, dx_affine]
        have hdy_ad : dy (fun x' y' ↦ adomianPoly vSeq hSeq n x' y' s) x y = -tauBar * c := by
          rw [show (fun x' y' ↦ adomianPoly vSeq hSeq n x' y' s) =
              fun x' y' ↦ 0 + (-fBar * c) * x' + (-tauBar * c) * y' from by
            ext x' y'; rw [hsum_single vSeq hv_succ, hv0]; ring, dy_affine]
        simp_rw [mul_zero, dx_const, dy_const, add_zero, hdx_ad, hdy_ad]
        ring
      simp_rw [hint_eq, intervalIntegral.integral_neg, neg_neg]
      rw [intervalIntegral.integral_const_mul (h₀ 0 0), integral_linear_pow_div_factorial]
  exact ⟨hu0, hu_succ, hv0, hv_succ, hh_eq⟩

/-- Theorem 7 (`thm:theorem_exp_grow`): under Condition VII with flat bottom topography `D = 0`,
the ADM series converges everywhere globally to `u(x, y, t) = fBar * y - tauBar * x`,
`v(x, y, t) = -fBar * x - tauBar * y`, and `h(x, y, t) = exp (2 * tauBar * t) * h₀ 0 0`, which
satisfies `h'(t) = 2 * tauBar * h(t)` and the global shallow-water equations on `ℝ`. -/
theorem thm7_exp_grow {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ∀ x y, u₀ x y = fBar * y - tauBar * x)
    (hv₀ : ∀ x y, v₀ x y = -fBar * x - tauBar * y)
    (hh₀ : ContDiff ℝ 1 (Function.uncurry h₀))
    (hh_x : ∀ x y, dx h₀ x y = 0) (hh_y : ∀ x y, dy h₀ x y = 0) :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, uSeq n x y t
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, vSeq n x y t
    let h : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, hSeq n x y t
    (∀ x y t, Summable (fun n ↦ uSeq n x y t) ∧ Summable (fun n ↦ vSeq n x y t) ∧
      Summable (fun n ↦ hSeq n x y t)) ∧
    (∀ x y t, u x y t = fBar * y - tauBar * x ∧ v x y t = -fBar * x - tauBar * y ∧
      dx (fun a b ↦ h a b t) x y = 0 ∧ dy (fun a b ↦ h a b t) x y = 0) ∧
    (∀ x y t, h x y t = Real.exp (2 * tauBar * t) * h₀ 0 0) ∧
    (∀ t, HasDerivAt (fun s ↦ Real.exp (2 * tauBar * s) * h₀ 0 0)
      (2 * tauBar * (Real.exp (2 * tauBar * t) * h₀ 0 0)) t) ∧
    IsSWESolution F fBar tauBar (fun _ _ ↦ 0) u v h := by
  intro u v h
  obtain ⟨hu0, hu_succ, hv0, hv_succ, hh_eq⟩ :=
    thm7_adm_components hadm hu₀ hv₀ hh₀ hh_x hh_y
  have hs_single (a : ℕ → ℝ → ℝ → ℝ → ℝ) (ha : ∀ k x y t, a (k + 1) x y t = 0) (x y t : ℝ) :
      Summable (fun n ↦ a n x y t) :=
    (hasSum_single 0 fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact ha k x y t).summable
  have hu_eq : ∀ x y t, u x y t = fBar * y - tauBar * x := fun x y t ↦ by
    dsimp only [u]
    rw [tsum_eq_single 0 fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact hu_succ k x y t, hu0]
  have hv_eq : ∀ x y t, v x y t = -fBar * x - tauBar * y := fun x y t ↦ by
    dsimp only [v]
    rw [tsum_eq_single 0 fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact hv_succ k x y t, hv0]
  have hh_sum : ∀ x y t, h x y t = Real.exp (2 * tauBar * t) * h₀ 0 0 := fun x y t ↦ by
    dsimp only [h]
    simp_rw [hh_eq]
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, mul_comm]
  have hderiv : ∀ t, HasDerivAt (fun s ↦ Real.exp (2 * tauBar * s) * h₀ 0 0)
      (2 * tauBar * (Real.exp (2 * tauBar * t) * h₀ 0 0)) t := fun t ↦
    ((((hasDerivAt_id' t).const_mul (2 * tauBar)).exp).mul_const (h₀ 0 0)).congr_deriv (by ring)
  have hsol := (swe_iff_ode_tan_u F fBar tauBar Set.univ (fun _ ↦ 0) (fun _ ↦ -fBar)
    (fun _ ↦ -tauBar) (fun t ↦ Real.exp (2 * tauBar * t) * h₀ 0 0)).mpr fun t _ ↦
    ⟨(hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring),
      (hasDerivAt_const t (-fBar)).congr_deriv (by ring),
      (hasDerivAt_const t (-tauBar)).congr_deriv (by ring),
      (hderiv t).congr_deriv (by ring)⟩
  rw [show (fun x y (_ : ℝ) ↦ fBar * y - tauBar * x) = u from by
      ext x y t; exact (hu_eq x y t).symm,
    show (fun x y (_ : ℝ) ↦ 0 + (-fBar) * x + (-tauBar) * y) = v from by
      ext x y t; rw [hv_eq x y t]; ring,
    show (fun _ _ t ↦ Real.exp (2 * tauBar * t) * h₀ 0 0) = h from by
      ext x y t; exact (hh_sum x y t).symm, ← isSWESolution_iff] at hsol
  refine ⟨fun x y t ↦ ⟨hs_single uSeq hu_succ x y t, hs_single vSeq hv_succ x y t, by
      simp_rw [hh_eq]; exact (Real.summable_pow_div_factorial (2 * tauBar * t)).mul_left _⟩,
    fun x y t ↦ ⟨hu_eq x y t, hv_eq x y t, ?_, ?_⟩, hh_sum, hderiv, hsol⟩
  · rw [show (fun a b ↦ h a b t) = fun _ _ ↦ Real.exp (2 * tauBar * t) * h₀ 0 0 from by
      ext a b; exact hh_sum a b t, dx_const]
  · rw [show (fun a b ↦ h a b t) = fun _ _ ↦ Real.exp (2 * tauBar * t) * h₀ 0 0 from by
      ext a b; exact hh_sum a b t, dy_const]

/-- Direct instantiation of Theorem 7 (`thm:theorem_exp_grow`) for Condition VII
(`condVII_u₀`, `condVII_v₀`, `condVII_h₀`), including anticyclonic initial vorticity `-2 * fBar`. -/
theorem thm7_condVII (F fBar tauBar hInit : ℝ) {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0)
      (condVII_u₀ fBar tauBar) (condVII_v₀ fBar tauBar) (condVII_h₀ hInit) uSeq vSeq hSeq) :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, uSeq n x y t
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, vSeq n x y t
    let h : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, hSeq n x y t
    (∀ x y t, Summable (fun n ↦ uSeq n x y t) ∧ Summable (fun n ↦ vSeq n x y t) ∧
      Summable (fun n ↦ hSeq n x y t)) ∧
    (∀ x y t, u x y t = fBar * y - tauBar * x ∧ v x y t = -fBar * x - tauBar * y ∧
      h x y t = Real.exp (2 * tauBar * t) * hInit) ∧
    (∀ x y, vorticity (fun a b ↦ u a b 0) (fun a b ↦ v a b 0) x y = -2 * fBar) ∧
    IsSWESolution F fBar tauBar (fun _ _ ↦ 0) u v h := by
  intro u v h
  have hic := condVII_satisfies_tan_u_ic fBar tauBar hInit
  obtain ⟨hsum, hlin, hh_eq, _, hsol⟩ :=
    thm7_exp_grow hadm hic.1 (fun _ _ ↦ by simp) hic.2.2.1 hic.2.2.2.2.2.2.1 hic.2.2.2.2.2.2.2
  refine ⟨hsum, fun x y t ↦ ⟨(hlin x y t).1, (hlin x y t).2.1,
    by simpa only [condVII_h₀_apply] using hh_eq x y t⟩, fun x y ↦ ?_, hsol⟩
  rw [show (fun a b ↦ u a b 0) = condVII_u₀ fBar tauBar from
      funext fun a ↦ funext fun b ↦ by simpa only [condVII_u₀_apply] using (hlin a b 0).1,
    show (fun a b ↦ v a b 0) = condVII_v₀ fBar tauBar from
      funext fun a ↦ funext fun b ↦ by simpa only [condVII_v₀_apply] using (hlin a b 0).2.1]
  exact vorticity_condVII fBar tauBar x y

/-- Uniqueness for Condition VII exponential height growth: any spatially constant height `hTil₀`
solving the shallow-water equations alongside `u = fBar * y - tauBar * x`,
`v = -fBar * x - tauBar * y` on an order-connected domain `T` containing `0` satisfies
`hTil₀'(t) = 2 * tauBar * hTil₀(t)` and `hTil₀(t) = exp (2 * tauBar * t) * hTil₀(0)` on `T`. -/
theorem thm7_exp_grow_unique {F fBar tauBar : ℝ} {T : Set ℝ} (hT : T.OrdConnected)
    (h0 : (0 : ℝ) ∈ T) {hTil₀ : ℝ → ℝ}
    (hsol : IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T
      (fun x y _ ↦ fBar * y - tauBar * x)
      (fun x y _ ↦ -fBar * x - tauBar * y) (fun _ _ t ↦ hTil₀ t)) :
    ∀ t ∈ T, HasDerivAt hTil₀ (2 * tauBar * hTil₀ t) t ∧
      hTil₀ t = Real.exp (2 * tauBar * t) * hTil₀ 0 := by
  rw [show (fun x y (_ : ℝ) ↦ -fBar * x - tauBar * y) =
      fun x y (_ : ℝ) ↦ 0 + (-fBar) * x + (-tauBar) * y from by ext x y _; ring] at hsol
  have hode := (swe_iff_ode_tan_u F fBar tauBar T (fun _ ↦ 0) (fun _ ↦ -fBar)
    (fun _ ↦ -tauBar) hTil₀).mp hsol
  have hderiv : ∀ t ∈ T, HasDerivAt hTil₀ (2 * tauBar * hTil₀ t) t := fun t ht ↦
    (hode t ht).2.2.2.congr_deriv (by ring)
  have hdiff_zero : ∀ t ∈ T, hTil₀ t - Real.exp (2 * tauBar * t) * hTil₀ 0 = 0 :=
    eq_zero_of_hasDerivAt_linear hT h0 (a := fun _ ↦ 2 * tauBar) continuousOn_const
      (fun t ht ↦ ((hderiv t ht).fun_sub
        ((((hasDerivAt_id' t).const_mul (2 * tauBar)).exp).mul_const (hTil₀ 0))).congr_deriv
          (by ring))
      (by simp)
  exact fun t ht ↦ ⟨hderiv t ht, sub_eq_zero.mp (hdiff_zero t ht)⟩

/-! ### 5. Non-Vacuity Witnesses for Theorems 5–7 -/

/-- Non-degenerate joint-hypothesis witness for Theorem 5 (`thm5_anticyclonic_finite_escape_u_adm`
and `thm5_finite_escape_blowup`) under Condition V with `F = 1`, `fBar = 2`, `tauBar = 1`, and
`hInit = 3` (all nonzero). -/
theorem thm5_nonvacuous :
    let adm := admSeq 1 2 1 (fun _ _ ↦ 0) (condV_u₀ 2 1) condV_v₀ (condV_h₀ 3)
    let uSeq := fun n ↦ (adm n).1; let vSeq := fun n ↦ (adm n).2.1
    let hSeq := fun n ↦ (adm n).2.2
    let T : Set ℝ := Set.Ioo (-(Real.pi / (2 * |(2 : ℝ)|))) (Real.pi / (2 * |(2 : ℝ)|))
    ((1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (3 : ℝ) ≠ 0) ∧
    IsADMSeq 1 2 1 (fun _ _ ↦ 0) (condV_u₀ 2 1) condV_v₀ (condV_h₀ 3) uSeq vSeq hSeq ∧
    0 < Real.pi / (2 * |(2 : ℝ)|) ∧ (0 : ℝ) ∈ T ∧
    (∀ x y t, t ∈ T → Summable (fun n ↦ uSeq n x y t) ∧
      Summable (fun n ↦ vSeq n x y t) ∧ Summable (fun n ↦ hSeq n x y t)) ∧
    (∀ x y, vorticity (fun a b ↦ ∑' n, uSeq n a b 0) (fun a b ↦ ∑' n, vSeq n a b 0) x y =
      -(2 : ℝ)) ∧
    IsSWESolutionOn 1 2 1 (fun _ _ ↦ 0) T
      (fun x y t ↦ ∑' n, uSeq n x y t) (fun x y t ↦ ∑' n, vSeq n x y t)
      (fun x y t ↦ ∑' n, hSeq n x y t) := by
  intro adm uSeq vSeq hSeq T
  have hadm := isADMSeq_admSeq 1 2 1 (fun _ _ ↦ 0) (condV_u₀ 2 1) condV_v₀ (condV_h₀ 3)
  obtain ⟨hw, h0T, hsum, _, hvort, hsol⟩ :=
    thm5_anticyclonic_finite_escape_u_adm (F := 1) (fBar := 2) (tauBar := 1) (hInit := 3)
      (by norm_num) hadm
  exact ⟨by norm_num, hadm, hw, h0T, hsum, hvort, hsol⟩

/-- Non-degenerate joint-hypothesis witness for Theorem 6 (`thm6_anticyclonic_finite_escape_v_adm`
and `thm6_finite_escape_blowup`) under Condition VI with `F = 1`, `fBar = 2`, `tauBar = 1`, and
`hInit = 3` (all nonzero). -/
theorem thm6_nonvacuous :
    let adm := admSeq 1 2 1 (fun _ _ ↦ 0) condVI_u₀ (condVI_v₀ 2 1) (condVI_h₀ 3)
    let uSeq := fun n ↦ (adm n).1; let vSeq := fun n ↦ (adm n).2.1
    let hSeq := fun n ↦ (adm n).2.2
    let T : Set ℝ := Set.Ioo (-(Real.pi / (2 * |(2 : ℝ)|))) (Real.pi / (2 * |(2 : ℝ)|))
    ((1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (3 : ℝ) ≠ 0) ∧
    IsADMSeq 1 2 1 (fun _ _ ↦ 0) condVI_u₀ (condVI_v₀ 2 1) (condVI_h₀ 3) uSeq vSeq hSeq ∧
    0 < Real.pi / (2 * |(2 : ℝ)|) ∧ (0 : ℝ) ∈ T ∧
    (∀ x y t, t ∈ T → Summable (fun n ↦ uSeq n x y t) ∧
      Summable (fun n ↦ vSeq n x y t) ∧ Summable (fun n ↦ hSeq n x y t)) ∧
    (∀ x y, vorticity (fun a b ↦ ∑' n, uSeq n a b 0) (fun a b ↦ ∑' n, vSeq n a b 0) x y =
      -(2 : ℝ)) ∧
    IsSWESolutionOn 1 2 1 (fun _ _ ↦ 0) T
      (fun x y t ↦ ∑' n, uSeq n x y t) (fun x y t ↦ ∑' n, vSeq n x y t)
      (fun x y t ↦ ∑' n, hSeq n x y t) := by
  intro adm uSeq vSeq hSeq T
  have hadm := isADMSeq_admSeq 1 2 1 (fun _ _ ↦ 0) condVI_u₀ (condVI_v₀ 2 1) (condVI_h₀ 3)
  obtain ⟨hw, h0T, hsum, _, hvort, hsol⟩ :=
    thm6_anticyclonic_finite_escape_v_adm (F := 1) (fBar := 2) (tauBar := 1) (hInit := 3)
      (by norm_num) hadm
  exact ⟨by norm_num, hadm, hw, h0T, hsum, hvort, hsol⟩

/-- Non-degenerate joint-hypothesis witness for Theorem 7 (`thm7_exp_grow` and `thm7_condVII`)
under Condition VII with `F = 1`, `fBar = 2`, `tauBar = 1`, and `hInit = 3` (all nonzero). -/
theorem thm7_nonvacuous :
    let adm := admSeq 1 2 1 (fun _ _ ↦ 0) (condVII_u₀ 2 1) (condVII_v₀ 2 1) (condVII_h₀ 3)
    let uSeq := fun n ↦ (adm n).1; let vSeq := fun n ↦ (adm n).2.1
    let hSeq := fun n ↦ (adm n).2.2
    ((1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (3 : ℝ) ≠ 0) ∧
    IsADMSeq 1 2 1 (fun _ _ ↦ 0) (condVII_u₀ 2 1) (condVII_v₀ 2 1) (condVII_h₀ 3)
      uSeq vSeq hSeq ∧
    (∀ x y t, Summable (fun n ↦ uSeq n x y t) ∧
      Summable (fun n ↦ vSeq n x y t) ∧ Summable (fun n ↦ hSeq n x y t)) ∧
    (∀ x y t, (∑' n, uSeq n x y t) = 2 * y - 1 * x ∧
      (∑' n, vSeq n x y t) = -2 * x - 1 * y ∧
      (∑' n, hSeq n x y t) = Real.exp (2 * 1 * t) * 3) ∧
    (∀ x y, vorticity (fun a b ↦ ∑' n, uSeq n a b 0) (fun a b ↦ ∑' n, vSeq n a b 0) x y =
      -2 * (2 : ℝ)) ∧
    IsSWESolution 1 2 1 (fun _ _ ↦ 0)
      (fun x y t ↦ ∑' n, uSeq n x y t) (fun x y t ↦ ∑' n, vSeq n x y t)
      (fun x y t ↦ ∑' n, hSeq n x y t) := by
  intro adm uSeq vSeq hSeq
  have hadm :=
    isADMSeq_admSeq 1 2 1 (fun _ _ ↦ 0) (condVII_u₀ 2 1) (condVII_v₀ 2 1) (condVII_h₀ 3)
  obtain ⟨hsum, hlin, hvort, hsol⟩ := thm7_condVII 1 2 1 3 hadm
  exact ⟨by norm_num, hadm, hsum, hlin, hvort, hsol⟩

end Papers.arxiv_2304_14584
