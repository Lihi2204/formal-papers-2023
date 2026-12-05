module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Neishtadt, "On change of slow
   variables at crossing the separatrices", arXiv:2306.05765, https://arxiv.org/abs/2306.05765.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_05765.AveragedSteps
public import Papers.arxiv_2306_05765.PerturbedSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Explicit Averaged-ODE Trajectory Witnesses for Step (c) Linearization

Constructs smooth, globally invertible time-reparameterized trajectories `outerAvgTrajectory` and
`innerAvgTrajectory` solving the principal averaged ODEs `outerAvgField` and `innerAvgField` with
nonzero logarithmic period coefficient $a = 1 \neq 0$, establishing in Lean with standard Lean
axioms that the hypotheses of `outerAvgField_integral_eq`, `outerAvgZ_linearization`,
`innerAvgField_integral_eq`, and `innerAvgZ_linearization` are jointly inhabited on concrete
non-degenerate systems.

## Main declarations

- `Papers.arxiv_2306_05765.outerPeriodAntideriv`,
  `Papers.arxiv_2306_05765.outerPeriodTimeEquiv`: globally strictly monotone $C^1$ antiderivative
  of $-2 \ln h$ extended linearly outside $[1/16, 1/2]$ and its inverse order isomorphism.
- `Papers.arxiv_2306_05765.outerAvgTrajectory`, `Papers.arxiv_2306_05765.innerAvgTrajectory`:
  smooth solutions to `outerAvgField` and `innerAvgField` with $a = 1$, $b = 0$.
- `Papers.arxiv_2306_05765.outerAvgTrajectory_witness`: joint $a = 1$ `HasDerivAt` witness for
  `outerAvgField_integral_eq` and `outerAvgZ_linearization`.
- `Papers.arxiv_2306_05765.innerAvgTrajectory_witness`: joint $a = 1$ `HasDerivAt` witness for
  `innerAvgField_integral_eq` and `innerAvgZ_linearization`.

## Source correspondence

From `slow_jump.tex`:
- Section 3.2(a), 3.2(c): `outerAvgTrajectory`,
  `outerAvgTrajectory_witness`.
- Section 3.4(a), 3.4(c): `innerAvgTrajectory`,
  `innerAvgTrajectory_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_05765

open Filter Topology Set

section AveragedTrajectoryWitnesses

/-- Globally $C^1$ strictly increasing extension of $h \mapsto -2(h \ln h - h)$ from
$[1/16, 1/2]$ to $\mathbb{R}$, linear with constant slope outside $[1/16, 1/2]$. -/
noncomputable def outerPeriodAntideriv (h : ℝ) : ℝ :=
  if h < 1 / 16 then
    (-2 * ((1 / 16 : ℝ) * Real.log (1 / 16) - 1 / 16)) +
      (-2 * Real.log (1 / 16)) * (h - 1 / 16)
  else if h ≤ 1 / 2 then
    -2 * (h * Real.log h - h)
  else
    (-2 * ((1 / 2 : ℝ) * Real.log (1 / 2) - 1 / 2)) +
      (-2 * Real.log (1 / 2)) * (h - 1 / 2)

/-- Definitional equality for `outerPeriodAntideriv`. -/
lemma outerPeriodAntideriv_def :
    outerPeriodAntideriv = fun h ↦
      if h < 1 / 16 then
        (-2 * ((1 / 16 : ℝ) * Real.log (1 / 16) - 1 / 16)) +
          (-2 * Real.log (1 / 16)) * (h - 1 / 16)
      else if h ≤ 1 / 2 then
        -2 * (h * Real.log h - h)
      else
        (-2 * ((1 / 2 : ℝ) * Real.log (1 / 2) - 1 / 2)) +
          (-2 * Real.log (1 / 2)) * (h - 1 / 2) := by rfl

private noncomputable def outerPeriodAntiderivDeriv (h : ℝ) : ℝ :=
  if h < 1 / 16 then -2 * Real.log (1 / 16)
  else if h ≤ 1 / 2 then -2 * Real.log h
  else -2 * Real.log (1 / 2)

private lemma outerPeriodAntiderivDeriv_ge (h : ℝ) :
    2 * Real.log 2 ≤ outerPeriodAntiderivDeriv h := by
  have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog16 : Real.log (1 / 16 : ℝ) ≤ -Real.log 2 := by
    rw [← hlog2]
    exact Real.log_le_log (by norm_num) (by norm_num)
  unfold outerPeriodAntiderivDeriv
  split_ifs with h1 h2
  · linarith
  · have hle : Real.log h ≤ Real.log (1 / 2) :=
      Real.log_le_log (by linarith) h2
    linarith
  · linarith

private lemma outerPeriodAntideriv_eq_on {h : ℝ} (hlo : (1 / 16 : ℝ) ≤ h) (hhi : h ≤ 1 / 2) :
    outerPeriodAntideriv h = -2 * (h * Real.log h - h) := by
  unfold outerPeriodAntideriv
  split_ifs <;> linarith

private lemma outerPeriodAntiderivDeriv_eq_on {h : ℝ} (hlo : (1 / 16 : ℝ) ≤ h) (hhi : h ≤ 1 / 2) :
    outerPeriodAntiderivDeriv h = -2 * Real.log h := by
  unfold outerPeriodAntiderivDeriv
  split_ifs <;> linarith

private lemma outerPeriodAntideriv_eq_lt {h : ℝ} (hlt : h < 1 / 16) :
    outerPeriodAntideriv h =
      (-2 * ((1 / 16 : ℝ) * Real.log (1 / 16) - 1 / 16)) +
        (-2 * Real.log (1 / 16)) * (h - 1 / 16) := by
  unfold outerPeriodAntideriv
  split_ifs <;> linarith

private lemma outerPeriodAntideriv_eq_gt {h : ℝ} (hgt : (1 / 2 : ℝ) < h) :
    outerPeriodAntideriv h =
      (-2 * ((1 / 2 : ℝ) * Real.log (1 / 2) - 1 / 2)) +
        (-2 * Real.log (1 / 2)) * (h - 1 / 2) := by
  unfold outerPeriodAntideriv
  split_ifs <;> linarith

private lemma hasDerivAt_negTwoMulLog {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -2 * (x * Real.log x - x)) (-2 * Real.log h) h := by
  have hd : HasDerivAt (fun x : ℝ ↦ x * Real.log x - x) (1 * Real.log h + h * h⁻¹ - 1) h :=
    ((hasDerivAt_id h).mul (Real.hasDerivAt_log hh)).sub (hasDerivAt_id h)
  refine (hd.const_mul (-2)).congr_deriv ?_
  rw [mul_inv_cancel₀ hh]
  ring

private lemma hasDerivAt_outerPeriodAntideriv (h : ℝ) :
    HasDerivAt outerPeriodAntideriv (outerPeriodAntiderivDeriv h) h := by
  rcases lt_trichotomy h (1 / 16 : ℝ) with hlt | rfl | hgt
  · have hlin : HasDerivAt (fun x : ℝ ↦
        (-2 * ((1 / 16 : ℝ) * Real.log (1 / 16) - 1 / 16)) +
          (-2 * Real.log (1 / 16)) * (x - 1 / 16)) (-2 * Real.log (1 / 16)) h :=
      ((hasDerivAt_const h _).add
        (((hasDerivAt_id h).sub_const _).const_mul (-2 * Real.log (1 / 16)))).congr_deriv
        (by ring)
    have hd_eq : outerPeriodAntiderivDeriv h = -2 * Real.log (1 / 16) := by
      unfold outerPeriodAntiderivDeriv
      split_ifs <;> linarith
    rw [hd_eq]
    exact hlin.congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun x hx ↦ outerPeriodAntideriv_eq_lt hx)
  · have hL : HasDerivWithinAt outerPeriodAntideriv (-2 * Real.log (1 / 16)) (Iic (1 / 16))
        (1 / 16) := by
      have hlin : HasDerivWithinAt (fun x : ℝ ↦
          (-2 * ((1 / 16 : ℝ) * Real.log (1 / 16) - 1 / 16)) +
            (-2 * Real.log (1 / 16)) * (x - 1 / 16)) (-2 * Real.log (1 / 16))
          (Iic (1 / 16)) (1 / 16) :=
        (((hasDerivWithinAt_const (1 / 16 : ℝ) (Iic (1 / 16)) _).add
          (((hasDerivWithinAt_id (1 / 16 : ℝ) (Iic (1 / 16))).sub_const _).const_mul
            (-2 * Real.log (1 / 16))))).congr_deriv (by ring)
      refine hlin.congr (fun x hx ↦ ?_) ?_
      · rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hlt
        · rw [outerPeriodAntideriv_eq_on le_rfl (by norm_num)]
          ring
        · exact outerPeriodAntideriv_eq_lt hlt
      · rw [outerPeriodAntideriv_eq_on le_rfl (by norm_num)]
        ring
    have hR : HasDerivWithinAt outerPeriodAntideriv (-2 * Real.log (1 / 16)) (Ici (1 / 16))
        (1 / 16) := by
      have hm := (hasDerivAt_negTwoMulLog (by norm_num : (1 / 16 : ℝ) ≠ 0)).hasDerivWithinAt
        (s := Ici (1 / 16))
      refine hm.congr_of_eventuallyEq_of_mem ?_ (by simp)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 16 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with x hx1 hx2
      exact outerPeriodAntideriv_eq_on (Set.mem_Ici.mp hx2) (Set.mem_Iio.mp hx1).le
    rw [outerPeriodAntiderivDeriv_eq_on le_rfl (by norm_num)]
    simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
  · rcases lt_trichotomy h (1 / 2 : ℝ) with hmid | rfl | htop
    · rw [outerPeriodAntiderivDeriv_eq_on hgt.le hmid.le]
      refine (hasDerivAt_negTwoMulLog (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hmid] with x hx
      exact outerPeriodAntideriv_eq_on hx.1.le hx.2.le
    · have hL : HasDerivWithinAt outerPeriodAntideriv (-2 * Real.log (1 / 2)) (Iic (1 / 2))
          (1 / 2) := by
        have hm := (hasDerivAt_negTwoMulLog (by norm_num : (1 / 2 : ℝ) ≠ 0)).hasDerivWithinAt
          (s := Iic (1 / 2))
        refine hm.congr_of_eventuallyEq_of_mem ?_ (by simp)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 16 : ℝ) < 1 / 2)),
          self_mem_nhdsWithin] with x hx1 hx2
        exact outerPeriodAntideriv_eq_on (Set.mem_Ioi.mp hx1).le (Set.mem_Iic.mp hx2)
      have hR : HasDerivWithinAt outerPeriodAntideriv (-2 * Real.log (1 / 2)) (Ici (1 / 2))
          (1 / 2) := by
        have hlin : HasDerivWithinAt (fun x : ℝ ↦
            (-2 * ((1 / 2 : ℝ) * Real.log (1 / 2) - 1 / 2)) +
              (-2 * Real.log (1 / 2)) * (x - 1 / 2)) (-2 * Real.log (1 / 2))
            (Ici (1 / 2)) (1 / 2) :=
          (((hasDerivWithinAt_const (1 / 2 : ℝ) (Ici (1 / 2)) _).add
            (((hasDerivWithinAt_id (1 / 2 : ℝ) (Ici (1 / 2))).sub_const _).const_mul
              (-2 * Real.log (1 / 2))))).congr_deriv (by ring)
        refine hlin.congr (fun x hx ↦ ?_) ?_
        · rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hgt'
          · rw [outerPeriodAntideriv_eq_on (by norm_num) le_rfl]
            ring
          · exact outerPeriodAntideriv_eq_gt hgt'
        · rw [outerPeriodAntideriv_eq_on (by norm_num) le_rfl]
          ring
      rw [outerPeriodAntiderivDeriv_eq_on (by norm_num) le_rfl]
      simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
    · have hlin : HasDerivAt (fun x : ℝ ↦
          (-2 * ((1 / 2 : ℝ) * Real.log (1 / 2) - 1 / 2)) +
            (-2 * Real.log (1 / 2)) * (x - 1 / 2)) (-2 * Real.log (1 / 2)) h :=
        ((hasDerivAt_const h _).add
          (((hasDerivAt_id h).sub_const _).const_mul (-2 * Real.log (1 / 2)))).congr_deriv
          (by ring)
      have hd_eq : outerPeriodAntiderivDeriv h = -2 * Real.log (1 / 2) := by
        unfold outerPeriodAntiderivDeriv
        split_ifs <;> linarith
      rw [hd_eq]
      exact hlin.congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds htop) fun x hx ↦ outerPeriodAntideriv_eq_gt hx)

private lemma outerPeriodAntideriv_strictMono : StrictMono outerPeriodAntideriv := by
  refine strictMono_of_deriv_pos fun h ↦ ?_
  rw [(hasDerivAt_outerPeriodAntideriv h).deriv]
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    (outerPeriodAntiderivDeriv_ge h)

private lemma outerPeriodAntideriv_surjective : Function.Surjective outerPeriodAntideriv := by
  intro y
  have hcont : Continuous outerPeriodAntideriv :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_outerPeriodAntideriv x).continuousAt
  have hm : (0 : ℝ) < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hslope_hi : 2 * Real.log 2 ≤ -2 * Real.log (1 / 2) := by
    rw [one_div, Real.log_inv]; linarith
  have hslope_lo : 2 * Real.log 2 ≤ -2 * Real.log (1 / 16) := by
    have hd : outerPeriodAntiderivDeriv 0 = -2 * Real.log (1 / 16) := by
      unfold outerPeriodAntiderivDeriv
      split_ifs <;> linarith
    exact (outerPeriodAntiderivDeriv_ge 0).trans_eq hd
  let a : ℝ := min (1 / 16 - 1)
    (1 / 16 + (y - outerPeriodAntideriv (1 / 16)) / (2 * Real.log 2) - 1)
  let b : ℝ := max (1 / 2 + 1)
    (1 / 2 + (y - outerPeriodAntideriv (1 / 2)) / (2 * Real.log 2) + 1)
  have ha_lt : a < 1 / 16 := min_lt_of_left_lt (by norm_num)
  have hb_gt : (1 / 2 : ℝ) < b := lt_max_of_lt_left (by norm_num)
  have hfa : outerPeriodAntideriv a ≤ y := by
    have ha_expr : outerPeriodAntideriv a = outerPeriodAntideriv (1 / 16) +
        (-2 * Real.log (1 / 16)) * (a - 1 / 16) := by
      rw [outerPeriodAntideriv_eq_lt ha_lt, outerPeriodAntideriv_eq_on le_rfl (by norm_num)]
    have ha_le : a ≤ 1 / 16 + (y - outerPeriodAntideriv (1 / 16)) / (2 * Real.log 2) - 1 :=
      min_le_right _ _
    have ha_step : (2 * Real.log 2) * (a - 1 / 16) ≤ y - outerPeriodAntideriv (1 / 16) := by
      have := mul_le_mul_of_nonneg_left ha_le hm.le
      rw [mul_sub, mul_add, mul_div_cancel₀ _ hm.ne'] at this
      linarith
    have hmul : (-2 * Real.log (1 / 16)) * (a - 1 / 16) ≤ (2 * Real.log 2) * (a - 1 / 16) :=
      mul_le_mul_of_nonpos_right hslope_lo (sub_neg.mpr ha_lt).le
    linarith
  have hfb : y ≤ outerPeriodAntideriv b := by
    have hb_expr : outerPeriodAntideriv b = outerPeriodAntideriv (1 / 2) +
        (-2 * Real.log (1 / 2)) * (b - 1 / 2) := by
      rw [outerPeriodAntideriv_eq_gt hb_gt, outerPeriodAntideriv_eq_on (by norm_num) le_rfl]
    have hb_ge : 1 / 2 + (y - outerPeriodAntideriv (1 / 2)) / (2 * Real.log 2) + 1 ≤ b :=
      le_max_right _ _
    have hb_step : y - outerPeriodAntideriv (1 / 2) ≤ (2 * Real.log 2) * (b - 1 / 2) := by
      have := mul_le_mul_of_nonneg_left hb_ge hm.le
      rw [mul_add, mul_add, mul_div_cancel₀ _ hm.ne'] at this
      linarith
    have hmul : (2 * Real.log 2) * (b - 1 / 2) ≤ (-2 * Real.log (1 / 2)) * (b - 1 / 2) :=
      mul_le_mul_of_nonneg_right hslope_hi (sub_pos.mpr hb_gt).le
    linarith
  have hab : a ≤ b := by linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hfa, hfb⟩
  exact ⟨x, hx⟩

/-- Order isomorphism `ℝ ≃o ℝ` inverting `outerPeriodAntideriv`. -/
noncomputable def outerPeriodTimeEquiv : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective outerPeriodAntideriv outerPeriodAntideriv_strictMono
    outerPeriodAntideriv_surjective

/-- Forward evaluation of `outerPeriodTimeEquiv`. -/
@[simp, grind =]
lemma outerPeriodTimeEquiv_apply (x : ℝ) :
    outerPeriodTimeEquiv x = outerPeriodAntideriv x := by rfl

private lemma hasDerivAt_outerPeriodTimeEquiv_symm (y : ℝ) :
    HasDerivAt outerPeriodTimeEquiv.symm
      (outerPeriodAntiderivDeriv (outerPeriodTimeEquiv.symm y))⁻¹ y := by
  have hcont : ContinuousAt outerPeriodTimeEquiv.symm y :=
    outerPeriodTimeEquiv.symm.continuous.continuousAt
  have hne : outerPeriodAntiderivDeriv (outerPeriodTimeEquiv.symm y) ≠ 0 :=
    (lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
      (outerPeriodAntiderivDeriv_ge _)).ne'
  exact HasDerivAt.of_local_left_inverse hcont
    (hasDerivAt_outerPeriodAntideriv (outerPeriodTimeEquiv.symm y)) hne
    (Eventually.of_forall fun u ↦ outerPeriodTimeEquiv.apply_symm_apply u)

/-- Smooth trajectory solving `outerAvgField ε 1 0 Θ₃ fzC A₃` for $a = 1 \neq 0$, $b_3 = 0$,
and initial energy `hN ∈ [1/16, 1/2]` at $t = 0$. -/
noncomputable def outerAvgTrajectory {d : ℕ} (ε Θ₃ hN : ℝ)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ × EuclideanSpace ℝ (Fin d) :=
  let h := outerPeriodTimeEquiv.symm (outerPeriodAntideriv hN - ε * Θ₃ * t)
  (h, outerStepA 1 0 Θ₃ fzC A₃ h)

/-- Definitional equality for `outerAvgTrajectory`. -/
lemma outerAvgTrajectory_def {d : ℕ} (ε Θ₃ hN : ℝ)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) :
    outerAvgTrajectory ε Θ₃ hN fzC A₃ = fun t ↦
      let h := outerPeriodTimeEquiv.symm (outerPeriodAntideriv hN - ε * Θ₃ * t)
      (h, outerStepA 1 0 Θ₃ fzC A₃ h) := by rfl

/-- First (energy) coordinate of `outerAvgTrajectory`. -/
@[simp, grind =]
lemma outerAvgTrajectory_fst {d : ℕ} (ε Θ₃ hN : ℝ)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (outerAvgTrajectory ε Θ₃ hN fzC A₃ t).1 =
      outerPeriodTimeEquiv.symm (outerPeriodAntideriv hN - ε * Θ₃ * t) := by rfl

/-- Second (slow-variable) coordinate of `outerAvgTrajectory`. -/
@[simp, grind =]
lemma outerAvgTrajectory_snd {d : ℕ} (ε Θ₃ hN : ℝ)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (outerAvgTrajectory ε Θ₃ hN fzC A₃ t).2 =
      outerStepA 1 0 Θ₃ fzC A₃ (outerAvgTrajectory ε Θ₃ hN fzC A₃ t).1 := by rfl

/-- Smooth trajectory solving `innerAvgField ε 1 0 Θᵢ fzC Aᵢ` for $a = 1 \neq 0$, $b_i = 0$,
and initial energy `hN ∈ [-1/2, -1/16]` at $t = 0$. -/
noncomputable def innerAvgTrajectory {d : ℕ} (ε Θᵢ hN : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ × EuclideanSpace ℝ (Fin d) :=
  let h := -outerPeriodTimeEquiv.symm (outerPeriodAntideriv (-hN) + 2 * ε * Θᵢ * t)
  (h, innerStepA 1 0 Θᵢ fzC Aᵢ h)

/-- Definitional equality for `innerAvgTrajectory`. -/
lemma innerAvgTrajectory_def {d : ℕ} (ε Θᵢ hN : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) :
    innerAvgTrajectory ε Θᵢ hN fzC Aᵢ = fun t ↦
      let h := -outerPeriodTimeEquiv.symm (outerPeriodAntideriv (-hN) + 2 * ε * Θᵢ * t)
      (h, innerStepA 1 0 Θᵢ fzC Aᵢ h) := by rfl

/-- First (energy) coordinate of `innerAvgTrajectory`. -/
@[simp, grind =]
lemma innerAvgTrajectory_fst {d : ℕ} (ε Θᵢ hN : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (innerAvgTrajectory ε Θᵢ hN fzC Aᵢ t).1 =
      -outerPeriodTimeEquiv.symm (outerPeriodAntideriv (-hN) + 2 * ε * Θᵢ * t) := by rfl

/-- Second (slow-variable) coordinate of `innerAvgTrajectory`. -/
@[simp, grind =]
lemma innerAvgTrajectory_snd {d : ℕ} (ε Θᵢ hN : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (innerAvgTrajectory ε Θᵢ hN fzC Aᵢ t).2 =
      innerStepA 1 0 Θᵢ fzC Aᵢ (innerAvgTrajectory ε Θᵢ hN fzC Aᵢ t).1 := by rfl

private lemma outerAvgTrajectory_hasDerivAt {d : ℕ} {ε Θ₃ hN : ℝ} (hΘ₃ : Θ₃ ≠ 0)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (hlo : (1 / 16 : ℝ) ≤ (outerAvgTrajectory ε Θ₃ hN fzC A₃ t).1)
    (hhi : (outerAvgTrajectory ε Θ₃ hN fzC A₃ t).1 ≤ 1 / 2) :
    HasDerivAt (outerAvgTrajectory ε Θ₃ hN fzC A₃)
      (outerAvgField ε 1 0 Θ₃ fzC A₃ (outerAvgTrajectory ε Θ₃ hN fzC A₃ t)) t := by
  let hfun : ℝ → ℝ := fun s ↦ outerPeriodTimeEquiv.symm (outerPeriodAntideriv hN - ε * Θ₃ * s)
  have hlo' : (1 / 16 : ℝ) ≤ hfun t := by
    change (1 / 16 : ℝ) ≤ (outerAvgTrajectory ε Θ₃ hN fzC A₃ t).1
    exact hlo
  have hhi' : hfun t ≤ 1 / 2 := by
    change (outerAvgTrajectory ε Θ₃ hN fzC A₃ t).1 ≤ 1 / 2
    exact hhi
  have hh_pos : 0 < hfun t := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ outerPeriodAntideriv hN - ε * Θ₃ * s) (-ε * Θ₃) t :=
    ((hasDerivAt_const t (outerPeriodAntideriv hN)).sub
      ((hasDerivAt_id t).const_mul (ε * Θ₃))).congr_deriv (by ring)
  have hh_deriv : HasDerivAt hfun (-ε * Θ₃ / approxPeriod (2 * 1) 0 (hfun t)) t := by
    have hc := (hasDerivAt_outerPeriodTimeEquiv_symm (outerPeriodAntideriv hN - ε * Θ₃ * t)).comp
      t hlin
    refine hc.congr_deriv ?_
    change (outerPeriodAntiderivDeriv (hfun t))⁻¹ * (-ε * Θ₃) =
      -ε * Θ₃ / approxPeriod (2 * 1) 0 (hfun t)
    rw [outerPeriodAntiderivDeriv_eq_on hlo' hhi', approxPeriod_of_pos (2 * 1) 0 hh_pos]
    ring
  have hz_deriv : HasDerivAt (fun s ↦ outerStepA 1 0 Θ₃ fzC A₃ (hfun s))
      (ε • (fzC + (1 / approxPeriod (2 * 1) 0 (hfun t)) • A₃)) t := by
    have hc := (hasDerivAt_outerStepA 1 0 Θ₃ fzC A₃ hh_pos).scomp t hh_deriv
    refine hc.congr_deriv ?_
    have hper : approxPeriod 2 0 (hfun t) ≠ 0 := by
      rw [approxPeriod_of_pos 2 0 hh_pos]
      have hlog : Real.log (hfun t) ≤ Real.log (1 / 2) := Real.log_le_log hh_pos hhi'
      have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mul_one]
    field_simp [hΘ₃, hper]
  rw [outerAvgTrajectory_def, outerAvgField_apply]
  exact hh_deriv.prodMk hz_deriv

private lemma innerAvgTrajectory_hasDerivAt {d : ℕ} {ε Θᵢ hN : ℝ} (hΘᵢ : Θᵢ ≠ 0)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (hlo : (1 / 16 : ℝ) ≤ -(innerAvgTrajectory ε Θᵢ hN fzC Aᵢ t).1)
    (hhi : -(innerAvgTrajectory ε Θᵢ hN fzC Aᵢ t).1 ≤ 1 / 2) :
    HasDerivAt (innerAvgTrajectory ε Θᵢ hN fzC Aᵢ)
      (innerAvgField ε 1 0 Θᵢ fzC Aᵢ (innerAvgTrajectory ε Θᵢ hN fzC Aᵢ t)) t := by
  let yfun : ℝ → ℝ := fun s ↦
    outerPeriodTimeEquiv.symm (outerPeriodAntideriv (-hN) + 2 * ε * Θᵢ * s)
  let hfun : ℝ → ℝ := fun s ↦ -yfun s
  have hy_lo : (1 / 16 : ℝ) ≤ yfun t := by
    have hfst : -(innerAvgTrajectory ε Θᵢ hN fzC Aᵢ t).1 = yfun t := by
      rw [innerAvgTrajectory_fst, neg_neg]
    linarith
  have hy_hi : yfun t ≤ 1 / 2 := by
    have hfst : -(innerAvgTrajectory ε Θᵢ hN fzC Aᵢ t).1 = yfun t := by
      rw [innerAvgTrajectory_fst, neg_neg]
    linarith
  have hy_pos : 0 < yfun t := by linarith
  have hh_neg : hfun t < 0 := neg_lt_zero.mpr hy_pos
  have hlin : HasDerivAt (fun s : ℝ ↦ outerPeriodAntideriv (-hN) + 2 * ε * Θᵢ * s)
      (2 * ε * Θᵢ) t :=
    ((hasDerivAt_const t (outerPeriodAntideriv (-hN))).add
      ((hasDerivAt_id t).const_mul (2 * ε * Θᵢ))).congr_deriv (by ring)
  have hy_deriv : HasDerivAt yfun ((2 * ε * Θᵢ) / (-2 * Real.log (yfun t))) t := by
    have hc :=
      (hasDerivAt_outerPeriodTimeEquiv_symm (outerPeriodAntideriv (-hN) + 2 * ε * Θᵢ * t)).comp
        t hlin
    refine hc.congr_deriv ?_
    change (outerPeriodAntiderivDeriv (yfun t))⁻¹ * (2 * ε * Θᵢ) =
      2 * ε * Θᵢ / (-2 * Real.log (yfun t))
    rw [outerPeriodAntiderivDeriv_eq_on hy_lo hy_hi]
    ring
  have hh_deriv : HasDerivAt hfun (-ε * Θᵢ / approxPeriod 1 0 (hfun t)) t := by
    refine hy_deriv.neg.congr_deriv ?_
    rw [approxPeriod_of_neg 1 0 hh_neg]
    simp only [hfun, neg_neg]
    ring
  have hz_deriv : HasDerivAt (fun s ↦ innerStepA 1 0 Θᵢ fzC Aᵢ (hfun s))
      (ε • (fzC + (1 / approxPeriod 1 0 (hfun t)) • Aᵢ)) t := by
    have hc := (hasDerivAt_innerStepA 1 0 Θᵢ fzC Aᵢ hh_neg.ne).scomp t hh_deriv
    refine hc.congr_deriv ?_
    have hper : approxPeriod 1 0 (hfun t) ≠ 0 := by
      rw [approxPeriod_of_neg 1 0 hh_neg]
      have hh_pos : 0 < -hfun t := by simp only [hfun, neg_neg]; exact hy_pos
      have hh_hi : -hfun t ≤ 1 / 2 := by simp only [hfun, neg_neg]; exact hy_hi
      have hlog : Real.log (-hfun t) ≤ Real.log (1 / 2) := Real.log_le_log hh_pos hh_hi
      have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hΘᵢ, hper]
  rw [innerAvgTrajectory_def, innerAvgField_apply]
  exact hh_deriv.prodMk hz_deriv

private lemma outerPeriodAntideriv_quarter_sub_eighth :
    outerPeriodAntideriv (1 / 4) - outerPeriodAntideriv (1 / 8) = (1 + Real.log 2) / 4 := by
  rw [outerPeriodAntideriv_eq_on (by norm_num) (by norm_num),
    outerPeriodAntideriv_eq_on (by norm_num) (by norm_num)]
  have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
    norm_num
  have hlog8 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
    rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) by norm_num, Real.log_zpow]
    norm_num
  rw [hlog4, hlog8]
  ring

/-- **Concrete $a = 1 \neq 0$ `HasDerivAt` trajectory witness** for the outer ($G_3$) averaged
equations, jointly inhabiting every hypothesis of `outerAvgField_integral_eq` and
`outerAvgZ_linearization` with nonzero `a = 1`, `fzC = ![1]`, and `A₃ = ![1]`. -/
theorem outerAvgTrajectory_witness :
    let ε : ℝ := 1 / 8
    let a : ℝ := 1
    let b₃ : ℝ := 0
    let Θ₃ : ℝ := 4
    let fzC : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let A₃ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let hN : ℝ := 1 / 4
    let uh1 : ℝ := 1
    let tHat : ℝ := 0
    let tN : ℝ := (1 + Real.log 2) / 2
    let w := outerAvgTrajectory ε Θ₃ hN fzC A₃
    a ≠ 0 ∧ A₃ ≠ 0 ∧ tHat ≤ tN ∧ Θ₃ ≠ 0 ∧
      (∀ t ∈ uIcc tN tHat, HasDerivAt w (outerAvgField ε a b₃ Θ₃ fzC A₃ (w t)) t) ∧
      (∀ t ∈ uIcc tN tHat, 0 < (w t).1) ∧
      (∀ t ∈ uIcc tN tHat, approxPeriod (2 * a) b₃ (w t).1 ≠ 0) ∧
      (w tHat).1 = hN ∧ (w tN).1 = hN - ε * uh1 ∧
      (w tN).2 - (w tHat).2 = outerStepA a b₃ Θ₃ fzC A₃ (w tN).1 -
        outerStepA a b₃ Θ₃ fzC A₃ (w tHat).1 ∧
      ‖((w tN).2 - (w tHat).2) -
          (ε / Θ₃) • (uh1 • (approxPeriod (2 * a) b₃ hN • fzC + A₃))‖ ≤
        (2 * |a| / |Θ₃|) * ((ε * uh1) ^ 2 / min hN (hN - ε * uh1)) * ‖fzC‖ := by
  intro ε a b₃ Θ₃ fzC A₃ hN uh1 tHat tN w
  have htN_val : ε * Θ₃ * tN = outerPeriodAntideriv (1 / 4) - outerPeriodAntideriv (1 / 8) := by
    rw [outerPeriodAntideriv_quarter_sub_eighth]
    dsimp [ε, Θ₃, tN]
    ring
  have htN_pos : 0 < tN := by
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp [tN]
    linarith
  have hA3_ne : A₃ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    norm_num [A₃] at h0
  have hw_bounds : ∀ t ∈ uIcc tN tHat, (1 / 8 : ℝ) ≤ (w t).1 ∧ (w t).1 ≤ 1 / 4 := by
    intro t ht
    rw [uIcc_comm, uIcc_of_le htN_pos.le] at ht
    have harg_lo : outerPeriodAntideriv (1 / 8) ≤ outerPeriodAntideriv hN - ε * Θ₃ * t := by
      have h1 : ε * Θ₃ * t ≤ ε * Θ₃ * tN := mul_le_mul_of_nonneg_left ht.2 (by norm_num [ε, Θ₃])
      rw [show hN = 1 / 4 from rfl, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, ← htN_val]
      exact h1
    have harg_hi : outerPeriodAntideriv hN - ε * Θ₃ * t ≤ outerPeriodAntideriv (1 / 4) := by
      have h1 : 0 ≤ ε * Θ₃ * t := mul_nonneg (by norm_num [ε, Θ₃]) ht.1
      rw [show hN = 1 / 4 from rfl]
      exact sub_le_self _ h1
    rw [outerAvgTrajectory_fst]
    refine ⟨?_, ?_⟩
    · calc (1 / 8 : ℝ) = outerPeriodTimeEquiv.symm (outerPeriodAntideriv (1 / 8)) := by
            symm; exact outerPeriodTimeEquiv.symm_apply_apply _
        _ ≤ _ := outerPeriodTimeEquiv.symm.monotone harg_lo
    · calc outerPeriodTimeEquiv.symm (outerPeriodAntideriv hN - ε * Θ₃ * t)
          ≤ outerPeriodTimeEquiv.symm (outerPeriodAntideriv (1 / 4)) :=
            outerPeriodTimeEquiv.symm.monotone harg_hi
        _ = 1 / 4 := outerPeriodTimeEquiv.symm_apply_apply _
  have hw_deriv : ∀ t ∈ uIcc tN tHat, HasDerivAt w (outerAvgField ε a b₃ Θ₃ fzC A₃ (w t)) t := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := hw_bounds t ht
    exact outerAvgTrajectory_hasDerivAt (by norm_num) fzC A₃ (by linarith) (by linarith)
  have hw_pos : ∀ t ∈ uIcc tN tHat, 0 < (w t).1 := fun t ht ↦ by
    linarith [(hw_bounds t ht).1]
  have hw_per : ∀ t ∈ uIcc tN tHat, approxPeriod (2 * a) b₃ (w t).1 ≠ 0 := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := hw_bounds t ht
    have hh : 0 < (w t).1 := by linarith
    rw [approxPeriod_of_pos (2 * a) b₃ hh]
    have hlog : Real.log (w t).1 ≤ Real.log (1 / 2) := Real.log_le_log hh (by linarith)
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlt0 : Real.log (w t).1 < 0 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    dsimp [a, b₃]
    linarith
  have htHat_eq : (w tHat).1 = hN := by
    dsimp only [w]
    rw [outerAvgTrajectory_fst]
    simp only [tHat, mul_zero, sub_zero]
    exact outerPeriodTimeEquiv.symm_apply_apply hN
  have htN_eq : (w tN).1 = hN - ε * uh1 := by
    dsimp only [w]
    rw [outerAvgTrajectory_fst, show hN = 1 / 4 by rfl, htN_val,
      show outerPeriodAntideriv (1 / 4) - (outerPeriodAntideriv (1 / 4) -
        outerPeriodAntideriv (1 / 8)) = outerPeriodAntideriv (1 / 8) by ring,
      ← outerPeriodTimeEquiv_apply, outerPeriodTimeEquiv.symm_apply_apply]
    norm_num [hN, ε, uh1]
  have hint : (w tN).2 - (w tHat).2 = outerStepA a b₃ Θ₃ fzC A₃ (w tN).1 -
      outerStepA a b₃ Θ₃ fzC A₃ (w tHat).1 := by
    have huIcc : Icc tHat tN = uIcc tN tHat := by rw [uIcc_comm, uIcc_of_le htN_pos.le]
    exact outerAvgField_integral_eq htN_pos.le (by norm_num [Θ₃])
      (fun t ht ↦ (hw_deriv t (huIcc ▸ ht)).hasDerivWithinAt)
      (fun t ht ↦ hw_pos t (huIcc ▸ ht))
      (fun t ht ↦ hw_per t (huIcc ▸ ht))
  have hlin := outerAvgZ_linearization (by norm_num [Θ₃]) hw_deriv hw_pos hw_per htHat_eq htN_eq
  exact ⟨one_ne_zero, hA3_ne, htN_pos.le, by norm_num [Θ₃], hw_deriv, hw_pos, hw_per, htHat_eq,
    htN_eq, hint, hlin⟩

/-- **Concrete $a = 1 \neq 0$ `HasDerivAt` trajectory witness** for the inner ($G_i$) averaged
equations, jointly inhabiting every hypothesis of `innerAvgField_integral_eq` and
`innerAvgZ_linearization` with nonzero `a = 1`, `fzC = ![1]`, and `Aᵢ = ![1]`. -/
theorem innerAvgTrajectory_witness :
    let ε : ℝ := 1 / 8
    let a : ℝ := 1
    let bᵢ : ℝ := 0
    let Θᵢ : ℝ := 2
    let fzC : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Aᵢ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let hN : ℝ := -1 / 4
    let uh1 : ℝ := -1
    let tHat : ℝ := 0
    let tN : ℝ := -(1 + Real.log 2) / 2
    let w := innerAvgTrajectory ε Θᵢ hN fzC Aᵢ
    a ≠ 0 ∧ Aᵢ ≠ 0 ∧ tN ≤ tHat ∧ Θᵢ ≠ 0 ∧
      (∀ t ∈ uIcc tN tHat, HasDerivAt w (innerAvgField ε a bᵢ Θᵢ fzC Aᵢ (w t)) t) ∧
      (∀ t ∈ uIcc tN tHat, (w t).1 < 0) ∧
      (∀ t ∈ uIcc tN tHat, approxPeriod a bᵢ (w t).1 ≠ 0) ∧
      (w tHat).1 = hN ∧ (w tN).1 = hN - ε * uh1 ∧
      (w tHat).2 - (w tN).2 = innerStepA a bᵢ Θᵢ fzC Aᵢ (w tHat).1 -
        innerStepA a bᵢ Θᵢ fzC Aᵢ (w tN).1 ∧
      ‖((w tN).2 - (w tHat).2) -
          (ε / Θᵢ) • (uh1 • (approxPeriod a bᵢ hN • fzC + Aᵢ))‖ ≤
        (|a| / |Θᵢ|) * ((ε * uh1) ^ 2 / min (-hN) (-(hN - ε * uh1))) * ‖fzC‖ := by
  intro ε a bᵢ Θᵢ fzC Aᵢ hN uh1 tHat tN w
  have htN_val : 2 * ε * Θᵢ * tN = outerPeriodAntideriv (1 / 8) - outerPeriodAntideriv (1 / 4) := by
    have hsub := outerPeriodAntideriv_quarter_sub_eighth
    have h1 : 2 * ε * Θᵢ * tN = -((1 + Real.log 2) / 4) := by
      dsimp [ε, Θᵢ, tN]
      ring
    linarith
  have htN_neg : tN < 0 := by
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp [tN]
    linarith
  have hAi_ne : Aᵢ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    norm_num [Aᵢ] at h0
  have hw_bounds : ∀ t ∈ uIcc tN tHat, (1 / 8 : ℝ) ≤ -(w t).1 ∧ -(w t).1 ≤ 1 / 4 := by
    intro t ht
    rw [uIcc_of_le htN_neg.le] at ht
    have harg_lo : outerPeriodAntideriv (1 / 8) ≤ outerPeriodAntideriv (-hN) + 2 * ε * Θᵢ * t := by
      have h1 : 2 * ε * Θᵢ * tN ≤ 2 * ε * Θᵢ * t :=
        mul_le_mul_of_nonneg_left ht.1 (by norm_num [ε, Θᵢ])
      rw [show -hN = 1 / 4 by norm_num [hN], ← sub_le_iff_le_add', ← htN_val]
      exact h1
    have harg_hi : outerPeriodAntideriv (-hN) + 2 * ε * Θᵢ * t ≤ outerPeriodAntideriv (1 / 4) := by
      have h1 : 2 * ε * Θᵢ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num [ε, Θᵢ]) ht.2
      rw [show -hN = 1 / 4 by norm_num [hN]]
      exact add_le_of_nonpos_right h1
    rw [innerAvgTrajectory_fst, neg_neg]
    refine ⟨?_, ?_⟩
    · calc (1 / 8 : ℝ) = outerPeriodTimeEquiv.symm (outerPeriodAntideriv (1 / 8)) := by
            symm; exact outerPeriodTimeEquiv.symm_apply_apply _
        _ ≤ _ := outerPeriodTimeEquiv.symm.monotone harg_lo
    · calc outerPeriodTimeEquiv.symm (outerPeriodAntideriv (-hN) + 2 * ε * Θᵢ * t)
          ≤ outerPeriodTimeEquiv.symm (outerPeriodAntideriv (1 / 4)) :=
            outerPeriodTimeEquiv.symm.monotone harg_hi
        _ = 1 / 4 := outerPeriodTimeEquiv.symm_apply_apply _
  have hw_deriv : ∀ t ∈ uIcc tN tHat, HasDerivAt w (innerAvgField ε a bᵢ Θᵢ fzC Aᵢ (w t)) t := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := hw_bounds t ht
    dsimp only [w] at hlo hhi
    exact innerAvgTrajectory_hasDerivAt (by norm_num) fzC Aᵢ (by linarith) (by linarith)
  have hw_neg : ∀ t ∈ uIcc tN tHat, (w t).1 < 0 := fun t ht ↦ by
    linarith [(hw_bounds t ht).1]
  have hw_per : ∀ t ∈ uIcc tN tHat, approxPeriod a bᵢ (w t).1 ≠ 0 := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := hw_bounds t ht
    have hh : (w t).1 < 0 := by linarith
    rw [approxPeriod_of_neg a bᵢ hh]
    have hlog : Real.log (-(w t).1) ≤ Real.log (1 / 2) :=
      Real.log_le_log (neg_pos.mpr hh) (by linarith)
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlt0 : Real.log (-(w t).1) < 0 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    dsimp [a, bᵢ]
    linarith
  have htHat_eq : (w tHat).1 = hN := by
    dsimp only [w]
    rw [innerAvgTrajectory_fst]
    simp only [tHat, mul_zero, add_zero]
    rw [← outerPeriodTimeEquiv_apply, outerPeriodTimeEquiv.symm_apply_apply]
    norm_num [hN]
  have htN_eq : (w tN).1 = hN - ε * uh1 := by
    dsimp only [w]
    rw [innerAvgTrajectory_fst, show -hN = 1 / 4 by norm_num [hN], htN_val,
      show outerPeriodAntideriv (1 / 4) +
        (outerPeriodAntideriv (1 / 8) - outerPeriodAntideriv (1 / 4)) =
          outerPeriodAntideriv (1 / 8) by ring,
      ← outerPeriodTimeEquiv_apply, outerPeriodTimeEquiv.symm_apply_apply]
    norm_num [hN, ε, uh1]
  have hint : (w tHat).2 - (w tN).2 = innerStepA a bᵢ Θᵢ fzC Aᵢ (w tHat).1 -
      innerStepA a bᵢ Θᵢ fzC Aᵢ (w tN).1 := by
    have huIcc : Icc tN tHat = uIcc tN tHat := (uIcc_of_le htN_neg.le).symm
    exact innerAvgField_integral_eq htN_neg.le (by norm_num [Θᵢ])
      (fun t ht ↦ (hw_deriv t (huIcc ▸ ht)).hasDerivWithinAt)
      (fun t ht ↦ hw_neg t (huIcc ▸ ht))
      (fun t ht ↦ hw_per t (huIcc ▸ ht))
  have hlin := innerAvgZ_linearization (by norm_num [Θᵢ]) hw_deriv hw_neg hw_per htHat_eq htN_eq
  exact ⟨one_ne_zero, hAi_ne, htN_neg.le, by norm_num [Θᵢ], hw_deriv, hw_neg, hw_per, htHat_eq,
    htN_eq, hint, hlin⟩

end AveragedTrajectoryWitnesses

end Papers.arxiv_2306_05765
