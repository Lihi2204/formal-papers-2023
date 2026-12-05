module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takiko Sasaki, Shu Takamatsu, Hiroyuki
   Takamura, "The lifespan of classical solutions of one dimensional wave equations with
   semilinear terms of the spatial derivative", arXiv:2306.07070 (v1),
   https://arxiv.org/abs/2306.07070, DOI: https://doi.org/10.3934/math.20231300. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07070.SlabCalculus

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Backward Light-Cone Energy Estimates and Finite Speed of Propagation

Backward light-cone energy Gronwall estimate `energy_cone_vanish` for $C^2$ functions on
`slab T` and finite propagation speed
$\mathrm{supp}\, u \subset \{(x, t) \in \mathbb{R} \times [0, T] : |x| \le t + R\}$ (eq. 2.2) for
classical solutions of $u_{tt} - u_{xx} = |u_x|^p$ ($p > 1$), following Section 2 of
`arXiv:2306.07070v1`.

## Main declarations

- `energy_cone_vanish`: backward light-cone energy uniqueness/vanishing theorem on `slab T`.
- `IsClassicalSolution.eq_zero_of_outside_waveCone`: vanishing of a classical solution outside
  `waveCone R T` (eq. 2.2).
- `IsClassicalSolution.eq_zero_at_cone_boundary`: vanishing along the right characteristic boundary
  $x = t + R$.

## Source correspondence

- `\label{support_sol}` (eq. 2.2): `IsClassicalSolution.eq_zero_of_outside_waveCone`,
  `IsClassicalSolution.eq_zero_at_cone_boundary`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function MeasureTheory Filter
open scoped Topology ContDiff

/-! ### Backward light-cone energy uniqueness and finite propagation speed -/

section EnergyCone

/-- Backward light-cone energy vanishing theorem: if $w \in C^2(\mathrm{slab}\ T)$ ($T > 0$)
satisfies $w(y, 0) = 0$ and $\partial_t^{[0, T]} w(y, 0) = 0$ on $[x_0 - t_0, x_0 + t_0]$
($0 \le t_0 \le T$) and $|w_{tt}(y, s) - w_{xx}(y, s)| \le C_0 |w_x(y, s)|$ inside the backward
characteristic cone $\{(y, s) : 0 \le s \le t_0,\, |y - x_0| \le t_0 - s\}$, then
$w(x_0, t_0) = 0$. -/
theorem energy_cone_vanish {w : ℝ → ℝ → ℝ} {T x₀ t₀ C₀ : ℝ} (hT : 0 < T)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) (slab T))
    (ht₀ : t₀ ∈ Set.Icc 0 T) (hC₀ : 0 ≤ C₀)
    (hw0 : ∀ y ∈ Set.Icc (x₀ - t₀) (x₀ + t₀), w y 0 = 0)
    (hwt0 : ∀ y ∈ Set.Icc (x₀ - t₀) (x₀ + t₀),
      derivWithin (fun r ↦ w y r) (Set.Icc 0 T) 0 = 0)
    (hpde : ∀ s ∈ Set.Icc 0 t₀, ∀ y ∈ Set.Icc (x₀ - t₀ + s) (x₀ + t₀ - s),
      |derivWithin (fun r ↦ derivWithin (fun q ↦ w y q) (Set.Icc 0 T) r) (Set.Icc 0 T) s -
        deriv (deriv (fun z ↦ w z s)) y| ≤ C₀ * |deriv (fun z ↦ w z s) y|) :
    w x₀ t₀ = 0 := by
  rcases ht₀.1.eq_or_lt with rfl | ht₀_pos
  · exact hw0 x₀ ⟨by linarith, by linarith⟩
  let wt : ℝ → ℝ → ℝ := fun y s ↦ derivWithin (fun r ↦ w y r) (Set.Icc 0 T) s
  let wx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ w z s) y
  let wtt : ℝ → ℝ → ℝ := fun y s ↦ derivWithin (fun r ↦ wt y r) (Set.Icc 0 T) s
  let wxt : ℝ → ℝ → ℝ := fun y s ↦ derivWithin (fun r ↦ wx y r) (Set.Icc 0 T) s
  let wxx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ wx z s) y
  have hwt_c1 : ContDiffOn ℝ 1 (Function.uncurry wt) (slab T) :=
    contDiffOn_one_derivWithin_time_of_contDiffOn_two_slab hT hw
  have hwx_c1 : ContDiffOn ℝ 1 (Function.uncurry wx) (slab T) :=
    contDiffOn_one_deriv_space_of_contDiffOn_two_slab hT hw
  have hwtt_cont : ContinuousOn (Function.uncurry wtt) (slab T) :=
    continuousOn_derivWithin_time_of_contDiffOn_one_slab hT hwt_c1
  have hwxt_cont : ContinuousOn (Function.uncurry wxt) (slab T) :=
    continuousOn_derivWithin_time_of_contDiffOn_one_slab hT hwx_c1
  let A : ℝ := x₀ - t₀ - 1
  let B : ℝ := x₀ + t₀ + 1
  have hsub_rect : Set.Icc A B ×ˢ Set.Icc 0 t₀ ⊆ slab T :=
    fun _ hq ↦ mem_slab.mpr ⟨hq.2.1, hq.2.2.trans ht₀.2⟩
  let F : ℝ → ℝ → ℝ := fun y s ↦ (1 / 2 : ℝ) * (wt y s ^ 2 + wx y s ^ 2)
  let Ft : ℝ → ℝ → ℝ := fun y s ↦ wt y s * wtt y s + wx y s * wxt y s
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc A B ×ˢ Set.Icc 0 t₀) :=
    (continuousOn_const.mul (((hwt_c1.continuousOn.pow 2).add
      (hwx_c1.continuousOn.pow 2)))).mono hsub_rect
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Set.Icc A B ×ˢ Set.Icc 0 t₀) :=
    (((hwt_c1.continuousOn.mul hwtt_cont).add (hwx_c1.continuousOn.mul hwxt_cont))).mono hsub_rect
  have hF_deriv : ∀ y ∈ Set.Icc A B, ∀ s ∈ Set.Icc 0 t₀,
      HasDerivWithinAt (fun τ ↦ F y τ) (Ft y s) (Set.Icc 0 t₀) s := by
    intro y _ s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2⟩
    have hdt1 := (hasDerivWithinAt_time_of_contDiffOn_one_slab hT hwt_c1 hsT (x := y)).mono
      (Set.Icc_subset_Icc_right ht₀.2)
    have hdx1 := (hasDerivWithinAt_time_of_contDiffOn_one_slab hT hwx_c1 hsT (x := y)).mono
      (Set.Icc_subset_Icc_right ht₀.2)
    have hd1 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * wt y τ ^ 2) (wt y s * wtt y s)
        (Set.Icc 0 t₀) s := by
      refine (((hdt1.mul hdt1).const_mul (1 / 2 : ℝ)).congr_deriv ?_).congr
        (fun τ _ ↦ by dsimp only [Pi.mul_apply]; ring) (by dsimp only [Pi.mul_apply]; ring)
      dsimp [wtt]; ring
    have hd2 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * wx y τ ^ 2) (wx y s * wxt y s)
        (Set.Icc 0 t₀) s := by
      refine (((hdx1.mul hdx1).const_mul (1 / 2 : ℝ)).congr_deriv ?_).congr
        (fun τ _ ↦ by dsimp only [Pi.mul_apply]; ring) (by dsimp only [Pi.mul_apply]; ring)
      dsimp [wxt]; ring
    have heq : (fun τ ↦ F y τ) =
        fun τ ↦ (1 / 2 : ℝ) * wt y τ ^ 2 + (1 / 2 : ℝ) * wx y τ ^ 2 := by
      ext τ; dsimp [F]; ring
    rw [heq]
    exact hd1.add hd2
  let r : ℝ → ℝ := fun s ↦ x₀ - t₀ + s
  let u : ℝ → ℝ := fun s ↦ x₀ + t₀ - s
  let E : ℝ → ℝ := fun s ↦ ∫ y in (r s)..(u s), F y s
  have hE_deriv : ∀ s ∈ Set.Icc 0 t₀,
      HasDerivWithinAt E (F (u s) s * (-1) - F (r s) s * 1 + ∫ y in (r s)..(u s), Ft y s)
        (Set.Icc 0 t₀) s := by
    intro s hs
    have hr_mem : ∀ᶠ τ in 𝓝[Set.Icc 0 t₀] s, r τ ∈ Set.Icc A B := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact ⟨by dsimp [r, A]; linarith [hτ.1], by dsimp [r, B]; linarith [hτ.2]⟩
    have hu_mem : ∀ᶠ τ in 𝓝[Set.Icc 0 t₀] s, u τ ∈ Set.Icc A B := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact ⟨by dsimp [u, A]; linarith [hτ.2], by dsimp [u, B]; linarith [hτ.1]⟩
    have hr_d : HasDerivWithinAt r 1 (Set.Icc 0 t₀) s := by
      simpa using ((hasDerivAt_id s).const_add (x₀ - t₀)).hasDerivWithinAt
    have hu_d : HasDerivWithinAt u (-1) (Set.Icc 0 t₀) s := by
      simpa using ((hasDerivAt_id s).const_sub (x₀ + t₀)).hasDerivWithinAt
    exact intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF_cont hFt_cont hF_deriv
      hs hr_mem hu_mem hr_d hu_d
  have hE_le : ∀ s ∈ Set.Icc 0 t₀,
      F (u s) s * (-1) - F (r s) s * 1 + ∫ y in (r s)..(u s), Ft y s ≤ C₀ * E s := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2⟩
    have hru : r s ≤ u s := by dsimp [r, u]; linarith [hs.2]
    have hr_AB : r s ∈ Set.Icc A B :=
      ⟨by dsimp [r, A]; linarith [hs.1], by dsimp [r, B]; linarith [hs.2]⟩
    have hu_AB : u s ∈ Set.Icc A B :=
      ⟨by dsimp [u, A]; linarith [hs.2], by dsimp [u, B]; linarith [hs.1]⟩
    have hibp_deriv : ∀ y ∈ uIcc (r s) (u s),
        HasDerivAt (fun z ↦ wx z s * wt z s) (wxx y s * wt y s + wx y s * wxt y s) y := by
      intro y _
      have hd1 : HasDerivAt (fun z ↦ wx z s) (wxx y s) y :=
        hasDerivAt_space_of_contDiffOn_one_slab hwx_c1 hsT
      have hd2 : HasDerivAt (fun z ↦ wt z s) (wxt y s) y := by
        have h2 := hasDerivAt_space_of_contDiffOn_one_slab hwt_c1 hsT (x := y)
        rwa [deriv_derivWithin_slab_comm hT hw hsT] at h2
      exact hd1.mul hd2
    have hibp_int : IntervalIntegrable (fun y ↦ wxx y s * wt y s + wx y s * wxt y s)
        volume (r s) (u s) := by
      have hc1 : ContinuousOn (Function.uncurry fun y τ ↦ wxx y τ * wt y τ)
          (Set.Icc A B ×ˢ Set.Icc 0 t₀) :=
        ((continuousOn_deriv_space_of_contDiffOn_one_slab hT hwx_c1).mul
          hwt_c1.continuousOn).mono hsub_rect
      have hc2 : ContinuousOn (Function.uncurry fun y τ ↦ wx y τ * wxt y τ)
          (Set.Icc A B ×ˢ Set.Icc 0 t₀) :=
        (hwx_c1.continuousOn.mul hwxt_cont).mono hsub_rect
      exact (intervalIntegral.intervalIntegrable_slice_left hc1 hr_AB hu_AB hs).add
        (intervalIntegral.intervalIntegrable_slice_left hc2 hr_AB hu_AB hs)
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hibp_deriv hibp_int
    have hFt_int : IntervalIntegrable (fun y ↦ Ft y s) volume (r s) (u s) :=
      intervalIntegral.intervalIntegrable_slice_left hFt_cont hr_AB hu_AB hs
    have hF_int : IntervalIntegrable (fun y ↦ F y s) volume (r s) (u s) :=
      intervalIntegral.intervalIntegrable_slice_left hF_cont hr_AB hu_AB hs
    have hsplit_int : ∫ y in (r s)..(u s), Ft y s =
        (wx (u s) s * wt (u s) s - wx (r s) s * wt (r s) s) +
          ∫ y in (r s)..(u s), wt y s * (wtt y s - wxx y s) := by
      have hdiff :
          IntervalIntegrable (fun y ↦ wt y s * (wtt y s - wxx y s)) volume (r s) (u s) := by
        have heq : (fun y ↦ wt y s * (wtt y s - wxx y s)) =
            fun y ↦ Ft y s - (wxx y s * wt y s + wx y s * wxt y s) := by
          ext y; dsimp [Ft]; ring
        rw [heq]; exact hFt_int.sub hibp_int
      have hsum := intervalIntegral.integral_add hibp_int hdiff
      have heq2 : (fun y ↦ (wxx y s * wt y s + wx y s * wxt y s) +
          wt y s * (wtt y s - wxx y s)) = fun y ↦ Ft y s := by
        ext y; dsimp [Ft]; ring
      rw [heq2, hibp] at hsum
      exact hsum
    have hbdry : F (u s) s * (-1) - F (r s) s * 1 +
        (wx (u s) s * wt (u s) s - wx (r s) s * wt (r s) s) ≤ 0 := by
      dsimp [F]
      nlinarith [sq_nonneg (wt (u s) s - wx (u s) s), sq_nonneg (wt (r s) s + wx (r s) s)]
    have hbulk : ∫ y in (r s)..(u s), wt y s * (wtt y s - wxx y s) ≤
        ∫ y in (r s)..(u s), C₀ * F y s := by
      have h1 : IntervalIntegrable (fun y ↦ wt y s * (wtt y s - wxx y s)) volume (r s) (u s) := by
        have heq : (fun y ↦ wt y s * (wtt y s - wxx y s)) =
            fun y ↦ Ft y s - (wxx y s * wt y s + wx y s * wxt y s) := by
          ext y; dsimp [Ft]; ring
        rw [heq]; exact hFt_int.sub hibp_int
      refine intervalIntegral.integral_mono_on hru h1 (hF_int.const_mul C₀) fun y hy ↦ ?_
      have hpde_y := hpde s hs y hy
      have habs : wt y s * (wtt y s - wxx y s) ≤ |wt y s| * |wtt y s - wxx y s| := by
        rw [← abs_mul]; exact le_abs_self _
      have hmul1 : |wt y s| * |wtt y s - wxx y s| ≤ |wt y s| * (C₀ * |wx y s|) :=
        mul_le_mul_of_nonneg_left hpde_y (abs_nonneg _)
      have hmul2 : |wt y s| * (C₀ * |wx y s|) ≤ C₀ * F y s := by
        dsimp [F]
        nlinarith [sq_nonneg (|wt y s| - |wx y s|), sq_abs (wt y s), sq_abs (wx y s)]
      linarith
    rw [hsplit_int, ← add_assoc, intervalIntegral.integral_const_mul] at *
    linarith
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (-C₀ * s) * E s
  have hΦ_anti : AntitoneOn Φ (Set.Icc 0 t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₀)
      (f' := fun s ↦ Real.exp (-C₀ * s) * (-C₀) * E s +
        Real.exp (-C₀ * s) * (F (u s) s * (-1) - F (r s) s * 1 + ∫ y in (r s)..(u s), Ft y s))
      (fun s hs ↦ ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousWithinAt.mul
        (hE_deriv s hs).continuousWithinAt))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs' := interior_subset hs
      have hd_exp : HasDerivWithinAt (fun τ ↦ Real.exp (-C₀ * τ))
          (Real.exp (-C₀ * s) * (-C₀)) (interior (Set.Icc 0 t₀)) s := by
        have ha : HasDerivAt (fun τ ↦ -C₀ * τ) (-C₀) s := by
          simpa using (hasDerivAt_id s).const_mul (-C₀)
        exact ((Real.hasDerivAt_exp (-C₀ * s)).comp s ha).hasDerivWithinAt
      exact hd_exp.mul ((hE_deriv s hs').mono interior_subset)
    · have hs' := interior_subset hs
      have hpos : 0 < Real.exp (-C₀ * s) := Real.exp_pos _
      have hle := hE_le s hs'
      nlinarith
  have hE0 : E 0 = 0 := by
    dsimp [E, r, u, F]
    rw [add_zero, sub_zero]
    have hcongr : Set.EqOn (fun y ↦ (1 / 2 : ℝ) * (wt y 0 ^ 2 + wx y 0 ^ 2)) (fun _ ↦ 0)
        (uIcc (x₀ - t₀) (x₀ + t₀)) := by
      intro y hy
      rw [uIcc_of_le (by linarith : x₀ - t₀ ≤ x₀ + t₀)] at hy
      have hwt_y : wt y 0 = 0 := hwt0 y hy
      have hwx_y : wx y 0 = 0 := by
        have hcont_wx : ContinuousOn (fun z ↦ wx z 0) (Set.Icc (x₀ - t₀) (x₀ + t₀)) :=
          (continuousOn_deriv_space_of_contDiffOn_one_slab hT
            (hw.of_le one_le_two)).comp (continuousOn_id.prodMk continuousOn_const)
            fun _ _ ↦ mem_slab.mpr ⟨le_rfl, hT.le⟩
        have heq_open : Set.EqOn (fun z ↦ wx z 0) (fun _ ↦ 0) (Set.Ioo (x₀ - t₀) (x₀ + t₀)) := by
          intro z hz
          have hev : (fun q ↦ w q 0) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
            filter_upwards [isOpen_Ioo.mem_nhds hz] with q hq
            exact hw0 q (Ioo_subset_Icc_self hq)
          dsimp [wx]; rw [hev.deriv_eq, deriv_const]
        exact heq_open.of_subset_closure hcont_wx continuousOn_const
          Ioo_subset_Icc_self (closure_Ioo (by linarith : x₀ - t₀ ≠ x₀ + t₀)).ge hy
      simp [hwt_y, hwx_y]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hE_zero : ∀ s ∈ Set.Icc 0 t₀, E s = 0 := by
    intro s hs
    have h1 : Φ s ≤ Φ 0 := hΦ_anti ⟨le_rfl, ht₀_pos.le⟩ hs hs.1
    dsimp [Φ] at h1
    rw [hE0, mul_zero] at h1
    have hE_le0 : E s ≤ 0 := nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)
    have hE_ge0 : 0 ≤ E s := by
      dsimp [E]
      refine intervalIntegral.integral_nonneg (by dsimp [r, u]; linarith [hs.2]) fun y _ ↦ ?_
      dsimp [F]; positivity
    exact le_antisymm hE_le0 hE_ge0
  have hwt_center : ∀ s ∈ Set.Icc 0 t₀, wt x₀ s = 0 := by
    have hcont_wt : ContinuousOn (fun s ↦ wt x₀ s) (Set.Icc 0 t₀) :=
      hwt_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ mem_slab.mpr ⟨hs.1, hs.2.trans ht₀.2⟩
    have heq_open : Set.EqOn (fun s ↦ wt x₀ s) (fun _ ↦ 0) (Set.Ioo 0 t₀) := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc 0 t₀ := Ioo_subset_Icc_self hs
      have hru_lt : r s < u s := by dsimp [r, u]; linarith [hs.2]
      have hF_int_zero : ∫ y in (r s)..(u s), F y s = 0 := hE_zero s hs_Icc
      rw [intervalIntegral.integral_of_le hru_lt.le] at hF_int_zero
      have hcont_slice : ContinuousOn (fun y ↦ F y s) (Set.Icc (r s) (u s)) :=
        hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy ↦ ⟨⟨by dsimp [r, A] at hy ⊢; linarith [hy.1, hs.1],
            by dsimp [u, B] at hy ⊢; linarith [hy.2, hs.1]⟩, hs_Icc⟩
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun y ↦ by dsimp [F]; positivity)
        (hcont_slice.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mp hF_int_zero
      have hF_x₀ : F x₀ s = 0 := by
        have hx₀_mem : x₀ ∈ Set.Icc (r s) (u s) :=
          ⟨by dsimp [r]; linarith [hs.2], by dsimp [u]; linarith [hs.2]⟩
        have heq_Ioo : Set.EqOn (fun y ↦ F y s) (fun _ ↦ 0) (Set.Ioo (r s) (u s)) := by
          intro y hy
          have hmem : (fun z ↦ F z s) =ᶠ[𝓝 y] (fun _ ↦ 0) := by
            rw [Filter.eventuallyEq_iff_exists_mem]
            refine ⟨Set.Ioo (r s) (u s), isOpen_Ioo.mem_nhds hy, fun z hz ↦ ?_⟩
            by_contra hne
            have hpos : 0 < F z s := lt_of_le_of_ne (by dsimp [F]; positivity) (Ne.symm hne)
            obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
              (hcont_slice z (Ioo_subset_Icc_self hz)) (F z s / 2) (half_pos hpos)
            let I : Set ℝ := Set.Ioo (max (r s) (z - δ)) (min (u s) (z + δ))
            have hI_lt : max (r s) (z - δ) < min (u s) (z + δ) :=
              (max_lt hz.1 (by linarith)).trans (lt_min hz.2 (by linarith))
            have hI_sub : I ⊆ Set.Ioc (r s) (u s) := fun q hq ↦
              ⟨(le_max_left _ _).trans_lt hq.1, hq.2.le.trans (min_le_left _ _)⟩
            have hI_meas : volume.restrict (Set.Ioc (r s) (u s)) I ≠ 0 := by
              rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hI_sub,
                Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
              linarith
            have h_all : I ⊆ {q : ℝ | (fun y ↦ F y s) q ≠ (0 : ℝ → ℝ) q} := fun q hq hF0 ↦ by
              have hq_Icc : q ∈ Set.Icc (r s) (u s) := Ioc_subset_Icc_self (hI_sub hq)
              have hq_dist : dist q z < δ := by
                rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [(le_max_right _ _).trans_lt hq.1],
                  by linarith [hq.2.trans_le (min_le_right _ _)]⟩
              have hd := hball hq_Icc hq_dist
              dsimp only [Pi.zero_apply] at hF0
              rw [Real.dist_eq, hF0] at hd
              linarith [abs_sub_lt_iff.mp hd]
            exact hI_meas (measure_mono_null h_all hae)
          exact hmem.self_of_nhds
        exact heq_Ioo.of_subset_closure hcont_slice continuousOn_const
          Ioo_subset_Icc_self (closure_Ioo hru_lt.ne).ge hx₀_mem
      dsimp [F] at hF_x₀
      nlinarith [sq_nonneg (wt x₀ s), sq_nonneg (wx x₀ s)]
    exact heq_open.of_subset_closure hcont_wt continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo ht₀_pos.ne).ge
  have hmono : MonotoneOn (fun s ↦ w x₀ s) (Set.Icc 0 t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
      (fun s hs ↦ ((hasDerivWithinAt_time_of_contDiffOn_one_slab hT (hw.of_le one_le_two)
        ⟨hs.1, hs.2.trans ht₀.2⟩).mono (Set.Icc_subset_Icc_right ht₀.2)).continuousWithinAt)
      (fun s hs ↦ ((hasDerivWithinAt_time_of_contDiffOn_one_slab hT (hw.of_le one_le_two)
        ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht₀.2⟩).mono
        ((Set.Icc_subset_Icc_right ht₀.2).trans' interior_subset)))
      (fun s hs ↦ by
        have h := hwt_center s (interior_subset hs)
        dsimp [wt] at h
        linarith)
  have hanti : AntitoneOn (fun s ↦ w x₀ s) (Set.Icc 0 t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₀)
      (fun s hs ↦ ((hasDerivWithinAt_time_of_contDiffOn_one_slab hT (hw.of_le one_le_two)
        ⟨hs.1, hs.2.trans ht₀.2⟩).mono (Set.Icc_subset_Icc_right ht₀.2)).continuousWithinAt)
      (fun s hs ↦ ((hasDerivWithinAt_time_of_contDiffOn_one_slab hT (hw.of_le one_le_two)
        ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht₀.2⟩).mono
        ((Set.Icc_subset_Icc_right ht₀.2).trans' interior_subset)))
      (fun s hs ↦ by
        have h := hwt_center s (interior_subset hs)
        dsimp [wt] at h
        linarith)
  have h_eq0 : w x₀ t₀ = w x₀ 0 := le_antisymm
    (hanti ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le)
    (hmono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le)
  rw [h_eq0, hw0 x₀ ⟨by linarith, by linarith⟩]

/-- **Finite speed of propagation (`\label{support_sol}`, eq. 2.2)**: if $(f, g)$ are supported in
$[-R, R]$ and $u$ is a classical solution of $u_{tt} - u_{xx} = |u_x|^p$ ($p > 1$, $T > 0$) on
`slab T`, then $u(x, t) = 0$ whenever $t \in [0, T]$ and $t + R < |x|$. -/
theorem IsClassicalSolution.eq_zero_of_outside_waveCone {f g : ℝ → ℝ} {p ε T R x₀ t₀ : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hu : IsClassicalSolution f g p ε T u)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (hx₀ : t₀ + R < |x₀|) :
    u x₀ t₀ = 0 := by
  let wx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ u z s) y
  have hwx_cont : ContinuousOn (Function.uncurry wx) (slab T) :=
    continuousOn_deriv_space_of_contDiffOn_one_slab hT (hu.contDiffOn.of_le one_le_two)
  let K : Set (ℝ × ℝ) := Set.Icc (x₀ - t₀) (x₀ + t₀) ×ˢ Set.Icc 0 t₀
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ slab T := fun _ hq ↦ mem_slab.mpr ⟨hq.2.1, hq.2.2.trans ht₀.2⟩
  obtain ⟨q₀, _, hq₀⟩ := hK.exists_isMaxOn ⟨(x₀, 0), ⟨⟨by linarith [ht₀.1], by linarith [ht₀.1]⟩,
    ⟨le_rfl, ht₀.1⟩⟩⟩ (continuous_norm.comp_continuousOn (hwx_cont.mono hK_sub))
  set M : ℝ := |Function.uncurry wx q₀| + 1
  have hM_pos : 0 < M := by positivity
  have hwx_le : ∀ s ∈ Set.Icc 0 t₀, ∀ y ∈ Set.Icc (x₀ - t₀ + s) (x₀ + t₀ - s), |wx y s| ≤ M := by
    intro s hs y hy
    have hmem : (y, s) ∈ K := ⟨⟨by linarith [hy.1, hs.1], by linarith [hy.2, hs.1]⟩, hs⟩
    have h1 : |wx y s| ≤ |Function.uncurry wx q₀| := isMaxOn_iff.mp hq₀ (y, s) hmem
    linarith
  have hf0 := tsupport_subset_abs_le_iff.mp hf_supp
  have hg0 := tsupport_subset_abs_le_iff.mp hg_supp
  have hy_out : ∀ y ∈ Set.Icc (x₀ - t₀) (x₀ + t₀), R < |y| := by
    intro y hy
    rcases le_or_gt 0 x₀ with hx_pos | hx_neg
    · rw [abs_of_nonneg hx_pos] at hx₀
      linarith [hy.1, le_abs_self y]
    · rw [abs_of_neg hx_neg] at hx₀
      linarith [hy.2, neg_le_abs y]
  refine energy_cone_vanish hT hu.contDiffOn ht₀ (Real.rpow_nonneg hM_pos.le (p - 1))
    (fun y hy ↦ by rw [hu.init_val y, hf0 y (hy_out y hy), mul_zero])
    (fun y hy ↦ by rw [hu.init_vel y, hg0 y (hy_out y hy), mul_zero])
    (fun s hs y hy ↦ ?_)
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2⟩
  rw [hu.pde_eq_Icc (zero_le_one.trans hp.le) hT hsT,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  change |wx y s| ^ p ≤ M ^ (p - 1) * |wx y s|
  rcases eq_or_ne (wx y s) 0 with h0 | hne
  · simp [h0, Real.zero_rpow (zero_lt_one.trans hp).ne']
  have hpos : 0 < |wx y s| := abs_pos.mpr hne
  have hp_eq : p = (p - 1) + 1 := by ring
  have hpow : |wx y s| ^ p = |wx y s| ^ (p - 1) * |wx y s| := by
    calc |wx y s| ^ p = |wx y s| ^ ((p - 1) + 1) := by rw [← hp_eq]
      _ = |wx y s| ^ (p - 1) * |wx y s| := Real.rpow_add_one hpos.ne' (p - 1)
  rw [hpow]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hpos.le (hwx_le s hs y hy) (sub_nonneg.mpr hp.le)) hpos.le

/-- Vanishing of a classical solution along the right characteristic boundary $x = t + R$
(used in Section 4 integration by parts). -/
theorem IsClassicalSolution.eq_zero_at_cone_boundary {f g : ℝ → ℝ} {p ε T R t : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hu : IsClassicalSolution f g p ε T u) (ht : t ∈ Set.Icc 0 T) (hR : 0 ≤ R) :
    u (t + R) t = 0 := by
  have hcont : Continuous (fun x ↦ u x t) := continuousOn_univ.mp
    ((hu.contDiffOn.of_le one_le_two).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ mem_slab.mpr ht)
  have htend : Tendsto (fun n : ℕ ↦ t + R + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t + R)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  refine tendsto_nhds_unique (hcont.continuousAt.tendsto.comp htend) ?_
  have heq : (fun n : ℕ ↦ u (t + R + 1 / ((n : ℝ) + 1)) t) = fun _ ↦ (0 : ℝ) := by
    ext n
    refine hu.eq_zero_of_outside_waveCone hp hT hf_supp hg_supp ht ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith
  change Tendsto (fun n : ℕ ↦ u (t + R + 1 / ((n : ℝ) + 1)) t) atTop (𝓝 0)
  rw [heq]
  exact tendsto_const_nhds

end EnergyCone

end Papers.arxiv_2306_07070
