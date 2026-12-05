module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of Logarithmic coefficients for Starlike and Convex functions associated
   with lune", arXiv:2307.02741 (v1), https://arxiv.org/abs/2307.02741. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import PaperLib.Analysis.UnivalentFunctions.Starlike
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lune Kernel and Starlike and Convex Lune Function Classes

Formalizes the lune kernel, analytic subordination characterization, and function classes of
Section 1 in Mandal and Ahamed
(`arXiv:2307.02741v1`) under standard Lean axioms:

* Analytic subordination (`isSubordinate_iff_exists_schwarz`,
  `isSubordinate_iff_image_subset_of_injOn`) and the lune kernel $q(z) = z + \sqrt{1 + z^2}$ on
  `Metric.ball (0 : ℂ) 1` (`luneKernel`), its univalence (`injOn_luneKernel_ball`), positive real
  part (`isNormalizedCaratheodory_luneKernel`), conformal image characterization
  (`mem_image_luneKernel_ball_iff`), and initial Taylor coefficients at `0`.
* The classes $\mathcal{S}^*_{\text{\leftmoon}}$ (`IsStarlikeLune`, including equivalence with the
  modulus lune inequality `isStarlikeLune_iff_isSchlicht_and_norm_le`) and
  $\mathcal{C}_{\text{\leftmoon}}$ (`IsConvexLune`), their univalence, rotational invariance, and
  Alexander's duality bridge (`isConvexLune_iff_isStarlikeLune_mul_deriv`).

## Main declarations

* `Papers.arxiv_2307_02741.luneKernel`: the principal lune subordination target
  $q(z) = z + (1 + z^2)^{1/2}$.
* `Papers.arxiv_2307_02741.IsStarlikeLune`, `Papers.arxiv_2307_02741.IsConvexLune`: starlike and
  convex function classes associated with the lune.
* `Papers.arxiv_2307_02741.isStarlikeLune_iff_isSchlicht_and_norm_le`: equivalence between the
  Raina–Sokół modulus inequality and lune subordination on $\mathcal{S}$.

## Source correspondence

In `main.tex` (Section 1):

* `\label{def-1.1}`: `isSubordinate_iff_exists_schwarz`,
  `isSubordinate_iff_image_subset_of_injOn`.
* `\label{eq-1.1}`, `\label{eq-1.2}`: `luneKernel`, `IsStarlikeLune`,
  `isStarlikeLune_iff_isSchlicht_and_norm_le`, `IsConvexLune`,
  `isConvexLune_iff_isStarlikeLune_mul_deriv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_02741

open Complex Filter Metric Set Topology

/-! ### 1. The lune kernel $q(z) = z + \sqrt{1 + z^2}$ -/

section LuneKernel

/-- The principal lune subordination function $q(z) = z + (1 + z^2)^{1/2}$ on `ℂ`, mapping the
open unit disc `Metric.ball (0 : ℂ) 1` conformally onto $\{w \in \mathbb{C} : |w^2 - 1| < 2|w|\}$
with $q(0) = 1$. -/
noncomputable def luneKernel (z : ℂ) : ℂ :=
  z + (1 + z ^ 2) ^ (1 / 2 : ℂ)

/-- Definitional formula for `luneKernel` as a function `ℂ → ℂ`. -/
theorem luneKernel_def : luneKernel = fun z ↦ z + (1 + z ^ 2) ^ (1 / 2 : ℂ) := by
  ext z
  rw [luneKernel]

/-- Pointwise evaluation formula for `luneKernel`. -/
@[simp, grind =]
theorem luneKernel_apply (z : ℂ) : luneKernel z = z + (1 + z ^ 2) ^ (1 / 2 : ℂ) := by
  rw [luneKernel]

/-- Normalization `luneKernel 0 = 1`. -/
theorem luneKernel_zero : luneKernel 0 = 1 := by simp

private lemma one_add_sq_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + z ^ 2).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : |(z ^ 2).re| ≤ ‖z ^ 2‖ := Complex.abs_re_le_norm (z ^ 2)
  rw [norm_pow] at hre
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hlo := (abs_le.mp hre).1
  simp only [add_re, one_re]
  linarith

private lemma one_add_sq_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ^ 2 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_sq_re_pos hz))

private lemma one_add_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ^ 2 ≠ 0 :=
  Complex.slitPlane_ne_zero (one_add_sq_mem_slitPlane hz)

/-- On `Metric.ball (0 : ℂ) 1`, `(luneKernel z - z) ^ 2 = 1 + z ^ 2`. -/
theorem luneKernel_sub_sq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (luneKernel z - z) ^ 2 = 1 + z ^ 2 := by
  have hne : 1 + z ^ 2 ≠ 0 := one_add_sq_ne_zero hz
  rw [luneKernel_apply, add_sub_cancel_left, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_nat_mul]
  have hmul : (2 : ℕ) * (Complex.log (1 + z ^ 2) * (1 / 2 : ℂ)) = Complex.log (1 + z ^ 2) := by
    push_cast
    ring
  rw [hmul, Complex.exp_log hne]

/-- Quadratic identity `luneKernel z ^ 2 - 1 = 2 * z * luneKernel z` on `Metric.ball (0 : ℂ) 1`. -/
theorem luneKernel_sq_sub_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    luneKernel z ^ 2 - 1 = 2 * z * luneKernel z := by
  linear_combination luneKernel_sub_sq hz

/-- `luneKernel` is nowhere vanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem luneKernel_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : luneKernel z ≠ 0 := by
  intro h0
  have hsq := luneKernel_sq_sub_one hz
  rw [h0] at hsq
  norm_num at hsq

/-- Inverse recovery `z = (luneKernel z ^ 2 - 1) / (2 * luneKernel z)` on `Metric.ball (0 : ℂ) 1`.
-/
theorem eq_luneKernel_sq_sub_one_div {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z = (luneKernel z ^ 2 - 1) / (2 * luneKernel z) := by
  have hne : 2 * luneKernel z ≠ 0 := mul_ne_zero two_ne_zero (luneKernel_ne_zero hz)
  rw [eq_div_iff hne, luneKernel_sq_sub_one hz]
  ring

/-- `luneKernel` is injective (univalent) on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_luneKernel_ball : Set.InjOn luneKernel (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  rw [eq_luneKernel_sq_sub_one_div hz₁, eq_luneKernel_sq_sub_one_div hz₂, h]

/-- `luneKernel` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_luneKernel : DifferentiableOn ℂ luneKernel (Metric.ball 0 1) := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + w ^ 2) z :=
    (differentiableAt_const 1).add (differentiableAt_id.pow 2)
  exact (differentiableAt_id.add
    (h1.cpow_const (one_add_sq_mem_slitPlane hz))).differentiableWithinAt

/-- Every point in `luneKernel '' Metric.ball (0 : ℂ) 1` satisfies the strict lune inequality
`‖w ^ 2 - 1‖ < 2 * ‖w‖`. -/
theorem norm_sq_sub_one_lt_of_mem_image_luneKernel {w : ℂ}
    (hw : w ∈ luneKernel '' Metric.ball (0 : ℂ) 1) :
    ‖w ^ 2 - 1‖ < 2 * ‖w‖ := by
  rcases hw with ⟨z, hz, rfl⟩
  rw [luneKernel_sq_sub_one hz, norm_mul, norm_mul, Complex.norm_ofNat]
  have hw_pos : 0 < ‖luneKernel z‖ := norm_pos_iff.mpr (luneKernel_ne_zero hz)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith

private lemma re_ne_zero_of_norm_sq_sub_one_lt {w : ℂ} (hw : ‖w ^ 2 - 1‖ < 2 * ‖w‖) :
    w.re ≠ 0 := by
  intro hre
  have hnsq : ‖w‖ ^ 2 = w.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hre]
    ring
  have hsq_eq : w ^ 2 - 1 = ((-w.im ^ 2 - 1 : ℝ) : ℂ) := by
    rw [Complex.ext_iff]
    constructor <;> simp [sq, hre]
  have hnorm_lhs : ‖w ^ 2 - 1‖ = w.im ^ 2 + 1 := by
    rw [hsq_eq, Complex.norm_real, Real.norm_of_nonpos (by nlinarith)]
    ring
  have hlt : (w.im ^ 2 + 1) ^ 2 < (2 * ‖w‖) ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg (w ^ 2 - 1)]
  rw [show (2 * ‖w‖) ^ 2 = 4 * ‖w‖ ^ 2 by ring, hnsq] at hlt
  nlinarith [sq_nonneg (w.im ^ 2 - 1)]

/-- `luneKernel` belongs to the normalized Carathéodory class $\mathcal{P}$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem isNormalizedCaratheodory_luneKernel : IsNormalizedCaratheodory luneKernel := by
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_luneKernel, fun z hz ↦ ?_⟩, luneKernel_zero⟩
  have hconn : IsConnected ((fun w : ℂ ↦ (luneKernel w).re) '' Metric.ball (0 : ℂ) 1) :=
    ((convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr one_pos)).image
      (fun w ↦ (luneKernel w).re)
      (Complex.continuous_re.comp_continuousOn differentiableOn_luneKernel.continuousOn)
  have hne0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, (luneKernel w).re ≠ 0 := fun w hw ↦
    re_ne_zero_of_norm_sq_sub_one_lt
      (norm_sq_sub_one_lt_of_mem_image_luneKernel (mem_image_of_mem _ hw))
  by_contra hlt
  push Not at hlt
  have h1 : (1 : ℝ) ∈ (fun w : ℂ ↦ (luneKernel w).re) '' Metric.ball (0 : ℂ) 1 := by
    refine ⟨0, mem_ball_self one_pos, ?_⟩
    simp
  have h2 : (luneKernel z).re ∈ (fun w : ℂ ↦ (luneKernel w).re) '' Metric.ball (0 : ℂ) 1 :=
    mem_image_of_mem _ hz
  have h0_mem : (0 : ℝ) ∈ Icc (luneKernel z).re 1 := ⟨hlt.le, zero_le_one⟩
  rcases hconn.Icc_subset h2 h1 h0_mem with ⟨w, hw, hw0⟩
  exact hne0 w hw hw0

/-- Conformal image characterization of `luneKernel`: a point `w : ℂ` lies in
`luneKernel '' Metric.ball (0 : ℂ) 1` if and only if `‖w ^ 2 - 1‖ < 2 * ‖w‖` and `0 < w.re`. -/
theorem mem_image_luneKernel_ball_iff {w : ℂ} :
    w ∈ luneKernel '' Metric.ball (0 : ℂ) 1 ↔ ‖w ^ 2 - 1‖ < 2 * ‖w‖ ∧ 0 < w.re := by
  refine ⟨fun hw ↦ ?_, fun ⟨hlt, hre⟩ ↦ ?_⟩
  · refine ⟨norm_sq_sub_one_lt_of_mem_image_luneKernel hw, ?_⟩
    rcases hw with ⟨z, hz, rfl⟩
    exact isNormalizedCaratheodory_luneKernel.re_pos hz
  · have hw0 : w ≠ 0 := fun h0 ↦ by subst h0; simp at hre
    let z : ℂ := (w ^ 2 - 1) / (2 * w)
    have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_ofNat, div_lt_one]
      · exact hlt
      · exact mul_pos two_pos (norm_pos_iff.mpr hw0)
    refine ⟨z, hz_mem, ?_⟩
    let u : ℂ := (w ^ 2 + 1) / (2 * w)
    have hu_sq : u ^ 2 = 1 + z ^ 2 := by
      dsimp only [u, z]
      field_simp [hw0]
      ring
    have hsqrt_sq : ((1 + z ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 + z ^ 2 := by
      have hsub := luneKernel_sub_sq hz_mem
      rwa [luneKernel_apply, add_sub_cancel_left] at hsub
    have hu_re : 0 < u.re := by
      have hu_eq : u = (1 / 2 : ℂ) * (w + w⁻¹) := by
        dsimp only [u]
        field_simp [hw0]
      have hinv_re : (w⁻¹).re = w.re / Complex.normSq w := Complex.inv_re w
      have hnsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
      have hre_form : ((1 / 2 : ℂ) * (w + w⁻¹)).re =
          (1 / 2 : ℝ) * (w.re + w.re / Complex.normSq w) := by
        simp only [one_div, add_re, hinv_re, mul_re, inv_re, re_ofNat, im_ofNat, inv_im,
          normSq_ofNat]
        ring
      rw [hu_eq, hre_form]
      positivity
    have hsqrt_re_ne : ∀ t ∈ Metric.ball (0 : ℂ) 1,
        ((1 + t ^ 2) ^ (1 / 2 : ℂ)).re ≠ 0 := fun t ht h0 ↦ by
      have hsqt := luneKernel_sub_sq ht
      have him_sq : (1 + t ^ 2).re = -((1 + t ^ 2) ^ (1 / 2 : ℂ)).im ^ 2 := by
        have hre_sq := congrArg Complex.re hsqt
        simp only [luneKernel_apply, add_sub_cancel_left] at hre_sq
        rw [sq, Complex.mul_re, h0] at hre_sq
        linarith
      have hpos := one_add_sq_re_pos ht
      nlinarith [sq_nonneg ((1 + t ^ 2) ^ (1 / 2 : ℂ)).im]
    have hsqrt_re : 0 < ((1 + z ^ 2) ^ (1 / 2 : ℂ)).re := by
      have hconn : IsConnected ((fun t : ℂ ↦ ((1 + t ^ 2) ^ (1 / 2 : ℂ)).re) ''
          Metric.ball (0 : ℂ) 1) :=
        ((convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr one_pos)).image
          (fun t : ℂ ↦ ((1 + t ^ 2) ^ (1 / 2 : ℂ)).re)
          (Complex.continuous_re.comp_continuousOn
            ((differentiableOn_luneKernel.sub differentiableOn_id).continuousOn.congr
              fun t _ ↦ by simp [luneKernel_apply]))
      by_contra hle
      have h0_val : ((1 + (0 : ℂ) ^ 2) ^ (1 / 2 : ℂ)).re = 1 := by simp
      rcases hconn.Icc_subset (mem_image_of_mem _ hz_mem)
        ⟨0, mem_ball_self one_pos, h0_val⟩ ⟨not_lt.mp hle, zero_le_one⟩ with ⟨t, ht, ht0⟩
      exact hsqrt_re_ne t ht ht0
    have hsqrt_eq_u : (1 + z ^ 2) ^ (1 / 2 : ℂ) = u := by
      have hdiff : ((1 + z ^ 2) ^ (1 / 2 : ℂ) - u) * ((1 + z ^ 2) ^ (1 / 2 : ℂ) + u) = 0 := by
        linear_combination hsqrt_sq - hu_sq
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact sub_eq_zero.mp h1
      · exfalso
        have hre0 := congrArg Complex.re h2
        simp only [add_re, zero_re] at hre0
        linarith
    rw [luneKernel_apply, hsqrt_eq_u]
    dsimp only [z, u]
    field_simp [hw0]
    ring

private lemma hasDerivAt_luneKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt luneKernel (1 + z * (1 + z ^ 2) ^ (-1 / 2 : ℂ)) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_id' z).pow 2).const_add (1 : ℂ)
  have h2 := h1.cpow_const (c := (1 / 2 : ℂ)) (one_add_sq_mem_slitPlane hz)
  have h3 := (hasDerivAt_id' z).add h2
  refine h3.congr_deriv ?_
  have hexp : (1 / 2 : ℂ) - 1 = (-1 / 2 : ℂ) := by ring
  rw [hexp]
  ring

/-- First three Taylor coefficients at `0` of `luneKernel`: $q_1 = 1$, $q_2 = 1/2$, $q_3 = 0$. -/
theorem taylorCoeffZero_luneKernel_one_two_three :
    taylorCoeffZero luneKernel 1 = 1 ∧
      taylorCoeffZero luneKernel 2 = 1 / 2 ∧
      taylorCoeffZero luneKernel 3 = 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd_ev : deriv luneKernel =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 1 + z * (1 + z ^ 2) ^ (-1 / 2 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact (hasDerivAt_luneKernel hz).deriv
  have hq1 : deriv luneKernel 0 = 1 := by
    rw [hd_ev.self_of_nhds]
    simp
  have haux_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ 1 + w * (1 + w ^ 2) ^ (-1 / 2 : ℂ))
        ((1 + z ^ 2) ^ (-1 / 2 : ℂ) +
          z * ((-1 / 2 : ℂ) * (1 + z ^ 2) ^ (-3 / 2 : ℂ) * (2 * z))) z := fun z hz ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w ^ 2) (2 * z) z := by
      simpa using ((hasDerivAt_id' z).pow 2).const_add (1 : ℂ)
    have h2 := h1.cpow_const (c := (-1 / 2 : ℂ)) (one_add_sq_mem_slitPlane hz)
    have h3 := ((hasDerivAt_id' z).mul h2).const_add (1 : ℂ)
    refine h3.congr_deriv ?_
    have hexp : (-1 / 2 : ℂ) - 1 = (-3 / 2 : ℂ) := by ring
    rw [hexp]
    ring
  have hd2_ev : deriv (deriv luneKernel) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (1 + z ^ 2) ^ (-1 / 2 : ℂ) - z ^ 2 * (1 + z ^ 2) ^ (-3 / 2 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd_ev.eventuallyEq_nhds] with z hz hev
    rw [hev.deriv_eq, (haux_deriv z hz).deriv]
    ring
  have hq2 : deriv (deriv luneKernel) 0 = 1 := by
    rw [hd2_ev.self_of_nhds]
    simp
  have haux2_deriv : HasDerivAt
      (fun w : ℂ ↦ (1 + w ^ 2) ^ (-1 / 2 : ℂ) - w ^ 2 * (1 + w ^ 2) ^ (-3 / 2 : ℂ)) 0 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w ^ 2) (2 * (0 : ℂ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).pow 2).const_add (1 : ℂ)
    have h2 := h1.cpow_const (c := (-1 / 2 : ℂ)) (one_add_sq_mem_slitPlane h0)
    have h3 := h1.cpow_const (c := (-3 / 2 : ℂ)) (one_add_sq_mem_slitPlane h0)
    have h4 : HasDerivAt (fun w : ℂ ↦ w ^ 2) ((2 : ℕ) * (0 : ℂ) ^ (2 - 1) * 1) 0 :=
      (hasDerivAt_id' (0 : ℂ)).pow 2
    refine (h2.sub (h4.mul h3)).congr_deriv ?_
    ring
  have hq3 : deriv (deriv (deriv luneKernel)) 0 = 0 := by
    rw [hd2_ev.deriv_eq, haux2_deriv.deriv]
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_one, hq1]
  · rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hq2]
  · rw [Complex.taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hq3]
    norm_num

end LuneKernel

/-! ### 2. Subordination, starlike lune class $\mathcal{S}^*_{\text{\leftmoon}}$, and convex lune
class $\mathcal{C}_{\text{\leftmoon}}$ -/

section LuneFunctionClasses

/-- Analytic subordination on `Metric.ball (0 : ℂ) 1` via a Schwarz self-map fixing `0`. -/
theorem isSubordinate_iff_exists_schwarz {f g : ℂ → ℂ} :
    IsSubordinate f g ↔ ∃ w : ℂ → ℂ, IsSchwarzMap w ∧ Set.EqOn f (g ∘ w) (Metric.ball 0 1) :=
  Complex.isSubordinate_iff

/-- Univalent subordination characterization: for analytic `f, g` on `Metric.ball (0 : ℂ) 1` with
`g` injective on `Metric.ball (0 : ℂ) 1`, `f ≺ g` holds if and only if `f 0 = g 0` and
`f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1`. -/
theorem isSubordinate_iff_image_subset_of_injOn {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hinj : Set.InjOn g (Metric.ball 0 1)) :
    IsSubordinate f g ↔ f 0 = g 0 ∧ f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1 :=
  Complex.isSubordinate_iff_of_injOn hf hg hinj

/-- The class $\mathcal{S}^*_{\text{\leftmoon}}$ of starlike functions associated with the lune:
normalized analytic functions $f \in \mathcal{A}$ with nonvanishing `dslope f 0` on
`Metric.ball (0 : ℂ) 1` such that $z f'(z) / f(z) \prec q(z) = z + \sqrt{1 + z^2}$. -/
def IsStarlikeLune (f : ℂ → ℂ) : Prop :=
  IsMaMindaStarlike luneKernel f

/-- Definitional characterization of `IsStarlikeLune`. -/
@[simp, grind =]
theorem isStarlikeLune_iff {f : ℂ → ℂ} :
    IsStarlikeLune f ↔ IsMaMindaStarlike luneKernel f := Iff.rfl

/-- Every function in $\mathcal{S}^*_{\text{\leftmoon}}$ is normalized univalent
(`Complex.IsSchlicht`). -/
theorem IsStarlikeLune.isSchlicht {f : ℂ → ℂ} (hf : IsStarlikeLune f) : IsSchlicht f :=
  Complex.IsMaMindaStarlike.isSchlicht isNormalizedCaratheodory_luneKernel hf

/-- Every function in $\mathcal{S}^*_{\text{\leftmoon}}$ is normalized analytic. -/
theorem IsStarlikeLune.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsStarlikeLune f) :
    IsNormalizedAnalytic f :=
  Complex.IsMaMindaStarlike.isNormalizedAnalytic hf

/-- Every function in $\mathcal{S}^*_{\text{\leftmoon}}$ satisfies the lune inequality
`‖(logDerivNormalized f z) ^ 2 - 1‖ ≤ 2 * ‖logDerivNormalized f z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStarlikeLune.norm_logDerivNormalized_sq_sub_one_le {f : ℂ → ℂ}
    (hf : IsStarlikeLune f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(logDerivNormalized f z) ^ 2 - 1‖ ≤ 2 * ‖logDerivNormalized f z‖ := by
  have hmem : logDerivNormalized f z ∈ luneKernel '' Metric.ball (0 : ℂ) 1 :=
    hf.isSubordinate.image_subset (mem_image_of_mem _ hz)
  exact (norm_sq_sub_one_lt_of_mem_image_luneKernel hmem).le

/-- Equivalence between lune subordination and the Raina–Sokół modulus inequality on
$\mathcal{S}$: $f \in \mathcal{S}^*_{\text{\leftmoon}}$ if and only if $f \in \mathcal{S}$ and
$|(z f'(z) / f(z))^2 - 1| \le 2 |z f'(z) / f(z)|$ on $\mathbb{D}$. -/
theorem isStarlikeLune_iff_isSchlicht_and_norm_le {f : ℂ → ℂ} :
    IsStarlikeLune f ↔
      IsSchlicht f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖(logDerivNormalized f z) ^ 2 - 1‖ ≤ 2 * ‖logDerivNormalized f z‖ := by
  refine ⟨fun hf ↦ ⟨hf.isSchlicht, fun _ hz ↦ hf.norm_logDerivNormalized_sq_sub_one_le hz⟩,
    fun ⟨hf, hle⟩ ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let F : ℂ → ℂ := logDerivNormalized f
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball h0
      hf.isNormalizedAnalytic.differentiableOn (fun _ hz ↦ hf.dslope_ne_zero hz)
  have hF_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0 := fun z hz h0' ↦ by
    have h := hle z hz
    change ‖(F z) ^ 2 - 1‖ ≤ 2 * ‖F z‖ at h
    rw [h0'] at h
    norm_num at h
  let G : ℂ → ℂ := fun z ↦ ((F z) ^ 2 - 1) / (2 * F z)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := fun z hz ↦ by
    have hFz : DifferentiableAt ℂ F z := hF_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    exact ((hFz.pow 2).sub_const 1 |>.div (hFz.const_mul 2)
      (mul_ne_zero two_ne_zero (hF_ne z hz))).differentiableWithinAt
  have hG0 : G 0 = 0 := by simp [G, F, logDerivNormalized_zero]
  have hG_maps : Set.MapsTo G (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    dsimp only [G]
    rw [norm_div, norm_mul, Complex.norm_ofNat,
      div_le_one (mul_pos two_pos (norm_pos_iff.mpr (hF_ne z hz)))]
    exact hle z hz
  have hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(F z) ^ 2 - 1‖ < 2 * ‖F z‖ := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hGz : ‖G z‖ ≤ ‖z‖ := Complex.norm_le_norm_of_mapsTo_ball hG_diff hG_maps hG0 hz1
    have hGz_lt : ‖G z‖ < 1 := hGz.trans_lt hz1
    dsimp only [G] at hGz_lt
    rwa [norm_div, norm_mul, Complex.norm_ofNat,
      div_lt_one (mul_pos two_pos (norm_pos_iff.mpr (hF_ne z hz)))] at hGz_lt
  have hF_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (F z).re := fun z hz ↦ by
    have hconn : IsConnected ((fun w : ℂ ↦ (F w).re) '' Metric.ball (0 : ℂ) 1) :=
      ((convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr one_pos)).image
        (fun w ↦ (F w).re) (Complex.continuous_re.comp_continuousOn hF_diff.continuousOn)
    by_contra hle0
    have hF0_re : (F 0).re = 1 := by simp [F, logDerivNormalized_zero]
    rcases hconn.Icc_subset (mem_image_of_mem _ hz)
      ⟨0, h0, hF0_re⟩ ⟨not_lt.mp hle0, zero_le_one⟩ with ⟨w, hw, hw0⟩
    exact re_ne_zero_of_norm_sq_sub_one_lt (hlt w hw) hw0
  rw [isStarlikeLune_iff, isMaMindaStarlike_iff]
  refine ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.dslope_ne_zero hz,
    isSubordinate_of_injOn hF_diff differentiableOn_luneKernel injOn_luneKernel_ball
      (by simp [logDerivNormalized_zero]) ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact mem_image_luneKernel_ball_iff.mpr ⟨hlt z hz, hF_re z hz⟩

/-- The identity map belongs to $\mathcal{S}^*_{\text{\leftmoon}}$. -/
theorem isStarlikeLune_id : IsStarlikeLune id :=
  isMaMindaStarlike_id_of_map_zero_eq_one luneKernel_zero

private lemma logDerivNormalized_conj_unit {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) {u : ℂ} (hu : ‖u‖ = 1) :
    let fu := fun z ↦ u⁻¹ * f (u * z)
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope fu 0 z ≠ 0) ∧
      Set.EqOn (logDerivNormalized fu) (fun z ↦ logDerivNormalized f (u * z))
        (Metric.ball 0 1) := by
  intro fu
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hfu_norm : IsNormalizedAnalytic fu := hf.conj_unit hu
  have huz_mem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → u * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hdslope : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope fu 0 z = dslope f 0 (u * z) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [mul_zero, dslope_same, hfu_norm.deriv_zero, hf.dslope_zero]
    · rw [hfu_norm.dslope_eq_div hz0, hf.dslope_eq_div (mul_ne_zero hu_ne hz0)]
      dsimp only [fu]; field_simp [hu_ne, hz0]
  have hd_fu : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope fu 0 z ≠ 0 := fun z hz ↦ by
    rw [hdslope z hz]; exact hd (u * z) (huz_mem hz)
  refine ⟨hd_fu, fun z hz ↦ ?_⟩
  have hdf : DifferentiableAt ℂ f (u * z) :=
    hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (huz_mem hz))
  have hdfu : HasDerivAt fu (u⁻¹ * (deriv f (u * z) * u)) z := by
    have hcomp : HasDerivAt fu (u⁻¹ * (deriv f (u * z) * (u * 1))) z :=
      (hdf.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul u)).const_mul u⁻¹
    exact hcomp.congr_deriv (by ring)
  dsimp only
  rw [hfu_norm.logDerivNormalized_eq_deriv_div_dslope hz (hd_fu z hz),
    hf.logDerivNormalized_eq_deriv_div_dslope (huz_mem hz) (hd (u * z) (huz_mem hz)),
    hdfu.deriv, hdslope z hz]
  field_simp [hu_ne]

/-- Unit-circle conjugation preserves $\mathcal{S}^*_{\text{\leftmoon}}$. -/
theorem IsStarlikeLune.conj_unit {f : ℂ → ℂ} (hf : IsStarlikeLune f) {u : ℂ} (hu : ‖u‖ = 1) :
    IsStarlikeLune (fun z ↦ u⁻¹ * f (u * z)) := by
  obtain ⟨hd_fu, hlog_eq⟩ := logDerivNormalized_conj_unit hf.isNormalizedAnalytic
    (fun _ hz ↦ hf.dslope_ne_zero hz) hu
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf.isSubordinate
  have huz_mem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → u * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz; rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz
  let ωu : ℂ → ℂ := fun z ↦ ω (u * z)
  have hωu : IsSchwarzMap ωu := isSchwarzMap_iff.mpr
    ⟨hω.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id)
        (fun _ hz ↦ huz_mem hz),
      fun _ hz ↦ hω.mapsTo (huz_mem hz), by simp [ωu, hω.map_zero]⟩
  rw [isStarlikeLune_iff, isMaMindaStarlike_iff]
  exact ⟨hf.isNormalizedAnalytic.conj_unit hu, hd_fu,
    isSubordinate_iff.mpr ⟨ωu, hωu, fun z hz ↦ (hlog_eq hz).trans (hsub (huz_mem hz))⟩⟩

/-- Rotation `rotateNormalized θ f` preserves $\mathcal{S}^*_{\text{\leftmoon}}$. -/
theorem IsStarlikeLune.rotateNormalized {f : ℂ → ℂ} (hf : IsStarlikeLune f) (θ : ℝ) :
    IsStarlikeLune (Complex.rotateNormalized θ f) := by
  have hu : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
    simp [mul_comm I]
  have heq : Complex.rotateNormalized θ f =
      fun z ↦ (Complex.exp (I * (θ : ℂ)))⁻¹ * f (Complex.exp (I * (θ : ℂ)) * z) := by
    ext z; rw [rotateNormalized_apply, ← Complex.exp_neg, neg_mul]
  rw [heq]
  exact hf.conj_unit hu

/-- The class $\mathcal{C}_{\text{\leftmoon}}$ of convex functions associated with the lune:
normalized analytic functions $f \in \mathcal{A}$ with nonvanishing derivative on
`Metric.ball (0 : ℂ) 1` such that $1 + z f''(z) / f'(z) \prec q(z) = z + \sqrt{1 + z^2}$. -/
def IsConvexLune (f : ℂ → ℂ) : Prop :=
  IsMaMindaConvex luneKernel f

/-- Definitional characterization of `IsConvexLune`. -/
@[simp, grind =]
theorem isConvexLune_iff {f : ℂ → ℂ} :
    IsConvexLune f ↔ IsMaMindaConvex luneKernel f := Iff.rfl

/-- Every function in $\mathcal{C}_{\text{\leftmoon}}$ is normalized univalent
(`Complex.IsSchlicht`). -/
theorem IsConvexLune.isSchlicht {f : ℂ → ℂ} (hf : IsConvexLune f) : IsSchlicht f :=
  Complex.IsMaMindaConvex.isSchlicht isNormalizedCaratheodory_luneKernel hf

/-- Every function in $\mathcal{C}_{\text{\leftmoon}}$ is normalized analytic. -/
theorem IsConvexLune.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsConvexLune f) :
    IsNormalizedAnalytic f :=
  Complex.IsMaMindaConvex.isNormalizedAnalytic hf

/-- The identity map belongs to $\mathcal{C}_{\text{\leftmoon}}$. -/
theorem isConvexLune_id : IsConvexLune id :=
  isMaMindaConvex_id_of_map_zero_eq_one luneKernel_zero

/-- Alexander's duality bridge: a normalized analytic function $f$ with nonvanishing derivative on
`Metric.ball (0 : ℂ) 1` belongs to $\mathcal{C}_{\text{\leftmoon}}$ if and only if
$z \mapsto z f'(z)$ belongs to $\mathcal{S}^*_{\text{\leftmoon}}$. -/
theorem isConvexLune_iff_isStarlikeLune_mul_deriv {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) :
    IsConvexLune f ↔ IsStarlikeLune (fun z ↦ z * deriv f z) := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_id.mul hf1
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (deriv f z + z * deriv (deriv f) z) z := fun z hz ↦ by
    have hd1 : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
      (hf1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    simpa [g, one_mul] using (hasDerivAt_id' z).fun_mul hd1
  have hg_norm : IsNormalizedAnalytic g :=
    isNormalizedAnalytic_iff.mpr ⟨hg_diff, by simp [g],
      by simpa [hf.deriv_zero] using (hg_deriv 0 h0).deriv⟩
  have hdslope_g : Set.EqOn (dslope g 0) (deriv f) (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hg_norm.deriv_zero, hf.deriv_zero]
    · rw [hg_norm.dslope_eq_div hz0]
      dsimp only [g]
      exact mul_div_cancel_left₀ _ hz0
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 := fun z hz ↦ by
    rw [hdslope_g hz]
    exact hf' z hz
  have hlog_eq : Set.EqOn (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z)
      (logDerivNormalized g) (Metric.ball 0 1) := fun z hz ↦ by
    rw [hg_norm.logDerivNormalized_eq_deriv_div_dslope hz (hdslope_ne z hz),
      (hg_deriv z hz).deriv, hdslope_g hz]
    have hne := hf' z hz
    field_simp [hne]
  rw [isConvexLune_iff, isMaMindaConvex_iff, isStarlikeLune_iff, isMaMindaStarlike_iff]
  refine ⟨fun ⟨_, _, hsub⟩ ↦ ⟨hg_norm, hdslope_ne, hsub.congr_left hlog_eq⟩,
    fun ⟨_, _, hsub⟩ ↦ ⟨hf, hf', hsub.congr_left hlog_eq.symm⟩⟩

/-- Unit-circle conjugation preserves $\mathcal{C}_{\text{\leftmoon}}$. -/
theorem IsConvexLune.conj_unit {f : ℂ → ℂ} (hf : IsConvexLune f) {u : ℂ} (hu : ‖u‖ = 1) :
    IsConvexLune (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have huz_mem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → u * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz; rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz
  let fu : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hdfu : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv fu z = deriv f (u * z) := fun z hz ↦ by
    have hdf : DifferentiableAt ℂ f (u * z) :=
      hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (huz_mem hz))
    have hd : HasDerivAt fu (u⁻¹ * (deriv f (u * z) * u)) z := by
      have hcomp : HasDerivAt fu (u⁻¹ * (deriv f (u * z) * (u * 1))) z :=
        (hdf.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul u)).const_mul u⁻¹
      exact hcomp.congr_deriv (by ring)
    rw [hd.deriv]; field_simp [hu_ne]
  have hdfu_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv fu z ≠ 0 := fun z hz ↦ by
    rw [hdfu z hz]; exact hf.deriv_ne_zero (huz_mem hz)
  rw [isConvexLune_iff_isStarlikeLune_mul_deriv (hf.isNormalizedAnalytic.conj_unit hu) hdfu_ne]
  have hg : IsStarlikeLune (fun z ↦ z * deriv f z) :=
    (isConvexLune_iff_isStarlikeLune_mul_deriv hf.isNormalizedAnalytic
      (fun _ hz ↦ hf.deriv_ne_zero hz)).mp hf
  refine (hg.conj_unit hu).congr (fun z hz ↦ ?_)
  dsimp only
  rw [hdfu z hz]
  field_simp [hu_ne]

/-- Rotation `rotateNormalized θ f` preserves $\mathcal{C}_{\text{\leftmoon}}$. -/
theorem IsConvexLune.rotateNormalized {f : ℂ → ℂ} (hf : IsConvexLune f) (θ : ℝ) :
    IsConvexLune (Complex.rotateNormalized θ f) := by
  have hu : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
    simp [mul_comm I]
  have heq : Complex.rotateNormalized θ f =
      fun z ↦ (Complex.exp (I * (θ : ℂ)))⁻¹ * f (Complex.exp (I * (θ : ℂ)) * z) := by
    ext z; rw [rotateNormalized_apply, ← Complex.exp_neg, neg_mul]
  rw [heq]
  exact hf.conj_unit hu

end LuneFunctionClasses

end Papers.arxiv_2307_02741
