module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v1,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiConcave
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Differentiability

/-!
# Integral Alexandrov Taylor Estimate for Semiconcave Functions

This module formalizes the local semiconcavity predicate (`IsLambdaConcaveOn`) and the integral
second-order Alexandrov-type Taylor remainder estimate on Euclidean balls from Section 3.2
(Definition 3.4 and Lemma 3.6, after Carlier–Pegon–Tamanini) of Nenna and Pegon,
*Convergence rate of entropy-regularized multi-marginal optimal transport costs* (2024),
proved under standard Lean axioms.

## Main Definitions & Results

* `Papers.«arxiv-2307.03023».IsLambdaConcaveOn`: `λ`-concavity on a subset `Ω` of a real inner
  product space, defined as concavity of `y ↦ f y - (λ / 2) * ‖y‖ ^ 2` on `Ω`.
* `Papers.«arxiv-2307.03023».isLambdaConcaveOn_iff_convexOn`,
  `Papers.«arxiv-2307.03023».IsLambdaConcaveOn.mono`,
  `Papers.«arxiv-2307.03023».isLambdaConcaveOn_iff_isSemiConcaveOn`,
  `Papers.«arxiv-2307.03023».IsLambdaConcaveOn.taylor_le`,
  `Papers.«arxiv-2307.03023».IsLambdaConcaveOn.iInf`, and
  `Papers.«arxiv-2307.03023».isLambdaConcaveOn_of_contDiffOn_two`: calculus,
  `TauCeti.IsSemiConcaveOn` bridge, infimum stability, and `C^2` regularity criteria for
  `λ`-concave functions.
* `Papers.«arxiv-2307.03023».alexandrovIntegralConst`,
  `Papers.«arxiv-2307.03023».integral_alexandrov_taylor_ball`, and
  `Papers.«arxiv-2307.03023».integral_alexandrov_taylor_ball_diam`: explicit dimensional constant
  and integral second-order Taylor remainder bounds for Lipschitz `λ`-concave functions on open
  Euclidean balls.
-/

@[expose] public section

namespace Papers.arxiv_2307_03023

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

section LambdaConcave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real-valued function `f` on `Ω` is `lam`-concave if `y ↦ f y - (lam / 2) * ‖y‖ ^ 2` is
concave on `Ω`. -/
def IsLambdaConcaveOn (lam : ℝ) (Ω : Set E) (f : E → ℝ) : Prop :=
  ConcaveOn ℝ Ω (fun y ↦ f y - (lam / 2) * ‖y‖ ^ 2)

/-- `lam`-concavity of `f` is equivalent to convexity of `y ↦ (lam / 2) * ‖y‖ ^ 2 - f y`. -/
theorem isLambdaConcaveOn_iff_convexOn {lam : ℝ} {Ω : Set E} {f : E → ℝ} :
    IsLambdaConcaveOn lam Ω f ↔ ConvexOn ℝ Ω (fun y ↦ (lam / 2) * ‖y‖ ^ 2 - f y) :=
  ⟨fun hf ↦ hf.neg.congr fun _ _ ↦ by simp, fun hf ↦ hf.neg.congr fun _ _ ↦ by simp⟩

/-- The squared norm `y ↦ ‖y‖ ^ 2` is convex on any convex subset of a real inner product
space. -/
theorem convexOn_norm_sq {Ω : Set E} (hΩ : Convex ℝ Ω) :
    ConvexOn ℝ Ω (fun y : E ↦ ‖y‖ ^ 2) :=
  ((TauCeti.isSemiConvexOn_norm_sq Ω).convexOn_add_half_mul_norm_sq hΩ).congr
    fun _ _ ↦ by simp

/-- Monotonicity of `IsLambdaConcaveOn` in the semiconcavity parameter `lam`. -/
theorem IsLambdaConcaveOn.mono {lam₁ lam₂ : ℝ} {Ω : Set E} {f : E → ℝ}
    (h : lam₁ ≤ lam₂) (hf : IsLambdaConcaveOn lam₁ Ω f) :
    IsLambdaConcaveOn lam₂ Ω f :=
  (hf.add ((convexOn_norm_sq hf.1).smul (c := (lam₂ - lam₁) / 2)
    (by linarith)).neg).congr fun _ _ ↦ by simp; ring

/-- Paraboloid `lam`-semiconcavity (`TauCeti.IsSemiConcaveOn`) on a convex set `Ω` implies
`IsLambdaConcaveOn lam Ω f`. -/
theorem isLambdaConcaveOn_of_isSemiConcaveOn {lam : ℝ} {Ω : Set E} {f : E → ℝ}
    (hΩ : Convex ℝ Ω) (hf : TauCeti.IsSemiConcaveOn lam Ω f) :
    IsLambdaConcaveOn lam Ω f :=
  (isLambdaConcaveOn_iff_convexOn).2 (hf.convexOn_half_mul_norm_sq_sub hΩ)

/-- On an open convex subset of a finite-dimensional real inner product space,
`IsLambdaConcaveOn` is equivalent to `TauCeti.IsSemiConcaveOn`. -/
theorem isLambdaConcaveOn_iff_isSemiConcaveOn [FiniteDimensional ℝ E] {lam : ℝ} {Ω : Set E}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {f : E → ℝ} :
    IsLambdaConcaveOn lam Ω f ↔ TauCeti.IsSemiConcaveOn lam Ω f :=
  (isLambdaConcaveOn_iff_convexOn).trans (TauCeti.isSemiConcaveOn_iff_convexOn hΩo hΩc).symm

/-- On an open subset of a finite-dimensional real inner product space,
`IsLambdaConcaveOn lam Ω f` implies `TauCeti.IsSemiConcaveOn lam Ω f`. -/
theorem isSemiConcaveOn_of_isLambdaConcaveOn [FiniteDimensional ℝ E] {lam : ℝ} {Ω : Set E}
    (hΩo : IsOpen Ω) {f : E → ℝ} (hf : IsLambdaConcaveOn lam Ω f) :
    TauCeti.IsSemiConcaveOn lam Ω f :=
  (isLambdaConcaveOn_iff_isSemiConcaveOn hΩo hf.1).1 hf

/-- `lam`-concavity of `f` on `Ω` is equivalent to convexity of `y ↦ (lam / 2) * ‖y - x₀‖ ^ 2 - f y`
for any reference center `x₀ : E`. -/
theorem isLambdaConcaveOn_iff_convexOn_sub_norm_sq_centered {lam : ℝ} {Ω : Set E} {f : E → ℝ}
    (x₀ : E) :
    IsLambdaConcaveOn lam Ω f ↔ ConvexOn ℝ Ω (fun y ↦ (lam / 2) * ‖y - x₀‖ ^ 2 - f y) := by
  rw [isLambdaConcaveOn_iff_convexOn]
  have haff : ∀ c : ℝ, Convex ℝ Ω →
      ConvexOn ℝ Ω (fun y : E ↦ c * ⟪y, x₀⟫_ℝ - (c / 2) * ‖x₀‖ ^ 2) := fun c hΩ ↦
    ⟨hΩ, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have : (c / 2) * ‖x₀‖ ^ 2 = (a + b) * ((c / 2) * ‖x₀‖ ^ 2) := by rw [hab, one_mul]
      linarith⟩
  refine ⟨fun h ↦ (h.add (haff (-lam) h.1)).congr fun y _ ↦ ?_,
    fun h ↦ (h.add (haff lam h.1)).congr fun y _ ↦ ?_⟩ <;>
    · simp only [Pi.add_apply]; rw [norm_sub_sq_real]; ring

/-- First-order Taylor upper bound for a `lam`-concave function at a point of differentiability:
`f y - (f x + ⟪gradient f x, y - x⟫) ≤ (lam / 2) * ‖y - x‖ ^ 2`. -/
theorem IsLambdaConcaveOn.taylor_le [CompleteSpace E] {lam : ℝ} {Ω : Set E} {f : E → ℝ}
    (hf : IsLambdaConcaveOn lam Ω f) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hdiff : DifferentiableAt ℝ f x) :
    f y - (f x + ⟪gradient f x, y - x⟫_ℝ) ≤ (lam / 2) * ‖y - x‖ ^ 2 := by
  let g : E → ℝ := fun z ↦ (lam / 2) * ‖z - x‖ ^ 2 - f z
  have hg : ConvexOn ℝ Ω g := (isLambdaConcaveOn_iff_convexOn_sub_norm_sq_centered x).1 hf
  have hq : HasFDerivAt (fun z ↦ (lam / 2) * ‖z - x‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
    refine HasFDerivAt.of_isLittleO (Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_)
    rw [Metric.eventually_nhds_iff]
    by_cases hlam0 : lam = 0
    · refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
      simp only [hlam0, zero_div, zero_mul, sub_zero, zero_apply, norm_zero]
      positivity
    · have hlam_pos : 0 < |lam| := abs_pos.2 hlam0
      refine ⟨ε / |lam|, div_pos hε hlam_pos, fun z hz ↦ ?_⟩
      rw [dist_eq_norm] at hz
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, zero_apply, Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_ofNat,
        abs_pow, abs_norm]
      have hsq : |lam| / 2 * ‖z - x‖ ^ 2 ≤ |lam| * ‖z - x‖ * ‖z - x‖ := by
        nlinarith [sq_nonneg ‖z - x‖, norm_nonneg (z - x)]
      have hmul : |lam| * ‖z - x‖ ≤ ε := (le_div_iff₀' hlam_pos).1 hz.le
      nlinarith [norm_nonneg (z - x)]
  have hg_fderiv : HasFDerivAt g (-fderiv ℝ f x) x := by
    rw [← zero_sub (fderiv ℝ f x)]
    exact hq.sub hdiff.hasFDerivAt
  have hconv1d : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ g (AffineMap.lineMap x y t)) :=
    (hg.comp_affineMap (AffineMap.lineMap x y)).subset
      (fun _ ht ↦ hg.1.lineMap_mem hx hy ht) (convex_Icc 0 1)
  have hderiv1d : HasDerivAt (fun t : ℝ ↦ g (AffineMap.lineMap x y t))
      ((-fderiv ℝ f x) (y - x)) 0 := by
    have hg0 : HasFDerivAt g (-fderiv ℝ f x) (AffineMap.lineMap x y (0 : ℝ)) := by
      rwa [AffineMap.lineMap_apply_zero]
    exact hg0.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  have hslope := hconv1d.le_slope_of_hasDerivAt (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_lt_one hderiv1d
  rw [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero,
    div_one] at hslope
  have hgrad : fderiv ℝ f x (y - x) = ⟪gradient f x, y - x⟫_ℝ := by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  simp only [neg_apply, hgrad, g, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub, sub_neg_eq_add] at hslope
  linarith

/-- Pointwise infimum of a nonempty family of `lam`-concave functions is `lam`-concave. -/
theorem IsLambdaConcaveOn.iInf {ι : Type*} [Nonempty ι] {lam : ℝ} {Ω : Set E}
    {g : ι → E → ℝ} (hg : ∀ i, IsLambdaConcaveOn lam Ω (g i))
    (hbdd : ∀ y ∈ Ω, BddBelow (Set.range fun i ↦ g i y)) :
    IsLambdaConcaveOn lam Ω (fun y ↦ ⨅ i, g i y) := by
  rw [isLambdaConcaveOn_iff_convexOn]
  have hconv : ∀ i, ConvexOn ℝ Ω (fun y ↦ (lam / 2) * ‖y‖ ^ 2 - g i y) :=
    fun i ↦ (isLambdaConcaveOn_iff_convexOn).1 (hg i)
  have hΩ : Convex ℝ Ω := (hconv (Classical.arbitrary ι)).1
  have heq : ∀ y ∈ Ω, (lam / 2) * ‖y‖ ^ 2 - ⨅ i, g i y =
      ⨆ i, ((lam / 2) * ‖y‖ ^ 2 - g i y) := by
    intro y hy
    obtain ⟨b, hb⟩ := hbdd y hy
    have hbdd_above : BddAbove (Set.range fun i ↦ (lam / 2) * ‖y‖ ^ 2 - g i y) := by
      refine ⟨(lam / 2) * ‖y‖ ^ 2 - b, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hbi : b ≤ g i y := hb ⟨i, rfl⟩
      linarith
    refine le_antisymm ?_ ?_
    · rw [sub_le_iff_le_add]
      have hle : (lam / 2) * ‖y‖ ^ 2 - (⨆ i, ((lam / 2) * ‖y‖ ^ 2 - g i y)) ≤ ⨅ i, g i y := by
        refine le_ciInf fun i ↦ ?_
        have h1 : (lam / 2) * ‖y‖ ^ 2 - g i y ≤ ⨆ j, ((lam / 2) * ‖y‖ ^ 2 - g j y) :=
          le_ciSup hbdd_above i
        linarith
      linarith
    · refine ciSup_le fun i ↦ ?_
      have h1 : ⨅ j, g j y ≤ g i y := ciInf_le ⟨b, hb⟩ i
      linarith
  refine ⟨hΩ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  rw [heq x hx, heq y hy, heq (a • x + b • y) (hΩ hx hy ha hb hab)]
  refine ciSup_le fun i ↦ ?_
  have hstep := (hconv i).2 hx hy ha hb hab
  dsimp only [smul_eq_mul] at hstep
  obtain ⟨bx, hbx⟩ := hbdd x hx
  obtain ⟨by_, hby⟩ := hbdd y hy
  have hax : (lam / 2) * ‖x‖ ^ 2 - g i x ≤ ⨆ j, ((lam / 2) * ‖x‖ ^ 2 - g j x) := by
    refine le_ciSup (f := fun j ↦ (lam / 2) * ‖x‖ ^ 2 - g j x) ⟨(lam / 2) * ‖x‖ ^ 2 - bx, ?_⟩ i
    rintro _ ⟨j, rfl⟩; have := hbx ⟨j, rfl⟩; linarith
  have hay : (lam / 2) * ‖y‖ ^ 2 - g i y ≤ ⨆ j, ((lam / 2) * ‖y‖ ^ 2 - g j y) := by
    refine le_ciSup (f := fun j ↦ (lam / 2) * ‖y‖ ^ 2 - g j y) ⟨(lam / 2) * ‖y‖ ^ 2 - by_, ?_⟩ i
    rintro _ ⟨j, rfl⟩; have := hby ⟨j, rfl⟩; linarith
  nlinarith

/-- A `C^2` function on an open ball `Metric.ball x₀ R` whose second Fréchet derivative has
operator norm bounded by `lam` on `Metric.ball x₀ (R / 2)` is `lam`-concave there. -/
theorem isLambdaConcaveOn_of_contDiffOn_two_of_norm_fderiv_le {x₀ : E} {R lam : ℝ} (hR : 0 < R)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f (Metric.ball x₀ R))
    (hbound : ∀ z ∈ Metric.ball x₀ (R / 2), ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ lam) :
    IsLambdaConcaveOn lam (Metric.ball x₀ (R / 2)) f := by
  rw [isLambdaConcaveOn_iff_convexOn]
  set B := Metric.ball x₀ (R / 2)
  have hB_conv : Convex ℝ B := convex_ball x₀ (R / 2)
  have hB_sub : B ⊆ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith)
  have hfB : ContDiffOn ℝ 2 f B := hf.mono hB_sub
  refine ⟨hB_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set v := y - x
  let φ : ℝ → ℝ := fun t ↦ (lam / 2) * ‖x + t • v‖ ^ 2 - f (x + t • v)
  let φ' : ℝ → ℝ := fun t ↦ lam * ⟪x + t • v, v⟫_ℝ - fderiv ℝ f (x + t • v) v
  let φ'' : ℝ → ℝ := fun t ↦ lam * ‖v‖ ^ 2 - fderiv ℝ (fderiv ℝ f) (x + t • v) v v
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ B := by
    intro t ht
    have heq : x + t • v = (1 - t) • x + t • y := by
      simp only [v]; module
    rw [heq]
    exact hB_conv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · fun_prop
    · exact hfB.continuousOn.comp (by fun_prop) hseg
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hφ'_deriv : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt φ (φ' t) (interior (Icc (0 : ℝ) 1)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hzt : x + t • v ∈ B := hseg t (Ioo_subset_Icc_self ht)
    have hfc2 : ContDiffAt ℝ 2 f (x + t • v) := hfB.contDiffAt (Metric.isOpen_ball.mem_nhds hzt)
    have hf_diff : DifferentiableAt ℝ f (x + t • v) := hfc2.differentiableAt (by decide)
    have hq_exp : ∀ s : ℝ, (lam / 2) * ‖x + s • v‖ ^ 2 =
        (lam / 2) * ‖x‖ ^ 2 + s * (lam * ⟪x, v⟫_ℝ) + s ^ 2 * ((lam / 2) * ‖v‖ ^ 2) := by
      intro s
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
      ring
    have hq_deriv : HasDerivAt (fun s : ℝ ↦ (lam / 2) * ‖x + s • v‖ ^ 2)
        (lam * ⟪x + t • v, v⟫_ℝ) t := by
      have heq_fn : (fun s : ℝ ↦ (lam / 2) * ‖x + s • v‖ ^ 2) =
          fun s : ℝ ↦ (lam / 2) * ‖x‖ ^ 2 + s * (lam * ⟪x, v⟫_ℝ) +
            s ^ 2 * ((lam / 2) * ‖v‖ ^ 2) := funext hq_exp
      rw [heq_fn]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (lam / 2) * ‖x‖ ^ 2 + s * (lam * ⟪x, v⟫_ℝ) +
          s ^ 2 * ((lam / 2) * ‖v‖ ^ 2))
          (0 + 1 * (lam * ⟪x, v⟫_ℝ) + 2 * t ^ 1 * ((lam / 2) * ‖v‖ ^ 2)) t :=
        ((hasDerivAt_const t _).add ((hasDerivAt_id t).mul_const _)).add
          ((hasDerivAt_pow 2 t).mul_const _)
      convert hd1 using 1
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    have hf_comp : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f (x + t • v) v) t :=
      hf_diff.hasFDerivAt.comp_hasDerivAt t (hline t)
    exact (hq_deriv.sub hf_comp).hasDerivWithinAt
  have hφ''_deriv : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt φ' (φ'' t) (interior (Icc (0 : ℝ) 1)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hzt : x + t • v ∈ B := hseg t (Ioo_subset_Icc_self ht)
    have hfc2 : ContDiffAt ℝ 2 f (x + t • v) := hfB.contDiffAt (Metric.isOpen_ball.mem_nhds hzt)
    have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) (x + t • v) :=
      (hfc2.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
    have hlin_deriv : HasDerivAt (fun s : ℝ ↦ lam * ⟪x + s • v, v⟫_ℝ) (lam * ‖v‖ ^ 2) t := by
      have heq_fn : (fun s : ℝ ↦ lam * ⟪x + s • v, v⟫_ℝ) =
          fun s : ℝ ↦ lam * ⟪x, v⟫_ℝ + s * (lam * ‖v‖ ^ 2) := by
        ext s
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        ring
      rw [heq_fn]
      simpa using ((hasDerivAt_id t).mul_const (lam * ‖v‖ ^ 2)).const_add (lam * ⟪x, v⟫_ℝ)
    have hf'_eval : HasFDerivAt (fun z : E ↦ fderiv ℝ f z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) (x + t • v)))
        (x + t • v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x + t • v) hf'_diff.hasFDerivAt
    have hf'_comp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • v) v)
        (fderiv ℝ (fderiv ℝ f) (x + t • v) v v) t := by
      simpa [Function.comp_def] using hf'_eval.comp_hasDerivAt t (hline t)
    exact (hlin_deriv.sub hf'_comp).hasDerivWithinAt
  have hφ''_nonneg : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 ≤ φ'' t := by
    intro t ht
    rw [interior_Icc] at ht
    have hzt : x + t • v ∈ B := hseg t (Ioo_subset_Icc_self ht)
    have h1 : fderiv ℝ (fderiv ℝ f) (x + t • v) v v ≤
        ‖fderiv ℝ (fderiv ℝ f) (x + t • v) v v‖ := Real.le_norm_self _
    have h2 : ‖fderiv ℝ (fderiv ℝ f) (x + t • v) v v‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) (x + t • v) v‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    have h3 : ‖fderiv ℝ (fderiv ℝ f) (x + t • v) v‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) (x + t • v)‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    have h4 : ‖fderiv ℝ (fderiv ℝ f) (x + t • v)‖ ≤ lam := hbound _ hzt
    have h5 : fderiv ℝ (fderiv ℝ f) (x + t • v) v v ≤ lam * ‖v‖ ^ 2 := by
      nlinarith [norm_nonneg v, sq_nonneg ‖v‖]
    dsimp [φ'']
    linarith
  have hφ_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hφ_cont hφ'_deriv hφ''_deriv hφ''_nonneg
  have hstep := hφ_conv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab
  have hpt : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
  have hvec : x + b • v = a • x + b • y := by
    simp only [v]
    calc x + b • (y - x) = (1 - b) • x + b • y := by module
      _ = a • x + b • y := by rw [show 1 - b = a by linarith]
  rw [hpt] at hstep
  dsimp only [φ, smul_eq_mul] at hstep ⊢
  rw [hvec] at hstep
  simpa [v] using hstep

/-- A `C^2` function on an open ball `Metric.ball x₀ R` in `EuclideanSpace ℝ (Fin d)` is
`lam`-concave on `Metric.ball x₀ (R / 2)` for `lam = ⨆ z ∈ Metric.ball x₀ (R / 2), ‖D²f(z)‖`. -/
theorem isLambdaConcaveOn_of_contDiffOn_two {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball x₀ R)) :
    IsLambdaConcaveOn
      (⨆ z ∈ Metric.ball x₀ (R / 2), ‖fderiv ℝ (fderiv ℝ f) z‖)
      (Metric.ball x₀ (R / 2)) f := by
  refine isLambdaConcaveOn_of_contDiffOn_two_of_norm_fderiv_le hR hf fun z hz ↦ ?_
  have hcl_sub : Metric.closedBall x₀ (R / 2) ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn (fun w ↦ ‖fderiv ℝ (fderiv ℝ f) w‖) (Metric.closedBall x₀ (R / 2)) := by
    refine ContinuousOn.norm fun w hw ↦ ?_
    have hwc2 : ContDiffAt ℝ 2 f w := hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hcl_sub hw))
    have hfc1 : ContDiffAt ℝ 1 (fderiv ℝ f) w :=
      hwc2.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact (hfc1.fderiv_right (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (R / 2)).bddAbove_image hcont
  have hM' : ∀ w : EuclideanSpace ℝ (Fin d),
      (⨆ (_ : w ∈ Metric.ball x₀ (R / 2)), ‖fderiv ℝ (fderiv ℝ f) w‖) ≤ max M 0 := by
    intro w
    by_cases hw : w ∈ Metric.ball x₀ (R / 2)
    · simp only [hw, ciSup_pos]
      exact (hM ⟨w, Metric.ball_subset_closedBall hw, rfl⟩).trans (le_max_left _ _)
    · simp [hw]
  have hle : ‖fderiv ℝ (fderiv ℝ f) z‖ =
      ⨆ (_ : z ∈ Metric.ball x₀ (R / 2)), ‖fderiv ℝ (fderiv ℝ f) z‖ := by simp [hz]
  rw [hle]
  exact le_ciSup ⟨max M 0, Set.forall_mem_range.2 hM'⟩ z

end LambdaConcave

section PointwiseBounds

private lemma ciSup_mem_nonneg {α : Type*} {s : Set α} {φ : α → ℝ} (hφ : ∀ y ∈ s, 0 ≤ φ y) :
    0 ≤ ⨆ y ∈ s, φ y :=
  Real.iSup_nonneg fun y ↦ Real.iSup_nonneg (hφ y)

private lemma ciSup_mem_le {α : Type*} {s : Set α} {φ : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ y ∈ s, φ y ≤ M) :
    ⨆ y ∈ s, φ y ≤ M :=
  Real.iSup_le (fun y ↦ Real.iSup_le (hφ y) hM) hM

private lemma le_ciSup_mem {α : Type*} {s : Set α} {φ : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ y ∈ s, φ y ≤ M) {y₀ : α} (hy₀ : y₀ ∈ s) :
    φ y₀ ≤ ⨆ y ∈ s, φ y := by
  have hbdd : BddAbove (Set.range fun y ↦ ⨆ (_ : y ∈ s), φ y) := by
    refine ⟨M, Set.forall_mem_range.2 fun y ↦ ?_⟩
    by_cases hy : y ∈ s
    · simpa [hy] using hφ y hy
    · simp [hy, hM]
  have h1 : φ y₀ = ⨆ (_ : y₀ ∈ s), φ y₀ := by simp [hy₀]
  rw [h1]
  exact le_ciSup hbdd y₀

private lemma convexOn_oneDim_secant_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {g : E → ℝ} (hg : ConvexOn ℝ Ω g)
    {x v : E} (hx : x ∈ Ω) (hxp : x + v ∈ Ω) (hxm : x - v ∈ Ω)
    (hdiff : DifferentiableAt ℝ g x) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    g (x + t • v) - g x - ⟪gradient g x, t • v⟫_ℝ ≤ g (x + v) + g (x - v) - 2 * g x := by
  have hmid : 0 ≤ g (x + v) + g (x - v) - 2 * g x := by
    have h1 := hg.2 hxp hxm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have h2 : (1 / 2 : ℝ) • (x + v) + (1 / 2 : ℝ) • (x - v) = x := by module
    rw [h2] at h1
    simp only [smul_eq_mul] at h1
    linarith
  have hconv_neg : ConvexOn ℝ Ω (fun y ↦ (0 / 2) * ‖y - x‖ ^ 2 - (-g) y) := by
    convert hg using 1; ext y; simp
  have h0_conc : IsLambdaConcaveOn 0 Ω (-g) :=
    (isLambdaConcaveOn_iff_convexOn_sub_norm_sq_centered x (lam := 0)).2 hconv_neg
  have hgrad_neg : gradient (-g) x = -gradient g x := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, fderiv_neg, map_neg, toDual_gradient]
  have hsub_p : ⟪gradient g x, v⟫_ℝ ≤ g (x + v) - g x := by
    have htay := h0_conc.taylor_le hx hxp hdiff.neg
    rw [hgrad_neg, inner_neg_left] at htay
    simp only [Pi.neg_apply, zero_div, zero_mul, add_sub_cancel_left] at htay
    linarith
  have hsub_m : -⟪gradient g x, v⟫_ℝ ≤ g (x - v) - g x := by
    have htay := h0_conc.taylor_le hx hxm hdiff.neg
    rw [hgrad_neg, inner_neg_left] at htay
    simp only [Pi.neg_apply, zero_div, zero_mul, sub_sub_cancel_left, inner_neg_right] at htay
    linarith
  rcases le_or_gt 0 t with ht0 | ht0
  · have hcomb : x + t • v = (1 - t) • x + t • (x + v) := by module
    have hconv := hg.2 hx hxp (sub_nonneg.2 ht.2) ht0 (sub_add_cancel 1 t)
    rw [← hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    rw [inner_smul_right]
    have h1 : g (x + t • v) - g x ≤ t * (g (x + v) - g x) := by linarith
    have h2 : -t * ⟪gradient g x, v⟫_ℝ ≤ t * (g (x - v) - g x) := by nlinarith
    have h3 : t * (g (x + v) + g (x - v) - 2 * g x) ≤
        1 * (g (x + v) + g (x - v) - 2 * g x) :=
      mul_le_mul_of_nonneg_right ht.2 hmid
    linarith
  · set s := -t
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith [ht.1]
    have hcomb : x + t • v = (1 - s) • x + s • (x - v) := by
      dsimp [s]; module
    have hconv := hg.2 hx hxm (sub_nonneg.2 hs1) hs0 (sub_add_cancel 1 s)
    rw [← hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    rw [inner_smul_right]
    have h1 : g (x + t • v) - g x ≤ s * (g (x - v) - g x) := by linarith
    have h2 : s * ⟪gradient g x, v⟫_ℝ ≤ s * (g (x + v) - g x) :=
      mul_le_mul_of_nonneg_left hsub_p hs0
    have h3 : s * (g (x + v) + g (x - v) - 2 * g x) ≤
        1 * (g (x + v) + g (x - v) - 2 * g x) :=
      mul_le_mul_of_nonneg_right hs1 hmid
    dsimp [s] at h1 h2 h3
    linarith

private lemma ball_add_smul_single_mem {d : ℕ} {x₀ x : EuclideanSpace ℝ (Fin d)}
    {R h s : ℝ} (hh : 0 ≤ h) (hs : |s| ≤ 1) (hx : x ∈ Metric.ball x₀ (R - h)) (k : Fin d) :
    x + s • (h • EuclideanSpace.single k 1) ∈ Metric.ball x₀ R := by
  rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
  have hsingle : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    simp [PiLp.norm_single]
  calc ‖x + s • (h • EuclideanSpace.single k 1) - x₀‖
      = ‖(x - x₀) + s • (h • EuclideanSpace.single k 1)‖ := by congr 1; abel
    _ ≤ ‖x - x₀‖ + ‖s • (h • EuclideanSpace.single k 1)‖ := norm_add_le _ _
    _ = ‖x - x₀‖ + |s| * (h * ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hh]
    _ ≤ ‖x - x₀‖ + 1 * (h * 1) := by rw [hsingle]; nlinarith
    _ < (R - h) + h := by linarith
    _ = R := sub_add_cancel R h

private lemma convexOn_euclidean_taylor_bound {d : ℕ} (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ConvexOn ℝ (Metric.ball x₀ R) g)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball x₀ (R - ((d : ℝ) + 1) * r))
    (hy : y ∈ Metric.ball x r)
    (hdiff : DifferentiableAt ℝ g x) :
    g y - (g x + ⟪gradient g x, y - x⟫_ℝ) ≤
      (1 / (d : ℝ)) * ∑ k : Fin d,
        (g (x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) +
          g (x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) - 2 * g x) := by
  set h := ((d : ℝ) + 1) * r
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hh_pos : 0 < h := by positivity
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k 1
  let c : Fin d → ℝ := fun k ↦ (y - x) k
  have hc_abs : ∀ k : Fin d, |c k| ≤ r := fun k ↦ by
    have h1 : |(y - x) k| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) k
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact h1.trans hy.le
  let t : Fin d → ℝ := fun k ↦ ((d : ℝ) * c k) / h
  have ht_mem : ∀ k : Fin d, t k ∈ Icc (-1 : ℝ) 1 := fun k ↦ by
    rw [mem_Icc, ← abs_le]
    dsimp [t, h]
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hh_pos, div_le_one hh_pos]
    have h1 : (d : ℝ) * |c k| ≤ (d : ℝ) * r := mul_le_mul_of_nonneg_left (hc_abs k) hd_pos.le
    nlinarith
  have hsum_yx : y - x = ∑ k : Fin d, (1 / (d : ℝ)) • (t k • (h • e k)) := by
    ext i
    simp only [e, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp only [EuclideanSpace.single, PiLp.single_eq_same, mul_one, t, c]
      field_simp [hd_pos.ne', hh_pos.ne']
    · intro k _ hki
      simp [EuclideanSpace.single, hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hball_step : ∀ (k : Fin d) (s : ℝ), |s| ≤ 1 →
      x + s • (h • e k) ∈ Metric.ball x₀ R :=
    fun k _ hs ↦ ball_add_smul_single_mem hh_pos.le hs hx k
  have hy_comb : ∑ k : Fin d, (1 / (d : ℝ)) • (x + t k • (h • e k)) = y := by
    calc ∑ k : Fin d, (1 / (d : ℝ)) • (x + t k • (h • e k))
        = ∑ k : Fin d, ((1 / (d : ℝ)) • x + (1 / (d : ℝ)) • (t k • (h • e k))) := by
          refine Finset.sum_congr rfl fun k _ ↦ smul_add _ _ _
      _ = (∑ _ : Fin d, (1 / (d : ℝ)) • x) +
            ∑ k : Fin d, (1 / (d : ℝ)) • (t k • (h • e k)) := Finset.sum_add_distrib
      _ = ((d : ℝ) * (1 / (d : ℝ))) • x + (y - x) := by
          rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← hsum_yx]
      _ = y := by
          have hdd : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
          rw [hdd, one_smul]
          abel
  have hjensen := hg.map_sum_le
    (t := Finset.univ) (w := fun _ : Fin d ↦ (1 / (d : ℝ)))
    (p := fun k : Fin d ↦ x + t k • (h • e k))
    (fun _ _ ↦ by positivity)
    (by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hd_pos.ne')
    (fun k _ ↦ hball_step k (t k) (abs_le.2 (ht_mem k)))
  rw [hy_comb] at hjensen
  simp only [smul_eq_mul] at hjensen
  have hgrad_sum : ⟪gradient g x, y - x⟫_ℝ =
      ∑ k : Fin d, (1 / (d : ℝ)) * ⟪gradient g x, t k • (h • e k)⟫_ℝ := by
    rw [hsum_yx, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right]
  have hgx_sum : g x = ∑ _ : Fin d, (1 / (d : ℝ)) * g x := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hd_pos.ne', one_mul]
  have hstep1 : g y - (g x + ⟪gradient g x, y - x⟫_ℝ) ≤
      (∑ k : Fin d, (1 / (d : ℝ)) * g (x + t k • (h • e k))) -
        (∑ _ : Fin d, (1 / (d : ℝ)) * g x) -
        ∑ k : Fin d, (1 / (d : ℝ)) * ⟪gradient g x, t k • (h • e k)⟫_ℝ := by
    rw [← hgx_sum, ← hgrad_sum]
    linarith
  calc g y - (g x + ⟪gradient g x, y - x⟫_ℝ)
      ≤ (∑ k : Fin d, (1 / (d : ℝ)) * g (x + t k • (h • e k))) -
          (∑ _ : Fin d, (1 / (d : ℝ)) * g x) -
          ∑ k : Fin d, (1 / (d : ℝ)) * ⟪gradient g x, t k • (h • e k)⟫_ℝ := hstep1
    _ = ∑ k : Fin d, (1 / (d : ℝ)) *
          (g (x + t k • (h • e k)) - g x - ⟪gradient g x, t k • (h • e k)⟫_ℝ) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k : Fin d, (1 / (d : ℝ)) *
          (g (x + h • e k) + g (x - h • e k) - 2 * g x) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hxp : x + h • e k ∈ Metric.ball x₀ R := by
          have := hball_step k 1 (by norm_num); rwa [one_smul] at this
        have hxm : x - h • e k ∈ Metric.ball x₀ R := by
          have := hball_step k (-1) (by norm_num); rwa [neg_one_smul, ← sub_eq_add_neg] at this
        exact convexOn_oneDim_secant_bound hg
          ((Metric.ball_subset_ball (by linarith : R - h ≤ R)) hx)
          hxp hxm hdiff (ht_mem k)
    _ = (1 / (d : ℝ)) * ∑ k : Fin d,
          (g (x + h • e k) + g (x - h • e k) - 2 * g x) := by
        rw [← Finset.mul_sum]

private lemma lipschitz_taylor_abs_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hdiff : DifferentiableAt ℝ f x) :
    (⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤ 2 * L * r := by
  refine ciSup_mem_le (by positivity) fun y hy ↦ ?_
  have hgrad_bound : |⟪gradient f x, y - x⟫_ℝ| ≤ L * ‖y - x‖ := by
    by_cases hyx : y - x = 0
    · simp [hyx]
    · set v := y - x
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hyx
      have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (⟪gradient f x, v⟫_ℝ) 0 := by
        have hline0 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have hx0 : HasFDerivAt f (fderiv ℝ f x) ((fun t : ℝ ↦ x + t • v) 0) := by
          simpa using hdiff.hasFDerivAt
        have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ((fderiv ℝ f x) v) 0 :=
          hx0.comp_hasDerivAt (0 : ℝ) hline0
        have hval : (fderiv ℝ f x) v = ⟪gradient f x, v⟫_ℝ := by
          rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm]
        rwa [hval] at hd
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, |f (x + t • v) - f x| / t ≤ L * ‖v‖ := by
        have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
        have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Ω := by
          refine hcont.eventually (hΩ.mem_nhds ?_)
          simpa using hx
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
        rw [div_le_iff₀ ht0]
        calc |f (x + t • v) - f x| ≤ L * ‖(x + t • v) - x‖ := hf_lip _ ht _ hx
          _ = L * (t * ‖v‖) := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
          _ = L * ‖v‖ * t := by ring
      have htend : Tendsto (fun t : ℝ ↦ |f (x + t • v) - f x| / t) (𝓝[>] 0)
          (𝓝 |⟪gradient f x, v⟫_ℝ|) := by
        have hslope := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
          (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht))
        have hnorm := hslope.norm
        refine hnorm.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
        simp only [slope_def_field, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_div,
          abs_of_pos ht0]
      exact le_of_tendsto htend hev
  have hy_ball : ‖y - x‖ ≤ r := by
    rw [mem_inter_iff, Metric.mem_ball, dist_eq_norm] at hy
    exact hy.1.le
  calc |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|
      = |(f y - f x) - ⟪gradient f x, y - x⟫_ℝ| := by ring_nf
    _ ≤ |f y - f x| + |⟪gradient f x, y - x⟫_ℝ| := abs_sub _ _
    _ ≤ L * ‖y - x‖ + L * ‖y - x‖ := add_le_add (hf_lip y hy.2 x hx) hgrad_bound
    _ = 2 * L * ‖y - x‖ := by ring
    _ ≤ 2 * L * r := mul_le_mul_of_nonneg_left hy_ball (by positivity)

private lemma lambdaConcave_taylor_abs_interior_bound {d : ℕ} (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLambdaConcaveOn lam (Metric.ball x₀ R) f)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball x₀ (R - ((d : ℝ) + 1) * r))
    (hdiff : DifferentiableAt ℝ f x) :
    (⨆ y ∈ Metric.ball x r ∩ Metric.ball x₀ R, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤
      (lam / 2) * r ^ 2 + (1 / (d : ℝ)) * ∑ k : Fin d,
        (((lam / 2) * ‖x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1 - x₀‖ ^ 2 -
            f (x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1)) +
          ((lam / 2) * ‖x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1 - x₀‖ ^ 2 -
            f (x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1)) -
          2 * ((lam / 2) * ‖x - x₀‖ ^ 2 - f x)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (lam / 2) * ‖z - x₀‖ ^ 2 - f z
  have hg : ConvexOn ℝ (Metric.ball x₀ R) g :=
    (isLambdaConcaveOn_iff_convexOn_sub_norm_sq_centered x₀).1 hf
  have hq_fderiv : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖z - x₀‖ ^ 2)
      (lam • innerSL ℝ (x - x₀)) x := by
    refine HasFDerivAt.of_isLittleO (Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_)
    rw [Metric.eventually_nhds_iff]
    by_cases hlam0 : lam = 0
    · refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
      suffices 0 ≤ ε * ‖z - x‖ by simpa [hlam0] using this
      positivity
    · have hlam_pos : 0 < |lam| := abs_pos.2 hlam0
      refine ⟨ε / |lam|, div_pos hε hlam_pos, fun z hz ↦ ?_⟩
      rw [dist_eq_norm] at hz
      have hdiff_id : (lam / 2) * ‖z - x₀‖ ^ 2 - (lam / 2) * ‖x - x₀‖ ^ 2 -
          (lam • innerSL ℝ (x - x₀)) (z - x) = (lam / 2) * ‖z - x‖ ^ 2 := by
        have hzx₀ : z - x₀ = (x - x₀) + (z - x) := by abel
        rw [hzx₀, norm_add_sq_real]
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
        ring
      rw [hdiff_id, Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_ofNat, abs_pow, abs_norm]
      have hsq : |lam| / 2 * ‖z - x‖ ^ 2 ≤ |lam| * ‖z - x‖ * ‖z - x‖ := by
        nlinarith [sq_nonneg ‖z - x‖, norm_nonneg (z - x)]
      have hmul : |lam| * ‖z - x‖ ≤ ε := (le_div_iff₀' hlam_pos).1 hz.le
      nlinarith [norm_nonneg (z - x)]
  have hq_diff : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖z - x₀‖ ^ 2) x := hq_fderiv.differentiableAt
  have hg_diff : DifferentiableAt ℝ g x := hq_diff.sub hdiff
  have hx_mem : x ∈ Metric.ball x₀ R := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
    have hh_pos : 0 < ((d : ℝ) + 1) * r := by positivity
    exact Metric.ball_subset_ball (by linarith) hx
  have hq_taylor : ∀ y : EuclideanSpace ℝ (Fin d),
      (lam / 2) * ‖y - x₀‖ ^ 2 -
        ((lam / 2) * ‖x - x₀‖ ^ 2 +
          ⟪gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖z - x₀‖ ^ 2) x, y - x⟫_ℝ) =
        (lam / 2) * ‖y - x‖ ^ 2 := by
    intro y
    have hgrad_apply :
        ⟪gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖z - x₀‖ ^ 2) x, y - x⟫_ℝ =
          lam * ⟪x - x₀, y - x⟫_ℝ := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hq_fderiv.fderiv,
        FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hgrad_apply]
    have hnorm : ‖y - x₀‖ ^ 2 = ‖x - x₀‖ ^ 2 + 2 * ⟪x - x₀, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      have : y - x₀ = (x - x₀) + (y - x) := by abel
      rw [this, norm_add_sq_real]
    rw [hnorm]
    ring
  have hgrad_sub : ∀ y : EuclideanSpace ℝ (Fin d),
      ⟪gradient g x, y - x⟫_ℝ =
        ⟪gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖z - x₀‖ ^ 2) x, y - x⟫_ℝ -
          ⟪gradient f x, y - x⟫_ℝ := by
    intro y
    have hfd : fderiv ℝ g x =
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖z - x₀‖ ^ 2) x -
          fderiv ℝ f x := fderiv_sub hq_diff hdiff
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hfd]
    simp [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  refine ciSup_mem_le ?_ fun y hy ↦ ?_
  · have hsum_nonneg : 0 ≤ ∑ k : Fin d, (g (x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) +
        g (x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) - 2 * g x) := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
      have hh_pos : 0 < ((d : ℝ) + 1) * r := by positivity
      have hxp : x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1 ∈ Metric.ball x₀ R := by
        have := ball_add_smul_single_mem hh_pos.le (by norm_num : |(1 : ℝ)| ≤ 1) hx k
        rwa [one_smul] at this
      have hxm : x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1 ∈ Metric.ball x₀ R := by
        have := ball_add_smul_single_mem hh_pos.le (by norm_num : |(-1 : ℝ)| ≤ 1) hx k
        rwa [neg_one_smul, ← sub_eq_add_neg] at this
      have h1 := hg.2 hxp hxm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have h2 : (1 / 2 : ℝ) • (x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) +
          (1 / 2 : ℝ) • (x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) = x := by module
      rw [h2] at h1
      simp only [smul_eq_mul] at h1
      linarith
    positivity
  · have hg_rel : g y - (g x + ⟪gradient g x, y - x⟫_ℝ) =
        (lam / 2) * ‖y - x‖ ^ 2 - (f y - (f x + ⟪gradient f x, y - x⟫_ℝ)) := by
      have h1 : g y - (g x + ⟪gradient g x, y - x⟫_ℝ) =
          ((lam / 2) * ‖y - x₀‖ ^ 2 -
            ((lam / 2) * ‖x - x₀‖ ^ 2 +
              ⟪gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖z - x₀‖ ^ 2) x,
                y - x⟫_ℝ)) -
            (f y - (f x + ⟪gradient f x, y - x⟫_ℝ)) := by
        dsimp [g]
        rw [hgrad_sub y]
        ring
      rw [h1, hq_taylor y]
    have hg_nonneg : 0 ≤ g y - (g x + ⟪gradient g x, y - x⟫_ℝ) := by
      have h0 : IsLambdaConcaveOn 0 (Metric.ball x₀ R) (-g) := by
        rw [isLambdaConcaveOn_iff_convexOn]
        simpa using hg
      have htay := h0.taylor_le hx_mem hy.2 hg_diff.neg
      have hgrad_neg : gradient (-g) x = -gradient g x := by
        apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
        rw [toDual_gradient, fderiv_neg, map_neg, toDual_gradient]
      rw [hgrad_neg] at htay
      simp only [Pi.neg_apply, zero_div, zero_mul, inner_neg_left] at htay
      linarith
    have hg_up := convexOn_euclidean_taylor_bound hd hr hg hx hy.1 hg_diff
    have hy_norm : ‖y - x‖ ^ 2 ≤ r ^ 2 := by
      rw [mem_inter_iff, Metric.mem_ball, dist_eq_norm] at hy
      nlinarith [norm_nonneg (y - x)]
    have hlam_nonneg : 0 ≤ (lam / 2) * ‖y - x‖ ^ 2 := by positivity
    have habs : |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| ≤
        (lam / 2) * ‖y - x‖ ^ 2 + (g y - (g x + ⟪gradient g x, y - x⟫_ℝ)) := by
      rw [abs_le]
      constructor <;> linarith
    have hlam_sq : (lam / 2) * ‖y - x‖ ^ 2 ≤ (lam / 2) * r ^ 2 := by
      nlinarith
    linarith

end PointwiseBounds

section IntegralEstimate

private lemma pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (d : ℕ) :
    b ^ d - a ^ d ≤ (d : ℝ) * b ^ (d - 1) * (b - a) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [← geom_sum₂_mul]
    have hsum : ∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i) ≤
        ∑ _i ∈ Finset.range d, b ^ (d - 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hid : i ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.1 hi)
      have hb0 : 0 ≤ b := ha.trans hab
      calc b ^ i * a ^ (d - 1 - i)
          ≤ b ^ i * b ^ (d - 1 - i) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg hb0 _)
        _ = b ^ (i + (d - 1 - i)) := (pow_add b i (d - 1 - i)).symm
        _ = b ^ (d - 1) := by rw [Nat.add_sub_of_le hid]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    nlinarith [sub_nonneg.2 hab]

private lemma volume_real_ball_diff_le {d : ℕ} (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    {R h : ℝ} (hh0 : 0 ≤ h) (hhR : h ≤ R) :
    MeasureTheory.volume.real (Metric.ball x₀ R \ Metric.ball x₀ (R - h)) ≤
      MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (d : ℝ) * R ^ (d - 1) * h := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  have hsub : Metric.ball x₀ (R - h) ⊆ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith)
  rw [Measure.real, measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_ne_top,
    ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_ne_top]
  have hv1 : (MeasureTheory.volume (Metric.ball x₀ R)).toReal =
      R ^ d * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball _ x₀ R, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith), EuclideanSpace.volume_ball _ 0 1,
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one]
    ring
  have hv2 : (MeasureTheory.volume (Metric.ball x₀ (R - h))).toReal =
      (R - h) ^ d *
        MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball _ x₀ (R - h), Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith), EuclideanSpace.volume_ball _ 0 1,
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one]
    ring
  rw [hv1, hv2]
  have hpow := pow_sub_pow_le (a := R - h) (b := R) (by linarith) (by linarith) d
  have hω : 0 ≤ MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_nonneg
  have hdiff : R - (R - h) = h := by ring
  rw [hdiff] at hpow
  nlinarith

private lemma continuousOn_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    {Ω : Set E} {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖) :
    ContinuousOn f Ω := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    have h0 := hf_lip y hy x hx
    simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
    simp [h0, hε]
  · refine ⟨ε / L, div_pos hε hL_pos, fun y hy hyd ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hyd
    calc |f y - f x| ≤ L * ‖y - x‖ := hf_lip y hy x hx
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hyd hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma integrableOn_of_lipschitzOn_subset {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {R L : ℝ} (hL : 0 ≤ L) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lip : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R, |g x - g y| ≤ L * ‖x - y‖)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ Metric.ball x₀ R) (hmS : MeasurableSet S) :
    IntegrableOn g S := by
  by_cases hR : R ≤ 0
  · have hS_emp : S = ∅ := Set.eq_empty_of_subset hS (Metric.ball_eq_empty.2 hR)
    rw [hS_emp]
    exact integrableOn_empty
  · push Not at hR
    have hg_cont : ContinuousOn g (Metric.ball x₀ R) := continuousOn_of_lipschitzOn hL hg_lip
    have hvol : MeasureTheory.volume S ≠ ⊤ := ((measure_mono hS).trans_lt measure_ball_lt_top).ne
    refine Integrable.mono' (g := fun _ ↦ |g x₀| + L * R)
      (integrableOn_const hvol) ((hg_cont.mono hS).aestronglyMeasurable hmS) ?_
    filter_upwards [ae_restrict_mem hmS] with y hy
    have hyB : y ∈ Metric.ball x₀ R := hS hy
    have hlip0 := hg_lip y hyB x₀ (Metric.mem_ball_self hR)
    have hdist0 : ‖y - x₀‖ ≤ R := (Metric.mem_ball.1 hyB).le
    rw [Real.norm_eq_abs]
    have habs_tri : |g y| ≤ |g x₀| + |g y - g x₀| := by
      have : g y = g x₀ + (g y - g x₀) := by ring
      calc |g y| = |g x₀ + (g y - g x₀)| := by rw [← this]
        _ ≤ |g x₀| + |g y - g x₀| := abs_add_le _ _
    nlinarith

private lemma setIntegral_sub_right_eq {d : ℕ} (S T : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S) (hT : MeasurableSet T) (w : EuclideanSpace ℝ (Fin d))
    (hST : ∀ y, y ∈ T ↔ y + (-w) ∈ S) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in S, φ x) = ∫ y in T, φ (y - w) := by
  rw [← integral_indicator hS, ← integral_indicator hT,
    ← integral_add_right_eq_self (S.indicator φ) (-w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ T
  · simp [hy, (hST y).1 hy, sub_eq_add_neg]
  · have hy' : y + (-w) ∉ S := fun h' ↦ hy ((hST y).2 h')
    simp [hy, hy']

private lemma integral_ball_symm_second_diff_le {d : ℕ} (hd : 1 ≤ d)
    {x₀ w : EuclideanSpace ℝ (Fin d)} {R h L' : ℝ}
    (hh0 : 0 < h) (hhR : h ≤ R) (hL' : 0 ≤ L') (hw : ‖w‖ ≤ h)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lip : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R, |g x - g y| ≤ L' * ‖x - y‖) :
    (∫ x in Metric.ball x₀ (R - h), g (x + w)) +
      (∫ x in Metric.ball x₀ (R - h), g (x - w)) -
      2 * (∫ x in Metric.ball x₀ (R - h), g x) ≤
      2 * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (d : ℝ) * L' * h ^ 2 * R ^ (d - 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  set B₁ := Metric.ball (x₀ + w) (R - h)
  set B₂ := Metric.ball x₀ (R - h)
  set B₃ := Metric.ball (x₀ - w) (R - h)
  have hB_shift_sub : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ h →
      Metric.ball (x₀ + v) (R - h) ⊆ Metric.ball x₀ R := fun v hv y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - x₀‖ = ‖(y - (x₀ + v)) + v‖ := by congr 1; abel
      _ ≤ ‖y - (x₀ + v)‖ + ‖v‖ := norm_add_le _ _
      _ < (R - h) + h := add_lt_add_of_lt_of_le hy hv
      _ = R := sub_add_cancel R h
  have hB₁_sub : B₁ ⊆ Metric.ball x₀ R := hB_shift_sub w hw
  have hB₂_sub : B₂ ⊆ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith)
  have hB₃_sub : B₃ ⊆ Metric.ball x₀ R := by
    simpa only [B₃, sub_eq_add_neg] using hB_shift_sub (-w) (by rwa [norm_neg])
  have hB₁_int : IntegrableOn g B₁ :=
    integrableOn_of_lipschitzOn_subset hL' hg_lip hB₁_sub measurableSet_ball
  have hB₂_int : IntegrableOn g B₂ :=
    integrableOn_of_lipschitzOn_subset hL' hg_lip hB₂_sub measurableSet_ball
  have hB₃_int : IntegrableOn g B₃ :=
    integrableOn_of_lipschitzOn_subset hL' hg_lip hB₃_sub measurableSet_ball
  have hshift_p : (∫ x in B₂, g (x + w)) = ∫ y in B₁, g y := by
    have h1 := (setIntegral_sub_right_eq B₁ B₂ measurableSet_ball measurableSet_ball (-w) ?_ g).symm
    · simpa only [sub_neg_eq_add] using h1
    · intro x
      simp only [B₁, B₂, Metric.mem_ball, dist_eq_norm, neg_neg, add_sub_add_right_eq_sub]
  have hshift_m : (∫ x in B₂, g (x - w)) = ∫ y in B₃, g y := by
    refine (setIntegral_sub_right_eq B₃ B₂ measurableSet_ball measurableSet_ball w ?_ g).symm
    intro x
    simp only [B₂, B₃, Metric.mem_ball, dist_eq_norm, ← sub_eq_add_neg]
    rw [show x - w - (x₀ - w) = x - x₀ by abel]
  have hm_d12 : MeasurableSet (B₁ \ B₂) := measurableSet_ball.diff measurableSet_ball
  have hm_d21 : MeasurableSet (B₂ \ B₁) := measurableSet_ball.diff measurableSet_ball
  have hm_d32 : MeasurableSet (B₃ \ B₂) := measurableSet_ball.diff measurableSet_ball
  have hm_d23 : MeasurableSet (B₂ \ B₃) := measurableSet_ball.diff measurableSet_ball
  have hsplit_pair : ∀ A C : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet (A \ C) →
      IntegrableOn g A → (∫ y in A, g y) = (∫ y in A ∩ C, g y) + (∫ y in A \ C, g y) :=
    fun A C hmAC hA ↦ by
      rw [← setIntegral_union disjoint_inf_sdiff hmAC
        (hA.mono_set inter_subset_left) (hA.mono_set sdiff_subset), Set.inter_union_sdiff]
  have hsplit_B₁ := hsplit_pair B₁ B₂ hm_d12 hB₁_int
  have hsplit_B₂_1 : (∫ y in B₂, g y) = (∫ y in B₁ ∩ B₂, g y) + (∫ y in B₂ \ B₁, g y) := by
    rw [Set.inter_comm B₁ B₂]; exact hsplit_pair B₂ B₁ hm_d21 hB₂_int
  have hsplit_B₃ := hsplit_pair B₃ B₂ hm_d32 hB₃_int
  have hsplit_B₂_3 : (∫ y in B₂, g y) = (∫ y in B₃ ∩ B₂, g y) + (∫ y in B₂ \ B₃, g y) := by
    rw [Set.inter_comm B₃ B₂]; exact hsplit_pair B₂ B₃ hm_d23 hB₂_int
  have htrans_23 : (∫ y in B₂ \ B₃, g y) = ∫ y in B₁ \ B₂, g (y - w) := by
    refine setIntegral_sub_right_eq (B₂ \ B₃) (B₁ \ B₂) hm_d23 hm_d12 w ?_ g
    intro y
    simp only [B₁, B₂, B₃, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, ← sub_eq_add_neg]
    rw [show y - w - x₀ = y - (x₀ + w) by abel, show y - w - (x₀ - w) = y - x₀ by abel]
  have htrans_32 : (∫ y in B₃ \ B₂, g y) = ∫ y in B₂ \ B₁, g (y - w) := by
    refine setIntegral_sub_right_eq (B₃ \ B₂) (B₂ \ B₁) hm_d32 hm_d21 w ?_ g
    intro y
    simp only [B₁, B₂, B₃, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, ← sub_eq_add_neg]
    rw [show y - w - (x₀ - w) = y - x₀ by abel, show y - w - x₀ = y - (x₀ + w) by abel]
  have hyw_12 : ∀ y ∈ B₁ \ B₂, y - w ∈ B₂ := fun y hy ↦ by
    have hy1 : y ∈ B₁ := hy.1
    simp only [B₁, B₂, Metric.mem_ball, dist_eq_norm] at hy1 ⊢
    rwa [show y - w - x₀ = y - (x₀ + w) by abel]
  have hyw_21 : ∀ y ∈ B₂ \ B₁, y - w ∈ B₃ := fun y hy ↦ by
    have hy1 : y ∈ B₂ := hy.1
    simp only [B₂, B₃, Metric.mem_ball, dist_eq_norm] at hy1 ⊢
    rwa [show y - w - (x₀ - w) = y - x₀ by abel]
  have hshift_int : ∀ (S : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet S →
      (∀ y ∈ S, y - w ∈ Metric.ball x₀ R) → IntegrableOn (fun y ↦ g (y - w)) S := by
    intro S hmS hS_map
    have hS_sub : S ⊆ Metric.ball (x₀ + w) R := fun y hy ↦ by
      have hyw := hS_map y hy
      simp only [Metric.mem_ball, dist_eq_norm] at hyw ⊢
      rwa [show y - (x₀ + w) = y - w - x₀ by abel]
    refine integrableOn_of_lipschitzOn_subset hL' (fun a ha b hb ↦ ?_) hS_sub hmS
    have ha' : a - w ∈ Metric.ball x₀ R := by
      simp only [Metric.mem_ball, dist_eq_norm] at ha ⊢
      rwa [show a - w - x₀ = a - (x₀ + w) by abel]
    have hb' : b - w ∈ Metric.ball x₀ R := by
      simp only [Metric.mem_ball, dist_eq_norm] at hb ⊢
      rwa [show b - w - x₀ = b - (x₀ + w) by abel]
    simpa [sub_sub_sub_cancel_right] using hg_lip (a - w) ha' (b - w) hb'
  have hi12 : IntegrableOn (fun y ↦ g (y - w)) (B₁ \ B₂) :=
    hshift_int (B₁ \ B₂) hm_d12 fun y hy ↦ hB₂_sub (hyw_12 y hy)
  have hi21 : IntegrableOn (fun y ↦ g (y - w)) (B₂ \ B₁) :=
    hshift_int (B₂ \ B₁) hm_d21 fun y hy ↦ hB₃_sub (hyw_21 y hy)
  have hcomb_eq : (∫ x in B₂, g (x + w)) + (∫ x in B₂, g (x - w)) - 2 * (∫ x in B₂, g x) =
      (∫ y in B₁ \ B₂, (g y - g (y - w))) + (∫ y in B₂ \ B₁, (g (y - w) - g y)) := by
    rw [integral_sub (hB₁_int.mono_set sdiff_subset) hi12,
      integral_sub hi21 (hB₂_int.mono_set sdiff_subset), ← htrans_23, ← htrans_32]
    linarith [hshift_p, hshift_m, hsplit_B₁, hsplit_B₂_1, hsplit_B₃, hsplit_B₂_3]
  rw [hcomb_eq]
  have hvol_ann_ne : MeasureTheory.volume (Metric.ball x₀ R \ B₂) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hvol_12 : MeasureTheory.volume.real (B₁ \ B₂) ≤
      MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) :=
    measureReal_mono (fun _ hy ↦ ⟨hB₁_sub hy.1, hy.2⟩) hvol_ann_ne
  have hvol_21 : MeasureTheory.volume.real (B₂ \ B₁) ≤
      MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) := by
    have hsub1 : B₂ \ B₁ ⊆ Metric.ball x₀ R \ B₁ := fun _ hy ↦ ⟨hB₂_sub hy.1, hy.2⟩
    have hvol_B1 : MeasureTheory.volume (Metric.ball x₀ R \ B₁) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    have hvol_eq : MeasureTheory.volume.real (Metric.ball x₀ R \ B₁) =
        MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) := by
      rw [Measure.real, Measure.real,
        measure_sdiff hB₁_sub measurableSet_ball.nullMeasurableSet measure_ball_ne_top,
        measure_sdiff hB₂_sub measurableSet_ball.nullMeasurableSet measure_ball_ne_top,
        ENNReal.toReal_sub_of_le (measure_mono hB₁_sub) measure_ball_ne_top,
        ENNReal.toReal_sub_of_le (measure_mono hB₂_sub) measure_ball_ne_top]
      congr 2
      simp [B₁, B₂, EuclideanSpace.volume_ball]
    exact (measureReal_mono hsub1 hvol_B1).trans_eq hvol_eq
  have hbound_int : ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      MeasurableSet S → S ⊆ Metric.ball x₀ R → IntegrableOn φ S →
      (∀ y ∈ S, φ y ≤ L' * h) →
      MeasureTheory.volume.real S ≤ MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) →
      (∫ y in S, φ y) ≤ L' * h * MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) := by
    intro S φ hmS hSR hφ_int hφ_le hvolS
    have hvol_ne : MeasureTheory.volume S ≠ ⊤ :=
      ((measure_mono hSR).trans_lt measure_ball_lt_top).ne
    calc (∫ y in S, φ y) ≤ ∫ _ in S, (L' * h) :=
          setIntegral_mono_on hφ_int (integrableOn_const hvol_ne) hmS hφ_le
      _ = L' * h * MeasureTheory.volume.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ L' * h * MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) :=
          mul_le_mul_of_nonneg_left hvolS (mul_nonneg hL' hh0.le)
  have hterm1 : (∫ y in B₁ \ B₂, (g y - g (y - w))) ≤
      L' * h * MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) := by
    refine hbound_int (B₁ \ B₂) _ hm_d12 (sdiff_subset.trans hB₁_sub)
      ((hB₁_int.mono_set sdiff_subset).sub hi12) (fun y hy ↦ ?_) hvol_12
    have hlip := hg_lip y (hB₁_sub hy.1) (y - w) (hB₂_sub (hyw_12 y hy))
    rw [show y - (y - w) = w by abel] at hlip
    exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hw hL'))
  have hterm2 : (∫ y in B₂ \ B₁, (g (y - w) - g y)) ≤
      L' * h * MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) := by
    refine hbound_int (B₂ \ B₁) _ hm_d21 (sdiff_subset.trans hB₂_sub)
      (hi21.sub (hB₂_int.mono_set sdiff_subset)) (fun y hy ↦ ?_) hvol_21
    have hlip := hg_lip (y - w) (hB₃_sub (hyw_21 y hy)) y (hB₂_sub hy.1)
    rw [show y - w - y = -w by abel, norm_neg] at hlip
    exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hw hL'))
  have hann := volume_real_ball_diff_le hd x₀ hh0.le hhR
  calc (∫ y in B₁ \ B₂, (g y - g (y - w))) + (∫ y in B₂ \ B₁, (g (y - w) - g y))
      ≤ L' * h * MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) +
          L' * h * MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) :=
        add_le_add hterm1 hterm2
    _ = 2 * L' * h * MeasureTheory.volume.real (Metric.ball x₀ R \ B₂) := by ring
    _ ≤ 2 * L' * h * (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (d : ℝ) * R ^ (d - 1) * h) :=
        mul_le_mul_of_nonneg_left hann (by positivity)
    _ = 2 * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (d : ℝ) * L' * h ^ 2 * R ^ (d - 1) := by ring

private lemma ae_differentiableAt_of_lipschitzOn_ball {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {R L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lip : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R, |f x - f y| ≤ L * ‖x - y‖) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ Metric.ball x₀ R → DifferentiableAt ℝ f x := by
  have hloc : LocallyLipschitzOn (Metric.ball x₀ R) f := fun x _ ↦ by
    let Lnn : NNReal := ⟨L, hL⟩
    refine ⟨Lnn, Metric.ball x₀ R, self_mem_nhdsWithin, fun a ha b hb ↦ ?_⟩
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
    refine (ENNReal.ofReal_le_ofReal (hf_lip a ha b hb)).trans ?_
    rw [ENNReal.ofReal_mul hL, ENNReal.ofReal_eq_coe_nnreal hL]
    dsimp [Lnn]; exact le_rfl
  exact hloc.ae_differentiableAt_of_mem Metric.isOpen_ball

private lemma integrableOn_taylor_sup {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {R r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lip : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R, |f x - f y| ≤ L * ‖x - y‖) :
    IntegrableOn
      (fun x ↦ ⨆ y ∈ Metric.ball x r ∩ Metric.ball x₀ R,
        |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|)
      (Metric.ball x₀ R) := by
  classical
  set Ω := Metric.ball x₀ R
  have hf_cont : ContinuousOn f Ω := continuousOn_of_lipschitzOn hL hf_lip
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := Ω.indicator f
  have hf₀_meas : Measurable f₀ := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : f₀ ⁻¹' U = (Ω ∩ {x | x ∈ Ω ∧ f x ∈ U}) ∪ (Ωᶜ ∩ {x | (0 : ℝ) ∈ U}) := by
      ext x; by_cases hx : x ∈ Ω <;> simp [f₀, hx]
    rw [hpre]
    have hopen1 : IsOpen (Ω ∩ {x | x ∈ Ω ∧ f x ∈ U}) := by
      have hsub : Ω ∩ {x | x ∈ Ω ∧ f x ∈ U} = Subtype.val '' {x : Ω | f x ∈ U} := by
        ext x; simp [and_comm]
      rw [hsub]
      exact Metric.isOpen_ball.isOpenMap_subtype_val _ (hU.preimage hf_cont.domRestrict)
    refine MeasurableSet.union hopen1.measurableSet ?_
    by_cases h0 : (0 : ℝ) ∈ U
    · simp [h0, Ω, measurableSet_ball]
    · simp [h0]
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  have : Countable D := hD_count.to_subtype
  have : Nonempty D := hD_dense.nonempty.to_subtype
  let ψ₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y x ↦ |f₀ y - (f₀ x + ⟪gradient f₀ x, y - x⟫_ℝ)|
  have hψ₀_meas : ∀ y : EuclideanSpace ℝ (Fin d), Measurable (ψ₀ y) := fun y ↦ by
    have hgrad_meas : Measurable (gradient f₀) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ f₀)
    have hpair_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪gradient f₀ x, y - x⟫_ℝ) :=
      continuous_inner.measurable.comp (hgrad_meas.prodMk (measurable_const.sub measurable_id))
    exact (measurable_const.sub (hf₀_meas.add hpair_meas)).norm
  let termD : D → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y x ↦ if (y : EuclideanSpace ℝ (Fin d)) ∈ Ω then
      (Metric.ball (y : EuclideanSpace ℝ (Fin d)) r ∩ Ω).indicator (ψ₀ y) x else 0
  let Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⨆ y : D, termD y x
  have hΦ₀_meas : Measurable Φ₀ := by
    refine Measurable.iSup fun y ↦ ?_
    dsimp [termD]
    split_ifs with hyΩ
    · exact (hψ₀_meas y).indicator (measurableSet_ball.inter measurableSet_ball)
    · exact measurable_const
  have hΦ_eq : ∀ x ∈ Ω,
      (⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) = Φ₀ x := by
    intro x hx
    have hgrad_eq : gradient f₀ x = gradient f x := by
      have hev : f₀ =ᶠ[𝓝 x] f := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
        have hz' : z ∈ Ω := hz
        simp [f₀, hz']
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
      rw [toDual_gradient, toDual_gradient, hev.fderiv_eq]
    have hfx_eq : f₀ x = f x := by simp [f₀, hx]
    have hterm_eq : ∀ y ∈ Ω, ψ₀ y x = |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| := fun y hy ↦ by
      dsimp [ψ₀]
      rw [show f₀ y = f y by simp [f₀, hy], hfx_eq, hgrad_eq]
    have hterm_bound : ∀ y ∈ Metric.ball x r ∩ Ω,
        |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| ≤ (L + ‖gradient f x‖) * r := fun y hy ↦ by
      have hy_lip := hf_lip y hy.2 x hx
      have hyx_r : ‖y - x‖ ≤ r := by
        rw [mem_inter_iff, Metric.mem_ball, dist_eq_norm] at hy; exact hy.1.le
      calc |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|
          ≤ |f y - f x| + |⟪gradient f x, y - x⟫_ℝ| := by
            have : f y - (f x + ⟪gradient f x, y - x⟫_ℝ) =
                (f y - f x) - ⟪gradient f x, y - x⟫_ℝ := by ring
            rw [this]; exact abs_sub _ _
        _ ≤ L * ‖y - x‖ + ‖gradient f x‖ * ‖y - x‖ :=
            add_le_add hy_lip (abs_real_inner_le_norm _ _)
        _ = (L + ‖gradient f x‖) * ‖y - x‖ := by ring
        _ ≤ (L + ‖gradient f x‖) * r := mul_le_mul_of_nonneg_left hyx_r (by positivity)
    have hball_symm : ∀ y ∈ Ω, x ∈ Metric.ball y r ∩ Ω → y ∈ Metric.ball x r ∩ Ω :=
      fun y hyΩ hy ↦ ⟨by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.1 hy.1, hyΩ⟩
    have hMx : 0 ≤ (L + ‖gradient f x‖) * r := by positivity
    have htermD_nonneg : ∀ y : D, 0 ≤ termD y x := fun y ↦ by
      dsimp [termD]
      split_ifs
      · exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
      · exact le_rfl
    have hbdd_D : BddAbove (Set.range fun y : D ↦ termD y x) := by
      refine ⟨(L + ‖gradient f x‖) * r, Set.forall_mem_range.2 fun y ↦ ?_⟩
      dsimp [termD]
      split_ifs with hyΩ
      · by_cases hy : x ∈ Metric.ball (y : EuclideanSpace ℝ (Fin d)) r ∩ Ω
        · rw [indicator_of_mem hy, hterm_eq _ hyΩ]
          exact hterm_bound _ (hball_symm _ hyΩ hy)
        · rw [indicator_of_notMem hy]; exact hMx
      · exact hMx
    refine le_antisymm ?_ ?_
    · refine ciSup_mem_le (Real.iSup_nonneg htermD_nonneg) fun y hy ↦ ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hy_open : IsOpen (Metric.ball x r ∩ Ω) :=
        Metric.isOpen_ball.inter Metric.isOpen_ball
      have hcont_y : ContinuousWithinAt
          (fun z ↦ |f z - (f x + ⟪gradient f x, z - x⟫_ℝ)|) (Metric.ball x r ∩ Ω) y := by
        simp_rw [← Real.norm_eq_abs]
        refine ContinuousWithinAt.norm ((hf_cont.mono inter_subset_right y hy).sub ?_)
        have hlin : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
            f x + ⟪gradient f x, z - x⟫_ℝ) := by fun_prop
        exact hlin.continuousWithinAt
      rw [Metric.continuousWithinAt_iff] at hcont_y
      obtain ⟨δ, hδ, hδ_bound⟩ := hcont_y ε hε
      obtain ⟨δ', hδ', hδ'_ball⟩ := Metric.isOpen_iff.1 hy_open y hy
      set ρ := min δ δ'
      have hρ : 0 < ρ := lt_min hδ hδ'
      obtain ⟨z, hz_ball, hz_D⟩ :=
        hD_dense.inter_open_nonempty (Metric.ball y ρ) Metric.isOpen_ball
          ⟨y, Metric.mem_ball_self hρ⟩
      have hz_mem : z ∈ Metric.ball x r ∩ Ω :=
        hδ'_ball (Metric.ball_subset_ball (min_le_right _ _) hz_ball)
      have hz_δ : dist z y < δ :=
        (Metric.mem_ball.1 hz_ball).trans_le (min_le_left _ _)
      have hclose := hδ_bound hz_mem hz_δ
      rw [Real.dist_eq, abs_sub_lt_iff] at hclose
      have hx_in_z : x ∈ Metric.ball z r ∩ Ω :=
        ⟨by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.1 hz_mem.1, hx⟩
      have hle_sup : ψ₀ z x ≤ Φ₀ x := by
        have h1 : ψ₀ z x = termD ⟨z, hz_D⟩ x := by
          dsimp [termD]
          rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hz_mem.2 hnot), indicator_of_mem hx_in_z]
        rw [h1]
        exact le_ciSup hbdd_D ⟨z, hz_D⟩
      rw [hterm_eq z hz_mem.2] at hle_sup
      linarith
    · refine ciSup_le fun y ↦ ?_
      dsimp [termD]
      split_ifs with hyΩ
      · by_cases hy : x ∈ Metric.ball (y : EuclideanSpace ℝ (Fin d)) r ∩ Ω
        · rw [indicator_of_mem hy, hterm_eq _ hyΩ]
          exact le_ciSup_mem hMx hterm_bound (hball_symm _ hyΩ hy)
        · rw [indicator_of_notMem hy]
          exact ciSup_mem_nonneg fun z _ ↦ abs_nonneg _
      · exact ciSup_mem_nonneg fun z _ ↦ abs_nonneg _
  have haes : AEStronglyMeasurable
      (fun x ↦ ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|)
      (MeasureTheory.volume.restrict Ω) := by
    refine hΦ₀_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (hΦ_eq x hx).symm
  have hae_diff : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Ω → DifferentiableAt ℝ f x :=
    ae_differentiableAt_of_lipschitzOn_ball hL hf_lip
  refine Integrable.mono' (g := fun _ ↦ 2 * L * r)
    (integrableOn_const measure_ball_ne_top) haes ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae_diff] with x hx hdiff
  rw [Real.norm_of_nonneg (ciSup_mem_nonneg fun _ _ ↦ abs_nonneg _)]
  exact lipschitz_taylor_abs_le Metric.isOpen_ball hL hr hf_lip hx (hdiff hx)

private lemma integrableOn_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (EuclideanSpace ℝ (Fin d))} {F : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ i ∈ s, IntegrableOn (F i) S) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, F i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrableOn_zero
  | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + fun x ↦ ∑ i ∈ s, F i x := by
        ext x; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (EuclideanSpace ℝ (Fin d))} {F : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ i ∈ s, IntegrableOn (F i) S) :
    (∫ x in S, ∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x in S, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
        ext x; simp [Finset.sum_insert ha]
      simp_rw [heq, Finset.sum_insert ha]
      rw [integral_add (hF a (Finset.mem_insert_self a s))
        (integrableOn_finset_sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Explicit dimensional constant in the integral Alexandrov second-order Taylor remainder
estimate on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def alexandrovIntegralConst (d : ℕ) : ℝ :=
  MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
    (8 * ((d : ℝ) + 1) + 2 * (d : ℝ) * ((d : ℝ) + 1) ^ 2 + 2 * (d : ℝ) * ((d : ℝ) + 1) + 1)

/-- The dimensional constant `alexandrovIntegralConst d` is nonnegative for every `d : ℕ`. -/
theorem alexandrovIntegralConst_nonneg (d : ℕ) : 0 ≤ alexandrovIntegralConst d := by
  dsimp [alexandrovIntegralConst]
  have hω : 0 ≤ MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_nonneg
  positivity

/-- **Integral Alexandrov second-order Taylor estimate** (Lemma 3.6, after
Carlier–Pegon–Tamanini): for a `lam`-concave (`0 ≤ lam`) `L`-Lipschitz function `f` on an open
ball `Ω = Metric.ball x₀ R` (`0 < R`) in `EuclideanSpace ℝ (Fin d)` and any radius `0 < r`,
the `L¹(Ω)` norm of `x ↦ sup_{y ∈ B_r(x) ∩ Ω} |f(y) - f(x) - ⟪∇f(x), y - x⟫|` is bounded by
`alexandrovIntegralConst d * r ^ 2 * R ^ (d - 1) * (L + lam * (2 * R))`. -/
theorem integral_alexandrov_taylor_ball {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {R r lam L : ℝ} (hR : 0 < R) (hr : 0 < r) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conc : IsLambdaConcaveOn lam (Metric.ball x₀ R) f)
    (hf_lip : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R, |f x - f y| ≤ L * ‖x - y‖) :
    (∫ x in Metric.ball x₀ R,
      ⨆ y ∈ Metric.ball x r ∩ Metric.ball x₀ R, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤
      alexandrovIntegralConst d * r ^ 2 * R ^ (d - 1) * (L + lam * (2 * R)) := by
  set Ω := Metric.ball x₀ R
  set ω := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 ≤ ω := measureReal_nonneg
  have hC_nonneg : 0 ≤ alexandrovIntegralConst d := alexandrovIntegralConst_nonneg d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : (fun x : EuclideanSpace ℝ (Fin 0) ↦
        ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) = 0 := by
      ext x
      have hterm : ∀ y ∈ Metric.ball x r ∩ Ω,
          |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| = 0 := fun y _ ↦ by
        rw [Subsingleton.elim y x]; simp
      refine le_antisymm (ciSup_mem_le le_rfl fun y hy ↦ (hterm y hy).le)
        (ciSup_mem_nonneg fun _ _ ↦ abs_nonneg _)
    have hint0 : (∫ x in Ω, (0 : EuclideanSpace ℝ (Fin 0) → ℝ) x) = 0 := integral_zero _ _
    rw [hzero, hint0]
    positivity
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hRd : R ^ d = R * R ^ (d - 1) := by
    have : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [this, pow_succ']
  have hvol_Ω : MeasureTheory.volume.real Ω = ω * R ^ d := by
    have hω_eq : ω =
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := rfl
    rw [Measure.real, EuclideanSpace.volume_ball _ x₀ R, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, mul_comm, hω_eq,
      EuclideanSpace.volume_ball _ 0 1, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul]
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|
  have hΦ_int : IntegrableOn Φ Ω := integrableOn_taylor_sup hr hL hf_lip
  have hae_diff : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Ω → DifferentiableAt ℝ f x :=
    ae_differentiableAt_of_lipschitzOn_ball hL hf_lip
  have hΦ_set_le : ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S → S ⊆ Ω →
      (∫ x in S, Φ x) ≤ 2 * L * r * MeasureTheory.volume.real S := by
    intro S hmS hS
    have hle : ∀ᵐ x ∂MeasureTheory.volume.restrict S, Φ x ≤ 2 * L * r := by
      filter_upwards [ae_restrict_mem hmS, ae_restrict_of_ae hae_diff] with x hx hdiff
      exact lipschitz_taylor_abs_le Metric.isOpen_ball hL hr hf_lip (hS hx) (hdiff (hS hx))
    have hvolS : MeasureTheory.volume S ≠ ⊤ :=
      ((measure_mono hS).trans_lt measure_ball_lt_top).ne
    calc (∫ x in S, Φ x) ≤ ∫ _ in S, (2 * L * r) :=
          integral_mono_ae (hΦ_int.mono_set hS) (integrableOn_const hvolS) hle
      _ = 2 * L * r * MeasureTheory.volume.real S := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  by_cases hr_large : R / (4 * ((d : ℝ) + 1)) < r
  · have hR_lt : R ≤ 4 * ((d : ℝ) + 1) * r := by
      have := (div_lt_iff₀ (show (0 : ℝ) < 4 * ((d : ℝ) + 1) by positivity)).1 hr_large
      linarith
    have hC_ge : ω * (8 * ((d : ℝ) + 1)) ≤ alexandrovIntegralConst d := by
      dsimp [alexandrovIntegralConst]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((d : ℝ) + 1)]) hω
    have hL_le : L ≤ L + lam * (2 * R) := by linarith [show 0 ≤ lam * (2 * R) by positivity]
    calc (∫ x in Ω, Φ x)
        ≤ 2 * L * r * MeasureTheory.volume.real Ω := hΦ_set_le Ω measurableSet_ball Subset.rfl
      _ = 2 * ω * L * r * R * R ^ (d - 1) := by rw [hvol_Ω, hRd]; ring
      _ ≤ 2 * ω * L * r * (4 * ((d : ℝ) + 1) * r) * R ^ (d - 1) := by gcongr
      _ = ω * (8 * ((d : ℝ) + 1)) * r ^ 2 * R ^ (d - 1) * L := by ring
      _ ≤ alexandrovIntegralConst d * r ^ 2 * R ^ (d - 1) * (L + lam * (2 * R)) := by gcongr
  push Not at hr_large
  set h := ((d : ℝ) + 1) * r
  have hh_pos : 0 < h := by positivity
  have hh_le_quarter : h ≤ R / 4 := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 4 * ((d : ℝ) + 1) by positivity)).1 hr_large
    dsimp [h]; linarith
  have hh_le_R : h ≤ R := by linarith
  set Ω' := Metric.ball x₀ (R - h)
  have hΩ'_sub : Ω' ⊆ Ω := Metric.ball_subset_ball (by linarith)
  have hm_Ω' : MeasurableSet Ω' := measurableSet_ball
  have hm_ann : MeasurableSet (Ω \ Ω') := measurableSet_ball.diff measurableSet_ball
  have hsplit : (∫ x in Ω, Φ x) = (∫ x in Ω', Φ x) + (∫ x in Ω \ Ω', Φ x) := by
    rw [← setIntegral_union disjoint_sdiff_self_right hm_ann
      (hΦ_int.mono_set hΩ'_sub) (hΦ_int.mono_set sdiff_subset), union_sdiff_cancel hΩ'_sub]
  have hann_vol : MeasureTheory.volume.real (Ω \ Ω') ≤
      ω * (d : ℝ) * ((d : ℝ) + 1) * r * R ^ (d - 1) := by
    calc MeasureTheory.volume.real (Ω \ Ω')
        ≤ ω * (d : ℝ) * R ^ (d - 1) * h := volume_real_ball_diff_le hd x₀ hh_pos.le hh_le_R
      _ = ω * (d : ℝ) * ((d : ℝ) + 1) * r * R ^ (d - 1) := by dsimp [h]; ring
  have hann_int : (∫ x in Ω \ Ω', Φ x) ≤
      ω * (2 * (d : ℝ) * ((d : ℝ) + 1)) * r ^ 2 * R ^ (d - 1) * (L + lam * (2 * R)) := by
    have hL_le : L ≤ L + lam * (2 * R) := by linarith [show 0 ≤ lam * (2 * R) by positivity]
    calc (∫ x in Ω \ Ω', Φ x)
        ≤ 2 * L * r * MeasureTheory.volume.real (Ω \ Ω') := hΦ_set_le (Ω \ Ω') hm_ann sdiff_subset
      _ ≤ 2 * L * r * (ω * (d : ℝ) * ((d : ℝ) + 1) * r * R ^ (d - 1)) := by gcongr
      _ = ω * (2 * (d : ℝ) * ((d : ℝ) + 1)) * r ^ 2 * R ^ (d - 1) * L := by ring
      _ ≤ ω * (2 * (d : ℝ) * ((d : ℝ) + 1)) * r ^ 2 * R ^ (d - 1) * (L + lam * (2 * R)) := by
          gcongr
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (lam / 2) * ‖z - x₀‖ ^ 2 - f z
  set L' := L + lam * R
  have hL'_nonneg : 0 ≤ L' := by positivity
  have hL'_le : L' ≤ L + lam * (2 * R) := by dsimp [L']; nlinarith
  have hg_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |g x - g y| ≤ L' * ‖x - y‖ := by
    intro x hx y hy
    have hsq : |‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2| ≤ 2 * R * ‖x - y‖ := by
      have hdiff_sq : ‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2 =
          (‖x - x₀‖ + ‖y - x₀‖) * (‖x - x₀‖ - ‖y - x₀‖) := by ring
      rw [hdiff_sq, abs_mul, abs_of_nonneg (by positivity)]
      have hxR : ‖x - x₀‖ ≤ R := (Metric.mem_ball.1 hx).le
      have hyR : ‖y - x₀‖ ≤ R := (Metric.mem_ball.1 hy).le
      have hrev : |‖x - x₀‖ - ‖y - x₀‖| ≤ ‖x - y‖ := by
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - x₀) (y - x₀)
      exact mul_le_mul (by linarith) hrev (abs_nonneg _) (by positivity)
    rw [show g x - g y = (lam / 2) * (‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2) + (f y - f x) by
      dsimp [g]; ring]
    calc |(lam / 2) * (‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2) + (f y - f x)|
        ≤ |(lam / 2) * (‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2)| + |f y - f x| := abs_add_le _ _
      _ = (lam / 2) * |‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2| + |f y - f x| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (lam / 2) * (2 * R * ‖x - y‖) + L * ‖y - x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) (hf_lip y hy x hx)
      _ = L' * ‖x - y‖ := by rw [norm_sub_rev y x]; dsimp [L']; ring
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k 1
  let Δ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k x ↦ g (x + h • e k) + g (x - h • e k) - 2 * g x
  have hg_int_Ω' : IntegrableOn g Ω' :=
    integrableOn_of_lipschitzOn_subset hL'_nonneg hg_lip hΩ'_sub hm_Ω'
  have hg_shift_int : ∀ (k : Fin d) (s : ℝ), |s| ≤ 1 →
      IntegrableOn (fun x ↦ g (x + s • (h • e k))) Ω' := by
    intro k s hs
    refine integrableOn_of_lipschitzOn_subset (x₀ := x₀) (R := R - h) hL'_nonneg
      (fun a ha b hb ↦ ?_) Subset.rfl hm_Ω'
    simpa [add_sub_add_right_eq_sub] using hg_lip
      (a + s • (h • e k)) (ball_add_smul_single_mem hh_pos.le hs ha k)
      (b + s • (h • e k)) (ball_add_smul_single_mem hh_pos.le hs hb k)
  have hg_p : ∀ k : Fin d, IntegrableOn (fun x ↦ g (x + h • e k)) Ω' := fun k ↦ by
    simpa only [one_smul] using hg_shift_int k 1 (by norm_num)
  have hg_m : ∀ k : Fin d, IntegrableOn (fun x ↦ g (x - h • e k)) Ω' := fun k ↦ by
    simpa only [neg_one_smul, ← sub_eq_add_neg] using hg_shift_int k (-1) (by norm_num)
  have hΔ_int : ∀ k : Fin d, IntegrableOn (Δ k) Ω' := fun k ↦
    ((hg_p k).add (hg_m k)).sub (hg_int_Ω'.const_mul 2)
  have hΔ_bound : ∀ k : Fin d, (∫ x in Ω', Δ k x) ≤
      2 * ω * (d : ℝ) * L' * h ^ 2 * R ^ (d - 1) := fun k ↦ by
    have hsub : (∫ x in Ω', Δ k x) =
        (∫ x in Ω', (g (x + h • e k) + g (x - h • e k))) - (∫ x in Ω', (2 * g x)) :=
      integral_sub ((hg_p k).add (hg_m k)) (hg_int_Ω'.const_mul 2)
    rw [hsub, integral_add (hg_p k) (hg_m k), integral_const_mul]
    have hnorm_p : ‖h • e k‖ ≤ h := by
      simp [e, norm_smul, PiLp.norm_single, Real.norm_of_nonneg hh_pos.le]
    exact integral_ball_symm_second_diff_le hd hh_pos hh_le_R hL'_nonneg hnorm_p hg_lip
  have hint_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict Ω',
      Φ x ≤ (lam / 2) * r ^ 2 + (1 / (d : ℝ)) * ∑ k : Fin d, Δ k x := by
    filter_upwards [ae_restrict_mem hm_Ω', ae_restrict_of_ae hae_diff] with x hx hdiff
    exact lambdaConcave_taylor_abs_interior_bound hd hr hlam hf_conc hx (hdiff (hΩ'_sub hx))
  have hsum_int : IntegrableOn (fun x ↦ (1 / (d : ℝ)) * ∑ k : Fin d, Δ k x) Ω' :=
    (integrableOn_finset_sum Finset.univ fun k _ ↦ hΔ_int k).const_mul (1 / (d : ℝ))
  have hrhs_int : IntegrableOn
      (fun x ↦ (lam / 2) * r ^ 2 + (1 / (d : ℝ)) * ∑ k : Fin d, Δ k x) Ω' :=
    (integrableOn_const measure_ball_ne_top).add hsum_int
  have hcore_int : (∫ x in Ω', Φ x) ≤
      ω * (1 / 4 + 2 * (d : ℝ) * ((d : ℝ) + 1) ^ 2) * r ^ 2 * R ^ (d - 1) *
        (L + lam * (2 * R)) := by
    have hlam_le : lam * (2 * R) ≤ L + lam * (2 * R) := by linarith
    calc (∫ x in Ω', Φ x)
        ≤ ∫ x in Ω', ((lam / 2) * r ^ 2 + (1 / (d : ℝ)) * ∑ k : Fin d, Δ k x) :=
          integral_mono_ae (hΦ_int.mono_set hΩ'_sub) hrhs_int hint_ae
      _ = (∫ _ in Ω', ((lam / 2) * r ^ 2)) +
            (1 / (d : ℝ)) * ∑ k : Fin d, (∫ x in Ω', Δ k x) := by
          rw [integral_add (integrableOn_const measure_ball_ne_top) hsum_int,
            integral_const_mul (1 / (d : ℝ)),
            setIntegral_finset_sum Finset.univ fun k _ ↦ hΔ_int k]
      _ ≤ ((lam / 2) * r ^ 2 * (ω * R ^ d)) +
            (1 / (d : ℝ)) * ∑ _k : Fin d, (2 * ω * (d : ℝ) * L' * h ^ 2 * R ^ (d - 1)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ hΔ_bound k) (by positivity))
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left
            ((measureReal_mono hΩ'_sub).trans_eq hvol_Ω) (by positivity)
      _ = (ω / 4) * (lam * (2 * R)) * r ^ 2 * R ^ (d - 1) +
            ω * (2 * (d : ℝ) * ((d : ℝ) + 1) ^ 2) * r ^ 2 * R ^ (d - 1) * L' := by
          rw [hRd, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp [h]; field_simp [hd_pos.ne']; ring
      _ ≤ (ω / 4) * (L + lam * (2 * R)) * r ^ 2 * R ^ (d - 1) +
            ω * (2 * (d : ℝ) * ((d : ℝ) + 1) ^ 2) * r ^ 2 * R ^ (d - 1) *
              (L + lam * (2 * R)) := by gcongr
      _ = ω * (1 / 4 + 2 * (d : ℝ) * ((d : ℝ) + 1) ^ 2) * r ^ 2 * R ^ (d - 1) *
            (L + lam * (2 * R)) := by ring
  have hC_ge : ω * (1 / 4 + 2 * (d : ℝ) * ((d : ℝ) + 1) ^ 2 + 2 * (d : ℝ) * ((d : ℝ) + 1)) ≤
      alexandrovIntegralConst d := by
    dsimp [alexandrovIntegralConst]; nlinarith
  calc (∫ x in Ω, Φ x)
      = (∫ x in Ω', Φ x) + (∫ x in Ω \ Ω', Φ x) := hsplit
    _ ≤ ω * (1 / 4 + 2 * (d : ℝ) * ((d : ℝ) + 1) ^ 2) * r ^ 2 * R ^ (d - 1) *
          (L + lam * (2 * R)) +
        ω * (2 * (d : ℝ) * ((d : ℝ) + 1)) * r ^ 2 * R ^ (d - 1) * (L + lam * (2 * R)) :=
        add_le_add hcore_int hann_int
    _ = ω * (1 / 4 + 2 * (d : ℝ) * ((d : ℝ) + 1) ^ 2 + 2 * (d : ℝ) * ((d : ℝ) + 1)) *
          r ^ 2 * R ^ (d - 1) * (L + lam * (2 * R)) := by ring
    _ ≤ alexandrovIntegralConst d * r ^ 2 * R ^ (d - 1) * (L + lam * (2 * R)) := by gcongr

/-- Corollary of `integral_alexandrov_taylor_ball` formulated with `LipschitzOnWith L f Ω`. -/
theorem integral_alexandrov_taylor_ball_of_lipschitzOnWith {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R r lam : ℝ} {L : NNReal}
    (hR : 0 < R) (hr : 0 < r) (hlam : 0 ≤ lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conc : IsLambdaConcaveOn lam (Metric.ball x₀ R) f)
    (hf_lip : LipschitzOnWith L f (Metric.ball x₀ R)) :
    (∫ x in Metric.ball x₀ R,
      ⨆ y ∈ Metric.ball x r ∩ Metric.ball x₀ R, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤
      alexandrovIntegralConst d * r ^ 2 * R ^ (d - 1) * ((L : ℝ) + lam * (2 * R)) := by
  refine integral_alexandrov_taylor_ball hR hr hlam L.coe_nonneg hf_conc fun x hx y hy ↦ ?_
  have h := hf_lip.dist_le_mul x hx y hy
  rwa [Real.dist_eq, dist_eq_norm] at h

/-- Corollary of `integral_alexandrov_taylor_ball` written with `Metric.diam (Metric.ball x₀ R)`
so downstream callers can apply either diameter or radius scaling directly. -/
theorem integral_alexandrov_taylor_ball_diam {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {R r lam L : ℝ} (hR : 0 < R) (hr : 0 < r) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conc : IsLambdaConcaveOn lam (Metric.ball x₀ R) f)
    (hf_lip : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R, |f x - f y| ≤ L * ‖x - y‖) :
    (∫ x in Metric.ball x₀ R,
      ⨆ y ∈ Metric.ball x r ∩ Metric.ball x₀ R, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤
      alexandrovIntegralConst d * r ^ 2 * R ^ (d - 1) *
        (L + lam * (Metric.diam (Metric.ball x₀ R) + 2 * R)) := by
  have hdiam : 0 ≤ Metric.diam (Metric.ball x₀ R) := Metric.diam_nonneg
  have hbase := integral_alexandrov_taylor_ball hR hr hlam hL hf_conc hf_lip
  have hle : L + lam * (2 * R) ≤ L + lam * (Metric.diam (Metric.ball x₀ R) + 2 * R) := by nlinarith
  have h1 : 0 ≤ alexandrovIntegralConst d * r ^ 2 * R ^ (d - 1) := by
    have := alexandrovIntegralConst_nonneg d; positivity
  exact hbase.trans (mul_le_mul_of_nonneg_left hle h1)

end IntegralEstimate

end Papers.arxiv_2307_03023
