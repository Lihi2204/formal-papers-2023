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

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2307_03023.IntegralAlexandrov

import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
import PaperLib.Geometry.ConvexBoundary.ProjectionGraph
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Differentiability

/-!
# Integral Alexandrov Taylor Estimate on Bounded Convex Open Sets

This module formalizes Lemma 3.6 (`\label{lem:alexandrov-modified}`, after
Carlier–Pegon–Tamanini) of Nenna and Pegon, *Convergence rate of entropy-regularized
multi-marginal optimal transport costs* (2024), for arbitrary **bounded convex open** subsets
`Ω ⊆ EuclideanSpace ℝ (Fin d)`, together with a counterexample demonstrating that boundedness
of `Ω` cannot be omitted in the statement. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main Definitions & Results

* `Papers.«arxiv-2307.03023».alexandrovConvexConst`,
  `Papers.«arxiv-2307.03023».alexandrovConvexConst_nonneg`: explicit dimensional constant
  depending only on `d`.
* `Papers.«arxiv-2307.03023».integral_alexandrov_taylor_convex_open`,
  `Papers.«arxiv-2307.03023».integral_alexandrov_taylor_convex_open_nat`,
  `Papers.«arxiv-2307.03023».integral_alexandrov_taylor_convex_open_eHausdorff`,
  `Papers.«arxiv-2307.03023».integral_alexandrov_taylor_convex_open_of_lipschitzOnWith`:
  integral second-order Alexandrov Taylor remainder estimates on bounded convex open sets `Ω`.
* `Papers.«arxiv-2307.03023».counterexample_unbounded_alexandrov`: counterexample on
  `Ω = Set.univ ⊆ EuclideanSpace ℝ (Fin 1)` with `f x = -Real.sqrt (1 + ‖x‖ ^ 2)` showing
  that boundedness of `Ω` is essential.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2307_03023

/-! ### Explicit Dimensional Constant -/

section Constant

/-- Dimensional volume-to-Hausdorff-measure ratio on `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def volumeToHausdorffScale (n : ℕ) : ℝ :=
  (MeasureTheory.Measure.addHaarScalarFactor
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] : ℝ)

/-- Explicit dimensional constant in the integral Alexandrov second-order Taylor estimate on
bounded convex open subsets of `EuclideanSpace ℝ (Fin d)`. -/
def alexandrovConvexConst (d : ℕ) : ℝ :=
  match d with
  | 0 => 0
  | n + 1 =>
    max 1 (volumeToHausdorffScale n) *
      (2 * ((d : ℝ) + 1) * (d : ℝ) +
        4 * (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (1 / 2 + (d : ℝ) + 1) + 1 / 2)

/-- The dimensional constant `alexandrovConvexConst d` is nonnegative for every `d : ℕ`. -/
theorem alexandrovConvexConst_nonneg (d : ℕ) : 0 ≤ alexandrovConvexConst d := by
  cases d with
  | zero => simp [alexandrovConvexConst]
  | succ n => dsimp [alexandrovConvexConst]; positivity

end Constant

/-! ### Basic Helpers on Convex Open Sets and Inner Core -/

section CoreAndMeasure

private lemma ciSup_mem_nonneg' {α : Type*} {s : Set α} {φ : α → ℝ} (hφ : ∀ y ∈ s, 0 ≤ φ y) :
    0 ≤ ⨆ y ∈ s, φ y := by
  by_cases hs : s.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hs
    by_cases hbdd : BddAbove (Set.range fun y ↦ ⨆ (_ : y ∈ s), φ y)
    · exact (hφ y₀ hy₀).trans ((by simp [hy₀] : φ y₀ = ⨆ (_ : y₀ ∈ s), φ y₀) ▸ le_ciSup hbdd y₀)
    · rw [Real.iSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hs; simp [hs]

private lemma ciSup_mem_le' {α : Type*} {s : Set α} {φ : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ y ∈ s, φ y ≤ M) : ⨆ y ∈ s, φ y ≤ M := by
  by_cases hα : Nonempty α
  · exact ciSup_le fun y ↦ by by_cases hy : y ∈ s <;> simp [hy, hM, hφ]
  · have : IsEmpty α := not_nonempty_iff.1 hα; simp [hM]

private lemma continuousOn_of_lipschitzOn' {E : Type*} [NormedAddCommGroup E]
    {Ω : Set E} {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖) : ContinuousOn f Ω := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    have h0 := hf_lip y hy x hx; simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
    simp [h0, hε]
  · refine ⟨ε / L, div_pos hε hL_pos, fun y hy hyd ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hyd
    calc |f y - f x| ≤ L * ‖y - x‖ := hf_lip y hy x hx
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hyd hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma integrableOn_of_bounded_lipschitzOn_subset {d : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hS_sub : S ⊆ Ω) (hmS : MeasurableSet S) {L : ℝ} (hL : 0 ≤ L)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |g x - g y| ≤ L * ‖x - y‖) :
    IntegrableOn g S := by
  by_cases hS_emp : S = ∅
  · rw [hS_emp]; exact integrableOn_empty
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hS_emp
    obtain ⟨R, hΩ_ball⟩ := hΩ_bdd.subset_ball x₀
    refine Integrable.mono' (g := fun _ ↦ |g x₀| + L * R)
      (integrableOn_const ((measure_mono (hS_sub.trans hΩ_ball)).trans_lt measure_ball_lt_top).ne)
      (((continuousOn_of_lipschitzOn' hL hg_lip).mono hS_sub).aestronglyMeasurable hmS) ?_
    filter_upwards [ae_restrict_mem hmS] with y hy
    have hlip0 := hg_lip y (hS_sub hy) x₀ (hS_sub hx₀)
    have hdist0 : ‖y - x₀‖ ≤ R := (Metric.mem_ball.1 (hΩ_ball (hS_sub hy))).le
    rw [Real.norm_eq_abs, show g y = g x₀ + (g y - g x₀) by ring]
    nlinarith [abs_add_le (g x₀) (g y - g x₀)]

private lemma innerCore_smul_mem {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_conv : Convex ℝ Ω) {x : EuclideanSpace ℝ (Fin d)} {h s : ℝ} (hs : |s| ≤ 1) (k : Fin d)
    (hxp : x + h • EuclideanSpace.single k 1 ∈ Ω)
    (hxm : x - h • EuclideanSpace.single k 1 ∈ Ω) :
    x + s • (h • EuclideanSpace.single k 1) ∈ Ω := by
  have hs_le := abs_le.1 hs
  rw [← show ((1 + s) / 2) • (x + h • EuclideanSpace.single k 1) +
      ((1 - s) / 2) • (x - h • EuclideanSpace.single k 1) =
      x + s • (h • EuclideanSpace.single k 1) by module]
  exact hΩ_conv hxp hxm (by linarith) (by linarith) (by ring)

private lemma convexOn_taylor_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {g : E → ℝ}
    (hg : ConvexOn ℝ Ω g) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hdiff : DifferentiableAt ℝ g x) : 0 ≤ g y - (g x + ⟪gradient g x, y - x⟫_ℝ) := by
  have h0 : IsLambdaConcaveOn 0 Ω (-g) := (isLambdaConcaveOn_iff_convexOn).2 (by simpa using hg)
  have htay := h0.taylor_le hx hy hdiff.neg
  have hgrad_neg : gradient (-g) x = -gradient g x := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, fderiv_neg, map_neg, toDual_gradient]
  rw [hgrad_neg, inner_neg_left] at htay
  simp only [Pi.neg_apply, zero_div, zero_mul] at htay; linarith

private lemma convexOn_oneDim_secant_bound' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {g : E → ℝ} (hg : ConvexOn ℝ Ω g)
    {x v : E} (hx : x ∈ Ω) (hxp : x + v ∈ Ω) (hxm : x - v ∈ Ω)
    (hdiff : DifferentiableAt ℝ g x) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    g (x + t • v) - g x - ⟪gradient g x, t • v⟫_ℝ ≤ g (x + v) + g (x - v) - 2 * g x := by
  have hmid : 0 ≤ g (x + v) + g (x - v) - 2 * g x := by
    have h1 := hg.2 hxp hxm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [show (1 / 2 : ℝ) • (x + v) + (1 / 2 : ℝ) • (x - v) = x by module] at h1
    simp only [smul_eq_mul] at h1; linarith
  have hsub_p : ⟪gradient g x, v⟫_ℝ ≤ g (x + v) - g x := by
    have h := convexOn_taylor_nonneg hg hx hxp hdiff; simp only [add_sub_cancel_left] at h; linarith
  have hsub_m : -⟪gradient g x, v⟫_ℝ ≤ g (x - v) - g x := by
    have h := convexOn_taylor_nonneg hg hx hxm hdiff
    simp only [sub_sub_cancel_left, inner_neg_right] at h; linarith
  rcases le_or_gt 0 t with ht0 | ht0
  · have hconv := hg.2 hx hxp (sub_nonneg.2 ht.2) ht0 (sub_add_cancel 1 t)
    rw [← show x + t • v = (1 - t) • x + t • (x + v) by module] at hconv
    simp only [smul_eq_mul] at hconv; rw [inner_smul_right]; nlinarith [ht.2, hmid, hconv, hsub_m]
  · set s := -t
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith [ht.1]
    have hconv := hg.2 hx hxm (sub_nonneg.2 hs1) hs0 (sub_add_cancel 1 s)
    rw [← show x + t • v = (1 - s) • x + s • (x - v) by dsimp [s]; module] at hconv
    simp only [smul_eq_mul] at hconv; rw [inner_smul_right]
    have h1 : g (x + t • v) - g x ≤ s * (g (x - v) - g x) := by linarith
    have h2 : s * ⟪gradient g x, v⟫_ℝ ≤ s * (g (x + v) - g x) :=
      mul_le_mul_of_nonneg_left hsub_p hs0
    have h3 : s * (g (x + v) + g (x - v) - 2 * g x) ≤ 1 * (g (x + v) + g (x - v) - 2 * g x) :=
      mul_le_mul_of_nonneg_right hs1 hmid
    dsimp [s] at h1 h2 h3; linarith

private lemma convexOn_euclidean_taylor_bound_convex {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω) {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ConvexOn ℝ Ω g) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) (hcore : ∀ k : Fin d, x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1 ∈ Ω ∧
      x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1 ∈ Ω)
    (hy : y ∈ Metric.ball x r) (hdiff : DifferentiableAt ℝ g x) :
    g y - (g x + ⟪gradient g x, y - x⟫_ℝ) ≤ (1 / (d : ℝ)) * ∑ k : Fin d,
      (g (x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) +
        g (x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) - 2 * g x) := by
  set h := ((d : ℝ) + 1) * r; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hh_pos : 0 < h := by positivity
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k 1
  let t : Fin d → ℝ := fun k ↦ ((d : ℝ) * (y - x) k) / h
  have ht_mem : ∀ k : Fin d, t k ∈ Icc (-1 : ℝ) 1 := fun k ↦ by
    rw [mem_Icc, ← abs_le, abs_div, abs_mul, Nat.abs_cast, abs_of_pos hh_pos, div_le_one hh_pos]
    have h1 : |(y - x) k| ≤ r :=
      (PiLp.norm_apply_le (y - x) k).trans (dist_eq_norm y x ▸ (Metric.mem_ball.1 hy).le)
    have h2 : (d : ℝ) * |(y - x) k| ≤ (d : ℝ) * r := mul_le_mul_of_nonneg_left h1 hd_pos.le
    rw [WithLp.ofLp_sub, Pi.sub_apply] at h2; dsimp [h]; nlinarith
  have hsum_yx : y - x = ∑ k : Fin d, (1 / (d : ℝ)) • (t k • (h • e k)) := by
    ext i
    simp only [e, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp only [EuclideanSpace.single, PiLp.single_eq_same, mul_one, t]
      field_simp [hd_pos.ne', hh_pos.ne']
    · intro k _ hki; simp [EuclideanSpace.single, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hy_comb : ∑ k : Fin d, (1 / (d : ℝ)) • (x + t k • (h • e k)) = y := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← hsum_yx, mul_one_div_cancel hd_pos.ne', one_smul]
    abel
  have hjensen := hg.map_sum_le (t := Finset.univ) (w := fun _ : Fin d ↦ (1 / (d : ℝ)))
    (p := fun k : Fin d ↦ x + t k • (h • e k)) (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne'])
    (fun k _ ↦ innerCore_smul_mem hΩ_conv (abs_le.2 (ht_mem k)) k (hcore k).1 (hcore k).2)
  rw [hy_comb] at hjensen; simp only [smul_eq_mul] at hjensen
  have hgrad_sum : ⟪gradient g x, y - x⟫_ℝ =
      ∑ k : Fin d, (1 / (d : ℝ)) * ⟪gradient g x, t k • (h • e k)⟫_ℝ := by
    rw [hsum_yx, inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ inner_smul_right _ _ _
  have hgx_sum : g x = ∑ _ : Fin d, (1 / (d : ℝ)) * g x := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hd_pos.ne', one_mul]
  calc g y - (g x + ⟪gradient g x, y - x⟫_ℝ)
      ≤ (∑ k : Fin d, (1 / (d : ℝ)) * g (x + t k • (h • e k))) -
          (∑ _ : Fin d, (1 / (d : ℝ)) * g x) -
          ∑ k : Fin d, (1 / (d : ℝ)) * ⟪gradient g x, t k • (h • e k)⟫_ℝ := by
        rw [← hgx_sum, ← hgrad_sum]; linarith
    _ = ∑ k : Fin d, (1 / (d : ℝ)) *
          (g (x + t k • (h • e k)) - g x - ⟪gradient g x, t k • (h • e k)⟫_ℝ) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ k : Fin d, (1 / (d : ℝ)) * (g (x + h • e k) + g (x - h • e k) - 2 * g x) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (convexOn_oneDim_secant_bound' hg hx (hcore k).1 (hcore k).2 hdiff (ht_mem k))
          (by positivity)
    _ = (1 / (d : ℝ)) * ∑ k : Fin d, (g (x + h • e k) + g (x - h • e k) - 2 * g x) :=
        (Finset.mul_sum _ _ _).symm

private lemma lambdaConcave_taylor_abs_innerCore_bound {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLambdaConcaveOn lam Ω f) (hx : x ∈ Ω)
    (hcore : ∀ k : Fin d, x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1 ∈ Ω ∧
      x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1 ∈ Ω)
    (hdiff : DifferentiableAt ℝ f x) :
    (⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤
      (lam / 2) * r ^ 2 + (1 / (d : ℝ)) * ∑ k : Fin d,
        (((lam / 2) * ‖x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1 - x₀‖ ^ 2 -
            f (x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1)) +
          ((lam / 2) * ‖x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1 - x₀‖ ^ 2 -
            f (x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1)) -
          2 * ((lam / 2) * ‖x - x₀‖ ^ 2 - f x)) := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (lam / 2) * ‖z - x₀‖ ^ 2
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ q z - f z
  have hg : ConvexOn ℝ Ω g := (isLambdaConcaveOn_iff_convexOn_sub_norm_sq_centered x₀).1 hf
  have hq_fderiv : HasFDerivAt q (lam • innerSL ℝ (x - x₀)) x := by
    refine HasFDerivAt.of_isLittleO (Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_)
    rw [Metric.eventually_nhds_iff]
    by_cases hlam0 : lam = 0
    · exact ⟨1, zero_lt_one, fun z _ ↦ by simpa [q, hlam0] using mul_nonneg hε.le (norm_nonneg _)⟩
    · refine ⟨ε / |lam|, div_pos hε (abs_pos.2 hlam0), fun z hz ↦ ?_⟩
      rw [dist_eq_norm] at hz
      have hdiff_id : q z - q x - (lam • innerSL ℝ (x - x₀)) (z - x) = (lam / 2) * ‖z - x‖ ^ 2 := by
        dsimp [q]; rw [show z - x₀ = (x - x₀) + (z - x) by abel, norm_add_sq_real]
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
      rw [hdiff_id, Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_ofNat, abs_pow, abs_norm]
      nlinarith [sq_nonneg ‖z - x‖, norm_nonneg (z - x), (le_div_iff₀' (abs_pos.2 hlam0)).1 hz.le]
  have hg_diff : DifferentiableAt ℝ g x := hq_fderiv.differentiableAt.sub hdiff
  have hq_taylor : ∀ y,
      q y - (q x + ⟪gradient q x, y - x⟫_ℝ) = (lam / 2) * ‖y - x‖ ^ 2 := fun y ↦ by
    have hgrad : ⟪gradient q x, y - x⟫_ℝ = lam * ⟪x - x₀, y - x⟫_ℝ := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hq_fderiv.fderiv,
        FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hgrad]; dsimp [q]; rw [show y - x₀ = (x - x₀) + (y - x) by abel, norm_add_sq_real]; ring
  have hgrad_sub : ∀ y,
      ⟪gradient g x, y - x⟫_ℝ = ⟪gradient q x, y - x⟫_ℝ - ⟪gradient f x, y - x⟫_ℝ := fun y ↦ by
    have hfd : fderiv ℝ g x = fderiv ℝ q x - fderiv ℝ f x := by
      simpa [g, Pi.sub_def] using fderiv_sub hq_fderiv.differentiableAt hdiff
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hfd]
    simp [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  refine ciSup_mem_le' ?_ fun y hy ↦ ?_
  · have hsum_nonneg : 0 ≤ ∑ k : Fin d, (g (x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) +
        g (x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) - 2 * g x) :=
      Finset.sum_nonneg fun k _ ↦ by
        have h1 := hg.2 (hcore k).1 (hcore k).2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        rw [show (1 / 2 : ℝ) • (x + (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) +
          (1 / 2 : ℝ) • (x - (((d : ℝ) + 1) * r) • EuclideanSpace.single k 1) = x by module] at h1
        simp only [smul_eq_mul] at h1; linarith
    positivity
  · have hg_rel : g y - (g x + ⟪gradient g x, y - x⟫_ℝ) =
        (lam / 2) * ‖y - x‖ ^ 2 - (f y - (f x + ⟪gradient f x, y - x⟫_ℝ)) := by
      dsimp [g]; rw [hgrad_sub y, ← hq_taylor y]; ring
    have hg_nonneg := convexOn_taylor_nonneg hg hx hy.2 hg_diff
    have hg_up := convexOn_euclidean_taylor_bound_convex hd hΩ_conv hr hg hx hcore hy.1 hg_diff
    rw [mem_inter_iff, Metric.mem_ball, dist_eq_norm] at hy
    have hlam_sq : (lam / 2) * ‖y - x‖ ^ 2 ≤ (lam / 2) * r ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy.1.le 2) (by positivity)
    rw [abs_le]; constructor <;> linarith [show 0 ≤ (lam / 2) * ‖y - x‖ ^ 2 by positivity]

private lemma lipschitz_taylor_abs_le_open {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hdiff : DifferentiableAt ℝ f x) :
    (⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤ 2 * L * r := by
  refine ciSup_mem_le' (by positivity) fun y hy ↦ ?_
  have hgrad_bound : |⟪gradient f x, y - x⟫_ℝ| ≤ L * ‖y - x‖ := by
    set v := y - x
    have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (⟪gradient f x, v⟫_ℝ) 0 := by
      have hline0 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hval : (fderiv ℝ f x) v = ⟪gradient f x, v⟫_ℝ := by
        rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      exact hval ▸ (by simpa using hdiff.hasFDerivAt :
        HasFDerivAt f (fderiv ℝ f x) ((fun t : ℝ ↦ x + t • v) 0)).comp_hasDerivAt 0 hline0
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, |f (x + t • v) - f x| / t ≤ L * ‖v‖ := by
      have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Ω :=
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ x + t • v) 0).eventually
          (hΩ.mem_nhds (by simpa using hx))
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      rw [div_le_iff₀ ht0]
      calc |f (x + t • v) - f x| ≤ L * ‖(x + t • v) - x‖ := hf_lip _ ht _ hx
        _ = L * ‖v‖ * t := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]; ring
    have htend : Tendsto (fun t : ℝ ↦ |f (x + t • v) - f x| / t) (𝓝[>] 0)
        (𝓝 |⟪gradient f x, v⟫_ℝ|) := by
      refine ((hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
        (nhdsWithin_mono 0 (fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht))).norm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
      simp only [slope_def_field, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_div,
        abs_of_pos ht0]
    exact le_of_tendsto htend hev
  rw [mem_inter_iff, Metric.mem_ball, dist_eq_norm] at hy
  calc |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|
      = |(f y - f x) - ⟪gradient f x, y - x⟫_ℝ| := by ring_nf
    _ ≤ |f y - f x| + |⟪gradient f x, y - x⟫_ℝ| := abs_sub _ _
    _ ≤ L * ‖y - x‖ + L * ‖y - x‖ := add_le_add (hf_lip y hy.2 x hx) hgrad_bound
    _ ≤ 2 * L * r := by nlinarith [hy.1.le]

private lemma ae_differentiableAt_of_lipschitzOn_open {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ Ω → DifferentiableAt ℝ f x :=
  LocallyLipschitzOn.ae_differentiableAt_of_mem (fun _ _ ↦
    ⟨⟨L, hL⟩, Ω, self_mem_nhdsWithin, fun a ha b hb ↦ by
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
      refine (ENNReal.ofReal_le_ofReal (hf_lip a ha b hb)).trans ?_
      rw [ENNReal.ofReal_mul hL, ENNReal.ofReal_eq_coe_nnreal hL]; rfl⟩) hΩ_open

private lemma aesm_taylor_sup_open {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖) :
    AEStronglyMeasurable
      (fun x ↦ ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|)
      (MeasureTheory.volume.restrict Ω) := by
  classical
  have hf_cont : ContinuousOn f Ω := continuousOn_of_lipschitzOn' hL hf_lip
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := Ω.indicator f
  have hf₀_meas : Measurable f₀ := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : f₀ ⁻¹' U = (Ω ∩ {x | x ∈ Ω ∧ f x ∈ U}) ∪ (Ωᶜ ∩ {x | (0 : ℝ) ∈ U}) := by
      ext x; by_cases hx : x ∈ Ω <;> simp [f₀, hx]
    have hopen1 : IsOpen (Ω ∩ {x | x ∈ Ω ∧ f x ∈ U}) := by
      rw [show Ω ∩ {x | x ∈ Ω ∧ f x ∈ U} = Subtype.val '' {x : Ω | f x ∈ U} by ext; simp [and_comm]]
      exact hΩ_open.isOpenMap_subtype_val _ (hU.preimage hf_cont.domRestrict)
    rw [hpre]; refine MeasurableSet.union hopen1.measurableSet ?_
    by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0, hΩ_open.measurableSet.compl]
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  have : Countable D := hD_count.to_subtype; have : Nonempty D := hD_dense.nonempty.to_subtype
  let ψ₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y x ↦ |f₀ y - (f₀ x + ⟪gradient f₀ x, y - x⟫_ℝ)|
  have hψ₀_meas : ∀ y, Measurable (ψ₀ y) := fun y ↦ by
    have hgrad : Measurable (gradient f₀) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ f₀)
    exact (measurable_const.sub (hf₀_meas.add (continuous_inner.measurable.comp
      (hgrad.prodMk (measurable_const.sub measurable_id))))).norm
  let termD : D → EuclideanSpace ℝ (Fin d) → ℝ := fun y x ↦
    if (y : EuclideanSpace ℝ (Fin d)) ∈ Ω then
      (Metric.ball (y : EuclideanSpace ℝ (Fin d)) r ∩ Ω).indicator (ψ₀ y) x else 0
  have hΦ₀_meas : Measurable (fun x ↦ ⨆ y : D, termD y x) := Measurable.iSup fun y ↦ by
    dsimp [termD]; split_ifs
    · exact (hψ₀_meas y).indicator (measurableSet_ball.inter hΩ_open.measurableSet)
    · exact measurable_const
  refine hΦ₀_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
  have hgrad_eq : gradient f₀ x = gradient f x := by
    have hev : f₀ =ᶠ[𝓝 x] f := by filter_upwards [hΩ_open.mem_nhds hx] with z hz; simp [f₀, hz]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [toDual_gradient, toDual_gradient, hev.fderiv_eq]
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|
  have hterm_eq : ∀ y ∈ Ω, ψ₀ y x = ψ y := fun y hy ↦ by
    dsimp [ψ₀, ψ]
    rw [show f₀ y = f y by simp [f₀, hy], show f₀ x = f x by simp [f₀, hx], hgrad_eq]
  have hterm_bound : ∀ y ∈ Metric.ball x r ∩ Ω, ψ y ≤ (L + ‖gradient f x‖) * r := fun y hy ↦ by
    have hyx_r : ‖y - x‖ ≤ r := by
      rw [mem_inter_iff, Metric.mem_ball, dist_eq_norm] at hy; exact hy.1.le
    calc ψ y ≤ |f y - f x| + |⟪gradient f x, y - x⟫_ℝ| := by
          rw [show ψ y = |(f y - f x) - ⟪gradient f x, y - x⟫_ℝ| by dsimp [ψ]; ring_nf]
          exact abs_sub _ _
      _ ≤ L * ‖y - x‖ + ‖gradient f x‖ * ‖y - x‖ :=
          add_le_add (hf_lip y hy.2 x hx) (abs_real_inner_le_norm _ _)
      _ ≤ (L + ‖gradient f x‖) * r := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_left hyx_r (by positivity)
  have hball_symm : ∀ y ∈ Ω, x ∈ Metric.ball y r ∩ Ω → y ∈ Metric.ball x r ∩ Ω :=
    fun y hyΩ hy ↦ ⟨by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.1 hy.1, hyΩ⟩
  have hMx : 0 ≤ (L + ‖gradient f x‖) * r := by positivity
  have hbdd_D : BddAbove (Set.range fun y : D ↦ termD y x) := by
    refine ⟨(L + ‖gradient f x‖) * r, Set.forall_mem_range.2 fun y ↦ ?_⟩
    dsimp [termD]; split_ifs with hyΩ
    · by_cases hy : x ∈ Metric.ball (y : EuclideanSpace ℝ (Fin d)) r ∩ Ω
      · rw [indicator_of_mem hy, hterm_eq _ hyΩ]; exact hterm_bound _ (hball_symm _ hyΩ hy)
      · rw [indicator_of_notMem hy]; exact hMx
    · exact hMx
  symm; refine le_antisymm ?_ ?_
  · refine ciSup_mem_le' (Real.iSup_nonneg fun y ↦ by
        dsimp [termD]; split_ifs
        · exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
        · exact le_rfl) fun y hy ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont_y : ContinuousWithinAt ψ (Metric.ball x r ∩ Ω) y := by
      simp_rw [ψ, ← Real.norm_eq_abs]
      exact ContinuousWithinAt.norm ((hf_cont.mono inter_subset_right y hy).sub
        (by fun_prop : Continuous fun z ↦ f x + ⟪gradient f x, z - x⟫_ℝ).continuousWithinAt)
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousWithinAt_iff.1 hcont_y ε hε
    obtain ⟨δ', hδ', hδ'_ball⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball.inter hΩ_open) y hy
    obtain ⟨z, hz_ball, hz_D⟩ := hD_dense.inter_open_nonempty
      (Metric.ball y (min δ δ')) Metric.isOpen_ball ⟨y, Metric.mem_ball_self (lt_min hδ hδ')⟩
    have hz_mem : z ∈ Metric.ball x r ∩ Ω :=
      hδ'_ball (Metric.ball_subset_ball (min_le_right _ _) hz_ball)
    have hclose := hδ_bound hz_mem ((Metric.mem_ball.1 hz_ball).trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_sub_lt_iff] at hclose
    have h1 : termD ⟨z, hz_D⟩ x = ψ z := by
      have hx_in_z : x ∈ Metric.ball z r ∩ Ω :=
        ⟨by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.1 hz_mem.1, hx⟩
      dsimp [termD]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hz_mem.2 hnot), indicator_of_mem hx_in_z,
        hterm_eq _ hz_mem.2]
    linarith [h1 ▸ le_ciSup hbdd_D ⟨z, hz_D⟩]
  · refine ciSup_le fun y ↦ ?_
    dsimp [termD]; split_ifs with hyΩ
    · by_cases hy : x ∈ Metric.ball (y : EuclideanSpace ℝ (Fin d)) r ∩ Ω
      · rw [indicator_of_mem hy, hterm_eq _ hyΩ]
        have hbdd : BddAbove (Set.range fun z ↦ ⨆ (_ : z ∈ Metric.ball x r ∩ Ω), ψ z) :=
          ⟨(L + ‖gradient f x‖) * r, Set.forall_mem_range.2 fun z ↦ by
            by_cases hz : z ∈ Metric.ball x r ∩ Ω <;> simp [hz, hMx, hterm_bound]⟩
        rw [show ψ y = ⨆ (_ : (y : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball x r ∩ Ω), ψ y by
          simp [hball_symm _ hyΩ hy]]
        exact le_ciSup hbdd _
      · rw [indicator_of_notMem hy]; exact ciSup_mem_nonneg' fun _ _ ↦ abs_nonneg _
    · exact ciSup_mem_nonneg' fun _ _ ↦ abs_nonneg _

private lemma integrableOn_taylor_sup_convex {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖) :
    IntegrableOn
      (fun x ↦ ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) Ω := by
  by_cases hΩ_emp : Ω = ∅
  · rw [hΩ_emp]; exact integrableOn_empty
  · obtain ⟨x₀, _⟩ := Set.nonempty_iff_ne_empty.2 hΩ_emp
    obtain ⟨_, hΩ_ball⟩ := hΩ_bdd.subset_ball x₀
    refine Integrable.mono' (g := fun _ ↦ 2 * L * r)
      (integrableOn_const ((measure_mono hΩ_ball).trans_lt measure_ball_lt_top).ne)
      (aesm_taylor_sup_open hΩ_open hr hL hf_lip) ?_
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet,
      ae_restrict_of_ae (ae_differentiableAt_of_lipschitzOn_open hΩ_open hL hf_lip)] with x hx hd
    rw [Real.norm_of_nonneg (ciSup_mem_nonneg' fun _ _ ↦ abs_nonneg _)]
    exact lipschitz_taylor_abs_le_open hΩ_open hL hr hf_lip hx (hd hx)

end CoreAndMeasure

/-! ### Projection Volume and Boundary Strip Estimates -/

section ProjectionAndBoundary

private noncomputable def coordSplitProdEquiv (n : ℕ) (k : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (ConvexBoundary.coordSplitEquiv n k).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin n))).symm

private lemma coordSplitProdEquiv_measurePreserving (n : ℕ) (k : Fin (n + 1)) :
    MeasurePreserving (coordSplitProdEquiv n k) MeasureTheory.volume MeasureTheory.volume :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ (EuclideanSpace ℝ (Fin n))).comp
    (by simpa [LinearIsometryEquiv.coe_toMeasurableEquiv] using
      (ConvexBoundary.coordSplitEquiv n k).measurePreserving)

private lemma coordSplitProd_image_isOpen {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_open : IsOpen Ω) (k : Fin (n + 1)) :
    IsOpen (coordSplitProdEquiv n k '' Ω) := by
  rw [show coordSplitProdEquiv n k '' Ω = (WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin n))) ''
      (ConvexBoundary.coordSplitEquiv n k '' Ω) by
    ext ⟨t, x'⟩; exact ⟨fun ⟨x, hx, hxt⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, hxt⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hpt⟩ ↦ ⟨x, hx, hpt⟩⟩]
  exact (WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin n))).isOpenMap _
    ((ConvexBoundary.coordSplitEquiv n k).toHomeomorph.isOpenMap Ω hΩ_open)

private lemma isBounded_coordSplit_image {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_bdd : Bornology.IsBounded Ω)
    (k : Fin (n + 1)) : Bornology.IsBounded (ConvexBoundary.coordSplitEquiv n k '' Ω) := by
  let e := ConvexBoundary.coordSplitEquiv n k
  rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))]
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (e.symm 0)
  refine ⟨R, fun p ⟨x, hx, hpx⟩ ↦ hpx ▸ ?_⟩
  rw [Metric.mem_closedBall, show (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) = e (e.symm 0) by
    simp, e.dist_map]
  exact Metric.mem_closedBall.1 (hR hx)

private lemma measurableSet_snd_coordSplit_image {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (k : Fin (n + 1)) :
    MeasurableSet (WithLp.snd '' (ConvexBoundary.coordSplitEquiv n k '' Ω)) := by
  let e := ConvexBoundary.coordSplitEquiv n k
  have hΩlp_open : IsOpen (e '' Ω) := e.toHomeomorph.isOpenMap Ω hΩ_open
  rw [ConvexBoundary.snd_image_eq_interior_snd_image_closure hΩlp_open
    (hΩ_conv.linear_image e.toLinearEquiv.toLinearMap)]
  exact isOpen_interior.measurableSet

private lemma coordSplit_graph_finite {n : ℕ}
    {Ωlp : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))} (hΩ_bdd : Bornology.IsBounded Ωlp)
    {x' : EuclideanSpace ℝ (Fin n)} (hx' : x' ∈ WithLp.snd '' closure Ωlp) :
    ConvexBoundary.lowerGraph Ωlp x' ≠ ⊥ ∧ ConvexBoundary.lowerGraph Ωlp x' ≠ ⊤ ∧
      ConvexBoundary.upperGraph Ωlp x' ≠ ⊥ ∧ ConvexBoundary.upperGraph Ωlp x' ≠ ⊤ := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
  have hM : ∀ t : ℝ, WithLp.toLp 2 (t, x') ∈ closure Ωlp → |t| ≤ max R 0 := fun t ht ↦ by
    have h1 := WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := ℝ) (β := EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (t, x'))
    have h2 : ‖WithLp.toLp 2 (t, x')‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        closure_minimal hR Metric.isClosed_closedBall ht
    rw [WithLp.toLp_fst, Real.norm_eq_abs] at h1; exact (h1.trans h2).trans (le_max_left R 0)
  refine ⟨?_, ConvexBoundary.lowerGraph_ne_top_of_mem_snd_closure hx',
    ConvexBoundary.upperGraph_ne_bot_of_mem_snd_closure hx', ?_⟩
  · have hge : ((-max R 0 : ℝ) : EReal) ≤ ConvexBoundary.lowerGraph Ωlp x' := by
      rw [ConvexBoundary.le_lowerGraph_iff]
      exact fun t ht ↦ by exact_mod_cast (abs_le.1 (hM t ht)).1
    intro h; rw [h] at hge; exact absurd hge (not_le.2 (EReal.bot_lt_coe (-max R 0)))
  · have hle : ConvexBoundary.upperGraph Ωlp x' ≤ ((max R 0 : ℝ) : EReal) := by
      rw [ConvexBoundary.upperGraph_le_iff]
      exact fun t ht ↦ by exact_mod_cast (abs_le.1 (hM t ht)).2
    intro h; rw [h] at hle; exact absurd hle (not_le.2 (EReal.coe_lt_top (max R 0)))

private lemma mem_coordSplit_lp_iff {n : ℕ}
    {Ωlp : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))} (hΩ_open : IsOpen Ωlp)
    (hΩ_conv : Convex ℝ Ωlp) (hΩ_bdd : Bornology.IsBounded Ωlp)
    {x' : EuclideanSpace ℝ (Fin n)} (hx' : x' ∈ WithLp.snd '' Ωlp) (t : ℝ) :
    WithLp.toLp 2 (t, x') ∈ Ωlp ↔
      (ConvexBoundary.lowerGraph Ωlp x').toReal < t ∧
        t < (ConvexBoundary.upperGraph Ωlp x').toReal := by
  obtain ⟨hlb, hlt, hub, hut⟩ := coordSplit_graph_finite hΩ_bdd
    (let ⟨p, hp, hpx⟩ := hx'; ⟨p, subset_closure hp, hpx⟩)
  rw [ConvexBoundary.mem_iff_mem_snd_image_and_lowerGraph_lt_lt_upperGraph hΩ_open hΩ_conv]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [← EReal.coe_toReal hlt hlb, ← EReal.coe_toReal hut hub,
    EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
  exact and_iff_right hx'

private lemma hausdorffMeasure_frontier_ne_top {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) : μH[(n : ℝ)] (frontier Ω) ≠ ∞ := by
  have hfin := Convex.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen hΩ_conv hΩ_open hΩ_bdd
  rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel,
    MeasureTheory.Measure.euclideanHausdorffMeasure_def n] at hfin
  have hne0 : (MeasureTheory.Measure.addHaarScalarFactor
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2
      (MeasureTheory.Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n)
  intro htop
  change ((MeasureTheory.Measure.addHaarScalarFactor
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] : ℝ≥0) : ℝ≥0∞) *
      μH[(n : ℝ)] (frontier Ω) < ∞ at hfin
  rw [htop, ENNReal.mul_top hne0] at hfin; exact (lt_self_iff_false ∞).1 hfin

private lemma volume_snd_proj_le_hausdorffMeasure_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (k : Fin (n + 1)) :
    MeasureTheory.volume (WithLp.snd '' (ConvexBoundary.coordSplitEquiv n k '' Ω)) ≤
      ENNReal.ofReal (max 1 (volumeToHausdorffScale n)) * μH[(n : ℝ)] (frontier Ω) := by
  let e := ConvexBoundary.coordSplitEquiv n k
  let Ωlp : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) := e '' Ω
  let proj : Set (EuclideanSpace ℝ (Fin n)) := WithLp.snd '' Ωlp
  have hΩlp_open : IsOpen Ωlp := e.toHomeomorph.isOpenMap Ω hΩ_open
  have hΩlp_bdd : Bornology.IsBounded Ωlp := isBounded_coordSplit_image hΩ_bdd k
  have h_sub_frontier : proj ⊆ WithLp.snd '' frontier Ωlp := by
    rintro x' ⟨p, hp, rfl⟩
    obtain ⟨hnb, hnt, _⟩ := coordSplit_graph_finite hΩlp_bdd ⟨p, subset_closure hp, rfl⟩
    exact ⟨_, ConvexBoundary.toLp_toReal_lowerGraph_mem_frontier hΩlp_open hnb hnt, rfl⟩
  have hsnd_lip : LipschitzWith 1 (WithLp.snd : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n)) :=
    lipschitzWith_iff_dist_le_mul.2 fun p q ↦ by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← WithLp.sub_snd] using
        WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (α := ℝ) (β := EuclideanSpace ℝ (Fin n)) (p - q)
  have hH_proj : μH[(n : ℝ)] proj ≤ μH[(n : ℝ)] (frontier Ω) := calc
    μH[(n : ℝ)] proj ≤ μH[(n : ℝ)] (WithLp.snd '' frontier Ωlp) := measure_mono h_sub_frontier
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] (frontier Ωlp) :=
        hsnd_lip.hausdorffMeasure_image_le (Nat.cast_nonneg n) (frontier Ωlp)
    _ = μH[(n : ℝ)] (e '' frontier Ω) := by
        rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul]
        exact congrArg (μH[(n : ℝ)] ·) (e.toHomeomorph.image_frontier Ω).symm
    _ = μH[(n : ℝ)] (frontier Ω) :=
        e.isometry.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)) (frontier Ω)
  have hvol_eq : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) =
      MeasureTheory.Measure.addHaarScalarFactor
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] • μH[(n : ℝ)] := by
    simpa [MeasureTheory.Measure.euclideanHausdorffMeasure_def n] using
      (EuclideanSpace.euclideanHausdorffMeasure_eq_volume n).symm
  calc MeasureTheory.volume proj
      = ((MeasureTheory.Measure.addHaarScalarFactor
          (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] : ℝ≥0) : ℝ≥0∞) *
          μH[(n : ℝ)] proj := by
        simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.smul_def] using
          congrArg (· proj) hvol_eq
    _ ≤ ENNReal.ofReal (max 1 (volumeToHausdorffScale n)) * μH[(n : ℝ)] proj := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right 1 _)
    _ ≤ ENNReal.ofReal (max 1 (volumeToHausdorffScale n)) * μH[(n : ℝ)] (frontier Ω) :=
        mul_le_mul_right hH_proj _

private lemma volume_coordSplit_fiber_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (k : Fin (n + 1)) {T : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hT_meas : MeasurableSet T)
    (hT_sub : T ⊆ coordSplitProdEquiv n k '' Ω) {M : ℝ}
    (h_fiber : ∀ x' ∈ WithLp.snd '' (ConvexBoundary.coordSplitEquiv n k '' Ω),
      MeasureTheory.volume ((fun t : ℝ ↦ (t, x')) ⁻¹' T) ≤ ENNReal.ofReal M) :
    MeasureTheory.volume T ≤ ENNReal.ofReal M *
      MeasureTheory.volume (WithLp.snd '' (ConvexBoundary.coordSplitEquiv n k '' Ω)) := by
  let e := ConvexBoundary.coordSplitEquiv n k
  let proj : Set (EuclideanSpace ℝ (Fin n)) := WithLp.snd '' (e '' Ω)
  have hproj_meas : MeasurableSet proj := measurableSet_snd_coordSplit_image hΩ_conv hΩ_open k
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply_symm hT_meas]
  calc ∫⁻ x', MeasureTheory.volume ((fun t : ℝ ↦ (t, x')) ⁻¹' T)
      ≤ ∫⁻ x', proj.indicator (fun _ ↦ ENNReal.ofReal M) x' :=
        lintegral_mono_ae (Filter.Eventually.of_forall fun x' ↦ by
          by_cases hx' : x' ∈ proj
          · rw [indicator_of_mem hx']; exact h_fiber x' hx'
          · rw [indicator_of_notMem hx']
            have hemp : (fun t : ℝ ↦ (t, x')) ⁻¹' T = ∅ := by
              ext t; simp only [mem_preimage, mem_empty_iff_false, iff_false]; intro ht
              obtain ⟨x, hx, hxt⟩ := hT_sub ht
              exact hx' ⟨e x, ⟨x, hx, rfl⟩, by
                simpa [WithLp.ofLp_snd] using
                  congrArg Prod.snd (show (e x).ofLp = (t, x') from hxt)⟩
            rw [hemp, measure_empty])
    _ = ENNReal.ofReal M * MeasureTheory.volume proj :=
        lintegral_indicator_const hproj_meas (ENNReal.ofReal M)

private lemma volume_real_domain_le_const_mul_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    MeasureTheory.volume.real Ω ≤
      max 1 (volumeToHausdorffScale n) * Metric.diam Ω * (μH[(n : ℝ)] (frontier Ω)).toReal := by
  let e := ConvexBoundary.coordSplitEquiv n 0; let φ := coordSplitProdEquiv n 0
  let Ωlp : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) := e '' Ω
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := φ '' Ω
  have hS_meas : MeasurableSet S := (coordSplitProd_image_isOpen hΩ_open 0).measurableSet
  have hΩ_vol : MeasureTheory.volume Ω = MeasureTheory.volume S :=
    (by ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ (φ.injective hyx) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩ :
      φ ⁻¹' S = Ω) ▸
      (coordSplitProdEquiv_measurePreserving n 0).measure_preimage hS_meas.nullMeasurableSet
  have hΩlp_open : IsOpen Ωlp := e.toHomeomorph.isOpenMap Ω hΩ_open
  have hΩlp_conv : Convex ℝ Ωlp := hΩ_conv.linear_image e.toLinearEquiv.toLinearMap
  have hΩlp_bdd : Bornology.IsBounded Ωlp := isBounded_coordSplit_image hΩ_bdd 0
  have h1 : MeasureTheory.volume Ω ≤ ENNReal.ofReal (Metric.diam Ω) *
      MeasureTheory.volume (WithLp.snd '' (e '' Ω)) := by
    rw [hΩ_vol]
    refine volume_coordSplit_fiber_bound hΩ_conv hΩ_open 0 hS_meas Subset.rfl fun x' hx' ↦ ?_
    obtain ⟨hlb, hlt, hub, hut⟩ := coordSplit_graph_finite hΩlp_bdd
      (let ⟨p, hp, hpx⟩ := hx'; ⟨p, subset_closure hp, hpx⟩)
    set a := (ConvexBoundary.lowerGraph Ωlp x').toReal
    set b := (ConvexBoundary.upperGraph Ωlp x').toReal
    have hsub_Ioo : (fun t : ℝ ↦ (t, x')) ⁻¹' S ⊆ Ioo a b := fun t ⟨x, hx, hxt⟩ ↦
      (mem_coordSplit_lp_iff hΩlp_open hΩlp_conv hΩlp_bdd hx' t).1
        ⟨x, hx, (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin n))).injective hxt⟩
    have hab_dist : b - a ≤ Metric.diam Ω := by
      have hdm : ‖WithLp.toLp 2 (b, x') - WithLp.toLp 2 (a, x')‖ ≤ Metric.diam (closure Ωlp) := by
        simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hΩlp_bdd.closure
          (ConvexBoundary.toLp_toReal_upperGraph_mem_closure hub hut)
          (ConvexBoundary.toLp_toReal_lowerGraph_mem_closure hlb hlt)
      have hfst := WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := ℝ)
        (β := EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (b, x') - WithLp.toLp 2 (a, x'))
      simp only [WithLp.sub_fst, WithLp.toLp_fst, Real.norm_eq_abs] at hfst
      exact ((le_abs_self (b - a)).trans hfst).trans
        (hdm.trans_eq ((Metric.diam_closure Ωlp).trans (e.diam_image Ω)))
    exact (measure_mono hsub_Ioo).trans (Real.volume_Ioo.symm ▸ ENNReal.ofReal_le_ofReal hab_dist)
  have h2 := volume_snd_proj_le_hausdorffMeasure_frontier hΩ_open hΩ_bdd 0
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hausdorffMeasure_frontier_ne_top hΩ_conv hΩ_open
      hΩ_bdd))) (h1.trans (mul_le_mul_right h2 _))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal Metric.diam_nonneg,
    ENNReal.toReal_ofReal (le_trans zero_le_one (le_max_left _ _))] at hto
  exact hto.trans_eq (by ring)

private lemma volume_shift_diff_le_proj {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (k : Fin (n + 1)) {s : ℝ} (hs : 0 ≤ s) :
    MeasureTheory.volume {x ∈ Ω | x + s • EuclideanSpace.single k 1 ∉ Ω} ≤
      ENNReal.ofReal s *
        MeasureTheory.volume (WithLp.snd '' (ConvexBoundary.coordSplitEquiv n k '' Ω)) ∧
    MeasureTheory.volume {x ∈ Ω | x - s • EuclideanSpace.single k 1 ∉ Ω} ≤
      ENNReal.ofReal s *
        MeasureTheory.volume (WithLp.snd '' (ConvexBoundary.coordSplitEquiv n k '' Ω)) := by
  let e := ConvexBoundary.coordSplitEquiv n k; let φ := coordSplitProdEquiv n k
  let Ωlp : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) := e '' Ω
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := φ '' Ω
  have hΩlp_open : IsOpen Ωlp := e.toHomeomorph.isOpenMap Ω hΩ_open
  have hΩlp_conv : Convex ℝ Ωlp := hΩ_conv.linear_image e.toLinearEquiv.toLinearMap
  have hΩlp_bdd : Bornology.IsBounded Ωlp := isBounded_coordSplit_image hΩ_bdd k
  have he_single : e (EuclideanSpace.single k (1 : ℝ)) = WithLp.toLp 2 (1, 0) := by
    apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin n))).injective; apply Prod.ext
    · simp [e, ConvexBoundary.coordSplitEquiv_apply_fst, EuclideanSpace.single, PiLp.single_eq_same]
    · ext j; change (e (EuclideanSpace.single k (1 : ℝ))).snd j = (0 : EuclideanSpace ℝ (Fin n)) j
      rw [ConvexBoundary.coordSplitEquiv_apply_snd_apply]
      simp [EuclideanSpace.single, Fin.succAbove_ne k j]
  have h_shift_bound : ∀ c : ℝ,
      MeasureTheory.volume {x ∈ Ω | x + c • EuclideanSpace.single k 1 ∉ Ω} ≤ ENNReal.ofReal |c| *
        MeasureTheory.volume (WithLp.snd '' (ConvexBoundary.coordSplitEquiv n k '' Ω)) := fun c ↦ by
    let T : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p ∈ S | (p.1 + c, p.2) ∉ S}
    have hS_open : IsOpen S := coordSplitProd_image_isOpen hΩ_open k
    have hT_meas : MeasurableSet T := hS_open.measurableSet.inter (hS_open.preimage
      ((continuous_fst.add continuous_const).prodMk continuous_snd)).measurableSet.compl
    have hpre_T : φ ⁻¹' T = {x ∈ Ω | x + c • EuclideanSpace.single k 1 ∉ Ω} := by
      ext x; simp only [mem_preimage, T, Set.mem_ofPred_eq]
      have hφ_shift : φ (x + c • EuclideanSpace.single k 1) = ((φ x).1 + c, (φ x).2) := by
        have h2 : φ (x + c • EuclideanSpace.single k 1) =
            WithLp.ofLp (e x + c • WithLp.toLp 2 (1, 0)) := by
          change WithLp.ofLp (e (x + c • EuclideanSpace.single k 1)) = _
          rw [map_add, map_smul, he_single]
        rw [h2, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp]; apply Prod.ext
        · change (e x).fst + c * 1 = (e x).ofLp.1 + c; simp [WithLp.ofLp_fst]
        · change (e x).snd + c • (0 : EuclideanSpace ℝ (Fin n)) = (e x).ofLp.2
          simp [WithLp.ofLp_snd]
      have hiff : ∀ z, φ z ∈ S ↔ z ∈ Ω := fun z ↦
        ⟨fun ⟨y, hy, hyz⟩ ↦ (φ.injective hyz) ▸ hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
      rw [hiff x, ← hφ_shift, hiff]
    rw [show MeasureTheory.volume {x ∈ Ω | x + c • EuclideanSpace.single k 1 ∉ Ω} =
        MeasureTheory.volume T from hpre_T ▸
      (coordSplitProdEquiv_measurePreserving n k).measure_preimage hT_meas.nullMeasurableSet]
    refine volume_coordSplit_fiber_bound hΩ_conv hΩ_open k hT_meas (fun _ h ↦ h.1) fun x' hx' ↦ ?_
    set a := (ConvexBoundary.lowerGraph Ωlp x').toReal
    set b := (ConvexBoundary.upperGraph Ωlp x').toReal
    have hmem_t : ∀ t : ℝ, t ∈ (fun t : ℝ ↦ (t, x')) ⁻¹' T ↔
        (a < t ∧ t < b) ∧ ¬(a < t + c ∧ t + c < b) := fun t ↦ by
      have hS_iff : ∀ u : ℝ, (u, x') ∈ S ↔ WithLp.toLp 2 (u, x') ∈ Ωlp := fun u ↦
        ⟨fun ⟨x, hx, hxt⟩ ↦ ⟨x, hx, (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin n))).injective hxt⟩,
          fun ⟨x, hx, hxt⟩ ↦ ⟨x, hx, congrArg WithLp.ofLp hxt⟩⟩
      simp only [mem_preimage, T, Set.mem_ofPred_eq, hS_iff,
        mem_coordSplit_lp_iff hΩlp_open hΩlp_conv hΩlp_bdd hx']; rfl
    rcases le_or_gt 0 c with hc0 | hc0
    · refine (measure_mono (t := Ico (b - c) b) fun t ht ↦ ?_).trans_eq
        (by rw [Real.volume_Ico, abs_of_nonneg hc0]; ring_nf)
      rw [hmem_t] at ht; rw [mem_Ico]
      exact ⟨by by_contra hlt; push Not at hlt; exact ht.2 ⟨by linarith, by linarith⟩, ht.1.2⟩
    · refine (measure_mono (t := Ioc a (a - c)) fun t ht ↦ ?_).trans_eq
        (by rw [Real.volume_Ioc, abs_of_neg hc0]; ring_nf)
      rw [hmem_t] at ht; rw [mem_Ioc]
      exact ⟨ht.1.1, by by_contra hgt; push Not at hgt; exact ht.2 ⟨by linarith, by linarith⟩⟩
  exact ⟨by simpa only [abs_of_nonneg hs] using h_shift_bound s,
    by simpa only [sub_eq_add_neg, ← neg_smul, abs_neg, abs_of_nonneg hs] using h_shift_bound (-s)⟩

private lemma volume_real_sdiff_innerCore_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {h : ℝ} (hh : 0 ≤ h) :
    MeasureTheory.volume.real (Ω \ {x ∈ Ω | ∀ k : Fin (n + 1),
        x + h • EuclideanSpace.single k 1 ∈ Ω ∧ x - h • EuclideanSpace.single k 1 ∈ Ω}) ≤
      2 * ((n : ℝ) + 1) * max 1 (volumeToHausdorffScale n) * h *
        (μH[(n : ℝ)] (frontier Ω)).toReal := by
  let Ω' := {x ∈ Ω | ∀ k : Fin (n + 1),
    x + h • EuclideanSpace.single k 1 ∈ Ω ∧ x - h • EuclideanSpace.single k 1 ∈ Ω}
  let A : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    {x ∈ Ω | x + h • EuclideanSpace.single k 1 ∉ Ω}
  let B : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    {x ∈ Ω | x - h • EuclideanSpace.single k 1 ∉ Ω}
  have hsub : Ω \ Ω' ⊆ ⋃ k : Fin (n + 1), (A k ∪ B k) := fun x hx ↦ by
    have hnot : ¬ ∀ k : Fin (n + 1), x + h • EuclideanSpace.single k 1 ∈ Ω ∧
        x - h • EuclideanSpace.single k 1 ∈ Ω := fun hall ↦ hx.2 ⟨hx.1, hall⟩
    push Not at hnot; obtain ⟨k, hk⟩ := hnot; refine mem_iUnion.2 ⟨k, ?_⟩
    by_cases hp : x + h • EuclideanSpace.single k 1 ∈ Ω
    · exact Or.inr ⟨hx.1, hk hp⟩
    · exact Or.inl ⟨hx.1, hp⟩
  let M : ℝ≥0∞ := ENNReal.ofReal h *
    (ENNReal.ofReal (max 1 (volumeToHausdorffScale n)) * μH[(n : ℝ)] (frontier Ω))
  have h_each : ∀ k : Fin (n + 1), MeasureTheory.volume (A k) + MeasureTheory.volume (B k) ≤
      2 * M := fun k ↦ by
    have hproj := volume_snd_proj_le_hausdorffMeasure_frontier hΩ_open hΩ_bdd k
    have hAB := volume_shift_diff_le_proj hΩ_conv hΩ_open hΩ_bdd k hh
    calc MeasureTheory.volume (A k) + MeasureTheory.volume (B k)
        ≤ M + M := add_le_add (hAB.1.trans (mul_le_mul_right hproj _))
            (hAB.2.trans (mul_le_mul_right hproj _))
      _ = 2 * M := by ring
  have h_enn : MeasureTheory.volume (Ω \ Ω') ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (2 * M) := calc
    MeasureTheory.volume (Ω \ Ω') ≤ MeasureTheory.volume (⋃ k : Fin (n + 1), (A k ∪ B k)) :=
        measure_mono hsub
    _ ≤ ∑ k : Fin (n + 1), MeasureTheory.volume (A k ∪ B k) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ k : Fin (n + 1), (MeasureTheory.volume (A k) + MeasureTheory.volume (B k)) :=
        Finset.sum_le_sum fun k _ ↦ measure_union_le (A k) (B k)
    _ ≤ ∑ _k : Fin (n + 1), 2 * M := Finset.sum_le_sum fun k _ ↦ h_each k
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * (2 * M) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hausdorffMeasure_frontier_ne_top hΩ_conv hΩ_open hΩ_bdd))))) h_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hh,
    ENNReal.toReal_ofReal (le_trans zero_le_one (le_max_left _ _))] at hto
  exact hto.trans_eq (by push_cast; ring)

end ProjectionAndBoundary

/-! ### Integral Alexandrov Taylor Estimate on Bounded Convex Open Sets -/

section MainTheorems

private lemma integrableOn_add_of_bounded_lipschitzOn {d : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hmS : MeasurableSet S) (v : EuclideanSpace ℝ (Fin d)) (hS_map : ∀ x ∈ S, x + v ∈ Ω)
    {L : ℝ} (hL : 0 ≤ L) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |g x - g y| ≤ L * ‖x - y‖) :
    IntegrableOn (fun x ↦ g (x + v)) S := by
  let T := (fun x ↦ x + v) '' S
  have hT_pre : (fun y ↦ y - v) ⁻¹' S = T := by
    ext y; exact ⟨fun hy ↦ ⟨y - v, hy, sub_add_cancel y v⟩,
      fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx⟩
  have hT_int := integrableOn_of_bounded_lipschitzOn_subset hΩ_bdd
    (by rintro y ⟨x, hx, rfl⟩; exact hS_map x hx)
    (hT_pre ▸ hmS.preimage (measurable_id.sub measurable_const)) hL hg_lip
  have hpre_eq : (MeasurableEquiv.addRight v) ⁻¹' T = S := by
    ext x; change (x + v ∈ T) ↔ x ∈ S
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ add_right_cancel hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩
  exact hpre_eq ▸ ((measurePreserving_add_right MeasureTheory.volume v).integrableOn_comp_preimage
    (MeasurableEquiv.addRight v).measurableEmbedding).2 hT_int

private lemma setIntegral_sub_right_eq' {d : ℕ} (S T : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S) (hT : MeasurableSet T) (w : EuclideanSpace ℝ (Fin d))
    (hST : ∀ y, y ∈ T ↔ y + (-w) ∈ S) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in S, φ x) = ∫ y in T, φ (y - w) := by
  rw [← integral_indicator hS, ← integral_indicator hT,
    ← integral_add_right_eq_self (S.indicator φ) (-w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ T
  · simp [hy, (hST y).1 hy, sub_eq_add_neg]
  · simp [hy, show y + (-w) ∉ S from fun h' ↦ hy ((hST y).2 h')]

private lemma integral_finset_sum_on {d : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (EuclideanSpace ℝ (Fin d))} {F : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ i ∈ s, IntegrableOn (F i) S) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, F i x) S ∧
      (∫ x in S, ∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x in S, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrableOn_zero, by simp⟩
  | @insert a s ha ih =>
      have ih' := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
        ext x; simp [Finset.sum_insert ha]
      have ha_int := hF a (Finset.mem_insert_self a s)
      exact ⟨by rw [heq]; simpa only [Pi.add_def] using ha_int.add ih'.1,
        by simp_rw [heq, Finset.sum_insert ha]; rw [integral_add ha_int ih'.1, ih'.2]⟩

private lemma innerCore_measurable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (h : ℝ) :
    MeasurableSet {x ∈ Ω | ∀ k : Fin d,
      x + h • EuclideanSpace.single k 1 ∈ Ω ∧ x - h • EuclideanSpace.single k 1 ∈ Ω} := by
  rw [show {x ∈ Ω | ∀ k : Fin d,
      x + h • EuclideanSpace.single k 1 ∈ Ω ∧ x - h • EuclideanSpace.single k 1 ∈ Ω} =
      Ω ∩ ⋂ k : Fin d, ((fun x ↦ x + h • EuclideanSpace.single k 1) ⁻¹' Ω ∩
        (fun x ↦ x - h • EuclideanSpace.single k 1) ⁻¹' Ω) by ext x; simp]
  exact hΩ_open.measurableSet.inter (MeasurableSet.iInter fun _ ↦
    (hΩ_open.preimage (continuous_id.add continuous_const)).measurableSet.inter
      (hΩ_open.preimage (continuous_id.sub continuous_const)).measurableSet)

private lemma volume_bounded_ne_top {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) : MeasureTheory.volume Ω ≠ ⊤ := by
  by_cases hne : Ω.Nonempty
  · obtain ⟨x₀, _⟩ := hne; obtain ⟨_, hR⟩ := hΩ_bdd.subset_ball x₀
    exact ((measure_mono hR).trans_lt measure_ball_lt_top).ne
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact ENNReal.zero_ne_top

private lemma integral_innerCore_symm_second_diff_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {L' : ℝ} (hL' : 0 ≤ L')
    {h : ℝ} (hh : 0 ≤ h) (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : ‖w‖ ≤ h)
    (hw_mem : ∀ x ∈ {x ∈ Ω | ∀ k : Fin (n + 1),
      x + h • EuclideanSpace.single k 1 ∈ Ω ∧ x - h • EuclideanSpace.single k 1 ∈ Ω},
      x + w ∈ Ω ∧ x - w ∈ Ω)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |g x - g y| ≤ L' * ‖x - y‖) :
    (∫ x in {x ∈ Ω | ∀ k : Fin (n + 1),
        x + h • EuclideanSpace.single k 1 ∈ Ω ∧ x - h • EuclideanSpace.single k 1 ∈ Ω},
        g (x + w)) +
      (∫ x in {x ∈ Ω | ∀ k : Fin (n + 1),
        x + h • EuclideanSpace.single k 1 ∈ Ω ∧ x - h • EuclideanSpace.single k 1 ∈ Ω},
        g (x - w)) -
      2 * (∫ x in {x ∈ Ω | ∀ k : Fin (n + 1),
        x + h • EuclideanSpace.single k 1 ∈ Ω ∧ x - h • EuclideanSpace.single k 1 ∈ Ω}, g x) ≤
      4 * ((n : ℝ) + 1) * max 1 (volumeToHausdorffScale n) * L' * h ^ 2 *
        (μH[(n : ℝ)] (frontier Ω)).toReal := by
  let Ω' : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x ∈ Ω | ∀ k : Fin (n + 1),
    x + h • EuclideanSpace.single k 1 ∈ Ω ∧ x - h • EuclideanSpace.single k 1 ∈ Ω}
  have hm_Ω' : MeasurableSet Ω' := innerCore_measurable hΩ_open h
  let S₁ : Set (EuclideanSpace ℝ (Fin (n + 1))) := (fun x ↦ x + w) '' Ω'
  let S₃ : Set (EuclideanSpace ℝ (Fin (n + 1))) := (fun x ↦ x - w) '' Ω'
  have hS₁_pre : (fun y ↦ y - w) ⁻¹' Ω' = S₁ := by
    ext y; exact ⟨fun hy ↦ ⟨y - w, hy, sub_add_cancel y w⟩,
      fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx⟩
  have hS₃_pre : (fun y ↦ y + w) ⁻¹' Ω' = S₃ := by
    ext y; exact ⟨fun hy ↦ ⟨y + w, hy, add_sub_cancel_right y w⟩,
      fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa [sub_add_cancel] using hx⟩
  have hm_S₁ : MeasurableSet S₁ := hS₁_pre ▸ hm_Ω'.preimage (measurable_id.sub measurable_const)
  have hm_S₃ : MeasurableSet S₃ := hS₃_pre ▸ hm_Ω'.preimage (measurable_id.add measurable_const)
  have hS₁_sub : S₁ ⊆ Ω := by rintro y ⟨x, hx, rfl⟩; exact (hw_mem x hx).1
  have hS₂_sub : Ω' ⊆ Ω := fun _ hx ↦ hx.1
  have hS₃_sub : S₃ ⊆ Ω := by rintro y ⟨x, hx, rfl⟩; exact (hw_mem x hx).2
  have hS₁_int := integrableOn_of_bounded_lipschitzOn_subset hΩ_bdd hS₁_sub hm_S₁ hL' hg_lip
  have hS₂_int := integrableOn_of_bounded_lipschitzOn_subset hΩ_bdd hS₂_sub hm_Ω' hL' hg_lip
  have hS₃_int := integrableOn_of_bounded_lipschitzOn_subset hΩ_bdd hS₃_sub hm_S₃ hL' hg_lip
  have hsplit_pair : ∀ A C : Set (EuclideanSpace ℝ (Fin (n + 1))), MeasurableSet (A \ C) →
      IntegrableOn g A → (∫ y in A, g y) = (∫ y in A ∩ C, g y) + (∫ y in A \ C, g y) :=
    fun A C hmAC hA ↦ by
      rw [← setIntegral_union disjoint_inf_sdiff hmAC (hA.mono_set inter_subset_left)
        (hA.mono_set sdiff_subset), Set.inter_union_sdiff]
  have hm_d12 : MeasurableSet (S₁ \ Ω') := hm_S₁.diff hm_Ω'
  have hm_d21 : MeasurableSet (Ω' \ S₁) := hm_Ω'.diff hm_S₁
  have hyw_12 : ∀ y ∈ S₁ \ Ω', y - w ∈ Ω' := fun y hy ↦ by have hy1 := hy.1; rwa [← hS₁_pre] at hy1
  have hyw_21 : ∀ y ∈ Ω' \ S₁, y - w ∈ S₃ := fun y hy ↦ by
    have : y ∈ Ω' := hy.1; rw [← hS₃_pre]; simpa using this
  have hi12 : IntegrableOn (fun y ↦ g (y - w)) (S₁ \ Ω') := by
    simpa only [sub_eq_add_neg] using integrableOn_add_of_bounded_lipschitzOn hΩ_bdd hm_d12 (-w)
      (fun y hy ↦ by rw [← sub_eq_add_neg]; exact hS₂_sub (hyw_12 y hy)) hL' hg_lip
  have hi21 : IntegrableOn (fun y ↦ g (y - w)) (Ω' \ S₁) := by
    simpa only [sub_eq_add_neg] using integrableOn_add_of_bounded_lipschitzOn hΩ_bdd hm_d21 (-w)
      (fun y hy ↦ by rw [← sub_eq_add_neg]; exact hS₃_sub (hyw_21 y hy)) hL' hg_lip
  rw [show (∫ x in Ω', g (x + w)) + (∫ x in Ω', g (x - w)) - 2 * (∫ x in Ω', g x) =
      (∫ y in S₁ \ Ω', (g y - g (y - w))) + (∫ y in Ω' \ S₁, (g (y - w) - g y)) by
    have hshift_p : (∫ x in Ω', g (x + w)) = ∫ y in S₁, g y := by
      simpa only [sub_neg_eq_add] using (setIntegral_sub_right_eq' S₁ Ω' hm_S₁ hm_Ω' (-w)
        (fun x ↦ by simp [S₁, ← hS₁_pre, add_sub_cancel_right]) g).symm
    have hshift_m : (∫ x in Ω', g (x - w)) = ∫ y in S₃, g y :=
      (setIntegral_sub_right_eq' S₃ Ω' hm_S₃ hm_Ω' w (fun x ↦ by simp [S₃, ← hS₃_pre]) g).symm
    have htrans_23 : (∫ y in Ω' \ S₃, g y) = ∫ y in S₁ \ Ω', g (y - w) :=
      setIntegral_sub_right_eq' (Ω' \ S₃) (S₁ \ Ω') (hm_Ω'.diff hm_S₃) hm_d12 w
        (fun y ↦ by simp [S₁, ← hS₁_pre, ← hS₃_pre, sub_eq_add_neg]) g
    have htrans_32 : (∫ y in S₃ \ Ω', g y) = ∫ y in Ω' \ S₁, g (y - w) :=
      setIntegral_sub_right_eq' (S₃ \ Ω') (Ω' \ S₁) (hm_S₃.diff hm_Ω') hm_d21 w
        (fun y ↦ by simp [S₁, ← hS₁_pre, ← hS₃_pre, sub_eq_add_neg]) g
    rw [integral_sub (hS₁_int.mono_set sdiff_subset) hi12,
      integral_sub hi21 (hS₂_int.mono_set sdiff_subset), ← htrans_23, ← htrans_32]
    linarith [hshift_p, hshift_m, hsplit_pair S₁ Ω' hm_d12 hS₁_int,
      show (∫ y in Ω', g y) = (∫ y in S₁ ∩ Ω', g y) + (∫ y in Ω' \ S₁, g y) by
        rw [Set.inter_comm S₁ Ω']; exact hsplit_pair Ω' S₁ hm_d21 hS₂_int,
      hsplit_pair S₃ Ω' (hm_S₃.diff hm_Ω') hS₃_int,
      show (∫ y in Ω', g y) = (∫ y in S₃ ∩ Ω', g y) + (∫ y in Ω' \ S₃, g y) by
        rw [Set.inter_comm S₃ Ω']; exact hsplit_pair Ω' S₃ (hm_Ω'.diff hm_S₃) hS₂_int]]
  have hΩ_ne_top : MeasureTheory.volume Ω ≠ ⊤ := volume_bounded_ne_top hΩ_bdd
  have hvol_12 : MeasureTheory.volume.real (S₁ \ Ω') ≤ MeasureTheory.volume.real (Ω \ Ω') :=
    measureReal_mono (Set.sdiff_subset_sdiff_left hS₁_sub)
      (ne_top_of_le_ne_top hΩ_ne_top (measure_mono sdiff_subset))
  have hvol_21 : MeasureTheory.volume.real (Ω' \ S₁) ≤ MeasureTheory.volume.real (Ω \ Ω') := by
    have hvol_S1_eq : MeasureTheory.volume S₁ = MeasureTheory.volume Ω' := hS₁_pre ▸
      (measurePreserving_sub_right MeasureTheory.volume w).measure_preimage hm_Ω'.nullMeasurableSet
    have hvol_eq : MeasureTheory.volume.real (Ω \ S₁) = MeasureTheory.volume.real (Ω \ Ω') := by
      rw [Measure.real, Measure.real, measure_sdiff hS₁_sub hm_S₁.nullMeasurableSet
          (ne_top_of_le_ne_top hΩ_ne_top (measure_mono hS₁_sub)), measure_sdiff hS₂_sub
          hm_Ω'.nullMeasurableSet (ne_top_of_le_ne_top hΩ_ne_top (measure_mono hS₂_sub)),
        ENNReal.toReal_sub_of_le (measure_mono hS₁_sub) hΩ_ne_top,
        ENNReal.toReal_sub_of_le (measure_mono hS₂_sub) hΩ_ne_top, hvol_S1_eq]
    exact (measureReal_mono (Set.sdiff_subset_sdiff_left hS₂_sub)
      (ne_top_of_le_ne_top hΩ_ne_top (measure_mono sdiff_subset))).trans_eq hvol_eq
  have hbound_int : ∀ T φ, MeasurableSet T → T ⊆ Ω → IntegrableOn φ T →
      (∀ y ∈ T, φ y ≤ L' * h) → MeasureTheory.volume.real T ≤ MeasureTheory.volume.real (Ω \ Ω') →
      (∫ y in T, φ y) ≤ L' * h * MeasureTheory.volume.real (Ω \ Ω') :=
    fun T φ hmT hTΩ hφ_int hφ_le hvolT ↦ calc
      (∫ y in T, φ y) ≤ ∫ _ in T, (L' * h) := setIntegral_mono_on hφ_int
        (integrableOn_const (ne_top_of_le_ne_top hΩ_ne_top (measure_mono hTΩ))) hmT hφ_le
      _ = L' * h * MeasureTheory.volume.real T := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ L' * h * MeasureTheory.volume.real (Ω \ Ω') :=
          mul_le_mul_of_nonneg_left hvolT (mul_nonneg hL' hh)
  have hterm1 := hbound_int (S₁ \ Ω') (fun y ↦ g y - g (y - w)) hm_d12
    (sdiff_subset.trans hS₁_sub) ((hS₁_int.mono_set sdiff_subset).sub hi12) (fun y hy ↦ by
      have hlip := hg_lip y (hS₁_sub hy.1) (y - w) (hS₂_sub (hyw_12 y hy))
      rw [show y - (y - w) = w by abel] at hlip
      exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hw hL'))) hvol_12
  have hterm2 := hbound_int (Ω' \ S₁) (fun y ↦ g (y - w) - g y) hm_d21
    (sdiff_subset.trans hS₂_sub) (hi21.sub (hS₂_int.mono_set sdiff_subset)) (fun y hy ↦ by
      have hlip := hg_lip (y - w) (hS₃_sub (hyw_21 y hy)) y (hS₂_sub hy.1)
      rw [show y - w - y = -w by abel, norm_neg] at hlip
      exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hw hL'))) hvol_21
  calc (∫ y in S₁ \ Ω', (g y - g (y - w))) + (∫ y in Ω' \ S₁, (g (y - w) - g y))
      ≤ 2 * L' * h * MeasureTheory.volume.real (Ω \ Ω') := by linarith
    _ ≤ 2 * L' * h * (2 * ((n : ℝ) + 1) * max 1 (volumeToHausdorffScale n) * h *
          (μH[(n : ℝ)] (frontier Ω)).toReal) :=
        mul_le_mul_of_nonneg_left (volume_real_sdiff_innerCore_le hΩ_conv hΩ_open hΩ_bdd hh)
          (by positivity)
    _ = 4 * ((n : ℝ) + 1) * max 1 (volumeToHausdorffScale n) * L' * h ^ 2 *
          (μH[(n : ℝ)] (frontier Ω)).toReal := by ring

/-- **Integral Alexandrov second-order Taylor estimate on bounded convex open sets**
(Lemma 3.6 of Nenna–Pegon, after Carlier–Pegon–Tamanini): for a `lam`-concave (`0 ≤ lam`)
`L`-Lipschitz function `f` on a bounded convex open set `Ω ⊆ EuclideanSpace ℝ (Fin d)` and any
`0 < r`, the `L¹(Ω)` norm of `x ↦ ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫)|`
is bounded by
`alexandrovConvexConst d * r ^ 2 * (μH[(d : ℝ) - 1] (frontier Ω)).toReal * (L + lam * diam Ω)`. -/
theorem integral_alexandrov_taylor_convex_open {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {r lam L : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_conc : IsLambdaConcaveOn lam Ω f)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖) :
    (∫ x in Ω,
      ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤
      alexandrovConvexConst d * r ^ 2 *
        (μH[(d : ℝ) - 1] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) := by
  have hC_nonneg : 0 ≤ alexandrovConvexConst d := alexandrovConvexConst_nonneg d
  have hdiam_nonneg : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
  cases d with
  | zero =>
      have hzero : (fun x : EuclideanSpace ℝ (Fin 0) ↦
          ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) = 0 := by
        ext x
        exact le_antisymm (ciSup_mem_le' le_rfl fun y _ ↦ by rw [Subsingleton.elim y x]; simp)
          (ciSup_mem_nonneg' fun _ _ ↦ abs_nonneg _)
      rw [hzero, show (∫ x in Ω, (0 : EuclideanSpace ℝ (Fin 0) → ℝ) x) = 0 from integral_zero _ _]
      positivity
  | succ n =>
      by_cases hΩ_emp : Ω = ∅
      · rw [hΩ_emp, setIntegral_empty]; positivity
      · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hΩ_emp
        have hd : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        have hd_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.2 hd
        rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by simp]
        let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
          fun x ↦ ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|
        have hΦ_int := integrableOn_taylor_sup_convex hΩ_open hΩ_bdd hr hL hf_lip
        have hae_diff := ae_differentiableAt_of_lipschitzOn_open hΩ_open hL hf_lip
        have hΩ_ne_top : MeasureTheory.volume Ω ≠ ⊤ := volume_bounded_ne_top hΩ_bdd
        set h := (((n + 1 : ℕ) : ℝ) + 1) * r; have hh_pos : 0 < h := by positivity
        let Ω' : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x ∈ Ω | ∀ k : Fin (n + 1),
          x + h • EuclideanSpace.single k 1 ∈ Ω ∧ x - h • EuclideanSpace.single k 1 ∈ Ω}
        have hΩ'_sub : Ω' ⊆ Ω := fun _ hx ↦ hx.1
        have hm_Ω' : MeasurableSet Ω' := innerCore_measurable hΩ_open h
        have hm_ann : MeasurableSet (Ω \ Ω') := hΩ_open.measurableSet.diff hm_Ω'
        have hH_nonneg : 0 ≤ (μH[(n : ℝ)] (frontier Ω)).toReal := ENNReal.toReal_nonneg
        have hM_nonneg : 0 ≤ max 1 (volumeToHausdorffScale n) :=
          le_trans zero_le_one (le_max_left _ _)
        have hL_le : L ≤ L + lam * Metric.diam Ω := by linarith [mul_nonneg hlam hdiam_nonneg]
        have hann_int : (∫ x in Ω \ Ω', Φ x) ≤ max 1 (volumeToHausdorffScale n) *
            (4 * (((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ)) * r ^ 2 *
            (μH[(n : ℝ)] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) := by
          have hle_ann : ∀ᵐ x ∂MeasureTheory.volume.restrict (Ω \ Ω'), Φ x ≤ 2 * L * r := by
            filter_upwards [ae_restrict_mem hm_ann, ae_restrict_of_ae hae_diff] with x hx hdiff
            exact lipschitz_taylor_abs_le_open hΩ_open hL hr hf_lip hx.1 (hdiff hx.1)
          calc (∫ x in Ω \ Ω', Φ x) ≤ 2 * L * r * MeasureTheory.volume.real (Ω \ Ω') :=
                (integral_mono_ae (hΦ_int.mono_set sdiff_subset)
                  (integrableOn_const (ne_top_of_le_ne_top hΩ_ne_top (measure_mono sdiff_subset)))
                  hle_ann).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
            _ ≤ 2 * L * r * (2 * ((n : ℝ) + 1) * max 1 (volumeToHausdorffScale n) * h *
                  (μH[(n : ℝ)] (frontier Ω)).toReal) :=
                mul_le_mul_of_nonneg_left
                  (volume_real_sdiff_innerCore_le hΩ_conv hΩ_open hΩ_bdd hh_pos.le) (by positivity)
            _ = max 1 (volumeToHausdorffScale n) * (4 * (((n + 1 : ℕ) : ℝ) + 1) *
                  ((n + 1 : ℕ) : ℝ)) * r ^ 2 * (μH[(n : ℝ)] (frontier Ω)).toReal * L := by
                dsimp [h]; push_cast; ring
            _ ≤ _ := by gcongr
        let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ (lam / 2) * ‖z - x₀‖ ^ 2 - f z
        set L' := L + lam * Metric.diam Ω; have hL'_nonneg : 0 ≤ L' := by positivity
        have hg_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |g x - g y| ≤ L' * ‖x - y‖ := fun x hx y hy ↦ by
          have hxR : ‖x - x₀‖ ≤ Metric.diam Ω :=
            (dist_eq_norm x x₀).symm ▸ Metric.dist_le_diam_of_mem hΩ_bdd hx hx₀
          have hyR : ‖y - x₀‖ ≤ Metric.diam Ω :=
            (dist_eq_norm y x₀).symm ▸ Metric.dist_le_diam_of_mem hΩ_bdd hy hx₀
          have hsq : |‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2| ≤ 2 * Metric.diam Ω * ‖x - y‖ := by
            rw [show ‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2 = (‖x - x₀‖ + ‖y - x₀‖) * (‖x - x₀‖ - ‖y - x₀‖)
              by ring, abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul (by linarith) (by
              simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - x₀) (y - x₀))
              (abs_nonneg _) (by positivity)
          rw [show g x - g y = (lam / 2) * (‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2) + (f y - f x) by
            dsimp [g]; ring]
          calc |(lam / 2) * (‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2) + (f y - f x)|
              ≤ |(lam / 2) * (‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2)| + |f y - f x| := abs_add_le _ _
            _ = (lam / 2) * |‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2| + |f y - f x| := by
                rw [abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ (lam / 2) * (2 * Metric.diam Ω * ‖x - y‖) + L * ‖y - x‖ :=
                add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) (hf_lip y hy x hx)
            _ = L' * ‖x - y‖ := by rw [norm_sub_rev y x]; dsimp [L']; ring
        let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ EuclideanSpace.single k 1
        let Δ : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
          fun k x ↦ g (x + h • e k) + g (x - h • e k) - 2 * g x
        have hg_int_Ω' :=
          integrableOn_of_bounded_lipschitzOn_subset hΩ_bdd hΩ'_sub hm_Ω' hL'_nonneg hg_lip
        have hg_shift_int : ∀ (k : Fin (n + 1)) (s : ℝ), |s| ≤ 1 →
            IntegrableOn (fun x ↦ g (x + s • (h • e k))) Ω' := fun k s hs ↦
          integrableOn_add_of_bounded_lipschitzOn hΩ_bdd hm_Ω' (s • (h • e k))
            (fun x hx ↦ innerCore_smul_mem hΩ_conv hs k (hx.2 k).1 (hx.2 k).2) hL'_nonneg hg_lip
        have hg_p : ∀ k : Fin (n + 1), IntegrableOn (fun x ↦ g (x + h • e k)) Ω' := fun k ↦ by
          simpa only [one_smul] using hg_shift_int k 1 (by norm_num)
        have hg_m : ∀ k : Fin (n + 1), IntegrableOn (fun x ↦ g (x - h • e k)) Ω' := fun k ↦ by
          simpa only [neg_one_smul, ← sub_eq_add_neg] using hg_shift_int k (-1) (by norm_num)
        have hΔ_int : ∀ k : Fin (n + 1), IntegrableOn (Δ k) Ω' := fun k ↦
          ((hg_p k).add (hg_m k)).sub (hg_int_Ω'.const_mul 2)
        have hΔ_bound : ∀ k : Fin (n + 1), (∫ x in Ω', Δ k x) ≤
            4 * ((n : ℝ) + 1) * max 1 (volumeToHausdorffScale n) * L' * h ^ 2 *
              (μH[(n : ℝ)] (frontier Ω)).toReal := fun k ↦ by
          have h1 : (∫ x in Ω', Δ k x) =
              (∫ x in Ω', (g (x + h • e k) + g (x - h • e k))) - (∫ x in Ω', (2 * g x)) :=
            integral_sub ((hg_p k).add (hg_m k)) (hg_int_Ω'.const_mul 2)
          rw [h1, integral_add (hg_p k) (hg_m k), integral_const_mul]
          exact integral_innerCore_symm_second_diff_le hΩ_conv hΩ_open hΩ_bdd hL'_nonneg hh_pos.le
            (h • e k) (by simp [e, norm_smul, PiLp.norm_single, Real.norm_of_nonneg hh_pos.le])
            (fun x hx ↦ hx.2 k) hg_lip
        have hint_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict Ω',
            Φ x ≤ (lam / 2) * r ^ 2 + (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), Δ k x := by
          filter_upwards [ae_restrict_mem hm_Ω', ae_restrict_of_ae hae_diff] with x hx hdiff
          exact lambdaConcave_taylor_abs_innerCore_bound hd hΩ_conv hr hlam hf_conc hx.1 hx.2
            (hdiff hx.1)
        have hsum_pair := integral_finset_sum_on Finset.univ fun k _ ↦ hΔ_int k
        have hsum_int : IntegrableOn
            (fun x ↦ (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), Δ k x) Ω' :=
          hsum_pair.1.const_mul (1 / ((n + 1 : ℕ) : ℝ))
        have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (lam / 2) * r ^ 2) Ω' :=
          integrableOn_const (ne_top_of_le_ne_top hΩ_ne_top (measure_mono hΩ'_sub))
        have hrhs_int : Integrable (fun x ↦
            (lam / 2) * r ^ 2 + (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), Δ k x)
            (MeasureTheory.volume.restrict Ω') := hconst_int.add hsum_int
        have hcore_vol : (lam / 2) * r ^ 2 * MeasureTheory.volume.real Ω' ≤
            max 1 (volumeToHausdorffScale n) * (1 / 2) * r ^ 2 *
              (μH[(n : ℝ)] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) := by
          have hlam_diam_le : lam * Metric.diam Ω ≤ L + lam * Metric.diam Ω := by linarith
          calc (lam / 2) * r ^ 2 * MeasureTheory.volume.real Ω'
              ≤ (lam / 2) * r ^ 2 * (max 1 (volumeToHausdorffScale n) * Metric.diam Ω *
                  (μH[(n : ℝ)] (frontier Ω)).toReal) :=
                mul_le_mul_of_nonneg_left ((measureReal_mono hΩ'_sub hΩ_ne_top).trans
                  (volume_real_domain_le_const_mul_frontier hΩ_conv hΩ_open hΩ_bdd)) (by positivity)
            _ = max 1 (volumeToHausdorffScale n) * (1 / 2) * r ^ 2 *
                  (μH[(n : ℝ)] (frontier Ω)).toReal * (lam * Metric.diam Ω) := by ring
            _ ≤ _ := by gcongr
        have hcore_int : (∫ x in Ω', Φ x) ≤ max 1 (volumeToHausdorffScale n) *
            (1 / 2 + 4 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) * r ^ 2 *
            (μH[(n : ℝ)] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) := calc
          (∫ x in Ω', Φ x) ≤ ∫ x in Ω', ((lam / 2) * r ^ 2 +
              (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), Δ k x) :=
            integral_mono_ae (hΦ_int.mono_set hΩ'_sub) hrhs_int hint_ae
          _ = (∫ _ in Ω', ((lam / 2) * r ^ 2)) +
              (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), (∫ x in Ω', Δ k x) := by
            rw [integral_add hconst_int hsum_int,
              integral_const_mul (1 / ((n + 1 : ℕ) : ℝ)), hsum_pair.2]
          _ ≤ (lam / 2) * r ^ 2 * MeasureTheory.volume.real Ω' +
              (1 / ((n + 1 : ℕ) : ℝ)) * ∑ _k : Fin (n + 1),
                (4 * ((n : ℝ) + 1) * max 1 (volumeToHausdorffScale n) * L' * h ^ 2 *
                  (μH[(n : ℝ)] (frontier Ω)).toReal) :=
            add_le_add (by rw [setIntegral_const, smul_eq_mul, mul_comm])
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hΔ_bound k) (by positivity))
          _ ≤ max 1 (volumeToHausdorffScale n) * (1 / 2) * r ^ 2 *
              (μH[(n : ℝ)] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) +
              max 1 (volumeToHausdorffScale n) *
                (4 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) * r ^ 2 *
                (μH[(n : ℝ)] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) := by
            refine add_le_add hcore_vol (le_of_eq ?_)
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            dsimp [h, L']; push_cast; field_simp [hd_pos.ne']
          _ = _ := by ring
        have hC_ge : max 1 (volumeToHausdorffScale n) *
              ((1 / 2 + 4 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) +
                4 * (((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ)) ≤
            alexandrovConvexConst (n + 1) := by
          dsimp [alexandrovConvexConst]; refine mul_le_mul_of_nonneg_left ?_ hM_nonneg
          set a : ℝ := ((n + 1 : ℕ) : ℝ); have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast hd
          have hmul : 1 ≤ 2 * (a + 1) * (1 / 2 + a) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * a * (a + 1) by positivity)]
        calc (∫ x in Ω, Φ x) = (∫ x in Ω', Φ x) + (∫ x in Ω \ Ω', Φ x) := by
              rw [← setIntegral_union disjoint_sdiff_self_right hm_ann
                (hΦ_int.mono_set hΩ'_sub) (hΦ_int.mono_set sdiff_subset),
                union_sdiff_cancel hΩ'_sub]
          _ ≤ _ := add_le_add hcore_int hann_int
          _ = max 1 (volumeToHausdorffScale n) *
                ((1 / 2 + 4 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) +
                  4 * (((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ)) *
                r ^ 2 * (μH[(n : ℝ)] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) := by ring
          _ ≤ _ := by gcongr

/-- Corollary of `integral_alexandrov_taylor_convex_open` written with `μH[((d - 1 : ℕ) : ℝ)]`. -/
theorem integral_alexandrov_taylor_convex_open_nat {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {r lam L : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_conc : IsLambdaConcaveOn lam Ω f)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖) :
    (∫ x in Ω, ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤
      alexandrovConvexConst d * r ^ 2 *
        (μH[((d - 1 : ℕ) : ℝ)] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) := by
  have hbase :=
    integral_alexandrov_taylor_convex_open hΩ_conv hΩ_open hΩ_bdd hr hlam hL hf_conc hf_lip
  cases d with
  | zero => simpa [alexandrovConvexConst] using hbase
  | succ n => simpa using hbase

/-- Corollary of `integral_alexandrov_taylor_convex_open` formulated with Euclidean Hausdorff
measure `μHE[d - 1]`. -/
theorem integral_alexandrov_taylor_convex_open_eHausdorff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {r lam L : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_conc : IsLambdaConcaveOn lam Ω f)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖) :
    (∫ x in Ω, ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤
      (alexandrovConvexConst d * (1 + 1 / (MeasureTheory.Measure.addHaarScalarFactor
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) μH[(d - 1 : ℕ)] : ℝ))) *
        r ^ 2 * (μHE[d - 1] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) := by
  have hbase := integral_alexandrov_taylor_convex_open_nat hΩ_conv hΩ_open hΩ_bdd hr hlam hL
    hf_conc hf_lip
  have hC := alexandrovConvexConst_nonneg d
  have hscale_pos : 0 < volumeToHausdorffScale (d - 1) := NNReal.coe_pos.2 (pos_iff_ne_zero.2
    (MeasureTheory.Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero (d - 1)))
  have h_eq : (μHE[d - 1] (frontier Ω)).toReal =
      volumeToHausdorffScale (d - 1) * (μH[((d - 1 : ℕ) : ℝ)] (frontier Ω)).toReal := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def (d - 1)]
    change (((MeasureTheory.Measure.addHaarScalarFactor
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) μH[(d - 1 : ℕ)] :
          ℝ≥0) : ℝ≥0∞) * μH[((d - 1 : ℕ) : ℝ)] (frontier Ω)).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl
  rw [h_eq]
  change _ ≤ (alexandrovConvexConst d * (1 + 1 / volumeToHausdorffScale (d - 1))) * r ^ 2 *
      (volumeToHausdorffScale (d - 1) * (μH[((d - 1 : ℕ) : ℝ)] (frontier Ω)).toReal) *
      (L + lam * Metric.diam Ω)
  have h1 : (μH[((d - 1 : ℕ) : ℝ)] (frontier Ω)).toReal ≥ 0 := ENNReal.toReal_nonneg
  have h2 : alexandrovConvexConst d ≤ alexandrovConvexConst d *
      (1 + 1 / volumeToHausdorffScale (d - 1)) * volumeToHausdorffScale (d - 1) := by
    rw [mul_assoc, show (1 + 1 / volumeToHausdorffScale (d - 1)) * volumeToHausdorffScale (d - 1) =
        volumeToHausdorffScale (d - 1) + 1 by field_simp [hscale_pos.ne']]
    exact le_mul_of_one_le_right hC (by linarith)
  calc (∫ x in Ω, ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|)
      ≤ alexandrovConvexConst d * r ^ 2 *
          (μH[((d - 1 : ℕ) : ℝ)] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) := hbase
    _ ≤ (alexandrovConvexConst d * (1 + 1 / volumeToHausdorffScale (d - 1)) *
          volumeToHausdorffScale (d - 1)) * r ^ 2 *
          (μH[((d - 1 : ℕ) : ℝ)] (frontier Ω)).toReal * (L + lam * Metric.diam Ω) := by gcongr
    _ = _ := by ring

/-- Corollary of `integral_alexandrov_taylor_convex_open_nat` formulated with `LipschitzOnWith`. -/
theorem integral_alexandrov_taylor_convex_open_of_lipschitzOnWith {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {r lam : ℝ} {L : NNReal} (hr : 0 < r) (hlam : 0 ≤ lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_conc : IsLambdaConcaveOn lam Ω f)
    (hf_lip : LipschitzOnWith L f Ω) :
    (∫ x in Ω, ⨆ y ∈ Metric.ball x r ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) ≤
      alexandrovConvexConst d * r ^ 2 *
        (μH[((d - 1 : ℕ) : ℝ)] (frontier Ω)).toReal * ((L : ℝ) + lam * Metric.diam Ω) := by
  refine integral_alexandrov_taylor_convex_open_nat hΩ_conv hΩ_open hΩ_bdd hr hlam L.coe_nonneg
    hf_conc fun x hx y hy ↦ ?_
  have h := hf_lip.dist_le_mul x hx y hy; rwa [Real.dist_eq, dist_eq_norm] at h

end MainTheorems

/-! ### Unbounded Counterexample -/

section Counterexample

private lemma hasDerivAt_sqrtOneAddSq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + u ^ 2)) (t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have h2 := (by simpa using (hasDerivAt_pow 2 t).const_add 1 :
    HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t).sqrt hpos.ne'
  rwa [show (2 * t) / (2 * Real.sqrt (1 + t ^ 2)) = t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ)) by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hpos.le]; field_simp] at h2

private lemma hasDerivAt_sqrtOneAddSqDeriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u * (1 + u ^ 2) ^ (-(1 / 2 : ℝ))) ((1 + t ^ 2) ^ (-(3 / 2 : ℝ))) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hpow := (by simpa using (hasDerivAt_pow 2 t).const_add 1 :
    HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
  have hval : 1 * (1 + t ^ 2) ^ (-(1 / 2 : ℝ)) +
      t * ((2 * t) * (-(1 / 2 : ℝ)) * (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - 1)) =
      (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) := by
    have hsplit : (1 + t ^ 2) ^ (-(1 / 2 : ℝ)) = (1 + t ^ 2) * (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [show -(1 / 2 : ℝ) = 1 + -(3 / 2 : ℝ) by norm_num, Real.rpow_add hpos, Real.rpow_one]
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, hsplit]; ring
  exact hval ▸ (hasDerivAt_id t).mul hpow

/-- Counterexample showing that boundedness of `Ω` cannot be omitted in Lemma 3.6
(`integral_alexandrov_taylor_convex_open`): for `d = 1`, `Ω = Set.univ`, `lam = 0`, `L = 1`,
`r = 1`, and `f x = -Real.sqrt (1 + ‖x‖ ^ 2)`, the function `f` is `0`-concave (`ConcaveOn`)
and `1`-Lipschitz on `Ω`, `frontier Ω = ∅` has `μH[0] (frontier Ω) = 0`, the Taylor remainder
supremum `Φ` is integrable on `Ω`, and `0 < ∫ x in Ω, Φ x` (so the RHS of Lemma 3.6 is `0` while
the LHS is strictly positive). -/
theorem counterexample_unbounded_alexandrov :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -Real.sqrt (1 + ‖x‖ ^ 2)
    let Φ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ ⨆ y ∈ Metric.ball x 1 ∩ Ω, |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|
    Convex ℝ Ω ∧ IsOpen Ω ∧ IsLambdaConcaveOn 0 Ω f ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ 1 * ‖x - y‖) ∧
      μH[(1 : ℝ) - 1] (frontier Ω) = 0 ∧ IntegrableOn Φ Ω ∧ 0 < ∫ x in Ω, Φ x := by
  intro Ω f Φ
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
  let φ' : ℝ → ℝ := fun t ↦ t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))
  let φ'' : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (-(3 / 2 : ℝ))
  have hφ_deriv_eq : deriv φ = φ' := funext fun t ↦ (hasDerivAt_sqrtOneAddSq t).deriv
  have hφ_conv : ConvexOn ℝ Set.univ φ :=
    convexOn_univ_of_deriv2_nonneg (fun t ↦ (hasDerivAt_sqrtOneAddSq t).differentiableAt)
      (by rw [hφ_deriv_eq]; exact fun t ↦ (hasDerivAt_sqrtOneAddSqDeriv t).differentiableAt)
      fun t ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_one, hφ_deriv_eq,
          (hasDerivAt_sqrtOneAddSqDeriv t).deriv]; positivity
  have hf_eq : ∀ x : EuclideanSpace ℝ (Fin 1), f x = -φ (x 0) := fun x ↦ by
    have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    dsimp [f, φ]; rw [hnorm_sq]
  have hf_conc : IsLambdaConcaveOn 0 Ω f := by
    rw [isLambdaConcaveOn_iff_convexOn, show (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (0 / 2) * ‖y‖ ^ 2 - f y) = fun y ↦ φ (y 0) by ext y; simp [hf_eq]]
    let lin : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ y 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (hφ_conv.comp_linearMap lin).subset (fun _ _ ↦ trivial) convex_univ
  have hφ'_abs : ∀ u : ℝ, |φ' u| ≤ 1 := fun u ↦ by
    have hpos : 0 ≤ 1 + u ^ 2 := by positivity
    dsimp [φ']; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos _),
      Real.rpow_neg hpos, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_nonneg _)
  have hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ 1 * ‖x - y‖ := fun x _ y _ ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hasDerivAt_sqrtOneAddSq u).differentiableAt)
      (fun u _ ↦ by rw [Real.norm_eq_abs, (hasDerivAt_sqrtOneAddSq u).deriv]; exact hφ'_abs u)
      convex_univ (mem_univ (y 0)) (mem_univ (x 0))
    rw [hf_eq x, hf_eq y, abs_sub_comm (-φ (x 0)) (-φ (y 0)), neg_sub_neg]
    exact (by simpa [Real.norm_eq_abs, abs_sub_comm] using hmv : |φ (x 0) - φ (y 0)| ≤
      1 * |(x - y) 0|).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 0) zero_le_one)
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient f x = (-φ' (x 0)) • EuclideanSpace.single 0 1 := fun x ↦ by
    have hfd : HasFDerivAt f ((-(φ' (x 0))) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x := by
      rw [show f = fun z : EuclideanSpace ℝ (Fin 1) ↦ -φ (z 0) from funext hf_eq]
      have hcomp := (hasDerivAt_sqrtOneAddSq (x 0)).neg.comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
      convert hcomp using 1; ext v; simp [φ]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
    rw [toDual_gradient, hfd.fderiv]; ext v
    simp [EuclideanSpace.proj, PiLp.inner_apply, EuclideanSpace.single]
  have hf_taylor_id : ∀ x y : EuclideanSpace ℝ (Fin 1),
      |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| = |φ (y 0) - (φ (x 0) + φ' (x 0) * (y 0 - x 0))| :=
    fun x y ↦ by
      rw [hf_eq y, hf_eq x, hf_grad x, inner_smul_left,
        show ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), y - x⟫_ℝ = y 0 - x 0 by
          simp [PiLp.inner_apply, EuclideanSpace.single], RCLike.conj_to_real,
        show -φ (y 0) - (-φ (x 0) + -φ' (x 0) * (y 0 - x 0)) =
          -(φ (y 0) - (φ (x 0) + φ' (x 0) * (y 0 - x 0))) by ring, abs_neg]
  have hΦ_ball_le2 : ∀ x y : EuclideanSpace ℝ (Fin 1), y ∈ Metric.ball x 1 ∩ Ω →
      |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| ≤ 2 := fun x y hy ↦ by
    have hyx : ‖y - x‖ ≤ 1 := by
      rw [mem_inter_iff, Metric.mem_ball, dist_eq_norm] at hy; exact hy.1.le
    have hgn : ‖gradient f x‖ ≤ 1 := by
      rw [hf_grad x, norm_smul, Real.norm_eq_abs, abs_neg,
        show ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 by
          simp [PiLp.norm_single], mul_one]
      exact hφ'_abs (x 0)
    calc |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|
        ≤ |f y - f x| + |⟪gradient f x, y - x⟫_ℝ| := by
          rw [show f y - (f x + ⟪gradient f x, y - x⟫_ℝ) =
              (f y - f x) - ⟪gradient f x, y - x⟫_ℝ by ring]; exact abs_sub _ _
      _ ≤ 1 * ‖y - x‖ + ‖gradient f x‖ * ‖y - x‖ :=
          add_le_add (hf_lip y trivial x trivial) (abs_real_inner_le_norm _ _)
      _ ≤ 2 := by nlinarith [hgn, norm_nonneg (y - x)]
  have hΦ_bound : ∀ x : EuclideanSpace ℝ (Fin 1),
      Φ x ≤ (if ‖x‖ ≤ 2 then 2 else 8 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2)) := fun x ↦ by
    split_ifs with hx2
    · exact ciSup_mem_le' (by positivity) fun y hy ↦ hΦ_ball_le2 x y hy
    · push Not at hx2
      have hx_norm_eq : ‖x‖ = |x 0| := by
        rw [PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      refine ciSup_mem_le' (by positivity) fun y hy ↦ ?_
      rw [hf_taylor_id x y, hx_norm_eq]
      have hyx : |y 0 - x 0| ≤ 1 := (PiLp.norm_apply_le (y - x) 0).trans (by
        rw [mem_inter_iff, Metric.mem_ball, dist_eq_norm] at hy; exact hy.1.le)
      set M : ℝ := 8 * (1 + |x 0| ^ 2) ^ (-(3 : ℝ) / 2)
      have hmid : ∀ t ∈ uIcc (x 0) (y 0), φ'' t ≤ M := fun t ht ↦ by
        have htx : |t - x 0| ≤ 1 := by
          rcases mem_uIcc.1 ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact abs_le.2 ⟨by linarith [abs_le.1 hyx], by linarith [abs_le.1 hyx]⟩
        have hhalf : |x 0| / 2 ≤ |t| := by
          have htri := abs_sub_abs_le_abs_sub (x 0) t; rw [abs_sub_comm] at htri; linarith
        have hsq_le : (1 + |x 0| ^ 2) / 4 ≤ 1 + t ^ 2 := by
          nlinarith [pow_le_pow_left₀ (by positivity) hhalf 2, sq_abs (x 0), sq_abs t]
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by norm_num)).trans_eq ?_
        rw [Real.div_rpow (by positivity) (by positivity), show (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 by
          rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num)]; norm_num, show -(3 / 2 : ℝ) = -(3 : ℝ) / 2 by norm_num]
        dsimp [M]; ring
      let ψ : ℝ → ℝ := fun t ↦ φ t - φ' (x 0) * t
      have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (φ' t - φ' (x 0)) t := fun t ↦
        (hasDerivAt_sqrtOneAddSq t).sub (by simpa using (hasDerivAt_id t).const_mul (φ' (x 0)))
      have hψ_mv := Convex.norm_image_sub_le_of_norm_deriv_le (s := uIcc (x 0) (y 0))
        (fun u _ ↦ (hψ_deriv u).differentiableAt) (fun u hu ↦ by
          rw [Real.norm_eq_abs, (hψ_deriv u).deriv]
          have hu_abs : |u - x 0| ≤ 1 := by
            rcases mem_uIcc.1 hu with ⟨_, _⟩ | ⟨_, _⟩ <;>
              exact abs_le.2 ⟨by linarith [abs_le.1 hyx], by linarith [abs_le.1 hyx]⟩
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := uIcc (x 0) (y 0))
            (fun v _ ↦ (hasDerivAt_sqrtOneAddSqDeriv v).differentiableAt) (fun v hv ↦ by
              rw [Real.norm_eq_abs, (hasDerivAt_sqrtOneAddSqDeriv v).deriv,
                abs_of_pos (by positivity)]
              exact hmid v hv) (convex_uIcc _ _) left_mem_uIcc hu
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          exact hmv.trans (mul_le_of_le_one_right (by dsimp [M]; positivity) hu_abs))
        (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show ψ (y 0) - ψ (x 0) =
        φ (y 0) - (φ (x 0) + φ' (x 0) * (y 0 - x 0)) by dsimp [ψ]; ring] at hψ_mv
      exact hψ_mv.trans (mul_le_of_le_one_right (by dsimp [M]; positivity) hyx)
  have hΦ_int : IntegrableOn Φ Ω := by
    rw [show Ω = Set.univ from rfl, integrableOn_univ]
    have haes : AEStronglyMeasurable Φ MeasureTheory.volume := by
      simpa only [Measure.restrict_univ] using
        aesm_taylor_sup_open isOpen_univ (by norm_num : (0 : ℝ) < 1) zero_le_one hf_lip
    have hind_int : Integrable
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2).indicator fun _ ↦ (2 : ℝ))
        MeasureTheory.volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hjb_int := (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 1))
      (μ := MeasureTheory.volume) (by rw [finrank_euclideanSpace_fin]; norm_num :
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℕ) : ℝ) < 3)).const_mul 8
    refine Integrable.mono' (hind_int.add hjb_int) haes (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (ciSup_mem_nonneg' fun _ _ ↦ abs_nonneg _)]
    have hbx := hΦ_bound x
    by_cases hx2 : ‖x‖ ≤ 2
    · simp only [hx2, ↓reduceIte] at hbx
      simp only [Pi.add_apply, indicator_of_mem (show x ∈ Metric.closedBall 0 2 by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx2)]
      linarith [show 0 ≤ 8 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) by positivity]
    · simp only [hx2, ↓reduceIte] at hbx
      simp only [Pi.add_apply, indicator_of_notMem (show x ∉ Metric.closedBall 0 2 by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx2), zero_add]; exact hbx
  have hΦ_pos : 0 < ∫ x in Ω, Φ x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ ciSup_mem_nonneg' fun _ _ ↦ abs_nonneg _) hΦ_int]
    refine (Metric.isOpen_ball.measure_pos MeasureTheory.volume
      ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩).trans_le
      (measure_mono fun x _ ↦ ?_)
    let y : EuclideanSpace ℝ (Fin 1) := x + (1 / 2 : ℝ) • EuclideanSpace.single 0 1
    have hy_ball : y ∈ Metric.ball x 1 ∩ Ω := ⟨by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = (1 / 2 : ℝ) • EuclideanSpace.single 0 1 by
        dsimp [y]; abel, norm_smul, Real.norm_of_nonneg (by norm_num),
        show ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 by
          simp [PiLp.norm_single]]; norm_num, trivial⟩
    let ψ : ℝ → ℝ := fun t ↦ φ t - φ' (x 0) * t
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (φ' t - φ' (x 0)) t := fun t ↦
      (hasDerivAt_sqrtOneAddSq t).sub (by simpa using (hasDerivAt_id t).const_mul (φ' (x 0)))
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ (fun t ↦ φ' t - φ' (x 0))
      (by linarith : x 0 < x 0 + 1 / 2) (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hψ_deriv t)
    obtain ⟨_, _, hd_eq⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc_mem.1
      (fun t _ ↦ (hasDerivAt_sqrtOneAddSqDeriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_sqrtOneAddSqDeriv t)
    have hdiff_c : 0 < φ' c - φ' (x 0) := (div_pos_iff_of_pos_right (sub_pos.2 hc_mem.1)).1
      (by rw [← hd_eq]; dsimp [φ'']; positivity)
    have hrem_pos : 0 < φ (y 0) - (φ (x 0) + φ' (x 0) * (y 0 - x 0)) := by
      have h1 : (ψ (x 0 + 1 / 2) - ψ (x 0)) / (1 / 2) = φ' c - φ' (x 0) := by
        simpa [add_sub_cancel_left] using hc_eq.symm
      rw [show ψ (x 0 + 1 / 2) - ψ (x 0) = φ (y 0) - (φ (x 0) + φ' (x 0) * (y 0 - x 0)) by
        simp [y, EuclideanSpace.single, ψ]; ring] at h1
      exact (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 1 / 2)).1 (h1.symm ▸ hdiff_c)
    have hle_Φ : |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| ≤ Φ x := by
      have hbdd : BddAbove (Set.range fun z ↦
          ⨆ (_ : z ∈ Metric.ball x 1 ∩ Ω), |f z - (f x + ⟪gradient f x, z - x⟫_ℝ)|) :=
        ⟨2, Set.forall_mem_range.2 fun z ↦ by
          by_cases hz : z ∈ Metric.ball x 1 ∩ Ω
          · rw [@ciSup_const _ _ _ ⟨hz⟩ _]; exact hΦ_ball_le2 x z hz
          · rw [@Real.iSup_of_isEmpty _ ⟨hz⟩ _]; norm_num⟩
      exact ((@ciSup_const _ _ _ ⟨hy_ball⟩ _ : (⨆ (_ : y ∈ Metric.ball x 1 ∩ Ω),
        |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|) = _) ▸ le_ciSup hbdd y)
    exact ⟨ne_of_gt (((hf_taylor_id x y).symm ▸ (abs_of_pos hrem_pos).symm ▸ hrem_pos).trans_le
      hle_Φ), trivial⟩
  exact ⟨convex_univ, isOpen_univ, hf_conc, hf_lip,
    by rw [show Ω = Set.univ from rfl, frontier_univ, measure_empty], hΦ_int, hΦ_pos⟩

end Counterexample

end Papers.arxiv_2307_03023
