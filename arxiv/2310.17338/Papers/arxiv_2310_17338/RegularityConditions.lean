/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Ion Necoara, Dirk A. Lorenz,
   "Acceleration and restart for the randomized Bregman-Kaczmarz method", arXiv:2310.17338,
   https://arxiv.org/abs/2310.17338, DOI: https://doi.org/10.1016/j.laa.2024.07.009. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.CoordinateDescent.GradientDominance
public import Papers.arxiv_2310_17338.BregmanRegularity

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Subdifferential Regularity, Polyak–Łojasiewicz Dominance, and Invexity

Section 2 (second half) of Tondji, Necoara, and Lorenz, *Acceleration and restart for the
randomized Bregman-Kaczmarz method* (`arXiv:2310.17338`):

- Calmness (`IsSubdiffCalmAt`), linear regularity (`IsLinearlyRegular`), linear growth
  (`HasLinearSubdiffGrowth`), PL/QG regularity on convex sets (`IsPolyakLojasiewiczOn`,
  `IsQuadGrowthOn`), and invexity (`IsInvex`).
- Instantiations on smooth convex gradients, `sparseBregmanObj`, `normL2BregmanObj`,
  `TauCeti.plNonconvexWitness`, and non-strong-convexity of the sparse dual objective.

## Main declarations

- `Papers.arxiv_2310_17338.IsSubdiffCalmAt`, `Papers.arxiv_2310_17338.IsLinearlyRegular`,
  `Papers.arxiv_2310_17338.HasLinearSubdiffGrowth`,
  `Papers.arxiv_2310_17338.IsPolyakLojasiewiczOn`,
  `Papers.arxiv_2310_17338.IsQuadGrowthOn`, `Papers.arxiv_2310_17338.IsInvex`
- `Papers.arxiv_2310_17338.hasLipschitzGrad_regularity`,
  `Papers.arxiv_2310_17338.isSubdiffCalmAt_sparseBregmanObj`,
  `Papers.arxiv_2310_17338.hasLinearSubdiffGrowth_sparseBregmanObj`,
  `Papers.arxiv_2310_17338.sparseBregmanObj_subdiff_box_iff`,
  `Papers.arxiv_2310_17338.isLinearlyRegular_subdiff_sparseBregmanObj_range_adjoint`,
  `Papers.arxiv_2310_17338.normL2BregmanObj`,
  `Papers.arxiv_2310_17338.isSubdiffCalmAt_normL2BregmanObj`,
  `Papers.arxiv_2310_17338.hasLinearSubdiffGrowth_normL2BregmanObj`,
  `Papers.arxiv_2310_17338.isInvex_plNonconvexWitness`,
  `Papers.arxiv_2310_17338.not_strongConvexOn_sparseDual`

## Source correspondence

Corresponds to `arbk_new.tex` (Section 2, lines 286–395):
- `\label{ass:calmness}`, `\label{ex:pl_function}`

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_17338

section RegularityConditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Calmness** of the subdifferential mapping `∂f` at `xHat`: there exist
`ε > 0` and `L > 0` such that for every `x` with `‖x - xHat‖ ≤ ε` and every `x* ∈ ∂f(x)`,
there exists `xHat* ∈ ∂f(xHat)` with `‖x* - xHat*‖ ≤ L * ‖x - xHat‖`. -/
def IsSubdiffCalmAt (f : E → ℝ) (xHat : E) : Prop :=
  ∃ ε > 0, ∃ L > 0, ∀ x : E, ‖x - xHat‖ ≤ ε →
    ∀ xStar ∈ Optimization.hilbertSubdiff f x,
      ∃ xHatStar ∈ Optimization.hilbertSubdiff f xHat, ‖xStar - xHatStar‖ ≤ L * ‖x - xHat‖

/-- Unfolding equivalence for `Papers.arxiv_2310_17338.IsSubdiffCalmAt`. -/
@[simp, grind =]
theorem isSubdiffCalmAt_iff {f : E → ℝ} {xHat : E} :
    IsSubdiffCalmAt f xHat ↔
      ∃ ε > 0, ∃ L > 0, ∀ x : E, ‖x - xHat‖ ≤ ε →
        ∀ xStar ∈ Optimization.hilbertSubdiff f x,
          ∃ xHatStar ∈ Optimization.hilbertSubdiff f xHat,
            ‖xStar - xHatStar‖ ≤ L * ‖x - xHat‖ :=
  Iff.rfl

/-- **Linear regularity** of a pair of sets `{S₁, S₂}`: `S₁ ∩ S₂` is nonempty
and there exists `ν > 0` with `dist(x*, S₁ ∩ S₂) ≤ ν (dist(x*, S₁) + dist(x*, S₂))` for all
`x* : E`. -/
def IsLinearlyRegular (S₁ S₂ : Set E) : Prop :=
  (S₁ ∩ S₂).Nonempty ∧ ∃ ν > 0, ∀ xStar : E,
    Metric.infDist xStar (S₁ ∩ S₂) ≤ ν * (Metric.infDist xStar S₁ + Metric.infDist xStar S₂)

omit [InnerProductSpace ℝ E] in
/-- Unfolding equivalence for `Papers.arxiv_2310_17338.IsLinearlyRegular`. -/
@[simp, grind =]
theorem isLinearlyRegular_iff {S₁ S₂ : Set E} :
    IsLinearlyRegular S₁ S₂ ↔
      (S₁ ∩ S₂).Nonempty ∧ ∃ ν > 0, ∀ xStar : E,
        Metric.infDist xStar (S₁ ∩ S₂) ≤
          ν * (Metric.infDist xStar S₁ + Metric.infDist xStar S₂) :=
  Iff.rfl

/-- **Linear growth** of the subdifferential mapping `∂f`: there exist
`ρ₁, ρ₂ ≥ 0` such that `‖x*‖ ≤ ρ₁ * ‖x‖ + ρ₂` for all `x : E` and `x* ∈ ∂f(x)`. -/
def HasLinearSubdiffGrowth (f : E → ℝ) : Prop :=
  ∃ ρ₁ ≥ 0, ∃ ρ₂ ≥ 0, ∀ x : E, ∀ xStar ∈ Optimization.hilbertSubdiff f x,
    ‖xStar‖ ≤ ρ₁ * ‖x‖ + ρ₂

/-- Unfolding equivalence for `Papers.arxiv_2310_17338.HasLinearSubdiffGrowth`. -/
@[simp, grind =]
theorem hasLinearSubdiffGrowth_iff {f : E → ℝ} :
    HasLinearSubdiffGrowth f ↔
      ∃ ρ₁ ≥ 0, ∃ ρ₂ ≥ 0, ∀ x : E, ∀ xStar ∈ Optimization.hilbertSubdiff f x,
        ‖xStar‖ ≤ ρ₁ * ‖x‖ + ρ₂ :=
  Iff.rfl

/-- **Polyak–Łojasiewicz (PL) inequality** on `Y : Set E`: `g` attains a finite
minimum `gHat` on `Y`, has Fréchet gradient `∇g`, and `g y - gHat ≤ (2 μ)⁻¹ ‖∇g y‖²` on `Y`. -/
def IsPolyakLojasiewiczOn (g : E → ℝ) (grad : E → E) (Y : Set E) (gHat μ : ℝ) : Prop :=
  0 < μ ∧ (∃ yHat ∈ Y, g yHat = gHat) ∧
    (∀ y ∈ Y, gHat ≤ g y) ∧
    (∀ y : E, HasFDerivAt g (innerSL ℝ (grad y)) y) ∧
    ∀ y ∈ Y, g y - gHat ≤ (1 / (2 * μ)) * ‖grad y‖ ^ 2

/-- Unfolding equivalence for `Papers.arxiv_2310_17338.IsPolyakLojasiewiczOn`. -/
@[simp, grind =]
theorem isPolyakLojasiewiczOn_iff {g : E → ℝ} {grad : E → E} {Y : Set E} {gHat μ : ℝ} :
    IsPolyakLojasiewiczOn g grad Y gHat μ ↔
      0 < μ ∧ (∃ yHat ∈ Y, g yHat = gHat) ∧ (∀ y ∈ Y, gHat ≤ g y) ∧
        (∀ y : E, HasFDerivAt g (innerSL ℝ (grad y)) y) ∧
        ∀ y ∈ Y, g y - gHat ≤ (1 / (2 * μ)) * ‖grad y‖ ^ 2 :=
  Iff.rfl

/-- **Quadratic growth condition (QG)** on `Y : Set E`: `g` attains a finite
minimum `gHat` on `Y` and `g y - gHat ≥ (μ / 2) dist(y, argmin_{z ∈ Y} g z)²` on `Y`. -/
def IsQuadGrowthOn (g : E → ℝ) (Y : Set E) (gHat μ : ℝ) : Prop :=
  0 < μ ∧ (∃ yHat ∈ Y, g yHat = gHat) ∧ (∀ y ∈ Y, gHat ≤ g y) ∧
    ∀ y ∈ Y, (μ / 2) * (Metric.infDist y {z ∈ Y | g z = gHat}) ^ 2 ≤ g y - gHat

omit [InnerProductSpace ℝ E] in
/-- Unfolding equivalence for `Papers.arxiv_2310_17338.IsQuadGrowthOn`. -/
@[simp, grind =]
theorem isQuadGrowthOn_iff {g : E → ℝ} {Y : Set E} {gHat μ : ℝ} :
    IsQuadGrowthOn g Y gHat μ ↔
      0 < μ ∧ (∃ yHat ∈ Y, g yHat = gHat) ∧ (∀ y ∈ Y, gHat ≤ g y) ∧
        ∀ y ∈ Y, (μ / 2) * (Metric.infDist y {z ∈ Y | g z = gHat}) ^ 2 ≤ g y - gHat :=
  Iff.rfl

/-- On `Set.univ`, `IsPolyakLojasiewiczOn` directly entails `TauCeti.IsPolyakLojasiewicz`. -/
theorem IsPolyakLojasiewiczOn.to_isPolyakLojasiewicz {g : E → ℝ} {grad : E → E} {gHat μ : ℝ}
    (h : IsPolyakLojasiewiczOn g grad Set.univ gHat μ) :
    TauCeti.IsPolyakLojasiewicz μ gHat g grad := by
  have hμ : 0 < μ := h.1
  refine ⟨hμ, fun y ↦ ⟨h.2.2.1 y (Set.mem_univ y), ?_⟩⟩
  have hle := h.2.2.2.2 y (Set.mem_univ y)
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * μ)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * μ ≠ 0), one_mul] at hmul

/-- Karimi–Nutini–Schmidt `(PL) ⇒ (QG)`: on a complete real inner product space, every global
smooth PL function satisfies the global quadratic growth condition with the same constant `μ`. -/
theorem IsPolyakLojasiewiczOn.to_isQuadGrowthOn [CompleteSpace E] {L : ℝ} (hL : 0 < L)
    {g : E → ℝ} {grad : E → E} {gHat μ : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L g grad)
    (hpl : IsPolyakLojasiewiczOn g grad Set.univ gHat μ) :
    IsQuadGrowthOn g Set.univ gHat μ := by
  refine ⟨hpl.1, hpl.2.1, hpl.2.2.1, fun y _ ↦ ?_⟩
  have hqg := (Optimization.isPolyakLojasiewicz_infDist_sq_le hL hsmooth
    hpl.to_isPolyakLojasiewicz y).2
  simpa only [Set.sep_univ] using hqg

/-- Karimi–Nutini–Schmidt convex `(PL) ≡ (QG)`: for convex functions with `L`-Lipschitz gradient
(`0 < L`) attaining a finite global minimum `gHat`, existence of a PL constant `μ₁ > 0` is
equivalent to existence of a quadratic growth constant `μ₂ > 0`. -/
theorem exists_isPolyakLojasiewiczOn_iff_exists_isQuadGrowthOn [CompleteSpace E] {L : ℝ}
    (hL : 0 < L) {g : E → ℝ} {grad : E → E} {gHat : ℝ} (hconv : ConvexOn ℝ Set.univ g)
    (hsmooth : TauCeti.HasLipschitzGrad L g grad) :
    (∃ μ : ℝ, IsPolyakLojasiewiczOn g grad Set.univ gHat μ) ↔
      ∃ μ : ℝ, IsQuadGrowthOn g Set.univ gHat μ := by
  constructor
  · rintro ⟨μ, hpl⟩
    exact ⟨μ, hpl.to_isQuadGrowthOn hL hsmooth⟩
  · rintro ⟨μ, hμ, ⟨y0, -, hy0⟩, hlow, hqg⟩
    let S : Set E := {z : E | g z = gHat}
    have hne : S.Nonempty := ⟨y0, hy0⟩
    have hclosed : IsClosed S := isClosed_eq hsmooth.continuous continuous_const
    have hS_conv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      have hle : g (a • x + b • y) ≤ a * g x + b * g y :=
        hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have hx' : g x = gHat := hx
      have hy' : g y = gHat := hy
      rw [hx', hy', ← add_mul, hab, one_mul] at hle
      exact le_antisymm hle (hlow _ (Set.mem_univ _))
    have hQG : PaperLib.Optimization.HasQuadraticGrowthOn g Set.univ μ := by
      refine ⟨hμ, ⟨y0, Set.mem_univ y0⟩, convex_univ, isClosed_univ, fun x _ ↦ ?_⟩
      let xBar := GameTheory.hilbertProjection S hne hclosed.isComplete hS_conv x
      have hxBar : xBar ∈ S := GameTheory.hilbertProjection_mem S hne hclosed.isComplete hS_conv x
      have hdist : ‖x - xBar‖ = Metric.infDist x S := by
        rw [GameTheory.norm_sub_hilbertProjection_eq_iInf S hne hclosed.isComplete hS_conv x,
          Metric.infDist_eq_iInf]
        simp [dist_eq_norm]
      have hmin : ∀ y ∈ Set.univ, g xBar ≤ g y := fun y hy ↦ (hxBar : g xBar = gHat) ▸ hlow y hy
      refine ⟨xBar, Set.mem_univ xBar, hmin, ?_⟩
      have hqx := hqg x (Set.mem_univ x)
      simp only [Set.mem_univ, true_and] at hqx
      change (μ / 2) * (Metric.infDist x S) ^ 2 ≤ g x - gHat at hqx
      rwa [← hdist, ← (hxBar : g xBar = gHat)] at hqx
    have hpl := Optimization.isPolyakLojasiewicz_of_hasQuadraticGrowthOn hconv hsmooth.hasFDerivAt
      hQG ⟨y0, hy0, fun y ↦ hlow y (Set.mem_univ y)⟩
    refine ⟨μ / 4, hpl.pos, ⟨y0, Set.mem_univ y0, hy0⟩, hlow, hsmooth.hasFDerivAt, fun y _ ↦ ?_⟩
    have htwo := hpl.two_mul_sub_le_norm_sq y
    have hμ4 : 0 < 2 * (μ / 4) := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀' hμ4]
    exact htwo

/-- Smooth convex functions with Lipschitz gradient have everywhere calm subdifferentials and
linearly growing subdifferentials. -/
theorem hasLipschitzGrad_regularity {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (xHat : E) :
    IsSubdiffCalmAt f xHat ∧ HasLinearSubdiffGrowth f := by
  have hsub_eq : ∀ x xStar : E, xStar ∈ Optimization.hilbertSubdiff f x → xStar = g x :=
    fun x xStar hxStar ↦ by
      have hmin : IsLocalMin (fun z ↦ f z - ⟪xStar, z⟫_ℝ) x :=
        Eventually.of_forall fun z ↦ by
          have h := (Optimization.mem_hilbertSubdiff_iff).mp hxStar z
          rw [inner_sub_right] at h
          linarith
      have hderiv : HasFDerivAt (fun z ↦ f z - ⟪xStar, z⟫_ℝ) (innerSL ℝ (g x - xStar)) x := by
        have h1 := hsmooth.hasFDerivAt x
        have h2 := (innerSL ℝ xStar).hasFDerivAt (x := x)
        refine (h1.sub h2).congr_fderiv ?_
        ext v; simp [innerSL_apply_apply]
      have h0 := hmin.hasFDerivAt_eq_zero hderiv
      have hsq : ‖g x - xStar‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left]
        simpa [innerSL_apply_apply] using DFunLike.congr_fun h0 (g x - xStar)
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
  have hg_sub : ∀ x : E, g x ∈ Optimization.hilbertSubdiff f x := fun x ↦ by
    rw [Optimization.mem_hilbertSubdiff_iff]
    exact hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x)
  refine ⟨⟨1, one_pos, max L 1, lt_max_of_lt_right one_pos, fun x _ xStar hxStar ↦ ?_⟩,
      ⟨L, hsmooth.nonneg, ‖g 0‖, norm_nonneg _, fun x xStar hxStar ↦ ?_⟩⟩
  · obtain rfl := hsub_eq x xStar hxStar
    refine ⟨g xHat, hg_sub xHat, ?_⟩
    exact (hsmooth.lipschitz x xHat).trans (mul_le_mul_of_nonneg_right (le_max_left L 1)
      (norm_nonneg _))
  · rw [hsub_eq x xStar hxStar]
    have htri := norm_le_norm_sub_add (g x) (g 0)
    have hlip := hsmooth.lipschitz x 0
    rw [sub_zero] at hlip
    linarith

/-- `sparseBregmanObj lam` has a calm subdifferential everywhere (`L = 1`) for every
`0 ≤ lam`. -/
theorem isSubdiffCalmAt_sparseBregmanObj {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsSubdiffCalmAt (sparseBregmanObj lam) xHat := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter (fun j ↦ xHat j ≠ 0)
  by_cases hA : A.Nonempty
  · let δ : ℝ := A.inf' hA (fun j ↦ |xHat j|)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hA).mpr fun j hj ↦
      abs_pos.mpr (Finset.mem_filter.mp hj).2
    refine ⟨δ / 2, half_pos hδ_pos, 1, one_pos, fun x hx xStar hxStar ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := (mem_hilbertSubdiff_sparseBregmanObj_iff hlam x xStar).mp hxStar
    have hsign : ∀ k : Fin n, (0 < xHat k → 0 < x k) ∧ (xHat k < 0 → x k < 0) := fun k ↦ by
      have hk_diff : |x k - xHat k| ≤ δ / 2 :=
        (PiLp.norm_apply_le (x - xHat) k).trans hx
      constructor
      · intro hk_pos
        have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos.ne'⟩
        have hk_ge : δ ≤ xHat k := by
          simpa [abs_of_pos hk_pos] using Finset.inf'_le (fun j ↦ |xHat j|) hkA
        linarith [(abs_le.mp hk_diff).1]
      · intro hk_neg
        have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_neg.ne⟩
        have hk_ge : δ ≤ -xHat k := by
          simpa [abs_of_neg hk_neg] using Finset.inf'_le (fun j ↦ |xHat j|) hkA
        linarith [(abs_le.mp hk_diff).2]
    have hs_hat : s ∈ Optimization.hilbertSubdiff (Optimization.weightedL1 1) xHat := by
      rw [Optimization.hilbertSubdiff_def] at hs ⊢
      exact Optimization.mem_subdifferential_weightedL1_of_sign_le zero_le_one hs hsign
    refine ⟨xHat + lam • s,
      (mem_hilbertSubdiff_sparseBregmanObj_iff hlam xHat _).mpr ⟨s, hs_hat, rfl⟩, ?_⟩
    simp only [add_sub_add_right_eq_sub, one_mul, le_rfl]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hxHat0 : xHat = 0 := by
      ext j
      by_contra hj
      have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      simp [hA] at hjA
    subst hxHat0
    refine ⟨1, one_pos, 1, one_pos, fun x _ xStar hxStar ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := (mem_hilbertSubdiff_sparseBregmanObj_iff hlam x xStar).mp hxStar
    rw [Optimization.hilbertSubdiff_def,
      Optimization.mem_subdifferential_weightedL1_iff zero_le_one] at hs
    have hs0 : s ∈ Optimization.hilbertSubdiff (Optimization.weightedL1 1) 0 := by
      rw [Optimization.hilbertSubdiff_def,
        Optimization.mem_subdifferential_weightedL1_iff zero_le_one]
      exact ⟨hs.1, fun k hk ↦ by simp at hk, fun k hk ↦ by simp at hk⟩
    refine ⟨0 + lam • s,
      (mem_hilbertSubdiff_sparseBregmanObj_iff hlam 0 _).mpr ⟨s, hs0, rfl⟩, ?_⟩
    simp

/-- `sparseBregmanObj lam` has linearly growing subdifferentials for every `0 ≤ lam`. -/
theorem hasLinearSubdiffGrowth_sparseBregmanObj {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    HasLinearSubdiffGrowth (sparseBregmanObj lam : EuclideanSpace ℝ (Fin n) → ℝ) := by
  refine ⟨1, zero_le_one, lam * Real.sqrt n, mul_nonneg hlam (Real.sqrt_nonneg _),
    fun x xStar hxStar ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := (mem_hilbertSubdiff_sparseBregmanObj_iff hlam x xStar).mp hxStar
  rw [Optimization.hilbertSubdiff_def] at hs
  have hs_bd := Optimization.norm_le_of_mem_subdifferential_weightedL1 zero_le_one hs
  rw [Fintype.card_fin] at hs_bd
  calc ‖x + lam • s‖
      ≤ ‖x‖ + ‖lam • s‖ := norm_add_le x (lam • s)
    _ = ‖x‖ + lam * ‖s‖ := by rw [norm_smul, Real.norm_of_nonneg hlam]
    _ ≤ 1 * ‖x‖ + lam * Real.sqrt n := by
        rw [one_mul]
        linarith [mul_le_mul_of_nonneg_left hs_bd hlam]

/-- Coordinate-box characterization of the subdifferential of `sparseBregmanObj lam`:
`z ∈ ∂(sparseBregmanObj lam)(xHat)` if and only if each coordinate `z j` lies in the
closed active-sign interval determined by `xHat j` and `lam`. -/
theorem sparseBregmanObj_subdiff_box_iff {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (xHat z : EuclideanSpace ℝ (Fin n)) :
    z ∈ Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat ↔
      ∀ j : Fin n,
        (if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else -lam) ≤ z j ∧
        z j ≤ (if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else lam) := by
  rw [mem_hilbertSubdiff_sparseBregmanObj_iff hlam]
  constructor
  · rintro ⟨s, hs, rfl⟩ j
    rw [Optimization.hilbertSubdiff_def,
      Optimization.mem_subdifferential_weightedL1_iff zero_le_one] at hs
    rcases lt_trichotomy (xHat j) 0 with hj | hj | hj
    · have hsj := hs.2.2 j hj
      simp only [hj, not_lt.mpr hj.le, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsj]
      exact ⟨by linarith, by linarith⟩
    · have hsj := abs_le.mp (hs.1 j)
      simp only [hj, lt_irrefl, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hsj := hs.2.1 j hj
      simp only [hj, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hsj]
      exact ⟨by linarith, by linarith⟩
  · intro hlu
    let s : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
      if 0 < xHat j then 1 else if xHat j < 0 then -1
        else if lam = 0 then 0 else z j / lam
    refine ⟨s, ?_, ?_⟩
    · rw [Optimization.hilbertSubdiff_def,
        Optimization.mem_subdifferential_weightedL1_iff zero_le_one]
      refine ⟨fun j ↦ ?_, fun j hj ↦ by simp [s, hj],
        fun j hj ↦ by simp [s, hj, not_lt.mpr hj.le]⟩
      simp only [s]
      split_ifs with h1 h2 h3
      · norm_num
      · norm_num
      · norm_num
      · have hpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h3)
        have hj := hlu j
        simp only [h1, h2, ↓reduceIte] at hj
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        exact abs_le.mpr hj
    · ext j
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, s]
      have hj := hlu j
      split_ifs with h1 h2 h3
      · simp only [h1, ↓reduceIte] at hj; linarith
      · simp only [h1, h2, ↓reduceIte] at hj; linarith
      · subst h3
        have h0 : xHat j = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp only [h0, lt_irrefl, ↓reduceIte, neg_zero] at hj
        linarith
      · have h0 : xHat j = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        have hpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h3)
        rw [h0, zero_add, mul_div_cancel₀ _ hpos.ne']

private lemma sparse_orth_basis_residual_le {n : ℕ}
    (R : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (eR : OrthonormalBasis (Fin (Module.finrank ℝ Rᗮ)) ℝ Rᗮ)
    (xStar r : EuclideanSpace ℝ (Fin n)) (hr : r ∈ R) :
    ∑ k : Fin (Module.finrank ℝ Rᗮ),
        (max 0 ⟪(eR k : EuclideanSpace ℝ (Fin n)), xStar⟫_ℝ) ^ 2 +
      ∑ k : Fin (Module.finrank ℝ Rᗮ),
        (max 0 (-⟪(eR k : EuclideanSpace ℝ (Fin n)), xStar⟫_ℝ)) ^ 2 ≤
      ‖xStar - r‖ ^ 2 := by
  have hterm : ∀ k : Fin (Module.finrank ℝ Rᗮ),
      (max 0 ⟪(eR k : EuclideanSpace ℝ (Fin n)), xStar⟫_ℝ) ^ 2 +
        (max 0 (-⟪(eR k : EuclideanSpace ℝ (Fin n)), xStar⟫_ℝ)) ^ 2 =
        ⟪(eR k : EuclideanSpace ℝ (Fin n)), xStar - r⟫_ℝ ^ 2 := fun k ↦ by
    have hr0 : ⟪(eR k : EuclideanSpace ℝ (Fin n)), r⟫_ℝ = 0 := by
      have h0 := (eR k).2 r hr
      rwa [real_inner_comm] at h0
    rw [inner_sub_right, hr0, sub_zero]
    rcases le_total 0 ⟪(eR k : EuclideanSpace ℝ (Fin n)), xStar⟫_ℝ with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]; ring
  rw [← Finset.sum_add_distrib]
  simp_rw [hterm]
  let p_ort : Rᗮ := ⟨Rᗮ.starProjection (xStar - r), Submodule.starProjection_apply_mem Rᗮ _⟩
  have hparseval : ∑ k : Fin (Module.finrank ℝ Rᗮ), ⟪eR k, p_ort⟫_ℝ ^ 2 = ‖p_ort‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using eR.sum_sq_norm_inner_right p_ort
  have heq_in : ∀ k : Fin (Module.finrank ℝ Rᗮ),
      ⟪(eR k : EuclideanSpace ℝ (Fin n)), xStar - r⟫_ℝ = ⟪eR k, p_ort⟫_ℝ := fun k ↦ by
    have hzero := Submodule.starProjection_inner_eq_zero (K := Rᗮ) (xStar - r)
      (eR k : EuclideanSpace ℝ (Fin n)) (eR k).2
    rw [inner_sub_left] at hzero
    have h1 := real_inner_comm (xStar - r) (eR k : EuclideanSpace ℝ (Fin n))
    have h2 := real_inner_comm (Rᗮ.starProjection (xStar - r)) (eR k : EuclideanSpace ℝ (Fin n))
    change ⟪(eR k : EuclideanSpace ℝ (Fin n)), xStar - r⟫_ℝ =
      ⟪(eR k : EuclideanSpace ℝ (Fin n)), (p_ort : EuclideanSpace ℝ (Fin n))⟫_ℝ
    dsimp only [p_ort]
    linarith
  simp_rw [heq_in]
  rw [hparseval]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le Rᗮ (xStar - r)) 2

private lemma sparse_box_hoffman_sum_le {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (R : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (eR : OrthonormalBasis (Fin (Module.finrank ℝ Rᗮ)) ℝ Rᗮ)
    (xHat : EuclideanSpace ℝ (Fin n))
    (hne : (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat ∩
      (R : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    let l : Fin n → ℝ := fun j ↦
      if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else -lam
    let u : Fin n → ℝ := fun j ↦
      if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else lam
    let dR := Module.finrank ℝ Rᗮ
    let coord : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
    let a : Fin n ⊕ Fin n ⊕ Fin dR ⊕ Fin dR → EuclideanSpace ℝ (Fin n) :=
      Sum.elim coord (Sum.elim (fun j ↦ -coord j)
        (Sum.elim (fun k ↦ (eR k : EuclideanSpace ℝ (Fin n)))
          (fun k ↦ -(eR k : EuclideanSpace ℝ (Fin n)))))
    let b : Fin n ⊕ Fin n ⊕ Fin dR ⊕ Fin dR → ℝ :=
      Sum.elim u (Sum.elim (fun j ↦ -l j) (fun _ ↦ 0))
    Real.sqrt (∑ idx : Fin n ⊕ Fin n ⊕ Fin dR ⊕ Fin dR,
        (max 0 (⟪a idx, xStar⟫_ℝ - b idx)) ^ 2) ≤
      Real.sqrt (2 * n + 2) *
        (Metric.infDist xStar (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat) +
          Metric.infDist xStar (R : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro l u dR coord a b
  have hB_closed := Optimization.isClosed_hilbertSubdiff (sparseBregmanObj lam) xHat
  have hB_ne : (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat).Nonempty :=
    ⟨hne.choose, hne.choose_spec.1⟩
  have hR_ne : (R : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨hne.choose, hne.choose_spec.2⟩
  obtain ⟨w, hwB, hw_dist⟩ := hB_closed.exists_infDist_eq_dist hB_ne xStar
  obtain ⟨r, hrR, hr_dist⟩ := R.isClosed_of_finiteDimensional.exists_infDist_eq_dist hR_ne xStar
  have hbox_w : ∑ i : Fin n, (max 0 (⟪a (Sum.inl i), xStar⟫_ℝ - b (Sum.inl i))) ^ 2 +
      ∑ i : Fin n, (max 0 (⟪a (Sum.inr (Sum.inl i)), xStar⟫_ℝ -
        b (Sum.inr (Sum.inl i)))) ^ 2 ≤
        2 * (Metric.infDist xStar
          (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat)) ^ 2 := by
    have hwlu := (sparseBregmanObj_subdiff_box_iff hlam xHat w).mp hwB
    have h1 : ∀ j : Fin n, max 0 (xStar j - u j) ≤ |xStar j - w j| := fun j ↦
      max_le (abs_nonneg _) (by linarith [(hwlu j).2, le_abs_self (xStar j - w j)])
    have h2 : ∀ j : Fin n, max 0 (l j - xStar j) ≤ |xStar j - w j| := fun j ↦
      max_le (abs_nonneg _) (by linarith [(hwlu j).1, neg_le_abs (xStar j - w j)])
    have hs1 : ∑ j : Fin n, (max 0 (xStar j - u j)) ^ 2 ≤ ∑ j : Fin n, (xStar j - w j) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ (pow_le_pow_left₀ (le_max_left _ _) (h1 j) 2).trans_eq (sq_abs _)
    have hs2 : ∑ j : Fin n, (max 0 (l j - xStar j)) ^ 2 ≤ ∑ j : Fin n, (xStar j - w j) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ (pow_le_pow_left₀ (le_max_left _ _) (h2 j) 2).trans_eq (sq_abs _)
    have hsum_le : ∑ j : Fin n, (max 0 (xStar j - u j)) ^ 2 +
        ∑ j : Fin n, (max 0 (l j - xStar j)) ^ 2 ≤ 2 * ‖xStar - w‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply]
      linarith
    rw [← dist_eq_norm, ← hw_dist] at hsum_le
    simpa [a, b, coord, EuclideanSpace.inner_single_left, sub_neg_eq_add, add_comm,
      sub_eq_add_neg] using hsum_le
  have hR_r : ∑ k : Fin dR, (max 0 (⟪a (Sum.inr (Sum.inr (Sum.inl k))), xStar⟫_ℝ -
        b (Sum.inr (Sum.inr (Sum.inl k))))) ^ 2 +
      ∑ k : Fin dR, (max 0 (⟪a (Sum.inr (Sum.inr (Sum.inr k))), xStar⟫_ℝ -
        b (Sum.inr (Sum.inr (Sum.inr k))))) ^ 2 ≤
        (Metric.infDist xStar (R : Set (EuclideanSpace ℝ (Fin n)))) ^ 2 := by
    have h := sparse_orth_basis_residual_le R eR xStar r hrR
    rw [← dist_eq_norm, ← hr_dist] at h
    simpa [a, b] using h
  have htot : ∑ idx : Fin n ⊕ Fin n ⊕ Fin dR ⊕ Fin dR,
      (max 0 (⟪a idx, xStar⟫_ℝ - b idx)) ^ 2 ≤
      2 * (Metric.infDist xStar (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat)) ^ 2 +
        (Metric.infDist xStar (R : Set (EuclideanSpace ℝ (Fin n)))) ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    linarith
  have hsqrt_add : Real.sqrt (2 * (Metric.infDist xStar
        (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat)) ^ 2 +
      (Metric.infDist xStar (R : Set (EuclideanSpace ℝ (Fin n)))) ^ 2) ≤
      Real.sqrt 2 * Metric.infDist xStar
        (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat) +
      Metric.infDist xStar (R : Set (EuclideanSpace ℝ (Fin n))) := by
    have h1 := Metric.infDist_nonneg (x := xStar)
      (s := Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat)
    have h2 := Metric.infDist_nonneg (x := xStar) (s := (R : Set (EuclideanSpace ℝ (Fin n))))
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [hsq2, Real.sqrt_nonneg 2, mul_nonneg h1 h2]
  have h2n : Real.sqrt 2 ≤ Real.sqrt (2 * n + 2) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h1_le : (1 : ℝ) ≤ Real.sqrt (2 * n + 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc Real.sqrt (∑ idx, (max 0 (⟪a idx, xStar⟫_ℝ - b idx)) ^ 2)
      ≤ Real.sqrt (2 * (Metric.infDist xStar
          (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat)) ^ 2 +
        (Metric.infDist xStar (R : Set (EuclideanSpace ℝ (Fin n)))) ^ 2) :=
        Real.sqrt_le_sqrt htot
    _ ≤ Real.sqrt 2 * Metric.infDist xStar
          (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat) +
        Metric.infDist xStar (R : Set (EuclideanSpace ℝ (Fin n))) := hsqrt_add
    _ ≤ Real.sqrt (2 * n + 2) *
          (Metric.infDist xStar (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat) +
            Metric.infDist xStar (R : Set (EuclideanSpace ℝ (Fin n)))) := by
        have h1 := Metric.infDist_nonneg (x := xStar)
          (s := Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat)
        have h2 := Metric.infDist_nonneg (x := xStar) (s := (R : Set (EuclideanSpace ℝ (Fin n))))
        nlinarith

/-- **Polyhedral linear regularity**: for `sparseBregmanObj lam` (`0 ≤ lam`) and any continuous
linear operator `A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)`, whenever
`∂f(xHat) ∩ range A.adjoint` is nonempty, `{∂f(xHat), range A.adjoint}` is linearly regular. -/
theorem isLinearlyRegular_subdiff_sparseBregmanObj_range_adjoint {m n : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {xHat : EuclideanSpace ℝ (Fin n)}
    (hne : (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat ∩
      (LinearMap.range A.adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    IsLinearlyRegular (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat)
      (LinearMap.range A.adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range A.adjoint.toLinearMap
  let l : Fin n → ℝ := fun j ↦
    if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else -lam
  let u : Fin n → ℝ := fun j ↦
    if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else lam
  let eR := stdOrthonormalBasis ℝ Rᗮ
  let dR := Module.finrank ℝ Rᗮ
  let coord : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let a : Fin n ⊕ Fin n ⊕ Fin dR ⊕ Fin dR → EuclideanSpace ℝ (Fin n) :=
    Sum.elim coord (Sum.elim (fun j ↦ -coord j)
      (Sum.elim (fun k ↦ (eR k : EuclideanSpace ℝ (Fin n)))
        (fun k ↦ -(eR k : EuclideanSpace ℝ (Fin n)))))
  let b : Fin n ⊕ Fin n ⊕ Fin dR ⊕ Fin dR → ℝ :=
    Sum.elim u (Sum.elim (fun j ↦ -l j) (fun _ ↦ 0))
  have hS_eq : {z : EuclideanSpace ℝ (Fin n) | ∀ idx, ⟪a idx, z⟫_ℝ ≤ b idx} =
      Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat ∩
        (R : Set (EuclideanSpace ℝ (Fin n))) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, sparseBregmanObj_subdiff_box_iff hlam,
      a, b, Sum.forall, Sum.elim_inl, Sum.elim_inr, coord, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul, inner_neg_left, neg_le_neg_iff]
    constructor
    · rintro ⟨hu, hl, hR1, hR2⟩
      refine ⟨fun j ↦ ⟨hl j, hu j⟩, ?_⟩
      rw [show (R : Set (EuclideanSpace ℝ (Fin n))) = (Rᗮᗮ : Set _) by simp]
      intro w hw
      have hrep : w = ∑ k : Fin dR, ⟪eR k, ⟨w, hw⟩⟫_ℝ • (eR k : EuclideanSpace ℝ (Fin n)) := by
        have h := congrArg (Submodule.subtype Rᗮ) (eR.sum_repr ⟨w, hw⟩).symm
        simpa only [map_sum, map_smul, Submodule.coe_subtype,
          OrthonormalBasis.repr_apply_apply] using h
      rw [hrep, sum_inner]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : ⟪(eR k : EuclideanSpace ℝ (Fin n)), z⟫_ℝ = 0 :=
        le_antisymm (hR1 k) (neg_nonpos.mp (hR2 k))
      rw [real_inner_smul_left, hk0, mul_zero]
    · rintro ⟨hlu, hzR⟩
      refine ⟨fun j ↦ (hlu j).2, fun j ↦ (hlu j).1, ?_, ?_⟩
      · intro k
        have h0 := (eR k).2 z hzR
        rw [real_inner_comm] at h0
        exact le_of_eq h0
      · intro k
        have h0 := (eR k).2 z hzR
        rw [real_inner_comm] at h0
        exact le_of_eq (neg_eq_zero.mpr h0)
  have hne' : ({z : EuclideanSpace ℝ (Fin n) | ∀ idx, ⟪a idx, z⟫_ℝ ≤ b idx}).Nonempty := by
    rwa [hS_eq]
  obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound a b hne'
  refine ⟨hne, c * Real.sqrt (2 * n + 2), by positivity, fun xStar ↦ ?_⟩
  let P := {z : EuclideanSpace ℝ (Fin n) | ∀ idx, ⟪a idx, z⟫_ℝ ≤ b idx}
  let p := GameTheory.hilbertProjection P hne'
    (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
    (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex xStar
  have hp_mem : p ∈ Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat ∩
      (R : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← hS_eq]
    exact GameTheory.hilbertProjection_mem P hne'
      (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
      (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex xStar
  have hdist_le : Metric.infDist xStar
      (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat ∩
        (R : Set (EuclideanSpace ℝ (Fin n)))) ≤ ‖xStar - p‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hp_mem
  have hsum_bd := sparse_box_hoffman_sum_le hlam R eR xHat hne xStar
  calc Metric.infDist xStar (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat ∩
        (R : Set (EuclideanSpace ℝ (Fin n))))
      ≤ ‖xStar - p‖ := hdist_le
    _ ≤ c * Real.sqrt (∑ idx, (max 0 (⟪a idx, xStar⟫_ℝ - b idx)) ^ 2) := hc xStar
    _ ≤ c * (Real.sqrt (2 * n + 2) *
          (Metric.infDist xStar (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat) +
            Metric.infDist xStar (R : Set (EuclideanSpace ℝ (Fin n))))) :=
        mul_le_mul_of_nonneg_left hsum_bd hc_pos.le
    _ = (c * Real.sqrt (2 * n + 2)) *
          (Metric.infDist xStar (Optimization.hilbertSubdiff (sparseBregmanObj lam) xHat) +
            Metric.infDist xStar (R : Set (EuclideanSpace ℝ (Fin n)))) := by ring

/-- Group-norm regularized quadratic `f(x) = λ ‖x‖₂ + (1 / 2) ‖x‖₂²`. -/
noncomputable def normL2BregmanObj (lam : ℝ) (x : E) : ℝ :=
  lam * ‖x‖ + (1 / 2 : ℝ) * ‖x‖ ^ 2

omit [InnerProductSpace ℝ E] in
/-- Evaluation formula for `Papers.arxiv_2310_17338.normL2BregmanObj`. -/
@[simp, grind =]
theorem normL2BregmanObj_apply (lam : ℝ) (x : E) :
    normL2BregmanObj lam x = lam * ‖x‖ + (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
  rfl

private lemma mem_hilbertSubdiff_norm_iff (x s : E) :
    s ∈ Optimization.hilbertSubdiff (fun z : E ↦ ‖z‖) x ↔ ‖s‖ ≤ 1 ∧ ⟪s, x⟫_ℝ = ‖x‖ := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  constructor
  · intro h
    have hnorm : ‖s‖ ≤ 1 := by
      have h1 := h (x + s)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
      nlinarith [norm_nonneg s, norm_add_le x s]
    have h0 := h 0
    rw [norm_zero, zero_sub, inner_neg_right] at h0
    have hcs := (real_inner_le_norm s x).trans
      (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))
    exact ⟨hnorm, le_antisymm hcs (by linarith)⟩
  · rintro ⟨hnorm, hin⟩ y
    have hcs := (real_inner_le_norm s y).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg y))
    rw [one_mul] at hcs
    rw [inner_sub_right, hin]
    linarith

private lemma mem_hilbertSubdiff_normL2BregmanObj_iff {lam : ℝ} (hlam : 0 ≤ lam) (x xStar : E) :
    xStar ∈ Optimization.hilbertSubdiff (normL2BregmanObj lam) x ↔
      ∃ s ∈ Optimization.hilbertSubdiff (fun z : E ↦ ‖z‖) x, xStar = x + lam • s := by
  classical
  constructor
  · intro hxStar
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · refine ⟨if x = 0 then 0 else ‖x‖⁻¹ • x, ?_, ?_⟩
      · rw [mem_hilbertSubdiff_norm_iff]
        by_cases hx : x = 0
        · simp [hx]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          simp only [hx, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne', le_rfl, true_and]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hx_pos.ne', one_mul]
      · simp only [zero_smul, add_zero]
        have hmem := (Optimization.mem_hilbertSubdiff_iff).mp hxStar
        have hx_le : ∀ ε : ℝ, 0 < ε → ‖xStar - x‖ ^ 2 ≤ (1 / 2 : ℝ) * ε ^ 2 * ‖xStar - x‖ ^ 2 :=
          fun ε hε ↦ by
            have hz := hmem (x + ε • (xStar - x))
            simp only [normL2BregmanObj_apply, zero_mul, zero_add, add_sub_cancel_left] at hz
            have hnorm_sq := norm_add_sq_real x (ε • (xStar - x))
            rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hε.le, mul_pow] at hnorm_sq
            rw [real_inner_smul_right] at hz
            have hdiff : ε * ⟪xStar - x, xStar - x⟫_ℝ ≤ (1 / 2 : ℝ) * ε ^ 2 * ‖xStar - x‖ ^ 2 := by
              rw [inner_sub_left]
              linarith
            rw [real_inner_self_eq_norm_sq] at hdiff
            exact le_of_mul_le_mul_left (by nlinarith) hε
        by_contra hne
        have hpos : 0 < ‖xStar - x‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
        have h1 := hx_le 1 zero_lt_one
        nlinarith
    · let s : E := lam⁻¹ • (xStar - x)
      refine ⟨s, ?_, by simp [s, smul_inv_smul₀ hlam_pos.ne']⟩
      rw [mem_hilbertSubdiff_norm_iff]
      have hmem := (Optimization.mem_hilbertSubdiff_iff).mp hxStar
      have hs_norm : ‖xStar - x‖ ≤ lam := by
        by_contra hgt
        push Not at hgt
        set u := xStar - x
        have hu_pos : 0 < ‖u‖ := hlam_pos.trans hgt
        set ε : ℝ := (‖u‖ - lam) / ‖u‖
        have hε_pos : 0 < ε := div_pos (by linarith) hu_pos
        have hz := hmem (x + ε • u)
        simp only [normL2BregmanObj_apply, add_sub_cancel_left, real_inner_smul_right] at hz
        have hnorm_add : ‖x + ε • u‖ ≤ ‖x‖ + ε * ‖u‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hε_pos.le])
        have hnorm_sq : (1 / 2 : ℝ) * ‖x + ε • u‖ ^ 2 =
            (1 / 2 : ℝ) * ‖x‖ ^ 2 + ε * ⟪x, u⟫_ℝ + (1 / 2 : ℝ) * ε ^ 2 * ‖u‖ ^ 2 := by
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hε_pos.le,
            mul_pow]
          ring
        have hin : ⟪u, u⟫_ℝ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
        have hinner_split : ⟪xStar, u⟫_ℝ = ⟪x, u⟫_ℝ + ‖u‖ ^ 2 := by
          rw [← hin, ← inner_add_left]; simp [u]
        have hcontra : ε * ‖u‖ ^ 2 ≤ lam * ε * ‖u‖ + (1 / 2 : ℝ) * ε ^ 2 * ‖u‖ ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hnorm_add hlam]
        have hdiv : ‖u‖ ^ 2 ≤ lam * ‖u‖ + (1 / 2 : ℝ) * ε * ‖u‖ ^ 2 :=
          le_of_mul_le_mul_left (by nlinarith : ε * ‖u‖ ^ 2 ≤ ε * (lam * ‖u‖ +
            (1 / 2 : ℝ) * ε * ‖u‖ ^ 2)) hε_pos
        have hε_eq : ε * ‖u‖ = ‖u‖ - lam := div_mul_cancel₀ _ hu_pos.ne'
        have hε_sq : ε * ‖u‖ ^ 2 = (‖u‖ - lam) * ‖u‖ := by
          calc ε * ‖u‖ ^ 2 = (ε * ‖u‖) * ‖u‖ := by ring
            _ = (‖u‖ - lam) * ‖u‖ := by rw [hε_eq]
        rw [mul_assoc (1 / 2 : ℝ) ε (‖u‖ ^ 2), hε_sq] at hdiv
        nlinarith [mul_pos hu_pos (sub_pos.mpr hgt)]
      have hs_bd : ‖s‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
        exact (inv_mul_le_iff₀ hlam_pos).mpr (by simpa using hs_norm)
      have hin2 : ⟪s, x⟫_ℝ ≤ ‖x‖ :=
        (real_inner_le_norm s x).trans
          (by simpa using mul_le_mul_of_nonneg_right hs_bd (norm_nonneg x))
      have hin1 : lam * ‖x‖ ≤ ⟪lam • s, x⟫_ℝ := by
        by_contra hlt
        push Not at hlt
        let δ : ℝ := lam * ‖x‖ - ⟪lam • s, x⟫_ℝ
        have hδ : 0 < δ := sub_pos.mpr hlt
        let ε : ℝ := min (1 / 2) (δ / (‖x‖ ^ 2 + 1))
        have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
        have hε_le : ε ≤ 1 / 2 := min_le_left _ _
        have hz := hmem ((1 - ε) • x)
        have hdiff : (1 - ε) • x - x = (-ε) • x := by module
        have h1ε_nn : 0 ≤ 1 - ε := by linarith
        have hnorm1ε : ‖(1 - ε) • x‖ = (1 - ε) * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg h1ε_nn]
        have hxStar_eq : xStar = x + lam • s := by simp [s, smul_inv_smul₀ hlam_pos.ne']
        have hin_eq : ⟪xStar, (1 - ε) • x - x⟫_ℝ = (-ε) * ‖x‖ ^ 2 + (-ε) * ⟪lam • s, x⟫_ℝ := by
          rw [hdiff, hxStar_eq, inner_add_left, real_inner_smul_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq]
        simp only [normL2BregmanObj_apply, hnorm1ε] at hz
        rw [hin_eq] at hz
        have hmul_sq : ε * δ ≤ (1 / 2 : ℝ) * ε ^ 2 * ‖x‖ ^ 2 := by
          dsimp only [δ]
          linarith
        have hdiv_sq : δ ≤ (1 / 2 : ℝ) * ε * ‖x‖ ^ 2 :=
          le_of_mul_le_mul_left (by nlinarith) hε_pos
        have hε_ub : ε ≤ δ / (‖x‖ ^ 2 + 1) := min_le_right _ _
        have hprod_le : ε * ‖x‖ ^ 2 ≤ δ := by
          calc ε * ‖x‖ ^ 2
              ≤ (δ / (‖x‖ ^ 2 + 1)) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hε_ub (sq_nonneg _)
            _ = δ * (‖x‖ ^ 2 / (‖x‖ ^ 2 + 1)) := by ring
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity : 0 < ‖x‖ ^ 2 + 1)).mpr (by linarith)) hδ.le
            _ = δ := mul_one δ
        linarith
      have hin_ge : ‖x‖ ≤ ⟪s, x⟫_ℝ := by
        rw [real_inner_smul_left] at hin1
        exact le_of_mul_le_mul_left hin1 hlam_pos
      exact ⟨hs_bd, le_antisymm hin2 hin_ge⟩
  · rintro ⟨s, hs, rfl⟩
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    have hs1 := (Optimization.mem_hilbertSubdiff_iff).mp hs y
    have hsm : lam * ‖x‖ + ⟪lam • s, y - x⟫_ℝ ≤ lam * ‖y‖ := by
      rw [real_inner_smul_left]
      nlinarith [mul_le_mul_of_nonneg_left hs1 hlam]
    have hsq : (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y - x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      have h := norm_add_sq_real x (y - x)
      rw [add_sub_cancel] at h
      linarith [sq_nonneg ‖y - x‖]
    simp only [normL2BregmanObj_apply, inner_add_left]
    linarith

/-- `normL2BregmanObj lam` (`0 ≤ lam`) has a calm subdifferential everywhere. -/
theorem isSubdiffCalmAt_normL2BregmanObj {lam : ℝ} (hlam : 0 ≤ lam) (xHat : E) :
    IsSubdiffCalmAt (normL2BregmanObj lam) xHat := by
  classical
  by_cases hxHat : xHat = 0
  · subst hxHat
    refine ⟨1, one_pos, 1, one_pos, fun x _ xStar hxStar ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := (mem_hilbertSubdiff_normL2BregmanObj_iff hlam x xStar).mp hxStar
    have hs_bd := (mem_hilbertSubdiff_norm_iff x s).mp hs |>.1
    have hs0 : s ∈ Optimization.hilbertSubdiff (fun z : E ↦ ‖z‖) 0 :=
      (mem_hilbertSubdiff_norm_iff 0 s).mpr ⟨hs_bd, by simp⟩
    refine ⟨0 + lam • s,
      (mem_hilbertSubdiff_normL2BregmanObj_iff hlam 0 _).mpr ⟨s, hs0, rfl⟩, ?_⟩
    simp
  · have hxHat_pos : 0 < ‖xHat‖ := norm_pos_iff.mpr hxHat
    let δ : ℝ := ‖xHat‖ / 2
    have hδ_pos : 0 < δ := half_pos hxHat_pos
    refine ⟨δ, hδ_pos, 1 + 2 * lam / δ, by positivity, fun x hx xStar hxStar ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := (mem_hilbertSubdiff_normL2BregmanObj_iff hlam x xStar).mp hxStar
    have hx_ge : δ ≤ ‖x‖ := by
      have h := norm_sub_norm_le xHat x
      rw [norm_sub_rev] at h
      dsimp only [δ] at hx ⊢
      linarith
    have hx_pos : 0 < ‖x‖ := hδ_pos.trans_le hx_ge
    obtain ⟨hs_bd, hs_in⟩ := (mem_hilbertSubdiff_norm_iff x s).mp hs
    have hs_eq : s = ‖x‖⁻¹ • x := by
      have hsq : ‖s - ‖x‖⁻¹ • x‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), mul_pow, hs_in,
          inv_mul_cancel₀ hx_pos.ne', inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hx_pos).ne']
        have hss : ‖s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg s]
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
    let sHat : E := ‖xHat‖⁻¹ • xHat
    have hsHat_mem : sHat ∈ Optimization.hilbertSubdiff (fun z : E ↦ ‖z‖) xHat := by
      rw [mem_hilbertSubdiff_norm_iff]
      refine ⟨?_, ?_⟩
      · simp [sHat, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxHat_pos.le), hxHat_pos.ne']
      · dsimp only [sHat]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hxHat_pos.ne', one_mul]
    refine ⟨xHat + lam • sHat,
      (mem_hilbertSubdiff_normL2BregmanObj_iff hlam xHat _).mpr ⟨sHat, hsHat_mem, rfl⟩, ?_⟩
    have hrad := Optimization.norm_inv_norm_smul_sub_le (u := x) (v := xHat) hδ_pos hx_ge
      (by dsimp only [δ]; linarith)
    rw [← hs_eq] at hrad
    calc ‖(x + lam • s) - (xHat + lam • sHat)‖
        = ‖(x - xHat) + lam • (s - sHat)‖ := by congr 1; module
      _ ≤ ‖x - xHat‖ + ‖lam • (s - sHat)‖ := norm_add_le _ _
      _ = ‖x - xHat‖ + lam * ‖s - sHat‖ := by rw [norm_smul, Real.norm_of_nonneg hlam]
      _ ≤ ‖x - xHat‖ + lam * ((2 / δ) * ‖x - xHat‖) := by
          linarith [mul_le_mul_of_nonneg_left hrad hlam]
      _ = (1 + 2 * lam / δ) * ‖x - xHat‖ := by ring

/-- `normL2BregmanObj lam` (`0 ≤ lam`) has linearly growing subdifferentials. -/
theorem hasLinearSubdiffGrowth_normL2BregmanObj {lam : ℝ} (hlam : 0 ≤ lam) :
    HasLinearSubdiffGrowth (normL2BregmanObj lam : E → ℝ) := by
  refine ⟨1, zero_le_one, lam, hlam, fun x xStar hxStar ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := (mem_hilbertSubdiff_normL2BregmanObj_iff hlam x xStar).mp hxStar
  have hs_bd := (mem_hilbertSubdiff_norm_iff x s).mp hs |>.1
  calc ‖x + lam • s‖
      ≤ ‖x‖ + ‖lam • s‖ := norm_add_le _ _
    _ = ‖x‖ + lam * ‖s‖ := by rw [norm_smul, Real.norm_of_nonneg hlam]
    _ ≤ 1 * ‖x‖ + lam := by nlinarith

/-- **Invexity**: a differentiable function `g : E → ℝ` with gradient `grad` is invex if there
exists `η : E → E → E` such that `g y ≥ g z + ⟪grad z, η z y⟫_ℝ` for all `y, z : E`. Every
stationary point of an invex function is a global minimizer. -/
def IsInvex (g : E → ℝ) (grad : E → E) : Prop :=
  (∀ z : E, HasFDerivAt g (innerSL ℝ (grad z)) z) ∧
    ∃ η : E → E → E, ∀ y z : E, g z + ⟪grad z, η z y⟫_ℝ ≤ g y

/-- Every stationary point of an invex function is a global minimizer. -/
theorem IsInvex.isMinOn_of_grad_eq_zero {g : E → ℝ} {grad : E → E} (hg : IsInvex g grad)
    {z : E} (hz : grad z = 0) : IsMinOn g Set.univ z := by
  obtain ⟨_, η, hη⟩ := hg
  intro y _
  have h := hη y z
  rwa [hz, inner_zero_left, add_zero] at h

/-- `TauCeti.plNonconvexWitness` (`y ↦ y^2 + 3 sin^2(y)`) on `ℝ` is invex, nonconvex, and
satisfies the Polyak–Łojasiewicz inequality with constant `μ = 1 / 32`. -/
theorem isInvex_plNonconvexWitness :
    ¬ ConvexOn ℝ Set.univ TauCeti.plNonconvexWitness ∧
      IsInvex TauCeti.plNonconvexWitness (fun t : ℝ ↦ 2 * t + 3 * Real.sin (2 * t)) ∧
      IsPolyakLojasiewiczOn TauCeti.plNonconvexWitness (fun t : ℝ ↦ 2 * t + 3 * Real.sin (2 * t))
        Set.univ 0 (1 / 32) := by
  classical
  let g := TauCeti.plNonconvexWitness
  let grad : ℝ → ℝ := fun t ↦ 2 * t + 3 * Real.sin (2 * t)
  have hhd : ∀ z : ℝ, HasFDerivAt g (innerSL ℝ (grad z)) z := fun z ↦ by
    convert (TauCeti.hasDerivAt_plNonconvexWitness z).hasFDerivAt using 1
    ext
    simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, grad,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hstat : ∀ z : ℝ, grad z = 0 → z = 0 := fun z hz ↦ by
    dsimp only [grad] at hz
    by_contra hzn
    rcases lt_or_gt_of_ne hzn with hlt | hgt
    · have hneg : grad z < 0 := by
        by_cases hpi : 2 * z ≤ -Real.pi
        · have hbd : Real.sin (2 * z) ≤ 1 := Real.sin_le_one _
          linarith [Real.pi_gt_three]
        · have h2z_pos : -Real.pi < 2 * z := lt_of_not_ge hpi
          have hsin : Real.sin (2 * z) < 0 :=
            Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h2z_pos
          linarith
      linarith
    · by_cases hpi : Real.pi ≤ 2 * z
      · have hbd : -1 ≤ Real.sin (2 * z) := Real.neg_one_le_sin _
        linarith [Real.pi_gt_three]
      · have h2z_lt : 2 * z < Real.pi := lt_of_not_ge hpi
        have hsin : 0 < Real.sin (2 * z) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2z_lt
        linarith
  have hinvex : IsInvex g grad := by
    refine ⟨hhd, fun z y ↦ if grad z = 0 then 0 else (g y - g z) / grad z, fun y z ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]
    by_cases hz : grad z = 0
    · have hz0 : z = 0 := hstat z hz
      subst hz0
      have h0 : g 0 = 0 := TauCeti.plNonconvexWitness_zero
      have hy0 : 0 ≤ g y := TauCeti.isPolyakLojasiewicz_plNonconvexWitness.le_apply y
      simp only [hz, mul_zero, add_zero, h0, hy0]
    · split_ifs
      have hcalc : (g y - g z) / grad z * grad z = g y - g z := div_mul_cancel₀ _ hz
      linarith
  have hpl := TauCeti.isPolyakLojasiewicz_plNonconvexWitness
  refine ⟨TauCeti.not_convexOn_plNonconvexWitness, hinvex,
    hpl.pos, ⟨0, Set.mem_univ 0, TauCeti.plNonconvexWitness_zero⟩,
    fun y _ ↦ hpl.le_apply y, hhd, fun y _ ↦ ?_⟩
  have hle := hpl.two_mul_sub_le_norm_sq y
  linarith

/-- Non-strong-convexity of the sparse dual objective: for `0 < lam` and `0 < m`, the dual
function `y ↦ (1 / 2) ‖S_lam(Aᵀ y)‖₂² - ⟪b, y⟫_ℝ` is NOT strongly convex with any modulus
`μ > 0` (it is affine on a neighborhood of the origin). -/
theorem not_strongConvexOn_sparseDual {m n : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (hμ : 0 < μ) :
    ¬ StrongConvexOn Set.univ μ (fun y : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2 : ℝ) * ‖EuclideanSpace.softThreshold lam
        (A.toEuclideanLin.adjoint y)‖ ^ 2 - ⟪b, y⟫_ℝ) := by
  intro hsc
  let Aadj : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n) A).adjoint.toContinuousLinearMap
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let ε : ℝ := lam / (2 * (‖Aadj‖ + 1))
  have hε : 0 < ε := by positivity
  let u : EuclideanSpace ℝ (Fin m) := ε • e₀
  let v : EuclideanSpace ℝ (Fin m) := (-ε) • e₀
  have h_zero : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ε →
      EuclideanSpace.softThreshold lam ((Matrix.toEuclideanLin A).adjoint w) = 0 := fun w hw ↦ by
    rw [EuclideanSpace.softThreshold_eq_zero_iff hlam.le]
    intro j
    have hj : |Aadj w j| ≤ ‖Aadj w‖ := PiLp.norm_apply_le (Aadj w) j
    have hop : ‖Aadj w‖ ≤ ‖Aadj‖ * ‖w‖ := Aadj.le_opNorm w
    have hmul : ‖Aadj‖ * ‖w‖ ≤ ‖Aadj‖ * ε := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    have hle : ‖Aadj‖ * ε ≤ lam / 2 := by
      calc ‖Aadj‖ * ε
          = (lam / 2) * (‖Aadj‖ / (‖Aadj‖ + 1)) := by
            dsimp only [ε]
            field_simp [show (‖Aadj‖ + 1 : ℝ) ≠ 0 by positivity]
        _ ≤ (lam / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity : 0 < ‖Aadj‖ + 1)).mpr (by linarith)) (by positivity)
        _ = lam / 2 := mul_one _
    exact hj.trans (hop.trans (hmul.trans (hle.trans (half_le_self hlam.le))))
  have hcomb := hsc.2 (Set.mem_univ u) (Set.mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hcomb
  have hu_norm : ‖u‖ ≤ ε := by
    simp [u, norm_smul, Real.norm_of_nonneg hε.le, he₀]
  have hv_norm : ‖v‖ ≤ ε := by
    simp [v, norm_smul, Real.norm_of_nonneg hε.le, he₀]
  have huv_eq : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = 0 := by
    dsimp only [u, v]; module
  have huv_diff : u - v = (2 * ε) • e₀ := by
    dsimp only [u, v]; module
  have h0_val : EuclideanSpace.softThreshold lam ((Matrix.toEuclideanLin A).adjoint 0) = 0 := by
    rw [map_zero, EuclideanSpace.softThreshold_zero_right_of_nonneg hlam.le]
  rw [huv_eq, h0_val, h_zero u hu_norm, h_zero v hv_norm, norm_zero, zero_pow two_ne_zero,
    mul_zero, zero_sub, inner_zero_right, neg_zero, huv_diff, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ε), he₀, mul_one] at hcomb
  simp only [smul_eq_mul, zero_sub] at hcomb
  have hinner_comb : (1 / 2 : ℝ) * (-⟪b, u⟫_ℝ) + (1 / 2 : ℝ) * (-⟪b, v⟫_ℝ) = 0 := by
    dsimp only [u, v]
    rw [inner_smul_right, inner_smul_right]
    ring
  rw [hinner_comb] at hcomb
  have hpos : 0 < (1 / 2 : ℝ) * (1 / 2) * (μ / 2) * (2 * ε) ^ 2 := by positivity
  linarith

end RegularityConditions

end Papers.arxiv_2310_17338
