module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kamiar Asgari, Michael J. Neely,
"Nonsmooth Projection-Free Optimization with Functional Constraints", arXiv:2311.11180,
https://arxiv.org/abs/2311.11180. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Optimization.NonsmoothOptimization.ConvexMcShane
public import Papers.arxiv_2311_11180.Algorithm

import PaperLib.Optimization.Minimax.CompactDanskinSubdiff

/-!
# Nonsmooth Projection-Free Optimization with Functional Constraints: Lipschitz Bounds & Separation

This module formalizes Section 2, Section 2.1, Appendix A (proof of Lemma 1), and Appendix A.1
(Remark 3) of Kamiar Asgari and Michael J. Neely, *Nonsmooth Projection-Free Optimization with
Functional Constraints* (`arXiv:2311.11180`):

1. **Second-moment subgradient norm bounds and Lipschitz continuity** (Lemma 1): Jensen's
   inequality for Bochner integrals together with variance nonnegativity gives `‖∫ s ∂P‖ ≤ L` from
   `∫ ‖s‖ ^ 2 ∂P ≤ L ^ 2` (and from the conditional-expectation bound
   `P[‖s‖ ^ 2 | m] ≤ᵐ[P] L ^ 2`), establishing `L`-Lipschitz continuity of `f`, `G_i`-Lipschitz
   continuity of `h_i`, and `G`-Lipschitz continuity of the stacked constraint map `vecEval h` on
   `Y` under stochastic subgradient bounds.
2. **Equivalence of (P1) and separated problem (P2)** (Section 2.1): when `X ⊆ Y`, `xStar` is an
   optimal solution of the original constrained problem if and only if `(xStar, xStar)` minimizes
   `(x, y) ↦ f y` subject to `x ∈ X`, `y ∈ Y`, `x = y`, and `h i y ≤ 0`.
3. **Separated Lagrange multipliers via convex McShane–Whitney extension** (Lemma 2): given a
   Lagrange multiplier `μ` for (P1) at an optimal solution `xStar`, the Lagrangian
   `lagrangianObj f h μ x = f x + ∑ i, μ i * h i x` achieves its minimum over `X` at `xStar`
   with complementary slackness `∑ i, μ i * h i xStar = 0`. Extending `f` and `h_i` globally via
   `NonsmoothOptimization.convexMcShaneExtension` and applying Pshenichnyi–Rockafellar constrained
   optimality together with Moreau–Rockafellar weighted-sum calculus yields `lam : V` satisfying
   `IsSeparatedLagrangeMultiplier X Y f h (f xStar) μ lam` and
   `‖lam‖ ≤ L + G * ‖WithLp.toLp 2 μ‖` (with a direct corollary under stochastic subgradient
   bounds).
4. **Optimal constraint norm bound** (Remark 3): if no constraint `h_i` is strictly negative on
   all of `X`, then `‖vecEval h xStar‖ ≤ G * D`.

## Main declarations

- **Integral & conditional-expectation norm bounds**: `norm_integral_le_of_integral_norm_sq_le`,
  `norm_integral_le_of_condExp_norm_sq_le`, `norm_integral_le_of_ae_norm_le`.
- **Lipschitz continuity from stochastic subgradients (Lemma 1)**: `abs_f_sub_le_of_stochSubgrad`,
  `abs_hi_sub_le_of_stochSubgrad`, `norm_vecEval_sub_le_of_lipschitz`,
  `norm_vecEval_sub_le_of_stochSubgrad`.
- **Problem separation equivalence**: `IsSeparatedFeasible`, `isSeparatedFeasible_def`,
  `isSeparatedFeasible_iff`, `isOptimalSolution_iff_separated`.
- **Lagrangian & separated Lagrange multipliers (Lemma 2)**: `lagrangianObj`, `lagrangianObj_def`,
  `lagrangianObj_eq_and_compl_slackness`, `exists_separatedLagrangeMultiplier`,
  `exists_separatedLagrangeMultiplier_of_stochSubgrad`.
- **Optimal constraint norm bound (Remark 3)**: `norm_vecEval_opt_le_mul_diam`.

## Source correspondence

Anchored to `sn-article.tex`:
- `\label{assum:SFO}`, `\label{lem:h_lip}` (lines 518–569, 1684–1756):
  `norm_integral_le_of_integral_norm_sq_le`, `norm_integral_le_of_condExp_norm_sq_le`,
  `norm_integral_le_of_ae_norm_le`, `abs_f_sub_le_of_stochSubgrad`,
  `abs_hi_sub_le_of_stochSubgrad`, `norm_vecEval_sub_le_of_lipschitz`,
  `norm_vecEval_sub_le_of_stochSubgrad`.
- `\label{eq:problem2}`, `\label{eq:problem3}` (lines 575–590): `IsSeparatedFeasible`,
  `isOptimalSolution_iff_separated`.
- `\label{eq:v-def}`, `\label{eq:lambda<}` (lines 593–697): `lagrangianObj`,
  `lagrangianObj_eq_and_compl_slackness`, `exists_separatedLagrangeMultiplier`,
  `exists_separatedLagrangeMultiplier_of_stochSubgrad`.
- Remark 3 (Appendix A.1, lines 2529–2555): `norm_vecEval_opt_le_mul_diam`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11180

open MeasureTheory Optimization
open scoped InnerProductSpace

section McShanePrivateHelpers

private lemma mcShane_sub_mul_le {E : Type*} [NormedAddCommGroup E] {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {w u : E} (hw : w ∈ Y) (hu : u ∈ Y) (x : E) :
    f w - L * ‖x - w‖ ≤ f u + L * ‖x - u‖ := by
  have h1 : f w - f u ≤ L * ‖w - u‖ := (le_abs_self _).trans (hlip w hw u hu)
  have h2 : ‖w - u‖ ≤ ‖x - w‖ + ‖x - u‖ := by
    calc ‖w - u‖ = ‖(x - u) - (x - w)‖ := by congr 1; abel
      _ ≤ ‖x - u‖ + ‖x - w‖ := norm_sub_le _ _
      _ = ‖x - w‖ + ‖x - u‖ := add_comm _ _
  nlinarith

private lemma mcShane_le {E : Type*} [NormedAddCommGroup E] {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {w : E} (hw : w ∈ Y) (x : E) :
    NonsmoothOptimization.convexMcShaneExtension Y L f x ≤ f w + L * ‖x - w‖ := by
  rw [NonsmoothOptimization.convexMcShaneExtension_def]
  refine csInf_le ⟨f w - L * ‖x - w‖, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact mcShane_sub_mul_le hL hlip hw hu x

private lemma mcShane_eq_of_mem {E : Type*} [NormedAddCommGroup E] {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {x : E} (hx : x ∈ Y) :
    NonsmoothOptimization.convexMcShaneExtension Y L f x = f x := by
  refine le_antisymm (by simpa using mcShane_le hL hlip hx x) ?_
  rw [NonsmoothOptimization.convexMcShaneExtension_def]
  refine le_csInf (Set.Nonempty.image _ ⟨x, hx⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  simpa using mcShane_sub_mul_le hL hlip hx hu x

private lemma mcShane_abs_sub_le {E : Type*} [NormedAddCommGroup E] {Y : Set E} {L : ℝ}
    {f : E → ℝ} (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) (x y : E) :
    |NonsmoothOptimization.convexMcShaneExtension Y L f x -
      NonsmoothOptimization.convexMcShaneExtension Y L f y| ≤ L * ‖x - y‖ := by
  have hsub : ∀ a b : E,
      NonsmoothOptimization.convexMcShaneExtension Y L f a -
        NonsmoothOptimization.convexMcShaneExtension Y L f b ≤ L * ‖a - b‖ := fun a b ↦ by
    have hle : NonsmoothOptimization.convexMcShaneExtension Y L f a - L * ‖a - b‖ ≤
        NonsmoothOptimization.convexMcShaneExtension Y L f b := by
      rw [NonsmoothOptimization.convexMcShaneExtension_def Y L f b]
      refine le_csInf (hYne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have h1 := mcShane_le hL hlip hw a
      have h2 : ‖a - w‖ ≤ ‖a - b‖ + ‖b - w‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - w)
      nlinarith
    linarith
  refine abs_le.mpr ⟨?_, hsub x y⟩
  have hsym := hsub y x
  rw [norm_sub_rev] at hsym; linarith

private lemma mcShane_lipschitzWith {E : Type*} [NormedAddCommGroup E] {Y : Set E} {L : ℝ}
    {f : E → ℝ} (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) :
    LipschitzWith ⟨L, hL⟩ (NonsmoothOptimization.convexMcShaneExtension Y L f) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact mcShane_abs_sub_le hYne hL hlip x y

private lemma mcShane_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Set E} {L : ℝ} {f : E → ℝ} (hY : Convex ℝ Y) (hYne : Y.Nonempty)
    (hf : ConvexOn ℝ Y f) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) (hL : 0 ≤ L) :
    ConvexOn ℝ Set.univ (NonsmoothOptimization.convexMcShaneExtension Y L f) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases ha0 : a = 0
  · simp [ha0, show b = 1 by linarith]
  by_cases hb0 : b = 0
  · simp [show a = 1 by linarith, hb0]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hpair : ∀ w₁ ∈ Y, ∀ w₂ ∈ Y,
      NonsmoothOptimization.convexMcShaneExtension Y L f (a • x₁ + b • x₂) ≤
        a * (f w₁ + L * ‖x₁ - w₁‖) + b * (f w₂ + L * ‖x₂ - w₂‖) := by
    intro w₁ hw₁ w₂ hw₂
    have hle := mcShane_le hL hlip (hY hw₁ hw₂ ha hb hab) (a • x₁ + b • x₂)
    have hf_conv : f (a • w₁ + b • w₂) ≤ a * f w₁ + b * f w₂ := by
      simpa only [smul_eq_mul] using hf.2 hw₁ hw₂ ha hb hab
    have hnorm : ‖(a • x₁ + b • x₂) - (a • w₁ + b • w₂)‖ ≤ a * ‖x₁ - w₁‖ + b * ‖x₂ - w₂‖ := by
      calc ‖(a • x₁ + b • x₂) - (a • w₁ + b • w₂)‖
          = ‖a • (x₁ - w₁) + b • (x₂ - w₂)‖ := by congr 1; module
        _ ≤ ‖a • (x₁ - w₁)‖ + ‖b • (x₂ - w₂)‖ := norm_add_le _ _
        _ = a * ‖x₁ - w₁‖ + b * ‖x₂ - w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith
  have hfinal : (NonsmoothOptimization.convexMcShaneExtension Y L f (a • x₁ + b • x₂) -
      b * NonsmoothOptimization.convexMcShaneExtension Y L f x₂) / a ≤
      NonsmoothOptimization.convexMcShaneExtension Y L f x₁ := by
    rw [NonsmoothOptimization.convexMcShaneExtension_def Y L f x₁]
    refine le_csInf (hYne.image _) ?_
    rintro _ ⟨w₁, hw₁, rfl⟩
    dsimp only
    have hstep2 : (NonsmoothOptimization.convexMcShaneExtension Y L f (a • x₁ + b • x₂) -
        a * (f w₁ + L * ‖x₁ - w₁‖)) / b ≤
        NonsmoothOptimization.convexMcShaneExtension Y L f x₂ := by
      rw [NonsmoothOptimization.convexMcShaneExtension_def Y L f x₂]
      refine le_csInf (hYne.image _) ?_
      rintro _ ⟨w₂, hw₂, rfl⟩
      dsimp only; rw [div_le_iff₀ hb_pos]; linarith [hpair w₁ hw₁ w₂ hw₂]
    rw [div_le_iff₀ hb_pos] at hstep2
    rw [div_le_iff₀ ha_pos]; linarith
  rw [div_le_iff₀ ha_pos] at hfinal; linarith

private lemma norm_le_of_mem_hilbertSubdiff_mcShane {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Y : Set H} {L : ℝ} {f : H → ℝ} (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {x s : H} (hs : s ∈ hilbertSubdiff (NonsmoothOptimization.convexMcShaneExtension Y L f) x) :
    ‖s‖ ≤ L := by
  have hsub := (mem_hilbertSubdiff_iff.mp hs) (x + s)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
  have hlip' := (le_abs_self _).trans (mcShane_abs_sub_le hYne hL hlip (x + s) x)
  rw [add_sub_cancel_left] at hlip'
  have hsq : ‖s‖ * ‖s‖ ≤ L * ‖s‖ := by nlinarith [sq ‖s‖]
  by_cases h0 : ‖s‖ = 0
  · linarith
  · exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg s) (Ne.symm h0))

private lemma abs_sub_le_of_forall_mem_hilbertSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Y : Set H} {L : ℝ} {f : H → ℝ}
    (hsub : ∀ x ∈ Y, ∃ s ∈ hilbertSubdiff f x, ‖s‖ ≤ L)
    {x y : H} (hx : x ∈ Y) (hy : y ∈ Y) :
    |f x - f y| ≤ L * ‖x - y‖ := by
  have hone : ∀ {u v : H}, u ∈ Y → f u - f v ≤ L * ‖u - v‖ := fun {u v} hu ↦ by
    obtain ⟨s, hs_mem, hs_norm⟩ := hsub u hu
    have hle := (mem_hilbertSubdiff_iff.mp hs_mem) v
    have hcs := real_inner_le_norm s (u - v)
    have hneg : ⟪s, v - u⟫_ℝ = -⟪s, u - v⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hmul := mul_le_mul_of_nonneg_right hs_norm (norm_nonneg (u - v))
    linarith
  refine abs_le.mpr ⟨?_, hone hx⟩
  have h2 := hone (v := x) hy; rw [norm_sub_rev] at h2; linarith

end McShanePrivateHelpers

/-! ### Moment and conditional-expectation norm bounds -/

section MomentBounds

variable {Ω V : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a probability space, if `s ∈ L²(P)` has second moment `∫ ‖s‖ ^ 2 ∂P ≤ L ^ 2` with `0 ≤ L`,
then `‖∫ s ∂P‖ ≤ L`. -/
theorem norm_integral_le_of_integral_norm_sq_le [IsProbabilityMeasure P] {s : Ω → V} {L : ℝ}
    (hs : MemLp s 2 P) (hL : 0 ≤ L) (hmom : ∫ ω, ‖s ω‖ ^ 2 ∂P ≤ L ^ 2) :
    ‖∫ ω, s ω ∂P‖ ≤ L := by
  have h1 : ‖∫ ω, s ω ∂P‖ ≤ ∫ ω, ‖s ω‖ ∂P := norm_integral_le_integral_norm s
  set c : ℝ := ∫ ω, ‖s ω‖ ∂P
  have hnorm_int : Integrable (fun ω ↦ ‖s ω‖) P := (hs.integrable one_le_two).norm
  have hsq_int : Integrable (fun ω ↦ ‖s ω‖ ^ 2) P := hs.integrable_norm_pow two_ne_zero
  have hvar : 0 ≤ ∫ ω, (‖s ω‖ - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun ω ↦ ‖s ω‖ ^ 2 - (2 * c) * ‖s ω‖) P :=
    hsq_int.sub (hnorm_int.const_mul (2 * c))
  have hexp : (fun ω ↦ (‖s ω‖ - c) ^ 2) = fun ω ↦ (‖s ω‖ ^ 2 - (2 * c) * ‖s ω‖) + c ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
    integral_sub hsq_int (hnorm_int.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hvar
  have hc_nonneg : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  have hc_sq : c ^ 2 ≤ L ^ 2 := by linarith
  have hc_le : c ≤ L := by nlinarith
  exact le_trans h1 hc_le

/-- On a probability space, if `s ∈ L²(P)` satisfies the conditional second-moment bound
`P[fun ω ↦ ‖s ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ L ^ 2` (`m ≤ m₀`, `0 ≤ L`), then
`‖∫ ω, P[s | m] ω ∂P‖ ≤ L`. -/
theorem norm_integral_le_of_condExp_norm_sq_le [CompleteSpace V] [IsProbabilityMeasure P]
    (hm : m ≤ m₀) {s : Ω → V} {L : ℝ} (hs : MemLp s 2 P) (hL : 0 ≤ L)
    (hcond : P[fun ω ↦ ‖s ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ L ^ 2) :
    ‖∫ ω, P[s | m] ω ∂P‖ ≤ L := by
  rw [integral_condExp hm]
  exact norm_integral_le_of_integral_norm_sq_le hs hL
    (integral_norm_sq_le_of_condExp_le hm hcond)

/-- On a probability space, if `g` is integrable and satisfies `‖g ω‖ ≤ G` almost everywhere,
then `‖∫ ω, g ω ∂P‖ ≤ G`. -/
theorem norm_integral_le_of_ae_norm_le [IsProbabilityMeasure P] {g : Ω → V} {G : ℝ}
    (hg : Integrable g P) (hbound : ∀ᵐ ω ∂P, ‖g ω‖ ≤ G) :
    ‖∫ ω, g ω ∂P‖ ≤ G := by
  calc ‖∫ ω, g ω ∂P‖
      ≤ ∫ ω, ‖g ω‖ ∂P := norm_integral_le_integral_norm g
    _ ≤ ∫ _ω, G ∂P := integral_mono_ae hg.norm (integrable_const G) hbound
    _ = G := by simp

end MomentBounds

/-! ### Lipschitz continuity from stochastic subgradient bounds (Lemma 1) -/

section LipschitzFromSubgradient

variable {Ω V : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma mem_hilbertSubdiff_integral_of_ae {f : V → ℝ} {x : V} {ξ : Ω → V}
    [IsProbabilityMeasure P] (hξ : Integrable ξ P)
    (hsub : ∀ᵐ ω ∂P, ξ ω ∈ hilbertSubdiff f x) :
    (∫ ω, ξ ω ∂P) ∈ hilbertSubdiff f x := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  let φ : V →L[ℝ] ℝ := innerSL ℝ (y - x)
  have hcomm : ∀ v : V, ⟪v, y - x⟫_ℝ = φ v := fun v ↦ by
    rw [real_inner_comm (y - x) v]
    rfl
  have hinner : ⟪∫ ω, ξ ω ∂P, y - x⟫_ℝ = ∫ ω, ⟪ξ ω, y - x⟫_ℝ ∂P := by
    rw [hcomm (∫ ω, ξ ω ∂P), ← φ.integral_comp_comm hξ]
    exact integral_congr_ae (ae_of_all P fun ω ↦ (hcomm (ξ ω)).symm)
  have hint_inner : Integrable (fun ω ↦ ⟪ξ ω, y - x⟫_ℝ) P := by
    have heq : (fun ω ↦ ⟪ξ ω, y - x⟫_ℝ) = fun ω ↦ φ (ξ ω) := funext fun ω ↦ hcomm (ξ ω)
    rw [heq]
    exact φ.integrable_comp hξ
  have hae : (fun ω ↦ f x + ⟪ξ ω, y - x⟫_ℝ) ≤ᵐ[P] fun _ ↦ f y := by
    filter_upwards [hsub] with ω hω
    exact (mem_hilbertSubdiff_iff.mp hω) y
  have hint_sum : Integrable (fun ω ↦ f x + ⟪ξ ω, y - x⟫_ℝ) P :=
    (integrable_const (f x)).add hint_inner
  have hle := integral_mono_ae hint_sum (integrable_const (f y)) hae
  rw [integral_add (integrable_const (f x)) hint_inner, integral_const, integral_const,
    probReal_univ, one_smul, one_smul, ← hinner] at hle
  exact hle

/-- **Lemma 1 (objective Lipschitz continuity)**: if at every `x ∈ Y` there is a sub-σ-algebra
`m ≤ m₀` and an `L²(P)` stochastic subgradient `s_x` satisfying
`P[s_x | m] ω ∈ hilbertSubdiff f x` a.e. and `P[‖s_x‖ ^ 2 | m] ≤ᵐ[P] L ^ 2` (`0 ≤ L`), then `f`
is `L`-Lipschitz on `Y`. -/
theorem abs_f_sub_le_of_stochSubgrad [IsProbabilityMeasure P] {Y : Set V} {f : V → ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hSFO : ∀ x ∈ Y, ∃ (m : MeasurableSpace Ω) (_ : m ≤ m₀) (s : Ω → V),
      MemLp s 2 P ∧
      (∀ᵐ ω ∂P, P[s | m] ω ∈ hilbertSubdiff f x) ∧
      P[fun ω ↦ ‖s ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ L ^ 2)
    {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) :
    |f x - f y| ≤ L * ‖x - y‖ := by
  refine abs_sub_le_of_forall_mem_hilbertSubdiff (fun z hz ↦ ?_) hx hy
  obtain ⟨m, hm, s, hs_lp, hs_sub, hs_mom⟩ := hSFO z hz
  exact ⟨∫ ω, P[s | m] ω ∂P,
    mem_hilbertSubdiff_integral_of_ae integrable_condExp hs_sub,
    norm_integral_le_of_condExp_norm_sq_le hm hs_lp hL hs_mom⟩

/-- **Lemma 1 (component constraint Lipschitz continuity)**: if at every `x ∈ Y` there is a
sub-σ-algebra `m ≤ m₀` and an integrable stochastic subgradient `g_x` satisfying
`P[g_x | m] ω ∈ hilbertSubdiff (h i) x` a.e. and `‖g_x ω‖ ≤ Gi i` a.e., then `h i` is
`Gi i`-Lipschitz on `Y`. -/
theorem abs_hi_sub_le_of_stochSubgrad [IsProbabilityMeasure P] {k : ℕ} {Y : Set V}
    {h : Fin k → V → ℝ} {Gi : Fin k → ℝ} (i : Fin k)
    (hSFO : ∀ x ∈ Y, ∃ (m : MeasurableSpace Ω) (_ : m ≤ m₀) (g : Ω → V),
      Integrable g P ∧
      (∀ᵐ ω ∂P, P[g | m] ω ∈ hilbertSubdiff (h i) x) ∧
      ∀ᵐ ω ∂P, ‖g ω‖ ≤ Gi i)
    {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) :
    |h i x - h i y| ≤ Gi i * ‖x - y‖ := by
  refine abs_sub_le_of_forall_mem_hilbertSubdiff (fun z hz ↦ ?_) hx hy
  obtain ⟨m, hm, g, hg_int, hg_sub, hg_bound⟩ := hSFO z hz
  refine ⟨∫ ω, P[g | m] ω ∂P, mem_hilbertSubdiff_integral_of_ae integrable_condExp hg_sub, ?_⟩
  rw [integral_condExp hm]
  exact norm_integral_le_of_ae_norm_le hg_int hg_bound

end LipschitzFromSubgradient

section StackedLipschitz

variable {V : Type*} [NormedAddCommGroup V]

/-- Stacked constraint Lipschitz bound: if each `h i` is `Gi i`-Lipschitz on `Y` with
`∑ i, (Gi i) ^ 2 ≤ G ^ 2` (`0 ≤ G`), then `vecEval h` is `G`-Lipschitz on `Y`. -/
theorem norm_vecEval_sub_le_of_lipschitz {k : ℕ} {Y : Set V} {h : Fin k → V → ℝ}
    {Gi : Fin k → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hGi_lip : ∀ i : Fin k, ∀ u ∈ Y, ∀ v ∈ Y, |h i u - h i v| ≤ Gi i * ‖u - v‖)
    (hsum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) :
    ‖vecEval h x - vecEval h y‖ ≤ G * ‖x - y‖ := by
  have hsq : ‖vecEval h x - vecEval h y‖ ^ 2 ≤ (G * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin k, ‖(vecEval h x - vecEval h y) i‖ ^ 2 ≤
        (Gi i) ^ 2 * ‖x - y‖ ^ 2 := fun i ↦ by
      have hi := hGi_lip i x hx y hy
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hi 2
      simpa only [PiLp.sub_apply, vecEval_apply, Real.norm_eq_abs, mul_pow] using hpow
    calc ∑ i : Fin k, ‖(vecEval h x - vecEval h y) i‖ ^ 2
        ≤ ∑ i : Fin k, (Gi i) ^ 2 * ‖x - y‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : Fin k, (Gi i) ^ 2) * ‖x - y‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ G ^ 2 * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
      _ = (G * ‖x - y‖) ^ 2 := (mul_pow G ‖x - y‖ 2).symm
  nlinarith [norm_nonneg (vecEval h x - vecEval h y), mul_nonneg hG (norm_nonneg (x - y))]

end StackedLipschitz

section VectorLipschitzFromSubgradient

variable {Ω V : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Lemma 1 (vector constraint Lipschitz continuity)**: if at every `x ∈ Y` and every `i : Fin k`
there is an integrable stochastic subgradient `g_i` with `P[g_i | m] ω ∈ hilbertSubdiff (h i) x`
a.e. and `‖g_i ω‖ ≤ Gi i` a.e., and `∑ i, (Gi i) ^ 2 ≤ G ^ 2` (`0 ≤ G`), then `vecEval h` is
`G`-Lipschitz on `Y`. -/
theorem norm_vecEval_sub_le_of_stochSubgrad [IsProbabilityMeasure P] {k : ℕ} {Y : Set V}
    {h : Fin k → V → ℝ} {Gi : Fin k → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hSFO : ∀ i : Fin k, ∀ x ∈ Y, ∃ (m : MeasurableSpace Ω) (_ : m ≤ m₀) (g : Ω → V),
      Integrable g P ∧
      (∀ᵐ ω ∂P, P[g | m] ω ∈ hilbertSubdiff (h i) x) ∧
      ∀ᵐ ω ∂P, ‖g ω‖ ≤ Gi i)
    (hsum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) :
    ‖vecEval h x - vecEval h y‖ ≤ G * ‖x - y‖ :=
  norm_vecEval_sub_le_of_lipschitz hG
    (fun i _ hu _ hv ↦ abs_hi_sub_le_of_stochSubgrad i (hSFO i) hu hv) hsum hx hy

end VectorLipschitzFromSubgradient

/-! ### Equivalence of (P1) and separated problem (P2) -/

section ProblemSeparation

variable {V : Type*} {k : ℕ}

/-- Feasible set predicate for the separated problem (P2) over `V × V`:
`p.1 ∈ X`, `p.2 ∈ Y`, `p.2 = p.1`, and `h i p.2 ≤ 0` for all `i : Fin k`. -/
def IsSeparatedFeasible (X Y : Set V) (h : Fin k → V → ℝ) (p : V × V) : Prop :=
  p.1 ∈ X ∧ p.2 ∈ Y ∧ p.2 = p.1 ∧ ∀ i : Fin k, h i p.2 ≤ 0

/-- Definitional unfolding of `IsSeparatedFeasible`. -/
theorem isSeparatedFeasible_def (X Y : Set V) (h : Fin k → V → ℝ) (p : V × V) :
    IsSeparatedFeasible X Y h p =
      (p.1 ∈ X ∧ p.2 ∈ Y ∧ p.2 = p.1 ∧ ∀ i : Fin k, h i p.2 ≤ 0) := rfl

@[simp, grind =] theorem isSeparatedFeasible_iff (X Y : Set V) (h : Fin k → V → ℝ) (p : V × V) :
    IsSeparatedFeasible X Y h p ↔
      p.1 ∈ X ∧ p.2 ∈ Y ∧ p.2 = p.1 ∧ ∀ i : Fin k, h i p.2 ≤ 0 := Iff.rfl

/-- Equivalence of (P1) and the separated problem (P2): when `X ⊆ Y`, `xStar` is an optimal
solution of (P1) if and only if `(xStar, xStar)` minimizes `(x, y) ↦ f y` over all separated
feasible pairs. -/
theorem isOptimalSolution_iff_separated {X Y : Set V} (hXY : X ⊆ Y) {f : V → ℝ}
    {h : Fin k → V → ℝ} {xStar : V} :
    IsOptimalSolution X f h xStar ↔
      IsSeparatedFeasible X Y h (xStar, xStar) ∧
        ∀ p : V × V, IsSeparatedFeasible X Y h p → f xStar ≤ f p.2 := by
  constructor
  · rintro ⟨⟨hxX, hxh⟩, hmin⟩
    refine ⟨⟨hxX, hXY hxX, rfl, hxh⟩, fun ⟨x, y⟩ ⟨hx', _, hyx, hyh⟩ ↦ ?_⟩
    dsimp only at hx' hyx hyh ⊢
    rw [hyx] at hyh ⊢
    exact hmin x ⟨hx', hyh⟩
  · rintro ⟨⟨hxX, _, _, hxh⟩, hmin⟩
    exact ⟨⟨hxX, hxh⟩, fun x ⟨hx', hxh'⟩ ↦ hmin (x, x) ⟨hx', hXY hx', rfl, hxh'⟩⟩

end ProblemSeparation

/-! ### Lagrangian and separated Lagrange multipliers (Lemma 2) -/

section LagrangeMultipliers

variable {V : Type*} {k : ℕ}

/-- Lagrangian objective `v(x) = f(x) + ∑ i, μ_i * h_i(x)` associated with a Lagrange multiplier
`μ : Fin k → ℝ` for problem (P1). -/
def lagrangianObj (f : V → ℝ) (h : Fin k → V → ℝ) (μ : Fin k → ℝ) (x : V) : ℝ :=
  f x + ∑ i : Fin k, μ i * h i x

/-- Definitional unfolding of `lagrangianObj`. -/
theorem lagrangianObj_def (f : V → ℝ) (h : Fin k → V → ℝ) (μ : Fin k → ℝ) (x : V) :
    lagrangianObj f h μ x = f x + ∑ i : Fin k, μ i * h i x := rfl

/-- At an optimal solution `xStar` with Lagrange multiplier `μ`, we have `v(xStar) = f(xStar)`,
complementary slackness `∑ i, μ_i * h_i(xStar) = 0`, and `xStar` minimizes `lagrangianObj f h μ`
over `X`. -/
theorem lagrangianObj_eq_and_compl_slackness {X : Set V} {f : V → ℝ} {h : Fin k → V → ℝ}
    {xStar : V} {μ : Fin k → ℝ} (hμ : IsLagrangeMultiplier X f h (f xStar) μ)
    (hx : IsOptimalSolution X f h xStar) :
    lagrangianObj f h μ xStar = f xStar ∧
      ∑ i : Fin k, μ i * h i xStar = 0 ∧
      IsMinOn (lagrangianObj f h μ) X xStar := by
  have hcs := hμ.sum_mul_h_eq_zero_of_isOptimalSolution hx
  have hvx : lagrangianObj f h μ xStar = f xStar := by
    rw [lagrangianObj_def, hcs, add_zero]
  refine ⟨hvx, hcs, isMinOn_iff.mpr fun x hxX ↦ ?_⟩
  rw [hvx, lagrangianObj_def]
  exact hμ.2 x hxX

end LagrangeMultipliers

section SeparatedMultiplierExistence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {k : ℕ}

/-- **Lemma 2 (Separated Lagrange Multipliers)**: on a real Hilbert space, suppose `X ⊆ Y` are
convex sets, `f` and each `h i` are convex on `Y`, `f` is `L`-Lipschitz on `Y` (`0 ≤ L`), each
`h i` is `Gi i`-Lipschitz on `Y` (`0 ≤ Gi i`) with `∑ i, (Gi i) ^ 2 ≤ G ^ 2` (`0 ≤ G`), `xStar`
is an optimal solution of (P1), and `μ` is a Lagrange multiplier for (P1) at `f xStar`. Then there
exists `lam : V` such that `(μ, lam)` is a separated Lagrange multiplier for (P2) and
`‖lam‖ ≤ L + G * ‖WithLp.toLp 2 μ‖`. -/
theorem exists_separatedLagrangeMultiplier {X Y : Set V} {f : V → ℝ} {h : Fin k → V → ℝ}
    {L G : ℝ} {Gi : Fin k → ℝ} {xStar : V} {μ : Fin k → ℝ}
    (hXY : X ⊆ Y) (hX : Convex ℝ X) (hY : Convex ℝ Y)
    (hf_conv : ConvexOn ℝ Y f) (hh_conv : ∀ i : Fin k, ConvexOn ℝ Y (h i))
    (hL : 0 ≤ L) (hGi : ∀ i : Fin k, 0 ≤ Gi i) (hG : 0 ≤ G)
    (hf_lip : ∀ u ∈ Y, ∀ v ∈ Y, |f u - f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ Y, ∀ v ∈ Y, |h i u - h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    (hxOpt : IsOptimalSolution X f h xStar)
    (hμ : IsLagrangeMultiplier X f h (f xStar) μ) :
    ∃ lam : V, IsSeparatedLagrangeMultiplier X Y f h (f xStar) μ lam ∧
      ‖lam‖ ≤ L + G * ‖WithLp.toLp 2 μ‖ := by
  have hxX : xStar ∈ X := hxOpt.1.1
  have hYne : Y.Nonempty := ⟨xStar, hXY hxX⟩
  let fTilde : V → ℝ := NonsmoothOptimization.convexMcShaneExtension Y L f
  let hTilde : Fin k → V → ℝ :=
    fun i ↦ NonsmoothOptimization.convexMcShaneExtension Y (Gi i) (h i)
  let wTilde : V → ℝ := fun x ↦ ∑ i : Fin k, μ i * hTilde i x
  let vTilde : V → ℝ := fun x ↦ fTilde x + wTilde x
  have hfT_eq : ∀ u ∈ Y, fTilde u = f u := fun _ hu ↦
    mcShane_eq_of_mem hL hf_lip hu
  have hhT_eq : ∀ i, ∀ u ∈ Y, hTilde i u = h i u := fun i _ hu ↦
    mcShane_eq_of_mem (hGi i) (hh_lip i) hu
  have hfT_conv : ConvexOn ℝ Set.univ fTilde :=
    mcShane_convexOn hY hYne hf_conv hf_lip hL
  have hhT_conv : ∀ i : Fin k, ConvexOn ℝ Set.univ (hTilde i) := fun i ↦
    mcShane_convexOn hY hYne (hh_conv i) (hh_lip i) (hGi i)
  have hfT_cont : Continuous fTilde :=
    (mcShane_lipschitzWith hYne hL hf_lip).continuous
  have hhT_cont : ∀ i : Fin k, Continuous (hTilde i) := fun i ↦
    (mcShane_lipschitzWith hYne (hGi i) (hh_lip i)).continuous
  have hwT_conv : ConvexOn ℝ Set.univ wTilde :=
    convexOn_finset_sum_mul convex_univ Finset.univ (fun i _ ↦ hμ.1 i) (fun i _ ↦ hhT_conv i)
  have hwT_cont : Continuous wTilde := by
    have hfin : ∀ s : Finset (Fin k), Continuous (fun x : V ↦ ∑ i ∈ s, μ i * hTilde i x) := by
      intro s
      classical
      refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
      have heq : (fun x : V ↦ ∑ i ∈ insert a s, μ i * hTilde i x) =
          fun x ↦ μ a * hTilde a x + ∑ i ∈ s, μ i * hTilde i x :=
        funext fun x ↦ Finset.sum_insert ha
      rw [heq]
      exact (continuous_const.mul (hhT_cont a)).add ih
    exact hfin Finset.univ
  have hvT_eq : ∀ u ∈ Y, vTilde u = lagrangianObj f h μ u := fun u hu ↦ by
    simp only [vTilde, wTilde, lagrangianObj_def, hfT_eq u hu]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hhT_eq i u hu]
  have ⟨hvx, _, hmin_orig⟩ := lagrangianObj_eq_and_compl_slackness hμ hxOpt
  have hmin_vT : IsMinOn vTilde X xStar := isMinOn_iff.mpr fun x hx ↦ by
    rw [hvT_eq xStar (hXY hxX), hvT_eq x (hXY hx)]
    exact hmin_orig hx
  have hfermat := (isMinOn_add_iff_zero_mem_subdifferential_add_normalCone hX hfT_conv hwT_conv
    hxX hfT_cont.continuousAt hwT_cont.continuousAt).mp hmin_vT
  rcases Set.mem_add.mp hfermat with ⟨lam, hlam_sum, nvec, hnvec, hlam_add⟩
  rcases Set.mem_add.mp hlam_sum with ⟨s₀, hs₀, w₀, hw₀, rfl⟩
  have hw₀_mem := hw₀
  rw [subdifferential_innerₗ_sum_mul hμ.1 hhT_conv (fun i ↦ (hhT_cont i).continuousAt)] at hw₀_mem
  rcases hw₀_mem with ⟨g, hg_sub, rfl⟩
  have hnvec_eq : nvec = -(s₀ + ∑ i : Fin k, μ i • g i) := eq_neg_of_add_eq_zero_right hlam_add
  have hnormal : ∀ x ∈ X, 0 ≤ ⟪s₀ + ∑ i : Fin k, μ i • g i, x - xStar⟫_ℝ := fun x hx ↦ by
    have hle := ((mem_normalCone_iff.mp (hnvec_eq ▸ hnvec)).2 x hx)
    rw [inner_neg_left] at hle
    linarith
  have hs₀_hilb : s₀ ∈ hilbertSubdiff fTilde xStar := hs₀
  have hg_hilb : ∀ i : Fin k, g i ∈ hilbertSubdiff (hTilde i) xStar := hg_sub
  refine ⟨s₀ + ∑ i : Fin k, μ i • g i, ⟨hμ.1, fun x hx y hy ↦ ?_⟩, ?_⟩
  · have hf_ineq := (mem_hilbertSubdiff_iff.mp hs₀_hilb) y
    have hh_ineq : ∀ i : Fin k,
        μ i * hTilde i xStar + μ i * ⟪g i, y - xStar⟫_ℝ ≤ μ i * hTilde i y := fun i ↦ by
      have hi := (mem_hilbertSubdiff_iff.mp (hg_hilb i)) y
      nlinarith [hμ.1 i]
    have hsum_ineq : ∑ i : Fin k, (μ i * hTilde i xStar + μ i * ⟪g i, y - xStar⟫_ℝ) ≤
        ∑ i : Fin k, μ i * hTilde i y := Finset.sum_le_sum fun i _ ↦ hh_ineq i
    have hv_sub : vTilde xStar + ⟪s₀ + ∑ i : Fin k, μ i • g i, y - xStar⟫_ℝ ≤ vTilde y := by
      simp only [vTilde, wTilde, inner_add_left, sum_inner, real_inner_smul_left]
      rw [Finset.sum_add_distrib] at hsum_ineq
      linarith
    rw [hvT_eq xStar (hXY hxX), hvx, hvT_eq y hy, lagrangianObj_def] at hv_sub
    have hsplit : ⟪s₀ + ∑ i : Fin k, μ i • g i, y - xStar⟫_ℝ =
        ⟪s₀ + ∑ i : Fin k, μ i • g i, x - xStar⟫_ℝ -
          ⟪s₀ + ∑ i : Fin k, μ i • g i, x - y⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1; abel
    rw [hsplit] at hv_sub
    linarith [hnormal x hx]
  · have hs₀_norm : ‖s₀‖ ≤ L :=
      norm_le_of_mem_hilbertSubdiff_mcShane hYne hL hf_lip hs₀_hilb
    have hg_norm : ∀ i : Fin k, ‖g i‖ ≤ Gi i := fun i ↦
      norm_le_of_mem_hilbertSubdiff_mcShane hYne (hGi i) (hh_lip i) (hg_hilb i)
    have htri : ‖s₀ + ∑ i : Fin k, μ i • g i‖ ≤ L + ∑ i : Fin k, μ i * Gi i := by
      have hsum_le : ‖∑ i : Fin k, μ i • g i‖ ≤ ∑ i : Fin k, ‖μ i • g i‖ :=
        norm_sum_le Finset.univ (fun i : Fin k ↦ μ i • g i)
      calc ‖s₀ + ∑ i : Fin k, μ i • g i‖
          ≤ ‖s₀‖ + ‖∑ i : Fin k, μ i • g i‖ := norm_add_le _ _
        _ ≤ ‖s₀‖ + ∑ i : Fin k, ‖μ i • g i‖ := add_le_add le_rfl hsum_le
        _ ≤ L + ∑ i : Fin k, μ i * Gi i := by
          refine add_le_add hs₀_norm (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hμ.1 i)]
          exact mul_le_mul_of_nonneg_left (hg_norm i) (hμ.1 i)
    have hcs : ∑ i : Fin k, μ i * Gi i ≤ G * ‖WithLp.toLp 2 μ‖ := by
      have hinner : ∑ i : Fin k, μ i * Gi i =
          ⟪WithLp.toLp 2 μ, WithLp.toLp 2 Gi⟫_ℝ := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      have hgi_norm : ‖WithLp.toLp 2 Gi‖ ≤ G := by
        have hsq : ‖WithLp.toLp 2 Gi‖ ^ 2 ≤ G ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have heq : ∑ i : Fin k, ‖(WithLp.toLp 2 Gi) i‖ ^ 2 = ∑ i : Fin k, (Gi i) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
          rwa [heq]
        nlinarith [norm_nonneg (WithLp.toLp 2 Gi)]
      rw [hinner]
      calc ⟪WithLp.toLp 2 μ, WithLp.toLp 2 Gi⟫_ℝ
          ≤ ‖WithLp.toLp 2 μ‖ * ‖WithLp.toLp 2 Gi‖ := real_inner_le_norm _ _
        _ ≤ ‖WithLp.toLp 2 μ‖ * G := mul_le_mul_of_nonneg_left hgi_norm (norm_nonneg _)
        _ = G * ‖WithLp.toLp 2 μ‖ := mul_comm _ _
    linarith

/-- **Lemma 2 (Stochastic subgradient corollary)**: combines Lemma 1 and Lemma 2 under the
stochastic subgradient oracle bounds directly. -/
theorem exists_separatedLagrangeMultiplier_of_stochSubgrad
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {X Y : Set V} {f : V → ℝ} {h : Fin k → V → ℝ}
    {L G : ℝ} {Gi : Fin k → ℝ} {xStar : V} {μ : Fin k → ℝ}
    (hXY : X ⊆ Y) (hX : Convex ℝ X) (hY : Convex ℝ Y)
    (hf_conv : ConvexOn ℝ Y f) (hh_conv : ∀ i : Fin k, ConvexOn ℝ Y (h i))
    (hL : 0 ≤ L) (hGi : ∀ i : Fin k, 0 ≤ Gi i) (hG : 0 ≤ G)
    (hSFO_f : ∀ x ∈ Y, ∃ (m : MeasurableSpace Ω) (_ : m ≤ m₀) (s : Ω → V),
      MemLp s 2 P ∧
      (∀ᵐ ω ∂P, P[s | m] ω ∈ hilbertSubdiff f x) ∧
      P[fun ω ↦ ‖s ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ L ^ 2)
    (hSFO_h : ∀ i : Fin k, ∀ x ∈ Y, ∃ (m : MeasurableSpace Ω) (_ : m ≤ m₀) (g : Ω → V),
      Integrable g P ∧
      (∀ᵐ ω ∂P, P[g | m] ω ∈ hilbertSubdiff (h i) x) ∧
      ∀ᵐ ω ∂P, ‖g ω‖ ≤ Gi i)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    (hxOpt : IsOptimalSolution X f h xStar)
    (hμ : IsLagrangeMultiplier X f h (f xStar) μ) :
    ∃ lam : V, IsSeparatedLagrangeMultiplier X Y f h (f xStar) μ lam ∧
      ‖lam‖ ≤ L + G * ‖WithLp.toLp 2 μ‖ :=
  exists_separatedLagrangeMultiplier hXY hX hY hf_conv hh_conv hL hGi hG
    (fun _ hu _ hv ↦ abs_f_sub_le_of_stochSubgrad hL hSFO_f hu hv)
    (fun i _ hu _ hv ↦ abs_hi_sub_le_of_stochSubgrad i (hSFO_h i) hu hv)
    hG_sum hxOpt hμ

end SeparatedMultiplierExistence

/-! ### Optimal constraint norm bound (Remark 3) -/

section OptimalConstraintNormBound

variable {V : Type*} [NormedAddCommGroup V] {k : ℕ}

/-- **Remark 3**: if every functional constraint `h i` attains a nonnegative value somewhere in
`X`, `xStar ∈ X` is feasible (`∀ i, h i xStar ≤ 0`), `X ⊆ Y` has diameter at most `D`, and each
`h i` is `Gi i`-Lipschitz on `Y` with `∑ i, (Gi i) ^ 2 ≤ G ^ 2` (`0 ≤ G`, `0 ≤ D`), then
`‖vecEval h xStar‖ ≤ G * D`. -/
theorem norm_vecEval_opt_le_mul_diam {X Y : Set V} {h : Fin k → V → ℝ}
    {Gi : Fin k → ℝ} {G D : ℝ} {xStar : V}
    (hG : 0 ≤ G) (hD : 0 ≤ D) (hXY : X ⊆ Y)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ D)
    (hGi_nonneg : ∀ i : Fin k, 0 ≤ Gi i)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ Y, ∀ v ∈ Y, |h i u - h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    (hxX : xStar ∈ X) (hxh : ∀ i : Fin k, h i xStar ≤ 0)
    (hnonneg_witness : ∀ i : Fin k, ∃ z ∈ X, 0 ≤ h i z) :
    ‖vecEval h xStar‖ ≤ G * D := by
  have hsq : ‖vecEval h xStar‖ ^ 2 ≤ (G * D) ^ 2 := by
    rw [norm_sq_vecEval]
    have hcoord : ∀ i : Fin k, (h i xStar) ^ 2 ≤ (Gi i) ^ 2 * D ^ 2 := fun i ↦ by
      obtain ⟨z, hzX, hzh⟩ := hnonneg_witness i
      have hlip := (le_abs_self _).trans (hh_lip i z (hXY hzX) xStar (hXY hxX))
      have hdist : Gi i * ‖z - xStar‖ ≤ Gi i * D :=
        mul_le_mul_of_nonneg_left (hdiam z hzX xStar hxX) (hGi_nonneg i)
      have hneg : 0 ≤ -h i xStar := neg_nonneg.mpr (hxh i)
      have hle : -h i xStar ≤ Gi i * D := by linarith
      have hpow := pow_le_pow_left₀ hneg hle 2
      simpa only [neg_sq, mul_pow] using hpow
    calc ∑ i : Fin k, (h i xStar) ^ 2
        ≤ ∑ i : Fin k, (Gi i) ^ 2 * D ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : Fin k, (Gi i) ^ 2) * D ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ G ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_right hG_sum (sq_nonneg D)
      _ = (G * D) ^ 2 := (mul_pow G D 2).symm
  nlinarith [norm_nonneg (vecEval h xStar), mul_nonneg hG hD]

end OptimalConstraintNormBound

end Papers.arxiv_2311_11180
