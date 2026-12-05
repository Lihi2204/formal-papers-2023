module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisca Vasconcelos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Panayotis Mertikopoulos, Georgios Piliouras, Michael I. Jordan, "A
   Quadratic Speedup in Finding Nash Equilibria of Quantum Zero-Sum Games", arXiv:2311.10859
   (v1), https://arxiv.org/abs/2311.10859, DOI: https://doi.org/10.22331/q-2025-05-06-1737.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2311_10859.Defs

import PaperLib.Analysis.Matrix.SchattenDuhamel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Convexity, Smoothness, Fenchel Duality, and Spectraplex Geometry

This module formalizes the convex analysis, Fenchel duality, joint matrix norm algebra, and
spectraplex convexity/compactness results of Vasconcelos–Vlatakis-Gkaragkounis–Mertikopoulos–
Piliouras–Jordan (*A Quadratic Speedup in Finding Nash Equilibria of Quantum Zero-Sum Games*,
`arXiv:2311.10859v1`, Section 2.3 and Appendices C.1, D):

- First-order optimality (`thm:firstopt`), Lipschitz-gradient smoothness
  (`def:smoothness-grad-definition`), Fenchel–Young inequality, Danskin's theorem
  (`lemma:danskin`), strong–smooth Fenchel duality (`lemma:convex_smooth`), and additivity of
  strong convexity (`thm:sum_strong_convex`);
- Joint Hilbert–Schmidt inner product and product norm algebra (Frobenius, Schatten 1, and L2
  operator norms), plus convexity and compactness of `spectraplex` and `jointSpectraplex`
  (`thm:convex`, `thm:compact`).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_10859

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

/-! ### Section 1: Convexity, Strong Convexity, Smoothness, and Fenchel Duality -/

section ConvexDualityGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **First-order optimality condition (`thm:firstopt`)** on a real inner product space:
for convex `f` on convex `C` with gradient `g` at `x ∈ C`, `x` minimizes `f` on `C` iff
`0 ≤ ⟪g, y - x⟫_ℝ` for all `y ∈ C`. -/
theorem isMinOn_iff_firstOrder_opt {C : Set E} {f : E → ℝ} {x g : E}
    (hf : ConvexOn ℝ C f) (hx : x ∈ C) (hd : HasFDerivAt f (innerSL ℝ g) x) :
    IsMinOn f C x ↔ ∀ y ∈ C, 0 ≤ ⟪g, y - x⟫_ℝ := by
  have hconc : ConcaveOn ℝ C (fun z ↦ -f z) := hf.neg
  have hd_neg : HasFDerivAt (fun z ↦ -f z) (innerSL ℝ (-g)) x := by
    have h1 : HasFDerivAt (fun z ↦ -f z) (-(innerSL ℝ g)) x := hd.neg
    rwa [← map_neg (innerSL ℝ) g] at h1
  have hiff := Optimization.isMaxOn_iff_variational_of_concaveOn hconc hx hd_neg
  constructor
  · intro hmin y hy
    have hmax : IsMaxOn (fun z ↦ -f z) C x := fun z hz ↦ neg_le_neg (hmin hz)
    simpa only [inner_neg_left, neg_nonpos] using hiff.mp hmax y hy
  · intro hopt z hz
    have hvar : ∀ y ∈ C, ⟪-g, y - x⟫_ℝ ≤ 0 := fun y hy ↦ by
      simpa only [inner_neg_left, neg_nonpos] using hopt y hy
    have hmax : -f z ≤ -f x := hiff.mpr hvar hz
    exact neg_le_neg_iff.mp hmax

/-- Gradient form of first-order optimality on a real Hilbert space (`thm:firstopt`). -/
theorem isMinOn_iff_gradient_inner_nonneg [CompleteSpace E] {C : Set E} {f : E → ℝ} {x : E}
    (hf : ConvexOn ℝ C f) (hx : x ∈ C) (hd : DifferentiableAt ℝ f x) :
    IsMinOn f C x ↔ ∀ y ∈ C, 0 ≤ ⟪gradient f x, y - x⟫_ℝ :=
  isMinOn_iff_firstOrder_opt hf hx hd.hasGradientAt.hasFDerivAt

/-- **Lipschitz gradient implies smoothness (`def:smoothness-grad-definition`)**:
if `f` is differentiable on convex `C` with `β`-Lipschitz gradient wrt a dual norm pair `(p, q)`,
then `f` is `β`-smooth on `C` wrt `p`. -/
theorem isSmoothWrt_of_lipschitzGrad [CompleteSpace E] {C : Set E} {p q f : E → ℝ} {β : ℝ}
    (hC : Convex ℝ C) (hd : TauCeti.IsDualNormPair p q)
    (hf : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, q (gradient f x - gradient f y) ≤ β * p (x - y)) :
    TauCeti.IsSmoothWrt C p β f := by
  refine TauCeti.isSmoothWrt_iff.mpr ⟨hf, fun x hx y hy ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦ by
    have heq : γ t = (1 - t) • x + t • y := by simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [heq]; exact hC hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let φ : ℝ → ℝ := fun t ↦
    f (γ t) - f x - t * ⟪gradient f x, y - x⟫_ℝ - (β / 2) * t ^ 2 * p (y - x) ^ 2
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ
      (⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ - β * t * p (y - x) ^ 2) t := by
    intro t ht
    have hγ_d : HasDerivAt γ (y - x) t := by
      simpa only [one_smul] using (hasDerivAt_id' t |>.smul_const (y - x)).const_add x
    have hf_d : HasDerivAt (fun s ↦ f (γ s)) (⟪gradient f (γ t), y - x⟫_ℝ) t := by
      have hcomp := ((hf (γ t) (hγ_mem t ht)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t hγ_d
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f x, y - x⟫_ℝ)
        (⟪gradient f x, y - x⟫_ℝ) t := by
      simpa using (hasDerivAt_id t).mul_const (⟪gradient f x, y - x⟫_ℝ)
    have hquad : HasDerivAt (fun s : ℝ ↦ (β / 2) * s ^ 2 * p (y - x) ^ 2)
        (β * t * p (y - x) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert (h1.const_mul (β / 2)).mul_const (p (y - x) ^ 2) using 1; ring
    convert ((hf_d.sub_const (f x)).sub hlin).sub hquad using 1
    rw [inner_sub_left]
  have hanti : AntitoneOn φ (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hderiv t ht_icc).deriv]
    have h1 : ⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ ≤
        p (y - x) * q (gradient f (γ t) - gradient f x) := by
      rw [real_inner_comm]; exact hd.inner_le (y - x) (gradient f (γ t) - gradient f x)
    have h2 : q (gradient f (γ t) - gradient f x) ≤ β * p (γ t - x) :=
      hlip (γ t) (hγ_mem t ht_icc) x hx
    have h3 : p (γ t - x) = t * p (y - x) := by
      rw [show γ t - x = t • (y - x) by simp [γ], hd.smul_left t (y - x), abs_of_nonneg ht_icc.1]
    have h4 : p (y - x) * q (gradient f (γ t) - gradient f x) ≤ β * t * p (y - x) ^ 2 := by
      calc p (y - x) * q (gradient f (γ t) - gradient f x)
          ≤ p (y - x) * (β * (t * p (y - x))) :=
            mul_le_mul_of_nonneg_left (h3 ▸ h2) (hd.nonneg_left (y - x))
        _ = β * t * p (y - x) ^ 2 := by ring
    linarith
  have h10 : φ 1 ≤ φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ, γ]
  have hφ1 : φ 1 = f y - f x - ⟪gradient f x, y - x⟫_ℝ - (β / 2) * p (y - x) ^ 2 := by
    simp [φ, γ]
  rw [(hf x hx).hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
    InnerProductSpace.toDual_apply_apply]
  linarith

/-- **Additivity of strong convexity (`thm:sum_strong_convex`)**:
if `g` is `μ`-strongly convex and `h` is `α`-strongly convex on `C` wrt `p`, then `g + h` is
`(μ + α)`-strongly convex on `C` wrt `p`. -/
theorem strongConvex_add {C : Set E} {p g h : E → ℝ} {μ α : ℝ}
    (hg : TauCeti.IsStronglyConvexWrt C p μ g)
    (hh : TauCeti.IsStronglyConvexWrt C p α h) :
    TauCeti.IsStronglyConvexWrt C p (μ + α) (fun x ↦ g x + h x) :=
  hg.add hh

/-- Real-valued Fenchel conjugate of `f` restricted to `C`:
`f*(θ) = sSup_{x ∈ C} (⟪x, θ⟫_ℝ - f x)`. -/
def compactFenchelConjugate (C : Set E) (f : E → ℝ) (θ : E) : ℝ :=
  sSup ((fun x ↦ ⟪x, θ⟫_ℝ - f x) '' C)

theorem compactFenchelConjugate_def (C : Set E) (f : E → ℝ) (θ : E) :
    compactFenchelConjugate C f θ = sSup ((fun x ↦ ⟪x, θ⟫_ℝ - f x) '' C) := by rfl

/-- **Fenchel–Young inequality** for `TauCeti.fenchelConjugate` on `E`. -/
theorem fenchel_young_ineq_ereal (f : E → ℝ) (x θ : E) :
    ((⟪x, θ⟫_ℝ - f x : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ := by
  simpa only [innerₗ_apply_apply, EReal.coe_sub] using
    TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) x θ

/-- **Fenchel–Young inequality** on a compact domain `C` with continuous `f`. -/
theorem fenchel_young_ineq {C : Set E} {f : E → ℝ}
    (hC_comp : IsCompact C) (hf_cont : ContinuousOn f C) {x : E} (hx : x ∈ C) (θ : E) :
    ⟪x, θ⟫_ℝ - f x ≤ compactFenchelConjugate C f θ := by
  have hcont : ContinuousOn (fun z ↦ ⟪z, θ⟫_ℝ - f z) C :=
    (Continuous.continuousOn (continuous_id.inner continuous_const)).sub hf_cont
  exact le_csSup (hC_comp.image_of_continuousOn hcont).bddAbove ⟨x, hx, rfl⟩

private lemma eq_zero_of_isDualNormPair_left {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q)
    {x : E} (hx : p x = 0) : x = 0 := by
  have h0 : ⟪x, x⟫_ℝ ≤ 0 := by simpa [hx] using hd.inner_le x x
  exact inner_self_eq_zero.mp (le_antisymm h0 real_inner_self_nonneg)

/-- Quadratic growth around a maximizer of `x ↦ ⟪x, θ⟫_ℝ - f x` for `α`-strongly convex `f`. -/
theorem quad_growth_of_isMaxOn_stronglyConvexWrt {C : Set E} {p f : E → ℝ} {α : ℝ} {θ x₁ x₂ : E}
    (hf : TauCeti.IsStronglyConvexWrt C p α f) (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hmax : IsMaxOn (fun x ↦ ⟪x, θ⟫_ℝ - f x) C x₁) :
    (α / 2) * p (x₁ - x₂) ^ 2 ≤ (⟪x₁, θ⟫_ℝ - f x₁) - (⟪x₂, θ⟫_ℝ - f x₂) := by
  have hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t) * ((α / 2) * p (x₁ - x₂) ^ 2) ≤ (⟪x₁, θ⟫_ℝ - f x₁) - (⟪x₂, θ⟫_ℝ - f x₂) := by
    intro t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hsc := (TauCeti.isStronglyConvexWrt_iff.mp hf).2 hx₁ hx₂ h1t ht.1.le (by ring)
    have hle : ⟪(1 - t) • x₁ + t • x₂, θ⟫_ℝ - f ((1 - t) • x₁ + t • x₂) ≤
        ⟪x₁, θ⟫_ℝ - f x₁ := hmax (hf.convex hx₁ hx₂ h1t ht.1.le (by ring))
    have hlin : ⟪(1 - t) • x₁ + t • x₂, θ⟫_ℝ = (1 - t) * ⟪x₁, θ⟫_ℝ + t * ⟪x₂, θ⟫_ℝ := by
      simp [inner_add_left, inner_smul_left]
    exact (mul_le_mul_iff_of_pos_left ht.1).mp (by nlinarith)
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * ((α / 2) * p (x₁ - x₂) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((α / 2) * p (x₁ - x₂) ^ 2)) := by
    have hcont : Continuous fun t : ℝ ↦ (1 - t) * ((α / 2) * p (x₁ - x₂) ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim <| eventually_nhdsWithin_iff.mpr <|
    (eventually_lt_nhds zero_lt_one).mono fun t ht1 ht0 ↦ hstep t ⟨ht0, ht1⟩

/-- Existence and uniqueness of the Fenchel maximizer on a nonempty compact convex set for a
continuous `α`-strongly convex function (`α > 0`). -/
theorem existsUnique_isMaxOn_fenchel {C : Set E} {p q f : E → ℝ} {α : ℝ}
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty) (hf_cont : ContinuousOn f C)
    (hd : TauCeti.IsDualNormPair p q) (hα : 0 < α)
    (hf : TauCeti.IsStronglyConvexWrt C p α f) (θ : E) :
    ∃! x, x ∈ C ∧ IsMaxOn (fun z ↦ ⟪z, θ⟫_ℝ - f z) C x := by
  have hcont : ContinuousOn (fun z ↦ ⟪z, θ⟫_ℝ - f z) C :=
    (Continuous.continuousOn (continuous_id.inner continuous_const)).sub hf_cont
  obtain ⟨x₁, hx₁, hmax₁⟩ := hC_comp.exists_isMaxOn hC_ne hcont
  refine ⟨x₁, ⟨hx₁, hmax₁⟩, fun x₂ ⟨hx₂, hmax₂⟩ ↦ ?_⟩
  have hq1 := quad_growth_of_isMaxOn_stronglyConvexWrt hf hx₁ hx₂ hmax₁
  have hge : ⟪x₁, θ⟫_ℝ - f x₁ ≤ ⟪x₂, θ⟫_ℝ - f x₂ := hmax₂ hx₁
  have hp0 : p (x₁ - x₂) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
  exact (sub_eq_zero.mp (eq_zero_of_isDualNormPair_left hd hp0)).symm

/-- **Lipschitz continuity of the Fenchel maximizer (`lemma:convex_smooth`, primal-dual map)**:
for `α`-strongly convex `f` (`α > 0`) wrt dual norm pair `(p, q)`, the maximizer map satisfies
`p (x₁ - x₂) ≤ (1 / α) * q (θ₁ - θ₂)`. -/
theorem lipschitz_fenchel_maximizer {C : Set E} {p q f : E → ℝ} {α : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hα : 0 < α)
    (hf : TauCeti.IsStronglyConvexWrt C p α f)
    {θ₁ θ₂ x₁ x₂ : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hmax₁ : IsMaxOn (fun z ↦ ⟪z, θ₁⟫_ℝ - f z) C x₁)
    (hmax₂ : IsMaxOn (fun z ↦ ⟪z, θ₂⟫_ℝ - f z) C x₂) :
    p (x₁ - x₂) ≤ (1 / α) * q (θ₁ - θ₂) := by
  have h1 := quad_growth_of_isMaxOn_stronglyConvexWrt hf hx₁ hx₂ hmax₁
  have h2 := quad_growth_of_isMaxOn_stronglyConvexWrt hf hx₂ hx₁ hmax₂
  rw [← neg_sub x₁ x₂, hd.neg_left] at h2
  have hlin : ⟪x₁ - x₂, θ₁ - θ₂⟫_ℝ =
      (⟪x₁, θ₁⟫_ℝ - f x₁) - (⟪x₂, θ₁⟫_ℝ - f x₂) +
        ((⟪x₂, θ₂⟫_ℝ - f x₂) - (⟪x₁, θ₂⟫_ℝ - f x₁)) := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have hhold := hd.inner_le (x₁ - x₂) (θ₁ - θ₂)
  rcases eq_or_lt_of_le (hd.nonneg_left (x₁ - x₂)) with hp0 | hp_pos
  · rw [← hp0]; exact mul_nonneg (one_div_nonneg.mpr hα.le) (hd.nonneg_right _)
  · have hαp : α * p (x₁ - x₂) ≤ q (θ₁ - θ₂) :=
      (mul_le_mul_iff_of_pos_left hp_pos).mp (by nlinarith)
    rw [one_div_mul_eq_div, le_div_iff₀' hα]; exact hαp

private lemma continuousAt_fenchel_maximizer {C : Set E} {p q f : E → ℝ} {α : ℝ}
    (hC_comp : IsCompact C) (hf_cont : ContinuousOn f C)
    (hd : TauCeti.IsDualNormPair p q) (hα : 0 < α)
    (hf : TauCeti.IsStronglyConvexWrt C p α f)
    {u : E → E} (hu : ∀ θ, u θ ∈ C ∧ IsMaxOn (fun z ↦ ⟪z, θ⟫_ℝ - f z) C (u θ)) (θ₀ : E) :
    ContinuousAt u θ₀ := by
  by_contra hnot
  rw [Metric.continuousAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hex : ∀ n : ℕ, ∃ θ : E, dist θ θ₀ < (1 : ℝ) / (n + 1 : ℕ) ∧ ε ≤ dist (u θ) (u θ₀) :=
    fun n ↦ hbad ((1 : ℝ) / (n + 1 : ℕ)) (by positivity)
  choose θ hθ_dist hθ_bad using hex
  obtain ⟨z, hz_mem, φ, hφ_mono, hφ_lim⟩ :=
    hC_comp.tendsto_subseq (fun n ↦ (hu (θ n)).1)
  have hθ_lim : Tendsto (θ ∘ φ) atTop (𝓝 θ₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ (hθ_dist (φ n)).trans ?_⟩
    have hle : (N : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (hn.trans (hφ_mono.id_le n))
    calc (1 : ℝ) / ((φ n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
          push_cast; exact one_div_le_one_div_of_le (by positivity) hle
      _ < δ := by simpa using hN
  have hmax_z : IsMaxOn (fun x ↦ ⟪x, θ₀⟫_ℝ - f x) C z := by
    intro y hy
    have hlhs : Tendsto (fun n ↦ ⟪y, θ (φ n)⟫_ℝ - f y) atTop (𝓝 (⟪y, θ₀⟫_ℝ - f y)) :=
      ((continuous_const.inner continuous_id).tendsto θ₀ |>.comp hθ_lim).sub tendsto_const_nhds
    have hwithin : Tendsto (u ∘ θ ∘ φ) atTop (𝓝[C] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun n ↦ (hu (θ (φ n))).1)
    have hrhs : Tendsto (fun n ↦ ⟪u (θ (φ n)), θ (φ n)⟫_ℝ - f (u (θ (φ n)))) atTop
        (𝓝 (⟪z, θ₀⟫_ℝ - f z)) :=
      (hφ_lim.inner hθ_lim).sub ((hf_cont z hz_mem).tendsto.comp hwithin)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ (hu (θ (φ n))).2 hy)
  have hz_eq : z = u θ₀ :=
    (existsUnique_isMaxOn_fenchel hC_comp ⟨z, hz_mem⟩ hf_cont hd hα hf θ₀).unique
      ⟨hz_mem, hmax_z⟩ (hu θ₀)
  have hdist_lim : Tendsto (fun n ↦ dist (u (θ (φ n))) (u θ₀)) atTop (𝓝 0) := by
    have h := hφ_lim.dist (tendsto_const_nhds (x := u θ₀))
    simpa [hz_eq] using h
  have hle0 : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ hθ_bad (φ n))
  linarith

/-- **Danskin's Theorem (`lemma:danskin`)** on a nonempty compact convex set:
if `f` is continuous and `α`-strongly convex (`α > 0`) wrt `(p, q)` on compact `C`, then
`compactFenchelConjugate C f` has gradient equal to the unique maximizer `u θ`. -/
theorem danskin_compact_fenchelConjugate [CompleteSpace E] {C : Set E} {p q f : E → ℝ} {α : ℝ}
    (hC_comp : IsCompact C) (hf_cont : ContinuousOn f C)
    (hd : TauCeti.IsDualNormPair p q) (hα : 0 < α)
    (hf : TauCeti.IsStronglyConvexWrt C p α f)
    {u : E → E} (hu : ∀ θ, u θ ∈ C ∧ IsMaxOn (fun z ↦ ⟪z, θ⟫_ℝ - f z) C (u θ)) (θ₀ : E) :
    HasGradientAt (compactFenchelConjugate C f) (u θ₀) θ₀ := by
  have hu_cont : ContinuousAt u θ₀ :=
    continuousAt_fenchel_maximizer hC_comp hf_cont hd hα hf hu θ₀
  have hφ : ∀ᶠ r in 𝓝 (θ₀, u θ₀),
      HasGradientAt (fun θ ↦ ⟪r.2, θ⟫_ℝ - f r.2) r.2 r.1 := by
    refine Eventually.of_forall fun r ↦ ?_
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    simpa using (innerSL ℝ r.2).hasFDerivAt.sub_const (f r.2)
  exact Optimization.hasGradientAt_sSup_of_isMaxOn (gx := fun _ y ↦ y)
    (Eventually.of_forall hu) hu_cont hφ continuousAt_snd

/-- **Strong–smooth duality on a compact domain (`lemma:convex_smooth`)**:
if `f` is continuous and `α`-strongly convex (`α > 0`) on nonempty compact convex `C` wrt dual norm
pair `(p, q)`, then `compactFenchelConjugate C f` is `(1 / α)`-smooth on `univ` wrt `q`. -/
theorem isSmoothWrt_compactFenchelConjugate [CompleteSpace E] {C : Set E} {p q f : E → ℝ} {α : ℝ}
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty) (hf_cont : ContinuousOn f C)
    (hd : TauCeti.IsDualNormPair p q) (hα : 0 < α)
    (hf : TauCeti.IsStronglyConvexWrt C p α f) :
    TauCeti.IsSmoothWrt Set.univ q (1 / α) (compactFenchelConjugate C f) := by
  choose u hu using fun θ ↦ (existsUnique_isMaxOn_fenchel hC_comp hC_ne hf_cont hd hα hf θ).exists
  have hgrad : ∀ θ, HasGradientAt (compactFenchelConjugate C f) (u θ) θ :=
    fun θ ↦ danskin_compact_fenchelConjugate hC_comp hf_cont hd hα hf hu θ
  refine TauCeti.isSmoothWrt_iff.mpr ⟨fun θ _ ↦ (hgrad θ).differentiableAt, fun θ₁ _ θ₂ _ ↦ ?_⟩
  rw [(hgrad θ₁).hasFDerivAt.bregmanDivergence_eq, InnerProductSpace.toDual_apply_apply]
  have hval₁ : compactFenchelConjugate C f θ₁ = ⟪u θ₁, θ₁⟫_ℝ - f (u θ₁) :=
    Optimization.sSup_image_eq_of_isMaxOn (hu θ₁).1 (hu θ₁).2
  have hval₂ : compactFenchelConjugate C f θ₂ = ⟪u θ₂, θ₂⟫_ℝ - f (u θ₂) :=
    Optimization.sSup_image_eq_of_isMaxOn (hu θ₂).1 (hu θ₂).2
  have hqg := quad_growth_of_isMaxOn_stronglyConvexWrt hf (hu θ₁).1 (hu θ₂).1 (hu θ₁).2
  rw [← neg_sub (u θ₂) (u θ₁), hd.neg_left] at hqg
  have hhold := hd.inner_le (u θ₂ - u θ₁) (θ₂ - θ₁)
  have hsq : 0 ≤ (α * p (u θ₂ - u θ₁) - q (θ₂ - θ₁)) ^ 2 / (2 * α) := by positivity
  have hyoung : (1 / α) / 2 * q (θ₂ - θ₁) ^ 2 -
      (p (u θ₂ - u θ₁) * q (θ₂ - θ₁) - (α / 2) * p (u θ₂ - u θ₁) ^ 2) =
      (α * p (u θ₂ - u θ₁) - q (θ₂ - θ₁)) ^ 2 / (2 * α) := by
    field_simp [hα.ne']; ring
  have hdiff : compactFenchelConjugate C f θ₂ - compactFenchelConjugate C f θ₁ -
      ⟪u θ₁, θ₂ - θ₁⟫_ℝ =
      ⟪u θ₂ - u θ₁, θ₂ - θ₁⟫_ℝ -
        ((⟪u θ₁, θ₁⟫_ℝ - f (u θ₁)) - (⟪u θ₂, θ₁⟫_ℝ - f (u θ₂))) := by
    rw [hval₁, hval₂]; simp only [inner_sub_left, inner_sub_right]; ring
  linarith

/-- **Global strong–smooth duality (forward, `lemma:convex_smooth`)**:
if `f` is l.s.c. and `α`-strongly convex (`α > 0`) on `univ` wrt `p` and `g` represents `f*` and
is differentiable everywhere, then `g` is `(1 / α)`-smooth on `univ` wrt dual norm `q`. -/
theorem strong_smooth_duality_forward [CompleteSpace E] {p q f g : E → ℝ} {α : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hα : 0 < α)
    (hf : TauCeti.IsStronglyConvexWrt Set.univ p α f) (hf_lsc : LowerSemicontinuous f)
    (hg : ∀ θ, (g θ : EReal) = TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    (hg_diff : ∀ θ, DifferentiableAt ℝ g θ) :
    TauCeti.IsSmoothWrt Set.univ q (1 / α) g :=
  TauCeti.isSmoothWrt_fenchelConjugate_of_isStronglyConvexWrt hd hα hf hf_lsc hg hg_diff

/-- **Global strong–smooth duality (converse, `lemma:convex_smooth`)**:
if `f` is `L`-smooth (`L > 0`) on `univ` wrt `q` and `g` represents `f*` on convex `s`, then `g`
is `(1 / L)`-strongly convex on `s` wrt primal norm `p`. -/
theorem strong_smooth_duality_converse {s : Set E} {p q f g : E → ℝ} {L : ℝ}
    (hs : Convex ℝ s) (hd : TauCeti.IsDualNormPair p q) (hL : 0 < L)
    (hf : TauCeti.IsSmoothWrt Set.univ q L f)
    (hg : ∀ y ∈ s, (g y : EReal) = TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (f x : EReal)) y) :
    TauCeti.IsStronglyConvexWrt s p (1 / L) g :=
  TauCeti.isStronglyConvexWrt_fenchelConjugate_of_isSmoothWrt hs hd hL hf hg

end ConvexDualityGeneral

/-! ### Section 2: Joint Inner Product, Product Matrix Norms, and Spectraplex Geometry -/

section JointInnerBasic

theorem isJointHermitian_sub {ιA ιB : Type*} {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : IsJointHermitian X) (hY : IsJointHermitian Y) : IsJointHermitian (X - Y) := by
  rw [isJointHermitian_iff] at hX hY ⊢; exact ⟨hX.1.sub hY.1, hX.2.sub hY.2⟩

theorem isJointHermitian_add {ιA ιB : Type*} {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : IsJointHermitian X) (hY : IsJointHermitian Y) : IsJointHermitian (X + Y) := by
  rw [isJointHermitian_iff] at hX hY ⊢; exact ⟨hX.1.add hY.1, hX.2.add hY.2⟩

theorem isJointHermitian_smul {ιA ιB : Type*} {c : ℝ} {X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : IsJointHermitian X) : IsJointHermitian (c • X) := by
  rw [isJointHermitian_iff] at hX ⊢
  exact ⟨hX.1.smul (IsSelfAdjoint.all c), hX.2.smul (IsSelfAdjoint.all c)⟩

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]

private lemma re_trace_conjTranspose_mul_comm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    Complex.re (Aᴴ * B).trace = Complex.re (Bᴴ * A).trace := by
  have h : (Aᴴ * B).trace = star (Bᴴ * A).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, RCLike.star_def, Complex.conj_re]

theorem jointInner_comm (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X Y = jointInner Y X := by
  rw [jointInner_def, jointInner_def, re_trace_conjTranspose_mul_comm X.1 Y.1,
    re_trace_conjTranspose_mul_comm X.2 Y.2]

@[simp]
theorem jointInner_zero_left (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : jointInner 0 Y = 0 := by
  simp [jointInner_def]

@[simp]
theorem jointInner_zero_right (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : jointInner X 0 = 0 := by
  simp [jointInner_def]

theorem jointInner_add_left (X₁ X₂ Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (X₁ + X₂) Y = jointInner X₁ Y + jointInner X₂ Y := by
  simp only [jointInner_def, Prod.fst_add, Prod.snd_add, conjTranspose_add, add_mul, trace_add,
    Complex.add_re]; ring

theorem jointInner_add_right (X Y₁ Y₂ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X (Y₁ + Y₂) = jointInner X Y₁ + jointInner X Y₂ := by
  simp only [jointInner_def, Prod.fst_add, Prod.snd_add, mul_add, trace_add, Complex.add_re]; ring

theorem jointInner_sub_left (X₁ X₂ Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (X₁ - X₂) Y = jointInner X₁ Y - jointInner X₂ Y := by
  simp only [jointInner_def, Prod.fst_sub, Prod.snd_sub, conjTranspose_sub, sub_mul, trace_sub,
    Complex.sub_re]; ring

theorem jointInner_sub_right (X Y₁ Y₂ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X (Y₁ - Y₂) = jointInner X Y₁ - jointInner X Y₂ := by
  simp only [jointInner_def, Prod.fst_sub, Prod.snd_sub, mul_sub, trace_sub, Complex.sub_re]; ring

theorem jointInner_neg_left (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (-X) Y = -jointInner X Y := by
  simp only [jointInner_def, Prod.fst_neg, Prod.snd_neg, conjTranspose_neg, neg_mul, trace_neg,
    Complex.neg_re]; ring

theorem jointInner_neg_right (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X (-Y) = -jointInner X Y := by
  simp only [jointInner_def, Prod.fst_neg, Prod.snd_neg, mul_neg, trace_neg, Complex.neg_re]; ring

theorem jointInner_smul_left (c : ℝ) (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (c • X) Y = c * jointInner X Y := by
  simp only [jointInner_def, Prod.smul_fst, Prod.smul_snd, conjTranspose_smul, star_trivial,
    smul_mul_assoc, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]; ring

theorem jointInner_smul_right (c : ℝ) (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X (c • Y) = c * jointInner X Y := by
  rw [jointInner_comm, jointInner_smul_left, jointInner_comm]

/-- **First-order optimality (`thm:firstopt`) in explicit `jointInner` form** on the product matrix
space `Matrix ιA ιA ℂ × Matrix ιB ιB ℂ`. -/
theorem isMinOn_iff_firstOrder_opt_jointInner
    {C : Set (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)}
    {f : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ}
    {X g : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hC : Convex ℝ C) (hX : X ∈ C)
    (htang : ∀ Y ∈ C, f X + jointInner g (Y - X) ≤ f Y)
    (hdir : ∀ Y ∈ C, HasDerivAt (fun t : ℝ ↦ f ((1 - t) • X + t • Y)) (jointInner g (Y - X)) 0) :
    IsMinOn f C X ↔ ∀ Y ∈ C, 0 ≤ jointInner g (Y - X) := by
  constructor
  · intro hmin Y hY
    have hge : ∀ t ∈ Icc (0 : ℝ) 1, f X ≤ f ((1 - t) • X + t • Y) := fun t ht ↦
      hmin (hC hX hY (sub_nonneg.mpr ht.2) ht.1 (by ring))
    have hd := (hdir Y hY).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have h0 : (fun t : ℝ ↦ f ((1 - t) • X + t • Y)) 0 = f X := by simp
    have hlim : Tendsto (fun t : ℝ ↦ ((f ((1 - t) • X + t • Y) - f X) / t))
        (𝓝[>] (0 : ℝ)) (𝓝 (jointInner g (Y - X))) := by
      have hs := hasDerivWithinAt_iff_tendsto_slope.mp
        ((hdir Y hY).hasDerivWithinAt (s := Ioi (0 : ℝ)))
      rw [Set.sdiff_singleton_eq_self (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))] at hs
      refine hs.congr fun t ↦ ?_
      simp [slope_def_field]
    refine ge_of_tendsto hlim ?_
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [eventually_lt_nhds zero_lt_one] with t ht1 ht0
    exact div_nonneg (sub_nonneg.mpr (hge t ⟨ht0.le, ht1.le⟩)) ht0.le
  · intro hopt Y hY
    change f X ≤ f Y
    linarith [htang Y hY, hopt Y hY]

end JointInnerBasic

section NormAlgebra

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

omit [DecidableEq ιA] [DecidableEq ιB] in
theorem isJointHermitian_of_mem_jointSpectraplex
    {X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hX : X ∈ jointSpectraplex ιA ιB) :
    IsJointHermitian X := by
  rw [mem_jointSpectraplex_iff] at hX
  rw [isJointHermitian_iff]
  exact ⟨hX.1.isHermitian, hX.2.isHermitian⟩

private lemma two_dim_cauchy_schwarz {a₁ b₁ a₂ b₂ : ℝ} :
    a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)])

private lemma sqrt_add_sq_le_add_sqrt {a₁ b₁ a₂ b₂ : ℝ} :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  have h1 : 0 ≤ a₁ ^ 2 + b₁ ^ 2 := by positivity
  have h2 : 0 ≤ a₂ ^ 2 + b₂ ^ 2 := by positivity
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) :=
    two_dim_cauchy_schwarz
  rw [Real.sqrt_le_left (by positivity)]
  have hrhs : (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 =
      (a₁ ^ 2 + b₁ ^ 2) + 2 * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) +
        (a₂ ^ 2 + b₂ ^ 2) := by
    rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]; ring
  nlinarith

theorem jointInner_self_eq_jointFrobNormSq (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X X = jointFrobNormSq X := by
  rw [jointInner_def, jointFrobNormSq_def,
    Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
    Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]; rfl

theorem jointFrobNormSq_nonneg (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : 0 ≤ jointFrobNormSq X := by
  rw [jointFrobNormSq_def]; positivity

theorem jointFrobNorm_nonneg (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : 0 ≤ jointFrobNorm X := by
  rw [jointFrobNorm_def]; exact Real.sqrt_nonneg _

theorem jointFrobNorm_sq (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointFrobNorm X ^ 2 = jointFrobNormSq X := by
  rw [jointFrobNorm_def]; exact Real.sq_sqrt (jointFrobNormSq_nonneg X)

theorem jointInner_self_eq_sq (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X X = jointFrobNorm X ^ 2 := by
  rw [jointInner_self_eq_jointFrobNormSq, jointFrobNorm_sq]

theorem jointFrobNorm_neg (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointFrobNorm (-X) = jointFrobNorm X := by
  have h1 : Matrix.schattenNorm 2 (-X.1) = Matrix.schattenNorm 2 X.1 := by
    simpa using Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 2) (-1 : ℂ) X.1
  have h2 : Matrix.schattenNorm 2 (-X.2) = Matrix.schattenNorm 2 X.2 := by
    simpa using Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 2) (-1 : ℂ) X.2
  simp [jointFrobNorm_def, jointFrobNormSq_def, h1, h2]

theorem jointFrobNorm_add_le (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointFrobNorm (X + Y) ≤ jointFrobNorm X + jointFrobNorm Y := by
  rw [jointFrobNorm_def, jointFrobNorm_def, jointFrobNorm_def, jointFrobNormSq_def,
    jointFrobNormSq_def, jointFrobNormSq_def]
  simp only [Prod.fst_add, Prod.snd_add]
  have h1 := Matrix.schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 2) X.1 Y.1
  have h2 := Matrix.schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 2) X.2 Y.2
  have hn1 := Matrix.schattenNorm_nonneg 2 (X.1 + Y.1)
  have hn2 := Matrix.schattenNorm_nonneg 2 (X.2 + Y.2)
  exact (Real.sqrt_le_sqrt (by nlinarith)).trans sqrt_add_sq_le_add_sqrt

theorem jointFrobNorm_eq_zero_iff {X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} :
    jointFrobNorm X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hsq : jointFrobNormSq X = 0 := by rw [← jointFrobNorm_sq, h]; ring
    rw [jointFrobNormSq_def] at hsq
    have h1 : Matrix.schattenNorm 2 X.1 = 0 := by
      nlinarith [sq_nonneg (Matrix.schattenNorm 2 X.1), sq_nonneg (Matrix.schattenNorm 2 X.2)]
    have h2 : Matrix.schattenNorm 2 X.2 = 0 := by
      nlinarith [sq_nonneg (Matrix.schattenNorm 2 X.1), sq_nonneg (Matrix.schattenNorm 2 X.2)]
    exact Prod.ext ((Matrix.schattenNorm_eq_zero_iff (by norm_num : (0 : ℝ) < 2)).mp h1)
      ((Matrix.schattenNorm_eq_zero_iff (by norm_num : (0 : ℝ) < 2)).mp h2)
  · rintro rfl
    simp [jointFrobNorm_def, jointFrobNormSq_def,
      Matrix.schattenNorm_zero (by norm_num : (0 : ℝ) < 2)]

/-- Cauchy–Schwarz inequality for `jointInner` and `jointFrobNorm`. -/
theorem jointInner_le_jointFrobNorm_mul (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X Y ≤ jointFrobNorm Y * jointFrobNorm X := by
  rcases eq_or_lt_of_le (jointFrobNorm_nonneg X) with hX | hX
  · have hX0 : X = 0 := jointFrobNorm_eq_zero_iff.mp hX.symm
    subst hX0; rw [jointInner_zero_left, ← hX, mul_zero]
  · rcases eq_or_lt_of_le (jointFrobNorm_nonneg Y) with hY | hY
    · have hY0 : Y = 0 := jointFrobNorm_eq_zero_iff.mp hY.symm
      subst hY0; rw [jointInner_zero_right, ← hY, zero_mul]
    · have hnn : 0 ≤ jointInner (jointFrobNorm Y • X - jointFrobNorm X • Y)
          (jointFrobNorm Y • X - jointFrobNorm X • Y) := by
        rw [jointInner_self_eq_jointFrobNormSq]; exact jointFrobNormSq_nonneg _
      simp only [jointInner_sub_left, jointInner_sub_right, jointInner_smul_left,
        jointInner_smul_right, jointInner_comm Y X] at hnn
      rw [jointInner_self_eq_sq X, jointInner_self_eq_sq Y] at hnn
      exact (mul_le_mul_iff_of_pos_left
        (by positivity : 0 < 2 * jointFrobNorm X * jointFrobNorm Y)).mp (by nlinarith)

theorem jointSchattenOneNorm_nonneg (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    0 ≤ jointSchattenOneNorm X := by
  rw [jointSchattenOneNorm_def]; exact Real.sqrt_nonneg _

theorem jointSchattenOneNorm_sq (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointSchattenOneNorm X ^ 2 =
      Matrix.schattenNorm 1 X.1 ^ 2 + Matrix.schattenNorm 1 X.2 ^ 2 := by
  rw [jointSchattenOneNorm_def]; exact Real.sq_sqrt (by positivity)

theorem jointSchattenOneNorm_neg (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointSchattenOneNorm (-X) = jointSchattenOneNorm X := by
  have h1 : Matrix.schattenNorm 1 (-X.1) = Matrix.schattenNorm 1 X.1 := by
    simpa using Matrix.schattenNorm_smul zero_lt_one (-1 : ℂ) X.1
  have h2 : Matrix.schattenNorm 1 (-X.2) = Matrix.schattenNorm 1 X.2 := by
    simpa using Matrix.schattenNorm_smul zero_lt_one (-1 : ℂ) X.2
  simp [jointSchattenOneNorm_def, h1, h2]

theorem jointSchattenOneNorm_add_le (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointSchattenOneNorm (X + Y) ≤ jointSchattenOneNorm X + jointSchattenOneNorm Y := by
  rw [jointSchattenOneNorm_def, jointSchattenOneNorm_def, jointSchattenOneNorm_def]
  simp only [Prod.fst_add, Prod.snd_add]
  have h1 := Matrix.schattenNorm_add_le le_rfl X.1 Y.1
  have h2 := Matrix.schattenNorm_add_le le_rfl X.2 Y.2
  have hn1 := Matrix.schattenNorm_nonneg 1 (X.1 + Y.1)
  have hn2 := Matrix.schattenNorm_nonneg 1 (X.2 + Y.2)
  exact (Real.sqrt_le_sqrt (by nlinarith)).trans sqrt_add_sq_le_add_sqrt

theorem jointSchattenOneNorm_eq_zero_iff {X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} :
    jointSchattenOneNorm X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hsq : Matrix.schattenNorm 1 X.1 ^ 2 + Matrix.schattenNorm 1 X.2 ^ 2 = 0 := by
      rw [← jointSchattenOneNorm_sq, h]; ring
    have h1 : Matrix.schattenNorm 1 X.1 = 0 := by
      nlinarith [sq_nonneg (Matrix.schattenNorm 1 X.1), sq_nonneg (Matrix.schattenNorm 1 X.2)]
    have h2 : Matrix.schattenNorm 1 X.2 = 0 := by
      nlinarith [sq_nonneg (Matrix.schattenNorm 1 X.1), sq_nonneg (Matrix.schattenNorm 1 X.2)]
    exact Prod.ext ((Matrix.schattenNorm_eq_zero_iff zero_lt_one).mp h1)
      ((Matrix.schattenNorm_eq_zero_iff zero_lt_one).mp h2)
  · rintro rfl
    simp [jointSchattenOneNorm_def, Matrix.schattenNorm_zero zero_lt_one]

theorem jointOpNorm_nonneg (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : 0 ≤ jointOpNorm X := by
  rw [jointOpNorm_def]; exact Real.sqrt_nonneg _

theorem jointOpNorm_sq (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointOpNorm X ^ 2 = ‖X.1‖ ^ 2 + ‖X.2‖ ^ 2 := by
  rw [jointOpNorm_def]; exact Real.sq_sqrt (by positivity)

private lemma re_trace_mul_le_l2_opNorm_mul_schattenOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Complex.re (Aᴴ * B).trace ≤ ‖B‖ * Matrix.schattenNorm 1 A := by
  calc Complex.re (Aᴴ * B).trace
      ≤ ‖(Aᴴ * B).trace‖ := Complex.re_le_norm _
    _ ≤ Matrix.schattenNorm 1 (Aᴴ * B) := Matrix.norm_trace_le_schattenNorm_one _
    _ ≤ Matrix.schattenNorm 1 Aᴴ * ‖B‖ := Matrix.schattenNorm_mul_le_mul_l2_opNorm one_pos _ _
    _ = ‖B‖ * Matrix.schattenNorm 1 A := by rw [Matrix.schattenNorm_conjTranspose one_pos, mul_comm]

/-- **Matrix Schatten 1–∞ Hölder inequality** on the product space:
for any `X, Y`, `jointInner X Y ≤ jointOpNorm Y * jointSchattenOneNorm X`. -/
theorem jointInner_le_jointOpNorm_mul_jointSchattenOneNorm
    (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X Y ≤ jointOpNorm Y * jointSchattenOneNorm X := by
  rw [jointInner_def, jointOpNorm_def, jointSchattenOneNorm_def]
  exact (add_le_add (re_trace_mul_le_l2_opNorm_mul_schattenOne X.1 Y.1)
    (re_trace_mul_le_l2_opNorm_mul_schattenOne X.2 Y.2)).trans two_dim_cauchy_schwarz

end NormAlgebra

/-! ### Section 3: Convexity and Compactness of Spectraplexes (`thm:convex`, `thm:compact`) -/

/-- **Convexity of the spectraplex (`thm:convex`)**: the spectraplex of density matrices on `ι` is
convex over `ℝ`. -/
theorem convex_spectraplex (ι : Type*) [Fintype ι] :
    Convex ℝ (spectraplex ι) := by
  rw [spectraplex_def]; exact Matrix.convex_setOf_isDensityMatrix

/-- **Convexity of the joint spectraplex (`thm:convex`)**: `C = A × B` is convex over `ℝ`. -/
theorem convex_jointSpectraplex (ιA ιB : Type*) [Fintype ιA] [Fintype ιB] :
    Convex ℝ (jointSpectraplex ιA ιB) := by
  rw [jointSpectraplex_def]; exact (convex_spectraplex ιA).prod (convex_spectraplex ιB)

/-- Every density matrix has L2 operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_mem_spectraplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X ∈ spectraplex ι) : ‖X‖ ≤ 1 := by
  have hdm : X.IsDensityMatrix := mem_spectraplex_iff.mp hX
  calc ‖X‖ ≤ Matrix.schattenNorm 1 X := Matrix.l2_opNorm_le_schattenNorm one_pos X
    _ = (Complex.re ((CFC.abs X ^ (1 : ℝ)).trace)) ^ (1 / (1 : ℝ)) :=
        Matrix.schattenNorm_eq_re_trace_rpow 1 X
    _ = Complex.re X.trace := by
        rw [Matrix.abs_of_posSemidef hdm.posSemidef, div_one, Real.rpow_one,
          CFC.rpow_one (ha := hdm.posSemidef.nonneg)]
    _ = 1 := by rw [hdm.trace, Complex.one_re]

/-- The spectraplex of density matrices on `ι` is closed. -/
theorem isClosed_spectraplex (ι : Type*) [Fintype ι] :
    IsClosed (spectraplex ι) := by
  have heq : spectraplex ι =
      {X : Matrix ι ι ℂ | Xᴴ = X} ∩
        (⋂ x : ι → ℂ, {X : Matrix ι ι ℂ | 0 ≤ Complex.re (star x ⬝ᵥ X *ᵥ x) ∧
          0 = Complex.im (star x ⬝ᵥ X *ᵥ x)}) ∩
        {X : Matrix ι ι ℂ | X.trace = 1} := by
    ext X
    simp only [mem_spectraplex_iff, Matrix.isDensityMatrix_iff,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, mem_inter_iff,
      mem_ofPred_eq, mem_iInter, Complex.le_def, Complex.zero_re, Complex.zero_im]
  rw [heq]
  refine ((isClosed_eq ?_ continuous_id).inter (isClosed_iInter fun x ↦ ?_)).inter
    (isClosed_eq ?_ continuous_const)
  · exact continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
  · have hcont : Continuous fun X : Matrix ι ι ℂ ↦ star x ⬝ᵥ X *ᵥ x := by
      simp only [dotProduct, mulVec]; fun_prop
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp hcont))
  · have htr : Continuous fun X : Matrix ι ι ℂ ↦ X.trace := by
      simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
    exact htr

/-- **Compactness of the spectraplex (`thm:compact`)**: the spectraplex is compact in the matrix
norm topology. -/
theorem isCompact_spectraplex (ι : Type*) [Fintype ι] :
    IsCompact (spectraplex ι) := by
  classical
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_spectraplex ι) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix ι ι ℂ)]
  exact ⟨1, fun X hX ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using l2_opNorm_le_one_of_mem_spectraplex hX⟩

/-- **Compactness of the joint spectraplex (`thm:compact`)**: `C = A × B` is compact. -/
theorem isCompact_jointSpectraplex (ιA ιB : Type*) [Fintype ιA] [Fintype ιB] :
    IsCompact (jointSpectraplex ιA ιB) := by
  rw [jointSpectraplex_def]; exact (isCompact_spectraplex ιA).prod (isCompact_spectraplex ιB)

/-- The joint spectraplex is nonempty whenever both index types are nonempty. -/
theorem jointSpectraplex_nonempty (ιA ιB : Type*) [Fintype ιA] [Fintype ιB]
    [Nonempty ιA] [Nonempty ιB] : (jointSpectraplex ιA ιB).Nonempty := by
  classical
  exact ⟨initJointState ιA ιB, initJointState_mem_jointSpectraplex ιA ιB⟩

end Papers.arxiv_2311_10859

end
