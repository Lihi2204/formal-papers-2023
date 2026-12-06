module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Yannick
   Sire, "Nonlocal degenerate Isaacs operators: H&ouml;lder regularity", arXiv:2310.11111,
   https://arxiv.org/abs/2310.11111, DOI: https://doi.org/10.4310/mrl.260112002107. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.OrientedDistance
public import PaperLib.Analysis.FractionalSobolev.InteriorBall
public import PaperLib.Analysis.SpecialFunctions.RieszMellin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Nonlocal Degenerate Isaacs Operators: Core Definitions and Viscosity API

This module defines the directional fractional operators $\mathcal{I}_\xi u$, the strongly
degenerate nonlocal Isaacs operator $\mathcal{I} u = \inf_{\xi \in \mathbb{S}^{N-1}}
\mathcal{I}_\xi u + \sup_{\xi \in \mathbb{S}^{N-1}} \mathcal{I}_\xi u$, and viscosity
subsolutions, supersolutions, solutions, and exterior Dirichlet solutions on
`EuclideanSpace ℝ (Fin N)`. It relates the canonical exterior distance `Metric.domainDist` to
`Metric.inwardSignedDist` and `frontier Ω`, and establishes $C^2$ second-difference bounds,
integrability and direction-uniform bounds, integral splitting, ellipticity, algebraic and dilation
invariances, interior-ball equivalence, classical consistency, and the limit
$\lim_{s \to 1^-} \mathcal{I}_\xi u(x) = \langle D^2 u(x)\xi, \xi \rangle$.

## Main declarations

* **Core operators and distance**: `secondDiff`, `directionalFracOp`, `isaacsOp`,
  `patchTest` (`_def` and `@[simp, grind =]` `_apply`),
  `domainDist_eq_max_inwardSignedDist_zero`, `domainDist_eq_infDist_frontier_of_mem`,
  `patchTest_of_mem_closedBall`, `patchTest_of_notMem_closedBall`, `patchTest_self`,
  `measurable_patchTest`, `isBounded_range_patchTest`.
* **Viscosity solutions**: `IsViscositySubsolution`, `IsViscositySupersolution`,
  `IsViscositySolution`, `IsDirichletViscositySolution` (`_def` and `@[simp, grind =]` `_iff`),
  `IsViscositySolution.continuousOn`, `IsDirichletViscositySolution.isBounded_range`,
  `IsDirichletViscositySolution.measurable`.
* **Integrability, bounds, and splitting**: `secondDiff_le_of_contDiffOn_two`,
  `integrableOn_secondDiff_div_rpow_of_c2_near`, `exists_bound_directionalFracOp_of_c2_near`,
  `bddBelow_directionalFracOp_of_c2_near`, `bddAbove_directionalFracOp_of_c2_near`,
  `directionalFracOp_eq_split`, `directionalFracOp_patchTest_eq_split`.
* **Monotonicity, algebra, and viscosity invariance**: `directionalFracOp_le_of_le_of_eq`,
  `isaacsOp_le_of_le_of_eq`, `isaacsOp_le_of_c2_near`, `directionalFracOp_neg`, `isaacsOp_neg`,
  `directionalFracOp_const_mul`, `isaacsOp_const_mul`, `directionalFracOp_add_const`,
  `isaacsOp_add_const`, `directionalFracOp_const`, `isaacsOp_const`,
  `directionalFracOp_comp_smul`, `isaacsOp_comp_smul`, `IsViscositySubsolution.neg`,
  `IsViscositySupersolution.neg`, `IsViscositySolution.neg`,
  `IsDirichletViscositySolution.neg`, `IsViscositySubsolution.comp_smul`,
  `IsViscositySupersolution.comp_smul`, `IsViscositySolution.comp_smul`,
  `IsViscositySubsolution.le_isaacsOp_of_global_touch`,
  `IsViscositySupersolution.isaacsOp_le_of_global_touch`,
  `isViscositySubsolution_iff_closedBall_subset`,
  `isViscositySupersolution_iff_closedBall_subset`, `isViscositySubsolution_of_classical`,
  `isViscositySupersolution_of_classical`, `isViscositySolution_of_classical`.
* **Second-order asymptotics**: `tendsto_directionalFracOp_one_left`.

## Source correspondence

Read against `main.tex`:

* `\label{not}`: `secondDiff`.
* `\label{eq1}`: `directionalFracOp`, `tendsto_directionalFracOp_one_left`.
* `\label{eq2}`: `isaacsOp`.
* `\label{dist}`, `\label{5eq1}`: `Metric.domainDist`,
  `domainDist_eq_infDist_frontier_of_mem`, `domainDist_eq_max_inwardSignedDist_zero`.
* `\label{eq3}`: `patchTest`, `IsViscositySubsolution`, `IsViscositySupersolution`,
  `IsViscositySolution`.
* `\label{eqDir2}`: `IsDirichletViscositySolution`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open PaperLib.Metric (domainDist domainDist_apply)
open scoped Pointwise Topology

namespace Papers.arxiv_2310_11111

section RealHelpers

private lemma exists_abs_le_of_isBounded_range {α : Type*} {u : α → ℝ}
    (hu : Bornology.IsBounded (Set.range u)) : ∃ B : ℝ, ∀ x, |u x| ≤ B := by
  obtain ⟨B, hB⟩ := hu.subset_closedBall (0 : ℝ)
  refine ⟨B, fun x ↦ ?_⟩
  have hx := hB ⟨x, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx

private lemma isBounded_range_neg {α : Type*} {u : α → ℝ}
    (hu : Bornology.IsBounded (Set.range u)) : Bornology.IsBounded (Set.range (-u)) := by
  have h : Set.range (-u) = -Set.range u := by
    ext y
    simp only [mem_range, Set.mem_neg, Pi.neg_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by linarith⟩, fun ⟨x, hx⟩ ↦ ⟨x, by linarith⟩⟩
  rw [h]; exact hu.neg

private lemma image_smul_eq {α : Type*} {s : Set α} {f g : α → ℝ} {c : ℝ}
    (h : ∀ x, g x = c * f x) : g '' s = c • (f '' s) := by
  ext y
  simp only [mem_image, mem_smul_set, smul_eq_mul]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, by rw [← hy, h]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, by rw [← hy, h]⟩⟩

private lemma secondDiff_sub_le_of_hasDerivAt {g g' g'' : ℝ → ℝ} {r c M : ℝ}
    (hg : ∀ t ∈ Set.Icc (-r) r, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc (-r) r, HasDerivAt g' (g'' t) t)
    (hbound : ∀ t ∈ Set.Icc (-r) r, |g'' t - c| ≤ M)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτr : τ ≤ r) :
    (g τ + g (-τ) - 2 * g 0) - c * τ ^ 2 ≤ M * τ ^ 2 := by
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) r, g' t - g' (-t) - 2 * c * t ≤ 2 * M * t := by
    intro t ht
    let f₁ : ℝ → ℝ := fun u ↦ g' u - c * u
    have hf₁ : ∀ u ∈ Set.Icc (-t) t, HasDerivAt f₁ (g'' u - c) u := fun u hu ↦ by
      have hd := (hg' u ⟨by linarith [hu.1, ht.2], by linarith [hu.2, ht.2]⟩).sub
        ((hasDerivAt_id' u).const_mul c)
      rwa [mul_one] at hd
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f₁) (f' := fun u ↦ g'' u - c) (s := Set.Icc (-t) t)
      (fun u hu ↦ (hf₁ u hu).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [Real.norm_eq_abs]
        exact hbound u ⟨by linarith [hu.1, ht.2], by linarith [hu.2, ht.2]⟩)
      (convex_Icc (-t) t) ⟨le_rfl, by linarith [ht.1]⟩ ⟨by linarith [ht.1], le_rfl⟩
    have h1 : f₁ t - f₁ (-t) = g' t - g' (-t) - 2 * c * t := by dsimp only [f₁]; ring
    have h2 : ‖t - (-t)‖ = 2 * t := by
      rw [show t - (-t) = 2 * t by ring, Real.norm_of_nonneg (by linarith [ht.1])]
    rw [h1, Real.norm_eq_abs, h2] at hle
    exact (le_abs_self _).trans (by linarith)
  let k : ℝ → ℝ := fun u ↦ (g u + g (-u) - 2 * g 0) - c * u ^ 2 - M * u ^ 2
  have hk : ∀ t ∈ Set.Icc (0 : ℝ) r,
      HasDerivAt k (g' t - g' (-t) - 2 * c * t - 2 * M * t) t := fun t ht ↦ by
    have hpos := hg t ⟨by linarith [ht.1], ht.2⟩
    have hneg_r := (hg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t (hasDerivAt_neg t)
    have hneg : HasDerivAt (fun u ↦ g (-u)) (-g' (-t)) t := by rwa [mul_neg_one] at hneg_r
    have hsqc : HasDerivAt (fun u : ℝ ↦ c * u ^ 2) (2 * c * t) t := by
      have h := (hasDerivAt_pow 2 t).const_mul c
      rwa [show c * ((2 : ℕ) * t ^ (2 - 1)) = 2 * c * t by push_cast; ring] at h
    have hsqM : HasDerivAt (fun u : ℝ ↦ M * u ^ 2) (2 * M * t) t := by
      have h := (hasDerivAt_pow 2 t).const_mul M
      rwa [show M * ((2 : ℕ) * t ^ (2 - 1)) = 2 * M * t by push_cast; ring] at h
    have hall := (((hpos.add hneg).sub_const (2 * g 0)).sub hsqc).sub hsqM
    rwa [show g' t + -g' (-t) - 2 * c * t - 2 * M * t =
      g' t - g' (-t) - 2 * c * t - 2 * M * t by ring] at hall
  have hanti : AntitoneOn k (Set.Icc 0 r) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      (fun t ht ↦ (hk t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hk t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hk t (interior_subset ht)).deriv]
        linarith [hdiff t (interior_subset ht)])
  have hle := hanti ⟨le_rfl, hτ₀.trans hτr⟩ ⟨hτ₀, hτr⟩ hτ₀
  have hk0 : k 0 = 0 := by simp only [k, neg_zero, zero_pow two_ne_zero]; ring
  dsimp only [k] at hle; linarith

private lemma abs_secondDiff_sub_le_of_hasDerivAt {g g' g'' : ℝ → ℝ} {r c M : ℝ}
    (hg : ∀ t ∈ Set.Icc (-r) r, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc (-r) r, HasDerivAt g' (g'' t) t)
    (hbound : ∀ t ∈ Set.Icc (-r) r, |g'' t - c| ≤ M)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτr : τ ≤ r) :
    |(g τ + g (-τ) - 2 * g 0) - c * τ ^ 2| ≤ M * τ ^ 2 := by
  refine abs_le.mpr ⟨?_, secondDiff_sub_le_of_hasDerivAt hg hg' hbound hτ₀ hτr⟩
  have hlow := secondDiff_sub_le_of_hasDerivAt (g := fun t ↦ -g t) (g' := fun t ↦ -g' t)
    (g'' := fun t ↦ -g'' t) (c := -c) (M := M)
    (fun t ht ↦ (hg t ht).neg) (fun t ht ↦ (hg' t ht).neg)
    (fun t ht ↦ by rw [show -g'' t - -c = -(g'' t - c) by ring, abs_neg]; exact hbound t ht)
    hτ₀ hτr
  linarith

private lemma tendsto_fracLaplacianConst_div_two_mul_one_sub :
    Tendsto (fun s : ℝ ↦ Real.fracLaplacianConst (2 * s) / (2 * (1 - s))) (𝓝[<] 1) (𝓝 1) := by
  have hGamma : Tendsto (fun s : ℝ ↦ Real.Gamma (1 + 2 * s) / 2) (𝓝 1) (𝓝 1) := by
    have hcont : ContinuousAt Real.Gamma (3 : ℝ) :=
      (Real.differentiableAt_Gamma (fun m ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt
    have hlin : Tendsto (fun s : ℝ ↦ 1 + 2 * s) (𝓝 1) (𝓝 (3 : ℝ)) := by
      have h := ((tendsto_id (x := 𝓝 (1 : ℝ))).const_mul (2 : ℝ)).const_add (1 : ℝ)
      rwa [show (1 : ℝ) + 2 * 1 = 3 by norm_num] at h
    have hG3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
        show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      norm_num
    have hdiv := (hcont.tendsto.comp hlin).div_const (2 : ℝ)
    rwa [hG3, div_self (two_ne_zero : (2 : ℝ) ≠ 0)] at hdiv
  have hsinc : Tendsto (fun s : ℝ ↦ Real.sinc (Real.pi * (1 - s))) (𝓝 1) (𝓝 1) := by
    have hsub : Tendsto (fun s : ℝ ↦ Real.pi * (1 - s)) (𝓝 1) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_id (x := 𝓝 (1 : ℝ)))).const_mul
        Real.pi
      rwa [sub_self, mul_zero] at h
    have h := (Real.continuous_sinc.continuousAt (x := (0 : ℝ))).tendsto.comp hsub
    rw [Real.sinc_zero] at h
    exact h
  have hprod : Tendsto
      (fun s : ℝ ↦ (Real.Gamma (1 + 2 * s) / 2) * Real.sinc (Real.pi * (1 - s)))
      (𝓝[<] 1) (𝓝 1) := by
    have h := (hGamma.mul hsinc).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [mul_one] at h
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.ne'
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h1s), Real.fracLaplacianConst_def,
    show Real.pi * (2 * s) / 2 = Real.pi * s by ring,
    show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.sin_pi_sub]
  field_simp [Real.pi_ne_zero, h1s]

private lemma tendsto_fracLaplacianConst_two_mul_one_left :
    Tendsto (fun s : ℝ ↦ Real.fracLaplacianConst (2 * s)) (𝓝[<] 1) (𝓝 0) := by
  have hlin : Tendsto (fun s : ℝ ↦ 2 * (1 - s)) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ ↦ 2 * (1 - s)) (𝓝[<] 1) (𝓝 (2 * (1 - 1))) :=
      ((tendsto_const_nhds.sub tendsto_id).const_mul 2).mono_left nhdsWithin_le_nhds
    rwa [sub_self, mul_zero] at h
  have hmul := tendsto_fracLaplacianConst_div_two_mul_one_sub.mul hlin
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
  exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hs.ne'))

private lemma integral_Ioo_sq_div_rpow {δ s : ℝ} (hδ : 0 < δ) (hs₁ : s < 1) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ 2 / τ ^ (1 + 2 * s)) (Set.Ioo 0 δ) ∧
      ∫ τ in Set.Ioo (0 : ℝ) δ, τ ^ 2 / τ ^ (1 + 2 * s) = δ ^ (2 - 2 * s) / (2 * (1 - s)) := by
  have hrew : EqOn (fun τ : ℝ ↦ τ ^ 2 / τ ^ (1 + 2 * s)) (fun τ : ℝ ↦ τ ^ (1 - 2 * s))
      (Set.Ioo 0 δ) := fun τ hτ ↦ by
    dsimp only; rw [← Real.rpow_two τ, ← Real.rpow_sub hτ.1]; congr 1; ring
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ)
    (by linarith : -1 < 1 - 2 * s)
  have hIoo : IntegrableOn (fun τ : ℝ ↦ τ ^ (1 - 2 * s)) (Set.Ioo 0 δ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp hi).mono_set Set.Ioo_subset_Ioc_self
  refine ⟨hIoo.congr_fun (fun τ hτ ↦ (hrew hτ).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hrew, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hδ.le,
    integral_rpow (Or.inl (by linarith : -1 < 1 - 2 * s)),
    show 1 - 2 * s + 1 = 2 - 2 * s by ring,
    Real.zero_rpow (by linarith : (2 - 2 * s : ℝ) ≠ 0), sub_zero,
    show 2 - 2 * s = 2 * (1 - s) by ring]

private lemma tendsto_near_and_tail_factors {δ B : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℝ ↦ Real.fracLaplacianConst (2 * s) * (δ ^ (2 - 2 * s) / (2 * (1 - s))))
        (𝓝[<] 1) (𝓝 1) ∧
      Tendsto (fun s : ℝ ↦ Real.fracLaplacianConst (2 * s) * (4 * B * (δ ^ (-2 * s) / (2 * s))))
        (𝓝[<] 1) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ δ ^ (2 - 2 * s)) (𝓝[<] 1) (𝓝 1) := by
    have hexp : Tendsto (fun s : ℝ ↦ 2 - 2 * s) (𝓝[<] 1) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ ↦ 2 - 2 * s) (𝓝[<] 1) (𝓝 (2 - 2 * 1)) :=
        (tendsto_const_nhds.sub (tendsto_id.const_mul 2)).mono_left nhdsWithin_le_nhds
      rwa [mul_one, sub_self] at h
    simpa only [Real.rpow_zero] using tendsto_const_nhds.rpow hexp (Or.inl hδ.ne')
  have hCJ : Tendsto
      (fun s : ℝ ↦ Real.fracLaplacianConst (2 * s) * (δ ^ (2 - 2 * s) / (2 * (1 - s))))
      (𝓝[<] 1) (𝓝 1) := by
    have hp := tendsto_fracLaplacianConst_div_two_mul_one_sub.mul h1
    rw [mul_one] at hp; exact hp.congr fun s ↦ by ring
  have hδpow : Tendsto (fun s : ℝ ↦ δ ^ (-2 * s)) (𝓝[<] 1) (𝓝 (δ ^ (-2 : ℝ))) := by
    have hexp : Tendsto (fun s : ℝ ↦ -2 * s) (𝓝[<] 1) (𝓝 (-2 : ℝ)) := by
      have h : Tendsto (fun s : ℝ ↦ -2 * s) (𝓝[<] 1) (𝓝 (-2 * 1)) :=
        (tendsto_id.const_mul (-2 : ℝ)).mono_left nhdsWithin_le_nhds
      rwa [mul_one] at h
    exact tendsto_const_nhds.rpow hexp (Or.inl hδ.ne')
  have hden : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[<] 1) (𝓝 (2 : ℝ)) := by
    have h : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[<] 1) (𝓝 (2 * 1)) :=
      (tendsto_id.const_mul (2 : ℝ)).mono_left nhdsWithin_le_nhds
    rwa [mul_one] at h
  have htail : Tendsto
      (fun s : ℝ ↦ Real.fracLaplacianConst (2 * s) * (4 * B * (δ ^ (-2 * s) / (2 * s))))
      (𝓝[<] 1) (𝓝 0) := by
    have h := tendsto_fracLaplacianConst_two_mul_one_left.mul
      ((hδpow.div hden two_ne_zero).const_mul (4 * B))
    rwa [zero_mul] at h
  exact ⟨hCJ, htail⟩

end RealHelpers

section CoreDefs

variable {N : ℕ}

/-! ### 1. Core operators, distance function, and patched test functions -/

/-- Centered symmetric second difference $\delta(u, x, y) = u(x + y) + u(x - y) - 2 u(x)$. -/
def secondDiff (u : EuclideanSpace ℝ (Fin N) → ℝ) (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  u (x + y) + u (x - y) - 2 * u x

/-- Definitional formula for `secondDiff`. -/
theorem secondDiff_def (u : EuclideanSpace ℝ (Fin N) → ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    secondDiff u x y = u (x + y) + u (x - y) - 2 * u x := by rfl

/-- Evaluation lemma for `secondDiff`. -/
@[simp, grind =]
theorem secondDiff_apply (u : EuclideanSpace ℝ (Fin N) → ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    secondDiff u x y = u (x + y) + u (x - y) - 2 * u x := by rfl

/-- Directional one-dimensional fractional operator of order $2s$ along direction $\xi$,
normalized by `Real.fracLaplacianConst (2 * s)`. -/
noncomputable def directionalFracOp (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.fracLaplacianConst (2 * s) *
    ∫ τ in Set.Ioi (0 : ℝ), secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s)

/-- Definitional formula for `directionalFracOp`. -/
theorem directionalFracOp_def (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    directionalFracOp s ξ u x = Real.fracLaplacianConst (2 * s) *
      ∫ τ in Set.Ioi (0 : ℝ), secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s) := by rfl

/-- Evaluation lemma for `directionalFracOp`. -/
@[simp, grind =]
theorem directionalFracOp_apply (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    directionalFracOp s ξ u x = Real.fracLaplacianConst (2 * s) *
      ∫ τ in Set.Ioi (0 : ℝ), secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s) := by rfl

/-- Strongly degenerate nonlocal Isaacs operator of order $2s$, summing the infimum and supremum
of `directionalFracOp s ξ u x` over unit directions $\xi \in \mathbb{S}^{N-1}$. -/
noncomputable def isaacsOp (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sInf ((fun ξ ↦ directionalFracOp s ξ u x) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) +
    sSup ((fun ξ ↦ directionalFracOp s ξ u x) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)

/-- Definitional formula for `isaacsOp`. -/
theorem isaacsOp_def (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    isaacsOp s u x =
      sInf ((fun ξ ↦ directionalFracOp s ξ u x) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) +
        sSup ((fun ξ ↦ directionalFracOp s ξ u x) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) := by rfl

/-- Evaluation lemma for `isaacsOp`. -/
@[simp, grind =]
theorem isaacsOp_apply (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    isaacsOp s u x =
      sInf ((fun ξ ↦ directionalFracOp s ξ u x) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) +
        sSup ((fun ξ ↦ directionalFracOp s ξ u x) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) := by rfl

/-- `Metric.domainDist Ω` equals the positive part of `Metric.inwardSignedDist Ω`. -/
theorem domainDist_eq_max_inwardSignedDist_zero (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    domainDist Ω x = max (Metric.inwardSignedDist Ω x) 0 := by
  by_cases hx : x ∈ closure Ω
  · rw [domainDist_apply, Metric.inwardSignedDist_apply, Metric.infDist_zero_of_mem_closure hx,
      sub_zero, max_eq_left Metric.infDist_nonneg]
  · have hΩc : Metric.infDist x Ωᶜ = 0 :=
      Metric.infDist_zero_of_mem fun h ↦ hx (subset_closure h)
    rw [domainDist_apply, Metric.inwardSignedDist_apply, hΩc, zero_sub,
      max_eq_right (neg_nonpos.mpr Metric.infDist_nonneg)]

/-- For every `x ∈ Ω`, `Metric.domainDist Ω x` equals the distance from `x` to `frontier Ω`. -/
theorem domainDist_eq_infDist_frontier_of_mem {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    domainDist Ω x = Metric.infDist x (frontier Ω) := by
  rcases Ωᶜ.eq_empty_or_nonempty with hΩc | hΩc
  · rw [domainDist_apply, hΩc, compl_empty_iff.mp hΩc, frontier_univ]
  · have h1 := Metric.inwardSignedDist_eq_infDist_frontier_of_mem_closure ⟨x, hx⟩ hΩc
      (subset_closure hx)
    rwa [Metric.inwardSignedDist_apply, Metric.infDist_zero_of_mem hx, sub_zero] at h1

/-- Local patched test function equal to `φ` on `Metric.closedBall x₀ r` and `u` outside. -/
noncomputable def patchTest (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ)
    (φ u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ := by
  classical exact if ‖x - x₀‖ ≤ r then φ x else u x

/-- Definitional formula for `patchTest`. -/
theorem patchTest_def (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ)
    (φ u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    patchTest x₀ r φ u x = if ‖x - x₀‖ ≤ r then φ x else u x := by classical rfl

/-- Evaluation lemma for `patchTest`. -/
@[simp, grind =]
theorem patchTest_apply (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ)
    (φ u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    patchTest x₀ r φ u x = if ‖x - x₀‖ ≤ r then φ x else u x := by classical rfl

/-- Inside `Metric.closedBall x₀ r`, `patchTest x₀ r φ u` agrees with `φ`. -/
theorem patchTest_of_mem_closedBall {x₀ x : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    {φ u : EuclideanSpace ℝ (Fin N) → ℝ} (hx : x ∈ Metric.closedBall x₀ r) :
    patchTest x₀ r φ u x = φ x := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx; simp only [patchTest_apply, hx, ↓reduceIte]

/-- Outside `Metric.closedBall x₀ r`, `patchTest x₀ r φ u` agrees with `u`. -/
theorem patchTest_of_notMem_closedBall {x₀ x : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    {φ u : EuclideanSpace ℝ (Fin N) → ℝ} (hx : x ∉ Metric.closedBall x₀ r) :
    patchTest x₀ r φ u x = u x := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx; simp only [patchTest_apply, hx, ↓reduceIte]

/-- At the center `x₀`, `patchTest x₀ r φ u x₀ = φ x₀` whenever `0 ≤ r`. -/
theorem patchTest_self {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    {φ u : EuclideanSpace ℝ (Fin N) → ℝ} (hr : 0 ≤ r) : patchTest x₀ r φ u x₀ = φ x₀ :=
  patchTest_of_mem_closedBall (Metric.mem_closedBall_self hr)

/-- If `φ` is continuous on `Metric.closedBall x₀ r` and `u` is measurable, then
`patchTest x₀ r φ u` is measurable. -/
theorem measurable_patchTest {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    {φ u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x₀ r)) (hu : Measurable u) :
    Measurable (patchTest x₀ r φ u) := by
  intro t ht
  set B : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall x₀ r
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hpre : patchTest x₀ r φ u ⁻¹' t = (B ∩ φ ⁻¹' t) ∪ (Bᶜ ∩ u ⁻¹' t) := by
    ext x
    by_cases hx : x ∈ B
    · simp only [mem_preimage, patchTest_of_mem_closedBall hx, mem_union, mem_inter_iff,
        mem_compl_iff, hx, true_and, not_true_eq_false, false_and, or_false]
    · simp only [mem_preimage, patchTest_of_notMem_closedBall hx, mem_union, mem_inter_iff,
        mem_compl_iff, hx, false_and, not_false_eq_true, true_and, false_or]
  rw [hpre]
  refine MeasurableSet.union ?_ (hB.compl.inter (hu ht))
  have himg : (Subtype.val : B → EuclideanSpace ℝ (Fin N)) '' ((B.domRestrict φ) ⁻¹' t) =
      B ∩ φ ⁻¹' t := by
    ext x; exact ⟨fun ⟨⟨_, hy⟩, hyt, h⟩ ↦ h ▸ ⟨hy, hyt⟩, fun ⟨hx, hxt⟩ ↦ ⟨⟨x, hx⟩, hxt, rfl⟩⟩
  rw [← himg]
  exact (MeasurableEmbedding.subtype_coe hB).measurableSet_image.mpr (hφ.domRestrict.measurable ht)

/-- If `φ` is continuous on `Metric.closedBall x₀ r` and `u` has bounded range, then
`patchTest x₀ r φ u` has bounded range. -/
theorem isBounded_range_patchTest {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    {φ u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x₀ r)) (hu : Bornology.IsBounded (Set.range u)) :
    Bornology.IsBounded (Set.range (patchTest x₀ r φ u)) := by
  refine (((isCompact_closedBall x₀ r).image_of_continuousOn hφ).isBounded.union hu).subset ?_
  rintro y ⟨x, rfl⟩
  by_cases hx : x ∈ Metric.closedBall x₀ r
  · exact Or.inl ⟨x, hx, (patchTest_of_mem_closedBall hx).symm⟩
  · exact Or.inr ⟨x, (patchTest_of_notMem_closedBall hx).symm⟩

/-! ### 2. Viscosity subsolutions, supersolutions, solutions, and Dirichlet solutions -/

/-- Viscosity subsolution of $\mathcal{I} u = f$ in `Ω` (order `2 * s`). -/
def IsViscositySubsolution (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧ Measurable u ∧
    ∀ x₀ ∈ Ω, ∀ r > 0, ∀ U : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen U → Metric.closedBall x₀ r ⊆ U →
      ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ U →
      φ x₀ = u x₀ → (∀ x ∈ Metric.closedBall x₀ r, u x ≤ φ x) →
      f x₀ ≤ isaacsOp s (patchTest x₀ r φ u) x₀

/-- Definitional formula for `IsViscositySubsolution`. -/
theorem isViscositySubsolution_def (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsViscositySubsolution s Ω f u =
      (UpperSemicontinuousOn u Ω ∧ Measurable u ∧
        ∀ x₀ ∈ Ω, ∀ r > 0, ∀ U : Set (EuclideanSpace ℝ (Fin N)),
          IsOpen U → Metric.closedBall x₀ r ⊆ U →
          ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ U →
          φ x₀ = u x₀ → (∀ x ∈ Metric.closedBall x₀ r, u x ≤ φ x) →
          f x₀ ≤ isaacsOp s (patchTest x₀ r φ u) x₀) := by rfl

/-- Characterization of `IsViscositySubsolution`. -/
@[simp, grind =]
theorem isViscositySubsolution_iff (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsViscositySubsolution s Ω f u ↔
      UpperSemicontinuousOn u Ω ∧ Measurable u ∧
        ∀ x₀ ∈ Ω, ∀ r > 0, ∀ U : Set (EuclideanSpace ℝ (Fin N)),
          IsOpen U → Metric.closedBall x₀ r ⊆ U →
          ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ U →
          φ x₀ = u x₀ → (∀ x ∈ Metric.closedBall x₀ r, u x ≤ φ x) →
          f x₀ ≤ isaacsOp s (patchTest x₀ r φ u) x₀ := by rfl

/-- Viscosity supersolution of $\mathcal{I} u = f$ in `Ω` (order `2 * s`). -/
def IsViscositySupersolution (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  LowerSemicontinuousOn u Ω ∧ Measurable u ∧
    ∀ x₀ ∈ Ω, ∀ r > 0, ∀ U : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen U → Metric.closedBall x₀ r ⊆ U →
      ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ U →
      φ x₀ = u x₀ → (∀ x ∈ Metric.closedBall x₀ r, φ x ≤ u x) →
      isaacsOp s (patchTest x₀ r φ u) x₀ ≤ f x₀

/-- Definitional formula for `IsViscositySupersolution`. -/
theorem isViscositySupersolution_def (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsViscositySupersolution s Ω f u =
      (LowerSemicontinuousOn u Ω ∧ Measurable u ∧
        ∀ x₀ ∈ Ω, ∀ r > 0, ∀ U : Set (EuclideanSpace ℝ (Fin N)),
          IsOpen U → Metric.closedBall x₀ r ⊆ U →
          ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ U →
          φ x₀ = u x₀ → (∀ x ∈ Metric.closedBall x₀ r, φ x ≤ u x) →
          isaacsOp s (patchTest x₀ r φ u) x₀ ≤ f x₀) := by rfl

/-- Characterization of `IsViscositySupersolution`. -/
@[simp, grind =]
theorem isViscositySupersolution_iff (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsViscositySupersolution s Ω f u ↔
      LowerSemicontinuousOn u Ω ∧ Measurable u ∧
        ∀ x₀ ∈ Ω, ∀ r > 0, ∀ U : Set (EuclideanSpace ℝ (Fin N)),
          IsOpen U → Metric.closedBall x₀ r ⊆ U →
          ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ U →
          φ x₀ = u x₀ → (∀ x ∈ Metric.closedBall x₀ r, φ x ≤ u x) →
          isaacsOp s (patchTest x₀ r φ u) x₀ ≤ f x₀ := by rfl

/-- Viscosity solution of $\mathcal{I} u = f$ in `Ω`: both a viscosity subsolution and a
viscosity supersolution. -/
def IsViscositySolution (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsViscositySubsolution s Ω f u ∧ IsViscositySupersolution s Ω f u

/-- Definitional formula for `IsViscositySolution`. -/
theorem isViscositySolution_def (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsViscositySolution s Ω f u =
      (IsViscositySubsolution s Ω f u ∧ IsViscositySupersolution s Ω f u) := by rfl

/-- Characterization of `IsViscositySolution`. -/
@[simp, grind =]
theorem isViscositySolution_iff (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsViscositySolution s Ω f u ↔
      IsViscositySubsolution s Ω f u ∧ IsViscositySupersolution s Ω f u := by rfl

/-- Every viscosity solution is continuous on `Ω`. -/
theorem IsViscositySolution.continuousOn {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsViscositySolution s Ω f u) :
    ContinuousOn u Ω :=
  continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨hu.2.1, hu.1.1⟩

/-- Viscosity solution of the homogeneous exterior Dirichlet problem $\mathcal{I} u = f$ in `Ω`,
$u = 0$ outside `Ω`, with `u` globally continuous on $\mathbb{R}^N$. -/
def IsDirichletViscositySolution (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  Continuous u ∧ IsViscositySolution s Ω f u ∧ ∀ x ∉ Ω, u x = 0

/-- Definitional formula for `IsDirichletViscositySolution`. -/
theorem isDirichletViscositySolution_def (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsDirichletViscositySolution s Ω f u =
      (Continuous u ∧ IsViscositySolution s Ω f u ∧ ∀ x ∉ Ω, u x = 0) := by rfl

/-- Characterization of `IsDirichletViscositySolution`. -/
@[simp, grind =]
theorem isDirichletViscositySolution_iff (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsDirichletViscositySolution s Ω f u ↔
      Continuous u ∧ IsViscositySolution s Ω f u ∧ ∀ x ∉ Ω, u x = 0 := by rfl

/-- A Dirichlet viscosity solution on a bounded set `Ω` has bounded range on $\mathbb{R}^N$. -/
theorem IsDirichletViscositySolution.isBounded_range {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDirichletViscositySolution s Ω f u)
    (hΩ : Bornology.IsBounded Ω) : Bornology.IsBounded (Set.range u) := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ.closure
  refine ((hcomp.image hu.1).isBounded.union
    (Bornology.isBounded_singleton (x := (0 : ℝ)))).subset ?_
  rintro y ⟨x, rfl⟩
  by_cases hx : x ∈ closure Ω
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr (by simp [hu.2.2 x (fun h ↦ hx (subset_closure h))])

/-- Every Dirichlet viscosity solution is measurable on $\mathbb{R}^N$. -/
theorem IsDirichletViscositySolution.measurable {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDirichletViscositySolution s Ω f u) :
    Measurable u := hu.1.measurable

end CoreDefs

/-! ### 3. Quadratic second-difference bounds, integrability, and uniform operator bounds -/

section C2Bounds

variable {N : ℕ}

private lemma abs_secondDiff_le_four_mul {u : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ}
    (hB : ∀ x, |u x| ≤ B) (x y : EuclideanSpace ℝ (Fin N)) :
    |secondDiff u x y| ≤ 4 * B := by
  rw [secondDiff_apply]
  calc |u (x + y) + u (x - y) - 2 * u x|
      ≤ |u (x + y) + u (x - y)| + |2 * u x| := abs_sub _ _
    _ ≤ (|u (x + y)| + |u (x - y)|) + 2 * |u x| := by
        rw [abs_mul, abs_two]; gcongr; exact abs_add_le _ _
    _ ≤ (B + B) + 2 * B := by linarith [hB (x + y), hB (x - y), hB x]
    _ = 4 * B := by ring

private lemma exists_closedBall_subset_of_isOpen {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ r > 0, Metric.closedBall x₀ r ⊆ U := by
  obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  exact ⟨r' / 2, half_pos hr', (Metric.closedBall_subset_ball (half_lt_self hr')).trans hball⟩

private lemma add_smul_mem_closedBall {x₀ ξ : EuclideanSpace ℝ (Fin N)} {r t : ℝ}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (ht : |t| ≤ r) :
    x₀ + t • ξ ∈ Metric.closedBall x₀ r := by
  have hξ_norm : ‖ξ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    hξ_norm, mul_one]
  exact ht

private lemma sub_smul_mem_closedBall {x₀ ξ : EuclideanSpace ℝ (Fin N)} {r t : ℝ}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (ht : |t| ≤ r) :
    x₀ - t • ξ ∈ Metric.closedBall x₀ r := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact add_smul_mem_closedBall hξ (by rwa [abs_neg])

private lemma hasDerivAt_line_of_contDiffOn_two {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    {x₀ ξ : EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht : x₀ + t • ξ ∈ U) :
    HasDerivAt (fun u : ℝ ↦ φ (x₀ + u • ξ)) (fderiv ℝ φ (x₀ + t • ξ) ξ) t ∧
      HasDerivAt (fun u : ℝ ↦ fderiv ℝ φ (x₀ + u • ξ) ξ)
        (fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ) ξ ξ) t := by
  have h1 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : WithTop ℕ∞)) hU).1 hφ
  have h2 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : WithTop ℕ∞)) hU).1 h1.2.2
  have hline : HasDerivAt (fun u : ℝ ↦ x₀ + u • ξ) ξ t := by
    have h := ((hasDerivAt_id' t).smul_const ξ).const_add x₀; rwa [one_smul] at h
  have hφ_fd : HasFDerivAt φ (fderiv ℝ φ (x₀ + t • ξ)) (x₀ + t • ξ) :=
    ((h1.1 _ ht).differentiableAt (hU.mem_nhds ht)).hasFDerivAt
  have hφ'_fd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ)) (x₀ + t • ξ) :=
    ((h2.1 _ ht).differentiableAt (hU.mem_nhds ht)).hasFDerivAt
  refine ⟨hφ_fd.comp_hasDerivAt t hline, ?_⟩
  let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ξ
  have hev : HasFDerivAt (fun y ↦ fderiv ℝ φ y ξ)
      (ev.comp (fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ))) (x₀ + t • ξ) :=
    ev.hasFDerivAt.comp (x₀ + t • ξ) hφ'_fd
  exact hev.comp_hasDerivAt t hline

/-- Uniform quadratic bound on `secondDiff φ x₀ (τ • ξ)` for a $C^2$ function `φ` on an open set
`U ⊇ Metric.closedBall x₀ r` (`r > 0`): there exists `M ≥ 0` such that
`|secondDiff φ x₀ (τ • ξ)| ≤ M * τ ^ 2` for all `ξ ∈ Metric.sphere 0 1` and `τ ∈ Set.Icc 0 r`. -/
theorem secondDiff_le_of_contDiffOn_two {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hsub : Metric.closedBall x₀ r ⊆ U) (hφ : ContDiffOn ℝ 2 φ U) :
    ∃ M ≥ 0, ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ τ ∈ Set.Icc (0 : ℝ) r,
      |secondDiff φ x₀ (τ • ξ)| ≤ M * τ ^ 2 := by
  have h1 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : WithTop ℕ∞)) hU).1 hφ
  have h2 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : WithTop ℕ∞)) hU).1 h1.2.2
  obtain ⟨y_max, _, hy_max⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
    ⟨x₀, Metric.mem_closedBall_self hr.le⟩ (h2.2.2.continuousOn.norm.mono hsub)
  refine ⟨‖fderiv ℝ (fderiv ℝ φ) y_max‖, norm_nonneg (fderiv ℝ (fderiv ℝ φ) y_max),
    fun ξ hξ τ hτ ↦ ?_⟩
  have hξ_norm : ‖ξ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ
  have hmem : ∀ t ∈ Set.Icc (-r) r, x₀ + t • ξ ∈ Metric.closedBall x₀ r :=
    fun t ht ↦ add_smul_mem_closedBall hξ (abs_le.mpr ht)
  have hres := abs_secondDiff_sub_le_of_hasDerivAt (r := r) (c := 0)
    (M := ‖fderiv ℝ (fderiv ℝ φ) y_max‖)
    (fun t ht ↦ (hasDerivAt_line_of_contDiffOn_two hU hφ (hsub (hmem t ht))).1)
    (fun t ht ↦ (hasDerivAt_line_of_contDiffOn_two hU hφ (hsub (hmem t ht))).2)
    (fun t ht ↦ by
      rw [sub_zero]
      calc |fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ) ξ ξ|
          = ‖fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ) ξ ξ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ) ξ‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ)‖ * ‖ξ‖) * ‖ξ‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ)‖ := by rw [hξ_norm, mul_one, mul_one]
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) y_max‖ := hy_max (hmem t ht))
    hτ.1 hτ.2
  simpa only [zero_mul, sub_zero, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg,
    secondDiff_apply] using hres

section C2Near

variable {s r : ℝ} {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}
  {x₀ : EuclideanSpace ℝ (Fin N)}

private lemma exists_dominating_of_c2_near (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu_bdd : ∃ B : ℝ, ∀ x, |u x| ≤ B) (hU : IsOpen U) (hr : 0 < r)
    (hsub : Metric.closedBall x₀ r ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (heq : ∀ x ∈ Metric.closedBall x₀ r, u x = φ x) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioi 0) ∧
      ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ τ ∈ Set.Ioi (0 : ℝ),
        ‖secondDiff u x₀ (τ • ξ) / τ ^ (1 + 2 * s)‖ ≤ g τ := by
  obtain ⟨M, _, hquad⟩ := secondDiff_le_of_contDiffOn_two hU hr hsub hφ
  obtain ⟨B₀, hB₀⟩ := hu_bdd
  set B : ℝ := max B₀ 0
  have hB : ∀ x, |u x| ≤ B := fun x ↦ (hB₀ x).trans (le_max_left _ _)
  let g : ℝ → ℝ := fun τ ↦ if τ ≤ r then M * τ ^ (1 - 2 * s) else 4 * B * τ ^ (-(1 + 2 * s))
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hr.le]
    have h1 : IntegrableOn (fun τ : ℝ ↦ M * τ ^ (1 - 2 * s)) (Set.Ioc 0 r) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * s))).const_mul M
    have h2 : IntegrableOn (fun τ : ℝ ↦ 4 * B * τ ^ (-(1 + 2 * s))) (Set.Ioi r) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) hr).const_mul (4 * B)
    exact IntegrableOn.union
      (h1.congr_fun (fun τ hτ ↦ by dsimp only [g]; simp only [hτ.2, ↓reduceIte]) measurableSet_Ioc)
      (h2.congr_fun (fun τ (hτ : r < τ) ↦ by
        dsimp only [g]; simp only [not_le.mpr hτ, ↓reduceIte]) measurableSet_Ioi)
  refine ⟨g, hg_int, fun ξ hξ τ (hτ : 0 < τ) ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
  dsimp only [g]
  split_ifs with hle
  · have habs : |τ| ≤ r := by rwa [abs_of_pos hτ]
    have hsd : secondDiff u x₀ (τ • ξ) = secondDiff φ x₀ (τ • ξ) := by
      simp only [secondDiff_apply, heq _ (add_smul_mem_closedBall hξ habs),
        heq _ (sub_smul_mem_closedBall hξ habs), heq _ (Metric.mem_closedBall_self hr.le)]
    rw [hsd]
    calc |secondDiff φ x₀ (τ • ξ)| / τ ^ (1 + 2 * s)
        ≤ (M * τ ^ 2) / τ ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right (hquad ξ hξ τ ⟨hτ.le, hle⟩) (Real.rpow_pos_of_pos hτ _).le
      _ = M * τ ^ (1 - 2 * s) := by
          rw [mul_div_assoc, ← Real.rpow_two τ, ← Real.rpow_sub hτ]; congr 2; ring
  · calc |secondDiff u x₀ (τ • ξ)| / τ ^ (1 + 2 * s)
        ≤ (4 * B) / τ ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right (abs_secondDiff_le_four_mul hB _ _)
            (Real.rpow_pos_of_pos hτ _).le
      _ = 4 * B * τ ^ (-(1 + 2 * s)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hτ.le]

/-- Integrability of the directional fractional integrand on `(0, ∞)` for a bounded measurable
function `u` agreeing with a $C^2$ function `φ` on `Metric.closedBall x₀ r` (`r > 0`) and any unit
direction `ξ ∈ Metric.sphere 0 1`, when `0 < s < 1`. -/
theorem integrableOn_secondDiff_div_rpow_of_c2_near {ξ : EuclideanSpace ℝ (Fin N)}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hu_meas : Measurable u) (hu_bdd : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (hU : IsOpen U) (hr : 0 < r) (hsub : Metric.closedBall x₀ r ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (heq : ∀ x ∈ Metric.closedBall x₀ r, u x = φ x)
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    IntegrableOn (fun τ : ℝ ↦ secondDiff u x₀ (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi 0) := by
  obtain ⟨g, hg_int, hdom⟩ := exists_dominating_of_c2_near hs₀ hs₁ hu_bdd hU hr hsub hφ heq
  have hmeas : Measurable (fun τ : ℝ ↦ secondDiff u x₀ (τ • ξ) / τ ^ (1 + 2 * s)) :=
    (((hu_meas.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable).add
      (hu_meas.comp (continuous_const.sub (continuous_id.smul continuous_const)).measurable)).sub
      measurable_const).div (measurable_id.pow_const _)
  refine hg_int.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using hdom ξ hξ τ hτ

/-- Direction-uniform bound on `|directionalFracOp s ξ u x₀|` over `ξ ∈ Metric.sphere 0 1` for a
bounded function `u` agreeing with a $C^2$ function `φ` on `Metric.closedBall x₀ r` (`r > 0`),
when `0 < s < 1`. -/
theorem exists_bound_directionalFracOp_of_c2_near (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu_bdd : ∃ B : ℝ, ∀ x, |u x| ≤ B) (hU : IsOpen U) (hr : 0 < r)
    (hsub : Metric.closedBall x₀ r ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (heq : ∀ x ∈ Metric.closedBall x₀ r, u x = φ x) :
    ∃ K : ℝ, ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      |directionalFracOp s ξ u x₀| ≤ K := by
  obtain ⟨g, hg_int, hdom⟩ := exists_dominating_of_c2_near hs₀ hs₁ hu_bdd hU hr hsub hφ heq
  refine ⟨|Real.fracLaplacianConst (2 * s)| * ∫ τ in Set.Ioi (0 : ℝ), g τ, fun ξ hξ ↦ ?_⟩
  rw [directionalFracOp_apply, abs_mul]; gcongr; rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using hdom ξ hξ τ hτ

/-- Lower boundedness of the spherical image of `directionalFracOp s · u x₀` for a bounded
function `u` agreeing with a $C^2$ function `φ` on `Metric.closedBall x₀ r` (`r > 0`), when
`0 < s < 1`. -/
theorem bddBelow_directionalFracOp_of_c2_near (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu_bdd : ∃ B : ℝ, ∀ x, |u x| ≤ B) (hU : IsOpen U) (hr : 0 < r)
    (hsub : Metric.closedBall x₀ r ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (heq : ∀ x ∈ Metric.closedBall x₀ r, u x = φ x) :
    BddBelow ((fun ξ ↦ directionalFracOp s ξ u x₀) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  obtain ⟨K, hK⟩ := exists_bound_directionalFracOp_of_c2_near hs₀ hs₁ hu_bdd hU hr hsub hφ heq
  exact ⟨-K, by rintro _ ⟨ξ, hξ, rfl⟩; exact (abs_le.mp (hK ξ hξ)).1⟩

/-- Upper boundedness of the spherical image of `directionalFracOp s · u x₀` for a bounded
function `u` agreeing with a $C^2$ function `φ` on `Metric.closedBall x₀ r` (`r > 0`), when
`0 < s < 1`. -/
theorem bddAbove_directionalFracOp_of_c2_near (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu_bdd : ∃ B : ℝ, ∀ x, |u x| ≤ B) (hU : IsOpen U) (hr : 0 < r)
    (hsub : Metric.closedBall x₀ r ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (heq : ∀ x ∈ Metric.closedBall x₀ r, u x = φ x) :
    BddAbove ((fun ξ ↦ directionalFracOp s ξ u x₀) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  obtain ⟨K, hK⟩ := exists_bound_directionalFracOp_of_c2_near hs₀ hs₁ hu_bdd hU hr hsub hφ heq
  exact ⟨K, by rintro _ ⟨ξ, hξ, rfl⟩; exact (abs_le.mp (hK ξ hξ)).2⟩

end C2Near

/-! ### 4. Integral splitting, ellipticity, and operator algebra -/

/-- Splitting the half-line integral defining `directionalFracOp` at any cutoff radius `r > 0`
into `Set.Ioo 0 r` and `Set.Ioi r`. -/
theorem directionalFracOp_eq_split {s r : ℝ} {ξ x₀ : EuclideanSpace ℝ (Fin N)}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hr : 0 < r)
    (hInt : IntegrableOn (fun τ : ℝ ↦ secondDiff u x₀ (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi 0)) :
    directionalFracOp s ξ u x₀ = Real.fracLaplacianConst (2 * s) *
      ((∫ τ in Set.Ioo (0 : ℝ) r, secondDiff u x₀ (τ • ξ) / τ ^ (1 + 2 * s)) +
        ∫ τ in Set.Ioi r, secondDiff u x₀ (τ • ξ) / τ ^ (1 + 2 * s)) := by
  rw [directionalFracOp_apply]; congr 1
  rw [← Set.Ioc_union_Ioi_eq_Ioi hr.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hInt.mono_set Set.Ioc_subset_Ioi_self)
    (hInt.mono_set (Set.Ioi_subset_Ioi hr.le)), integral_Ioc_eq_integral_Ioo]

/-- Explicit split of `directionalFracOp s ξ (patchTest x₀ r φ u) x₀` at the patch radius `r > 0`
for any unit direction `ξ ∈ Metric.sphere 0 1`. -/
theorem directionalFracOp_patchTest_eq_split {s r : ℝ} {ξ x₀ : EuclideanSpace ℝ (Fin N)}
    {φ u : EuclideanSpace ℝ (Fin N) → ℝ} (hr : 0 < r)
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hInt : IntegrableOn
      (fun τ : ℝ ↦ secondDiff (patchTest x₀ r φ u) x₀ (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi 0)) :
    directionalFracOp s ξ (patchTest x₀ r φ u) x₀ = Real.fracLaplacianConst (2 * s) *
      ((∫ τ in Set.Ioo (0 : ℝ) r, secondDiff φ x₀ (τ • ξ) / τ ^ (1 + 2 * s)) +
        ∫ τ in Set.Ioi r, (u (x₀ + τ • ξ) + u (x₀ - τ • ξ) - 2 * φ x₀) / τ ^ (1 + 2 * s)) := by
  rw [directionalFracOp_eq_split hr hInt]
  have hξ_norm : ‖ξ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ
  congr 1; congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have habs : |τ| ≤ r := by rw [abs_of_pos hτ.1]; exact hτ.2.le
    simp only [secondDiff_apply, patchTest_of_mem_closedBall (add_smul_mem_closedBall hξ habs),
      patchTest_of_mem_closedBall (sub_smul_mem_closedBall hξ habs), patchTest_self hr.le]
  · refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : r < τ) ↦ ?_
    have hpos : x₀ + τ • ξ ∉ Metric.closedBall x₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hr.trans hτ).le, hξ_norm, mul_one]
      exact not_le.mpr hτ
    have hneg : x₀ - τ • ξ ∉ Metric.closedBall x₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (hr.trans hτ).le, hξ_norm, mul_one]
      exact not_le.mpr hτ
    simp only [secondDiff_apply, patchTest_of_notMem_closedBall hpos,
      patchTest_of_notMem_closedBall hneg, patchTest_self hr.le]

/-- Ellipticity (monotonicity) of `directionalFracOp` when `0 < s < 1`, `u ≤ v` everywhere,
`u x₀ = v x₀`, and both integrands are integrable on `(0, ∞)`. -/
theorem directionalFracOp_le_of_le_of_eq {s : ℝ} {ξ x₀ : EuclideanSpace ℝ (Fin N)}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hle : ∀ y, u y ≤ v y) (heq : u x₀ = v x₀)
    (hu : IntegrableOn (fun τ : ℝ ↦ secondDiff u x₀ (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi 0))
    (hv : IntegrableOn (fun τ : ℝ ↦ secondDiff v x₀ (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi 0)) :
    directionalFracOp s ξ u x₀ ≤ directionalFracOp s ξ v x₀ := by
  rw [directionalFracOp_apply, directionalFracOp_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.fracLaplacianConst_pos (by linarith) (by linarith)).le
  refine setIntegral_mono_on hu hv measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hτ _).le
  simp only [secondDiff_apply, heq]
  linarith [hle (x₀ + τ • ξ), hle (x₀ - τ • ξ)]

/-- Ellipticity (monotonicity) of `isaacsOp` when `0 < s < 1`, `u ≤ v` everywhere, `u x₀ = v x₀`,
both directional integrands are integrable for all unit `ξ`, and the spherical images are bounded
below (for `u`) and above (for `v`). -/
theorem isaacsOp_le_of_le_of_eq {s : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hle : ∀ y, u y ≤ v y) (heq : u x₀ = v x₀)
    (hu_int : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      IntegrableOn (fun τ : ℝ ↦ secondDiff u x₀ (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi 0))
    (hv_int : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      IntegrableOn (fun τ : ℝ ↦ secondDiff v x₀ (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi 0))
    (hu_bdd : BddBelow ((fun ξ ↦ directionalFracOp s ξ u x₀) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1))
    (hv_bdd : BddAbove ((fun ξ ↦ directionalFracOp s ξ v x₀) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) :
    isaacsOp s u x₀ ≤ isaacsOp s v x₀ := by
  rw [isaacsOp_apply, isaacsOp_apply]
  rcases (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1).eq_empty_or_nonempty with hS | hS
  · simp [hS]
  have hpt : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      directionalFracOp s ξ u x₀ ≤ directionalFracOp s ξ v x₀ :=
    fun ξ hξ ↦ directionalFracOp_le_of_le_of_eq hs₀ hs₁ hle heq (hu_int ξ hξ) (hv_int ξ hξ)
  have hinf : sInf ((fun ξ ↦ directionalFracOp s ξ u x₀) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) ≤
      sInf ((fun ξ ↦ directionalFracOp s ξ v x₀) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (csInf_le hu_bdd ⟨ξ, hξ, rfl⟩).trans (hpt ξ hξ)
  have hsup : sSup ((fun ξ ↦ directionalFracOp s ξ u x₀) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) ≤
      sSup ((fun ξ ↦ directionalFracOp s ξ v x₀) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    refine csSup_le (hS.image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (hpt ξ hξ).trans (le_csSup hv_bdd ⟨ξ, hξ, rfl⟩)
  linarith

/-- Negation symmetry of `directionalFracOp`. -/
theorem directionalFracOp_neg (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    directionalFracOp s ξ (-u) x = -directionalFracOp s ξ u x := by
  rw [directionalFracOp_apply, directionalFracOp_apply, ← mul_neg, ← integral_neg]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  simp only [secondDiff_apply, Pi.neg_apply]; ring

/-- Negation oddness of `isaacsOp`: `isaacsOp s (-u) x = -isaacsOp s u x`. -/
theorem isaacsOp_neg (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    isaacsOp s (-u) x = -isaacsOp s u x := by
  rw [isaacsOp_apply, isaacsOp_apply,
    image_smul_eq (c := (-1 : ℝ))
      (fun ξ ↦ by rw [neg_one_mul]; exact directionalFracOp_neg s ξ u x),
    Real.sInf_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
    Real.sSup_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), smul_eq_mul, smul_eq_mul]
  ring

/-- Scalar linearity of `directionalFracOp`. -/
theorem directionalFracOp_const_mul (s c : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    directionalFracOp s ξ (fun y ↦ c * u y) x = c * directionalFracOp s ξ u x := by
  rw [directionalFracOp_apply, directionalFracOp_apply, mul_left_comm,
    ← MeasureTheory.integral_const_mul c]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  simp only [secondDiff_apply]; ring

/-- Positive homogeneity of `isaacsOp` for every `0 ≤ c`. -/
theorem isaacsOp_const_mul (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    isaacsOp s (fun y ↦ c * u y) x = c * isaacsOp s u x := by
  rw [isaacsOp_apply, isaacsOp_apply,
    image_smul_eq (c := c) (fun ξ ↦ directionalFracOp_const_mul s c ξ u x),
    Real.sInf_smul_of_nonneg hc, Real.sSup_smul_of_nonneg hc, smul_eq_mul, smul_eq_mul]
  ring

/-- Invariance of `directionalFracOp` under adding a constant function. -/
theorem directionalFracOp_add_const (s c : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    directionalFracOp s ξ (fun y ↦ u y + c) x = directionalFracOp s ξ u x := by
  rw [directionalFracOp_apply, directionalFracOp_apply]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  simp only [secondDiff_apply]; ring

/-- Invariance of `isaacsOp` under adding a constant function. -/
theorem isaacsOp_add_const (s c : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    isaacsOp s (fun y ↦ u y + c) x = isaacsOp s u x := by
  simp only [isaacsOp_apply, directionalFracOp_add_const]

/-- `directionalFracOp` vanishes identically on constant functions. -/
theorem directionalFracOp_const (s c : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    directionalFracOp s ξ (fun _ ↦ c) x = 0 := by
  rw [directionalFracOp_apply]
  have hzero : (fun τ : ℝ ↦ secondDiff (fun _ ↦ c) x (τ • ξ) / τ ^ (1 + 2 * s)) = fun _ ↦ 0 :=
    funext fun τ ↦ by simp only [secondDiff_apply]; ring
  rw [hzero, integral_zero, mul_zero]

/-- `isaacsOp` vanishes identically on constant functions. -/
theorem isaacsOp_const (s c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    isaacsOp s (fun _ ↦ c) x = 0 := by
  rw [isaacsOp_apply]; simp only [directionalFracOp_const]
  rcases (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1).eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · rw [Set.Nonempty.image_const hS, csInf_singleton, csSup_singleton, add_zero]

/-- Dilation scaling identity for `directionalFracOp`: for every `R > 0`,
`directionalFracOp s ξ (fun y ↦ u (R • y)) x = R ^ (2 * s) * directionalFracOp s ξ u (R • x)`. -/
theorem directionalFracOp_comp_smul (s : ℝ) {R : ℝ} (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    directionalFracOp s ξ (fun y ↦ u (R • y)) x =
      R ^ (2 * s) * directionalFracOp s ξ u (R • x) := by
  rw [directionalFracOp_apply, directionalFracOp_apply]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ secondDiff u (R • x) (t • ξ) / t ^ (1 + 2 * s)) 0 hR
  rw [mul_zero, smul_eq_mul] at hcomp
  have hrew :
      ∫ τ in Set.Ioi (0 : ℝ), secondDiff (fun y ↦ u (R • y)) x (τ • ξ) / τ ^ (1 + 2 * s) =
        R ^ (1 + 2 * s) * ∫ τ in Set.Ioi (0 : ℝ),
          secondDiff u (R • x) ((R * τ) • ξ) / (R * τ) ^ (1 + 2 * s) := by
    rw [← MeasureTheory.integral_const_mul (R ^ (1 + 2 * s))]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    have hsd : secondDiff (fun y ↦ u (R • y)) x (τ • ξ) =
        secondDiff u (R • x) ((R * τ) • ξ) := by
      simp only [secondDiff_apply, smul_add, smul_sub, smul_smul]
    rw [hsd, Real.mul_rpow hR.le hτ.le]; field_simp [(Real.rpow_pos_of_pos hR _).ne']
  rw [hrew, hcomp]
  have hpow : R ^ (1 + 2 * s) * R⁻¹ = R ^ (2 * s) := by
    rw [← Real.rpow_neg_one R, ← Real.rpow_add hR]; congr 1; ring
  calc Real.fracLaplacianConst (2 * s) * (R ^ (1 + 2 * s) *
          (R⁻¹ * ∫ t in Set.Ioi (0 : ℝ), secondDiff u (R • x) (t • ξ) / t ^ (1 + 2 * s)))
      = (R ^ (1 + 2 * s) * R⁻¹) * (Real.fracLaplacianConst (2 * s) *
          ∫ t in Set.Ioi (0 : ℝ), secondDiff u (R • x) (t • ξ) / t ^ (1 + 2 * s)) := by ring
    _ = R ^ (2 * s) * (Real.fracLaplacianConst (2 * s) *
          ∫ t in Set.Ioi (0 : ℝ), secondDiff u (R • x) (t • ξ) / t ^ (1 + 2 * s)) := by rw [hpow]

/-- Dilation scaling identity for `isaacsOp`: for every `R > 0`,
`isaacsOp s (fun y ↦ u (R • y)) x = R ^ (2 * s) * isaacsOp s u (R • x)`. -/
theorem isaacsOp_comp_smul (s : ℝ) {R : ℝ} (hR : 0 < R) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    isaacsOp s (fun y ↦ u (R • y)) x = R ^ (2 * s) * isaacsOp s u (R • x) := by
  rw [isaacsOp_apply, isaacsOp_apply,
    image_smul_eq (c := R ^ (2 * s)) (fun ξ ↦ directionalFracOp_comp_smul s hR ξ u x),
    Real.sInf_smul_of_nonneg (Real.rpow_pos_of_pos hR _).le,
    Real.sSup_smul_of_nonneg (Real.rpow_pos_of_pos hR _).le, smul_eq_mul, smul_eq_mul]
  ring

/-! ### 5. Structural properties of viscosity solutions -/

private lemma patchTest_neg_eq (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ)
    (φ u : EuclideanSpace ℝ (Fin N) → ℝ) :
    patchTest x₀ r φ (-u) = -patchTest x₀ r (-φ) u :=
  funext fun x ↦ by by_cases hx : ‖x - x₀‖ ≤ r <;> simp [patchTest_apply, hx]

/-- Ellipticity (monotonicity) of `isaacsOp` for bounded measurable functions `u` and `v` agreeing
near `x₀` with $C^2$ functions `φ₁` and `φ₂` (`0 < s < 1`), when `u ≤ v` everywhere and
`u x₀ = v x₀`. -/
theorem isaacsOp_le_of_c2_near {s r₁ r₂ : ℝ}
    {u v φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hle : ∀ y, u y ≤ v y) (heq : u x₀ = v x₀)
    (hu_meas : Measurable u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hU₁ : IsOpen U₁) (hr₁ : 0 < r₁) (hsub₁ : Metric.closedBall x₀ r₁ ⊆ U₁)
    (hφ₁ : ContDiffOn ℝ 2 φ₁ U₁) (hu_eq : ∀ x ∈ Metric.closedBall x₀ r₁, u x = φ₁ x)
    (hv_meas : Measurable v) (hv_bdd : Bornology.IsBounded (Set.range v))
    (hU₂ : IsOpen U₂) (hr₂ : 0 < r₂) (hsub₂ : Metric.closedBall x₀ r₂ ⊆ U₂)
    (hφ₂ : ContDiffOn ℝ 2 φ₂ U₂) (hv_eq : ∀ x ∈ Metric.closedBall x₀ r₂, v x = φ₂ x) :
    isaacsOp s u x₀ ≤ isaacsOp s v x₀ :=
  have huB := exists_abs_le_of_isBounded_range hu_bdd
  have hvB := exists_abs_le_of_isBounded_range hv_bdd
  isaacsOp_le_of_le_of_eq hs₀ hs₁ hle heq
    (fun _ hξ ↦ integrableOn_secondDiff_div_rpow_of_c2_near hs₀ hs₁ hu_meas huB hU₁ hr₁ hsub₁
      hφ₁ hu_eq hξ)
    (fun _ hξ ↦ integrableOn_secondDiff_div_rpow_of_c2_near hs₀ hs₁ hv_meas hvB hU₂ hr₂ hsub₂
      hφ₂ hv_eq hξ)
    (bddBelow_directionalFracOp_of_c2_near hs₀ hs₁ huB hU₁ hr₁ hsub₁ hφ₁ hu_eq)
    (bddAbove_directionalFracOp_of_c2_near hs₀ hs₁ hvB hU₂ hr₂ hsub₂ hφ₂ hv_eq)

section ViscosityProperties

variable {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {f u : EuclideanSpace ℝ (Fin N) → ℝ}

/-- Negating a viscosity subsolution yields a viscosity supersolution with `-f`. -/
theorem IsViscositySubsolution.neg (hu : IsViscositySubsolution s Ω f u) :
    IsViscositySupersolution s Ω (-f) (-u) := by
  refine ⟨hu.1.neg, hu.2.1.neg, fun x₀ hx₀ r hr U hU hsub φ hφ hφx₀ htouch ↦ ?_⟩
  have hsub_ineq := hu.2.2 x₀ hx₀ r hr U hU hsub (-φ) hφ.neg
    (by simp only [Pi.neg_apply, hφx₀, neg_neg])
    (fun x hx ↦ by have := htouch x hx; simp only [Pi.neg_apply] at this ⊢; linarith)
  rw [patchTest_neg_eq, isaacsOp_neg]; simp only [Pi.neg_apply]; linarith

/-- Negating a viscosity supersolution yields a viscosity subsolution with `-f`. -/
theorem IsViscositySupersolution.neg (hu : IsViscositySupersolution s Ω f u) :
    IsViscositySubsolution s Ω (-f) (-u) := by
  refine ⟨hu.1.neg, hu.2.1.neg, fun x₀ hx₀ r hr U hU hsub φ hφ hφx₀ htouch ↦ ?_⟩
  have hsup_ineq := hu.2.2 x₀ hx₀ r hr U hU hsub (-φ) hφ.neg
    (by simp only [Pi.neg_apply, hφx₀, neg_neg])
    (fun x hx ↦ by have := htouch x hx; simp only [Pi.neg_apply] at this ⊢; linarith)
  rw [patchTest_neg_eq, isaacsOp_neg]; simp only [Pi.neg_apply]; linarith

/-- Negating a viscosity solution yields a viscosity solution with `-f`. -/
theorem IsViscositySolution.neg (hu : IsViscositySolution s Ω f u) :
    IsViscositySolution s Ω (-f) (-u) := ⟨hu.2.neg, hu.1.neg⟩

/-- Negating a Dirichlet viscosity solution yields a Dirichlet viscosity solution with `-f`. -/
theorem IsDirichletViscositySolution.neg (hu : IsDirichletViscositySolution s Ω f u) :
    IsDirichletViscositySolution s Ω (-f) (-u) :=
  ⟨hu.1.neg, hu.2.1.neg, fun x hx ↦ by simp only [Pi.neg_apply, hu.2.2 x hx, neg_zero]⟩

/-- Dilation invariance for entire homogeneous viscosity subsolutions (`R > 0`). -/
theorem IsViscositySubsolution.comp_smul {R : ℝ} (hu : IsViscositySubsolution s Set.univ 0 u)
    (hR : 0 < R) : IsViscositySubsolution s Set.univ 0 (fun y ↦ u (R • y)) := by
  have husc : UpperSemicontinuousOn (fun y ↦ u (R • y)) Set.univ := fun x _ b hb ↦ by
    have hopen := hu.1 (R • x) (mem_univ _) b hb
    rw [nhdsWithin_univ] at hopen ⊢
    exact (continuous_const_smul R).continuousAt.eventually hopen
  refine ⟨husc, hu.2.1.comp (continuous_const_smul R).measurable,
    fun x₀ _ r hr U hU hsub φ hφ hφx₀ htouch ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ φ (R⁻¹ • y)
  have hmem_back : ∀ y ∈ Metric.closedBall (R • x₀) (R * r),
      R⁻¹ • y ∈ Metric.closedBall x₀ r := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    rw [show R⁻¹ • y - x₀ = R⁻¹ • (y - R • x₀) by rw [smul_sub, inv_smul_smul₀ hR.ne'],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    calc R⁻¹ * ‖y - R • x₀‖ ≤ R⁻¹ * (R * r) := by gcongr
      _ = r := by field_simp [hR.ne']
  have htouch' : ∀ y ∈ Metric.closedBall (R • x₀) (R * r), u y ≤ ψ y := fun y hy ↦ by
    have hle := htouch (R⁻¹ • y) (hmem_back y hy); dsimp only at hle
    rwa [smul_inv_smul₀ hR.ne'] at hle
  have hineq := hu.2.2 (R • x₀) (mem_univ _) (R * r) (mul_pos hR hr) ((fun y ↦ R⁻¹ • y) ⁻¹' U)
    (hU.preimage (continuous_const_smul R⁻¹)) (fun y hy ↦ hsub (hmem_back y hy)) ψ
    (hφ.comp (contDiff_const_smul R⁻¹).contDiffOn (mapsTo_preimage _ _))
    (by dsimp only [ψ]; rw [inv_smul_smul₀ hR.ne', hφx₀]) htouch'
  have hpatch : patchTest x₀ r φ (fun y ↦ u (R • y)) =
      fun y ↦ patchTest (R • x₀) (R * r) ψ u (R • y) := funext fun y ↦ by
    simp only [patchTest_apply]
    have hiff : ‖y - x₀‖ ≤ r ↔ ‖R • y - R • x₀‖ ≤ R * r := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]; exact (mul_le_mul_iff_right₀ hR).symm
    by_cases hy : ‖y - x₀‖ ≤ r
    · simp only [hy, hiff.mp hy, ↓reduceIte, ψ, inv_smul_smul₀ hR.ne']
    · simp only [hy, mt hiff.mpr hy, ↓reduceIte]
  rw [hpatch, isaacsOp_comp_smul s hR]; simp only [Pi.zero_apply] at hineq ⊢
  exact mul_nonneg (Real.rpow_pos_of_pos hR _).le hineq

/-- Dilation invariance for entire homogeneous viscosity supersolutions (`R > 0`). -/
theorem IsViscositySupersolution.comp_smul {R : ℝ} (hu : IsViscositySupersolution s Set.univ 0 u)
    (hR : 0 < R) : IsViscositySupersolution s Set.univ 0 (fun y ↦ u (R • y)) := by
  have h1 : IsViscositySubsolution s Set.univ 0 (-u) := by simpa only [neg_zero] using hu.neg
  have h2 := (h1.comp_smul hR).neg
  have hfun : (-fun y ↦ (-u) (R • y)) = fun y ↦ u (R • y) :=
    funext fun y ↦ by simp only [Pi.neg_apply, neg_neg]
  rwa [neg_zero, hfun] at h2

/-- Dilation invariance for entire homogeneous viscosity solutions (`R > 0`). -/
theorem IsViscositySolution.comp_smul {R : ℝ} (hu : IsViscositySolution s Set.univ 0 u)
    (hR : 0 < R) : IsViscositySolution s Set.univ 0 (fun y ↦ u (R • y)) :=
  ⟨hu.1.comp_smul hR, hu.2.comp_smul hR⟩

/-- Global touching from above for a bounded viscosity subsolution (`0 < s < 1`): if `φ` is
measurable, bounded, $C^2$ near $x_0 \in \Omega$, touches `u` at `x₀`, and satisfies `u ≤ φ`
everywhere, then `f x₀ ≤ isaacsOp s φ x₀`. -/
theorem IsViscositySubsolution.le_isaacsOp_of_global_touch
    {U : Set (EuclideanSpace ℝ (Fin N))} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu : IsViscositySubsolution s Ω f u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hx₀ : x₀ ∈ Ω) (hφ_meas : Measurable φ) (hφ_bdd : Bornology.IsBounded (Set.range φ))
    (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hφ : ContDiffOn ℝ 2 φ U) (hφx₀ : φ x₀ = u x₀)
    (htouch : ∀ x, u x ≤ φ x) : f x₀ ≤ isaacsOp s φ x₀ := by
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_subset_of_isOpen hU hx₀U
  refine (hu.2.2 x₀ hx₀ r hr U hU hsub φ hφ hφx₀ (fun x _ ↦ htouch x)).trans ?_
  refine isaacsOp_le_of_c2_near hs₀ hs₁ (fun x ↦ ?_) (patchTest_self hr.le)
    (measurable_patchTest (hφ.continuousOn.mono hsub) hu.2.1)
    (isBounded_range_patchTest (hφ.continuousOn.mono hsub) hu_bdd)
    hU hr hsub hφ (fun _ hx ↦ patchTest_of_mem_closedBall hx)
    hφ_meas hφ_bdd hU hr hsub hφ (fun _ _ ↦ rfl)
  by_cases hx : x ∈ Metric.closedBall x₀ r
  · rw [patchTest_of_mem_closedBall hx]
  · rw [patchTest_of_notMem_closedBall hx]; exact htouch x

/-- Global touching from below for a bounded viscosity supersolution (`0 < s < 1`): if `φ` is
measurable, bounded, $C^2$ near $x_0 \in \Omega$, touches `u` at `x₀`, and satisfies `φ ≤ u`
everywhere, then `isaacsOp s φ x₀ ≤ f x₀`. -/
theorem IsViscositySupersolution.isaacsOp_le_of_global_touch
    {U : Set (EuclideanSpace ℝ (Fin N))} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu : IsViscositySupersolution s Ω f u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hx₀ : x₀ ∈ Ω) (hφ_meas : Measurable φ) (hφ_bdd : Bornology.IsBounded (Set.range φ))
    (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hφ : ContDiffOn ℝ 2 φ U) (hφx₀ : φ x₀ = u x₀)
    (htouch : ∀ x, φ x ≤ u x) : isaacsOp s φ x₀ ≤ f x₀ := by
  have hres := hu.neg.le_isaacsOp_of_global_touch hs₀ hs₁ (isBounded_range_neg hu_bdd) hx₀
    hφ_meas.neg (isBounded_range_neg hφ_bdd) hU hx₀U hφ.neg (by simp [hφx₀])
    (fun x ↦ by simp only [Pi.neg_apply]; linarith [htouch x])
  rw [isaacsOp_neg] at hres; simp only [Pi.neg_apply] at hres; linarith

/-- On an open set `Ω`, a bounded function is a viscosity subsolution (`0 < s < 1`) if and only if
the viscosity subsolution test holds for all closed balls `Metric.closedBall x₀ r ⊆ Ω`. -/
theorem isViscositySubsolution_iff_closedBall_subset (hΩ : IsOpen Ω) (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    IsViscositySubsolution s Ω f u ↔
      UpperSemicontinuousOn u Ω ∧ Measurable u ∧
        ∀ x₀ ∈ Ω, ∀ r > 0, Metric.closedBall x₀ r ⊆ Ω →
          ∀ U : Set (EuclideanSpace ℝ (Fin N)), IsOpen U → Metric.closedBall x₀ r ⊆ U →
          ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ U →
          φ x₀ = u x₀ → (∀ x ∈ Metric.closedBall x₀ r, u x ≤ φ x) →
          f x₀ ≤ isaacsOp s (patchTest x₀ r φ u) x₀ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun x₀ hx₀ r hr _ ↦ h.2.2 x₀ hx₀ r hr⟩, ?_⟩
  rintro ⟨husc, hmeas, hloc⟩
  refine ⟨husc, hmeas, fun x₀ hx₀ r hr U hU hsub φ hφ hφx₀ htouch ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := exists_closedBall_subset_of_isOpen hΩ hx₀
  set r' : ℝ := min r δ
  have hr' : 0 < r' := lt_min hr hδ
  have hsub_r : Metric.closedBall x₀ r' ⊆ Metric.closedBall x₀ r :=
    Metric.closedBall_subset_closedBall (min_le_left r δ)
  have hsub_U : Metric.closedBall x₀ r' ⊆ U := hsub_r.trans hsub
  refine (hloc x₀ hx₀ r' hr'
    ((Metric.closedBall_subset_closedBall (min_le_right r δ)).trans hδ_sub)
    U hU hsub_U φ hφ hφx₀ (fun x hx ↦ htouch x (hsub_r hx))).trans ?_
  refine isaacsOp_le_of_c2_near hs₀ hs₁ (fun x ↦ ?_)
    (by rw [patchTest_self hr'.le, patchTest_self hr.le])
    (measurable_patchTest (hφ.continuousOn.mono hsub_U) hmeas)
    (isBounded_range_patchTest (hφ.continuousOn.mono hsub_U) hu_bdd)
    hU hr' hsub_U hφ (fun _ hx ↦ patchTest_of_mem_closedBall hx)
    (measurable_patchTest (hφ.continuousOn.mono hsub) hmeas)
    (isBounded_range_patchTest (hφ.continuousOn.mono hsub) hu_bdd)
    hU hr hsub hφ (fun _ hx ↦ patchTest_of_mem_closedBall hx)
  by_cases hx' : x ∈ Metric.closedBall x₀ r'
  · rw [patchTest_of_mem_closedBall hx', patchTest_of_mem_closedBall (hsub_r hx')]
  · rw [patchTest_of_notMem_closedBall hx']
    by_cases hx : x ∈ Metric.closedBall x₀ r
    · rw [patchTest_of_mem_closedBall hx]; exact htouch x hx
    · rw [patchTest_of_notMem_closedBall hx]

/-- On an open set `Ω`, a bounded function is a viscosity supersolution (`0 < s < 1`) if and only
if the viscosity supersolution test holds for all closed balls `Metric.closedBall x₀ r ⊆ Ω`. -/
theorem isViscositySupersolution_iff_closedBall_subset (hΩ : IsOpen Ω) (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    IsViscositySupersolution s Ω f u ↔
      LowerSemicontinuousOn u Ω ∧ Measurable u ∧
        ∀ x₀ ∈ Ω, ∀ r > 0, Metric.closedBall x₀ r ⊆ Ω →
          ∀ U : Set (EuclideanSpace ℝ (Fin N)), IsOpen U → Metric.closedBall x₀ r ⊆ U →
          ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ U →
          φ x₀ = u x₀ → (∀ x ∈ Metric.closedBall x₀ r, φ x ≤ u x) →
          isaacsOp s (patchTest x₀ r φ u) x₀ ≤ f x₀ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun x₀ hx₀ r hr _ ↦ h.2.2 x₀ hx₀ r hr⟩, ?_⟩
  rintro ⟨hlsc, hmeas, hloc⟩
  have hsub_neg : IsViscositySubsolution s Ω (-f) (-u) := by
    rw [isViscositySubsolution_iff_closedBall_subset hΩ hs₀ hs₁ (isBounded_range_neg hu_bdd)]
    refine ⟨hlsc.neg, hmeas.neg, fun x₀ hx₀ r hr hΩsub U hU hsub φ hφ hφx₀ htouch ↦ ?_⟩
    have hle := hloc x₀ hx₀ r hr hΩsub U hU hsub (-φ) hφ.neg
      (by simp only [Pi.neg_apply, hφx₀, neg_neg])
      (fun x hx ↦ by have := htouch x hx; simp only [Pi.neg_apply] at this ⊢; linarith)
    rw [patchTest_neg_eq, isaacsOp_neg]; simp only [Pi.neg_apply]; linarith
  simpa only [neg_neg] using hsub_neg.neg

/-- Classical consistency for subsolutions (`0 < s < 1`): a bounded measurable function that is
$C^2$ on an open set `Ω` and satisfies `f x ≤ isaacsOp s u x` on `Ω` is a viscosity subsolution. -/
theorem isViscositySubsolution_of_classical (hΩ : IsOpen Ω) (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu_meas : Measurable u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_c2 : ContDiffOn ℝ 2 u Ω) (hsub : ∀ x ∈ Ω, f x ≤ isaacsOp s u x) :
    IsViscositySubsolution s Ω f u := by
  refine ⟨hu_c2.continuousOn.upperSemicontinuousOn, hu_meas,
    fun x₀ hx₀ r hr U hU hUsub φ hφ hφx₀ htouch ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := exists_closedBall_subset_of_isOpen hΩ hx₀
  refine (hsub x₀ hx₀).trans (isaacsOp_le_of_c2_near hs₀ hs₁ (fun x ↦ ?_)
    (by rw [patchTest_self hr.le, hφx₀]) hu_meas hu_bdd hΩ hδ hδ_sub hu_c2 (fun _ _ ↦ rfl)
    (measurable_patchTest (hφ.continuousOn.mono hUsub) hu_meas)
    (isBounded_range_patchTest (hφ.continuousOn.mono hUsub) hu_bdd)
    hU hr hUsub hφ (fun _ hx ↦ patchTest_of_mem_closedBall hx))
  by_cases hx : x ∈ Metric.closedBall x₀ r
  · rw [patchTest_of_mem_closedBall hx]; exact htouch x hx
  · rw [patchTest_of_notMem_closedBall hx]

/-- Classical consistency for supersolutions (`0 < s < 1`): a bounded measurable function that is
$C^2$ on an open set `Ω` and satisfies `isaacsOp s u x ≤ f x` on `Ω` is a viscosity
supersolution. -/
theorem isViscositySupersolution_of_classical (hΩ : IsOpen Ω) (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu_meas : Measurable u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_c2 : ContDiffOn ℝ 2 u Ω) (hsup : ∀ x ∈ Ω, isaacsOp s u x ≤ f x) :
    IsViscositySupersolution s Ω f u := by
  have hsub_neg : IsViscositySubsolution s Ω (-f) (-u) :=
    isViscositySubsolution_of_classical hΩ hs₀ hs₁ hu_meas.neg (isBounded_range_neg hu_bdd)
      hu_c2.neg (fun x hx ↦ by rw [isaacsOp_neg]; simp only [Pi.neg_apply]; linarith [hsup x hx])
  simpa only [neg_neg] using hsub_neg.neg

/-- Classical consistency for solutions (`0 < s < 1`): a bounded measurable function that is $C^2$
on an open set `Ω` and satisfies `isaacsOp s u x = f x` on `Ω` is a viscosity solution. -/
theorem isViscositySolution_of_classical (hΩ : IsOpen Ω) (hs₀ : 0 < s) (hs₁ : s < 1)
    (hu_meas : Measurable u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_c2 : ContDiffOn ℝ 2 u Ω) (heq : ∀ x ∈ Ω, isaacsOp s u x = f x) :
    IsViscositySolution s Ω f u :=
  ⟨isViscositySubsolution_of_classical hΩ hs₀ hs₁ hu_meas hu_bdd hu_c2 (fun x hx ↦ (heq x hx).ge),
    isViscositySupersolution_of_classical hΩ hs₀ hs₁ hu_meas hu_bdd hu_c2
      (fun x hx ↦ (heq x hx).le)⟩

end ViscosityProperties

/-! ### 6. Second-order limit as $s \to 1^-$ -/

private lemma tail_integral_bound {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin N)} {B δ s : ℝ}
    (hB : ∀ y, |u y| ≤ B) (hδ : 0 < δ) (hs₀ : 0 < s) :
    |∫ τ in Set.Ioi δ, secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s)| ≤
      4 * B * (δ ^ (-2 * s) / (2 * s)) := by
  have hdom : IntegrableOn (fun τ : ℝ ↦ 4 * B * τ ^ (-(1 + 2 * s))) (Set.Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) hδ).const_mul (4 * B)
  have hval : ∫ τ in Set.Ioi δ, 4 * B * τ ^ (-(1 + 2 * s)) =
      4 * B * (δ ^ (-2 * s) / (2 * s)) := by
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) hδ,
      show -(1 + 2 * s) + 1 = -2 * s by ring]
    field_simp [hs₀.ne']
  rw [← Real.norm_eq_abs, ← hval]
  refine norm_integral_le_of_norm_le hdom ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : δ < τ)
  have hτ₀ : 0 < τ := hδ.trans hτ
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ₀ _)]
  calc |secondDiff u x (τ • ξ)| / τ ^ (1 + 2 * s)
      ≤ (4 * B) / τ ^ (1 + 2 * s) :=
        div_le_div_of_nonneg_right (abs_secondDiff_le_four_mul hB _ _)
          (Real.rpow_pos_of_pos hτ₀ _).le
    _ = 4 * B * τ ^ (-(1 + 2 * s)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hτ₀.le]

/-- Second-order asymptotics of `directionalFracOp`: for any bounded measurable function `u` that
is $C^2$ at `x` and any unit direction `ξ ∈ Metric.sphere 0 1`,
`directionalFracOp s ξ u x → fderiv ℝ (fderiv ℝ u) x ξ ξ` as `s → 1⁻`. -/
theorem tendsto_directionalFracOp_one_left {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin N)} (hu_meas : Measurable u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_c2 : ContDiffAt ℝ 2 u x)
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    Tendsto (fun s : ℝ ↦ directionalFracOp s ξ u x) (𝓝[<] 1)
      (𝓝 (fderiv ℝ (fderiv ℝ u) x ξ ξ)) := by
  set c : ℝ := fderiv ℝ (fderiv ℝ u) x ξ ξ
  obtain ⟨B₀, hB₀⟩ := exists_abs_le_of_isBounded_range hu_bdd
  set B : ℝ := max B₀ 0
  have hB : ∀ y, |u y| ≤ B := fun y ↦ (hB₀ y).trans (le_max_left _ _)
  obtain ⟨U, hU_sub, hU, hxU⟩ := eventually_nhds_iff.mp (hu_c2.eventually (by simp))
  have hu_c2_on : ContDiffOn ℝ 2 u U := fun y hy ↦ (hU_sub y hy).contDiffWithinAt
  have h1 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : WithTop ℕ∞)) hU).1 hu_c2_on
  have h2 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : WithTop ℕ∞)) hU).1 h1.2.2
  have hhess_cont : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ u) y ξ ξ) x := by
    let ev₁ : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ _ ξ
    let ev₂ : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ξ
    exact ((ev₂.comp ev₁).continuous.comp_continuousOn h2.2.2.continuousOn).continuousAt
      (hU.mem_nhds hxU)
  rw [Metric.tendsto_nhds]; intro ε hε
  set η : ℝ := ε / 6; have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨δ₂, hδ₂, hball_hess⟩ := Metric.continuousAt_iff.mp hhess_cont η hη
  set δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hδ_U : Metric.closedBall x δ ⊆ U :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ₁))).trans hballU
  have hquad_err : ∀ τ ∈ Set.Icc (0 : ℝ) δ, |secondDiff u x (τ • ξ) - c * τ ^ 2| ≤ η * τ ^ 2 := by
    intro τ hτ
    have hmem : ∀ t ∈ Set.Icc (-δ) δ, x + t • ξ ∈ Metric.closedBall x δ :=
      fun t ht ↦ add_smul_mem_closedBall hξ (abs_le.mpr ht)
    have hres := abs_secondDiff_sub_le_of_hasDerivAt (r := δ) (c := c) (M := η)
      (fun t ht ↦ (hasDerivAt_line_of_contDiffOn_two hU hu_c2_on (hδ_U (hmem t ht))).1)
      (fun t ht ↦ (hasDerivAt_line_of_contDiffOn_two hU hu_c2_on (hδ_U (hmem t ht))).2)
      (fun t ht ↦ (Real.dist_eq _ _ ▸ hball_hess ((Metric.mem_closedBall.mp (hmem t ht)).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hδ₂)))).le)
      hτ.1 hτ.2
    simpa only [zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, secondDiff_apply] using hres
  obtain ⟨hCJ_lim, htail_lim⟩ := tendsto_near_and_tail_factors (B := B) hδ
  have hev_half : ∀ᶠ s : ℝ in 𝓝[<] 1, (1 / 2 : ℝ) < s :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by norm_num)))
  have hev_CJ_lt := hCJ_lim.eventually
    (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by norm_num : (1 : ℝ) < 3 / 2)))
  have hev_c_err : ∀ᶠ s : ℝ in 𝓝[<] 1,
      |c * (Real.fracLaplacianConst (2 * s) * (δ ^ (2 - 2 * s) / (2 * (1 - s))) - 1)| < ε / 3 := by
    have h0 := (hCJ_lim.sub_const 1).const_mul c
    rw [sub_self, mul_zero] at h0
    filter_upwards [Metric.tendsto_nhds.mp h0 (ε / 3) (by positivity)] with s hs
    simpa only [Real.dist_eq, sub_zero] using hs
  have hev_tail := htail_lim.eventually
    (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by positivity : (0 : ℝ) < ε / 3)))
  filter_upwards [hev_half, self_mem_nhdsWithin, hev_CJ_lt, hev_c_err, hev_tail]
    with s hs_half (hs_lt : s < 1) hCJ_lt hc_err htl
  have hs_pos : 0 < s := by linarith
  have hC_pos : 0 < Real.fracLaplacianConst (2 * s) :=
    Real.fracLaplacianConst_pos (by linarith) (by linarith)
  have hInt := integrableOn_secondDiff_div_rpow_of_c2_near hs_pos hs_lt hu_meas ⟨B, hB⟩ hU hδ hδ_U
    hu_c2_on (fun _ _ ↦ rfl) hξ
  obtain ⟨hJ_int, hJ_val⟩ := integral_Ioo_sq_div_rpow hδ hs_lt
  have hnear_err :
      |(∫ τ in Set.Ioo (0 : ℝ) δ, secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s)) -
        c * (δ ^ (2 - 2 * s) / (2 * (1 - s)))| ≤ η * (δ ^ (2 - 2 * s) / (2 * (1 - s))) := by
    rw [← hJ_val, ← MeasureTheory.integral_const_mul c,
      ← integral_sub (hInt.mono_set Set.Ioo_subset_Ioi_self) (hJ_int.const_mul c),
      ← Real.norm_eq_abs, ← MeasureTheory.integral_const_mul η]
    refine norm_integral_le_of_norm_le (hJ_int.const_mul η) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_eq_abs, show secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s) -
        c * (τ ^ 2 / τ ^ (1 + 2 * s)) = (secondDiff u x (τ • ξ) - c * τ ^ 2) / τ ^ (1 + 2 * s)
        by ring, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hquad_err τ ⟨hτ.1.le, hτ.2.le⟩)
      (Real.rpow_pos_of_pos hτ.1 _).le
  rw [Real.dist_eq, directionalFracOp_eq_split hδ hInt]
  set I_near := ∫ τ in Set.Ioo (0 : ℝ) δ, secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s)
  set I_tail := ∫ τ in Set.Ioi δ, secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s)
  set J := δ ^ (2 - 2 * s) / (2 * (1 - s))
  set C := Real.fracLaplacianConst (2 * s)
  have h1_lt : |C * (I_near - c * J)| < η * (3 / 2) := by
    have h1 : |C * (I_near - c * J)| ≤ η * (C * J) := by
      rw [abs_mul, abs_of_pos hC_pos]
      calc C * |I_near - c * J| ≤ C * (η * J) := mul_le_mul_of_nonneg_left hnear_err hC_pos.le
        _ = η * (C * J) := by ring
    exact h1.trans_lt (mul_lt_mul_of_pos_left hCJ_lt hη)
  have h3_le : |C * I_tail| ≤ C * (4 * B * (δ ^ (-2 * s) / (2 * s))) := by
    rw [abs_mul, abs_of_pos hC_pos]
    exact mul_le_mul_of_nonneg_left (tail_integral_bound hB hδ hs_pos) hC_pos.le
  rw [show C * (I_near + I_tail) - c =
    C * (I_near - c * J) + c * (C * J - 1) + C * I_tail by ring]
  calc |C * (I_near - c * J) + c * (C * J - 1) + C * I_tail|
      ≤ |C * (I_near - c * J) + c * (C * J - 1)| + |C * I_tail| := abs_add_le _ _
    _ ≤ (|C * (I_near - c * J)| + |c * (C * J - 1)|) + |C * I_tail| := by
        gcongr; exact abs_add_le _ _
    _ < η * (3 / 2) + ε / 3 + ε / 3 := by linarith
    _ < ε := by dsimp only [η]; linarith

end C2Bounds

end Papers.arxiv_2310_11111
