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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2307_03023.GapLemma
public import Papers.arxiv_2307_03023.IntegralAlexandrov
public import Papers.arxiv_2307_03023.LipschitzUpperBound

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Local Semiconcavity on Submanifolds and $c$-Conjugate Potential Covering

This module formalizes Definition 3.4 (`\label{definition_loc_semiconcave}`) and Lemma 3.5
(`\label{potentials_semiconcavity}`) from Section 3.2 of Nenna and Pegon (2024),
*Convergence rate of entropy-regularized multi-marginal optimal transport costs*:

* Convex $C^2$ and $C^2$-chart composition stability for `IsLambdaConcaveOn`
  (`isLambdaConcaveOn_of_contDiffOn_two_convex`, `isLambdaConcaveOn_comp_contDiffOn_two`);
* Local semiconcavity on a $C^2$ submanifold (`IsLocallySemiconcaveOnSubmanifold`) and on a
  product of $C^2$ submanifolds (`IsLocallySemiconcaveOnProduct`), together with `IsC2OnProduct`
  sufficiency criteria (`isLocallySemiconcaveOnProduct_of_isC2OnProduct`);
* The canonical global $c$-conjugate extension (`cConjugateExt`), global $c$-conjugacy
  (`IsGlobalCConjugate`), continuity on `X i` (`cConjugateExt_continuousOn`), and Lipschitz bounds
  (`cConjugateExt_lipschitz_of_locallyLipschitzOn`);
* **Lemma 3.5** (`potentials_semiconcavity` and `potentials_semiconcavity_of_global`):
  existence of a finite uniform cover by bi-Lipschitz $C^2$ submanifold charts on which the cost
  and the $c$-conjugate Kantorovich potentials share a common semiconcavity constant $\lambda$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2307_03023

/-! ### Semiconcavity Calculus Helpers -/

section LambdaConcaveCalculus

private lemma norm_sq_convex_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [h1, norm_sub_sq_real x y]
  have h1a : 1 - a = b := by linarith
  have h1b : 1 - b = a := by linarith
  calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
        (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2)
      = a * (1 - a) * ‖x‖ ^ 2 + b * (1 - b) * ‖y‖ ^ 2 - 2 * a * b * inner ℝ x y := by ring
    _ = a * b * (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) := by rw [h1a, h1b]; ring

/-- Restriction of `IsLambdaConcaveOn` to a convex subset. -/
theorem IsLambdaConcaveOn.subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ} {s t : Set E} {f : E → ℝ} (hf : IsLambdaConcaveOn lam t f)
    (hst : s ⊆ t) (hs : Convex ℝ s) : IsLambdaConcaveOn lam s f :=
  ConcaveOn.subset hf hst hs

/-- Congruence of `IsLambdaConcaveOn` for functions agreeing on `Ω`. -/
theorem IsLambdaConcaveOn.congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ} {Ω : Set E} {f g : E → ℝ} (hf : IsLambdaConcaveOn lam Ω f)
    (hfg : EqOn f g Ω) : IsLambdaConcaveOn lam Ω g :=
  ConcaveOn.congr hf fun x hx ↦ by simp only [hfg hx]

/-- Subtracting a constant preserves `IsLambdaConcaveOn`. -/
theorem IsLambdaConcaveOn.sub_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ} {Ω : Set E} {f : E → ℝ} (hf : IsLambdaConcaveOn lam Ω f) (c : ℝ) :
    IsLambdaConcaveOn lam Ω (fun x ↦ f x - c) := by
  have heq : (fun x ↦ (f x - c) - (lam / 2) * ‖x‖ ^ 2) =
      fun x ↦ (f x - (lam / 2) * ‖x‖ ^ 2) + (-c) := by ext x; ring
  change ConcaveOn ℝ Ω (fun x ↦ (f x - c) - (lam / 2) * ‖x‖ ^ 2)
  rw [heq]
  exact ConcaveOn.add_const hf (-c)

/-- A `C^2` function on an arbitrary open convex set `C` whose second Fréchet derivative has
operator norm bounded by `lam` on `C` is `lam`-concave on `C`. -/
theorem isLambdaConcaveOn_of_contDiffOn_two_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {lam : ℝ} {f : E → ℝ}
    (hC_conv : Convex ℝ C) (hC_open : IsOpen C) (hf : ContDiffOn ℝ 2 f C)
    (hbound : ∀ z ∈ C, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ lam) :
    IsLambdaConcaveOn lam C f := by
  rw [isLambdaConcaveOn_iff_convexOn]
  refine ⟨hC_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set v := y - x
  let φ : ℝ → ℝ := fun t ↦ (lam / 2) * ‖x + t • v‖ ^ 2 - f (x + t • v)
  let φ' : ℝ → ℝ := fun t ↦ lam * inner ℝ (x + t • v) v - fderiv ℝ f (x + t • v) v
  let φ'' : ℝ → ℝ := fun t ↦ lam * ‖v‖ ^ 2 - fderiv ℝ (fderiv ℝ f) (x + t • v) v v
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ C := fun t ht ↦ by
    rw [show x + t • v = (1 - t) • x + t • y by simp only [v]; module]
    exact hC_conv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    ContinuousOn.sub (by fun_prop) (hf.continuousOn.comp (by fun_prop) hseg)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hφ'_deriv : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt φ (φ' t) (interior (Icc (0 : ℝ) 1)) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hfc2 := hf.contDiffAt (hC_open.mem_nhds (hseg t (Ioo_subset_Icc_self ht)))
    have hq_deriv : HasDerivAt (fun s : ℝ ↦ (lam / 2) * ‖x + s • v‖ ^ 2)
        (lam * inner ℝ (x + t • v) v) t := by
      have hq_fn : (fun s : ℝ ↦ (lam / 2) * ‖x + s • v‖ ^ 2) =
          fun s : ℝ ↦ (lam / 2) * ‖x‖ ^ 2 + s * (lam * inner ℝ x v) +
            s ^ 2 * ((lam / 2) * ‖v‖ ^ 2) := funext fun s ↦ by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring
      rw [hq_fn]
      exact ((((hasDerivAt_const t ((lam / 2) * ‖x‖ ^ 2)).add
        ((hasDerivAt_id t).mul_const (lam * inner ℝ x v))).add
        ((hasDerivAt_pow 2 t).mul_const ((lam / 2) * ‖v‖ ^ 2))).congr_deriv
        (by rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq]; ring))
    exact (hq_deriv.sub
      ((hfc2.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
        (hline t))).hasDerivWithinAt
  have hφ''_deriv : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt φ' (φ'' t) (interior (Icc (0 : ℝ) 1)) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hfc2 := hf.contDiffAt (hC_open.mem_nhds (hseg t (Ioo_subset_Icc_self ht)))
    have hf'_diff := (hfc2.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by decide)
    have hlin_deriv : HasDerivAt (fun s : ℝ ↦ lam * inner ℝ (x + s • v) v) (lam * ‖v‖ ^ 2) t := by
      rw [show (fun s : ℝ ↦ lam * inner ℝ (x + s • v) v) =
          fun s : ℝ ↦ lam * inner ℝ x v + s * (lam * ‖v‖ ^ 2) from funext fun s ↦ by
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring]
      simpa using ((hasDerivAt_id t).mul_const (lam * ‖v‖ ^ 2)).const_add (lam * inner ℝ x v)
    have hf'_comp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • v) v)
        (fderiv ℝ (fderiv ℝ f) (x + t • v) v v) t := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x + t • v)
          hf'_diff.hasFDerivAt).comp_hasDerivAt t (hline t)
    exact (hlin_deriv.sub hf'_comp).hasDerivWithinAt
  have hφ''_nonneg : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 ≤ φ'' t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have h1 := Real.le_norm_self (fderiv ℝ (fderiv ℝ f) (x + t • v) v v)
    have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ f) (x + t • v) v) v
    have h3 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ f) (x + t • v)) v
    have h4 := hbound _ (hseg t (Ioo_subset_Icc_self ht))
    have h5 : fderiv ℝ (fderiv ℝ f) (x + t • v) v v ≤ lam * ‖v‖ ^ 2 := by
      nlinarith [norm_nonneg v, sq_nonneg ‖v‖]
    dsimp [φ'']; linarith
  have hφ_conv := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hφ_cont
    hφ'_deriv hφ''_deriv hφ''_nonneg
  have hstep := hφ_conv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab
  have hvec : x + b • v = a • x + b • y := by
    calc x + b • (y - x) = (1 - b) • x + b • y := by module
      _ = a • x + b • y := by rw [show 1 - b = a by linarith]
  rw [show a • (0 : ℝ) + b • (1 : ℝ) = b by simp] at hstep
  dsimp only [φ, smul_eq_mul] at hstep ⊢
  rw [hvec] at hstep
  simpa [v] using hstep

/-- Composition of a `lam`-concave and `L`-Lipschitz function `f` on convex `C'` with a `C^2` map
`Φ : C → C'` having bounded first and second derivatives on convex open `C` is
`(max lam 0 * M₁ ^ 2 + 2 * L * M₂)`-concave on `C`. -/
theorem isLambdaConcaveOn_comp_contDiffOn_two
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {C : Set E} {C' : Set F} {Φ : E → F} {f : F → ℝ} {M₁ M₂ lam L : ℝ}
    (hC_conv : Convex ℝ C) (hC_open : IsOpen C) (hC'_conv : Convex ℝ C')
    (hΦ : ContDiffOn ℝ 2 Φ C) (hMaps : MapsTo Φ C C')
    (hM₁ : ∀ x ∈ C, ‖fderiv ℝ Φ x‖ ≤ M₁)
    (hM₂ : ∀ x ∈ C, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M₂)
    (hf_conc : IsLambdaConcaveOn lam C' f)
    (hL : 0 ≤ L) (hf_lip : ∀ u ∈ C', ∀ v ∈ C', |f u - f v| ≤ L * ‖u - v‖) :
    IsLambdaConcaveOn (max lam 0 * M₁ ^ 2 + 2 * L * M₂) C (f ∘ Φ) := by
  let lam' : ℝ := max lam 0 * M₁ ^ 2 + 2 * L * M₂
  rw [isLambdaConcaveOn_iff_convexOn]
  refine ⟨hC_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hz : z ∈ C := hC_conv hx hy ha hb hab
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ Φ x)).trans (hM₁ x hx)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ Φ) x)).trans (hM₂ x hx)
  have hΦ_diff : ∀ w ∈ C, DifferentiableAt ℝ Φ w := fun w hw ↦
    (hΦ.contDiffAt (hC_open.mem_nhds hw)).differentiableAt (by decide)
  have hΦ'_diff : ∀ w ∈ C, DifferentiableAt ℝ (fderiv ℝ Φ) w := fun w hw ↦
    ((hΦ.contDiffAt (hC_open.mem_nhds hw)).fderiv_right
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦
    hC_conv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_eq : ∀ t : ℝ, γ t = x + t • (y - x) := fun t ↦ by dsimp [γ]; module
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    rw [show γ = fun s : ℝ ↦ x + s • (y - x) from funext hγ_eq]
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hγb : γ b = z := by simp [γ, z, show 1 - b = a by linarith]
  let v : F := fderiv ℝ Φ z (y - x)
  let g : ℝ → F := fun t ↦ Φ (γ t) - (Φ z + (t - b) • v)
  let g' : ℝ → F := fun t ↦ (fderiv ℝ Φ (γ t) - fderiv ℝ Φ z) (y - x)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hd1 := (hΦ_diff _ (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Φ z + (s - b) • v) v t := by
      simpa using (((hasDerivAt_id t).sub_const b).smul_const v).const_add (Φ z)
    exact hd1.sub hd2
  have hg'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ M₂ * |t - b| * ‖y - x‖ ^ 2 := fun t ht ↦ by
    have hlip_df := hC_conv.norm_image_sub_le_of_norm_fderiv_le hΦ'_diff hM₂ hz (hγ_mem t ht)
    have hγtz : γ t - z = (t - b) • (y - x) := by rw [← hγb, hγ_eq t, hγ_eq b]; module
    have h1 : ‖fderiv ℝ Φ (γ t) - fderiv ℝ Φ z‖ ≤ M₂ * (|t - b| * ‖y - x‖) := by
      simpa [hγtz, norm_smul, Real.norm_eq_abs] using hlip_df
    have h2 : ‖g' t‖ ≤ ‖fderiv ℝ Φ (γ t) - fderiv ℝ Φ z‖ * ‖y - x‖ :=
      ContinuousLinearMap.le_opNorm _ (y - x)
    nlinarith [norm_nonneg (y - x)]
  have hgb : g b = 0 := by simp [g, hγb]
  have h0b : b ≤ 1 := by linarith
  have hg0_norm : ‖g 0‖ ≤ M₂ * b ^ 2 * ‖y - x‖ ^ 2 := by
    have hmv := (convex_Icc (0 : ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g') (C := M₂ * b * ‖y - x‖ ^ 2)
      (fun t (ht : t ∈ Icc 0 b) ↦ (hg_deriv t ⟨ht.1, ht.2.trans h0b⟩).hasDerivWithinAt)
      (fun t (ht : t ∈ Icc 0 b) ↦ by
        have htb : |t - b| ≤ b := abs_le.2 ⟨by linarith [ht.1, hb], by linarith [ht.2]⟩
        exact (hg'_bound t ⟨ht.1, ht.2.trans h0b⟩).trans (by gcongr))
      ⟨hb, le_rfl⟩ ⟨le_rfl, hb⟩
    rw [hgb, sub_zero, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_nonneg hb] at hmv
    nlinarith
  have hg1_norm : ‖g 1‖ ≤ M₂ * a ^ 2 * ‖y - x‖ ^ 2 := by
    have hmv := (convex_Icc b (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g') (C := M₂ * a * ‖y - x‖ ^ 2)
      (fun t (ht : t ∈ Icc b 1) ↦ (hg_deriv t ⟨hb.trans ht.1, ht.2⟩).hasDerivWithinAt)
      (fun t (ht : t ∈ Icc b 1) ↦ by
        have hta : |t - b| ≤ a := abs_le.2 ⟨by linarith [ht.1, ha], by linarith [ht.2, hab]⟩
        exact (hg'_bound t ⟨hb.trans ht.1, ht.2⟩).trans (by gcongr))
      ⟨le_rfl, h0b⟩ ⟨h0b, le_rfl⟩
    have h1b : ‖(1 : ℝ) - b‖ = a := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    rw [hgb, sub_zero, h1b] at hmv
    nlinarith
  have hmid_err : ‖a • Φ x + b • Φ y - Φ z‖ ≤ a * b * M₂ * ‖x - y‖ ^ 2 := by
    have hmid_eq : a • Φ x + b • Φ y - Φ z = a • g 0 + b • g 1 := by
      have h0' : g 0 = Φ x - Φ z + b • v := by simp [g, show γ 0 = x by simp [γ]]; abel
      have h1' : g 1 = Φ y - Φ z - a • v := by
        simp [g, show γ 1 = y by simp [γ], show 1 - b = a by linarith]; abel
      rw [h0', h1']
      calc a • Φ x + b • Φ y - Φ z
          = a • Φ x + b • Φ y - (a + b) • Φ z + (a * b - b * a) • v := by
            rw [hab, one_smul, mul_comm a b, sub_self, zero_smul, add_zero]
        _ = a • (Φ x - Φ z + b • v) + b • (Φ y - Φ z - a • v) := by
            simp only [smul_add, smul_sub, smul_smul]; module
    rw [hmid_eq]
    calc ‖a • g 0 + b • g 1‖
        ≤ a * ‖g 0‖ + b * ‖g 1‖ := (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      _ ≤ a * (M₂ * b ^ 2 * ‖y - x‖ ^ 2) + b * (M₂ * a ^ 2 * ‖y - x‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hg0_norm ha)
            (mul_le_mul_of_nonneg_left hg1_norm hb)
      _ = a * b * M₂ * ‖x - y‖ ^ 2 := by
          have : (a + b) * (a * b * M₂ * ‖y - x‖ ^ 2) = a * b * M₂ * ‖x - y‖ ^ 2 := by
            rw [hab, one_mul, norm_sub_rev]
          linarith
  let w : F := a • Φ x + b • Φ y
  have hconc_w : a * f (Φ x) + b * f (Φ y) - f w ≤ (lam / 2) * (a * b * ‖Φ x - Φ y‖ ^ 2) := by
    have hstep := hf_conc.2 (hMaps hx) (hMaps hy) ha hb hab
    dsimp only [smul_eq_mul] at hstep
    change a * (f (Φ x) - (lam / 2) * ‖Φ x‖ ^ 2) + b * (f (Φ y) - (lam / 2) * ‖Φ y‖ ^ 2) ≤
        f w - (lam / 2) * ‖a • Φ x + b • Φ y‖ ^ 2 at hstep
    have hsq := congr_arg (lam / 2 * ·) (norm_sq_convex_diff (Φ x) (Φ y) ha hb hab)
    linarith
  have hΦ_lip : ‖Φ x - Φ y‖ ≤ M₁ * ‖x - y‖ :=
    hC_conv.norm_image_sub_le_of_norm_fderiv_le hΦ_diff hM₁ hy hx
  have hΦ_lip_sq : ‖Φ x - Φ y‖ ^ 2 ≤ M₁ ^ 2 * ‖x - y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hΦ_lip 2
    nlinarith
  have hconc_step : a * f (Φ x) + b * f (Φ y) - f w ≤
      (max lam 0 * M₁ ^ 2 / 2) * (a * b * ‖x - y‖ ^ 2) := by
    have hnn1 : 0 ≤ a * b * ‖Φ x - Φ y‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ max lam 0 / 2 := by positivity
    calc a * f (Φ x) + b * f (Φ y) - f w
        ≤ (lam / 2) * (a * b * ‖Φ x - Φ y‖ ^ 2) := hconc_w
      _ ≤ (max lam 0 / 2) * (a * b * ‖Φ x - Φ y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) zero_le_two) hnn1
      _ ≤ (max lam 0 / 2) * (a * b * (M₁ ^ 2 * ‖x - y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΦ_lip_sq (by positivity)) hnn2
      _ = (max lam 0 * M₁ ^ 2 / 2) * (a * b * ‖x - y‖ ^ 2) := by ring
  have hlip_step : f w - f (Φ z) ≤ (2 * L * M₂ / 2) * (a * b * ‖x - y‖ ^ 2) := by
    calc f w - f (Φ z) ≤ |f w - f (Φ z)| := le_abs_self _
      _ ≤ L * ‖w - Φ z‖ := hf_lip w (hC'_conv (hMaps hx) (hMaps hy) ha hb hab) (Φ z) (hMaps hz)
      _ ≤ L * (a * b * M₂ * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left hmid_err hL
      _ = (2 * L * M₂ / 2) * (a * b * ‖x - y‖ ^ 2) := by ring
  have hcomb : a * f (Φ x) + b * f (Φ y) - f (Φ z) ≤
      (lam' / 2) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖z‖ ^ 2) := by
    rw [norm_sq_convex_diff x y ha hb hab]; dsimp [lam']; linarith
  simp only [Function.comp_apply, smul_eq_mul]
  change (lam' / 2) * ‖z‖ ^ 2 - f (Φ z) ≤
      a * ((lam' / 2) * ‖x‖ ^ 2 - f (Φ x)) + b * ((lam' / 2) * ‖y‖ ^ 2 - f (Φ y))
  linarith

private lemma isLambdaConcaveOn_comp_affineIsometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {lam : ℝ} {U : Set F} {G : F → ℝ} (hG : IsLambdaConcaveOn lam U G)
    {Ω : Set E} (hΩ : Convex ℝ Ω) (x₀ : F) (L : E →L[ℝ] F) (hL_iso : ∀ v, ‖L v‖ = ‖v‖)
    (hMaps : ∀ u ∈ Ω, x₀ + L u ∈ U) (c₀ : ℝ) :
    IsLambdaConcaveOn lam Ω (fun u ↦ G (x₀ + L u) - c₀) := by
  refine ⟨hΩ, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  have hstep := hG.2 (hMaps u₁ hu₁) (hMaps u₂ hu₂) ha hb hab
  dsimp only [smul_eq_mul] at hstep ⊢
  have haff : a • (x₀ + L u₁) + b • (x₀ + L u₂) = x₀ + L (a • u₁ + b • u₂) := by
    calc a • (x₀ + L u₁) + b • (x₀ + L u₂)
        = (a + b) • x₀ + L (a • u₁ + b • u₂) := by rw [map_add, map_smul, map_smul]; module
      _ = x₀ + L (a • u₁ + b • u₂) := by rw [hab, one_smul]
  rw [haff] at hstep
  have hsq1 : a * ‖x₀ + L u₁‖ ^ 2 + b * ‖x₀ + L u₂‖ ^ 2 - ‖x₀ + L (a • u₁ + b • u₂)‖ ^ 2 =
      a * b * ‖u₁ - u₂‖ ^ 2 := by
    rw [← haff, norm_sq_convex_diff _ _ ha hb hab,
      show (x₀ + L u₁) - (x₀ + L u₂) = L (u₁ - u₂) by rw [map_sub]; abel, hL_iso]
  have hsq_eq : (lam / 2) * (a * ‖x₀ + L u₁‖ ^ 2 + b * ‖x₀ + L u₂‖ ^ 2 -
      ‖x₀ + L (a • u₁ + b • u₂)‖ ^ 2) =
      (lam / 2) * (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - ‖a • u₁ + b • u₂‖ ^ 2) := by
    rw [hsq1, norm_sq_convex_diff u₁ u₂ ha hb hab]
  have hc : a * c₀ + b * c₀ = c₀ := by rw [← add_mul, hab, one_mul]
  linarith

end LambdaConcaveCalculus

/-! ### Definition 3.4: Local Semiconcavity on $C^2$ Submanifolds -/

section LocalSemiconcavity

/-- **Definition 3.4** (`\label{definition_loc_semiconcave}`): a function `f : ℝ^N → ℝ` is locally
semiconcave on a `d`-dimensional $C^2$ submanifold `X ⊆ ℝ^N` if around every `x ∈ X` there exists a
$C^2$ diffeomorphism chart `ψ : W ∩ X → Ω` onto a convex open set `Ω ⊆ ℝ^d` such that `f ∘ ψ⁻¹`
is `lam`-concave on `Ω` for some `lam : ℝ`. -/
def IsLocallySemiconcaveOnSubmanifold {N : ℕ} (d : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x ∈ X, ∃ (W : Set (EuclideanSpace ℝ (Fin N)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (lam : ℝ),
    IsOpen W ∧ x ∈ W ∧ IsOpen Ω ∧ Convex ℝ Ω ∧
    ContDiffOn ℝ 2 ψ W ∧ ContDiffOn ℝ 2 ψ_inv Ω ∧
    MapsTo ψ (W ∩ X) Ω ∧ MapsTo ψ_inv Ω (W ∩ X) ∧
    LeftInvOn ψ_inv ψ (W ∩ X) ∧ RightInvOn ψ_inv ψ Ω ∧
    IsLambdaConcaveOn lam Ω (f ∘ ψ_inv)

/-- Definitional unfolding of `IsLocallySemiconcaveOnSubmanifold`. -/
theorem isLocallySemiconcaveOnSubmanifold_def {N : ℕ} (d : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsLocallySemiconcaveOnSubmanifold d X f ↔
      ∀ x ∈ X, ∃ (W : Set (EuclideanSpace ℝ (Fin N)))
        (Ω : Set (EuclideanSpace ℝ (Fin d)))
        (ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
        (ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (lam : ℝ),
        IsOpen W ∧ x ∈ W ∧ IsOpen Ω ∧ Convex ℝ Ω ∧
        ContDiffOn ℝ 2 ψ W ∧ ContDiffOn ℝ 2 ψ_inv Ω ∧
        MapsTo ψ (W ∩ X) Ω ∧ MapsTo ψ_inv Ω (W ∩ X) ∧
        LeftInvOn ψ_inv ψ (W ∩ X) ∧ RightInvOn ψ_inv ψ Ω ∧
        IsLambdaConcaveOn lam Ω (f ∘ ψ_inv) := by
  unfold IsLocallySemiconcaveOnSubmanifold; rfl

/-- Product-submanifold version of Definition 3.4: a cost `c : (Fin m → ℝ^N) → ℝ` is locally
semiconcave on `∏_i X_i` if around every `x ∈ ∏_i X_i` there exist marginal $C^2$ diffeomorphism
charts `(W_i, Ω_i, ψ_i, ψ_inv_i)` onto convex open sets `Ω_i ⊆ ℝ^{d_i}` such that `c ∘ ψ⁻¹` is
`lam`-concave on `toTangentProd d '' ∏_i Ω_i` for some `lam : ℝ`. -/
def IsLocallySemiconcaveOnProduct {m N : ℕ} (d : Fin m → ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ) : Prop :=
  ∀ x ∈ Set.univ.pi X,
    ∃ (W : Fin m → Set (EuclideanSpace ℝ (Fin N)))
      (Ω : ∀ i : Fin m, Set (EuclideanSpace ℝ (Fin (d i))))
      (ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
      (ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N))
      (lam : ℝ),
      (∀ i, IsOpen (W i) ∧ x i ∈ W i ∧ IsOpen (Ω i) ∧ Convex ℝ (Ω i) ∧
        ContDiffOn ℝ 2 (ψ i) (W i) ∧ ContDiffOn ℝ 2 (ψ_inv i) (Ω i) ∧
        MapsTo (ψ i) (W i ∩ X i) (Ω i) ∧ MapsTo (ψ_inv i) (Ω i) (W i ∩ X i) ∧
        LeftInvOn (ψ_inv i) (ψ i) (W i ∩ X i) ∧ RightInvOn (ψ_inv i) (ψ i) (Ω i)) ∧
      IsLambdaConcaveOn lam (toTangentProd d '' Set.univ.pi Ω)
        (fun z : TangentProd d ↦ c (fun i ↦ ψ_inv i ((toTangentProd d).symm z i)))

/-- Definitional unfolding of `IsLocallySemiconcaveOnProduct`. -/
theorem isLocallySemiconcaveOnProduct_def {m N : ℕ} (d : Fin m → ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ) :
    IsLocallySemiconcaveOnProduct d X c ↔
      ∀ x ∈ Set.univ.pi X,
        ∃ (W : Fin m → Set (EuclideanSpace ℝ (Fin N)))
          (Ω : ∀ i : Fin m, Set (EuclideanSpace ℝ (Fin (d i))))
          (ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
          (ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N))
          (lam : ℝ),
          (∀ i, IsOpen (W i) ∧ x i ∈ W i ∧ IsOpen (Ω i) ∧ Convex ℝ (Ω i) ∧
            ContDiffOn ℝ 2 (ψ i) (W i) ∧ ContDiffOn ℝ 2 (ψ_inv i) (Ω i) ∧
            MapsTo (ψ i) (W i ∩ X i) (Ω i) ∧ MapsTo (ψ_inv i) (Ω i) (W i ∩ X i) ∧
            LeftInvOn (ψ_inv i) (ψ i) (W i ∩ X i) ∧ RightInvOn (ψ_inv i) (ψ i) (Ω i)) ∧
          IsLambdaConcaveOn lam (toTangentProd d '' Set.univ.pi Ω)
            (fun z : TangentProd d ↦ c (fun i ↦ ψ_inv i ((toTangentProd d).symm z i))) := by
  unfold IsLocallySemiconcaveOnProduct; rfl

private lemma exists_bound_fderiv_of_contDiffOn_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ 2 f U) :
    (∃ M₁ : ℝ, ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ M₁) ∧
      (∃ M₂ : ℝ, ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂) := by
  have h1 : ContinuousOn (fun z ↦ ‖fderiv ℝ f z‖) K :=
    ContinuousOn.norm (E := E →L[ℝ] F) fun z hz ↦
      ((hf.contDiffAt (hU.mem_nhds (hKU hz))).fderiv_right
        (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ f) z‖) K :=
    ContinuousOn.norm (E := E →L[ℝ] E →L[ℝ] F) fun z hz ↦
      (((hf.contDiffAt (hU.mem_nhds (hKU hz))).fderiv_right
        (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
        (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := hK.bddAbove_image h1
  obtain ⟨M₂, hM₂⟩ := hK.bddAbove_image h2
  exact ⟨⟨M₁, fun z hz ↦ hM₁ ⟨z, hz, rfl⟩⟩, ⟨M₂, fun z hz ↦ hM₂ ⟨z, hz, rfl⟩⟩⟩

/-- Any `C^2` function on `ℝ^N` is locally semiconcave on every $C^2$ submanifold `X`. -/
theorem isLocallySemiconcaveOnSubmanifold_of_contDiff {N : ℕ} (d : ℕ)
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsC2Submanifold d X)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiff ℝ 2 f) :
    IsLocallySemiconcaveOnSubmanifold d X f := by
  intro x hx
  obtain ⟨W, R, ψ, ψ_inv, _, _, hW, hxW, hR, hψ, hψ_inv, hmaps_to, hmaps_from, _, hleft,
    hright, _, _⟩ := hX.exists_convex_bilipschitz_chart hx
  have hcomp : ContDiffOn ℝ 2 (f ∘ ψ_inv) (Metric.ball 0 (2 * R)) :=
    hf.contDiffOn.comp hψ_inv fun _ _ ↦ mem_univ _
  have hconc := isLambdaConcaveOn_of_contDiffOn_two (by positivity : 0 < 2 * R) hcomp
  rw [show (2 * R) / 2 = R by ring] at hconc
  exact ⟨W, Metric.ball 0 R, ψ, ψ_inv, _, hW, hxW, Metric.isOpen_ball, convex_ball 0 R,
    hψ, hψ_inv.mono (Metric.ball_subset_ball (by linarith)), hmaps_to, hmaps_from,
    hleft, hright, hconc⟩

/-- Any cost satisfying `IsC2OnProduct d X c` is locally semiconcave on `∏_i X_i`. -/
theorem isLocallySemiconcaveOnProduct_of_isC2OnProduct {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))} (hX : ∀ i, IsC2Submanifold (d i) (X i))
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : IsC2OnProduct d X c) :
    IsLocallySemiconcaveOnProduct d X c := by
  intro x hx
  have hx' : ∀ i, x i ∈ X i := fun i ↦ hx i (mem_univ i)
  choose W₀ R₀ ψ₀ ψ₀_inv _ _ hW₀ hxW₀ hR₀ hψ₀ hψ₀_inv hmaps_to₀ hmaps_from₀ _
    hleft₀ hright₀ _ _ using fun i : Fin m ↦ (hX i).exists_convex_bilipschitz_chart (hx' i)
  have hchart : ∀ i, IsLocalC2Chart (X i) (x i) (W₀ i) (R₀ i) (ψ₀ i) (ψ₀_inv i) := fun i ↦
    ⟨hW₀ i, hxW₀ i, hR₀ i, hψ₀ i, hψ₀_inv i, hmaps_to₀ i, hmaps_from₀ i, hleft₀ i, hright₀ i⟩
  let u₀ : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) := fun i ↦ ψ₀ i (x i)
  have hu₀_norm : ∀ i, ‖u₀ i‖ < R₀ i := fun i ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hmaps_to₀ i ⟨hxW₀ i, hx' i⟩
  let r : Fin m → ℝ := fun i ↦ (R₀ i - ‖u₀ i‖) / 2
  have hr_pos : ∀ i, 0 < r i := fun i ↦ half_pos (sub_pos.2 (hu₀_norm i))
  let Ω : ∀ i : Fin m, Set (EuclideanSpace ℝ (Fin (d i))) := fun i ↦ Metric.ball (u₀ i) (r i)
  let W : Fin m → Set (EuclideanSpace ℝ (Fin N)) := fun i ↦ W₀ i ∩ ψ₀ i ⁻¹' Ω i
  have hΩ_sub_R₀ : ∀ i, Metric.closedBall (u₀ i) (r i) ⊆ Metric.ball 0 (R₀ i) := fun i u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    have hnorm := hu.trans_lt (show r i < R₀ i - ‖u₀ i‖ by dsimp [r]; linarith [hu₀_norm i])
    calc ‖u‖ = ‖(u - u₀ i) + u₀ i‖ := by abel_nf
      _ ≤ ‖u - u₀ i‖ + ‖u₀ i‖ := norm_add_le _ _
      _ < R₀ i := by linarith
  let U_box : Set (TangentProd d) :=
    toTangentProd d '' Set.univ.pi (fun i ↦ Metric.ball 0 (R₀ i))
  let K_box : Set (TangentProd d) :=
    toTangentProd d '' Set.univ.pi (fun i ↦ Metric.closedBall (u₀ i) (r i))
  let c_chart : TangentProd d → ℝ := fun z ↦ c (fun i ↦ ψ₀_inv i ((toTangentProd d).symm z i))
  have hU_open : IsOpen U_box := (toTangentProd d).toHomeomorph.isOpenMap _
    (isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball)
  have hK_comp : IsCompact K_box :=
    (isCompact_univ_pi fun i ↦ isCompact_closedBall _ _).image (toTangentProd d).continuous
  have hK_sub : K_box ⊆ U_box := image_mono fun w hw i hi ↦ hΩ_sub_R₀ i (hw i hi)
  have hc_chart : ContDiffOn ℝ 2 c_chart U_box := by
    have hc_dom := hc.contDiffOn_chart hx' hchart
    refine hc_dom.comp (contDiffOn_pi.mpr fun i ↦ ?_) ?_
    · exact ((ContinuousLinearMap.proj i).comp
        (toTangentProd d).symm.toContinuousLinearMap).contDiff.contDiffOn
    · rintro z ⟨w, hw, rfl⟩ i _
      dsimp only
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hw i (mem_univ i)
  obtain ⟨_, ⟨M, hM⟩⟩ := exists_bound_fderiv_of_contDiffOn_two hU_open hK_comp hK_sub hc_chart
  let C_box : Set (TangentProd d) := toTangentProd d '' Set.univ.pi Ω
  have hC_open : IsOpen C_box := (toTangentProd d).toHomeomorph.isOpenMap _
    (isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball)
  have hC_conv : Convex ℝ C_box :=
    (convex_pi fun _ _ ↦ convex_ball _ _).linear_image (toTangentProd d).toLinearMap
  have hC_sub_K : C_box ⊆ K_box :=
    image_mono fun w hw i hi ↦ Metric.ball_subset_closedBall (hw i hi)
  have hconc := isLambdaConcaveOn_of_contDiffOn_two_convex hC_conv hC_open
    (hc_chart.mono (hC_sub_K.trans hK_sub)) (fun z hz ↦ hM z (hC_sub_K hz))
  refine ⟨W, Ω, ψ₀, ψ₀_inv, M, fun i ↦ ?_, hconc⟩
  refine ⟨(hψ₀ i).continuousOn.isOpen_inter_preimage (hW₀ i) Metric.isOpen_ball,
    ⟨hxW₀ i, Metric.mem_ball_self (hr_pos i)⟩, Metric.isOpen_ball, convex_ball _ _,
    (hψ₀ i).mono inter_subset_left,
    (hψ₀_inv i).mono (fun u hu ↦ Metric.ball_subset_ball (by linarith [hR₀ i])
      (hΩ_sub_R₀ i (Metric.ball_subset_closedBall hu))),
    fun y hy ↦ hy.1.2, fun u hu ↦ ?_,
    fun y hy ↦ hleft₀ i ⟨hy.1.1, hy.2⟩,
    fun u hu ↦ hright₀ i (hΩ_sub_R₀ i (Metric.ball_subset_closedBall hu))⟩
  have huR : u ∈ Metric.ball 0 (R₀ i) := hΩ_sub_R₀ i (Metric.ball_subset_closedBall hu)
  have hmem := hmaps_from₀ i huR
  refine ⟨⟨hmem.1, ?_⟩, hmem.2⟩
  simpa [mem_preimage, Ω, hright₀ i huR] using hu

/-- Any ambient `C^2` cost `c : (Fin m → ℝ^N) → ℝ` is locally semiconcave on any product of $C^2$
submanifolds. -/
theorem isLocallySemiconcaveOnProduct_of_contDiff {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))} (hX : ∀ i, IsC2Submanifold (d i) (X i))
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : ContDiff ℝ 2 c) :
    IsLocallySemiconcaveOnProduct d X c :=
  isLocallySemiconcaveOnProduct_of_isC2OnProduct hX (IsC2OnProduct.of_contDiff hc)

end LocalSemiconcavity

/-! ### Canonical Global $c$-Conjugate Extension -/

section CConjugateExtension

/-- Canonical global $c$-conjugate extension of `φ` from `K` to the entire ambient product:
`cConjugateExt c K φ i x = inf_{y_{-i} ∈ K_{-i}} (c(y) - ∑_{j ≠ i} φ_j(y_j))` with `y_i = x`. -/
def cConjugateExt {m : ℕ} {α : Fin m → Type*}
    (c : (∀ i, α i) → ℝ) (K : ∀ i, Set (α i)) (φ : ∀ i, α i → ℝ)
    (i : Fin m) (x : α i) : ℝ :=
  sInf {v : ℝ | ∃ y : ∀ j, α j,
    (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧ v = c y - ∑ j ∈ Finset.univ.erase i, φ j (y j)}

/-- Definitional unfolding of `cConjugateExt`. -/
theorem cConjugateExt_def {m : ℕ} {α : Fin m → Type*}
    (c : (∀ i, α i) → ℝ) (K : ∀ i, Set (α i)) (φ : ∀ i, α i → ℝ) (i : Fin m) (x : α i) :
    cConjugateExt c K φ i x = sInf {v : ℝ | ∃ y : ∀ j, α j,
      (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧ v = c y - ∑ j ∈ Finset.univ.erase i, φ j (y j)} := by
  unfold cConjugateExt; rfl

/-- Global $c$-conjugacy: `φ_i(x)` equals `cConjugateExt c K φ i x` on the whole ambient space. -/
def IsGlobalCConjugate {m : ℕ} {α : Fin m → Type*}
    (c : (∀ i, α i) → ℝ) (K : ∀ i, Set (α i)) (φ : ∀ i, α i → ℝ) : Prop :=
  ∀ i x, φ i x = cConjugateExt c K φ i x

/-- Definitional unfolding of `IsGlobalCConjugate`. -/
theorem isGlobalCConjugate_def {m : ℕ} {α : Fin m → Type*}
    (c : (∀ i, α i) → ℝ) (K : ∀ i, Set (α i)) (φ : ∀ i, α i → ℝ) :
    IsGlobalCConjugate c K φ ↔ ∀ i x, φ i x = cConjugateExt c K φ i x := by
  unfold IsGlobalCConjugate; rfl

/-- A globally $c$-conjugate potential family is $c$-conjugate on `K`. -/
theorem IsGlobalCConjugate.isCConjugate {m : ℕ} {α : Fin m → Type*}
    {c : (∀ i, α i) → ℝ} {K : ∀ i, Set (α i)} {φ : ∀ i, α i → ℝ}
    (hglob : IsGlobalCConjugate c K φ) : IsCConjugate c K φ :=
  fun i x _ ↦ (isGlobalCConjugate_def c K φ).1 hglob i x

/-- On each `K_i`, `cConjugateExt c K φ i` agrees with `φ_i` whenever `IsCConjugate c K φ`. -/
theorem cConjugateExt_eqOn_of_isCConjugate {m : ℕ} {α : Fin m → Type*}
    {c : (∀ i, α i) → ℝ} {K : ∀ i, Set (α i)} {φ : ∀ i, α i → ℝ}
    (hconj : IsCConjugate c K φ) (i : Fin m) :
    EqOn (cConjugateExt c K φ i) (φ i) (K i) := by
  intro x hx
  rw [cConjugateExt_def]
  exact (hconj i x hx).symm

/-- If `IsGlobalCConjugate c K φ`, then `cConjugateExt c K φ i = φ i` everywhere. -/
theorem cConjugateExt_eq_of_isGlobalCConjugate {m : ℕ} {α : Fin m → Type*}
    {c : (∀ i, α i) → ℝ} {K : ∀ i, Set (α i)} {φ : ∀ i, α i → ℝ}
    (hglob : IsGlobalCConjugate c K φ) (i : Fin m) :
    cConjugateExt c K φ i = φ i :=
  funext fun x ↦ ((isGlobalCConjugate_def c K φ).1 hglob i x).symm

/-- When `IsCConjugate c K φ`, the canonical extension `cConjugateExt c K φ` is globally
$c$-conjugate on the entire ambient space. -/
theorem cConjugateExt_isGlobalCConjugate {m : ℕ} {α : Fin m → Type*}
    {c : (∀ i, α i) → ℝ} {K : ∀ i, Set (α i)} {φ : ∀ i, α i → ℝ}
    (hconj : IsCConjugate c K φ) : IsGlobalCConjugate c K (cConjugateExt c K φ) := by
  rw [isGlobalCConjugate_def]
  intro i x
  rw [cConjugateExt_def, cConjugateExt_def]
  congr 1; ext v; simp only [mem_ofPred_eq]
  refine exists_congr fun y ↦ and_congr_right fun hyK ↦ and_congr_right fun _ ↦ ?_
  have hsum : ∑ j ∈ Finset.univ.erase i, cConjugateExt c K φ j (y j) =
      ∑ j ∈ Finset.univ.erase i, φ j (y j) :=
    Finset.sum_congr rfl fun j hj ↦
      cConjugateExt_eqOn_of_isCConjugate hconj j (hyK j (Finset.mem_erase.1 hj).1)
  rw [hsum]

private lemma cConjugateExt_set_eq_subtype {m : ℕ} {α : Fin m → Type*}
    {c : (∀ i, α i) → ℝ} {K : ∀ i, Set (α i)} (hK_ne : ∀ j, (K j).Nonempty)
    {φ : ∀ i, α i → ℝ} (i : Fin m) (x : α i) :
    {v : ℝ | ∃ y : ∀ j, α j,
      (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧ v = c y - ∑ j ∈ Finset.univ.erase i, φ j (y j)} =
    {v : ℝ | ∃ yK : ∀ j, K j,
      v = c (Function.update (fun j ↦ (yK j : α j)) i x) -
        ∑ j ∈ Finset.univ.erase i, φ j (yK j)} := by
  ext v; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨y, hyK, hyi, rfl⟩
    let yK : ∀ j, K j := fun j ↦
      if hji : j = i then ⟨(hK_ne j).some, (hK_ne j).some_mem⟩ else ⟨y j, hyK j hji⟩
    refine ⟨yK, ?_⟩
    have hupd : Function.update (fun j ↦ (yK j : α j)) i x = y := by
      ext j; by_cases hji : j = i
      · subst hji; simp [hyi]
      · simp [yK, hji]
    rw [hupd]
    exact congr_arg _ (Finset.sum_congr rfl fun j hj ↦ by simp [yK, (Finset.mem_erase.1 hj).1])
  · rintro ⟨yK, rfl⟩
    refine ⟨Function.update (fun j ↦ (yK j : α j)) i x, fun j hji ↦ by simp [hji, (yK j).2],
      Function.update_self i x _,
      congr_arg _ (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.1 hj).1])⟩

private lemma cConjugateExt_bddBelow_on {m : ℕ} {α : Fin m → Type*}
    [∀ i, TopologicalSpace (α i)] {X K : ∀ i, Set (α i)}
    (hK_comp : ∀ i, IsCompact (K i)) {i : Fin m} (hKX : ∀ j, j ≠ i → K j ⊆ X j)
    (hK_ne : ∀ j, (K j).Nonempty) {c : (∀ j, α j) → ℝ} (hc : ContinuousOn c (Set.univ.pi X))
    {φ : ∀ j, α j → ℝ} (hφ : ∀ j, ContinuousOn (φ j) (K j))
    {x : α i} (hx : x ∈ X i) :
    BddBelow {v : ℝ | ∃ y : ∀ j, α j,
      (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧ v = c y - ∑ j ∈ Finset.univ.erase i, φ j (y j)} := by
  have : ∀ j, CompactSpace (K j) := fun j ↦ isCompact_iff_compactSpace.mp (hK_comp j)
  let F : (∀ j, K j) → ℝ := fun yK ↦
    c (Function.update (fun j ↦ (yK j : α j)) i x) - ∑ j ∈ Finset.univ.erase i, φ j (yK j)
  have hF_cont : Continuous F :=
    (hc.comp_continuous (continuous_pi fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using continuous_const
      · simp only [Function.update_of_ne hji]
        exact continuous_subtype_val.comp (continuous_apply j)) fun yK j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hx
      · simp only [Function.update_of_ne hji]; exact hKX j hji (yK j).2).sub
      (continuous_finsetSum _ fun j _ ↦
        (continuousOn_iff_continuous_domRestrict.1 (hφ j)).comp (continuous_apply j))
  obtain ⟨B, hB⟩ := isCompact_univ.bddBelow_image hF_cont.continuousOn
  refine ⟨B, ?_⟩
  rw [cConjugateExt_set_eq_subtype hK_ne i x]
  rintro _ ⟨yK, rfl⟩
  exact hB ⟨yK, mem_univ yK, rfl⟩

/-- Pointwise upper bound on `cConjugateExt` assuming `c` is continuous on `Set.univ.pi X`
with `K j ⊆ X j` for `j ≠ i` and `y i ∈ X i`. -/
theorem cConjugateExt_le_on {m : ℕ} {α : Fin m → Type*} [∀ i, TopologicalSpace (α i)]
    {X K : ∀ i, Set (α i)} (hK_comp : ∀ i, IsCompact (K i))
    {i : Fin m} (hKX : ∀ j, j ≠ i → K j ⊆ X j) (hK_ne : ∀ j, (K j).Nonempty)
    {c : (∀ j, α j) → ℝ} (hc : ContinuousOn c (Set.univ.pi X))
    {φ : ∀ j, α j → ℝ} (hφ : ∀ j, ContinuousOn (φ j) (K j))
    {y : ∀ j, α j} (hy : ∀ j, j ≠ i → y j ∈ K j) (hyi : y i ∈ X i) :
    cConjugateExt c K φ i (y i) ≤ c y - ∑ j ∈ Finset.univ.erase i, φ j (y j) := by
  rw [cConjugateExt_def]
  exact csInf_le (cConjugateExt_bddBelow_on hK_comp hKX hK_ne hc hφ hyi) ⟨y, hy, rfl, rfl⟩

/-- Pointwise upper bound on `cConjugateExt` from any tuple matching on `j ≠ i`. -/
theorem cConjugateExt_le {m : ℕ} {α : Fin m → Type*} [∀ i, TopologicalSpace (α i)]
    {K : ∀ i, Set (α i)} (hK_comp : ∀ i, IsCompact (K i)) (hK_ne : ∀ i, (K i).Nonempty)
    {c : (∀ i, α i) → ℝ} (hc : Continuous c)
    {φ : ∀ i, α i → ℝ} (hφ : ∀ i, ContinuousOn (φ i) (K i))
    {i : Fin m} {y : ∀ j, α j} (hy : ∀ j, j ≠ i → y j ∈ K j) :
    cConjugateExt c K φ i (y i) ≤ c y - ∑ j ∈ Finset.univ.erase i, φ j (y j) :=
  cConjugateExt_le_on hK_comp (fun _ _ ↦ subset_univ _) hK_ne hc.continuousOn hφ hy (mem_univ _)

/-- `cConjugateExt c K φ i` is `ContinuousOn` on `X i` whenever `K j ⊆ X j` are compact
nonempty, `c` is `ContinuousOn` on `Set.univ.pi X`, and `φ j` are `ContinuousOn` on `K j`. -/
theorem cConjugateExt_continuousOn {m : ℕ} {α : Fin m → Type*} [∀ i, MetricSpace (α i)]
    {X K : ∀ i, Set (α i)} (hK_comp : ∀ i, IsCompact (K i)) (hKX : ∀ i, K i ⊆ X i)
    (hK_ne : ∀ i, (K i).Nonempty) {c : (∀ i, α i) → ℝ} (hc : ContinuousOn c (Set.univ.pi X))
    {φ : ∀ i, α i → ℝ} (hφ : ∀ i, ContinuousOn (φ i) (K i)) :
    ∀ i : Fin m, ContinuousOn (cConjugateExt c K φ i) (X i) := by
  intro i
  have : ∀ j, CompactSpace (K j) := fun j ↦ isCompact_iff_compactSpace.mp (hK_comp j)
  have : ∀ j, Nonempty (K j) := fun j ↦ ⟨⟨(hK_ne j).some, (hK_ne j).some_mem⟩⟩
  let F : X i × (∀ j, K j) → ℝ := fun p ↦
    c (Function.update (fun j ↦ (p.2 j : α j)) i (p.1 : α i)) -
      ∑ j ∈ Finset.univ.erase i, φ j (p.2 j)
  have hF_cont : Continuous F := by
    refine (hc.comp_continuous (continuous_pi fun j ↦ ?_) fun p j _ ↦ ?_).sub
      (continuous_finsetSum _ fun j _ ↦
        (continuousOn_iff_continuous_domRestrict.1 (hφ j)).comp
          ((continuous_apply j).comp continuous_snd))
    · by_cases hji : j = i
      · subst j; simp only [Function.update_self]; exact continuous_subtype_val.comp continuous_fst
      · simp only [Function.update_of_ne hji]
        exact continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)
    · by_cases hji : j = i
      · subst j; simp only [Function.update_self]; exact p.1.2
      · simp only [Function.update_of_ne hji]; exact hKX j (p.2 j).2
  have hsub_eq : ∀ z : α i,
      cConjugateExt c K φ i z = sInf {v : ℝ | ∃ yK : ∀ j, K j,
        v = c (Function.update (fun j ↦ (yK j : α j)) i z) -
          ∑ j ∈ Finset.univ.erase i, φ j (yK j)} :=
    fun z ↦ by rw [cConjugateExt_def, cConjugateExt_set_eq_subtype hK_ne i z]
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  have hex_δ : ∀ yK : ∀ j, K j, ∃ δy > 0, ∀ p,
      dist p (⟨x₀, hx₀⟩, yK) < δy → |F p - F (⟨x₀, hx₀⟩, yK)| < ε / 8 := fun yK ↦ by
    obtain ⟨δy, hδy, hFy⟩ := Metric.continuous_iff.1 hF_cont (⟨x₀, hx₀⟩, yK) (ε / 8) (by linarith)
    exact ⟨δy, hδy, fun p hp ↦ by simpa [Real.dist_eq] using hFy p hp⟩
  choose δy hδy_pos hFy using hex_δ
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun yK : ∀ j, K j ↦ Metric.ball yK (δy yK / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun yK _ ↦ mem_iUnion.2 ⟨yK, Metric.mem_ball_self (half_pos (hδy_pos yK))⟩)
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
    simpa using hs (mem_univ (fun j ↦ Classical.arbitrary (K j)))
  let δ : ℝ := s.inf' hs_ne (fun yK ↦ δy yK / 2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).2 fun yK _ ↦ half_pos (hδy_pos yK)
  have hstep : ∀ (a b : X i), dist (a : α i) x₀ < δ → dist (b : α i) x₀ < δ →
      cConjugateExt c K φ i a ≤ cConjugateExt c K φ i b + ε / 2 := fun a b ha hb ↦ by
    have hbdd_a := cConjugateExt_bddBelow_on hK_comp (fun j _ ↦ hKX j) hK_ne hc hφ a.2
    rw [cConjugateExt_set_eq_subtype hK_ne i (a : α i)] at hbdd_a
    change BddBelow {v : ℝ | ∃ yK : ∀ j, K j, v = F (a, yK)} at hbdd_a
    rw [hsub_eq (a : α i), hsub_eq (b : α i)]
    refine sub_le_iff_le_add.1 (le_csInf
      ⟨F (b, fun j ↦ Classical.arbitrary (K j)), ⟨fun j ↦ Classical.arbitrary (K j), rfl⟩⟩ ?_)
    rintro v ⟨yK, rfl⟩
    obtain ⟨y₀, hy₀s, hy₀b⟩ := mem_iUnion₂.1 (hs (mem_univ yK))
    have hδy₀ : δ ≤ δy y₀ / 2 := Finset.inf'_le _ hy₀s
    have hdist_pt : ∀ z : X i, dist (z : α i) x₀ < δ →
        dist (z, yK) (⟨x₀, hx₀⟩, y₀) < δy y₀ := fun z hz ↦ by
      rw [Prod.dist_eq]
      exact max_lt (hz.trans_le (by linarith [hδy_pos y₀]))
        ((Metric.mem_ball.1 hy₀b).trans (by linarith [hδy_pos y₀]))
    have hFa := abs_lt.1 (hFy y₀ (a, yK) (hdist_pt a ha))
    have hFb := abs_lt.1 (hFy y₀ (b, yK) (hdist_pt b hb))
    have hle_a : sInf {v | ∃ yK', v = F (a, yK')} ≤ F (a, yK) := csInf_le hbdd_a ⟨yK, rfl⟩
    linarith
  refine ⟨δ, hδ, fun x hx hxx₀ ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h0 : dist (⟨x₀, hx₀⟩ : X i).1 x₀ < δ := by simp [hδ]
  exact ⟨by linarith [hstep ⟨x₀, hx₀⟩ ⟨x, hx⟩ h0 hxx₀],
    by linarith [hstep ⟨x, hx⟩ ⟨x₀, hx₀⟩ hxx₀ h0]⟩

/-- The canonical global $c$-conjugate extension `cConjugateExt c K φ i` is continuous on the
entire ambient space whenever `K_j` are compact nonempty, `c` is continuous, and `φ_j` are
continuous on `K_j`. -/
theorem cConjugateExt_continuous {m : ℕ} {α : Fin m → Type*} [∀ i, MetricSpace (α i)]
    {K : ∀ i, Set (α i)} (hK_comp : ∀ i, IsCompact (K i)) (hK_ne : ∀ i, (K i).Nonempty)
    {c : (∀ i, α i) → ℝ} (hc : Continuous c)
    {φ : ∀ i, α i → ℝ} (hφ : ∀ i, ContinuousOn (φ i) (K i)) :
    ∀ i : Fin m, Continuous (cConjugateExt c K φ i) := fun i ↦
  continuousOn_univ.mp
    (cConjugateExt_continuousOn hK_comp (fun _ ↦ subset_univ _) hK_ne hc.continuousOn hφ i)

private lemma cConjugateExt_le_add_of_bound {m : ℕ} {α : Fin m → Type*}
    [∀ i, MetricSpace (α i)] {S K : ∀ i, Set (α i)} (hK_comp : ∀ i, IsCompact (K i))
    {i : Fin m} (hKS : ∀ j, j ≠ i → K j ⊆ S j) (hK_ne : ∀ j, (K j).Nonempty)
    {c : (∀ j, α j) → ℝ} (hc : ContinuousOn c (Set.univ.pi S))
    {φ : ∀ j, α j → ℝ} (hφ : ∀ j, ContinuousOn (φ j) (K j))
    {L : ℝ≥0} {T : Set (α i)} (hTS : T ⊆ S i) {x₁ x₂ : α i} (hx₂ : x₂ ∈ T)
    (hdiff : ∀ y : ∀ j, α j, (∀ j, j ≠ i → y j ∈ K j) → y i = x₁ →
      c (Function.update y i x₂) - c y ≤ (L : ℝ) * dist x₁ x₂) :
    cConjugateExt c K φ i x₂ ≤ cConjugateExt c K φ i x₁ + (L : ℝ) * dist x₁ x₂ := by
  let y₀ := Function.update (fun j ↦ (hK_ne j).some) i x₁
  have hne : {v : ℝ | ∃ y : ∀ j, α j, (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x₁ ∧
      v = c y - ∑ j ∈ Finset.univ.erase i, φ j (y j)}.Nonempty :=
    ⟨_, y₀, fun j hji ↦ by simp [y₀, hji, (hK_ne j).some_mem], by simp [y₀], rfl⟩
  rw [cConjugateExt_def c K φ i x₁, ← sub_le_iff_le_add]
  refine le_csInf hne ?_
  rintro v ⟨y, hyK, hyi, rfl⟩
  let y' : ∀ j, α j := Function.update y i x₂
  have hy'K : ∀ j, j ≠ i → y' j ∈ K j := fun j hji ↦ by simpa [y', hji] using hyK j hji
  have hlow := cConjugateExt_le_on hK_comp hKS hK_ne hc hφ hy'K (by simpa [y'] using hTS hx₂)
  simp only [y', Function.update_self] at hlow
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, φ j (y' j) = ∑ j ∈ Finset.univ.erase i, φ j (y j) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [y', (Finset.mem_erase.1 hj).1]
  have hcy := hdiff y hyK hyi
  rw [hsum_eq] at hlow
  linarith

private lemma mem_pi_and_dist_update_le {m : ℕ} {α : Fin m → Type*} [∀ i, MetricSpace (α i)]
    {S K : ∀ i, Set (α i)} {i : Fin m} (hKS : ∀ j, j ≠ i → K j ⊆ S j)
    {x₁ x₂ : α i} (hx₁ : x₁ ∈ S i) (hx₂ : x₂ ∈ S i)
    {y : ∀ j, α j} (hyK : ∀ j, j ≠ i → y j ∈ K j) (hyi : y i = x₁) :
    y ∈ Set.univ.pi S ∧ Function.update y i x₂ ∈ Set.univ.pi S ∧
      dist (Function.update y i x₂) y ≤ dist x₁ x₂ := by
  refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji; rwa [hyi]
    · exact hKS j hji (hyK j hji)
  · by_cases hji : j = i
    · subst hji; simpa using hx₂
    · simp [hji, hKS j hji (hyK j hji)]
  · rw [dist_comm x₁ x₂, dist_pi_le_iff dist_nonneg]
    intro j; by_cases hji : j = i
    · subst hji; simp [hyi]
    · simp [hji, dist_nonneg]

/-- If `c` is `Lc`-Lipschitz and continuous on a product set `Set.univ.pi S` containing `K_j` for
`j ≠ i`, then `cConjugateExt c K φ i` is `Lc`-Lipschitz on `S i`. -/
theorem cConjugateExt_lipschitzOnWith {m : ℕ} {α : Fin m → Type*} [∀ i, MetricSpace (α i)]
    {K : ∀ i, Set (α i)} (hK_comp : ∀ i, IsCompact (K i)) (hK_ne : ∀ i, (K i).Nonempty)
    {S : ∀ i, Set (α i)} (i : Fin m) (hKS : ∀ j, j ≠ i → K j ⊆ S j)
    {c : (∀ i, α i) → ℝ} (hc : ContinuousOn c (Set.univ.pi S))
    {φ : ∀ i, α i → ℝ} (hφ : ∀ i, ContinuousOn (φ i) (K i))
    {Lc : ℝ≥0} (hc_lip : LipschitzOnWith Lc c (Set.univ.pi S)) :
    LipschitzOnWith Lc (cConjugateExt c K φ i) (S i) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hc_lip ⊢
  have hle_pair : ∀ x₁ ∈ S i, ∀ x₂ ∈ S i,
      cConjugateExt c K φ i x₂ ≤ cConjugateExt c K φ i x₁ + (Lc : ℝ) * dist x₁ x₂ :=
    fun x₁ hx₁ x₂ hx₂ ↦ cConjugateExt_le_add_of_bound hK_comp hKS hK_ne hc hφ subset_rfl hx₂
      fun y hyK hyi ↦ by
        obtain ⟨hyS, hy'S, hdist_y⟩ := mem_pi_and_dist_update_le hKS hx₁ hx₂ hyK hyi
        exact ((le_abs_self _).trans (Real.dist_eq _ _).symm.le).trans
          ((hc_lip _ hy'S _ hyS).trans (mul_le_mul_of_nonneg_left hdist_y Lc.coe_nonneg))
  intro x₁ hx₁ x₂ hx₂
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := hle_pair x₂ hx₂ x₁ hx₁
  rw [dist_comm x₂ x₁] at h1
  exact ⟨by linarith, by linarith [hle_pair x₁ hx₁ x₂ hx₂]⟩

/-- When `c` is locally Lipschitz on `Set.univ.pi X`, `K_j ⊆ X_j` are compact nonempty, `φ_j`
are continuous on `K_j`, `Ω ⊆ Ω_cl` with `Ω_cl` compact, `ψ_inv` maps `Ω_cl` into `X i`, and
`ψ_inv` is Lipschitz on `Ω_cl`, then `(cConjugateExt c K φ i) ∘ ψ_inv` is Lipschitz on `Ω`. -/
theorem cConjugateExt_lipschitz_of_locallyLipschitzOn {m N d : ℕ}
    {X K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hK_comp : ∀ j, IsCompact (K j)) (hKX : ∀ j, K j ⊆ X j) (hK_ne : ∀ j, (K j).Nonempty)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : LocallyLipschitzOn (Set.univ.pi X) c)
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ∀ j, ContinuousOn (φ j) (K j))
    {i : Fin m} {Ω Ω_cl : Set (EuclideanSpace ℝ (Fin d))}
    {ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)} {Lψ_inv : ℝ≥0}
    (hΩ_sub : Ω ⊆ Ω_cl) (hΩ_cl_comp : IsCompact Ω_cl)
    (hmaps : MapsTo ψ_inv Ω_cl (X i)) (hψ_lip : LipschitzOnWith Lψ_inv ψ_inv Ω_cl) :
    ∃ L : ℝ≥0, LipschitzOnWith L (cConjugateExt c K φ i ∘ ψ_inv) Ω := by
  classical
  let T : Set (EuclideanSpace ℝ (Fin N)) := ψ_inv '' Ω_cl
  have hT_comp : IsCompact T := hΩ_cl_comp.image_of_continuousOn hψ_lip.continuousOn
  have hTX : T ⊆ X i := by rintro _ ⟨u, hu, rfl⟩; exact hmaps hu
  let S : Fin m → Set (EuclideanSpace ℝ (Fin N)) := fun j ↦ if j = i then T else K j
  have hS_comp : ∀ j, IsCompact (S j) := fun j ↦ by
    by_cases hji : j = i <;> simp [S, hji, hT_comp, hK_comp j]
  have hSX : ∀ j, S j ⊆ X j := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [S] using hTX
    · simpa [S, hji] using hKX j
  obtain ⟨δ₀, L₀, hδ₀, _, hLip₀⟩ := exists_dist_le_mul_of_locallyLipschitzOn_of_isCompact
    (isCompact_univ_pi hS_comp) (Set.pi_mono fun j _ ↦ hSX j) hc
  obtain ⟨M₀, hM₀⟩ := hT_comp.exists_bound_of_continuousOn
    ((cConjugateExt_continuousOn hK_comp hKX hK_ne hc.continuousOn hφ i).mono hTX)
  let M : ℝ := max M₀ 0
  have hM : ∀ x ∈ T, |cConjugateExt c K φ i x| ≤ M := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hM₀ x hx).trans (le_max_left M₀ 0)
  let L_gl : ℝ≥0 := max L₀ ⟨2 * M / δ₀, div_nonneg (by positivity) hδ₀.le⟩
  have hL₀_le : (L₀ : ℝ) ≤ L_gl := by exact_mod_cast le_max_left _ _
  have hLM_le : 2 * M / δ₀ ≤ L_gl := by
    exact_mod_cast le_max_right L₀ ⟨2 * M / δ₀, div_nonneg (by positivity) hδ₀.le⟩
  have hKS : ∀ j, j ≠ i → K j ⊆ S j := fun j hji ↦ by simp [S, hji]
  have hle_small : ∀ x₁ ∈ T, ∀ x₂ ∈ T, dist x₁ x₂ ≤ δ₀ →
      cConjugateExt c K φ i x₂ ≤ cConjugateExt c K φ i x₁ + (L_gl : ℝ) * dist x₁ x₂ :=
    fun x₁ hx₁ x₂ hx₂ hdist ↦ cConjugateExt_le_add_of_bound hK_comp (fun j _ ↦ hKX j) hK_ne
      hc.continuousOn hφ hTX hx₂ fun y hyK hyi ↦ by
        obtain ⟨hyS, hy'S, hdist_y⟩ := mem_pi_and_dist_update_le hKS
          (by simpa [S] using hx₁) (by simpa [S] using hx₂) hyK hyi
        have h1 : c (Function.update y i x₂) - c y ≤ (L₀ : ℝ) * dist (Function.update y i x₂) y :=
          ((le_abs_self _).trans (Real.dist_eq _ _).symm.le).trans
            (hLip₀ _ hy'S _ hyS (hdist_y.trans hdist))
        exact h1.trans (mul_le_mul hL₀_le hdist_y dist_nonneg L_gl.coe_nonneg)
  have hext_lip : LipschitzOnWith L_gl (cConjugateExt c K φ i) T := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x₁ hx₁ x₂ hx₂
    by_cases hdist : dist x₁ x₂ ≤ δ₀
    · rw [Real.dist_eq, abs_sub_le_iff]
      have h1 := hle_small x₂ hx₂ x₁ hx₁ (by rwa [dist_comm])
      rw [dist_comm x₂ x₁] at h1
      exact ⟨by linarith, by linarith [hle_small x₁ hx₁ x₂ hx₂ hdist]⟩
    · have hgt : δ₀ < dist x₁ x₂ := lt_of_not_ge hdist
      rw [Real.dist_eq]
      have h1 : |cConjugateExt c K φ i x₁ - cConjugateExt c K φ i x₂| ≤ 2 * M := by
        have := hM x₁ hx₁; have := hM x₂ hx₂; have := abs_sub (cConjugateExt c K φ i x₁)
          (cConjugateExt c K φ i x₂); linarith
      calc |cConjugateExt c K φ i x₁ - cConjugateExt c K φ i x₂|
          ≤ 2 * M := h1
        _ = (2 * M / δ₀) * δ₀ := by field_simp [hδ₀.ne']
        _ ≤ (L_gl : ℝ) * dist x₁ x₂ := mul_le_mul hLM_le hgt.le hδ₀.le L_gl.coe_nonneg
  exact ⟨L_gl * Lψ_inv, hext_lip.comp (hψ_lip.mono hΩ_sub) fun u hu ↦ ⟨u, hΩ_sub hu, rfl⟩⟩

end CConjugateExtension

/-! ### Lemma 3.5: Local Semiconcavity and Uniform Covering -/

section PotentialsSemiconcavity

private lemma norm_tangentBlockInj {m : ℕ} (d : Fin m → ℕ) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin (d i))) : ‖tangentBlockInj d i v‖ = ‖v‖ := by
  have hsq : ‖tangentBlockInj d i v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma,
      Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := congr_arg (fun z : EuclideanSpace ℝ (Fin (d i)) ↦ z.ofLp k)
        (tangentBlockProj_tangentBlockInj_self d i v)
      change ‖(tangentBlockInj d i v).ofLp ⟨i, k⟩‖ ^ 2 = ‖v.ofLp k‖ ^ 2
      rw [show (tangentBlockInj d i v).ofLp ⟨i, k⟩ = v.ofLp k from hk]
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := congr_arg (fun z : EuclideanSpace ℝ (Fin (d j)) ↦ z.ofLp k)
        (tangentBlockProj_tangentBlockInj_of_ne d hji v)
      change ‖(tangentBlockInj d i v).ofLp ⟨j, k⟩‖ ^ 2 = 0
      rw [show (tangentBlockInj d i v).ofLp ⟨j, k⟩ = 0 from hk]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  nlinarith [norm_nonneg (tangentBlockInj d i v), norm_nonneg v]

private lemma shrink_recentered_c2_chart {N d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsC2Submanifold d X)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin N))) (R : ℝ)
      (ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
      (ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (Lψ Lψ_inv : ℝ≥0),
      IsOpen W ∧ z ∈ W ∧ 0 < R ∧
      ContDiffOn ℝ 2 ψ W ∧ ContDiffOn ℝ 2 ψ_inv (Metric.ball 0 (2 * R)) ∧
      MapsTo ψ (W ∩ X) (Metric.ball 0 R) ∧
      MapsTo ψ_inv (Metric.ball 0 R) (W ∩ X) ∧
      MapsTo ψ_inv (Metric.closedBall 0 R) (Metric.ball z (δ / 4) ∩ X) ∧
      (W ∩ X ⊆ Metric.ball z (δ / 4)) ∧
      LeftInvOn ψ_inv ψ (W ∩ X) ∧ RightInvOn ψ_inv ψ (Metric.ball 0 R) ∧
      LipschitzOnWith Lψ ψ (W ∩ X) ∧ LipschitzOnWith Lψ_inv ψ_inv (Metric.closedBall 0 R) := by
  obtain ⟨W₀, R₀, ψ₀, ψ₀_inv, Lψ, Lψ_inv, hW₀, hzW₀, hR₀, hψ₀, hψ₀_inv, hmaps_to₀, hmaps_from₀,
    _, hleft₀, hright₀, hψ₀_lip, hψ₀_inv_lip⟩ := hX.exists_convex_bilipschitz_chart hz
  let u₀ := ψ₀ z
  have hu₀ : u₀ ∈ Metric.ball 0 R₀ := hmaps_to₀ ⟨hzW₀, hz⟩
  have hψ₀_inv_u₀ : ψ₀_inv u₀ = z := hleft₀ ⟨hzW₀, hz⟩
  have hu₀_norm : ‖u₀‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hu₀
  let s := R₀ - ‖u₀‖
  have hs : 0 < s := sub_pos.2 hu₀_norm
  let Lden := max (Lψ_inv : ℝ) 1
  have hLden : 0 < Lden := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R := min (s / 2) (δ / (8 * Lden))
  have hR : 0 < R := lt_min (half_pos hs) (div_pos hδ (by positivity))
  have h2R_s : 2 * R ≤ s := by linarith [min_le_left (s / 2) (δ / (8 * Lden))]
  have hLR_δ : (Lψ_inv : ℝ) * R ≤ δ / 8 := calc
    (Lψ_inv : ℝ) * R ≤ Lden * (δ / (8 * Lden)) :=
      mul_le_mul (le_max_left _ _) (min_le_right _ _) hR.le hLden.le
    _ = δ / 8 := by field_simp [hLden.ne']
  let ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d) := fun y ↦ ψ₀ y - u₀
  let ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) := fun u ↦ ψ₀_inv (u + u₀)
  let W : Set (EuclideanSpace ℝ (Fin N)) := W₀ ∩ ψ ⁻¹' Metric.ball 0 R ∩ Metric.ball z (δ / 4)
  have hW_open : IsOpen W := ((hψ₀.continuousOn.sub continuousOn_const).isOpen_inter_preimage
    hW₀ Metric.isOpen_ball).inter Metric.isOpen_ball
  have hzW : z ∈ W := ⟨⟨hzW₀, by simp [ψ, u₀, hR]⟩, Metric.mem_ball_self (by positivity)⟩
  have hshift_2R : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R),
      u + u₀ ∈ Metric.ball 0 R₀ := fun u hu ↦ by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hu ⊢
    calc ‖u + u₀‖ ≤ ‖u‖ + ‖u₀‖ := norm_add_le u u₀
      _ < R₀ := by linarith [sub_add_cancel R₀ ‖u₀‖]
  have hshift_cl : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      u + u₀ ∈ Metric.ball 0 R₀ := fun u hu ↦
    hshift_2R u (Metric.closedBall_subset_ball (by linarith) hu)
  have hψ_c2 : ContDiffOn ℝ 2 ψ W :=
    (hψ₀.mono (inter_subset_left.trans inter_subset_left)).sub contDiffOn_const
  have hψ_inv_c2 : ContDiffOn ℝ 2 ψ_inv (Metric.ball 0 (2 * R)) :=
    hψ₀_inv.comp (contDiff_id.add contDiff_const).contDiffOn fun u hu ↦
      Metric.ball_subset_ball (by linarith) (hshift_2R u hu)
  have hmaps_cl : MapsTo ψ_inv (Metric.closedBall 0 R) (Metric.ball z (δ / 4) ∩ X) := fun u hu ↦ by
    have hu₀_mem := hshift_cl u hu
    have h1 := hψ₀_inv_lip.dist_le_mul (u + u₀) (Metric.ball_subset_closedBall hu₀_mem)
      u₀ (Metric.ball_subset_closedBall hu₀)
    rw [hψ₀_inv_u₀, dist_eq_norm, dist_eq_norm, add_sub_cancel_right] at h1
    have hu_norm : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hdist : dist (ψ_inv u) z < δ / 4 := by
      rw [dist_eq_norm]
      exact h1.trans_lt ((mul_le_mul_of_nonneg_left hu_norm Lψ_inv.coe_nonneg).trans_lt
        (hLR_δ.trans_lt (by linarith)))
    exact ⟨hdist, (hmaps_from₀ hu₀_mem).2⟩
  have hmaps_from : MapsTo ψ_inv (Metric.ball 0 R) (W ∩ X) := fun u hu ↦ by
    have hu₀_mem := hshift_cl u (Metric.ball_subset_closedBall hu)
    have hWX₀ := hmaps_from₀ hu₀_mem
    have hright_u : ψ (ψ_inv u) = u := by
      dsimp [ψ, ψ_inv]; rw [hright₀ hu₀_mem, add_sub_cancel_right]
    exact ⟨⟨⟨hWX₀.1, by simp [mem_preimage, hright_u, hu]⟩,
      (hmaps_cl (Metric.ball_subset_closedBall hu)).1⟩, hWX₀.2⟩
  have hψ_lip : LipschitzOnWith Lψ ψ (W ∩ X) :=
    lipschitzOnWith_iff_dist_le_mul.2 fun a ha b hb ↦ by
      rw [dist_sub_right]; exact hψ₀_lip.dist_le_mul a ⟨ha.1.1.1, ha.2⟩ b ⟨hb.1.1.1, hb.2⟩
  have hψ_inv_lip : LipschitzOnWith Lψ_inv ψ_inv (Metric.closedBall 0 R) :=
    lipschitzOnWith_iff_dist_le_mul.2 fun a ha b hb ↦ by
      simpa [ψ_inv, dist_add_right] using hψ₀_inv_lip.dist_le_mul (a + u₀)
        (Metric.ball_subset_closedBall (hshift_cl a ha)) (b + u₀)
        (Metric.ball_subset_closedBall (hshift_cl b hb))
  exact ⟨W, R, ψ, ψ_inv, Lψ, Lψ_inv, hW_open, hzW, hR, hψ_c2, hψ_inv_c2, fun _ hy ↦ hy.1.1.2,
    hmaps_from, hmaps_cl, fun _ hy ↦ hy.1.2,
    fun y hy ↦ by dsimp [ψ_inv, ψ]; rw [sub_add_cancel]; exact hleft₀ ⟨hy.1.1.1, hy.2⟩,
    fun u hu ↦ by dsimp [ψ, ψ_inv]; rw [hright₀ (hshift_cl u (Metric.ball_subset_closedBall hu)),
      add_sub_cancel_right],
    hψ_lip, hψ_inv_lip⟩

private lemma exists_lebesgue_product_cover {m N : ℕ} {d : Fin m → ℕ}
    {X S : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hS_comp : ∀ i, IsCompact (S i)) (hSX : ∀ i, S i ⊆ X i)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc_semi : IsLocallySemiconcaveOnProduct d X c) :
    ∃ δ > 0, ∀ q ∈ Set.univ.pi S,
      ∃ (W_p : Fin m → Set (EuclideanSpace ℝ (Fin N)))
        (ψ_p : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
        (ψ_inv_p : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N))
        (lam_p L_p : ℝ) (q_p : TangentProd d) (ρ_p : ℝ),
        (∀ i, IsOpen (W_p i) ∧ ContDiffOn ℝ 2 (ψ_p i) (W_p i) ∧
          LeftInvOn (ψ_inv_p i) (ψ_p i) (W_p i ∩ X i)) ∧
        0 ≤ L_p ∧ 0 < ρ_p ∧ (Metric.ball q δ ⊆ Set.univ.pi W_p) ∧
        (∀ x ∈ Metric.ball q δ ∩ Set.univ.pi X,
          toTangentProd d (fun i ↦ ψ_p i (x i)) ∈ Metric.ball q_p (2 * ρ_p)) ∧
        IsLambdaConcaveOn lam_p (Metric.ball q_p (2 * ρ_p))
          (fun z : TangentProd d ↦ c (fun i ↦ ψ_inv_p i ((toTangentProd d).symm z i))) ∧
        (∀ u ∈ Metric.ball q_p (2 * ρ_p), ∀ v ∈ Metric.ball q_p (2 * ρ_p),
          |c (fun i ↦ ψ_inv_p i ((toTangentProd d).symm u i)) -
           c (fun i ↦ ψ_inv_p i ((toTangentProd d).symm v i))| ≤ L_p * ‖u - v‖) := by
  classical
  have hlocal : ∀ p : Set.univ.pi S, ∃ r_p : ℝ, 0 < r_p ∧
      ∃ (W_p : Fin m → Set (EuclideanSpace ℝ (Fin N)))
        (ψ_p : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
        (ψ_inv_p : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N))
        (lam_p L_p : ℝ) (q_p : TangentProd d) (ρ_p : ℝ),
        (∀ i, IsOpen (W_p i) ∧ ContDiffOn ℝ 2 (ψ_p i) (W_p i) ∧
          LeftInvOn (ψ_inv_p i) (ψ_p i) (W_p i ∩ X i)) ∧
        0 ≤ L_p ∧ 0 < ρ_p ∧ (Metric.ball p.1 r_p ⊆ Set.univ.pi W_p) ∧
        (∀ x ∈ Metric.ball p.1 r_p ∩ Set.univ.pi X,
          toTangentProd d (fun i ↦ ψ_p i (x i)) ∈ Metric.ball q_p (2 * ρ_p)) ∧
        IsLambdaConcaveOn lam_p (Metric.ball q_p (2 * ρ_p))
          (fun z : TangentProd d ↦ c (fun i ↦ ψ_inv_p i ((toTangentProd d).symm z i))) ∧
        (∀ u ∈ Metric.ball q_p (2 * ρ_p), ∀ v ∈ Metric.ball q_p (2 * ρ_p),
          |c (fun i ↦ ψ_inv_p i ((toTangentProd d).symm u i)) -
           c (fun i ↦ ψ_inv_p i ((toTangentProd d).symm v i))| ≤ L_p * ‖u - v‖) := by
    rintro ⟨p, hp⟩
    obtain ⟨W_p, Ω_p, ψ_p, ψ_inv_p, lam_p, hchart, hconc⟩ :=
      hc_semi p (fun i _ ↦ hSX i (hp i (mem_univ i)))
    let U_p : Set (TangentProd d) := toTangentProd d '' Set.univ.pi Ω_p
    let c_p : TangentProd d → ℝ :=
      fun z ↦ c (fun i ↦ ψ_inv_p i ((toTangentProd d).symm z i))
    have hU_open : IsOpen U_p := (toTangentProd d).toHomeomorph.isOpenMap _
      (isOpen_set_pi finite_univ fun i _ ↦ (hchart i).2.2.1)
    let q_p : TangentProd d := toTangentProd d (fun i ↦ ψ_p i (p i))
    have hq_mem : q_p ∈ U_p := ⟨fun i ↦ ψ_p i (p i), fun i _ ↦
      (hchart i).2.2.2.2.2.2.1 ⟨(hchart i).2.1, hSX i (hp i (mem_univ i))⟩, rfl⟩
    let g_p : TangentProd d → ℝ := fun z ↦ c_p z - (lam_p / 2) * ‖z‖ ^ 2
    obtain ⟨K_loc, t_loc, ht_nhds, hlip_t⟩ := ConcaveOn.locallyLipschitzOn hU_open hconc hq_mem
    rw [hU_open.nhdsWithin_eq hq_mem] at ht_nhds
    obtain ⟨ρ_p, hρ_p, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (Filter.inter_mem ht_nhds (hU_open.mem_nhds hq_mem))
    let V_p : Set (TangentProd d) := Metric.ball q_p (2 * (ρ_p / 2))
    have hV_sub_t : V_p ⊆ t_loc := fun z hz ↦ (hρ_sub (Metric.ball_subset_ball (by linarith) hz)).1
    have hV_sub_U : V_p ⊆ U_p := fun z hz ↦ (hρ_sub (Metric.ball_subset_ball (by linarith) hz)).2
    let L_p : ℝ := (K_loc : ℝ) + |lam_p| * (‖q_p‖ + ρ_p)
    have hlip_V : ∀ u ∈ V_p, ∀ v ∈ V_p, |c_p u - c_p v| ≤ L_p * ‖u - v‖ := fun u hu v hv ↦ by
      have hg_uv : |g_p u - g_p v| ≤ (K_loc : ℝ) * ‖u - v‖ := by
        have h1 := (hlip_t.mono hV_sub_t).dist_le_mul u hu v hv
        rwa [Real.dist_eq, dist_eq_norm] at h1
      have hball_n : ∀ w ∈ V_p, ‖w‖ ≤ ‖q_p‖ + ρ_p := fun w hw ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have htr := norm_add_le (w - q_p) q_p; rw [sub_add_cancel] at htr; linarith
      have hq_uv : |(lam_p / 2) * ‖u‖ ^ 2 - (lam_p / 2) * ‖v‖ ^ 2| ≤
          |lam_p| * (‖q_p‖ + ρ_p) * ‖u - v‖ := by
        rw [show (lam_p / 2) * ‖u‖ ^ 2 - (lam_p / 2) * ‖v‖ ^ 2 =
            (lam_p / 2) * (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) by ring, abs_mul, abs_mul, abs_div,
          Nat.abs_ofNat]
        have h2 : |‖u‖ + ‖v‖| ≤ 2 * (‖q_p‖ + ρ_p) := by
          rw [abs_of_nonneg (by positivity)]; linarith [hball_n u hu, hball_n v hv]
        calc (|lam_p| / 2) * |‖u‖ + ‖v‖| * |‖u‖ - ‖v‖|
            ≤ (|lam_p| / 2) * (2 * (‖q_p‖ + ρ_p)) * ‖u - v‖ := by
              have := abs_norm_sub_norm_le u v; gcongr
          _ = |lam_p| * (‖q_p‖ + ρ_p) * ‖u - v‖ := by ring
      rw [show c_p u - c_p v =
          (g_p u - g_p v) + ((lam_p / 2) * ‖u‖ ^ 2 - (lam_p / 2) * ‖v‖ ^ 2) by dsimp [g_p]; ring]
      exact (abs_add_le _ _).trans ((add_le_add hg_uv hq_uv).trans_eq (by dsimp [L_p]; ring))
    let Ψ_p : (Fin m → EuclideanSpace ℝ (Fin N)) → TangentProd d :=
      fun x ↦ toTangentProd d (fun i ↦ ψ_p i (x i))
    have hΨ_cont : ContinuousOn Ψ_p (Set.univ.pi W_p) :=
      (toTangentProd d).continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i ↦ ((hchart i).2.2.2.2.1.continuousOn).comp
          (continuous_apply i).continuousOn fun x hx ↦ hx i (mem_univ i))
    have hB_open : IsOpen (Set.univ.pi W_p ∩ Ψ_p ⁻¹' V_p) :=
      hΨ_cont.isOpen_inter_preimage
        (isOpen_set_pi finite_univ fun i _ ↦ (hchart i).1) Metric.isOpen_ball
    obtain ⟨r_p, hr_p, hr_sub⟩ := Metric.isOpen_iff.1 hB_open p
      ⟨fun i _ ↦ (hchart i).2.1, Metric.mem_ball_self (by positivity)⟩
    exact ⟨r_p, hr_p, W_p, ψ_p, ψ_inv_p, lam_p, L_p, q_p, ρ_p / 2,
      fun i ↦ ⟨(hchart i).1, (hchart i).2.2.2.2.1, (hchart i).2.2.2.2.2.2.2.2.1⟩,
      by positivity, half_pos hρ_p, hr_sub.trans inter_subset_left,
      fun x hx ↦ (hr_sub hx.1).2, hconc.subset hV_sub_U (convex_ball _ _), hlip_V⟩
  choose r_p hr_p hrest using hlocal
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ_pi hS_comp)
    (c := fun p : Set.univ.pi S ↦ Metric.ball p.1 (r_p p)) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_p ⟨x, hx⟩)⟩)
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  obtain ⟨p, hq_sub⟩ := hleb q hq
  obtain ⟨W_p, ψ_p, ψ_inv_p, lam_p, L_p, q_p, ρ_p, hchart_p, hL_p, hρ_p, hball_p, hΨ_p,
    hconc_p, hlip_p⟩ := hrest p
  exact ⟨W_p, ψ_p, ψ_inv_p, lam_p, L_p, q_p, ρ_p, hchart_p, hL_p, hρ_p,
    hq_sub.trans hball_p, fun x hx ↦ hΨ_p x ⟨hq_sub hx.1, hx.2⟩, hconc_p, hlip_p⟩

private lemma exists_semiconcave_cover {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))} (hX : ∀ i, IsC2Submanifold (d i) (X i))
    {S : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hS_comp : ∀ i, IsCompact (S i)) (hSX : ∀ i, S i ⊆ X i) (hS_ne : ∀ i, (S i).Nonempty)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc_semi : IsLocallySemiconcaveOnProduct d X c) :
    ∃ (lam : ℝ) (J : ℕ)
      (W : Fin m → Fin J → Set (EuclideanSpace ℝ (Fin N)))
      (R : Fin m → Fin J → ℝ)
      (ψ : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
      (ψ_inv : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N))
      (Lψ Lψ_inv : Fin m → Fin J → ℝ≥0),
      0 ≤ lam ∧ 0 < J ∧ (∀ i j, IsOpen (W i j)) ∧ (∀ i, S i ⊆ ⋃ j : Fin J, W i j) ∧
      (∀ i j, (W i j ∩ S i).Nonempty) ∧ (∀ i j, 0 < R i j) ∧
      (∀ i j, ContDiffOn ℝ 2 (ψ i j) (W i j)) ∧
      (∀ i j, ContDiffOn ℝ 2 (ψ_inv i j) (Metric.ball 0 (2 * R i j))) ∧
      (∀ i j, MapsTo (ψ i j) (W i j ∩ X i) (Metric.ball 0 (R i j))) ∧
      (∀ i j, MapsTo (ψ_inv i j) (Metric.ball 0 (R i j)) (W i j ∩ X i)) ∧
      (∀ i j, MapsTo (ψ_inv i j) (Metric.closedBall 0 (R i j)) (X i)) ∧
      (∀ i j, LeftInvOn (ψ_inv i j) (ψ i j) (W i j ∩ X i)) ∧
      (∀ i j, RightInvOn (ψ_inv i j) (ψ i j) (Metric.ball 0 (R i j))) ∧
      (∀ i j, LipschitzOnWith (Lψ i j) (ψ i j) (W i j ∩ X i)) ∧
      (∀ i j, LipschitzOnWith (Lψ_inv i j) (ψ_inv i j) (Metric.closedBall 0 (R i j))) ∧
      (∀ k : Fin m → Fin J, IsLambdaConcaveOn lam
        (toTangentProd d '' Set.univ.pi (fun i ↦ Metric.ball 0 (R i (k i))))
        (fun z : TangentProd d ↦ c (fun i ↦ ψ_inv i (k i) ((toTangentProd d).symm z i)))) := by
  classical
  obtain ⟨δ, hδ, hleb⟩ := exists_lebesgue_product_cover hS_comp hSX hc_semi
  choose W_c R_c ψ_c ψ_inv_c Lψ_c Lψ_inv_c hW_c hz_c hR_c hψ_c hψ_inv_c hmt_c hmf_c
    hcl_c hWX_c hleft_c hright_c hlip_c hlip_inv_c using
    fun (i : Fin m) (z : S i) ↦ shrink_recentered_c2_chart (hX i) (hSX i z.2) hδ
  have hS_fin : ∀ i : Fin m, ∃ s : Finset (S i), s.Nonempty ∧ S i ⊆ ⋃ z ∈ s, W_c i z := by
    intro i
    obtain ⟨s, hs⟩ := (hS_comp i).elim_finite_subcover (W_c i) (hW_c i)
      fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hz_c i ⟨x, hx⟩⟩
    obtain ⟨x₀, hx₀⟩ := hS_ne i
    obtain ⟨z, hzs, _⟩ := mem_iUnion₂.1 (hs hx₀)
    exact ⟨s, ⟨z, hzs⟩, hs⟩
  choose s_fin hs_ne hs_cov using hS_fin
  let J : ℕ := max 1 (Finset.univ.sup fun i : Fin m ↦ (s_fin i).card)
  have hJ : 0 < J := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcard_le : ∀ i : Fin m, (s_fin i).card ≤ J := fun i ↦
    (Finset.le_sup (f := fun j : Fin m ↦ (s_fin j).card) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  let pick : ∀ i : Fin m, Fin J → S i := fun i j ↦
    ((s_fin i).equivFin.symm ⟨if h : j.val < (s_fin i).card then j.val else 0, by
      split_ifs with h <;> [exact h; exact Finset.card_pos.2 (hs_ne i)]⟩).1
  have hpick_cov : ∀ i : Fin m, S i ⊆ ⋃ j : Fin J, W_c i (pick i j) := by
    intro i x hx
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.1 (hs_cov i hx)
    let k : Fin (s_fin i).card := (s_fin i).equivFin ⟨z, hzs⟩
    let j : Fin J := ⟨k.val, lt_of_lt_of_le k.isLt (hcard_le i)⟩
    have hpk : pick i j = z := by
      have hsub : (⟨if h : j.val < (s_fin i).card then j.val else 0, by
          split_ifs with h <;> [exact h; exact Finset.card_pos.2 (hs_ne i)]⟩ :
          Fin (s_fin i).card) = k := Fin.ext (by simp [j, k.isLt])
      exact congr_arg Subtype.val ((congr_arg (s_fin i).equivFin.symm hsub).trans
        ((s_fin i).equivFin.symm_apply_apply ⟨z, hzs⟩))
    exact mem_iUnion.2 ⟨j, hpk ▸ hxz⟩
  let W : Fin m → Fin J → Set (EuclideanSpace ℝ (Fin N)) := fun i j ↦ W_c i (pick i j)
  let R : Fin m → Fin J → ℝ := fun i j ↦ R_c i (pick i j)
  let ψ : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)) :=
    fun i j ↦ ψ_c i (pick i j)
  let ψ_inv : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N) :=
    fun i j ↦ ψ_inv_c i (pick i j)
  have hconc_k : ∀ k : Fin m → Fin J, ∃ lam_k : ℝ, IsLambdaConcaveOn lam_k
      (toTangentProd d '' Set.univ.pi (fun i ↦ Metric.ball 0 (R i (k i))))
      (fun z : TangentProd d ↦ c (fun i ↦ ψ_inv i (k i) ((toTangentProd d).symm z i))) := by
    intro k
    have hne_i : ∀ i : Fin m, (W i (k i) ∩ S i).Nonempty := fun i ↦
      ⟨(pick i (k i)).1, hz_c i (pick i (k i)), (pick i (k i)).2⟩
    let q : Fin m → EuclideanSpace ℝ (Fin N) := fun i ↦ (hne_i i).some
    obtain ⟨W_p, ψ_p, ψ_inv_p, _, _, _, _, hchart_p, hL_p, _, hball_p, hΨ_p, hconc_p, hlip_p⟩ :=
      hleb q fun i _ ↦ (hne_i i).some_mem.2
    let C_box : Set (TangentProd d) :=
      toTangentProd d '' Set.univ.pi (fun i ↦ Metric.ball 0 (R i (k i)))
    let K_C : Set (TangentProd d) :=
      toTangentProd d '' Set.univ.pi (fun i ↦ Metric.closedBall 0 (R i (k i)))
    let U2_C : Set (TangentProd d) :=
      toTangentProd d '' Set.univ.pi (fun i ↦ Metric.ball 0 (2 * R i (k i)))
    let σ : TangentProd d → (Fin m → EuclideanSpace ℝ (Fin N)) :=
      fun z i ↦ ψ_inv i (k i) ((toTangentProd d).symm z i)
    have hσ_mem : ∀ z ∈ K_C, σ z ∈ Metric.ball q δ ∩ Set.univ.pi X := by
      rintro z ⟨w, hw, rfl⟩
      refine ⟨(dist_pi_lt_iff hδ).2 fun i ↦ ?_, fun i _ ↦ by
        simpa [σ] using (hcl_c i (pick i (k i)) (hw i (mem_univ i))).2⟩
      have h1 : dist (ψ_inv_c i (pick i (k i)) (w i)) (pick i (k i)).1 < δ / 4 :=
        Metric.mem_ball.1 (hcl_c i (pick i (k i)) (hw i (mem_univ i))).1
      have h2 : dist (pick i (k i)).1 (q i) < δ / 4 :=
        (dist_comm _ _).trans_lt (Metric.mem_ball.1
          (hWX_c i (pick i (k i)) ⟨(hne_i i).some_mem.1, hSX i (hne_i i).some_mem.2⟩))
      simpa [σ] using (dist_triangle _ (pick i (k i)).1 (q i)).trans_lt (by linarith)
    have hU2_open : IsOpen U2_C := (toTangentProd d).toHomeomorph.isOpenMap _
      (isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball)
    have hσ_cont : ContinuousOn σ U2_C := continuousOn_pi.mpr fun i ↦
      (hψ_inv_c i (pick i (k i))).continuousOn.comp
        ((continuous_apply i).comp (toTangentProd d).symm.continuous).continuousOn
        (by rintro z ⟨w, hw, rfl⟩; simpa using hw i (mem_univ i))
    let U_good : Set (TangentProd d) := U2_C ∩ σ ⁻¹' Set.univ.pi W_p
    have hU_good_open : IsOpen U_good :=
      hσ_cont.isOpen_inter_preimage hU2_open (isOpen_set_pi finite_univ fun i _ ↦ (hchart_p i).1)
    have hK_C_sub : K_C ⊆ U_good := by
      rintro z ⟨w, hw, rfl⟩
      exact ⟨⟨w, fun i hi ↦ Metric.closedBall_subset_ball (by linarith [hR_c i (pick i (k i))])
        (hw i hi), rfl⟩, hball_p (hσ_mem _ ⟨w, hw, rfl⟩).1⟩
    have hC_sub_K : C_box ⊆ K_C :=
      image_mono fun w hw i hi ↦ Metric.ball_subset_closedBall (hw i hi)
    let Φ : TangentProd d → TangentProd d := fun z ↦ toTangentProd d (fun i ↦ ψ_p i (σ z i))
    have hσ_c2 : ContDiffOn ℝ 2 σ U_good := contDiffOn_pi.mpr fun i ↦ by
      have hproj : ContDiff ℝ 2 (fun z : TangentProd d ↦ (toTangentProd d).symm z i) :=
        ((ContinuousLinearMap.proj i).comp (toTangentProd d).symm.toContinuousLinearMap).contDiff
      refine (hψ_inv_c i (pick i (k i))).comp hproj.contDiffOn ?_
      rintro z ⟨⟨w, hw, rfl⟩, _⟩
      dsimp only; rw [ContinuousLinearEquiv.symm_apply_apply]; exact hw i (mem_univ i)
    have hΨp_c2 : ContDiffOn ℝ 2
        (fun x : Fin m → EuclideanSpace ℝ (Fin N) ↦ toTangentProd d (fun i ↦ ψ_p i (x i)))
        (Set.univ.pi W_p) := (toTangentProd d).contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i ↦ (hchart_p i).2.1.comp
        (contDiff_pi.1 contDiff_id i).contDiffOn fun x hx ↦ hx i (mem_univ i))
    have hΦ_c2 : ContDiffOn ℝ 2 Φ U_good := hΨp_c2.comp hσ_c2 fun _ hz ↦ hz.2
    have hK_comp : IsCompact K_C :=
      (isCompact_univ_pi fun i ↦ isCompact_closedBall _ _).image (toTangentProd d).continuous
    obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ :=
      exists_bound_fderiv_of_contDiffOn_two hU_good_open hK_comp hK_C_sub hΦ_c2
    have hC_open : IsOpen C_box := (toTangentProd d).toHomeomorph.isOpenMap _
      (isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball)
    have hC_conv : Convex ℝ C_box :=
      (convex_pi fun _ _ ↦ convex_ball _ _).linear_image (toTangentProd d).toLinearMap
    let c_p : TangentProd d → ℝ := fun z ↦ c (fun i ↦ ψ_inv_p i ((toTangentProd d).symm z i))
    have hcomp_conc := isLambdaConcaveOn_comp_contDiffOn_two hC_conv hC_open (convex_ball _ _)
      (hΦ_c2.mono (hC_sub_K.trans hK_C_sub))
      (fun z hz ↦ hΨ_p (σ z) (hσ_mem z (hC_sub_K hz)))
      (fun z hz ↦ hM₁ z (hC_sub_K hz)) (fun z hz ↦ hM₂ z (hC_sub_K hz))
      hconc_p hL_p hlip_p
    refine ⟨_, hcomp_conc.congr fun z hz ↦ ?_⟩
    have hmem := hσ_mem z (hC_sub_K hz)
    have hleft_i : ∀ i : Fin m, ψ_inv_p i (ψ_p i (σ z i)) = σ z i := fun i ↦
      (hchart_p i).2.2 ⟨hball_p hmem.1 i (mem_univ i), hmem.2 i (mem_univ i)⟩
    dsimp only [Function.comp_apply, c_p, Φ]
    simp_rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congr_arg c (funext hleft_i)
  choose lam_k hconc_k_proof using hconc_k
  have hne_k : (Finset.univ : Finset (Fin m → Fin J)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hJ⟩, Finset.mem_univ _⟩
  exact ⟨max 0 (Finset.univ.sup' hne_k lam_k), J, W, R, ψ, ψ_inv,
    fun i j ↦ Lψ_c i (pick i j), fun i j ↦ Lψ_inv_c i (pick i j),
    le_max_left 0 _, hJ, fun i j ↦ hW_c i (pick i j), hpick_cov,
    fun i j ↦ ⟨(pick i j).1, hz_c i (pick i j), (pick i j).2⟩,
    fun i j ↦ hR_c i (pick i j), fun i j ↦ hψ_c i (pick i j), fun i j ↦ hψ_inv_c i (pick i j),
    fun i j ↦ hmt_c i (pick i j), fun i j ↦ hmf_c i (pick i j),
    fun i j ↦ (hcl_c i (pick i j)).mono_right inter_subset_right,
    fun i j ↦ hleft_c i (pick i j), fun i j ↦ hright_c i (pick i j),
    fun i j ↦ hlip_c i (pick i j), fun i j ↦ hlip_inv_c i (pick i j),
    fun k ↦ (hconc_k_proof k).mono
      ((Finset.le_sup' lam_k (Finset.mem_univ k)).trans (le_max_right 0 _))⟩

private lemma isLambdaConcaveOn_cConjugateExt_comp {m N : ℕ} {d : Fin m → ℕ}
    {X K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hK_comp : ∀ l, IsCompact (K l)) (hKX : ∀ l, K l ⊆ X l) (hK_ne : ∀ l, (K l).Nonempty)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc_cont : ContinuousOn c (Set.univ.pi X))
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cont : ∀ l, ContinuousOn (φ l) (K l))
    {J : ℕ} {W : Fin m → Fin J → Set (EuclideanSpace ℝ (Fin N))} {R : Fin m → Fin J → ℝ}
    {ψ : ∀ l : Fin m, Fin J → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d l))}
    {ψ_inv : ∀ l : Fin m, Fin J → EuclideanSpace ℝ (Fin (d l)) → EuclideanSpace ℝ (Fin N)}
    {lam : ℝ} (i : Fin m) (j₀ : Fin J)
    (hcov_ne : ∀ l, l ≠ i → K l ⊆ ⋃ r : Fin J, W l r)
    (hmaps_to : ∀ l r, MapsTo (ψ l r) (W l r ∩ X l) (Metric.ball 0 (R l r)))
    (hmaps_from : ∀ l r, MapsTo (ψ_inv l r) (Metric.ball 0 (R l r)) (W l r ∩ X l))
    (hleft : ∀ l r, LeftInvOn (ψ_inv l r) (ψ l r) (W l r ∩ X l))
    (hconc_c : ∀ k : Fin m → Fin J, k i = j₀ →
      IsLambdaConcaveOn lam
        (toTangentProd d '' Set.univ.pi (fun l ↦ Metric.ball 0 (R l (k l))))
        (fun z : TangentProd d ↦ c (fun l ↦ ψ_inv l (k l) ((toTangentProd d).symm z l)))) :
    IsLambdaConcaveOn lam (Metric.ball 0 (R i j₀)) (cConjugateExt c K φ i ∘ ψ_inv i j₀) := by
  classical
  let ι := {p : (Fin m → Fin J) × (∀ l : Fin m, EuclideanSpace ℝ (Fin (d l))) //
    p.1 i = j₀ ∧ ∀ l, l ≠ i → p.2 l ∈ ψ l (p.1 l) '' (W l (p.1 l) ∩ K l)}
  have hι_ne : Nonempty ι := by
    have hex : ∀ l : Fin m, ∃ (r : Fin J) (v : EuclideanSpace ℝ (Fin (d l))),
        (l = i → r = j₀) ∧ (l ≠ i → v ∈ ψ l r '' (W l r ∩ K l)) := fun l ↦ by
      by_cases hli : l = i
      · exact ⟨j₀, 0, fun _ ↦ rfl, fun h ↦ absurd hli h⟩
      · obtain ⟨x_l, hx_l⟩ := hK_ne l
        obtain ⟨r, hr⟩ := mem_iUnion.1 (hcov_ne l hli hx_l)
        exact ⟨r, ψ l r x_l, fun h ↦ absurd h hli, fun _ ↦ ⟨x_l, ⟨hr, hx_l⟩, rfl⟩⟩
    choose r_fn v_fn hr_eq hv_mem using hex
    exact ⟨⟨(r_fn, v_fn), hr_eq i rfl, fun l hli ↦ hv_mem l hli⟩⟩
  let g (p : ι) (u : EuclideanSpace ℝ (Fin (d i))) : ℝ :=
    c (fun l ↦ ψ_inv l (p.1.1 l) (if h : l = i then h ▸ u else p.1.2 l)) -
      ∑ l ∈ Finset.univ.erase i, φ l (ψ_inv l (p.1.1 l) (p.1.2 l))
  have hp_mem : ∀ (p : ι) {l : Fin m}, l ≠ i →
      ψ_inv l (p.1.1 l) (p.1.2 l) ∈ K l ∧ p.1.2 l ∈ Metric.ball 0 (R l (p.1.1 l)) := by
    intro p l hli; obtain ⟨y_l, ⟨hyW, hyK⟩, hy_eq⟩ := p.2.2 l hli
    exact ⟨by rw [← hy_eq, hleft l (p.1.1 l) ⟨hyW, hKX l hyK⟩]; exact hyK,
      by rw [← hy_eq]; exact hmaps_to l (p.1.1 l) ⟨hyW, hKX l hyK⟩⟩
  have h_to_set : ∀ u (p : ι), g p u ∈ {v : ℝ | ∃ y : Fin m → EuclideanSpace ℝ (Fin N),
      (∀ l, l ≠ i → y l ∈ K l) ∧ y i = ψ_inv i j₀ u ∧
      v = c y - ∑ l ∈ Finset.univ.erase i, φ l (y l)} := fun u p ↦
    ⟨fun l ↦ ψ_inv l (p.1.1 l) (if h : l = i then h ▸ u else p.1.2 l),
      fun l hli ↦ by simpa [hli] using (hp_mem p hli).1, by simp [p.2.1], by
        dsimp [g]; congr 1
        exact Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.mem_erase.1 hl).1]⟩
  have hg_eq : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i j₀),
      (cConjugateExt c K φ i ∘ ψ_inv i j₀) u = ⨅ p : ι, g p u := fun u hu ↦ by
    have hbdd_set := cConjugateExt_bddBelow_on hK_comp (fun j _ ↦ hKX j) hK_ne hc_cont hφ_cont
      (hmaps_from i j₀ hu).2
    have hbdd_g : BddBelow (range fun p : ι ↦ g p u) :=
      hbdd_set.mono (by rintro _ ⟨p, rfl⟩; exact h_to_set u p)
    refine le_antisymm (le_ciInf fun p ↦ ?_) (le_csInf ?_ ?_)
    · rw [Function.comp_apply, cConjugateExt_def]; exact csInf_le hbdd_set (h_to_set u p)
    · exact ⟨g (Classical.arbitrary ι) u, h_to_set u (Classical.arbitrary ι)⟩
    · rintro v ⟨y, hyK, hyi, rfl⟩
      have hchoice : ∀ l : Fin m, ∃ (r : Fin J) (w : EuclideanSpace ℝ (Fin (d l))),
          (l = i → r = j₀) ∧ (l ≠ i → y l ∈ W l r ∧ w = ψ l r (y l)) := fun l ↦ by
        by_cases hli : l = i
        · exact ⟨j₀, 0, fun _ ↦ rfl, fun h ↦ absurd hli h⟩
        · obtain ⟨r, hr⟩ := mem_iUnion.1 (hcov_ne l hli (hyK l hli))
          exact ⟨r, ψ l r (y l), fun h ↦ absurd h hli, fun _ ↦ ⟨hr, rfl⟩⟩
      choose k_y w_y hk_eq hw_prop using hchoice
      let p : ι := ⟨(k_y, w_y), hk_eq i rfl, fun l hli ↦ by
        obtain ⟨hyW, hweq⟩ := hw_prop l hli; exact ⟨y l, ⟨hyW, hyK l hli⟩, hweq.symm⟩⟩
      have h_eq_l : ∀ l : Fin m,
          ψ_inv l (k_y l) (if h : l = i then h ▸ u else w_y l) = y l := fun l ↦ by
        by_cases hli : l = i
        · subst hli; simp [hk_eq l rfl, hyi]
        · obtain ⟨hyW, hweq⟩ := hw_prop l hli
          simp only [hli, ↓reduceDIte, hweq]
          exact hleft l (k_y l) ⟨hyW, hKX l (hyK l hli)⟩
      have hgp : g p u = c y - ∑ l ∈ Finset.univ.erase i, φ l (y l) := by
        dsimp [g]; rw [show (fun l ↦ ψ_inv l (k_y l) (if h : l = i then h ▸ u else w_y l)) = y
          from funext h_eq_l]
        exact congr_arg _ (Finset.sum_congr rfl fun l hl ↦ by
          have h2 := h_eq_l l; simp only [(Finset.mem_erase.1 hl).1, ↓reduceDIte] at h2; rw [h2])
      rw [← hgp]; exact ciInf_le hbdd_g p
  have hg_conc : ∀ p : ι, IsLambdaConcaveOn lam (Metric.ball 0 (R i j₀)) (g p) := fun p ↦ by
    let w₀ : ∀ l : Fin m, EuclideanSpace ℝ (Fin (d l)) := fun l ↦ if l = i then 0 else p.1.2 l
    let z₀ : TangentProd d := toTangentProd d w₀
    let c₀ : ℝ := ∑ l ∈ Finset.univ.erase i, φ l (ψ_inv l (p.1.1 l) (p.1.2 l))
    have heq_inj : ∀ u, z₀ + tangentBlockInj d i u =
        toTangentProd d (fun l ↦ if h : l = i then h ▸ u else p.1.2 l) := fun u ↦ by
      apply (toTangentProd d).symm.injective
      ext l k
      simp only [map_add, z₀, toTangentProd_symm_apply]
      by_cases hli : l = i
      · subst hli; simp [w₀, tangentBlockProj_tangentBlockInj_self]
      · simp [w₀, hli, tangentBlockProj_tangentBlockInj_of_ne d hli]
    have hMaps_p : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i j₀),
        z₀ + tangentBlockInj d i u ∈
          toTangentProd d '' Set.univ.pi (fun l ↦ Metric.ball 0 (R l (p.1.1 l))) := fun u hu ↦ by
      refine ⟨_, fun l _ ↦ ?_, (heq_inj u).symm⟩
      by_cases hli : l = i
      · subst hli; simpa [p.2.1] using hu
      · simp only [hli, ↓reduceDIte]; exact (hp_mem p hli).2
    refine (isLambdaConcaveOn_comp_affineIsometry (hconc_c p.1.1 p.2.1) (convex_ball 0 (R i j₀))
      z₀ (tangentBlockInj d i) (norm_tangentBlockInj d i) hMaps_p c₀).congr fun u _ ↦ ?_
    simp only [g, c₀, heq_inj u, ContinuousLinearEquiv.symm_apply_apply]
  have hg_bdd : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i j₀),
      BddBelow (range fun p : ι ↦ g p u) := fun u hu ↦
    (cConjugateExt_bddBelow_on hK_comp (fun j _ ↦ hKX j) hK_ne hc_cont hφ_cont
      (hmaps_from i j₀ hu).2).mono (by rintro _ ⟨p, rfl⟩; exact h_to_set u p)
  have : Nonempty ι := hι_ne
  exact (IsLambdaConcaveOn.iInf hg_conc hg_bdd).congr fun u hu ↦ (hg_eq u hu).symm

/-- **Lemma 3.5** (`\label{potentials_semiconcavity}`): given $C^2$ submanifolds `X_i ⊆ ℝ^N`,
compact nonempty subsets `K_i ⊆ X_i`, a locally semiconcave cost `c` continuous on `∏_i X_i`,
and continuous $c$-conjugate Kantorovich potentials `φ_i` on `K_i`, there exist a uniform
semiconcavity parameter `lam ≥ 0`, `J > 0`, and finite open covers `(W i j)_{j < J}` of `K_i`
with bi-Lipschitz $C^2$ local charts `(ψ i j, ψ_inv i j)` onto `Metric.ball 0 (R i j)` such that:
(i) `c ∘ (ψ^k)⁻¹` is `lam`-concave on every product chart box `∏_i B(0, R_i^{k_i})`;
(ii) `(cConjugateExt c K φ i) ∘ (ψ_i^j)⁻¹` is `lam`-concave on every `B(0, R_i^j)`;
(iii) every `cConjugateExt c K φ i` is locally semiconcave on `X_i`;
(iv) `cConjugateExt c K φ i` agrees with `φ i` on `K i` and is globally $c$-conjugate. -/
theorem potentials_semiconcavity {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))} (hX : ∀ i, IsC2Submanifold (d i) (X i))
    {K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hK_comp : ∀ i, IsCompact (K i)) (hKX : ∀ i, K i ⊆ X i) (hK_ne : ∀ i, (K i).Nonempty)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc_cont : ContinuousOn c (Set.univ.pi X)) (hc_semi : IsLocallySemiconcaveOnProduct d X c)
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (φ i) (K i)) (hconj : IsCConjugate c K φ) :
    ∃ (lam : ℝ) (J : ℕ)
      (W : Fin m → Fin J → Set (EuclideanSpace ℝ (Fin N))) (R : Fin m → Fin J → ℝ)
      (ψ : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
      (ψ_inv : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N))
      (Lψ Lψ_inv : Fin m → Fin J → ℝ≥0),
      0 ≤ lam ∧ 0 < J ∧ (∀ i j, IsOpen (W i j)) ∧ (∀ i, K i ⊆ ⋃ j : Fin J, W i j) ∧
      (∀ i j, (W i j ∩ K i).Nonempty) ∧ (∀ i j, 0 < R i j) ∧
      (∀ i j, ContDiffOn ℝ 2 (ψ i j) (W i j)) ∧
      (∀ i j, ContDiffOn ℝ 2 (ψ_inv i j) (Metric.ball 0 (2 * R i j))) ∧
      (∀ i j, MapsTo (ψ i j) (W i j ∩ X i) (Metric.ball 0 (R i j))) ∧
      (∀ i j, MapsTo (ψ_inv i j) (Metric.ball 0 (R i j)) (W i j ∩ X i)) ∧
      (∀ i j, MapsTo (ψ_inv i j) (Metric.closedBall 0 (R i j)) (X i)) ∧
      (∀ i j, LeftInvOn (ψ_inv i j) (ψ i j) (W i j ∩ X i)) ∧
      (∀ i j, RightInvOn (ψ_inv i j) (ψ i j) (Metric.ball 0 (R i j))) ∧
      (∀ i j, LipschitzOnWith (Lψ i j) (ψ i j) (W i j ∩ X i)) ∧
      (∀ i j, LipschitzOnWith (Lψ_inv i j) (ψ_inv i j) (Metric.closedBall 0 (R i j))) ∧
      (∀ k : Fin m → Fin J, IsLambdaConcaveOn lam
        (toTangentProd d '' Set.univ.pi (fun i ↦ Metric.ball 0 (R i (k i))))
        (fun z : TangentProd d ↦ c (fun i ↦ ψ_inv i (k i) ((toTangentProd d).symm z i)))) ∧
      (∀ i : Fin m, ∀ j : Fin J,
        IsLambdaConcaveOn lam (Metric.ball 0 (R i j)) (cConjugateExt c K φ i ∘ ψ_inv i j)) ∧
      (∀ i : Fin m, IsLocallySemiconcaveOnSubmanifold (d i) (X i) (cConjugateExt c K φ i)) ∧
      (∀ i : Fin m, EqOn (cConjugateExt c K φ i) (φ i) (K i)) ∧
      IsGlobalCConjugate c K (cConjugateExt c K φ) := by
  obtain ⟨lam, J, W, R, ψ, ψ_inv, Lψ, Lψ_inv, hlam, hJ, hW_open, hcov, hWne, hR_pos,
    hψ_c2, hψ_inv_c2, hmaps_to, hmaps_from, hmaps_cl, hleft, hright, hlip, hlip_inv, hconc⟩ :=
    exists_semiconcave_cover hX hK_comp hKX hK_ne hc_semi
  have hpot : ∀ (i : Fin m) (j : Fin J),
      IsLambdaConcaveOn lam (Metric.ball 0 (R i j)) (cConjugateExt c K φ i ∘ ψ_inv i j) :=
    fun i j ↦ isLambdaConcaveOn_cConjugateExt_comp hK_comp hKX hK_ne hc_cont hφ_cont i j
      (fun l _ ↦ hcov l) hmaps_to hmaps_from hleft fun k _ ↦ hconc k
  have hloc_semi : ∀ i : Fin m,
      IsLocallySemiconcaveOnSubmanifold (d i) (X i) (cConjugateExt c K φ i) := by
    intro i x hx
    let S_x : Fin m → Set (EuclideanSpace ℝ (Fin N)) := fun l ↦ if l = i then {x} else K l
    have hS_comp : ∀ l, IsCompact (S_x l) := fun l ↦ by
      by_cases hli : l = i <;> simp only [S_x, hli, ↓reduceIte]
      exacts [isCompact_singleton, hK_comp l]
    have hSX : ∀ l, S_x l ⊆ X l := fun l ↦ by
      by_cases hli : l = i
      · subst hli; simp only [S_x, ↓reduceIte]; exact singleton_subset_iff.2 hx
      · simp only [S_x, hli, ↓reduceIte]; exact hKX l
    have hS_ne : ∀ l, (S_x l).Nonempty := fun l ↦ by
      by_cases hli : l = i <;> simp only [S_x, hli, ↓reduceIte]
      exacts [singleton_nonempty x, hK_ne l]
    obtain ⟨lam_x, J_x, W_x, R_x, ψ_x, ψ_inv_x, _, _, _, _, hW_x_open, hcov_x, _, hR_x_pos,
      hψ_x_c2, hψ_inv_x_c2, hmaps_x_to, hmaps_x_from, _, hleft_x, hright_x, _, _, hconc_x⟩ :=
      exists_semiconcave_cover hX hS_comp hSX hS_ne hc_semi
    have hxS : x ∈ S_x i := by simp [S_x]
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 (hcov_x i hxS)
    have hcov_ne : ∀ l, l ≠ i → K l ⊆ ⋃ r : Fin J_x, W_x l r := fun l hli ↦ by
      rw [← show S_x l = K l by simp [S_x, hli]]; exact hcov_x l
    have hpot_x := isLambdaConcaveOn_cConjugateExt_comp hK_comp hKX hK_ne hc_cont hφ_cont i j₀
      hcov_ne hmaps_x_to hmaps_x_from hleft_x fun k _ ↦ hconc_x k
    exact ⟨W_x i j₀, Metric.ball 0 (R_x i j₀), ψ_x i j₀, ψ_inv_x i j₀, lam_x,
      hW_x_open i j₀, hj₀, Metric.isOpen_ball, convex_ball 0 (R_x i j₀),
      hψ_x_c2 i j₀, (hψ_inv_x_c2 i j₀).mono (Metric.ball_subset_ball (by linarith [hR_x_pos i j₀])),
      hmaps_x_to i j₀, hmaps_x_from i j₀, hleft_x i j₀, hright_x i j₀, hpot_x⟩
  exact ⟨lam, J, W, R, ψ, ψ_inv, Lψ, Lψ_inv, hlam, hJ, hW_open, hcov, hWne, hR_pos,
    hψ_c2, hψ_inv_c2, hmaps_to, hmaps_from, hmaps_cl, hleft, hright, hlip, hlip_inv,
    hconc, hpot, hloc_semi, fun i ↦ cConjugateExt_eqOn_of_isCConjugate hconj i,
    cConjugateExt_isGlobalCConjugate hconj⟩

/-- Specialization of `potentials_semiconcavity` when `φ` is already globally $c$-conjugate
(`IsGlobalCConjugate c K φ`), yielding semiconcavity directly for `φ` itself. -/
theorem potentials_semiconcavity_of_global {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))} (hX : ∀ i, IsC2Submanifold (d i) (X i))
    {K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hK_comp : ∀ i, IsCompact (K i)) (hKX : ∀ i, K i ⊆ X i) (hK_ne : ∀ i, (K i).Nonempty)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc_cont : ContinuousOn c (Set.univ.pi X)) (hc_semi : IsLocallySemiconcaveOnProduct d X c)
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (φ i) (K i)) (hglob : IsGlobalCConjugate c K φ) :
    ∃ (lam : ℝ) (J : ℕ)
      (W : Fin m → Fin J → Set (EuclideanSpace ℝ (Fin N))) (R : Fin m → Fin J → ℝ)
      (ψ : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
      (ψ_inv : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N))
      (Lψ Lψ_inv : Fin m → Fin J → ℝ≥0),
      0 ≤ lam ∧ 0 < J ∧ (∀ i j, IsOpen (W i j)) ∧ (∀ i, K i ⊆ ⋃ j : Fin J, W i j) ∧
      (∀ i j, (W i j ∩ K i).Nonempty) ∧ (∀ i j, 0 < R i j) ∧
      (∀ i j, ContDiffOn ℝ 2 (ψ i j) (W i j)) ∧
      (∀ i j, ContDiffOn ℝ 2 (ψ_inv i j) (Metric.ball 0 (2 * R i j))) ∧
      (∀ i j, MapsTo (ψ i j) (W i j ∩ X i) (Metric.ball 0 (R i j))) ∧
      (∀ i j, MapsTo (ψ_inv i j) (Metric.ball 0 (R i j)) (W i j ∩ X i)) ∧
      (∀ i j, MapsTo (ψ_inv i j) (Metric.closedBall 0 (R i j)) (X i)) ∧
      (∀ i j, LeftInvOn (ψ_inv i j) (ψ i j) (W i j ∩ X i)) ∧
      (∀ i j, RightInvOn (ψ_inv i j) (ψ i j) (Metric.ball 0 (R i j))) ∧
      (∀ i j, LipschitzOnWith (Lψ i j) (ψ i j) (W i j ∩ X i)) ∧
      (∀ i j, LipschitzOnWith (Lψ_inv i j) (ψ_inv i j) (Metric.closedBall 0 (R i j))) ∧
      (∀ k : Fin m → Fin J, IsLambdaConcaveOn lam
        (toTangentProd d '' Set.univ.pi (fun i ↦ Metric.ball 0 (R i (k i))))
        (fun z : TangentProd d ↦ c (fun i ↦ ψ_inv i (k i) ((toTangentProd d).symm z i)))) ∧
      (∀ i : Fin m, ∀ j : Fin J, IsLambdaConcaveOn lam (Metric.ball 0 (R i j)) (φ i ∘ ψ_inv i j)) ∧
      (∀ i : Fin m, IsLocallySemiconcaveOnSubmanifold (d i) (X i) (φ i)) := by
  obtain ⟨lam, J, W, R, ψ, ψ_inv, Lψ, Lψ_inv, hlam, hJ, hW_open, hcov, hWne, hR_pos,
    hψ_c2, hψ_inv_c2, hmaps_to, hmaps_from, hmaps_cl, hleft, hright, hlip, hlip_inv,
    hconc, hpot, hloc_semi, _, _⟩ :=
    potentials_semiconcavity hX hK_comp hKX hK_ne hc_cont hc_semi hφ_cont hglob.isCConjugate
  have heq : ∀ i, cConjugateExt c K φ i = φ i :=
    fun i ↦ cConjugateExt_eq_of_isGlobalCConjugate hglob i
  exact ⟨lam, J, W, R, ψ, ψ_inv, Lψ, Lψ_inv, hlam, hJ, hW_open, hcov, hWne, hR_pos,
    hψ_c2, hψ_inv_c2, hmaps_to, hmaps_from, hmaps_cl, hleft, hright, hlip, hlip_inv, hconc,
    fun i j ↦ by simpa only [heq i] using hpot i j,
    fun i ↦ by simpa only [heq i] using hloc_semi i⟩

end PotentialsSemiconcavity

end Papers.arxiv_2307_03023
