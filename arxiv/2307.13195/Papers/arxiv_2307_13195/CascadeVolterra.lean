module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import Papers.arxiv_2307_13195.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cascade Connection Volterra Kernel and Operator Continuity

This module formalizes Section 5 and the scalar cascade kernel
representation (eqs. (36)–(38)) of `arXiv:2307.13195v1`, establishing existence, uniqueness,
joint continuity, resolvent representation, and uniform bounds for the target-system cascade
kernel $\kappa(x, \xi)$ and cascade integral operator $\boldsymbol{C}(x, \xi) \in \mathcal{L}(E)$.

## Main declarations

* `exists_cascadeKernel_and_resolvent`: Lemma 1, proving that for
  any real Banach space $E$, continuous scalar kernel $\tilde{k}$ on $\mathcal{T}$, and
  continuous coupling profile $W$ on $[0, 1]$, the backward Volterra equation of the second kind
  $\kappa(x, \xi) = \tilde{k}(x, \xi) W(x) + \int_\xi^x \tilde{k}(s, \xi) \kappa(x, s)\,ds$
  admits a unique continuous solution $\kappa \in C(\mathcal{T}, E)$, represented via the
  continuous scalar resolvent kernel $\tilde{k}^\infty \in C(\mathcal{T}, \mathbb{R})$ as
  $\kappa(x, \xi) = \tilde{k}(x, \xi) W(x) + \int_\xi^x \tilde{k}^\infty(s, \xi) \tilde{k}(x, s)
  W(x)\,ds$.
* `exists_cascadeKernel_and_cascadeOp`: Proposition 2, constructing
  jointly continuous and uniformly bounded $\kappa \in C(\mathcal{T}, E)$ and
  $\boldsymbol{C} \in C(\mathcal{T}, \mathcal{L}(E))$ satisfying eqs. (61)–(62).
* `scalarCascadeKernel`, `scalarCascadeKernel_def`, `scalarCascadeKernel_apply`,
  `integral_scalarCascadeKernel_eq`: the scalar
  cascade kernel $c(x, \xi, y, \eta) = W(x, y) k(x, \xi, \eta) + \int_\xi^x \kappa(x, s, y)
  k(s, \xi, \eta)\,ds$ and its Fubini interchange identity on $E = L^2([0, 1]; \mathbb{R})$.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 3 (eqs. (36)–(38), lines 437–451): `scalarCascadeKernel`,
    `integral_scalarCascadeKernel_eq`.
  - Section 5 (`\label{sec-cascade-kernel}`, eqs. (61)–(83), Lemma 1 `\label{volterra_solution}`,
    Proposition 2 `\label{C0_kappa_C}`, lines 592–705): `exists_cascadeKernel_and_resolvent`,
    `exists_cascadeKernel_and_cascadeOp`.

## Formalization Notes

* Eq. (38) (lines 448–450) writes $\tilde{k}(x, \xi)$ inside the integral instead of
  $\tilde{k}(s, \xi)$, and eqs. (64)–(65) (lines 625, 645) write $W[x]\tilde{k}(x, s)$ for
  $W[x]\tilde{k}(x, \xi)$; `exists_cascadeKernel_and_resolvent` formalizes the exact Volterra
  equation (61) (`\eqref{Volterra_kappa}`). See `README.md#formalization-notes`.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2307_13195

/-! ### 1. Continuous Retractions, Parametric Integrals, and Rank-One Operators -/

section Helpers

private def projTriDomain (p : ℝ × ℝ) : ℝ × ℝ :=
  let x' := max 0 (min 1 p.1)
  (x', max 0 (min x' p.2))

private lemma continuous_projTriDomain : Continuous projTriDomain := by
  change Continuous (fun p : ℝ × ℝ ↦ (max 0 (min 1 p.1), max 0 (min (max 0 (min 1 p.1)) p.2)))
  fun_prop

private lemma projTriDomain_mem (p : ℝ × ℝ) : projTriDomain p ∈ triDomain :=
  ⟨le_max_left 0 _, max_le (le_max_left 0 _) (min_le_left _ p.2),
    max_le zero_le_one (min_le_left 1 p.1)⟩

private lemma projTriDomain_of_mem {p : ℝ × ℝ} (hp : p ∈ triDomain) : projTriDomain p = p := by
  rcases hp with ⟨h0, hξx, hx1⟩
  have hx' : max 0 (min 1 p.1) = p.1 := by
    rw [min_eq_right hx1, max_eq_right (h0.trans hξx)]
  simp [projTriDomain, hx', min_eq_right hξx, max_eq_right h0]

private lemma exists_extension_triDomain {F : Type*} [TopologicalSpace F] {f : ℝ × ℝ → F}
    (hf : ContinuousOn f triDomain) :
    ∃ g : ℝ × ℝ → F, Continuous g ∧ ∀ p ∈ triDomain, g p = f p :=
  ⟨f ∘ projTriDomain, hf.comp_continuous continuous_projTriDomain projTriDomain_mem,
    fun p hp ↦ by simp [projTriDomain_of_mem hp]⟩

private lemma exists_extension_unitIcc {F : Type*} [TopologicalSpace F] {f : ℝ → F}
    (hf : ContinuousOn f unitIcc) :
    ∃ g : ℝ → F, Continuous g ∧ ∀ x ∈ unitIcc, g x = f x := by
  let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
  refine ⟨fun x ↦ f (proj x),
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (proj x).2, ?_⟩
  intro x hx
  simp [proj, Set.projIcc_of_mem zero_le_one hx]

private lemma continuous_parametric_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → ℝ → ℝ → F)
    (hg : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s in p.2..p.1, g p.1 p.2 s) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, g p.1 p.2 s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, g p.1 p.2 s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg continuous_snd
  have heq : (fun p : ℝ × ℝ ↦ ∫ s in p.2..p.1, g p.1 p.2 s) =
      fun p : ℝ × ℝ ↦ (∫ s in (0 : ℝ)..p.1, g p.1 p.2 s) -
        (∫ s in (0 : ℝ)..p.2, g p.1 p.2 s) := by
    ext p
    have hint1 : IntervalIntegrable (g p.1 p.2) volume 0 p.2 :=
      (hg.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (g p.1 p.2) volume p.2 p.1 :=
      (hg.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]
  exact heq ▸ h1.sub h2

private lemma intervalIntegral_triangular_swap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s t : ℝ} (hst : s ≤ t) (g : ℝ → ℝ → F)
    (hg : ContinuousOn g.uncurry (Icc s t ×ˢ Icc s t)) :
    ∫ τ in s..t, ∫ σ in τ..t, g σ τ = ∫ σ in s..t, ∫ τ in s..σ, g σ τ := by
  classical
  let H : ℝ → ℝ → F := fun τ σ ↦ if τ ≤ σ then g σ τ else 0
  have hH_meas : AEStronglyMeasurable H.uncurry (volume.restrict (uIoc s t ×ˢ uIoc s t)) := by
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      (isClosed_le continuous_fst continuous_snd).measurableSet
    have hg_swap : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2 p.1) (Icc s t ×ˢ Icc s t) :=
      hg.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ g p.2 p.1) (uIoc s t ×ˢ uIoc s t) volume :=
      (hg_swap.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (uIoc_of_le hst ▸ Ioc_subset_Icc_self)
          (uIoc_of_le hst ▸ Ioc_subset_Icc_self))
    have h_eq : H.uncurry = Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p ↦ g p.2 p.1) := by
      ext ⟨τ, σ⟩; simp [H, Set.indicator_apply]
    exact h_eq ▸ hint_on.aestronglyMeasurable.indicator hmeas_set
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hH_int : IntegrableOn H.uncurry (uIoc s t ×ˢ uIoc s t) volume := by
    have hfin : volume (uIoc s t ×ˢ uIoc s t) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas ?_
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
      fun ⟨τ, σ⟩ hmem ↦ ?_
    rw [uIoc_of_le hst] at hmem
    dsimp [H, Function.uncurry]
    split_ifs
    · exact (hB (σ, τ) ⟨Ioc_subset_Icc_self hmem.2, Ioc_subset_Icc_self hmem.1⟩).trans
        (le_max_left _ _)
    · simp
  have hswap := intervalIntegral_intervalIntegral_swap (F := H) (a := s) (b := t) (c := s) (d := t)
    hH_int
  have hL : (∫ τ in s..t, ∫ σ in s..t, H τ σ) = ∫ τ in s..t, ∫ σ in τ..t, g σ τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
    rw [uIoc_of_le hst] at hτ
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hτ.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hτ.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {σ : ℝ | ¬ σ ≠ τ} = 0 by simp)] with σ hσne hσ
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : τ ≤ σ
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hσne), hσ.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  have hR : (∫ σ in s..t, ∫ τ in s..t, H τ σ) = ∫ σ in s..t, ∫ τ in s..σ, g σ τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun σ hσ ↦ ?_)
    rw [uIoc_of_le hst] at hσ
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hσ.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hσ.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : τ ≤ σ <;> simp [hle, hτ.1]
  rw [← hL, ← hR, hswap]

private noncomputable def rankOneCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟪u, a⟫_ℝ • v
      map_add' := fun a b ↦ by rw [inner_add_right, add_smul]
      map_smul' := fun r a ↦ by simp [inner_smul_right, smul_smul] }
    (‖u‖ * ‖v‖)
    fun a ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_smul, Real.norm_eq_abs, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u a) (norm_nonneg v)

@[simp]
private lemma rankOneCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v a : E) : rankOneCLM u v a = ⟪u, a⟫_ℝ • v := rfl

private lemma norm_rankOneCLM_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖rankOneCLM u v‖ ≤ ‖u‖ * ‖v‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg u) (norm_nonneg v)) _

private lemma continuous_rankOneCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (fun q : E × E ↦ rankOneCLM q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, v₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := min 1 (ε / (2 * (‖u₀‖ + ‖v₀‖ + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hq
  dsimp only at hq
  rcases hq with ⟨hqu, hqv⟩
  have hq2_le : ‖q.2‖ ≤ ‖v₀‖ + 1 := by
    have hqv1 : ‖q.2 - v₀‖ ≤ 1 := hqv.le.trans (min_le_left _ _)
    calc ‖q.2‖ = ‖(q.2 - v₀) + v₀‖ := by simp
      _ ≤ ‖q.2 - v₀‖ + ‖v₀‖ := norm_add_le _ _
      _ ≤ ‖v₀‖ + 1 := by linarith
  have hop : ‖rankOneCLM q.1 q.2 - rankOneCLM u₀ v₀‖ ≤
      ‖q.1 - u₀‖ * (‖v₀‖ + 1) + ‖u₀‖ * ‖q.2 - v₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
    have hsplit : rankOneCLM q.1 q.2 a - rankOneCLM u₀ v₀ a =
        ⟪q.1 - u₀, a⟫_ℝ • q.2 + ⟪u₀, a⟫_ℝ • (q.2 - v₀) := by
      simp only [rankOneCLM_apply, inner_sub_left, sub_smul, smul_sub]
      abel
    rw [sub_apply, hsplit]
    calc ‖⟪q.1 - u₀, a⟫_ℝ • q.2 + ⟪u₀, a⟫_ℝ • (q.2 - v₀)‖
        ≤ ‖⟪q.1 - u₀, a⟫_ℝ • q.2‖ + ‖⟪u₀, a⟫_ℝ • (q.2 - v₀)‖ := norm_add_le _ _
      _ = |⟪q.1 - u₀, a⟫_ℝ| * ‖q.2‖ + |⟪u₀, a⟫_ℝ| * ‖q.2 - v₀‖ := by
          simp [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖q.1 - u₀‖ * ‖a‖) * (‖v₀‖ + 1) + (‖u₀‖ * ‖a‖) * ‖q.2 - v₀‖ := by
          gcongr
          · exact abs_real_inner_le_norm _ _
          · exact abs_real_inner_le_norm _ _
      _ = (‖q.1 - u₀‖ * (‖v₀‖ + 1) + ‖u₀‖ * ‖q.2 - v₀‖) * ‖a‖ := by ring
  have hu0 : 0 ≤ ‖u₀‖ := norm_nonneg u₀
  have hv0 : 0 ≤ ‖v₀‖ := norm_nonneg v₀
  have h1 : ‖q.1 - u₀‖ * (‖v₀‖ + 1) ≤ ε / 2 := by
    have hden : 0 < ‖u₀‖ + ‖v₀‖ + 1 := by positivity
    calc ‖q.1 - u₀‖ * (‖v₀‖ + 1)
        ≤ δ * (‖v₀‖ + 1) := mul_le_mul_of_nonneg_right hqu.le (by positivity)
      _ ≤ (ε / (2 * (‖u₀‖ + ‖v₀‖ + 1))) * (‖v₀‖ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (ε / (2 * (‖u₀‖ + ‖v₀‖ + 1))) * (‖u₀‖ + ‖v₀‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hden.ne']
  have h2 : ‖u₀‖ * ‖q.2 - v₀‖ < ε / 2 := by
    have hden : 0 < ‖u₀‖ + ‖v₀‖ + 1 := by positivity
    calc ‖u₀‖ * ‖q.2 - v₀‖
        ≤ ‖u₀‖ * δ := mul_le_mul_of_nonneg_left hqv.le hu0
      _ ≤ ‖u₀‖ * (ε / (2 * (‖u₀‖ + ‖v₀‖ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hu0
      _ < (‖u₀‖ + ‖v₀‖ + 1) * (ε / (2 * (‖u₀‖ + ‖v₀‖ + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [hden.ne']
  rw [dist_eq_norm]
  linarith

end Helpers

/-! ### 2. Cascade Connection Volterra Kernel and Operator Continuity (Section 5) -/

/-- **Lemma 1** of `arXiv:2307.13195v1`: for a real Banach space $E$,
$\tilde{k} \in C(\mathcal{T}, \mathbb{R})$, and $W \in C([0, 1], E)$, the second-kind Volterra
equation $\kappa(x, \xi) = \tilde{k}(x, \xi) W(x) + \int_\xi^x \tilde{k}(s, \xi) \kappa(x, s)\,ds$
has a unique continuous solution $\kappa \in C(\mathcal{T}, E)$, given via the continuous scalar
resolvent kernel $\tilde{k}^\infty \in C(\mathcal{T}, \mathbb{R})$ by
$\kappa(x, \xi) = \tilde{k}(x, \xi) W(x) + \int_\xi^x \tilde{k}^\infty(s, \xi)
(\tilde{k}(x, s) W(x))\,ds$. -/
theorem exists_cascadeKernel_and_resolvent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {kTilde : ℝ → ℝ → ℝ} (hkTilde : ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain)
    {W : ℝ → E} (hW : ContinuousOn W unitIcc) :
    ∃ (kappa : ℝ → ℝ → E) (kTildeInf : ℝ → ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ kappa p.1 p.2) triDomain ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ kTildeInf p.1 p.2) triDomain ∧
      (∀ p ∈ triDomain, kappa p.1 p.2 = kTilde p.1 p.2 • W p.1 +
        ∫ s in p.2..p.1, kTilde s p.2 • kappa p.1 s) ∧
      (∀ p ∈ triDomain, kappa p.1 p.2 = kTilde p.1 p.2 • W p.1 +
        ∫ s in p.2..p.1, kTildeInf s p.2 • (kTilde p.1 s • W p.1)) ∧
      (∀ kappa' : ℝ → ℝ → E, ContinuousOn (fun p : ℝ × ℝ ↦ kappa' p.1 p.2) triDomain →
        (∀ p ∈ triDomain, kappa' p.1 p.2 = kTilde p.1 p.2 • W p.1 +
          ∫ s in p.2..p.1, kTilde s p.2 • kappa' p.1 s) →
        ∀ p ∈ triDomain, kappa' p.1 p.2 = kappa p.1 p.2) := by
  obtain ⟨kExt, hkExt, hkExt_eq⟩ := exists_extension_triDomain hkTilde
  obtain ⟨WExt, hWExt, hWExt_eq⟩ := exists_extension_unitIcc hW
  let Kfwd : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun r ρ ↦ kExt (1 - ρ, 1 - r) • ContinuousLinearMap.id ℝ ℝ
  have hKfwd_cont : Continuous Kfwd.uncurry := by
    change Continuous (fun p : ℝ × ℝ ↦ kExt (1 - p.2, 1 - p.1) • ContinuousLinearMap.id ℝ ℝ)
    fun_prop
  have hKfwd : ContinuousOn Kfwd.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := hKfwd_cont.continuousOn
  have hR_cont : ContinuousOn (volterraResolventKernel Kfwd).uncurry (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) :=
    MeasureTheory.continuousOn_volterraResolventKernel zero_le_one hKfwd
  let kTildeInf : ℝ → ℝ → ℝ := fun s ξ ↦ volterraResolventKernel Kfwd (1 - ξ) (1 - s) 1
  have hkTildeInf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kTildeInf p.1 p.2) triDomain := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (1 - p.2, 1 - p.1)) := by fun_prop
    have hmem : ∀ p ∈ triDomain, (1 - p.2, 1 - p.1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1 := by
      rintro ⟨s, ξ⟩ ⟨h0, hξs, hs1⟩
      exact ⟨⟨sub_nonneg.2 (hξs.trans hs1), sub_le_self 1 h0⟩,
        ⟨sub_nonneg.2 hs1, sub_le_self 1 (h0.trans hξs)⟩⟩
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
      (hR_cont.comp hmap.continuousOn hmem))
  have hkTildeInf_res : ∀ p ∈ triDomain,
      kTildeInf p.1 p.2 - kTilde p.1 p.2 = ∫ s in p.2..p.1, kTilde s p.2 * kTildeInf p.1 s := by
    rintro ⟨x, ξ⟩ ⟨h0, hξx, hx1⟩
    have hres := MeasureTheory.volterraResolventKernel_sub_eq_integral_comp_right
      hKfwd (sub_nonneg.2 hx1) (sub_le_sub_left hξx 1) (sub_le_self 1 h0)
    have heval := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) hres
    simp only [sub_apply] at heval
    have hK0 : Kfwd (1 - ξ) (1 - x) 1 = kTilde x ξ := by
      simp [Kfwd, hkExt_eq (x, ξ) ⟨h0, hξx, hx1⟩]
    have hint_comm :
        (∫ τ in (1 - x)..(1 - ξ), Kfwd (1 - ξ) τ ∘L volterraResolventKernel Kfwd τ (1 - x)) 1 =
          ∫ τ in (1 - x)..(1 - ξ),
            (Kfwd (1 - ξ) τ ∘L volterraResolventKernel Kfwd τ (1 - x)) 1 := by
      have h1 : ContinuousOn (Kfwd (1 - ξ)) (Icc 0 1) := by
        have hc : Continuous (Kfwd (1 - ξ)) := by dsimp only [Kfwd]; fun_prop
        exact hc.continuousOn
      have h2 : ContinuousOn (fun τ ↦ volterraResolventKernel Kfwd τ (1 - x)) (Icc 0 1) :=
        hR_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦
          ⟨hτ, ⟨sub_nonneg.2 hx1, sub_le_self 1 (h0.trans hξx)⟩⟩
      have hsub : uIcc (1 - x) (1 - ξ) ⊆ Icc 0 1 :=
        uIcc_of_le (sub_le_sub_left hξx 1) ▸
          Icc_subset_Icc (sub_nonneg.2 hx1) (sub_le_self 1 h0)
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
        ((h1.clm_comp h2).mono hsub).intervalIntegrable).symm
    rw [hK0, hint_comm] at heval
    have hsubst := intervalIntegral.integral_comp_sub_left
      (fun τ ↦ (Kfwd (1 - ξ) τ ∘L volterraResolventKernel Kfwd τ (1 - x)) 1) (1 : ℝ)
      (a := ξ) (b := x)
    rw [heval, ← hsubst]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hξx] at hs
    have hsξ : (s, ξ) ∈ triDomain := ⟨h0, hs.1, hs.2.trans hx1⟩
    simp [kTildeInf, Kfwd, hkExt_eq (s, ξ) hsξ]
  obtain ⟨kInfExt, hkInfExt, hkInfExt_eq⟩ := exists_extension_triDomain hkTildeInf_cont
  let kappa : ℝ → ℝ → E := fun x ξ ↦
    kTilde x ξ • W x + ∫ s in ξ..x, kTildeInf s ξ • (kTilde x s • W x)
  have hkappa_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kappa p.1 p.2) triDomain := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2 • W p.1) triDomain :=
      hkTilde.smul (hW.comp continuous_fst.continuousOn fun _ hp ↦ (triDomain_subset_prod hp).1)
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ ∫ s in p.2..p.1, kTildeInf s p.2 • (kTilde p.1 s • W p.1)) triDomain := by
      refine (continuous_parametric_intervalIntegral
        (fun x ξ s ↦ kInfExt (s, ξ) • (kExt (x, s) • WExt x))
        (by fun_prop)).continuousOn.congr fun p hp ↦ ?_
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hp.2.1] at hs
      have hseg := seg_mem_triDomain hp hs.1 hs.2
      rw [hkInfExt_eq (s, p.2) hseg.2, hkExt_eq (p.1, s) hseg.1,
        hWExt_eq p.1 (triDomain_subset_prod hp).1]
    exact h1.add h2
  have hkappa_eq : ∀ p ∈ triDomain, kappa p.1 p.2 = kTilde p.1 p.2 • W p.1 +
      ∫ s in p.2..p.1, kTilde s p.2 • kappa p.1 s := by
    rintro ⟨x, ξ⟩ hp
    rcases hp with ⟨h0, hξx, hx1⟩
    have hx_mem : x ∈ unitIcc := ⟨h0.trans hξx, hx1⟩
    have hsub_seg : ∀ s ∈ Icc ξ x, (x, s) ∈ triDomain ∧ (s, ξ) ∈ triDomain :=
      fun s hs ↦ seg_mem_triDomain ⟨h0, hξx, hx1⟩ hs.1 hs.2
    have hexpand :
        (∫ s in ξ..x, kTilde s ξ • kappa x s) =
          (∫ s in ξ..x, kTilde s ξ • (kTilde x s • W x)) +
            ∫ s in ξ..x, ∫ u in s..x, (kTilde s ξ * kInfExt (u, s)) • (kTilde x u • W x) := by
      have h1 : ContinuousOn (fun s ↦ kTilde s ξ • (kTilde x s • W x)) (Icc ξ x) := by
        have ha : ContinuousOn (fun s ↦ kTilde s ξ) (Icc ξ x) :=
          hkTilde.comp (continuous_id.prodMk continuous_const).continuousOn
            fun s hs ↦ (hsub_seg s hs).2
        have hb : ContinuousOn (fun s ↦ kTilde x s) (Icc ξ x) :=
          hkTilde.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs ↦ (hsub_seg s hs).1
        exact ha.smul (hb.smul continuousOn_const)
      have h2 : ContinuousOn
          (fun s ↦ ∫ u in s..x, (kTilde s ξ * kInfExt (u, s)) • (kTilde x u • W x)) (Icc ξ x) := by
        have ha : ContinuousOn (fun s ↦ kTilde s ξ) (Icc ξ x) :=
          hkTilde.comp (continuous_id.prodMk continuous_const).continuousOn
            fun s hs ↦ (hsub_seg s hs).2
        have hb : ContinuousOn
            (fun s ↦ ∫ u in s..x, kTildeInf u s • (kTilde x u • W x)) (Icc ξ x) := by
          have hmap_xs : Continuous (fun s : ℝ ↦ (x, s)) := continuous_const.prodMk continuous_id
          refine ((continuous_parametric_intervalIntegral
            (fun y s u ↦ kInfExt (u, s) • (kExt (y, u) • WExt y))
            (by fun_prop)).comp hmap_xs).continuousOn.congr fun s hs ↦ ?_
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le hs.2] at hu
          have hu_seg : u ∈ Icc ξ x := ⟨hs.1.trans hu.1, hu.2⟩
          rw [hkInfExt_eq (u, s) (seg_mem_triDomain (hsub_seg s hs).1 hu.1 hu.2).2,
            hkExt_eq (x, u) (hsub_seg u hu_seg).1, hWExt_eq x hx_mem]
        refine (ha.smul hb).congr fun s hs ↦ ?_
        change (∫ u in s..x, (kTilde s ξ * kInfExt (u, s)) • (kTilde x u • W x)) =
          kTilde s ξ • ∫ u in s..x, kTildeInf u s • (kTilde x u • W x)
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hs.2] at hu
        rw [hkInfExt_eq (u, s) (seg_mem_triDomain (hsub_seg s hs).1 hu.1 hu.2).2,
          smul_smul (kTilde s ξ) (kTildeInf u s) (kTilde x u • W x)]
      rw [← intervalIntegral.integral_add (uIcc_of_le hξx ▸ h1).intervalIntegrable
        (uIcc_of_le hξx ▸ h2).intervalIntegrable]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hξx] at hs
      dsimp only [kappa]
      rw [smul_add, ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs.2] at hu
      rw [hkInfExt_eq (u, s) (seg_mem_triDomain (hsub_seg s hs).1 hu.1 hu.2).2,
        smul_smul (kTilde s ξ) (kTildeInf u s) (kTilde x u • W x)]
    have hg_fub : ContinuousOn
        (fun q : ℝ × ℝ ↦ (kTilde q.2 ξ * kInfExt q) • (kTilde x q.1 • W x))
        (Icc ξ x ×ˢ Icc ξ x) := by
      have ha : ContinuousOn (fun q : ℝ × ℝ ↦ kTilde q.2 ξ) (Icc ξ x ×ˢ Icc ξ x) :=
        hkTilde.comp (continuous_snd.prodMk continuous_const).continuousOn
          fun q hq ↦ (hsub_seg q.2 hq.2).2
      have hc : ContinuousOn (fun q : ℝ × ℝ ↦ kTilde x q.1) (Icc ξ x ×ˢ Icc ξ x) :=
        hkTilde.comp (continuous_const.prodMk continuous_fst).continuousOn
          fun q hq ↦ (hsub_seg q.1 hq.1).1
      exact (ha.mul hkInfExt.continuousOn).smul (hc.smul continuousOn_const)
    have hfub := intervalIntegral_triangular_swap hξx
      (fun u s ↦ (kTilde s ξ * kInfExt (u, s)) • (kTilde x u • W x)) hg_fub
    dsimp only at hfub
    have hinner_u :
        (∫ u in ξ..x, ∫ s in ξ..u, (kTilde s ξ * kInfExt (u, s)) • (kTilde x u • W x)) =
          ∫ u in ξ..x, (∫ s in ξ..u, kTilde s ξ * kTildeInf u s) • (kTilde x u • W x) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hξx] at hu
      rw [← intervalIntegral.integral_smul_const]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hu.1] at hs
      rw [hkInfExt_eq (u, s) (seg_mem_triDomain (hsub_seg u hu).2 hs.1 hs.2).1]
    have h1_cont : ContinuousOn (fun u ↦ kTilde u ξ • (kTilde x u • W x)) (Icc ξ x) := by
      have ha : ContinuousOn (fun u ↦ kTilde u ξ) (Icc ξ x) :=
        hkTilde.comp (continuous_id.prodMk continuous_const).continuousOn
          fun u hu ↦ (hsub_seg u hu).2
      have hb : ContinuousOn (fun u ↦ kTilde x u) (Icc ξ x) :=
        hkTilde.comp (continuous_const.prodMk continuous_id).continuousOn
          fun u hu ↦ (hsub_seg u hu).1
      exact ha.smul (hb.smul continuousOn_const)
    have h2_cont : ContinuousOn
        (fun u ↦ (∫ s in ξ..u, kTilde s ξ * kTildeInf u s) • (kTilde x u • W x)) (Icc ξ x) := by
      have ha : ContinuousOn (fun u ↦ ∫ s in ξ..u, kTilde s ξ * kTildeInf u s) (Icc ξ x) := by
        have hmap_uξ : Continuous (fun u : ℝ ↦ (u, ξ)) :=
          continuous_id.prodMk (continuous_const (y := ξ))
        refine ((continuous_parametric_intervalIntegral
          (fun u z s ↦ kExt (s, z) * kInfExt (u, s))
          (by fun_prop)).comp hmap_uξ).continuousOn.congr fun u hu ↦ ?_
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hu.1] at hs
        rw [hkExt_eq (s, ξ) (hsub_seg s ⟨hs.1, hs.2.trans hu.2⟩).2,
          hkInfExt_eq (u, s) (seg_mem_triDomain (hsub_seg u hu).2 hs.1 hs.2).1]
      have hb : ContinuousOn (fun u ↦ kTilde x u) (Icc ξ x) :=
        hkTilde.comp (continuous_const.prodMk continuous_id).continuousOn
          fun u hu ↦ (hsub_seg u hu).1
      exact ha.smul (hb.smul continuousOn_const)
    dsimp only
    rw [hexpand, hfub, hinner_u,
      ← intervalIntegral.integral_add (uIcc_of_le hξx ▸ h1_cont).intervalIntegrable
        (uIcc_of_le hξx ▸ h2_cont).intervalIntegrable]
    dsimp only [kappa]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hξx] at hu
    have hres_u : kTildeInf u ξ = kTilde u ξ + ∫ s in ξ..u, kTilde s ξ * kTildeInf u s := by
      have hsub := hkTildeInf_res (u, ξ) (hsub_seg u hu).2
      dsimp only at hsub
      linarith
    rw [← add_smul, ← hres_u]
  have huniq : ∀ kappa' : ℝ → ℝ → E, ContinuousOn (fun p : ℝ × ℝ ↦ kappa' p.1 p.2) triDomain →
      (∀ p ∈ triDomain, kappa' p.1 p.2 = kTilde p.1 p.2 • W p.1 +
        ∫ s in p.2..p.1, kTilde s p.2 • kappa' p.1 s) →
      ∀ p ∈ triDomain, kappa' p.1 p.2 = kappa p.1 p.2 := by
    intro kappa' hkappa'_cont hkappa'_eq p hp
    rcases hp with ⟨h0, hξx, hx1⟩
    let x := p.1
    let ξ := p.2
    let Kx : ℝ → ℝ → (E →L[ℝ] E) := fun r ρ ↦ kExt (x - ρ, x - r) • ContinuousLinearMap.id ℝ E
    have hKx : ContinuousOn Kx.uncurry (Icc (0 : ℝ) x ×ˢ Icc 0 x) := by
      have hc : Continuous (fun q : ℝ × ℝ ↦ kExt (x - q.2, x - q.1) • ContinuousLinearMap.id ℝ E) :=
        by fun_prop
      exact hc.continuousOn
    let fx : ℝ → E := fun r ↦ kExt (x, x - r) • W x
    have hsol_of : ∀ g : ℝ → ℝ → E, ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) triDomain →
        (∀ q ∈ triDomain, g q.1 q.2 = kTilde q.1 q.2 • W q.1 +
          ∫ s in q.2..q.1, kTilde s q.2 • g q.1 s) →
        MeasureTheory.IsVolterraSecondKindSolutionOn Kx 0 x fx (fun r ↦ g x (x - r)) := by
      intro g hg_cont hg_eq
      refine ⟨?_, fun r hr ↦ ?_⟩
      · have hmap : Continuous (fun r : ℝ ↦ (x, x - r)) := by fun_prop
        refine hg_cont.comp hmap.continuousOn fun r hr ↦ ?_
        exact ⟨sub_nonneg.2 hr.2, sub_le_self x hr.1, hx1⟩
      · have hr_mem : (x, x - r) ∈ triDomain := ⟨sub_nonneg.2 hr.2, sub_le_self x hr.1, hx1⟩
        rw [MeasureTheory.volterraOp_apply]
        have hsubst := intervalIntegral.integral_comp_sub_left
          (fun s ↦ kExt (s, x - r) • g x s) x (a := (0 : ℝ)) (b := r)
        rw [sub_zero] at hsubst
        simp only [Kx, smul_apply, ContinuousLinearMap.id_apply]
        rw [hsubst, sub_eq_iff_eq_add, hg_eq (x, x - r) hr_mem]
        simp only [fx, hkExt_eq (x, x - r) hr_mem]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (sub_le_self x hr.1)] at hs
        have hs_mem : (s, x - r) ∈ triDomain := ⟨sub_nonneg.2 hr.2, hs.1, hs.2.trans hx1⟩
        rw [hkExt_eq (s, x - r) hs_mem]
    have h1 := hsol_of kappa' hkappa'_cont hkappa'_eq
    have h2 := hsol_of kappa hkappa_cont hkappa_eq
    have heqOn := h1.eqOn hKx h2 ⟨sub_nonneg.2 hξx, sub_le_self x h0⟩
    simpa [x, ξ, sub_sub_cancel] using heqOn
  exact ⟨kappa, kTildeInf, hkappa_cont, hkTildeInf_cont, hkappa_eq, fun _ _ ↦ rfl, huniq⟩

/-- **Proposition 2** of `arXiv:2307.13195v1`: from continuity of
$k \in C(\mathcal{T}, E)$, $\tilde{k} \in C(\mathcal{T}, \mathbb{R})$, and $W \in C([0, 1], E)$,
there exist jointly continuous and uniformly bounded $\kappa \in C(\mathcal{T}, E)$ and
$\boldsymbol{C} \in C(\mathcal{T}, \mathcal{L}(E))$ satisfying eqs. (61) and (62). -/
theorem exists_cascadeKernel_and_cascadeOp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {k : ℝ → ℝ → E} (hk : ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2) triDomain)
    {kTilde : ℝ → ℝ → ℝ} (hkTilde : ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain)
    {W : ℝ → E} (hW : ContinuousOn W unitIcc) :
    ∃ (kappa : ℝ → ℝ → E) (C_op : ℝ → ℝ → E →L[ℝ] E),
      ContinuousOn (fun p : ℝ × ℝ ↦ kappa p.1 p.2) triDomain ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ C_op p.1 p.2) triDomain ∧
      (∀ p ∈ triDomain, kappa p.1 p.2 = kTilde p.1 p.2 • W p.1 +
        ∫ s in p.2..p.1, kTilde s p.2 • kappa p.1 s) ∧
      (∀ p ∈ triDomain, ∀ a : E,
        C_op p.1 p.2 a = ⟪k p.1 p.2, a⟫_ℝ • W p.1 +
          ∫ s in p.2..p.1, ⟪k s p.2, a⟫_ℝ • kappa p.1 s) ∧
      (∃ M_kappa ≥ 0, ∀ p ∈ triDomain, ‖kappa p.1 p.2‖ ≤ M_kappa) ∧
      (∃ M_C ≥ 0, ∀ p ∈ triDomain, ‖C_op p.1 p.2‖ ≤ M_C) := by
  obtain ⟨kappa, _, hkappa_cont, _, hkappa_eq, _, _⟩ :=
    exists_cascadeKernel_and_resolvent hkTilde hW
  obtain ⟨kExt, hkExt, hkExt_eq⟩ := exists_extension_triDomain hk
  obtain ⟨kappaExt, hkappaExt, hkappaExt_eq⟩ := exists_extension_triDomain hkappa_cont
  let C_op : ℝ → ℝ → E →L[ℝ] E := fun x ξ ↦
    rankOneCLM (k x ξ) (W x) + ∫ s in ξ..x, rankOneCLM (k s ξ) (kappa x s)
  have hC_cont : ContinuousOn (fun p : ℝ × ℝ ↦ C_op p.1 p.2) triDomain := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ rankOneCLM (k p.1 p.2) (W p.1)) triDomain :=
      continuous_rankOneCLM.comp_continuousOn
        (hk.prodMk (hW.comp continuous_fst.continuousOn fun _ hp ↦ (triDomain_subset_prod hp).1))
    have hg : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        rankOneCLM (kExt (q.2, q.1.2)) (kappaExt (q.1.1, q.2))) :=
      continuous_rankOneCLM.comp
        ((hkExt.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).prodMk
          (hkappaExt.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ ∫ s in p.2..p.1, rankOneCLM (k s p.2) (kappa p.1 s)) triDomain := by
      refine (continuous_parametric_intervalIntegral
        (fun x ξ s ↦ rankOneCLM (kExt (s, ξ)) (kappaExt (x, s))) hg).continuousOn.congr
        fun p hp ↦ ?_
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hp.2.1] at hs
      have hseg := seg_mem_triDomain hp hs.1 hs.2
      rw [hkExt_eq (s, p.2) hseg.2, hkappaExt_eq (p.1, s) hseg.1]
    exact h1.add h2
  have hC_eq : ∀ p ∈ triDomain, ∀ a : E,
      C_op p.1 p.2 a = ⟪k p.1 p.2, a⟫_ℝ • W p.1 +
        ∫ s in p.2..p.1, ⟪k s p.2, a⟫_ℝ • kappa p.1 s := by
    intro p hp a
    dsimp only [C_op]
    rw [add_apply, rankOneCLM_apply]
    congr 1
    have hint : IntervalIntegrable (fun s ↦ rankOneCLM (k s p.2) (kappa p.1 s)) volume p.2 p.1 := by
      have hseg_cont : ContinuousOn
          (fun s ↦ rankOneCLM (k s p.2) (kappa p.1 s)) (Icc p.2 p.1) := by
        have h1 : ContinuousOn (fun s ↦ k s p.2) (Icc p.2 p.1) :=
          hk.comp (continuous_id.prodMk continuous_const).continuousOn
            fun s hs ↦ (seg_mem_triDomain hp hs.1 hs.2).2
        have h2 : ContinuousOn (fun s ↦ kappa p.1 s) (Icc p.2 p.1) :=
          hkappa_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs ↦ (seg_mem_triDomain hp hs.1 hs.2).1
        exact continuous_rankOneCLM.comp_continuousOn (h1.prodMk h2)
      exact (uIcc_of_le hp.2.1 ▸ hseg_cont).intervalIntegrable
    exact ((ContinuousLinearMap.apply ℝ E a).intervalIntegral_comp_comm hint).symm
  obtain ⟨B_kappa, hB_kappa⟩ := isCompact_triDomain.exists_bound_of_continuousOn hkappa_cont
  obtain ⟨B_C, hB_C⟩ := isCompact_triDomain.exists_bound_of_continuousOn hC_cont
  exact ⟨kappa, C_op, hkappa_cont, hC_cont, hkappa_eq, hC_eq,
    ⟨max B_kappa 0, le_max_right _ _, fun p hp ↦ (hB_kappa p hp).trans (le_max_left _ _)⟩,
    ⟨max B_C 0, le_max_right _ _, fun p hp ↦ (hB_C p hp).trans (le_max_left _ _)⟩⟩

/-! ### 3. Scalar Cascade Kernel Representation on $L^2([0, 1]; \mathbb{R})$ (Eqs. (36)–(38)) -/

/-- The scalar cascade kernel $c(x, \xi, y, \eta) = W(x, y) k(x, \xi, \eta) +
\int_\xi^x \kappa(x, s, y) k(s, \xi, \eta)\,ds$ (eq. (37) of `arXiv:2307.13195v1`). -/
@[expose] noncomputable def scalarCascadeKernel (W : ℝ → ℝ → ℝ) (k kappa : ℝ → ℝ → ℝ → ℝ)
    (x ξ y η : ℝ) : ℝ :=
  W x y * k x ξ η + ∫ s in ξ..x, kappa x s y * k s ξ η

/-- Function-level definitional equation for `scalarCascadeKernel`. -/
theorem scalarCascadeKernel_def (W : ℝ → ℝ → ℝ) (k kappa : ℝ → ℝ → ℝ → ℝ) :
    scalarCascadeKernel W k kappa = fun x ξ y η ↦
      W x y * k x ξ η + ∫ s in ξ..x, kappa x s y * k s ξ η := rfl

/-- Pointwise evaluation equation for `scalarCascadeKernel`. -/
@[simp, grind =]
theorem scalarCascadeKernel_apply (W : ℝ → ℝ → ℝ) (k kappa : ℝ → ℝ → ℝ → ℝ)
    (x ξ y η : ℝ) :
    scalarCascadeKernel W k kappa x ξ y η =
      W x y * k x ξ η + ∫ s in ξ..x, kappa x s y * k s ξ η := rfl

private lemma intervalIntegrable_ensembleL2 (a : EnsembleL2) :
    IntervalIntegrable a volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hi : IntegrableOn a unitIcc volume := (Lp.memLp a).integrable one_le_two
  exact hi.mono_set Ioc_subset_Icc_self

private lemma intervalIntegrable_continuousOn_mul_ensembleL2 {f : ℝ → ℝ}
    (hf : ContinuousOn f unitIcc) (a : EnsembleL2) :
    IntervalIntegrable (fun η ↦ f η * a η) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  obtain ⟨M, hM⟩ := isCompact_unitIcc.exists_bound_of_continuousOn hf
  exact (intervalIntegrable_ensembleL2 a).1.bdd_mul
    ((hf.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun η hη ↦ hM η (Ioc_subset_Icc_self hη))

/-- Left-hand inner product evaluation of an embedded continuous profile against any
$a \in E = L^2([0, 1]; \mathbb{R})$. -/
theorem inner_embedContinuousUnitIcc_left (f : ℝ → ℝ) (hf : ContinuousOn f unitIcc)
    (a : EnsembleL2) :
    ⟪embedContinuousUnitIcc f hf, a⟫_ℝ = ∫ η in (0 : ℝ)..1, f η * a η := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_embedContinuousUnitIcc f hf] with η hη
  rw [hη]
  simp [mul_comm]

/-- **Fubini interchange identity for the scalar cascade kernel** (eqs. (36)–(37) of
`arXiv:2307.13195v1`): integrating $c(x, \xi, y, \eta) a(\eta)$ over $\eta \in [0, 1]$ matches
the inner-product action of $\boldsymbol{C}(x, \xi)$ for every $a \in L^2([0, 1]; \mathbb{R})$. -/
theorem integral_scalarCascadeKernel_eq
    {W : ℝ → ℝ → ℝ}
    {k kappa : ℝ → ℝ → ℝ → ℝ}
    (hk : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hkappa : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ kappa q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    {x ξ : ℝ} (hp : (x, ξ) ∈ triDomain) {y : ℝ} (hy : y ∈ unitIcc) (a : EnsembleL2) :
    (∫ η in (0 : ℝ)..1, scalarCascadeKernel W k kappa x ξ y η * a η) =
      (∫ η in (0 : ℝ)..1, k x ξ η * a η) * W x y +
        ∫ s in ξ..x, (∫ η in (0 : ℝ)..1, k s ξ η * a η) * kappa x s y := by
  have hk_slice : ∀ p ∈ triDomain, ContinuousOn (fun η ↦ k p.1 p.2 η) unitIcc :=
    fun p hp' ↦ hk.comp (continuousOn_const.prodMk continuousOn_id) fun η hη ↦ ⟨hp', hη⟩
  have hint1 : IntervalIntegrable (fun η ↦ W x y * (k x ξ η * a η)) volume 0 1 :=
    (intervalIntegrable_continuousOn_mul_ensembleL2 (hk_slice (x, ξ) hp) a).const_mul (W x y)
  have h_inner_cont : ContinuousOn (fun η ↦ ∫ s in ξ..x, kappa x s y * k s ξ η) unitIcc := by
    let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
    have hmap_proj : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (projTriDomain q.1, (proj q.2 : ℝ))) :=
      (continuous_projTriDomain.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    have hk_ext : ∃ g : (ℝ × ℝ) × ℝ → ℝ, Continuous g ∧
        ∀ q ∈ triDomain ×ˢ unitIcc, g q = k q.1.1 q.1.2 q.2 := by
      refine ⟨fun q ↦ k (projTriDomain q.1).1 (projTriDomain q.1).2 (proj q.2),
        hk.comp_continuous hmap_proj fun q ↦ ⟨projTriDomain_mem q.1, (proj q.2).2⟩, ?_⟩
      rintro ⟨p, η⟩ ⟨hp', hη'⟩
      simp [proj, projTriDomain_of_mem hp', Set.projIcc_of_mem zero_le_one hη']
    have hkappa_ext : ∃ g : (ℝ × ℝ) × ℝ → ℝ, Continuous g ∧
        ∀ q ∈ triDomain ×ˢ unitIcc, g q = kappa q.1.1 q.1.2 q.2 := by
      refine ⟨fun q ↦ kappa (projTriDomain q.1).1 (projTriDomain q.1).2 (proj q.2),
        hkappa.comp_continuous hmap_proj fun q ↦ ⟨projTriDomain_mem q.1, (proj q.2).2⟩, ?_⟩
      rintro ⟨p, η⟩ ⟨hp', hη'⟩
      simp [proj, projTriDomain_of_mem hp', Set.projIcc_of_mem zero_le_one hη']
    obtain ⟨g1, hg1, hg1_eq⟩ := hk_ext
    obtain ⟨g2, hg2, hg2_eq⟩ := hkappa_ext
    have hparam : Continuous (fun η : ℝ ↦ ∫ s in ξ..x, g2 ((x, s), y) * g1 ((s, ξ), η)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun η s ↦ g2 ((x, s), y) * g1 ((s, ξ), η)) (a₀ := ξ)
        (by fun_prop) (continuous_const (y := x))
    refine hparam.continuousOn.congr fun η hη ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hp.2.1] at hs
    have hseg := seg_mem_triDomain hp hs.1 hs.2
    rw [hg2_eq ((x, s), y) ⟨hseg.1, hy⟩, hg1_eq ((s, ξ), η) ⟨hseg.2, hη⟩]
  have hint2 : IntervalIntegrable (fun η ↦ (∫ s in ξ..x, kappa x s y * k s ξ η) * a η) volume 0 1 :=
    intervalIntegrable_continuousOn_mul_ensembleL2 h_inner_cont a
  have hsplit : (∫ η in (0 : ℝ)..1, scalarCascadeKernel W k kappa x ξ y η * a η) =
      W x y * (∫ η in (0 : ℝ)..1, k x ξ η * a η) +
        ∫ η in (0 : ℝ)..1, ∫ s in ξ..x, kappa x s y * k s ξ η * a η := by
    have hrew : ∀ η, scalarCascadeKernel W k kappa x ξ y η * a η =
        W x y * (k x ξ η * a η) + (∫ s in ξ..x, kappa x s y * k s ξ η) * a η := by
      intro η
      simp only [scalarCascadeKernel_apply]
      ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    exact (intervalIntegral.integral_mul_const (a η) fun s ↦ kappa x s y * k s ξ η).symm
  have hG_int : IntegrableOn (fun q : ℝ × ℝ ↦ kappa x q.2 y * k q.2 ξ q.1 * a q.1)
      (uIoc (0 : ℝ) 1 ×ˢ uIoc ξ x) volume := by
    have hK_cont : ContinuousOn (fun q : ℝ × ℝ ↦ kappa x q.2 y * k q.2 ξ q.1)
        (Icc (0 : ℝ) 1 ×ˢ Icc ξ x) := by
      have ha : ContinuousOn (fun q : ℝ × ℝ ↦ kappa x q.2 y) (Icc (0 : ℝ) 1 ×ˢ Icc ξ x) :=
        hkappa.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_const).continuousOn
          fun q hq ↦ ⟨(seg_mem_triDomain hp hq.2.1 hq.2.2).1, hy⟩
      have hb : ContinuousOn (fun q : ℝ × ℝ ↦ k q.2 ξ q.1) (Icc (0 : ℝ) 1 ×ˢ Icc ξ x) :=
        hk.comp ((continuous_snd.prodMk continuous_const).prodMk continuous_fst).continuousOn
          fun q hq ↦ ⟨(seg_mem_triDomain hp hq.2.1 hq.2.2).2, hq.1⟩
      exact ha.mul hb
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
    have hsub : uIoc (0 : ℝ) 1 ×ˢ uIoc ξ x ⊆ Icc (0 : ℝ) 1 ×ˢ Icc ξ x :=
      Set.prod_mono (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Ioc_subset_Icc_self)
        (uIoc_of_le hp.2.1 ▸ Ioc_subset_Icc_self)
    have hfin_ξx : volume (uIoc ξ x) < ⊤ :=
      (isCompact_uIcc (a := ξ) (b := x)).measure_lt_top.trans_le' (measure_mono uIoc_subset_uIcc)
    have hprod_eq : volume.restrict (uIoc (0 : ℝ) 1 ×ˢ uIoc ξ x) =
        (volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict (uIoc ξ x)) :=
      (Measure.prod_restrict (uIoc (0 : ℝ) 1) (uIoc ξ x)).symm
    have ha_prod : IntegrableOn (fun q : ℝ × ℝ ↦ a q.1) (uIoc (0 : ℝ) 1 ×ˢ uIoc ξ x) volume := by
      rw [IntegrableOn, hprod_eq]
      simpa using (intervalIntegrable_ensembleL2 a).1.mul_prod
        (integrableOn_const (hs := hfin_ξx.ne) (C := (1 : ℝ)))
    exact ha_prod.bdd_mul
      ((hK_cont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mono_set hsub)
      (ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
        fun q hq ↦ hB q (hsub hq))
  have hfub := intervalIntegral_intervalIntegral_swap
    (F := fun η s ↦ kappa x s y * k s ξ η * a η) (a := (0 : ℝ)) (b := 1) (c := ξ) (d := x) hG_int
  rw [hsplit, hfub, mul_comm (W x y)]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hrew_s : (fun η ↦ kappa x s y * k s ξ η * a η) = fun η ↦ (k s ξ η * a η) * kappa x s y := by
    ext η; ring
  rw [hrew_s, intervalIntegral.integral_mul_const]

end Papers.arxiv_2307_13195
