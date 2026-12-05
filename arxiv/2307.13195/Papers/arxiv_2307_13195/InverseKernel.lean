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

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inverse Backstepping Kernel

This module formalizes the existence, continuity, and uniqueness of the inverse backstepping
kernel $l^*(x, \xi) = (l(x, \xi), \tilde{l}(x, \xi))$ on the triangular domain $\mathcal{T}$ for
continuum ensembles of coupled hyperbolic PDEs.

## Main declarations

* `exists_unique_inverseBacksteppingKernel`: given continuous kernels $k \in C(\mathcal{T}, E)$
  and $\tilde{k} \in C(\mathcal{T}, \mathbb{R})$ on a real Hilbert space $E$, constructs
  unique continuous inverse kernels $l \in C(\mathcal{T}, E)$ and
  $\tilde{l} \in C(\mathcal{T}, \mathbb{R})$ via the scalar Volterra resolvent
  $\tilde{l} = \tilde{k}^\infty$ and
  $l(x, \xi) = k(x, \xi) + \int_\xi^x \tilde{l}(x, s) k(s, \xi)\,ds$, inverting the
  backstepping transformation on $C([0, 1], E) \times C([0, 1], \mathbb{R})$.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 4 (Proposition 1 `\label{invers_kernel}`, lines 494–505) and
    Appendix A.3 (`\label{inverse_kernel_section}`, lines 1405–1428):
    `exists_unique_inverseBacksteppingKernel`.

## Formalization Notes

None.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2307_13195

/-! ### 1. Retractions, Parametric Integrals, and Fubini Exchange -/

section Helpers

private def projTriDomain (p : ℝ × ℝ) : ℝ × ℝ :=
  let x' := max 0 (min 1 p.1)
  (x', max 0 (min x' p.2))

private lemma continuous_projTriDomain : Continuous projTriDomain := by
  unfold projTriDomain
  fun_prop

private lemma projTriDomain_mem (p : ℝ × ℝ) : projTriDomain p ∈ triDomain :=
  mem_triDomain_iff.2 ⟨le_max_left 0 _, max_le (le_max_left 0 _) (min_le_left _ p.2),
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

private lemma intervalIntegral_triangular_swap_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x : ℝ} (hx : 0 ≤ x) (g : ℝ → ℝ → F)
    (hg : ContinuousOn g.uncurry (Icc 0 x ×ˢ Icc 0 x)) :
    (∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..ξ, g ξ s) =
      ∫ s in (0 : ℝ)..x, ∫ ξ in s..x, g ξ s := by
  classical
  let H : ℝ → ℝ → F := fun ξ s ↦ if s ≤ ξ then g ξ s else 0
  have hH_meas : AEStronglyMeasurable H.uncurry (volume.restrict (uIoc 0 x ×ˢ uIoc 0 x)) := by
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      (isClosed_le continuous_snd continuous_fst).measurableSet
    have hint_on : IntegrableOn g.uncurry (uIoc 0 x ×ˢ uIoc 0 x) volume :=
      (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (uIoc_of_le hx ▸ Ioc_subset_Icc_self)
          (uIoc_of_le hx ▸ Ioc_subset_Icc_self))
    have h_eq : H.uncurry = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} g.uncurry := by
      ext ⟨ξ, s⟩; simp [H, Set.indicator_apply]
    exact h_eq ▸ hint_on.aestronglyMeasurable.indicator hmeas_set
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hH_int : IntegrableOn H.uncurry (uIoc 0 x ×ˢ uIoc 0 x) volume := by
    have hfin : volume (uIoc 0 x ×ˢ uIoc 0 x) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas ?_
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
      fun ⟨ξ, s⟩ hmem ↦ ?_
    rw [uIoc_of_le hx] at hmem
    dsimp [H, Function.uncurry]
    split_ifs
    · exact (hB (ξ, s) ⟨Ioc_subset_Icc_self hmem.1, Ioc_subset_Icc_self hmem.2⟩).trans
        (le_max_left _ _)
    · simp
  have hswap := intervalIntegral_intervalIntegral_swap (F := H) (a := 0) (b := x) (c := 0)
    (d := x) hH_int
  have hL : (∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..x, H ξ s) =
      ∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..ξ, g ξ s := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun ξ hξ ↦ ?_)
    rw [uIoc_of_le hx] at hξ
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hξ.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hξ.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun s hs ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : s ≤ ξ
    · simp [hle, hs.1]
    · simp [hle]
  have hR : (∫ s in (0 : ℝ)..x, ∫ ξ in (0 : ℝ)..x, H ξ s) =
      ∫ s in (0 : ℝ)..x, ∫ ξ in s..x, g ξ s := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le hx] at hs
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hs.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hs.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (by simp : volume {ξ : ℝ | ¬ ξ ≠ s} = 0)] with ξ hξne hξ
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : s ≤ ξ
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hξne), hξ.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  rw [← hL, ← hR, hswap]

end Helpers

/-! ### 2. Existence, Continuity, and Uniqueness of the Inverse Backstepping Kernel -/

/-- **Proposition 1** and
**Appendix A.3** of `arXiv:2307.13195v1`: for continuous
kernels $k \in C(\mathcal{T}, E)$ and $\tilde{k} \in C(\mathcal{T}, \mathbb{R})$ on a real
Hilbert space $E$, there exist unique continuous inverse kernels $l \in C(\mathcal{T}, E)$ and
$\tilde{l} \in C(\mathcal{T}, \mathbb{R})$ inverting the backstepping transformation on
$C([0, 1], E) \times C([0, 1], \mathbb{R})$. -/
theorem exists_unique_inverseBacksteppingKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {k : ℝ → ℝ → E} (hk : ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2) triDomain)
    {kTilde : ℝ → ℝ → ℝ} (hkTilde : ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain) :
    ∃ (l : ℝ → ℝ → E) (lTilde : ℝ → ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ l p.1 p.2) triDomain ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ lTilde p.1 p.2) triDomain ∧
      (∀ (u : ℝ → E) (v : ℝ → ℝ), ContinuousOn u unitIcc → ContinuousOn v unitIcc →
        ∀ x ∈ unitIcc,
          v x = (v x - ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ)) +
            ∫ ξ in (0 : ℝ)..x, (⟪l x ξ, u ξ⟫_ℝ +
              lTilde x ξ *
                (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s)))) ∧
      (∀ (l' : ℝ → ℝ → E) (lTilde' : ℝ → ℝ → ℝ),
        ContinuousOn (fun p : ℝ × ℝ ↦ l' p.1 p.2) triDomain →
        ContinuousOn (fun p : ℝ × ℝ ↦ lTilde' p.1 p.2) triDomain →
        (∀ (u : ℝ → E) (v : ℝ → ℝ), ContinuousOn u unitIcc → ContinuousOn v unitIcc →
          ∀ x ∈ unitIcc,
            v x = (v x - ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ)) +
              ∫ ξ in (0 : ℝ)..x, (⟪l' x ξ, u ξ⟫_ℝ +
                lTilde' x ξ *
                  (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s)))) →
        ∀ p ∈ triDomain, l' p.1 p.2 = l p.1 p.2 ∧ lTilde' p.1 p.2 = lTilde p.1 p.2) := by
  obtain ⟨kExtU, hkExtU, hkExt_eq⟩ := exists_extension_triDomain hk
  obtain ⟨kTildeExtU, hkTildeExtU, hkTildeExt_eq⟩ := exists_extension_triDomain hkTilde
  let kExt : ℝ → ℝ → E := fun x ξ ↦ kExtU (x, ξ)
  let kTildeExt : ℝ → ℝ → ℝ := fun x ξ ↦ kTildeExtU (x, ξ)
  let K_op : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x ξ ↦ kTildeExt x ξ • ContinuousLinearMap.id ℝ ℝ
  have hK_cont : ContinuousOn K_op.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hkTildeExtU.smul continuous_const).continuousOn
  let lTilde : ℝ → ℝ → ℝ := fun x ξ ↦ MeasureTheory.volterraResolventKernel K_op x ξ 1
  let l : ℝ → ℝ → E := fun x ξ ↦ kExt x ξ + ∫ s in ξ..x, lTilde x s • kExt s ξ
  have hlTilde_cont_sq : ContinuousOn (fun p : ℝ × ℝ ↦ lTilde p.1 p.2) (unitIcc ×ˢ unitIcc) := by
    have hres : ContinuousOn (Function.uncurry (volterraResolventKernel K_op))
        (unitIcc ×ˢ unitIcc) :=
      MeasureTheory.continuousOn_volterraResolventKernel zero_le_one hK_cont
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hres
  have hlTilde_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lTilde p.1 p.2) triDomain :=
    hlTilde_cont_sq.mono triDomain_subset_prod
  obtain ⟨lTildeExtU, hlTildeExtU, hlTildeExt_eq⟩ := exists_extension_triDomain hlTilde_cont
  let lTildeExt : ℝ → ℝ → ℝ := fun x ξ ↦ lTildeExtU (x, ξ)
  have hl_cont : ContinuousOn (fun p : ℝ × ℝ ↦ l p.1 p.2) triDomain := by
    have hint_cont :
        Continuous (fun p : ℝ × ℝ ↦ ∫ s in p.2..p.1, lTildeExt p.1 s • kExt s p.2) := by
      refine continuous_parametric_intervalIntegral (fun x ξ s ↦ lTildeExt x s • kExt s ξ) ?_
      have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ lTildeExt q.1.1 q.2) :=
        hlTildeExtU.comp (by fun_prop)
      have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ kExt q.2 q.1.2) :=
        hkExtU.comp (by fun_prop)
      exact h1.smul h2
    refine (hk.add (hint_cont.continuousOn.mono triDomain_subset_prod)).congr fun p hp ↦ ?_
    dsimp [l, kExt, lTildeExt]
    rw [hkExt_eq p hp]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hp.2.1] at hs
    obtain ⟨hxs, _⟩ := seg_mem_triDomain hp hs.1 hs.2
    rw [hlTildeExt_eq (p.1, s) hxs]
  have hinv_id : ∀ (u : ℝ → E) (v : ℝ → ℝ), ContinuousOn u unitIcc → ContinuousOn v unitIcc →
      ∀ x ∈ unitIcc,
        v x = (v x - ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ)) +
          ∫ ξ in (0 : ℝ)..x, (⟪l x ξ, u ξ⟫_ℝ +
            lTilde x ξ *
              (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s))) := by
    intro u v hu hv x hx
    obtain ⟨uExt, huExt, huExt_eq⟩ := exists_extension_unitIcc hu
    obtain ⟨vExt, hvExt, hvExt_eq⟩ := exists_extension_unitIcc hv
    let β : ℝ → ℝ := fun ξ ↦
      vExt ξ - ∫ s in (0 : ℝ)..ξ, (⟪kExt ξ s, uExt s⟫_ℝ + kTildeExt ξ s * vExt s)
    let Γ : ℝ → ℝ := fun ξ ↦ β ξ + ∫ s in (0 : ℝ)..ξ, ⟪kExt ξ s, uExt s⟫_ℝ
    have hβ_cont : Continuous β := by
      have hint : Continuous (fun ξ ↦
          ∫ s in (0 : ℝ)..ξ, (⟪kExt ξ s, uExt s⟫_ℝ + kTildeExt ξ s * vExt s)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          ((hkExtU.inner (huExt.comp continuous_snd)).add
            (hkTildeExtU.mul (hvExt.comp continuous_snd))) continuous_id
      exact hvExt.sub hint
    have hΓ_cont : Continuous Γ :=
      hβ_cont.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (hkExtU.inner (huExt.comp continuous_snd)) continuous_id)
    have hΓ_eq : ∀ ξ : ℝ, Γ ξ = vExt ξ - ∫ s in (0 : ℝ)..ξ, kTildeExt ξ s * vExt s := by
      intro ξ
      have h1 : IntervalIntegrable (fun s ↦ ⟪kExt ξ s, uExt s⟫_ℝ) volume 0 ξ :=
        ((hkExtU.comp (Continuous.prodMk_right ξ)).inner huExt).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun s ↦ kTildeExt ξ s * vExt s) volume 0 ξ :=
        ((hkTildeExtU.comp (Continuous.prodMk_right ξ)).mul hvExt).intervalIntegrable _ _
      dsimp [Γ, β]
      rw [intervalIntegral.integral_add h1 h2]
      ring
    have hsol : MeasureTheory.IsVolterraSecondKindSolutionOn K_op 0 1 Γ vExt :=
      ⟨hvExt.continuousOn, fun ξ _ ↦ by rw [MeasureTheory.volterraOp_apply, hΓ_eq ξ]; rfl⟩
    have hrep := hsol.eq_add_integral_volterraResolventKernel hK_cont hΓ_cont.continuousOn hx
    have hrep' : vExt x = Γ x + ∫ ξ in (0 : ℝ)..x, lTilde x ξ * Γ ξ := by
      rw [hrep]
      congr 1
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      have hlin : MeasureTheory.volterraResolventKernel K_op x ξ (Γ ξ) =
          Γ ξ * MeasureTheory.volterraResolventKernel K_op x ξ 1 := by
        simpa [smul_eq_mul] using
          (MeasureTheory.volterraResolventKernel K_op x ξ).map_smul (Γ ξ) (1 : ℝ)
      rw [hlin, mul_comm]
    have hsplit : (∫ ξ in (0 : ℝ)..x, lTilde x ξ * Γ ξ) =
        (∫ ξ in (0 : ℝ)..x, lTilde x ξ * β ξ) +
          ∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..ξ, lTilde x ξ * ⟪kExt ξ s, uExt s⟫_ℝ := by
      have hcongr : (∫ ξ in (0 : ℝ)..x, lTilde x ξ * Γ ξ) =
          ∫ ξ in (0 : ℝ)..x,
            (lTilde x ξ * β ξ + ∫ s in (0 : ℝ)..ξ, lTilde x ξ * ⟪kExt ξ s, uExt s⟫_ℝ) :=
        intervalIntegral.integral_congr fun ξ _ ↦ by
          dsimp [Γ]; rw [mul_add, intervalIntegral.integral_const_mul]
      have hlx : ContinuousOn (fun ξ ↦ lTilde x ξ) (Icc 0 x) :=
        hlTilde_cont_sq.comp (continuousOn_const.prodMk continuousOn_id)
          fun ξ hξ ↦ ⟨hx, ⟨hξ.1, hξ.2.trans hx.2⟩⟩
      have hinner_cont : Continuous (fun ξ ↦ ∫ s in (0 : ℝ)..ξ, ⟪kExt ξ s, uExt s⟫_ℝ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (hkExtU.inner (huExt.comp continuous_snd)) continuous_id
      have hi1 : IntervalIntegrable (fun ξ ↦ lTilde x ξ * β ξ) volume 0 x :=
        (hlx.mul hβ_cont.continuousOn).intervalIntegrable_of_Icc hx.1
      have hi2 : IntervalIntegrable
          (fun ξ ↦ ∫ s in (0 : ℝ)..ξ, lTilde x ξ * ⟪kExt ξ s, uExt s⟫_ℝ) volume 0 x :=
        ((hlx.mul hinner_cont.continuousOn).congr fun ξ _ ↦
          intervalIntegral.integral_const_mul _ _).intervalIntegrable_of_Icc hx.1
      rw [hcongr, intervalIntegral.integral_add hi1 hi2]
    have hswap : (∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..ξ, lTilde x ξ * ⟪kExt ξ s, uExt s⟫_ℝ) =
        ∫ s in (0 : ℝ)..x, ∫ ξ in s..x, lTilde x ξ * ⟪kExt ξ s, uExt s⟫_ℝ := by
      refine intervalIntegral_triangular_swap_zero hx.1 _ ?_
      have hlx : ContinuousOn (fun p : ℝ × ℝ ↦ lTilde x p.1) (Icc 0 x ×ˢ Icc 0 x) :=
        hlTilde_cont_sq.comp (continuousOn_const.prodMk continuousOn_fst)
          fun p hp ↦ ⟨hx, ⟨hp.1.1, hp.1.2.trans hx.2⟩⟩
      exact hlx.mul (hkExtU.inner (huExt.comp continuous_snd)).continuousOn
    have hinner_pull : ∀ ξ ∈ uIcc 0 x,
        (∫ s in ξ..x, lTilde x s * ⟪kExt s ξ, uExt ξ⟫_ℝ) =
          ⟪∫ s in ξ..x, lTilde x s • kExt s ξ, uExt ξ⟫_ℝ := by
      intro ξ hξ
      have hξ_icc : ξ ∈ Icc 0 x := uIcc_of_le hx.1 ▸ hξ
      have hls : ContinuousOn (fun s ↦ lTilde x s) (Icc ξ x) :=
        hlTilde_cont_sq.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨hx, ⟨hξ_icc.1.trans hs.1, hs.2.trans hx.2⟩⟩
      have hint_s : IntervalIntegrable (fun s ↦ lTilde x s • kExt s ξ) volume ξ x :=
        (hls.smul (hkExtU.comp (Continuous.prodMk_left ξ)).continuousOn).intervalIntegrable_of_Icc
          hξ_icc.2
      have hcomp := (innerSL ℝ (uExt ξ)).intervalIntegral_comp_comm hint_s
      have hcongr_in : (∫ s in ξ..x, lTilde x s * ⟪kExt s ξ, uExt ξ⟫_ℝ) =
          ∫ s in ξ..x, (innerSL ℝ (uExt ξ)) (lTilde x s • kExt s ξ) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
      rw [hcongr_in, hcomp, innerSL_apply_apply, real_inner_comm]
    have hβ_restrict : ∀ ξ ∈ Icc 0 x,
        β ξ = v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s) := by
      intro ξ hξ
      have hξ1 : ξ ∈ unitIcc := ⟨hξ.1, hξ.2.trans hx.2⟩
      dsimp [β]
      rw [hvExt_eq ξ hξ1]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hξ.1] at hs
      have hs1 : s ∈ unitIcc := ⟨hs.1, hs.2.trans hξ1.2⟩
      have hξs : (ξ, s) ∈ triDomain := ⟨hs.1, hs.2, hξ1.2⟩
      have hk1 : kExt ξ s = k ξ s := hkExt_eq (ξ, s) hξs
      have hkT1 : kTildeExt ξ s = kTilde ξ s := hkTildeExt_eq (ξ, s) hξs
      rw [hk1, hkT1, huExt_eq s hs1, hvExt_eq s hs1]
    have hcomb : (∫ ξ in (0 : ℝ)..x, ⟪kExt x ξ, uExt ξ⟫_ℝ) +
        ((∫ ξ in (0 : ℝ)..x, lTilde x ξ * β ξ) +
          ∫ ξ in (0 : ℝ)..x, ∫ s in ξ..x, lTilde x s * ⟪kExt s ξ, uExt ξ⟫_ℝ) =
        ∫ ξ in (0 : ℝ)..x, (⟪l x ξ, u ξ⟫_ℝ +
          lTilde x ξ * (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s))) := by
      have hi_a : IntervalIntegrable (fun ξ ↦ ⟪kExt x ξ, uExt ξ⟫_ℝ) volume 0 x :=
        ((hkExtU.comp (Continuous.prodMk_right x)).inner huExt).intervalIntegrable _ _
      have hi_b : IntervalIntegrable (fun ξ ↦ lTilde x ξ * β ξ) volume 0 x := by
        have hlx : ContinuousOn (fun ξ ↦ lTilde x ξ) (Icc 0 x) :=
          hlTilde_cont_sq.comp (continuousOn_const.prodMk continuousOn_id)
            fun ξ hξ ↦ ⟨hx, ⟨hξ.1, hξ.2.trans hx.2⟩⟩
        exact (hlx.mul hβ_cont.continuousOn).intervalIntegrable_of_Icc hx.1
      have hi_c : IntervalIntegrable
          (fun ξ ↦ ∫ s in ξ..x, lTilde x s * ⟪kExt s ξ, uExt ξ⟫_ℝ) volume 0 x := by
        have hpar := continuous_parametric_intervalIntegral
          (fun y ξ s ↦ lTildeExt y s * ⟪kExt s ξ, uExt ξ⟫_ℝ)
          ((hlTildeExtU.comp (by fun_prop)).mul
            ((hkExtU.comp (by fun_prop)).inner (huExt.comp (by fun_prop))))
        refine ((hpar.comp (Continuous.prodMk_right x)).continuousOn.congr
          fun ξ hξ ↦ ?_).intervalIntegrable_of_Icc hx.1
        dsimp only [Function.comp_def]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hξ.2] at hs
        have hlt : lTildeExt x s = lTilde x s :=
          hlTildeExt_eq (x, s) ⟨hξ.1.trans hs.1, hs.2, hx.2⟩
        rw [hlt]
      rw [← intervalIntegral.integral_add hi_b hi_c,
        ← intervalIntegral.integral_add hi_a (hi_b.add hi_c)]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hx.1] at hξ
      have hξ1 : ξ ∈ unitIcc := ⟨hξ.1, hξ.2.trans hx.2⟩
      rw [hinner_pull ξ (Icc_subset_uIcc hξ), hβ_restrict ξ hξ, huExt_eq ξ hξ1]
      dsimp [l]
      rw [inner_add_left]
      ring
    have hcomb_eval : v x =
        (v x - ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ)) +
          ((∫ ξ in (0 : ℝ)..x, ⟪kExt x ξ, uExt ξ⟫_ℝ) +
            ((∫ ξ in (0 : ℝ)..x, lTilde x ξ * β ξ) +
              ∫ ξ in (0 : ℝ)..x, ∫ s in ξ..x, lTilde x s * ⟪kExt s ξ, uExt ξ⟫_ℝ)) := by
      have hβx := hβ_restrict x ⟨hx.1, le_rfl⟩
      have hvx : v x = vExt x := (hvExt_eq x hx).symm
      conv_lhs =>
        rw [hvx, hrep']
        dsimp only [Γ]
        rw [hsplit, hswap, hβx]
      ring
    exact hcomb_eval.trans <|
      congrArg
        (fun z ↦ (v x - ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ)) + z)
        hcomb
  refine ⟨l, lTilde, hl_cont, hlTilde_cont, hinv_id, ?_⟩
  -- Uniqueness on triDomain
  intro l' lTilde' hl' hlTilde' hinv'
  have hdiff : ∀ (u : ℝ → E) (v : ℝ → ℝ), ContinuousOn u unitIcc → ContinuousOn v unitIcc →
      ∀ x ∈ unitIcc,
        ∫ ξ in (0 : ℝ)..x, (⟪l' x ξ - l x ξ, u ξ⟫_ℝ +
          (lTilde' x ξ - lTilde x ξ) *
            (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s))) = 0 := by
    intro u v hu hv x hx
    have h1 := hinv' u v hu hv x hx
    have h0 := hinv_id u v hu hv x hx
    have hsub_eq :
        (∫ ξ in (0 : ℝ)..x, (⟪l' x ξ, u ξ⟫_ℝ +
          lTilde' x ξ * (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s)))) -
        (∫ ξ in (0 : ℝ)..x, (⟪l x ξ, u ξ⟫_ℝ +
          lTilde x ξ * (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s)))) = 0 := by
      linarith
    obtain ⟨uExt, huExt, huExt_eq⟩ := exists_extension_unitIcc hu
    obtain ⟨vExt, hvExt, hvExt_eq⟩ := exists_extension_unitIcc hv
    have hβ_cont : ContinuousOn
        (fun ξ ↦ v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s)) (Icc 0 x) := by
      have hpar : Continuous (fun ξ ↦
          vExt ξ - ∫ s in (0 : ℝ)..ξ, (⟪kExt ξ s, uExt s⟫_ℝ + kTildeExt ξ s * vExt s)) :=
        hvExt.sub (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          ((hkExtU.inner (huExt.comp continuous_snd)).add
            (hkTildeExtU.mul (hvExt.comp continuous_snd))) continuous_id)
      refine hpar.continuousOn.congr fun ξ hξ ↦ ?_
      have hξ1 : ξ ∈ unitIcc := ⟨hξ.1, hξ.2.trans hx.2⟩
      dsimp only
      rw [hvExt_eq ξ hξ1]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hξ.1] at hs
      have hs1 : s ∈ unitIcc := ⟨hs.1, hs.2.trans hξ1.2⟩
      have hξs : (ξ, s) ∈ triDomain := ⟨hs.1, hs.2, hξ1.2⟩
      have hk1 : kExt ξ s = k ξ s := hkExt_eq (ξ, s) hξs
      have hkT1 : kTildeExt ξ s = kTilde ξ s := hkTildeExt_eq (ξ, s) hξs
      rw [hk1, hkT1, huExt_eq s hs1, hvExt_eq s hs1]
    have hl'_x : ContinuousOn (fun ξ ↦ l' x ξ) (Icc 0 x) :=
      hl'.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
    have hl_x : ContinuousOn (fun ξ ↦ l x ξ) (Icc 0 x) :=
      hl_cont.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
    have hlT'_x : ContinuousOn (fun ξ ↦ lTilde' x ξ) (Icc 0 x) :=
      hlTilde'.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
    have hlT_x : ContinuousOn (fun ξ ↦ lTilde x ξ) (Icc 0 x) :=
      hlTilde_cont.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
    have hu_x : ContinuousOn u (Icc 0 x) := hu.mono (Icc_subset_Icc_right hx.2)
    have hsplit_sub :
        (∫ ξ in (0 : ℝ)..x, (⟪l' x ξ - l x ξ, u ξ⟫_ℝ +
          (lTilde' x ξ - lTilde x ξ) *
            (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s)))) =
        (∫ ξ in (0 : ℝ)..x, (⟪l' x ξ, u ξ⟫_ℝ +
          lTilde' x ξ * (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s)))) -
        (∫ ξ in (0 : ℝ)..x, (⟪l x ξ, u ξ⟫_ℝ +
          lTilde x ξ * (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s)))) := by
      have hi1 : IntervalIntegrable
          (fun ξ ↦ ⟪l' x ξ, u ξ⟫_ℝ +
            lTilde' x ξ * (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s)))
          volume 0 x :=
        ((hl'_x.inner hu_x).add (hlT'_x.mul hβ_cont)).intervalIntegrable_of_Icc hx.1
      have hi2 : IntervalIntegrable
          (fun ξ ↦ ⟪l x ξ, u ξ⟫_ℝ +
            lTilde x ξ * (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, u s⟫_ℝ + kTilde ξ s * v s)))
          volume 0 x :=
        ((hl_x.inner hu_x).add (hlT_x.mul hβ_cont)).intervalIntegrable_of_Icc hx.1
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [inner_sub_left]
      ring
    rw [hsplit_sub, hsub_eq]
  -- Step 1: lTilde' = lTilde on triDomain
  obtain ⟨lTildeExt'U, hlTildeExt'U, hlTildeExt'_eq⟩ := exists_extension_triDomain hlTilde'
  have hlTilde_eq : ∀ p ∈ triDomain, lTilde' p.1 p.2 = lTilde p.1 p.2 := by
    have hpos : ∀ x ∈ unitIcc, 0 < x → ∀ ξ ∈ Icc 0 x, lTilde' x ξ = lTilde x ξ := by
      intro x hx hx0
      let φ : ℝ → ℝ := fun ξ ↦ lTildeExt'U (x, ξ) - lTildeExtU (x, ξ)
      have hφ_cont : Continuous φ :=
        (hlTildeExt'U.comp (Continuous.prodMk_right x)).sub
          (hlTildeExtU.comp (Continuous.prodMk_right x))
      have hφ : ContinuousOn φ unitIcc := hφ_cont.continuousOn
      obtain ⟨v, hv_sol, _⟩ :=
        MeasureTheory.exists_isVolterraSecondKindSolutionOn_and_eqOn zero_le_one hK_cont hφ
      have h0 := hdiff 0 v continuousOn_const hv_sol.1 x hx
      have hint_φ : ∫ ξ in (0 : ℝ)..x, (φ ξ) ^ 2 = 0 := by
        have heq_int : (∫ ξ in (0 : ℝ)..x, (φ ξ) ^ 2) =
            ∫ ξ in (0 : ℝ)..x, (⟪l' x ξ - l x ξ, (0 : ℝ → E) ξ⟫_ℝ +
              (lTilde' x ξ - lTilde x ξ) *
                (v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, (0 : ℝ → E) s⟫_ℝ + kTilde ξ s * v s))) := by
          refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
          rw [uIcc_of_le hx.1] at hξ
          have hξ1 : ξ ∈ unitIcc := ⟨hξ.1, hξ.2.trans hx.2⟩
          have hxξ : (x, ξ) ∈ triDomain := ⟨hξ.1, hξ.2, hx.2⟩
          have hβ_eq : v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, (0 : ℝ → E) s⟫_ℝ + kTilde ξ s * v s) =
              φ ξ := by
            have hv := hv_sol.2 ξ hξ1
            rw [MeasureTheory.volterraOp_apply] at hv
            have hv_zero :
                v ξ - ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, (0 : ℝ → E) s⟫_ℝ + kTilde ξ s * v s) =
                  v ξ - ∫ s in (0 : ℝ)..ξ, K_op ξ s (v s) := by
              congr 1
              refine intervalIntegral.integral_congr fun s hs ↦ ?_
              rw [uIcc_of_le hξ.1] at hs
              have hK_val : K_op ξ s (v s) = kTilde ξ s * v s := by
                change (kTildeExtU (ξ, s) • ContinuousLinearMap.id ℝ ℝ) (v s) = kTilde ξ s * v s
                rw [hkTildeExt_eq (ξ, s) ⟨hs.1, hs.2, hξ1.2⟩]
                simp [smul_eq_mul]
              simp only [Pi.zero_apply, inner_zero_right, zero_add, hK_val]
            rw [hv_zero, hv]
          rw [hβ_eq]
          simp only [Pi.zero_apply, inner_zero_right, zero_add]
          dsimp only [φ]
          rw [hlTildeExt'_eq (x, ξ) hxξ, hlTildeExt_eq (x, ξ) hxξ, sq]
        rw [heq_int, h0]
      have hsub : Icc 0 x ⊆ unitIcc := Icc_subset_Icc_right hx.2
      have hcont_sq : ContinuousOn (fun ξ ↦ (φ ξ) ^ 2) (Icc 0 x) := (hφ.mono hsub).pow 2
      have hiff := intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ξ ↦ sq_nonneg (φ ξ))
        (hcont_sq.intervalIntegrable_of_Icc (μ := volume) hx0.le)
      have hae : (fun ξ ↦ (φ ξ) ^ 2) =ᵐ[volume.restrict (Ioc 0 x)] (fun _ ↦ (0 : ℝ)) := by
        simpa [min_eq_left hx0.le, max_eq_right hx0.le, Pi.zero_def] using hiff.1 hint_φ
      have hopen : EqOn (fun ξ ↦ (φ ξ) ^ 2) (fun _ ↦ (0 : ℝ)) (Ioo 0 x) :=
        MeasureTheory.Measure.eqOn_of_ae_eq
          (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae)
          (hcont_sq.mono Ioo_subset_Icc_self) continuousOn_const
          (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
      have hcl : Icc 0 x ⊆ closure (Ioo (0 : ℝ) x) := by rw [closure_Ioo hx0.ne]
      intro ξ hξ
      have hsq0 : (φ ξ) ^ 2 = 0 :=
        hopen.closure (hφ_cont.pow 2) continuous_const (hcl hξ)
      have hφ0 : φ ξ = 0 := sq_eq_zero_iff.1 hsq0
      have hxξ : (x, ξ) ∈ triDomain := ⟨hξ.1, hξ.2, hx.2⟩
      dsimp only [φ] at hφ0
      rw [hlTildeExt'_eq (x, ξ) hxξ, hlTildeExt_eq (x, ξ) hxξ] at hφ0
      exact sub_eq_zero.1 hφ0
    rintro ⟨x, ξ⟩ ⟨h0, hξx, hx1⟩
    rcases eq_or_lt_of_le (h0.trans hξx) with hx0 | hxpos
    · have hξ0 : ξ = 0 := le_antisymm (hx0 ▸ hξx) h0
      subst hx0 hξ0
      have hzero_on : EqOn (fun p : ℝ × ℝ ↦ lTildeExt'U p - lTildeExtU p) (fun _ ↦ (0 : ℝ))
          ((fun t : ℝ ↦ (t, (0 : ℝ))) '' Ioc 0 1) := by
        rintro _ ⟨t, ht, rfl⟩
        have ht0 : (t, (0 : ℝ)) ∈ triDomain := ⟨le_rfl, ht.1.le, ht.2⟩
        change lTildeExt'U (t, 0) - lTildeExtU (t, 0) = 0
        rw [hlTildeExt'_eq (t, 0) ht0, hlTildeExt_eq (t, 0) ht0]
        exact sub_eq_zero.2 (hpos t ⟨ht.1.le, ht.2⟩ ht.1 0 ⟨le_rfl, ht.1.le⟩)
      have hmem_cl : ((0 : ℝ), (0 : ℝ)) ∈ closure ((fun t : ℝ ↦ (t, (0 : ℝ))) '' Ioc 0 1) := by
        have hcl0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
          rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.2 zero_le_one
        exact mem_closure_image (Continuous.prodMk_left (0 : ℝ)).continuousAt hcl0
      have h00 := hzero_on.closure (hlTildeExt'U.sub hlTildeExtU) continuous_const hmem_cl
      have hmem00 : ((0 : ℝ), (0 : ℝ)) ∈ triDomain := ⟨le_rfl, le_rfl, zero_le_one⟩
      change lTildeExt'U (0, 0) - lTildeExtU (0, 0) = 0 at h00
      rw [hlTildeExt'_eq (0, 0) hmem00, hlTildeExt_eq (0, 0) hmem00] at h00
      exact sub_eq_zero.1 h00
    · exact hpos x ⟨h0.trans hξx, hx1⟩ hxpos ξ ⟨h0, hξx⟩
  -- Step 2: l' = l on triDomain
  obtain ⟨lExt'U, hlExt'U, hlExt'_eq⟩ := exists_extension_triDomain hl'
  obtain ⟨lExtU, hlExtU, hlExt_eq⟩ := exists_extension_triDomain hl_cont
  have hl_eq : ∀ p ∈ triDomain, l' p.1 p.2 = l p.1 p.2 := by
    have hpos : ∀ x ∈ unitIcc, 0 < x → ∀ ξ ∈ Icc 0 x, l' x ξ = l x ξ := by
      intro x hx hx0
      let ψ : ℝ → E := fun ξ ↦ lExt'U (x, ξ) - lExtU (x, ξ)
      have hψ_cont : Continuous ψ :=
        (hlExt'U.comp (Continuous.prodMk_right x)).sub (hlExtU.comp (Continuous.prodMk_right x))
      have hψ : ContinuousOn ψ unitIcc := hψ_cont.continuousOn
      have h0 := hdiff ψ 0 hψ continuousOn_const x hx
      have hint_ψ : ∫ ξ in (0 : ℝ)..x, ‖ψ ξ‖ ^ 2 = 0 := by
        have heq_int : (∫ ξ in (0 : ℝ)..x, ‖ψ ξ‖ ^ 2) =
            ∫ ξ in (0 : ℝ)..x, (⟪l' x ξ - l x ξ, ψ ξ⟫_ℝ +
              (lTilde' x ξ - lTilde x ξ) *
                ((0 : ℝ → ℝ) ξ -
                  ∫ s in (0 : ℝ)..ξ, (⟪k ξ s, ψ s⟫_ℝ + kTilde ξ s * (0 : ℝ → ℝ) s))) := by
          refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
          rw [uIcc_of_le hx.1] at hξ
          have hxξ : (x, ξ) ∈ triDomain := ⟨hξ.1, hξ.2, hx.2⟩
          rw [hlTilde_eq (x, ξ) hxξ, sub_self, zero_mul, add_zero]
          dsimp only [ψ]
          rw [hlExt'_eq (x, ξ) hxξ, hlExt_eq (x, ξ) hxξ, real_inner_self_eq_norm_sq]
        rw [heq_int, h0]
      have hsub : Icc 0 x ⊆ unitIcc := Icc_subset_Icc_right hx.2
      have hcont_sq : ContinuousOn (fun ξ ↦ ‖ψ ξ‖ ^ 2) (Icc 0 x) := (hψ.mono hsub).norm.pow 2
      have hiff := intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ξ ↦ sq_nonneg ‖ψ ξ‖)
        (hcont_sq.intervalIntegrable_of_Icc (μ := volume) hx0.le)
      have hae : (fun ξ ↦ ‖ψ ξ‖ ^ 2) =ᵐ[volume.restrict (Ioc 0 x)] (fun _ ↦ (0 : ℝ)) := by
        simpa [min_eq_left hx0.le, max_eq_right hx0.le, Pi.zero_def] using hiff.1 hint_ψ
      have hopen : EqOn (fun ξ ↦ ‖ψ ξ‖ ^ 2) (fun _ ↦ (0 : ℝ)) (Ioo 0 x) :=
        MeasureTheory.Measure.eqOn_of_ae_eq
          (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae)
          (hcont_sq.mono Ioo_subset_Icc_self) continuousOn_const
          (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
      have hcl : Icc 0 x ⊆ closure (Ioo (0 : ℝ) x) := by rw [closure_Ioo hx0.ne]
      intro ξ hξ
      have hsq0 : ‖ψ ξ‖ ^ 2 = 0 :=
        hopen.closure (hψ_cont.norm.pow 2) continuous_const (hcl hξ)
      have hψ0 : ψ ξ = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
      have hxξ : (x, ξ) ∈ triDomain := ⟨hξ.1, hξ.2, hx.2⟩
      dsimp only [ψ] at hψ0
      rw [hlExt'_eq (x, ξ) hxξ, hlExt_eq (x, ξ) hxξ] at hψ0
      exact sub_eq_zero.1 hψ0
    rintro ⟨x, ξ⟩ ⟨h0, hξx, hx1⟩
    rcases eq_or_lt_of_le (h0.trans hξx) with hx0 | hxpos
    · have hξ0 : ξ = 0 := le_antisymm (hx0 ▸ hξx) h0
      subst hx0 hξ0
      have hzero_on : EqOn (fun p : ℝ × ℝ ↦ lExt'U p - lExtU p) (fun _ ↦ (0 : E))
          ((fun t : ℝ ↦ (t, (0 : ℝ))) '' Ioc 0 1) := by
        rintro _ ⟨t, ht, rfl⟩
        have ht0 : (t, (0 : ℝ)) ∈ triDomain := ⟨le_rfl, ht.1.le, ht.2⟩
        change lExt'U (t, 0) - lExtU (t, 0) = 0
        rw [hlExt'_eq (t, 0) ht0, hlExt_eq (t, 0) ht0]
        exact sub_eq_zero.2 (hpos t ⟨ht.1.le, ht.2⟩ ht.1 0 ⟨le_rfl, ht.1.le⟩)
      have hmem_cl : ((0 : ℝ), (0 : ℝ)) ∈ closure ((fun t : ℝ ↦ (t, (0 : ℝ))) '' Ioc 0 1) := by
        have hcl0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
          rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.2 zero_le_one
        exact mem_closure_image (Continuous.prodMk_left (0 : ℝ)).continuousAt hcl0
      have h00 := hzero_on.closure (hlExt'U.sub hlExtU) continuous_const hmem_cl
      have hmem00 : ((0 : ℝ), (0 : ℝ)) ∈ triDomain := ⟨le_rfl, le_rfl, zero_le_one⟩
      change lExt'U (0, 0) - lExtU (0, 0) = 0 at h00
      rw [hlExt'_eq (0, 0) hmem00, hlExt_eq (0, 0) hmem00] at h00
      exact sub_eq_zero.1 h00
    · exact hpos x ⟨h0.trans hξx, hx1⟩ hxpos ξ ⟨h0, hξx⟩
  exact fun p hp ↦ ⟨hl_eq p hp, hlTilde_eq p hp⟩

end Papers.arxiv_2307_13195
