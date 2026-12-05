module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison theorems
   for affine curves with application to lattice point estimates", arXiv:2302.03809 (v1),
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 Ralph Howard, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.EquiaffineFrenet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Equiaffine Curve Preliminaries and the Sector Area Differential Equation

Foundational planar equiaffine geometry on arbitrary nontrivial intervals $I \subseteq \mathbb{R}$
for Ralph Howard, *"Shur type comparison theorems for affine curves with application to lattice
point estimates"* (`arXiv:2302.03809v1`, Section 1 and Section 2):

1. **Special affine motions**: `Affine.IsSpecialAffineMotion` ($\det M = 1$ on $\mathbb{R}^2$),
   equivalence structure (`Affine.IsSpecialAffineMotion.toAffineEquiv`), determinant-form
   preservation, and Lebesgue area preservation (`Affine.IsSpecialAffineMotion.measurePreserving`).
2. **Within-interval equiaffine invariants**: `Affine.affineWronskianOn`,
   `Affine.orientedAffineArcLength`, `Affine.IsAffineUnitSpeedOn`, `Affine.affineTangentOn`,
   `Affine.affineNormalOn`, `Affine.affineCurvatureOn`, equiaffine Frenet equations on nontrivial
   order-connected intervals, and **Theorem 2.1**
   (`Affine.existsUnique_specialAffineMotion_of_affineCurvatureOn_eq`,
   `Affine.exists_specialAffineMotion_of_affineCurvatureOn_eq`).
3. **Sector area and its third-order ODE**: `Affine.sectorConeMap`, `Affine.sectorAreaOn`, the
   double-integral Jacobian representation (`Affine.sectorAreaOn_eq_double_integral`), and
   **Theorem 2.2** (`Affine.sectorAreaOn_ode`: $A''' + \varkappa A' = \tfrac{1}{2}$, along with
   `Affine.sectorAreaOn_basepoint_init` for $p_0 = c(a)$).

## Main declarations

- `Affine.ordConnected_uniqueDiffOn`, `Affine.IsSpecialAffineMotion`,
  `Affine.IsSpecialAffineMotion.toAffineEquiv`, `Affine.IsSpecialAffineMotion.measurePreserving`,
  `Affine.IsSpecialAffineMotion.volume_image`.
- `Affine.affineWronskianOn`, `Affine.orientedAffineArcLength`, `Affine.IsAffineUnitSpeedOn`,
  `Affine.affineTangentOn`, `Affine.affineNormalOn`, `Affine.affineCurvatureOn`,
  `Affine.iteratedDerivWithin_three_eq_neg_affineCurvatureOn_smul`.
- `Affine.existsUnique_specialAffineMotion_of_affineCurvatureOn_eq`,
  `Affine.exists_specialAffineMotion_of_affineCurvatureOn_eq`.
- `Affine.sectorConeMap`, `Affine.sectorAreaOn`, `Affine.sectorAreaOn_eq_double_integral`,
  `Affine.sectorAreaOn_specialAffineMotion_comp`, `Affine.sectorAreaOn_ode`,
  `Affine.sectorAreaOn_basepoint_init`.

## Source correspondence

- `affine_lattice.tex`:
  - Section 1 (`\label{sec:intro}`, lines 196–198): `Affine.IsSpecialAffineMotion`.
  - Section 2 (`\label{sec:prelims}`, lines 326–375): `Affine.affineWronskianOn`,
    `Affine.orientedAffineArcLength`, `Affine.IsAffineUnitSpeedOn`, `Affine.affineTangentOn`,
    `Affine.affineNormalOn`, `Affine.affineCurvatureOn`,
    `Affine.planarDetForm_derivWithin_iteratedDerivWithin_three_eq_zero`,
    `Affine.iteratedDerivWithin_three_eq_neg_affineCurvatureOn_smul`.
  - Theorem 2.1 (`\label{thm:unq}`, lines 377–383):
    `Affine.existsUnique_specialAffineMotion_of_affineCurvatureOn_eq`,
    `Affine.exists_specialAffineMotion_of_affineCurvatureOn_eq`.
  - Equations `\eqref{A=int_f}`–`\eqref{A'''}` and Theorem 2.2 (`\label{thm:A_ode}`,
    lines 394–476): `Affine.sectorConeMap`, `Affine.sectorAreaOn`,
    `Affine.sectorAreaOn_eq_double_integral`, `Affine.derivWithin_sectorAreaOn`,
    `Affine.iteratedDerivWithin_two_sectorAreaOn`,
    `Affine.iteratedDerivWithin_three_sectorAreaOn`, `Affine.sectorAreaOn_ode`,
    `Affine.sectorAreaOn_basepoint_init`.
-/

public section

open Set MeasureTheory Filter Affine
open scoped Matrix Topology

namespace Papers.arxiv_2302_03809

section IntervalCalculusHelpers

/-- Any nontrivial order-connected subset $I \subseteq \mathbb{R}$ has unique within-set
derivatives (`UniqueDiffOn ℝ I`). -/
theorem ordConnected_uniqueDiffOn {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial) :
    UniqueDiffOn ℝ I := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hne.exists_ne x
  exact (uniqueDiffOn_uIcc hxy.symm x left_mem_uIcc).mono (hI.uIcc_subset hx hy)

private lemma finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
  finrank_euclideanSpace_fin

private lemma planarDetForm_swap (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDetForm ![v, u] = -planarDetForm ![u, v] := by
  simp only [planarDetForm_apply]
  ring

private lemma planarDetForm_self (u : EuclideanSpace ℝ (Fin 2)) :
    planarDetForm ![u, u] = 0 := by
  simp only [planarDetForm_apply]
  ring

private lemma iteratedDerivWithin_subset_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : ℝ → E} {J I : Set ℝ} (hJI : J ⊆ I) (hJ : UniqueDiffOn ℝ J)
    (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ n f I) {x : ℝ} (hx : x ∈ J) :
    iteratedDerivWithin n f J x = iteratedDerivWithin n f I x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset hJI hJ hI hf hx]

private lemma derivWithin_subset_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {J I : Set ℝ} (hJI : J ⊆ I) (hJ : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ 1 f I) {x : ℝ} (hx : x ∈ J) :
    derivWithin f J x = derivWithin f I x :=
  (((hf.differentiableOn one_ne_zero) x (hJI hx)).hasDerivWithinAt.mono hJI).derivWithin (hJ x hx)

private lemma hasDerivWithinAt_iteratedDerivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n m : ℕ} {f : ℝ → E} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ n f I) (hmn : m + 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (iteratedDerivWithin m f I) (iteratedDerivWithin (m + 1) f I x) I x := by
  rw [iteratedDerivWithin_succ]
  have hlt : (m : WithTop ℕ∞) < n := by exact_mod_cast Nat.lt_of_succ_le hmn
  exact (hf.differentiableOn_iteratedDerivWithin hlt hI x hx).hasDerivWithinAt

private lemma hasDerivWithinAt_planarDetForm {f g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' g' : EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f f' I s) (hg : HasDerivWithinAt g g' I s) :
    HasDerivWithinAt (fun t ↦ planarDetForm ![f t, g t])
      (planarDetForm ![f s, g'] + planarDetForm ![f', g s]) I s := by
  simpa only [alternatingTwoFormToCLM_apply] using
    (alternatingTwoFormToCLM planarDetForm).hasDerivWithinAt_of_bilinear hf hg

private lemma contDiffOn_planarDetForm {n : WithTop ℕ∞} {f g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hf : ContDiffOn ℝ n f I) (hg : ContDiffOn ℝ n g I) :
    ContDiffOn ℝ n (fun t ↦ planarDetForm ![f t, g t]) I := by
  have hclm : ContDiffOn ℝ n (fun t ↦ alternatingTwoFormToCLM planarDetForm (f t) (g t)) I :=
    ((alternatingTwoFormToCLM planarDetForm).contDiff.comp_contDiffOn hf).clm_apply hg
  simpa only [alternatingTwoFormToCLM_apply] using hclm

private lemma contDiffOn_affineMap_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V →ᵃ[ℝ] W) {n : WithTop ℕ∞} {c : ℝ → V} {I : Set ℝ} (hc : ContDiffOn ℝ n c I) :
    ContDiffOn ℝ n (A ∘ c) I := by
  have hA : ContDiff ℝ n (A : V → W) := by
    rw [A.decomp]
    exact A.linear.toContinuousLinearMap.contDiff.add contDiff_const
  exact hA.comp_contDiffOn hc

private lemma derivWithin_affineMap_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V →ᵃ[ℝ] W) {c : ℝ → V} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hc : DifferentiableOn ℝ c I) {s : ℝ} (hs : s ∈ I) :
    derivWithin (A ∘ c) I s = A.linear (derivWithin c I s) := by
  have hdecomp : A ∘ c = fun t ↦ A.linear.toContinuousLinearMap (c t) + A 0 :=
    funext fun t ↦ congr_fun A.decomp (c t)
  rw [hdecomp]
  exact ((A.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
    (hc s hs).hasDerivWithinAt).add_const (A 0)).derivWithin (hI s hs)

private lemma iteratedDerivWithin_affineMap_comp {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V →ᵃ[ℝ] W) {n : ℕ} (hn : 1 ≤ n) {c : ℝ → V} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hc : ContDiffOn ℝ n c I) {s : ℝ} (hs : s ∈ I) :
    iteratedDerivWithin n (A ∘ c) I s = A.linear (iteratedDerivWithin n c I s) := by
  have hall : ∀ (m : ℕ), ContDiffOn ℝ (m + 1 : ℕ) c I →
      ∀ t ∈ I, iteratedDerivWithin (m + 1) (A ∘ c) I t =
        A.linear (iteratedDerivWithin (m + 1) c I t) := by
    intro m
    induction m with
    | zero =>
      intro hcm t ht
      simp only [zero_add, iteratedDerivWithin_one]
      exact derivWithin_affineMap_comp A hI (hcm.differentiableOn one_ne_zero) ht
    | succ m ih =>
      intro hcm t ht
      have hcm_le : ContDiffOn ℝ (m + 1 : ℕ) c I :=
        hcm.of_le (by exact_mod_cast Nat.le_succ (m + 1))
      have heq : Set.EqOn (iteratedDerivWithin (m + 1) (A ∘ c) I)
          (fun u ↦ A.linear.toContinuousLinearMap (iteratedDerivWithin (m + 1) c I u)) I :=
        fun u hu ↦ ih hcm_le u hu
      rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq ht)]
      have hd := hasDerivWithinAt_iteratedDerivWithin hI hcm (le_refl (m + 1 + 1)) ht
      exact (A.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin
        (hI t ht)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hall k hc s hs

private lemma accPt_preimage_addRight (I : Set ℝ) (s₀ s : ℝ) :
    AccPt s (𝓟 ((· + s₀) ⁻¹' I)) ↔ AccPt (s + s₀) (𝓟 I) := by
  simp only [accPt_iff_nhds]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · have hU' : (· + s₀) ⁻¹' U ∈ 𝓝 s := (continuous_id.add continuous_const).continuousAt hU
    obtain ⟨y, ⟨hyU, hyI⟩, hyne⟩ := h _ hU'
    exact ⟨y + s₀, ⟨hyU, hyI⟩, fun heq ↦ hyne (add_right_cancel heq)⟩
  · have hU' : (· - s₀) ⁻¹' U ∈ 𝓝 (s + s₀) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x - s₀) (s + s₀) :=
        (continuous_id.sub continuous_const).continuousAt
      exact hc (by simpa [add_sub_cancel_right] using hU)
    obtain ⟨y, ⟨hyU, hyI⟩, hyne⟩ := h _ hU'
    refine ⟨y - s₀, ⟨hyU, ?_⟩, fun heq ↦ hyne (by linarith)⟩
    simpa [sub_add_cancel] using hyI

private lemma derivWithin_comp_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ → E) (I : Set ℝ) (s₀ s : ℝ) :
    derivWithin (fun t ↦ c (t + s₀)) ((· + s₀) ⁻¹' I) s = derivWithin c I (s + s₀) := by
  by_cases hacc : AccPt s (𝓟 ((· + s₀) ⁻¹' I))
  · by_cases hdiff : DifferentiableWithinAt ℝ c I (s + s₀)
    · have h1 : HasDerivWithinAt (fun t : ℝ ↦ t + s₀) 1 ((· + s₀) ⁻¹' I) s :=
        ((hasDerivAt_id' s).add_const s₀).hasDerivWithinAt
      have hcomp := hdiff.hasDerivWithinAt.scomp s h1 (fun _ ht ↦ ht)
      rw [one_smul] at hcomp
      exact hcomp.derivWithin hacc.uniqueDiffWithinAt
    · have hdiff' : ¬ DifferentiableWithinAt ℝ (fun t ↦ c (t + s₀)) ((· + s₀) ⁻¹' I) s := by
        intro hd
        apply hdiff
        have h1 : HasDerivWithinAt (fun u : ℝ ↦ u - s₀) 1 I (s + s₀) :=
          ((hasDerivAt_id' (s + s₀)).sub_const s₀).hasDerivWithinAt
        have hmaps : MapsTo (fun u : ℝ ↦ u - s₀) I ((· + s₀) ⁻¹' I) := by
          intro u hu; simpa [sub_add_cancel] using hu
        have hd_at : DifferentiableWithinAt ℝ (fun t ↦ c (t + s₀)) ((· + s₀) ⁻¹' I)
            ((s + s₀) - s₀) := by simpa [add_sub_cancel_right] using hd
        exact (hd_at.hasDerivWithinAt.scomp (s + s₀) h1 hmaps).differentiableWithinAt.congr
          (fun u _ ↦ by dsimp; rw [sub_add_cancel]) (by dsimp; rw [sub_add_cancel])
      rw [derivWithin_zero_of_not_differentiableWithinAt hdiff',
        derivWithin_zero_of_not_differentiableWithinAt hdiff]
  · have hacc' : ¬ AccPt (s + s₀) (𝓟 I) :=
      fun ha ↦ hacc ((accPt_preimage_addRight I s₀ s).mpr ha)
    rw [derivWithin_zero_of_not_accPt hacc, derivWithin_zero_of_not_accPt hacc']

private lemma iteratedDerivWithin_comp_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (c : ℝ → E) (I : Set ℝ) (s₀ s : ℝ) :
    iteratedDerivWithin n (fun t ↦ c (t + s₀)) ((· + s₀) ⁻¹' I) s =
      iteratedDerivWithin n c I (s + s₀) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hfun : iteratedDerivWithin n (fun t ↦ c (t + s₀)) ((· + s₀) ⁻¹' I) =
        fun t ↦ iteratedDerivWithin n c I (t + s₀) := funext ih
    rw [hfun, derivWithin_comp_shift]

private lemma exists_closed_subinterval_nhdsWithin {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nontrivial) {a s : ℝ} (ha : a ∈ I) (hs : s ∈ I) :
    ∃ c d : ℝ, c ∈ I ∧ d ∈ I ∧ a ∈ Icc c d ∧ s ∈ Icc c d ∧ Icc c d ⊆ I ∧ Icc c d ∈ 𝓝[I] s := by
  by_cases hleft : ∃ y₁ ∈ I, y₁ < s
  · obtain ⟨y₁, hy₁, hy₁s⟩ := hleft
    by_cases hright : ∃ y₂ ∈ I, s < y₂
    · obtain ⟨y₂, hy₂, hsy₂⟩ := hright
      refine ⟨min a y₁, max a y₂, ?_, ?_, ⟨min_le_left _ _, le_max_left _ _⟩,
        ⟨(min_le_right _ _).trans hy₁s.le, hsy₂.le.trans (le_max_right _ _)⟩, ?_, ?_⟩
      · rcases min_choice a y₁ with h | h <;> rwa [h]
      · rcases max_choice a y₂ with h | h <;> rwa [h]
      · exact hI.out (by rcases min_choice a y₁ with h | h <;> rwa [h])
          (by rcases max_choice a y₂ with h | h <;> rwa [h])
      · exact nhdsWithin_le_nhds (Icc_mem_nhds ((min_le_right _ _).trans_lt hy₁s)
          (hsy₂.trans_le (le_max_right _ _)))
    · push Not at hright
      refine ⟨min a y₁, s, ?_, hs, ⟨min_le_left _ _, hright a ha⟩,
        ⟨(min_le_right _ _).trans hy₁s.le, le_rfl⟩, ?_, ?_⟩
      · rcases min_choice a y₁ with h | h <;> rwa [h]
      · exact hI.out (by rcases min_choice a y₁ with h | h <;> rwa [h]) hs
      · rw [mem_nhdsWithin]
        refine ⟨Ioi (min a y₁), isOpen_Ioi, (min_le_right _ _).trans_lt hy₁s, ?_⟩
        rintro z ⟨hz_gt, hzI⟩
        exact ⟨hz_gt.le, hright z hzI⟩
  · push Not at hleft
    obtain ⟨y, hyI, hys⟩ := hne.exists_ne s
    have hsy : s < y := lt_of_le_of_ne (hleft y hyI) hys.symm
    refine ⟨s, max a y, hs, ?_, ⟨hleft a ha, le_max_left _ _⟩,
      ⟨le_rfl, hsy.le.trans (le_max_right _ _)⟩, ?_, ?_⟩
    · rcases max_choice a y with h | h <;> rwa [h]
    · exact hI.out hs (by rcases max_choice a y with h | h <;> rwa [h])
    · rw [mem_nhdsWithin]
      refine ⟨Iio (max a y), isOpen_Iio, hsy.trans_le (le_max_right _ _), ?_⟩
      rintro z ⟨hz_lt, hzI⟩
      exact ⟨hleft z hzI, hz_lt.le⟩

private lemma hasDerivWithinAt_integral_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nontrivial) {f : ℝ → ℝ} (hf : ContinuousOn f I) {a s : ℝ} (ha : a ∈ I)
    (hs : s ∈ I) :
    HasDerivWithinAt (fun u ↦ ∫ σ in a..u, f σ) (f s) I s := by
  obtain ⟨c, d, _, _, ha_cd, hs_cd, hcd_sub, hcd_nhds⟩ :=
    exists_closed_subinterval_nhdsWithin hI hne ha hs
  have hcd_le : c ≤ d := ha_cd.1.trans ha_cd.2
  let clamp : ℝ → ℝ := fun t ↦ max c (min d t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t, clamp t ∈ I := fun t ↦
    hcd_sub ⟨le_max_left c _, max_le hcd_le (min_le_left d t)⟩
  have hclamp_id : ∀ t ∈ Icc c d, clamp t = t := fun t ht ↦ by
    dsimp [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let f_ext : ℝ → ℝ := f ∘ clamp
  have hf_ext_cont : Continuous f_ext := hf.comp_continuous hclamp_cont hclamp_mem
  have hd_ext : HasDerivWithinAt (fun u ↦ ∫ σ in a..u, f_ext σ) (f s) I s := by
    have h1 := (hf_ext_cont.integral_hasStrictDerivAt a s).hasDerivAt.hasDerivWithinAt (s := I)
    simpa only [f_ext, Function.comp_apply, hclamp_id s hs_cd] using h1
  refine hd_ext.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hcd_nhds] with u hu
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    have hσ_cd : σ ∈ Icc c d := (ordConnected_Icc.uIcc_subset ha_cd hu) hσ
    simp only [f_ext, Function.comp_apply, hclamp_id σ hσ_cd]
  · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    have hσ_cd : σ ∈ Icc c d := (ordConnected_Icc.uIcc_subset ha_cd hs_cd) hσ
    simp only [f_ext, Function.comp_apply, hclamp_id σ hσ_cd]

private lemma rpow_one_third_mul_cube {d W : ℝ} (hd : 0 ≤ d) :
    (d ^ 3 * W) ^ ((1 : ℝ) / 3) = d * W ^ ((1 : ℝ) / 3) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    rw [Real.zero_rpow (by positivity)]
  · rcases lt_trichotomy W 0 with hW_neg | rfl | hW_pos
    · have hprod_neg : d ^ 3 * W < 0 := mul_neg_of_pos_of_neg (pow_pos hd_pos 3) hW_neg
      rw [Real.rpow_def_of_neg hprod_neg, Real.rpow_def_of_neg hW_neg,
        Real.log_mul (pow_pos hd_pos 3).ne' hW_neg.ne, Real.log_pow, Nat.cast_ofNat,
        add_mul, Real.exp_add, show 3 * Real.log d * ((1 : ℝ) / 3) = Real.log d by ring,
        Real.exp_log hd_pos, mul_assoc]
    · simp only [mul_zero]
      rw [Real.zero_rpow (by positivity), mul_zero]
    · rw [Real.mul_rpow (pow_nonneg hd 3) hW_pos.le, ← Real.rpow_natCast d 3,
        ← Real.rpow_mul hd]
      norm_num

end IntervalCalculusHelpers

section SpecialAffineMotions

/-- A *special affine motion* of the Euclidean plane $\mathbb{R}^2$ is an affine map
$\varphi(v) = M v + b$ whose linear part satisfies $\det M = 1$ (Section 1, lines 196–198). -/
def IsSpecialAffineMotion
    (φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  LinearMap.det φ.linear = 1

/-- Definitional equality for `Affine.IsSpecialAffineMotion`. -/
lemma isSpecialAffineMotion_def
    (φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsSpecialAffineMotion φ = (LinearMap.det φ.linear = 1) := by rfl

/-- Characterization of `Affine.IsSpecialAffineMotion` by unit linear determinant. -/
@[simp, grind =] lemma isSpecialAffineMotion_iff
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} :
    IsSpecialAffineMotion φ ↔ LinearMap.det φ.linear = 1 := by rfl

/-- The identity affine map on $\mathbb{R}^2$ is a special affine motion. -/
theorem IsSpecialAffineMotion.id :
    IsSpecialAffineMotion (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  simp [IsSpecialAffineMotion]

/-- Special affine motions are closed under composition. -/
theorem IsSpecialAffineMotion.comp
    {φ ψ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) (hψ : IsSpecialAffineMotion ψ) :
    IsSpecialAffineMotion (φ.comp ψ) := by
  rw [isSpecialAffineMotion_iff, AffineMap.comp_linear, LinearMap.det_comp, hφ, hψ, mul_one]

/-- Upgrade a special affine motion $\varphi$ to an affine equivalence of $\mathbb{R}^2$. -/
noncomputable def IsSpecialAffineMotion.toAffineEquiv
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e := φ.linear.equivOfDetNeZero (by rw [hφ]; exact one_ne_zero)
  { toFun := φ
    invFun := fun y ↦ e.symm (y - φ 0)
    left_inv := fun x ↦ by
      have hx : φ x = e x + φ 0 := congr_fun φ.decomp x
      dsimp only
      rw [hx, add_sub_cancel_right, e.symm_apply_apply]
    right_inv := fun y ↦ by
      have hy := congr_fun φ.decomp (e.symm (y - φ 0))
      change φ (e.symm (y - φ 0)) = y
      rw [hy]
      change e (e.symm (y - φ 0)) + φ 0 = y
      rw [e.apply_symm_apply, sub_add_cancel]
    linear := e
    map_vadd' := φ.map_vadd }

/-- Coercing `hφ.toAffineEquiv` back to an `AffineMap` recovers `φ`. -/
@[simp] lemma IsSpecialAffineMotion.coe_toAffineEquiv_toAffineMap
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) :
    (hφ.toAffineEquiv : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) = φ := by
  ext x; rfl

/-- Pointwise evaluation of `hφ.toAffineEquiv`. -/
@[simp] lemma IsSpecialAffineMotion.toAffineEquiv_apply
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) (x : EuclideanSpace ℝ (Fin 2)) :
    hφ.toAffineEquiv x = φ x := by rfl

/-- The inverse of a special affine motion is also a special affine motion. -/
theorem IsSpecialAffineMotion.symm
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) :
    IsSpecialAffineMotion
      (hφ.toAffineEquiv.symm : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [isSpecialAffineMotion_iff]
  have hcomp : φ.linear.comp (hφ.toAffineEquiv.symm :
      EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)).linear = LinearMap.id :=
    LinearMap.ext fun x ↦ hφ.toAffineEquiv.linear.apply_symm_apply x
  have hdet := congrArg LinearMap.det hcomp
  rwa [LinearMap.det_comp, hφ, one_mul, LinearMap.det_id] at hdet

/-- A special affine motion preserves the canonical planar determinant form $u \wedge v$. -/
theorem IsSpecialAffineMotion.planarDetForm_linear
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDetForm ![φ.linear u, φ.linear v] = planarDetForm ![u, v] := by
  rw [alternatingTwoForm_comp_linearMap finrank_plane planarDetForm φ.linear u v, hφ, one_mul]

/-- Every special affine motion of $\mathbb{R}^2$ preserves two-dimensional Lebesgue measure. -/
theorem IsSpecialAffineMotion.measurePreserving
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) :
    MeasurePreserving φ volume volume := by
  have hdet_ne : LinearMap.det φ.linear ≠ 0 := by rw [hφ]; exact one_ne_zero
  have hlin : MeasurePreserving φ.linear volume volume :=
    { measurable := φ.linear.toContinuousLinearMap.measurable
      map_eq := by
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, hφ, inv_one, abs_one,
          ENNReal.ofReal_one, one_smul] }
  have hdecomp : (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      (· + φ 0) ∘ φ.linear := funext fun x ↦ congr_fun φ.decomp x
  rw [hdecomp]
  exact (measurePreserving_add_right volume (φ 0)).comp hlin

/-- Every special affine motion preserves the Lebesgue outer measure (area) of arbitrary subsets of
$\mathbb{R}^2$. -/
theorem IsSpecialAffineMotion.volume_image
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (φ '' S) = volume S := by
  have hdecomp : φ '' S = (· + φ 0) '' (φ.linear '' S) := by
    rw [← image_comp]
    exact image_congr fun x _ ↦ congr_fun φ.decomp x
  rw [hdecomp, image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap, hφ,
    abs_one, ENNReal.ofReal_one, one_mul]

end SpecialAffineMotions

section WithinIntervalEquiaffineInvariants

/-- Within-interval planar affine Wronskian $c'(s) \wedge c''(s)$ along $I \subseteq \mathbb{R}$
(Section 2, lines 333–345). -/
noncomputable def affineWronskianOn
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s : ℝ) : ℝ :=
  planarDetForm ![derivWithin c I s, iteratedDerivWithin 2 c I s]

/-- Definitional equality for `Affine.affineWronskianOn`. -/
lemma affineWronskianOn_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) :
    affineWronskianOn c I =
      fun s ↦ planarDetForm ![derivWithin c I s, iteratedDerivWithin 2 c I s] := by rfl

/-- Pointwise evaluation of `Affine.affineWronskianOn`. -/
@[simp, grind =] lemma affineWronskianOn_apply
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s : ℝ) :
    affineWronskianOn c I s =
      planarDetForm ![derivWithin c I s, iteratedDerivWithin 2 c I s] := by rfl

/-- On an open set $I \subseteq \mathbb{R}$, `Affine.affineWronskianOn` agrees with
`Affine.affineWronskian planarDetForm`. -/
theorem affineWronskianOn_eq_affineWronskian_of_isOpen {I : Set ℝ} (hI : IsOpen I)
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ∈ I) :
    affineWronskianOn c I s = affineWronskian planarDetForm c s := by
  rw [affineWronskianOn_apply, derivWithin_of_isOpen hI hs,
    iteratedDerivWithin_of_isOpen hI hs, iteratedDeriv_succ, iteratedDeriv_one,
    affineWronskian_apply]

/-- When $I$ has unique derivatives and $c$ is $C^2$ at $s \in I$, `Affine.affineWronskianOn`
agrees with `Affine.affineWronskian planarDetForm`. -/
theorem affineWronskianOn_eq_affineWronskian {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hc : ContDiffAt ℝ 2 c s) (hs : s ∈ I) :
    affineWronskianOn c I s = affineWronskian planarDetForm c s := by
  have hd1 : derivWithin c I s = deriv c s :=
    ((hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero).derivWithin (hI s hs)
  have hd2 : iteratedDerivWithin 2 c I s = deriv (deriv c) s := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hI hc hs, iteratedDeriv_succ, iteratedDeriv_one]
  rw [affineWronskianOn_apply, hd1, hd2, affineWronskian_apply]

/-- Restricting a $C^2$ curve to a subset $J \subseteq I$ with unique derivatives preserves
`Affine.affineWronskianOn`. -/
theorem affineWronskianOn_subset {J I : Set ℝ} (hJI : J ⊆ I) (hJ : UniqueDiffOn ℝ J)
    (hI : UniqueDiffOn ℝ I) {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiffOn ℝ 2 c I)
    {s : ℝ} (hs : s ∈ J) :
    affineWronskianOn c J s = affineWronskianOn c I s := by
  have hc1 : ContDiffOn ℝ 1 c I := hc.of_le (by norm_num)
  rw [affineWronskianOn_apply, affineWronskianOn_apply, derivWithin_subset_eq hJI hJ hc1 hs,
    iteratedDerivWithin_subset_eq hJI hJ hI hc hs]

/-- Within-interval Wronskian cube law under $C^2$ reparameterization:
$W(c \circ \varphi)(u) = (\varphi'(u))^3 W(c)(\varphi(u))$. -/
theorem affineWronskianOn_comp {J I : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hI : UniqueDiffOn ℝ I)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} (hmaps : MapsTo φ J I)
    (hφ : ContDiffOn ℝ 2 φ J) (hc : ContDiffOn ℝ 2 c I) {u : ℝ} (hu : u ∈ J) :
    affineWronskianOn (c ∘ φ) J u = (derivWithin φ J u) ^ 3 * affineWronskianOn c I (φ u) := by
  have hφ1 : ContDiffOn ℝ 1 φ J := hφ.of_le (by norm_num)
  have hc1 : ContDiffOn ℝ 1 c I := hc.of_le (by norm_num)
  have hd1_eq : Set.EqOn (derivWithin (c ∘ φ) J)
      (fun v ↦ derivWithin φ J v • derivWithin c I (φ v)) J := fun v hv ↦ by
    have hdφ := (hφ1.differentiableOn one_ne_zero v hv).hasDerivWithinAt
    have hdc := (hc1.differentiableOn one_ne_zero (φ v) (hmaps hv)).hasDerivWithinAt
    exact (hdc.scomp v hdφ hmaps).derivWithin (hJ v hv)
  have hdφ2 := hasDerivWithinAt_iteratedDerivWithin hJ hφ (le_refl 2) hu
  rw [iteratedDerivWithin_one] at hdφ2
  have hdc2 := hasDerivWithinAt_iteratedDerivWithin hI hc (le_refl 2) (hmaps hu)
  rw [iteratedDerivWithin_one] at hdc2
  have hdφ1_u := (hφ1.differentiableOn one_ne_zero u hu).hasDerivWithinAt
  have hd2_rhs : HasDerivWithinAt (fun v ↦ derivWithin φ J v • derivWithin c I (φ v))
      (derivWithin φ J u • (derivWithin φ J u • iteratedDerivWithin 2 c I (φ u)) +
        iteratedDerivWithin 2 φ J u • derivWithin c I (φ u)) J u :=
    hdφ2.smul (hdc2.scomp u hdφ1_u hmaps)
  have hd2_at : iteratedDerivWithin 2 (c ∘ φ) J u =
      iteratedDerivWithin 2 φ J u • derivWithin c I (φ u) +
        (derivWithin φ J u) ^ 2 • iteratedDerivWithin 2 c I (φ u) := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hd1_eq (hd1_eq hu), hd2_rhs.derivWithin (hJ u hu)]
    simp only [smul_smul, ← sq, add_comm]
  have hlin := alternatingTwoForm_linear_comb planarDetForm (derivWithin φ J u) 0
    (iteratedDerivWithin 2 φ J u) ((derivWithin φ J u) ^ 2) (derivWithin c I (φ u))
    (iteratedDerivWithin 2 c I (φ u))
  simp only [zero_smul, add_zero] at hlin
  rw [affineWronskianOn_apply, affineWronskianOn_apply, hd1_eq hu, hd2_at, hlin]
  ring

/-- Special affine motions preserve `Affine.affineWronskianOn` on sets with unique derivatives. -/
theorem affineWronskianOn_specialAffineMotion_comp
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiffOn ℝ 2 c I) {s : ℝ} (hs : s ∈ I) :
    affineWronskianOn (φ ∘ c) I s = affineWronskianOn c I s := by
  have hc1 : DifferentiableOn ℝ c I := (hc.of_le (by norm_num)).differentiableOn one_ne_zero
  rw [affineWronskianOn_apply, affineWronskianOn_apply, derivWithin_affineMap_comp φ hI hc1 hs,
    iteratedDerivWithin_affineMap_comp φ (n := 2) (by decide) hI hc hs, hφ.planarDetForm_linear]

/-- Shifting the parameter by a constant $s_0$ shifts `Affine.affineWronskianOn`. -/
theorem affineWronskianOn_comp_shift (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ)
    (s₀ s : ℝ) :
    affineWronskianOn (fun t ↦ c (t + s₀)) ((· + s₀) ⁻¹' I) s =
      affineWronskianOn c I (s + s₀) := by
  rw [affineWronskianOn_apply, affineWronskianOn_apply, derivWithin_comp_shift,
    iteratedDerivWithin_comp_shift]

/-- The *oriented affine arc length* $\Lambda(c) := \int_a^b (c'(t) \wedge c''(t))^{1/3}\,dt$
on the interval between $a$ and $b$ (Section 2, lines 337–341). -/
noncomputable def orientedAffineArcLength
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (affineWronskianOn c (uIcc a b) t) ^ ((1 : ℝ) / 3)

/-- Definitional equality for `Affine.orientedAffineArcLength`. -/
lemma orientedAffineArcLength_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    orientedAffineArcLength c a b =
      ∫ t in a..b, (affineWronskianOn c (uIcc a b) t) ^ ((1 : ℝ) / 3) := by rfl

/-- Oriented affine arc length vanishes on a degenerate interval $[a, a]$. -/
@[simp] theorem orientedAffineArcLength_self (c : ℝ → EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    orientedAffineArcLength c a a = 0 := by
  simp [orientedAffineArcLength_def]

/-- Special affine motions preserve `Affine.orientedAffineArcLength`. -/
theorem orientedAffineArcLength_specialAffineMotion_comp
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hc : ContDiffOn ℝ 2 c (uIcc a b)) :
    orientedAffineArcLength (φ ∘ c) a b = orientedAffineArcLength c a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [affineWronskianOn_specialAffineMotion_comp hφ (uniqueDiffOn_uIcc hab) hc ht]

/-- Monotone $C^2$ reparameterizations preserve `Affine.orientedAffineArcLength`
(Section 2, line 336). -/
theorem orientedAffineArcLength_comp {c : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (uIcc a b))
    (hφ' : ∀ u ∈ uIcc a b, 0 ≤ derivWithin φ (uIcc a b) u)
    (hc : ContDiffOn ℝ 2 c (uIcc (φ a) (φ b))) :
    orientedAffineArcLength (c ∘ φ) a b = orientedAffineArcLength c (φ a) (φ b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have hφ1 : ContDiffOn ℝ 1 φ (uIcc a b) := hφ.of_le (by norm_num)
    have hφ_int_deriv : ∀ x ∈ Ioo (min a b) (max a b),
        HasDerivAt φ (derivWithin φ (uIcc a b) x) x := fun x hx ↦ by
      have hnhds : uIcc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      exact (hφ1.differentiableOn one_ne_zero x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
        hnhds
    have hφ_mono : MonotoneOn φ (uIcc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_uIcc a b) hφ.continuousOn ?_ ?_
      · intro x hx
        rw [uIcc, interior_Icc] at hx
        exact (hφ_int_deriv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [uIcc, interior_Icc] at hx
        rw [(hφ_int_deriv x hx).deriv]
        exact hφ' x ⟨hx.1.le, hx.2.le⟩
    have hmaps : MapsTo φ (uIcc a b) (uIcc (φ a) (φ b)) := by
      intro u hu
      have ha_mem : a ∈ uIcc a b := left_mem_uIcc
      have hb_mem : b ∈ uIcc a b := right_mem_uIcc
      rcases le_total a b with hle | hle
      · have hu' : a ≤ u ∧ u ≤ b := by simpa [uIcc_of_le hle] using hu
        rw [uIcc_of_le (hφ_mono ha_mem hb_mem hle)]
        exact ⟨hφ_mono ha_mem hu hu'.1, hφ_mono hu hb_mem hu'.2⟩
      · have hu' : b ≤ u ∧ u ≤ a := by simpa [uIcc_of_ge hle] using hu
        rw [uIcc_of_ge (hφ_mono hb_mem ha_mem hle)]
        exact ⟨hφ_mono hb_mem hu hu'.1, hφ_mono hu ha_mem hu'.2⟩
    rcases eq_or_ne (φ a) (φ b) with hφab | hφab
    · rw [hφab, orientedAffineArcLength_self]
      have hconst : Set.EqOn (c ∘ φ) (fun _ ↦ c (φ b)) (uIcc a b) := fun u hu ↦ by
        have hmem := hmaps hu
        rw [hφab, uIcc_self, mem_singleton_iff] at hmem
        exact congrArg c hmem
      rw [orientedAffineArcLength_def]
      refine (intervalIntegral.integral_congr fun u hu ↦ ?_).trans intervalIntegral.integral_zero
      have hd1 : derivWithin (c ∘ φ) (uIcc a b) u = 0 := by
        rw [derivWithin_congr hconst (hconst hu)]
        exact (hasDerivWithinAt_const u (uIcc a b) (c (φ b))).derivWithin
          (uniqueDiffOn_uIcc hab u hu)
      rw [affineWronskianOn_apply, hd1, planarDetForm_apply]
      simp only [PiLp.zero_apply, zero_mul, sub_zero]
      exact Real.zero_rpow (by positivity)
    · have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (g := fun s ↦ (affineWronskianOn c (uIcc (φ a) (φ b)) s) ^ ((1 : ℝ) / 3))
        hφ.continuousOn hφ_int_deriv (fun x hx ↦ hφ' x ⟨hx.1.le, hx.2.le⟩)
      rw [orientedAffineArcLength_def, orientedAffineArcLength_def, ← hsub]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [affineWronskianOn_comp (uniqueDiffOn_uIcc hab) (uniqueDiffOn_uIcc hφab) hmaps hφ hc hu,
        rpow_one_third_mul_cube (hφ' u hu), Function.comp_apply, mul_comm]

/-- When $a \le b$ and the affine Wronskian is nonnegative along $[a, b]$,
`Affine.orientedAffineArcLength` agrees with `Affine.equiaffineArcLength planarDetForm`. -/
theorem orientedAffineArcLength_eq_equiaffineArcLength {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} (hab : a ≤ b) (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 c t)
    (hW : ∀ t ∈ Icc a b, 0 ≤ affineWronskianOn c (Icc a b) t) :
    orientedAffineArcLength c a b = equiaffineArcLength planarDetForm c a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [orientedAffineArcLength_self, equiaffineArcLength_def, Icc_self,
      Measure.restrict_singleton, measure_singleton, zero_smul, integral_zero_measure]
  · rw [orientedAffineArcLength_def, uIcc_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, equiaffineArcLength_def]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hWt := affineWronskianOn_eq_affineWronskian (uniqueDiffOn_Icc hlt) (hc t ht) ht
    rw [equiaffineSpeed_apply, ← hWt, abs_of_nonneg (hW t ht)]

/-- A curve $c$ has *affine unit speed* on $I \subseteq \mathbb{R}$ if $c$ is $C^2$ on $I$ and
$c'(s) \wedge c''(s) = 1$ for all $s \in I$ (Section 2, lines 341–345). -/
def IsAffineUnitSpeedOn (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 c I ∧ ∀ s ∈ I, affineWronskianOn c I s = 1

/-- Definitional equality for `Affine.IsAffineUnitSpeedOn`. -/
lemma isAffineUnitSpeedOn_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) :
    IsAffineUnitSpeedOn c I = (ContDiffOn ℝ 2 c I ∧ ∀ s ∈ I, affineWronskianOn c I s = 1) := by
  rfl

/-- Characterization of `Affine.IsAffineUnitSpeedOn`. -/
@[simp, grind =] lemma isAffineUnitSpeedOn_iff {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} :
    IsAffineUnitSpeedOn c I ↔ ContDiffOn ℝ 2 c I ∧ ∀ s ∈ I, affineWronskianOn c I s = 1 := by rfl

/-- An affine unit-speed curve on $I$ is $C^2$ on $I$. -/
lemma IsAffineUnitSpeedOn.contDiffOn {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (h : IsAffineUnitSpeedOn c I) : ContDiffOn ℝ 2 c I := h.1

/-- An affine unit-speed curve on $I$ has unit within-set affine Wronskian at every $s \in I$. -/
lemma IsAffineUnitSpeedOn.affineWronskianOn_eq_one {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (h : IsAffineUnitSpeedOn c I) {s : ℝ} (hs : s ∈ I) : affineWronskianOn c I s = 1 := h.2 s hs

/-- Restriction of `Affine.IsAffineUnitSpeedOn` to a subset $J \subseteq I$ with unique
derivatives. -/
theorem IsAffineUnitSpeedOn.mono {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I J : Set ℝ}
    (h : IsAffineUnitSpeedOn c I) (hJI : J ⊆ I) (hJ : UniqueDiffOn ℝ J)
    (hI : UniqueDiffOn ℝ I) : IsAffineUnitSpeedOn c J :=
  ⟨h.1.mono hJI, fun s hs ↦ by
    rw [affineWronskianOn_subset hJI hJ hI h.1 hs]
    exact h.2 s (hJI hs)⟩

/-- Special affine motions preserve `Affine.IsAffineUnitSpeedOn` on sets with unique
derivatives. -/
theorem IsAffineUnitSpeedOn.specialAffineMotion_comp
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} (hc : IsAffineUnitSpeedOn c I)
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) (hI : UniqueDiffOn ℝ I) :
    IsAffineUnitSpeedOn (φ ∘ c) I :=
  ⟨contDiffOn_affineMap_comp φ hc.1, fun s hs ↦ by
    rw [affineWronskianOn_specialAffineMotion_comp hφ hI hc.1 hs]
    exact hc.2 s hs⟩

/-- Equivalence of `Affine.IsAffineUnitSpeedOn` under composition with a special affine motion. -/
theorem isAffineUnitSpeedOn_specialAffineMotion_comp_iff
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) :
    IsAffineUnitSpeedOn (φ ∘ c) I ↔ IsAffineUnitSpeedOn c I := by
  refine ⟨fun h ↦ ?_, fun hc ↦ hc.specialAffineMotion_comp hφ hI⟩
  have hback := h.specialAffineMotion_comp hφ.symm hI
  have heq : (hφ.toAffineEquiv.symm :
      EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ (φ ∘ c) = c :=
    funext fun t ↦ hφ.toAffineEquiv.symm_apply_apply (c t)
  rwa [heq] at hback

/-- Parameter translation $s \mapsto c(s + s_0)$ preserves `Affine.IsAffineUnitSpeedOn`. -/
theorem IsAffineUnitSpeedOn.comp_shift {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hc : IsAffineUnitSpeedOn c I) (s₀ : ℝ) :
    IsAffineUnitSpeedOn (fun s ↦ c (s + s₀)) ((· + s₀) ⁻¹' I) := by
  refine ⟨hc.1.comp (contDiff_id.add contDiff_const).contDiffOn (fun s hs ↦ hs), fun s hs ↦ ?_⟩
  rw [affineWronskianOn_comp_shift]
  exact hc.2 (s + s₀) hs

/-- Along an affine unit-speed curve on $[a, b]$ ($a < b$), the oriented affine arc length equals
$b - a$. -/
theorem IsAffineUnitSpeedOn.orientedAffineArcLength_eq_sub {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} (hab : a < b) (hc : IsAffineUnitSpeedOn c (Icc a b)) :
    orientedAffineArcLength c a b = b - a := by
  rw [orientedAffineArcLength_def, uIcc_of_le hab.le]
  have h1 : ∫ t in a..b, (affineWronskianOn c (Icc a b) t) ^ ((1 : ℝ) / 3) =
      ∫ _ in a..b, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht
    rw [hc.2 t ht, Real.one_rpow]
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- On an open set $I \subseteq \mathbb{R}$, `Affine.IsAffineUnitSpeedOn` is equivalent to
`Affine.IsEquiaffineArcLengthOn planarDetForm`. -/
theorem isAffineUnitSpeedOn_iff_isEquiaffineArcLengthOn {I : Set ℝ} (hI : IsOpen I)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsAffineUnitSpeedOn c I ↔ IsEquiaffineArcLengthOn planarDetForm c I := by
  rw [isAffineUnitSpeedOn_iff, isEquiaffineArcLengthOn_iff]
  refine ⟨fun ⟨hc, hW⟩ s hs ↦ ⟨hc.contDiffAt (hI.mem_nhds hs), ?_⟩, fun h ↦ ⟨?_, fun s hs ↦ ?_⟩⟩
  · rw [← affineWronskianOn_eq_affineWronskian_of_isOpen hI c hs]
    exact hW s hs
  · exact fun s hs ↦ (h s hs).1.contDiffWithinAt
  · rw [affineWronskianOn_eq_affineWronskian_of_isOpen hI c hs]
    exact (h s hs).2

/-- The within-interval *affine tangent vector* $c'(s)$ along $I$ (Section 2, line 351). -/
noncomputable def affineTangentOn
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  derivWithin c I s

/-- Definitional equality for `Affine.affineTangentOn`. -/
lemma affineTangentOn_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) :
    affineTangentOn c I = derivWithin c I := by rfl

/-- Pointwise evaluation of `Affine.affineTangentOn`. -/
@[simp, grind =] lemma affineTangentOn_apply
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s : ℝ) :
    affineTangentOn c I s = derivWithin c I s := by rfl

/-- On an open set $I$, `Affine.affineTangentOn` agrees with `Affine.equiaffineTangent`. -/
theorem affineTangentOn_eq_equiaffineTangent_of_isOpen {I : Set ℝ} (hI : IsOpen I)
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ∈ I) :
    affineTangentOn c I s = equiaffineTangent c s := by
  rw [affineTangentOn_apply, derivWithin_of_isOpen hI hs, equiaffineTangent_apply]

/-- The within-interval *affine normal vector* $c''(s)$ along $I$ (Section 2, lines 352–353). -/
noncomputable def affineNormalOn
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  iteratedDerivWithin 2 c I s

/-- Definitional equality for `Affine.affineNormalOn`. -/
lemma affineNormalOn_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) :
    affineNormalOn c I = iteratedDerivWithin 2 c I := by rfl

/-- Pointwise evaluation of `Affine.affineNormalOn`. -/
@[simp, grind =] lemma affineNormalOn_apply
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s : ℝ) :
    affineNormalOn c I s = iteratedDerivWithin 2 c I s := by rfl

/-- On an open set $I$, `Affine.affineNormalOn` agrees with `Affine.equiaffineNormal`. -/
theorem affineNormalOn_eq_equiaffineNormal_of_isOpen {I : Set ℝ} (hI : IsOpen I)
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ∈ I) :
    affineNormalOn c I s = equiaffineNormal c s := by
  rw [affineNormalOn_apply, iteratedDerivWithin_of_isOpen hI hs, iteratedDeriv_succ,
    iteratedDeriv_one, equiaffineNormal_apply]

/-- The within-interval *affine curvature* $\varkappa(s) := c''(s) \wedge c'''(s)$ along $I$
(Section 2, lines 369–374). -/
noncomputable def affineCurvatureOn
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s : ℝ) : ℝ :=
  planarDetForm ![iteratedDerivWithin 2 c I s, iteratedDerivWithin 3 c I s]

/-- Definitional equality for `Affine.affineCurvatureOn`. -/
lemma affineCurvatureOn_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) :
    affineCurvatureOn c I =
      fun s ↦ planarDetForm ![iteratedDerivWithin 2 c I s, iteratedDerivWithin 3 c I s] := by rfl

/-- Pointwise evaluation of `Affine.affineCurvatureOn`. -/
@[simp, grind =] lemma affineCurvatureOn_apply
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s : ℝ) :
    affineCurvatureOn c I s =
      planarDetForm ![iteratedDerivWithin 2 c I s, iteratedDerivWithin 3 c I s] := by rfl

/-- On an open set $I$, `Affine.affineCurvatureOn` agrees with
`Affine.equiaffineCurvature planarDetForm`. -/
theorem affineCurvatureOn_eq_equiaffineCurvature_of_isOpen {I : Set ℝ} (hI : IsOpen I)
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ∈ I) :
    affineCurvatureOn c I s = equiaffineCurvature planarDetForm c s := by
  have h2 : iteratedDeriv 2 c s = deriv (deriv c) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h3 : iteratedDeriv 3 c s = deriv (deriv (deriv c)) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [affineCurvatureOn_apply, iteratedDerivWithin_of_isOpen hI hs,
    iteratedDerivWithin_of_isOpen hI hs, h2, h3, equiaffineCurvature_apply]

/-- Differentiating $c'(s) \wedge c''(s) = 1$ along a nontrivial interval $I$ yields
$c'(s) \wedge c'''(s) = 0$ (Section 2, lines 362–365). -/
theorem planarDetForm_derivWithin_iteratedDerivWithin_three_eq_zero {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc3 : ContDiffOn ℝ 3 c I) (hunit : IsAffineUnitSpeedOn c I) {s : ℝ} (hs : s ∈ I) :
    planarDetForm ![derivWithin c I s, iteratedDerivWithin 3 c I s] = 0 := by
  have hu := ordConnected_uniqueDiffOn hI hne
  have hd1 := hasDerivWithinAt_iteratedDerivWithin hu hc3 (by omega : 1 + 1 ≤ 3) hs
  rw [iteratedDerivWithin_one] at hd1
  have hd2 := hasDerivWithinAt_iteratedDerivWithin hu hc3 (by omega : 2 + 1 ≤ 3) hs
  have hdet := hasDerivWithinAt_planarDetForm hd1 hd2
  have hconst : HasDerivWithinAt (fun t ↦ planarDetForm
      ![derivWithin c I t, iteratedDerivWithin 2 c I t]) 0 I s :=
    (hasDerivWithinAt_const s I (1 : ℝ)).congr (fun t ht ↦ hunit.2 t ht) (hunit.2 s hs)
  have heq : planarDetForm ![derivWithin c I s, iteratedDerivWithin 3 c I s] +
      planarDetForm ![iteratedDerivWithin 2 c I s, iteratedDerivWithin 2 c I s] = 0 := by
    rw [← hdet.derivWithin (hu s hs), hconst.derivWithin (hu s hs)]
  rwa [planarDetForm_self, add_zero] at heq

/-- **Within-interval equiaffine Frenet equation**: $c'''(s) = -\varkappa(s)\,c'(s)$ on any
nontrivial order-connected interval $I$ (Section 2, line 370). -/
theorem iteratedDerivWithin_three_eq_neg_affineCurvatureOn_smul {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc3 : ContDiffOn ℝ 3 c I) (hunit : IsAffineUnitSpeedOn c I) {s : ℝ} (hs : s ∈ I) :
    iteratedDerivWithin 3 c I s = -affineCurvatureOn c I s • derivWithin c I s := by
  have hW : planarDetForm ![derivWithin c I s, iteratedDerivWithin 2 c I s] = 1 := hunit.2 s hs
  have hexp := cramer_frame_expansion finrank_plane hW (iteratedDerivWithin 3 c I s)
  rw [planarDetForm_derivWithin_iteratedDerivWithin_three_eq_zero hI hne hc3 hunit hs,
    zero_smul, add_zero, planarDetForm_swap, ← affineCurvatureOn_apply] at hexp
  exact hexp

/-- For a $C^3$ curve on a nontrivial order-connected interval $I$, `Affine.affineCurvatureOn c I`
is continuous on $I$. -/
theorem continuousOn_affineCurvatureOn {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc3 : ContDiffOn ℝ 3 c I) :
    ContinuousOn (affineCurvatureOn c I) I := by
  have hu := ordConnected_uniqueDiffOn hI hne
  have hc2_cont : ContinuousOn (iteratedDerivWithin 2 c I) I :=
    hc3.continuousOn_iteratedDerivWithin (by norm_num) hu
  have hc3_cont : ContinuousOn (iteratedDerivWithin 3 c I) I :=
    hc3.continuousOn_iteratedDerivWithin (by norm_num) hu
  have hclm : ContinuousOn (fun s ↦ alternatingTwoFormToCLM planarDetForm
      (iteratedDerivWithin 2 c I s) (iteratedDerivWithin 3 c I s)) I :=
    ((alternatingTwoFormToCLM planarDetForm).continuous.comp_continuousOn hc2_cont).clm_apply
      hc3_cont
  simpa only [alternatingTwoFormToCLM_apply, affineCurvatureOn_def] using hclm

/-- Special affine motions preserve `Affine.affineCurvatureOn` on any nontrivial order-connected
interval $I$. -/
theorem affineCurvatureOn_specialAffineMotion_comp
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc3 : ContDiffOn ℝ 3 c I) {s : ℝ} (hs : s ∈ I) :
    affineCurvatureOn (φ ∘ c) I s = affineCurvatureOn c I s := by
  have hu := ordConnected_uniqueDiffOn hI hne
  have hc2 : ContDiffOn ℝ 2 c I := hc3.of_le (by norm_num)
  rw [affineCurvatureOn_apply, affineCurvatureOn_apply,
    iteratedDerivWithin_affineMap_comp φ (n := 2) (by decide) hu hc2 hs,
    iteratedDerivWithin_affineMap_comp φ (n := 3) (by decide) hu hc3 hs, hφ.planarDetForm_linear]

/-- **Theorem 2.1 (`\label{thm:unq}`)**: Two $C^3$ affine unit-speed curves $c_1, c_2$ on a
nontrivial order-connected interval $I \subseteq \mathbb{R}$ with the same affine curvature differ
by a *unique* special affine motion $\varphi$ ($c_2(s) = \varphi(c_1(s))$ for all $s \in I$). -/
theorem existsUnique_specialAffineMotion_of_affineCurvatureOn_eq {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc₁ : ContDiffOn ℝ 3 c₁ I) (hc₂ : ContDiffOn ℝ 3 c₂ I)
    (hu₁ : IsAffineUnitSpeedOn c₁ I) (hu₂ : IsAffineUnitSpeedOn c₂ I)
    (hκ : ∀ s ∈ I, affineCurvatureOn c₁ I s = affineCurvatureOn c₂ I s) :
    ∃! φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsSpecialAffineMotion φ ∧ ∀ s ∈ I, c₂ s = φ (c₁ s) := by
  have hu := ordConnected_uniqueDiffOn hI hne
  obtain ⟨s₀, hs₀⟩ := hne.nonempty
  let e₁ := derivWithin c₁ I s₀
  let e₂ := iteratedDerivWithin 2 c₁ I s₀
  let f₁ := derivWithin c₂ I s₀
  let f₂ := iteratedDerivWithin 2 c₂ I s₀
  have hW₁ : planarDetForm ![e₁, e₂] = 1 := hu₁.2 s₀ hs₀
  have hW₂ : planarDetForm ![f₁, f₂] = 1 := hu₂.2 s₀ hs₀
  let l₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    ((alternatingTwoFormToCLM planarDetForm).flip e₂).toLinearMap
  let l₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (alternatingTwoFormToCLM planarDetForm e₁).toLinearMap
  have hl₁ : ∀ w, l₁ w = planarDetForm ![w, e₂] := fun w ↦
    alternatingTwoFormToCLM_apply planarDetForm w e₂
  have hl₂ : ∀ w, l₂ w = planarDetForm ![e₁, w] := fun w ↦
    alternatingTwoFormToCLM_apply planarDetForm e₁ w
  let M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    l₁.smulRight f₁ + l₂.smulRight f₂
  have hM_apply : ∀ w, M w = planarDetForm ![w, e₂] • f₁ + planarDetForm ![e₁, w] • f₂ :=
    fun w ↦ by simp [M, hl₁, hl₂]
  have hMe₁ : M e₁ = f₁ := by
    rw [hM_apply, hW₁, planarDetForm_self, one_smul, zero_smul, add_zero]
  have hMe₂ : M e₂ = f₂ := by
    rw [hM_apply, planarDetForm_self, hW₁, zero_smul, one_smul, zero_add]
  have hMdet : LinearMap.det M = 1 := by
    have hcomp := alternatingTwoForm_comp_linearMap finrank_plane planarDetForm M e₁ e₂
    rwa [hMe₁, hMe₂, hW₁, hW₂, mul_one, eq_comm] at hcomp
  let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    M.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (c₂ s₀ - M (c₁ s₀))
  have hφ_apply : ∀ p, φ p = M p + (c₂ s₀ - M (c₁ s₀)) := fun _ ↦ rfl
  have hφ_lin : φ.linear = M := by
    ext x; simp [φ]
  have hφ_mot : IsSpecialAffineMotion φ := by
    rw [isSpecialAffineMotion_iff, hφ_lin]; exact hMdet
  let γ₁ := φ ∘ c₁
  have hγ₁_c3 : ContDiffOn ℝ 3 γ₁ I := contDiffOn_affineMap_comp φ hc₁
  have hγ₁_unit : IsAffineUnitSpeedOn γ₁ I := hu₁.specialAffineMotion_comp hφ_mot hu
  have hγ₁_κ : ∀ s ∈ I, affineCurvatureOn γ₁ I s = affineCurvatureOn c₂ I s := fun s hs ↦ by
    rw [affineCurvatureOn_specialAffineMotion_comp hφ_mot hI hne hc₁ hs]
    exact hκ s hs
  have hγ₁_0 : γ₁ s₀ = c₂ s₀ := by
    change φ (c₁ s₀) = c₂ s₀
    rw [hφ_apply, add_sub_cancel]
  have hγ₁_1 : derivWithin γ₁ I s₀ = f₁ := by
    rw [derivWithin_affineMap_comp φ hu
      ((hc₁.of_le (by norm_num)).differentiableOn one_ne_zero) hs₀, hφ_lin]
    exact hMe₁
  have hγ₁_2 : iteratedDerivWithin 2 γ₁ I s₀ = f₂ := by
    rw [iteratedDerivWithin_affineMap_comp φ (n := 2) (by decide) hu (hc₁.of_le (by norm_num)) hs₀,
      hφ_lin]
    exact hMe₂
  have hEq : ∀ s ∈ I, c₂ s = γ₁ s := by
    let κ := affineCurvatureOn c₂ I
    have hκ_cont : ContinuousOn κ I := continuousOn_affineCurvatureOn hI hne hc₂
    let F : ℝ → EuclideanSpace ℝ (Fin 2) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      fun t ↦ (c₂ t - γ₁ t,
        (derivWithin c₂ I t - derivWithin γ₁ I t,
         iteratedDerivWithin 2 c₂ I t - iteratedDerivWithin 2 γ₁ I t))
    let F' : ℝ → EuclideanSpace ℝ (Fin 2) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      fun t ↦ (derivWithin c₂ I t - derivWithin γ₁ I t,
        (iteratedDerivWithin 2 c₂ I t - iteratedDerivWithin 2 γ₁ I t,
         -κ t • (derivWithin c₂ I t - derivWithin γ₁ I t)))
    have hF_s0 : F s₀ = 0 := by
      simp [F, hγ₁_0, hγ₁_1, hγ₁_2, f₁, f₂]
    have hF_cont : ContinuousOn F I := by
      have hc2_1 : ContinuousOn (derivWithin c₂ I) I := by
        rw [← iteratedDerivWithin_one]
        exact hc₂.continuousOn_iteratedDerivWithin (by norm_num) hu
      have hγ1_1 : ContinuousOn (derivWithin γ₁ I) I := by
        rw [← iteratedDerivWithin_one]
        exact hγ₁_c3.continuousOn_iteratedDerivWithin (by norm_num) hu
      have hc2_2 : ContinuousOn (iteratedDerivWithin 2 c₂ I) I :=
        hc₂.continuousOn_iteratedDerivWithin (by norm_num) hu
      have hγ1_2 : ContinuousOn (iteratedDerivWithin 2 γ₁ I) I :=
        hγ₁_c3.continuousOn_iteratedDerivWithin (by norm_num) hu
      exact fun t ht ↦ ((hc₂.continuousOn t ht).sub (hγ₁_c3.continuousOn t ht)).prodMk
        (((hc2_1 t ht).sub (hγ1_1 t ht)).prodMk ((hc2_2 t ht).sub (hγ1_2 t ht)))
    have hF_deriv : ∀ t ∈ I, HasDerivWithinAt F (F' t) I t := fun t ht ↦ by
      have hd0_2 := hasDerivWithinAt_iteratedDerivWithin hu hc₂ (by omega : 0 + 1 ≤ 3) ht
      have hd0_1 := hasDerivWithinAt_iteratedDerivWithin hu hγ₁_c3 (by omega : 0 + 1 ≤ 3) ht
      simp only [iteratedDerivWithin_zero, zero_add, iteratedDerivWithin_one] at hd0_2 hd0_1
      have hd1_2 := hasDerivWithinAt_iteratedDerivWithin hu hc₂ (by omega : 1 + 1 ≤ 3) ht
      have hd1_1 := hasDerivWithinAt_iteratedDerivWithin hu hγ₁_c3 (by omega : 1 + 1 ≤ 3) ht
      rw [iteratedDerivWithin_one] at hd1_2 hd1_1
      have hd2_2 := hasDerivWithinAt_iteratedDerivWithin hu hc₂ (by omega : 2 + 1 ≤ 3) ht
      have hd2_1 := hasDerivWithinAt_iteratedDerivWithin hu hγ₁_c3 (by omega : 2 + 1 ≤ 3) ht
      rw [show 2 + 1 = 3 from rfl,
        iteratedDerivWithin_three_eq_neg_affineCurvatureOn_smul hI hne hc₂ hu₂ ht] at hd2_2
      rw [show 2 + 1 = 3 from rfl,
        iteratedDerivWithin_three_eq_neg_affineCurvatureOn_smul hI hne hγ₁_c3 hγ₁_unit ht,
        hγ₁_κ t ht] at hd2_1
      have hd2_sub : HasDerivWithinAt
          (fun s ↦ iteratedDerivWithin 2 c₂ I s - iteratedDerivWithin 2 γ₁ I s)
          (-κ t • (derivWithin c₂ I t - derivWithin γ₁ I t)) I t :=
        (hd2_2.sub hd2_1).congr_deriv
          (by dsimp [κ]; rw [neg_smul, neg_smul, neg_smul, smul_sub]; abel)
      exact (hd0_2.sub hd0_1).prodMk ((hd1_2.sub hd1_1).prodMk hd2_sub)
    intro s₁ hs₁
    rcases le_total s₀ s₁ with hle | hle
    · have hsub : Icc s₀ s₁ ⊆ I := hI.out hs₀ hs₁
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hκ_cont.mono hsub)
      let K := max 1 (max 0 C)
      have hK_nn : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
      have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
        (hF_cont.mono hsub)
        (fun t ht ↦ by
          have hd_Icc := (hF_deriv t (hsub ⟨ht.1, ht.2.le⟩)).mono hsub
          have hnhds : Icc s₀ s₁ ∈ 𝓝[≥] t := by
            rw [mem_nhdsWithin]
            refine ⟨Iio s₁, isOpen_Iio, ht.2, fun z hz ↦ ⟨ht.1.trans hz.2, hz.1.le⟩⟩
          exact hd_Icc.mono_of_mem_nhdsWithin hnhds)
        hF_s0
        (fun t ht ↦ by
          have ht_Icc : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.le⟩
          have hu_le : ‖(F t).2.1‖ ≤ ‖F t‖ :=
            (le_max_left _ _).trans (le_max_right _ _)
          have hv_le : ‖(F t).2.2‖ ≤ ‖F t‖ :=
            (le_max_right _ _).trans (le_max_right _ _)
          have h1 : ‖(F' t).1‖ ≤ K * ‖F t‖ :=
            hu_le.trans ((one_mul ‖F t‖).symm.trans_le
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          have h2 : ‖(F' t).2.1‖ ≤ K * ‖F t‖ :=
            hv_le.trans ((one_mul ‖F t‖).symm.trans_le
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          have h3 : ‖(F' t).2.2‖ ≤ K * ‖F t‖ := by
            dsimp only [F', F]
            rw [norm_smul, Real.norm_eq_abs, abs_neg]
            calc |κ t| * ‖(F t).2.1‖
                ≤ K * ‖(F t).2.1‖ := mul_le_mul_of_nonneg_right
                  ((hC t ht_Icc).trans ((le_max_right 0 C).trans (le_max_right 1 _)))
                  (norm_nonneg _)
              _ ≤ K * ‖F t‖ := mul_le_mul_of_nonneg_left hu_le hK_nn
          exact max_le h1 (max_le h2 h3))
        s₁ (right_mem_Icc.mpr hle)
      exact sub_eq_zero.mp (congrArg Prod.fst hzero)
    · have hsub : Icc s₁ s₀ ⊆ I := hI.out hs₁ hs₀
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hκ_cont.mono hsub)
      let K := max 1 (max 0 C)
      have hK_nn : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
      let G := fun u ↦ F (s₀ - u)
      let G' := fun u ↦ -F' (s₀ - u)
      have hsub_len : 0 ≤ s₀ - s₁ := sub_nonneg.mpr hle
      have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) (f := G)
        (f' := G') (a := 0) (b := s₀ - s₁)
        ((hF_cont.mono hsub).comp (continuous_const.sub continuous_id).continuousOn
          fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        (fun u hu ↦ by
          have hu_mem : s₀ - u ∈ Icc s₁ s₀ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have hd_Icc := (hF_deriv (s₀ - u) (hsub hu_mem)).mono hsub
          have hmap : MapsTo (fun z : ℝ ↦ s₀ - z) (Icc u (s₀ - s₁)) (Icc s₁ s₀) :=
            fun z hz ↦ ⟨by linarith [hz.2], by linarith [hz.1, hu.1]⟩
          have hlin_deriv : HasDerivWithinAt (fun z : ℝ ↦ s₀ - z) (-1) (Icc u (s₀ - s₁)) u :=
            (((hasDerivAt_const u s₀).sub (hasDerivAt_id' u)).congr_deriv
              (by ring : (0 : ℝ) - 1 = -1)).hasDerivWithinAt
          have hd_comp : HasDerivWithinAt G (G' u) (Icc u (s₀ - s₁)) u :=
            (hd_Icc.scomp u hlin_deriv hmap).congr_deriv (by simp [G'])
          have hnhds : Icc u (s₀ - s₁) ∈ 𝓝[≥] u := by
            rw [mem_nhdsWithin]
            refine ⟨Iio (s₀ - s₁), isOpen_Iio, hu.2, fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩
          exact hd_comp.mono_of_mem_nhdsWithin hnhds)
        (by simp [G, hF_s0])
        (fun u hu ↦ by
          have hu_mem : s₀ - u ∈ Icc s₁ s₀ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
          dsimp only [G, G']
          rw [norm_neg]
          have hu_le : ‖(F (s₀ - u)).2.1‖ ≤ ‖F (s₀ - u)‖ :=
            (le_max_left _ _).trans (le_max_right _ _)
          have hv_le : ‖(F (s₀ - u)).2.2‖ ≤ ‖F (s₀ - u)‖ :=
            (le_max_right _ _).trans (le_max_right _ _)
          have h1 : ‖(F' (s₀ - u)).1‖ ≤ K * ‖F (s₀ - u)‖ :=
            hu_le.trans ((one_mul _).symm.trans_le
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          have h2 : ‖(F' (s₀ - u)).2.1‖ ≤ K * ‖F (s₀ - u)‖ :=
            hv_le.trans ((one_mul _).symm.trans_le
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          have h3 : ‖(F' (s₀ - u)).2.2‖ ≤ K * ‖F (s₀ - u)‖ := by
            dsimp only [F', F]
            rw [norm_smul, Real.norm_eq_abs, abs_neg]
            calc |κ (s₀ - u)| * ‖(F (s₀ - u)).2.1‖
                ≤ K * ‖(F (s₀ - u)).2.1‖ := mul_le_mul_of_nonneg_right
                  ((hC _ hu_mem).trans ((le_max_right 0 C).trans (le_max_right 1 _)))
                  (norm_nonneg _)
              _ ≤ K * ‖F (s₀ - u)‖ := mul_le_mul_of_nonneg_left hu_le hK_nn
          exact max_le h1 (max_le h2 h3))
        (s₀ - s₁) (right_mem_Icc.mpr hsub_len)
      have hFs₁ : F s₁ = 0 := by simpa [G, sub_sub_cancel] using hzero
      exact sub_eq_zero.mp (congrArg Prod.fst hFs₁)
  refine ⟨φ, ⟨hφ_mot, hEq⟩, ?_⟩
  rintro ψ ⟨_, hψ⟩
  have hψ_eq : Set.EqOn c₂ (ψ ∘ c₁) I := hψ
  have hd1_ψ : ψ.linear e₁ = f₁ := by
    have h1 := derivWithin_congr hψ_eq (hψ_eq hs₀)
    rw [derivWithin_affineMap_comp ψ hu
      ((hc₁.of_le (by norm_num)).differentiableOn one_ne_zero) hs₀] at h1
    exact h1.symm
  have hd2_ψ : ψ.linear e₂ = f₂ := by
    have h2 := iteratedDerivWithin_congr (n := 2) hψ_eq hs₀
    rw [iteratedDerivWithin_affineMap_comp ψ (n := 2) (by decide) hu
      (hc₁.of_le (by norm_num)) hs₀] at h2
    exact h2.symm
  have hlin_eq : ψ.linear = φ.linear := by
    rw [hφ_lin]
    ext w
    have hw := cramer_frame_expansion finrank_plane hW₁ w
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, hd1_ψ, hd2_ψ, ← hM_apply]
  refine AffineMap.ext fun p ↦ ?_
  have hp_ψ := congr_fun ψ.decomp p
  have hp_φ := congr_fun φ.decomp p
  have hs0_ψ := congr_fun ψ.decomp (c₁ s₀)
  have hs0_φ := congr_fun φ.decomp (c₁ s₀)
  dsimp at hp_ψ hp_φ hs0_ψ hs0_φ
  have h0_eq : ψ 0 = φ 0 := by
    have heq_s0 : ψ (c₁ s₀) = φ (c₁ s₀) := (hψ s₀ hs₀).symm.trans (hEq s₀ hs₀)
    rw [hs0_ψ, hs0_φ, hlin_eq] at heq_s0
    exact add_left_cancel heq_s0
  rw [hp_ψ, hp_φ, hlin_eq, h0_eq]

/-- Matrix-and-translation formulation of **Theorem 2.1 (`\label{thm:unq}`, lines 380–382)**:
$c_2(s) = M c_1(s) + b$ on $I$ with $\det M = 1$. -/
theorem exists_specialAffineMotion_of_affineCurvatureOn_eq {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc₁ : ContDiffOn ℝ 3 c₁ I) (hc₂ : ContDiffOn ℝ 3 c₂ I)
    (hu₁ : IsAffineUnitSpeedOn c₁ I) (hu₂ : IsAffineUnitSpeedOn c₂ I)
    (hκ : ∀ s ∈ I, affineCurvatureOn c₁ I s = affineCurvatureOn c₂ I s) :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)),
      LinearMap.det M = 1 ∧ ∀ s ∈ I, c₂ s = M (c₁ s) + b := by
  obtain ⟨φ, ⟨hφ, hEq⟩, -⟩ :=
    existsUnique_specialAffineMotion_of_affineCurvatureOn_eq hI hne hc₁ hc₂ hu₁ hu₂ hκ
  exact ⟨φ.linear, φ 0, hφ, fun s hs ↦ (hEq s hs).trans (congr_fun φ.decomp (c₁ s))⟩

end WithinIntervalEquiaffineInvariants

section SectorAreaAndODE

/-- The *sector cone parameterization* $f(t, s) := (1 - t) p_0 + t c(s)$ joining apex $p_0$ to the
curve $c$ (Section 2, line 406). -/
def sectorConeMap (c : ℝ → EuclideanSpace ℝ (Fin 2)) (p₀ : EuclideanSpace ℝ (Fin 2))
    (t s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • p₀ + t • c s

/-- Definitional equality for `Affine.sectorConeMap`. -/
lemma sectorConeMap_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    sectorConeMap c p₀ = fun t s ↦ (1 - t) • p₀ + t • c s := by rfl

/-- Pointwise evaluation of `Affine.sectorConeMap`. -/
@[simp, grind =] lemma sectorConeMap_apply (c : ℝ → EuclideanSpace ℝ (Fin 2))
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    sectorConeMap c p₀ t s = (1 - t) • p₀ + t • c s := by rfl

/-- Radial partial derivative $\frac{\partial f}{\partial t}(t, s) = c(s) - p_0$ of
`Affine.sectorConeMap` (Section 2, line 413). -/
theorem deriv_sectorConeMap_left (c : ℝ → EuclideanSpace ℝ (Fin 2))
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    deriv (fun τ ↦ sectorConeMap c p₀ τ s) t = c s - p₀ := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have h : HasDerivAt (fun τ ↦ sectorConeMap c p₀ τ s) (c s - p₀) t :=
    ((h1.smul_const p₀).add ((hasDerivAt_id' t).smul_const (c s))).congr_deriv
      (by rw [neg_one_smul, one_smul]; abel)
  exact h.deriv

/-- Curve-parameter partial derivative $\frac{\partial f}{\partial s}(t, s) = t\,c'(s)$ of
`Affine.sectorConeMap` along $I$ (Section 2, line 414). -/
theorem derivWithin_sectorConeMap_right {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hc : DifferentiableOn ℝ c I) (p₀ : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) {s : ℝ} (hs : s ∈ I) :
    derivWithin (fun σ ↦ sectorConeMap c p₀ t σ) I s = t • derivWithin c I s := by
  have hd : HasDerivWithinAt (fun σ ↦ sectorConeMap c p₀ t σ) (t • derivWithin c I s) I s :=
    ((hasDerivWithinAt_const s I ((1 - t) • p₀)).add
      (((hc s hs).hasDerivWithinAt).const_smul t)).congr_deriv (zero_add _)
  exact hd.derivWithin (hI s hs)

/-- Jacobian determinant $\frac{\partial f}{\partial t} \wedge \frac{\partial f}{\partial s} =
t\,(c(s) - p_0) \wedge c'(s)$ of `Affine.sectorConeMap` (Section 2, line 415). -/
theorem planarDetForm_sectorConeMap_partials {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hc : DifferentiableOn ℝ c I) (p₀ : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) {s : ℝ} (hs : s ∈ I) :
    planarDetForm ![deriv (fun τ ↦ sectorConeMap c p₀ τ s) t,
      derivWithin (fun σ ↦ sectorConeMap c p₀ t σ) I s] =
      t * planarDetForm ![c s - p₀, derivWithin c I s] := by
  rw [deriv_sectorConeMap_left, derivWithin_sectorConeMap_right hI hc p₀ t hs]
  simpa using alternatingTwoForm_linear_comb planarDetForm 1 0 0 t (c s - p₀) (derivWithin c I s)

/-- The *signed sector area* $A_{c, a, p_0}(s) := \tfrac{1}{2} \int_a^s (c(\sigma) - p_0) \wedge
c'(\sigma)\,d\sigma$ swept out from $a$ to $s$ about $p_0$ (Equation `\eqref{A=int_f}`,
line 421). -/
noncomputable def sectorAreaOn (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (a : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ σ in a..s, planarDetForm ![c σ - p₀, derivWithin c I σ]

/-- Definitional equality for `Affine.sectorAreaOn`. -/
lemma sectorAreaOn_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (a : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    sectorAreaOn c I a p₀ =
      fun s ↦ (1 / 2 : ℝ) * ∫ σ in a..s, planarDetForm ![c σ - p₀, derivWithin c I σ] := by rfl

/-- Pointwise evaluation of `Affine.sectorAreaOn`. -/
@[grind =] lemma sectorAreaOn_apply (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (a : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    sectorAreaOn c I a p₀ s =
      (1 / 2 : ℝ) * ∫ σ in a..s, planarDetForm ![c σ - p₀, derivWithin c I σ] := by rfl

/-- The signed sector area vanishes at the base parameter $s = a$. -/
@[simp] theorem sectorAreaOn_self (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (a : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    sectorAreaOn c I a p₀ a = 0 := by
  simp [sectorAreaOn_def]

/-- Double-integral Jacobian formula for `Affine.sectorAreaOn` matching Equation `\eqref{A=int_f}`
(lines 419–421). -/
theorem sectorAreaOn_eq_double_integral {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiffOn ℝ 1 c I) {a s : ℝ} (ha : a ∈ I)
    (hs : s ∈ I) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    (∫ σ in a..s, ∫ t in (0 : ℝ)..1,
      planarDetForm ![deriv (fun τ ↦ sectorConeMap c p₀ τ σ) t,
        derivWithin (fun u ↦ sectorConeMap c p₀ t u) I σ]) =
      sectorAreaOn c I a p₀ s := by
  have hu := ordConnected_uniqueDiffOn hI hne
  have hdiff : DifferentiableOn ℝ c I := hc.differentiableOn one_ne_zero
  have hint_t : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
    have hpow : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := fun t _ ↦
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hpow (continuous_id.intervalIntegrable 0 1)]
    norm_num
  have hcongr : (∫ σ in a..s, ∫ t in (0 : ℝ)..1,
      planarDetForm ![deriv (fun τ ↦ sectorConeMap c p₀ τ σ) t,
        derivWithin (fun u ↦ sectorConeMap c p₀ t u) I σ]) =
      ∫ σ in a..s, (1 / 2 : ℝ) * planarDetForm ![c σ - p₀, derivWithin c I σ] := by
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    have hσI : σ ∈ I := (hI.uIcc_subset ha hs) hσ
    have hinner : (∫ t in (0 : ℝ)..1,
        planarDetForm ![deriv (fun τ ↦ sectorConeMap c p₀ τ σ) t,
          derivWithin (fun u ↦ sectorConeMap c p₀ t u) I σ]) =
        ∫ t in (0 : ℝ)..1, t * planarDetForm ![c σ - p₀, derivWithin c I σ] :=
      intervalIntegral.integral_congr fun t _ ↦
        planarDetForm_sectorConeMap_partials hu hdiff p₀ t hσI
    rw [hinner, intervalIntegral.integral_mul_const, hint_t]
  rw [hcongr, intervalIntegral.integral_const_mul, sectorAreaOn_apply]

/-- Special affine motions preserve `Affine.sectorAreaOn`:
$A_{\varphi \circ c, a, \varphi(p_0)}(s) = A_{c, a, p_0}(s)$. -/
theorem sectorAreaOn_specialAffineMotion_comp
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiffOn ℝ 1 c I) {a s : ℝ} (ha : a ∈ I)
    (hs : s ∈ I) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    sectorAreaOn (φ ∘ c) I a (φ p₀) s = sectorAreaOn c I a p₀ s := by
  have hu := ordConnected_uniqueDiffOn hI hne
  have hdiff : DifferentiableOn ℝ c I := hc.differentiableOn one_ne_zero
  rw [sectorAreaOn_apply, sectorAreaOn_apply]
  congr 1
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  have hσI : σ ∈ I := (hI.uIcc_subset ha hs) hσ
  have hsub : φ (c σ) - φ p₀ = φ.linear (c σ - p₀) := by
    have h1 := congr_fun φ.decomp (c σ)
    have h2 := congr_fun φ.decomp p₀
    dsimp at h1 h2
    rw [h1, h2, add_sub_add_right_eq_sub, ← map_sub]
  rw [Function.comp_apply, hsub, derivWithin_affineMap_comp φ hu hdiff hσI, hφ.planarDetForm_linear]

private lemma hasDerivWithinAt_sectorAreaOn {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiffOn ℝ 1 c I) {a s : ℝ} (ha : a ∈ I)
    (hs : s ∈ I) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivWithinAt (sectorAreaOn c I a p₀)
      ((1 / 2 : ℝ) * planarDetForm ![c s - p₀, derivWithin c I s]) I s := by
  have hu := ordConnected_uniqueDiffOn hI hne
  have hc' : ContinuousOn (derivWithin c I) I := by
    rw [← iteratedDerivWithin_one]
    exact hc.continuousOn_iteratedDerivWithin (by norm_num) hu
  have hg_cont : ContinuousOn (fun σ ↦ planarDetForm ![c σ - p₀, derivWithin c I σ]) I :=
    (contDiffOn_planarDetForm (n := 0)
      (contDiffOn_zero.mpr (fun t ht ↦ (hc.continuousOn t ht).sub continuousWithinAt_const))
      (contDiffOn_zero.mpr hc')).continuousOn
  exact (hasDerivWithinAt_integral_of_ordConnected hI hne hg_cont ha hs).const_mul (1 / 2 : ℝ)

/-- First derivative formula $A'(s) = \tfrac{1}{2}(c(s) - p_0) \wedge c'(s)$ for
`Affine.sectorAreaOn` (Equation `\eqref{A'}`, line 456). -/
theorem derivWithin_sectorAreaOn {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiffOn ℝ 1 c I) {a s : ℝ} (ha : a ∈ I)
    (hs : s ∈ I) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    derivWithin (sectorAreaOn c I a p₀) I s =
      (1 / 2 : ℝ) * planarDetForm ![c s - p₀, derivWithin c I s] :=
  (hasDerivWithinAt_sectorAreaOn hI hne hc ha hs p₀).derivWithin
    (ordConnected_uniqueDiffOn hI hne s hs)

/-- Second derivative formula $A''(s) = \tfrac{1}{2}(c(s) - p_0) \wedge c''(s)$ for
`Affine.sectorAreaOn` (Equation `\eqref{A''}`, lines 457–458). -/
theorem iteratedDerivWithin_two_sectorAreaOn {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nontrivial) {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiffOn ℝ 2 c I)
    {a s : ℝ} (ha : a ∈ I) (hs : s ∈ I) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    iteratedDerivWithin 2 (sectorAreaOn c I a p₀) I s =
      (1 / 2 : ℝ) * planarDetForm ![c s - p₀, iteratedDerivWithin 2 c I s] := by
  have hu := ordConnected_uniqueDiffOn hI hne
  have hc1 : ContDiffOn ℝ 1 c I := hc.of_le (by norm_num)
  have heq : Set.EqOn (derivWithin (sectorAreaOn c I a p₀) I)
      (fun t ↦ (1 / 2 : ℝ) * planarDetForm ![c t - p₀, derivWithin c I t]) I :=
    fun t ht ↦ derivWithin_sectorAreaOn hI hne hc1 ha ht p₀
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr heq (heq hs)]
  have hd0 := ((hc1.differentiableOn one_ne_zero s hs).hasDerivWithinAt).sub_const p₀
  have hd1 := hasDerivWithinAt_iteratedDerivWithin hu hc (le_refl 2) hs
  rw [iteratedDerivWithin_one] at hd1
  have hdet := ((hasDerivWithinAt_planarDetForm hd0 hd1).const_mul (1 / 2 : ℝ)).derivWithin
    (hu s hs)
  rwa [planarDetForm_self, add_zero] at hdet

/-- Third derivative formula $A'''(s) = \tfrac{1}{2}(c'(s) \wedge c''(s)) + \tfrac{1}{2}(c(s) -
p_0) \wedge c'''(s)$ for `Affine.sectorAreaOn` (Equation `\eqref{A'''}`, line 459). -/
theorem iteratedDerivWithin_three_sectorAreaOn {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nontrivial) {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiffOn ℝ 3 c I)
    {a s : ℝ} (ha : a ∈ I) (hs : s ∈ I) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    iteratedDerivWithin 3 (sectorAreaOn c I a p₀) I s =
      (1 / 2 : ℝ) * planarDetForm ![derivWithin c I s, iteratedDerivWithin 2 c I s] +
        (1 / 2 : ℝ) * planarDetForm ![c s - p₀, iteratedDerivWithin 3 c I s] := by
  have hu := ordConnected_uniqueDiffOn hI hne
  have hc2 : ContDiffOn ℝ 2 c I := hc.of_le (by norm_num)
  have hc1 : ContDiffOn ℝ 1 c I := hc.of_le (by norm_num)
  have heq : Set.EqOn (iteratedDerivWithin 2 (sectorAreaOn c I a p₀) I)
      (fun t ↦ (1 / 2 : ℝ) * planarDetForm ![c t - p₀, iteratedDerivWithin 2 c I t]) I :=
    fun t ht ↦ iteratedDerivWithin_two_sectorAreaOn hI hne hc2 ha ht p₀
  rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hs)]
  have hd0 := ((hc1.differentiableOn one_ne_zero s hs).hasDerivWithinAt).sub_const p₀
  have hd2 := hasDerivWithinAt_iteratedDerivWithin hu hc (le_refl 3) hs
  have hdet := ((hasDerivWithinAt_planarDetForm hd0 hd2).const_mul (1 / 2 : ℝ)).derivWithin
    (hu s hs)
  rw [hdet]
  ring

/-- For a $C^3$ curve $c$ on a nontrivial order-connected interval $I$, `Affine.sectorAreaOn` is
$C^3$ on $I$. -/
theorem contDiffOn_sectorAreaOn {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc3 : ContDiffOn ℝ 3 c I) {a : ℝ} (ha : a ∈ I)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ 3 (sectorAreaOn c I a p₀) I := by
  have hu := ordConnected_uniqueDiffOn hI hne
  have hc2 : ContDiffOn ℝ 2 c I := hc3.of_le (by norm_num)
  have hc1 : ContDiffOn ℝ 1 c I := hc3.of_le (by norm_num)
  have hc_sub : ContDiffOn ℝ 0 (fun t ↦ c t - p₀) I :=
    contDiffOn_zero.mpr fun t ht ↦ (hc3.continuousOn t ht).sub continuousWithinAt_const
  rw [show (3 : WithTop ℕ∞) = ((3 : ℕ) : WithTop ℕ∞) from rfl,
    contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · interval_cases m
    · rw [iteratedDerivWithin_zero]
      exact fun s hs ↦ (hasDerivWithinAt_sectorAreaOn hI hne hc1 ha hs p₀).continuousWithinAt
    · rw [iteratedDerivWithin_one]
      refine ContinuousOn.congr ?_ fun s hs ↦ derivWithin_sectorAreaOn hI hne hc1 ha hs p₀
      have hc' : ContinuousOn (derivWithin c I) I := by
        rw [← iteratedDerivWithin_one]
        exact hc3.continuousOn_iteratedDerivWithin (by norm_num) hu
      exact continuousOn_const.mul (contDiffOn_planarDetForm hc_sub
        (contDiffOn_zero.mpr hc')).continuousOn
    · refine ContinuousOn.congr ?_ fun s hs ↦
        iteratedDerivWithin_two_sectorAreaOn hI hne hc2 ha hs p₀
      exact continuousOn_const.mul (contDiffOn_planarDetForm hc_sub
        (contDiffOn_zero.mpr (hc3.continuousOn_iteratedDerivWithin (by norm_num) hu))).continuousOn
    · refine ContinuousOn.congr ?_ fun s hs ↦
        iteratedDerivWithin_three_sectorAreaOn hI hne hc3 ha hs p₀
      have hc1_cont : ContinuousOn (derivWithin c I) I := by
        rw [← iteratedDerivWithin_one]
        exact hc3.continuousOn_iteratedDerivWithin (by norm_num) hu
      have hc2_cont := hc3.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hu
      have hc3_cont := hc3.continuousOn_iteratedDerivWithin (m := 3) (by norm_num) hu
      exact (continuousOn_const.mul (contDiffOn_planarDetForm (n := 0)
          (contDiffOn_zero.mpr hc1_cont) (contDiffOn_zero.mpr hc2_cont)).continuousOn).add
        (continuousOn_const.mul (contDiffOn_planarDetForm hc_sub
          (contDiffOn_zero.mpr hc3_cont)).continuousOn)
  · interval_cases m
    · rw [iteratedDerivWithin_zero]
      exact fun s hs ↦ (hasDerivWithinAt_sectorAreaOn hI hne hc1 ha hs p₀).differentiableWithinAt
    · rw [iteratedDerivWithin_one]
      refine DifferentiableOn.congr ?_ fun s hs ↦ derivWithin_sectorAreaOn hI hne hc1 ha hs p₀
      have hd_c' : DifferentiableOn ℝ (derivWithin c I) I := by
        rw [← iteratedDerivWithin_one]
        exact hc3.differentiableOn_iteratedDerivWithin (by norm_num) hu
      exact fun s hs ↦ ((hasDerivWithinAt_planarDetForm
        (((hc1.differentiableOn one_ne_zero s hs).hasDerivWithinAt).sub_const p₀)
        (hd_c' s hs).hasDerivWithinAt).const_mul (1 / 2 : ℝ)).differentiableWithinAt
    · refine DifferentiableOn.congr ?_ fun s hs ↦
        iteratedDerivWithin_two_sectorAreaOn hI hne hc2 ha hs p₀
      have hd_c'' : DifferentiableOn ℝ (iteratedDerivWithin 2 c I) I :=
        hc3.differentiableOn_iteratedDerivWithin (by norm_num) hu
      exact fun s hs ↦ ((hasDerivWithinAt_planarDetForm
        (((hc1.differentiableOn one_ne_zero s hs).hasDerivWithinAt).sub_const p₀)
        (hd_c'' s hs).hasDerivWithinAt).const_mul (1 / 2 : ℝ)).differentiableWithinAt

/-- **Theorem 2.2 (`\label{thm:A_ode}`, lines 465–476)**: Along a $C^3$ affine unit-speed curve $c$
on a nontrivial order-connected interval $I$ with $a \in I$, the sector area function
$A(s) = A_{c, a, p_0}(s)$ is $C^3$ on $I$, satisfies the third-order linear ODE
$A'''(s) + \varkappa(s) A'(s) = \tfrac{1}{2}$, and has initial values $A(a) = 0$,
$A'(a) = \tfrac{1}{2}(c(a) - p_0) \wedge c'(a)$, and
$A''(a) = \tfrac{1}{2}(c(a) - p_0) \wedge c''(a)$. -/
theorem sectorAreaOn_ode {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc3 : ContDiffOn ℝ 3 c I)
    (hunit : IsAffineUnitSpeedOn c I) {a : ℝ} (ha : a ∈ I)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ 3 (sectorAreaOn c I a p₀) I ∧
      sectorAreaOn c I a p₀ a = 0 ∧
      derivWithin (sectorAreaOn c I a p₀) I a =
        (1 / 2 : ℝ) * planarDetForm ![c a - p₀, derivWithin c I a] ∧
      iteratedDerivWithin 2 (sectorAreaOn c I a p₀) I a =
        (1 / 2 : ℝ) * planarDetForm ![c a - p₀, iteratedDerivWithin 2 c I a] ∧
      ∀ s ∈ I,
        iteratedDerivWithin 3 (sectorAreaOn c I a p₀) I s +
          affineCurvatureOn c I s * derivWithin (sectorAreaOn c I a p₀) I s = 1 / 2 := by
  have hc2 : ContDiffOn ℝ 2 c I := hc3.of_le (by norm_num)
  have hc1 : ContDiffOn ℝ 1 c I := hc3.of_le (by norm_num)
  refine ⟨contDiffOn_sectorAreaOn hI hne hc3 ha p₀, sectorAreaOn_self c I a p₀,
    derivWithin_sectorAreaOn hI hne hc1 ha ha p₀,
    iteratedDerivWithin_two_sectorAreaOn hI hne hc2 ha ha p₀, fun s hs ↦ ?_⟩
  rw [iteratedDerivWithin_three_sectorAreaOn hI hne hc3 ha hs p₀,
    derivWithin_sectorAreaOn hI hne hc1 ha hs p₀, ← affineWronskianOn_apply, hunit.2 s hs,
    iteratedDerivWithin_three_eq_neg_affineCurvatureOn_smul hI hne hc3 hunit hs]
  have hlin := alternatingTwoForm_linear_comb planarDetForm 1 0 0 (-affineCurvatureOn c I s)
    (c s - p₀) (derivWithin c I s)
  simp only [one_smul, zero_smul, add_zero, zero_add] at hlin
  rw [hlin]
  ring

/-- Special case $p_0 = c(a)$ of **Theorem 2.2** (Section 1 line 253 and Section 4 line 996):
$A_{c, a, c(a)}$ satisfies $A(a) = A'(a) = A''(a) = 0$. -/
theorem sectorAreaOn_basepoint_init {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc2 : ContDiffOn ℝ 2 c I) {a : ℝ} (ha : a ∈ I) :
    sectorAreaOn c I a (c a) a = 0 ∧
      derivWithin (sectorAreaOn c I a (c a)) I a = 0 ∧
      iteratedDerivWithin 2 (sectorAreaOn c I a (c a)) I a = 0 := by
  have hc1 : ContDiffOn ℝ 1 c I := hc2.of_le (by norm_num)
  refine ⟨sectorAreaOn_self c I a (c a), ?_, ?_⟩
  · rw [derivWithin_sectorAreaOn hI hne hc1 ha ha (c a), sub_self, planarDetForm_apply]
    simp
  · rw [iteratedDerivWithin_two_sectorAreaOn hI hne hc2 ha ha (c a), sub_self, planarDetForm_apply]
    simp

end SectorAreaAndODE

end Papers.arxiv_2302_03809

end
