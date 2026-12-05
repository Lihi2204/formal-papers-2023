module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RetardedEquation
public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Finite-Dimensional Linear Autonomous FDEs: Solutions, Semigroup, and Compactness

This module formalizes the global well-posedness, strongly continuous solution semigroup $T(t)$,
exponential growth bound, and Arzelà–Ascoli compactness for $t > \tau$ of the linear autonomous
functional differential equation $u'(t) = L(u_t)$ in Section 2 of Xiao-Qiang Zhao, *The Linear
Stability and Basic Reproduction Numbers for Autonomous FDEs* (`arXiv:2302.12613v1`), under
standard Lean axioms.

## Main declarations

* `historyMap`: history segment extractor $u_t \in C([-\tau, 0], \mathbb{R}^m)$
* `IsLinearFdeSol`, `exists_isLinearFdeSol`, `eqOn_of_isLinearFdeSol`, `fdeSolution`
* `fdeTimeMap`, `fdeSemigroup`, `fdeSemigroup_hasGrowthBound`,
  `isCompactOperator_fdeSemigroup_of_gt`

## Source correspondence

* `main.tex`, Section 2 (lines 121–136):
  history segment $u_t$, linear autonomous FDE $u'(t) = L(u_t)$, solution $u(t, \phi)$,
  solution semigroup $T(t) \phi = u_t(\phi)$, and compactness of $T(t)$ for $t > \tau$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

/-- History segment $u_t \in C([-\tau, 0], \mathbb{R}^m)$ of $u : \mathbb{R} \to \mathbb{R}^m$
at time $t \ge 0$. -/
def historyMap {τ : ℝ} {m : ℕ} (u : ℝ → Fin m → ℝ)
    (hu : ContinuousOn u (Ici (-τ))) (t : ℝ) (ht : 0 ≤ t) : C(Icc (-τ) 0, Fin m → ℝ) :=
  ⟨fun θ ↦ u (t + θ.1),
    (ODE.continuousOn_historySegment_of_continuousOn hu fun _ hθ ↦ by
      simp only [mem_Ici]; linarith [hθ.1]).comp_continuous continuous_subtype_val fun θ ↦ θ.2⟩

theorem historyMap_def {τ : ℝ} {m : ℕ} (u : ℝ → Fin m → ℝ)
    (hu : ContinuousOn u (Ici (-τ))) (t : ℝ) (ht : 0 ≤ t) :
    historyMap u hu t ht =
      ⟨fun θ ↦ u (t + θ.1),
        (ODE.continuousOn_historySegment_of_continuousOn hu fun _ hθ ↦ by
          simp only [mem_Ici]; linarith [hθ.1]).comp_continuous
          continuous_subtype_val fun θ ↦ θ.2⟩ := rfl

@[simp, grind =] theorem historyMap_apply {τ : ℝ} {m : ℕ} (u : ℝ → Fin m → ℝ)
    (hu : ContinuousOn u (Ici (-τ))) (t : ℝ) (ht : 0 ≤ t) (θ : Icc (-τ) 0) :
    historyMap u hu t ht θ = u (t + θ.1) := rfl

private noncomputable def fdeVectorField {τ : ℝ} (_hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (φ : ℝ → Fin m → ℝ) : Fin m → ℝ := by
  classical
  exact if hφ : ContinuousOn φ (Icc (-τ) 0) then
    L ⟨fun θ ↦ φ θ.1, hφ.comp_continuous continuous_subtype_val fun θ ↦ θ.2⟩ else 0

private lemma fdeVectorField_of_continuousOn {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {φ : ℝ → Fin m → ℝ}
    (hφ : ContinuousOn φ (Icc (-τ) 0)) : fdeVectorField hτ L φ =
      L ⟨fun θ ↦ φ θ.1, hφ.comp_continuous continuous_subtype_val fun θ ↦ θ.2⟩ := by
  classical simp [fdeVectorField, hφ]

private lemma isRetardedLipschitz_fdeVectorField {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    ODE.IsRetardedLipschitz (fdeVectorField hτ L) τ ‖L‖ :=
  ⟨norm_nonneg L, fun _ _ hφ₁ hφ₂ ↦ by
    rw [fdeVectorField_of_continuousOn hτ L hφ₁, fdeVectorField_of_continuousOn hτ L hφ₂, ← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousMap.norm_le _ (ODE.historySupNorm_nonneg _ _)).mpr fun θ ↦
        ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) θ.2) (norm_nonneg L))⟩

/-- Global solution predicate for the linear autonomous FDE $u'(t) = L(u_t)$. -/
def IsLinearFdeSol {τ : ℝ} {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (u : ℝ → Fin m → ℝ) : Prop :=
  (∀ θ : Icc (-τ) 0, u θ.1 = ϕ θ) ∧ ∃ hu : ContinuousOn u (Ici (-τ)),
    ∀ (t : ℝ) (ht : 0 ≤ t), HasDerivWithinAt u (L (historyMap u hu t ht)) (Ici 0) t

theorem isLinearFdeSol_def {τ : ℝ} {m : ℕ} (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (u : ℝ → Fin m → ℝ) : IsLinearFdeSol L ϕ u =
      ((∀ θ : Icc (-τ) 0, u θ.1 = ϕ θ) ∧ ∃ hu : ContinuousOn u (Ici (-τ)),
        ∀ (t : ℝ) (ht : 0 ≤ t), HasDerivWithinAt u (L (historyMap u hu t ht)) (Ici 0) t) := rfl

@[simp, grind =] theorem isLinearFdeSol_iff {τ : ℝ} {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    {ϕ : C(Icc (-τ) 0, Fin m → ℝ)} {u : ℝ → Fin m → ℝ} : IsLinearFdeSol L ϕ u ↔
      (∀ θ : Icc (-τ) 0, u θ.1 = ϕ θ) ∧ ∃ hu : ContinuousOn u (Ici (-τ)),
        ∀ (t : ℝ) (ht : 0 ≤ t), HasDerivWithinAt u (L (historyMap u hu t ht)) (Ici 0) t := Iff.rfl

private lemma isLinearFdeSol_iff_isGlobalRetardedSol {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (u : ℝ → Fin m → ℝ) :
    IsLinearFdeSol L ϕ u ↔ ODE.IsGlobalRetardedSol τ (fdeVectorField hτ L)
      (fun θ ↦ ϕ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) θ)) u := by
  constructor
  · rintro ⟨hinit, hu, hderiv⟩
    refine ⟨fun s hs ↦ by simpa [projIcc_of_mem (neg_nonpos.mpr hτ) hs] using hinit ⟨s, hs⟩,
      hu, fun t ht ↦ ?_⟩
    rw [fdeVectorField_of_continuousOn hτ L (ODE.continuousOn_historySegment_of_continuousOn hu
      fun _ hθ ↦ by simp only [mem_Ici]; linarith [hθ.1, mem_Ici.mp ht])]
    exact hderiv t ht
  · rintro ⟨heq, hu, hderiv⟩
    refine ⟨fun θ ↦ by simpa [projIcc_of_mem (neg_nonpos.mpr hτ) θ.2] using heq θ.2,
      hu, fun t ht ↦ ?_⟩
    have hd := hderiv t ht
    rwa [fdeVectorField_of_continuousOn hτ L (ODE.continuousOn_historySegment_of_continuousOn hu
      fun _ hθ ↦ by simp only [mem_Ici]; linarith [hθ.1, ht])] at hd

theorem exists_isLinearFdeSol {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) :
    ∃ u : ℝ → Fin m → ℝ, IsLinearFdeSol L ϕ u :=
  let ⟨u, hu⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz hτ
    (isRetardedLipschitz_fdeVectorField hτ L) (ϕ.continuous.comp continuous_projIcc).continuousOn
  ⟨u, (isLinearFdeSol_iff_isGlobalRetardedSol hτ L ϕ u).mpr hu⟩

theorem eqOn_of_isLinearFdeSol {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    {ϕ : C(Icc (-τ) 0, Fin m → ℝ)} {u₁ u₂ : ℝ → Fin m → ℝ}
    (hu₁ : IsLinearFdeSol L ϕ u₁) (hu₂ : IsLinearFdeSol L ϕ u₂) : EqOn u₁ u₂ (Ici (-τ)) :=
  ODE.eqOn_of_isGlobalRetardedSol hτ (isRetardedLipschitz_fdeVectorField hτ L)
    ((isLinearFdeSol_iff_isGlobalRetardedSol hτ L ϕ u₁).mp hu₁)
    ((isLinearFdeSol_iff_isGlobalRetardedSol hτ L ϕ u₂).mp hu₂) (eqOn_refl _ _)

/-- Canonical global solution $u(\cdot, \phi) : \mathbb{R} \to \mathbb{R}^m$ of $u'(t) = L(u_t)$. -/
noncomputable def fdeSolution {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (t : ℝ) : Fin m → ℝ :=
  if t < -τ then ϕ ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩
  else Classical.choose (exists_isLinearFdeSol hτ L ϕ) t

theorem fdeSolution_def {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (t : ℝ) : fdeSolution hτ L ϕ t =
      if t < -τ then ϕ ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩
      else Classical.choose (exists_isLinearFdeSol hτ L ϕ) t := rfl

theorem isLinearFdeSol_fdeSolution {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) :
    IsLinearFdeSol L ϕ (fdeSolution hτ L ϕ) := by
  obtain ⟨hinit, hu, hderiv⟩ := Classical.choose_spec (exists_isLinearFdeSol hτ L ϕ)
  have heq : EqOn (fdeSolution hτ L ϕ) (Classical.choose (exists_isLinearFdeSol hτ L ϕ))
      (Ici (-τ)) := fun t (ht : -τ ≤ t) ↦ by simp [fdeSolution, not_lt.mpr ht]
  refine ⟨fun θ ↦ (heq θ.2.1).trans (hinit θ), hu.congr heq, fun t ht ↦ ?_⟩
  have hmap_eq : historyMap (fdeSolution hτ L ϕ) (hu.congr heq) t ht =
      historyMap (Classical.choose (exists_isLinearFdeSol hτ L ϕ)) hu t ht := by
    ext θ i; exact congrFun (heq (show -τ ≤ t + θ.1 by linarith [ht, θ.2.1])) i
  rw [hmap_eq]
  exact (hderiv t ht).congr (fun s (hs : 0 ≤ s) ↦ heq (show -τ ≤ s by linarith))
    (heq (show -τ ≤ t by linarith))

theorem eqOn_fdeSolution_of_isLinearFdeSol {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    {ϕ : C(Icc (-τ) 0, Fin m → ℝ)} {u : ℝ → Fin m → ℝ}
    (hu : IsLinearFdeSol L ϕ u) : EqOn u (fdeSolution hτ L ϕ) (Ici (-τ)) :=
  eqOn_of_isLinearFdeSol hτ hu (isLinearFdeSol_fdeSolution hτ L ϕ)

@[simp, grind =] theorem fdeSolution_apply_init {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (θ : Icc (-τ) 0) :
    fdeSolution hτ L ϕ θ.1 = ϕ θ := (isLinearFdeSol_fdeSolution hτ L ϕ).1 θ

theorem continuous_fdeSolution {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) :
    Continuous (fdeSolution hτ L ϕ) := by
  have hleft : ContinuousOn (fdeSolution hτ L ϕ) (Iic (-τ)) :=
    (continuousOn_const : ContinuousOn
      (fun _ : ℝ ↦ ϕ ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩) (Iic (-τ))).congr fun t ht ↦ by
      rcases (mem_Iic.mp ht).eq_or_lt with rfl | hlt
      · exact fdeSolution_apply_init hτ L ϕ ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩
      · simp [fdeSolution, hlt]
  simpa [Iic_union_Ici] using
    hleft.union_of_isClosed (isLinearFdeSol_fdeSolution hτ L ϕ).2.choose isClosed_Iic isClosed_Ici

theorem fdeSolution_add {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ₁ ϕ₂ : C(Icc (-τ) 0, Fin m → ℝ)) (t : ℝ) :
    fdeSolution hτ L (ϕ₁ + ϕ₂) t = fdeSolution hτ L ϕ₁ t + fdeSolution hτ L ϕ₂ t := by
  by_cases ht : t < -τ
  · simp [fdeSolution, ht]
  · obtain ⟨hinit₁, hu₁, hderiv₁⟩ := isLinearFdeSol_fdeSolution hτ L ϕ₁
    obtain ⟨hinit₂, hu₂, hderiv₂⟩ := isLinearFdeSol_fdeSolution hτ L ϕ₂
    have hsum : IsLinearFdeSol L (ϕ₁ + ϕ₂)
        (fun s ↦ fdeSolution hτ L ϕ₁ s + fdeSolution hτ L ϕ₂ s) :=
      ⟨fun θ ↦ by simp [hinit₁ θ, hinit₂ θ], hu₁.add hu₂, fun s hs ↦ by
        have hmap : historyMap (fun r ↦ fdeSolution hτ L ϕ₁ r + fdeSolution hτ L ϕ₂ r)
            (hu₁.add hu₂) s hs = historyMap (fdeSolution hτ L ϕ₁) hu₁ s hs +
              historyMap (fdeSolution hτ L ϕ₂) hu₂ s hs := by ext; rfl
        rw [hmap, map_add]; exact (hderiv₁ s hs).add (hderiv₂ s hs)⟩
    exact (eqOn_fdeSolution_of_isLinearFdeSol hτ hsum (not_lt.mp ht)).symm

theorem fdeSolution_smul {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (c : ℝ) (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (t : ℝ) :
    fdeSolution hτ L (c • ϕ) t = c • fdeSolution hτ L ϕ t := by
  by_cases ht : t < -τ
  · simp [fdeSolution, ht]
  · obtain ⟨hinit, hu, hderiv⟩ := isLinearFdeSol_fdeSolution hτ L ϕ
    have hsmul : IsLinearFdeSol L (c • ϕ) (fun s ↦ c • fdeSolution hτ L ϕ s) :=
      ⟨fun θ ↦ by simp [hinit θ], hu.const_smul c, fun s hs ↦ by
        have hmap : historyMap (fun r ↦ c • fdeSolution hτ L ϕ r) (hu.const_smul c) s hs =
            c • historyMap (fdeSolution hτ L ϕ) hu s hs := by ext; rfl
        rw [hmap, map_smul]; exact (hderiv s hs).const_smul c⟩
    exact (eqOn_fdeSolution_of_isLinearFdeSol hτ hsmul (not_lt.mp ht)).symm

@[simp, grind =] theorem fdeSolution_zero {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (t : ℝ) :
    fdeSolution hτ L 0 t = 0 := by simpa using fdeSolution_smul hτ L 0 0 t

theorem norm_historyMap_fdeSolution_le {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖historyMap (τ := τ) (fdeSolution hτ L ϕ)
      ((continuous_fdeSolution hτ L ϕ).continuousOn : ContinuousOn _ (Ici (-τ))) t ht‖ ≤
      Real.exp (‖L‖ * t) * ‖ϕ‖ := by
  have hgr := ODE.historySupNorm_historySegment_sub_le_of_isGlobalRetardedSol hτ
    (isRetardedLipschitz_fdeVectorField hτ L)
    ((isLinearFdeSol_iff_isGlobalRetardedSol hτ L ϕ _).mp (isLinearFdeSol_fdeSolution hτ L ϕ))
    ((isLinearFdeSol_iff_isGlobalRetardedSol hτ L 0 _).mp (isLinearFdeSol_fdeSolution hτ L 0)) ht
  rw [show ((fun θ ↦ ϕ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) θ)) -
      fun θ ↦ (0 : C(Icc (-τ) 0, Fin m → ℝ)) (projIcc (-τ) 0 (neg_nonpos.mpr hτ) θ)) =
      fun θ ↦ ϕ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) θ) by ext; simp,
    ODE.historySupNorm_projIcc_eq_norm hτ ϕ] at hgr
  refine ((ContinuousMap.norm_le _ (ODE.historySupNorm_nonneg _ _)).mpr fun θ ↦ ?_).trans
    (hgr.trans_eq (mul_comm _ _))
  have hcont : ContinuousOn (ODE.historySegment (fdeSolution hτ L ϕ - fdeSolution hτ L 0) t)
      (Icc (-τ) 0) := (((continuous_fdeSolution hτ L ϕ).sub (continuous_fdeSolution hτ L 0)).comp
      (continuous_const.add continuous_id)).continuousOn
  simpa [fdeSolution_zero] using ODE.norm_apply_le_historySupNorm hcont θ.2

theorem norm_fdeSolution_le {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖fdeSolution hτ L ϕ t‖ ≤ Real.exp (‖L‖ * t) * ‖ϕ‖ := by
  simpa using ((historyMap (τ := τ) (fdeSolution hτ L ϕ)
    ((continuous_fdeSolution hτ L ϕ).continuousOn : ContinuousOn _ (Ici (-τ)))
    t ht).norm_coe_le_norm ⟨0, neg_nonpos.mpr hτ, le_rfl⟩).trans
    (norm_historyMap_fdeSolution_le hτ L ϕ ht)

theorem fdeSolution_eq_integral {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    fdeSolution hτ L ϕ t = ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ +
      ∫ s in 0..t, L (historyMap (τ := τ) (fdeSolution hτ L ϕ)
        ((continuous_fdeSolution hτ L ϕ).continuousOn : ContinuousOn _ (Ici (-τ)))
        (max s 0) (le_max_right s 0)) := by
  have hsol := (isLinearFdeSol_iff_isGlobalRetardedSol hτ L ϕ _).mp
    (isLinearFdeSol_fdeSolution hτ L ϕ)
  rw [((ODE.isGlobalRetardedSol_iff_integral hτ (isRetardedLipschitz_fdeVectorField hτ L)
    hsol.continuousOn).mp hsol).2 t ht,
    projIcc_of_mem (neg_nonpos.mpr hτ) ⟨neg_nonpos.mpr hτ, le_rfl⟩]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  have hseg : ContinuousOn (ODE.historySegment (fdeSolution hτ L ϕ) s) (Icc (-τ) 0) :=
    ((continuous_fdeSolution hτ L ϕ).comp (continuous_const.add continuous_id)).continuousOn
  rw [fdeVectorField_of_continuousOn hτ L hseg]; congr 1; ext θ i; simp [max_eq_left hs.1]

/-- Time-$t$ history evolution operator `fdeTimeMap` as a continuous linear map. -/
noncomputable def fdeTimeMap {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (t : ℝ≥0) :
    C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] C(Icc (-τ) 0, Fin m → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ϕ ↦ historyMap (τ := τ) (fdeSolution hτ L ϕ)
        ((continuous_fdeSolution hτ L ϕ).continuousOn : ContinuousOn _ (Ici (-τ)))
        (t : ℝ) t.coe_nonneg
      map_add' := fun _ _ ↦ by ext; simp [fdeSolution_add]
      map_smul' := fun _ _ ↦ by ext; simp [fdeSolution_smul] }
    (Real.exp (‖L‖ * (t : ℝ))) (fun ϕ ↦ norm_historyMap_fdeSolution_le hτ L ϕ t.coe_nonneg)

theorem fdeTimeMap_def {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (t : ℝ≥0)
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (θ : Icc (-τ) 0) :
    fdeTimeMap hτ L t ϕ θ = fdeSolution hτ L ϕ ((t : ℝ) + θ.1) := rfl

@[simp, grind =] theorem fdeTimeMap_apply {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (t : ℝ≥0)
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (θ : Icc (-τ) 0) :
    fdeTimeMap hτ L t ϕ θ = fdeSolution hτ L ϕ ((t : ℝ) + θ.1) := rfl

/-- Strongly continuous solution semigroup $T(t)$ of $u'(t) = L(u_t)$. -/
noncomputable def fdeSemigroup {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    TauCeti.Semigroups.StronglyContinuousSemigroup C(Icc (-τ) 0, Fin m → ℝ) where
  toFun := fdeTimeMap hτ L
  map_zero' := by
    ext ϕ θ i; change fdeSolution hτ L ϕ ((0 : ℝ) + θ.1) i = ϕ θ i
    rw [zero_add, fdeSolution_apply_init]
  map_add' s t := by
    ext ϕ θ i
    change fdeSolution hτ L ϕ (((s : ℝ) + (t : ℝ)) + θ.1) i =
      fdeSolution hτ L (fdeTimeMap hτ L t ϕ) ((s : ℝ) + θ.1) i
    have heq := ODE.eqOn_of_isGlobalRetardedSol hτ (isRetardedLipschitz_fdeVectorField hτ L)
      (((isLinearFdeSol_iff_isGlobalRetardedSol hτ L ϕ _).mp
        (isLinearFdeSol_fdeSolution hτ L ϕ)).shift t.coe_nonneg)
      ((isLinearFdeSol_iff_isGlobalRetardedSol hτ L (fdeTimeMap hτ L t ϕ) _).mp
        (isLinearFdeSol_fdeSolution hτ L (fdeTimeMap hτ L t ϕ))) fun r hr ↦ by
          simp only [ODE.historySegment_apply, projIcc_of_mem (neg_nonpos.mpr hτ) hr]; rfl
    have hval := congrFun (heq (show -τ ≤ (s : ℝ) + θ.1 by linarith [s.coe_nonneg, θ.2.1])) i
    simp only [ODE.historySegment_apply] at hval
    rwa [show (t : ℝ) + ((s : ℝ) + θ.1) = ((s : ℝ) + (t : ℝ)) + θ.1 by ring] at hval
  continuousAt_zero' ϕ := by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        ((continuous_fdeSolution hτ L ϕ).continuousOn : ContinuousOn _ (Icc (-τ) 1)))
      (ε / 2) (half_pos hε)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht_dist ↦ ?_⟩
    have ht_lt_δ : (t : ℝ) < δ := by
      simpa [NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using ht_dist.trans_le (min_le_left δ 1)
    have ht_lt_1 : (t : ℝ) < 1 := by
      simpa [NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using ht_dist.trans_le (min_le_right δ 1)
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun θ ↦ ?_)
      (half_lt_self hε)
    change ‖fdeSolution hτ L ϕ ((t : ℝ) + θ.1) - fdeSolution hτ L ϕ ((0 : ℝ) + θ.1)‖ ≤ ε / 2
    rw [← dist_eq_norm]
    exact (hδ_spec ((t : ℝ) + θ.1) ⟨by linarith [t.coe_nonneg, θ.2.1], by linarith [θ.2.2]⟩
      ((0 : ℝ) + θ.1) ⟨by linarith [θ.2.1], by linarith [θ.2.2, hτ]⟩
      (by simpa [Real.dist_eq, abs_of_nonneg t.coe_nonneg] using ht_lt_δ)).le

theorem fdeSemigroup_def {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (t : ℝ≥0)
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (θ : Icc (-τ) 0) :
    fdeSemigroup hτ L t ϕ θ = fdeSolution hτ L ϕ ((t : ℝ) + θ.1) := rfl

@[simp, grind =] theorem fdeSemigroup_apply {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (t : ℝ≥0)
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (θ : Icc (-τ) 0) :
    fdeSemigroup hτ L t ϕ θ = fdeSolution hτ L ϕ ((t : ℝ) + θ.1) := rfl

theorem fdeSemigroup_realOperator_apply {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (θ : Icc (-τ) 0) :
    (fdeSemigroup hτ L).realOperator t ϕ θ = fdeSolution hτ L ϕ (t + θ.1) := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, fdeSemigroup_apply,
    Real.coe_toNNReal t ht]

theorem fdeSemigroup_hasGrowthBound {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    (fdeSemigroup hτ L).HasGrowthBound ‖L‖ 1 := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ϕ ↦ ?_
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change ‖historyMap (τ := τ) (fdeSolution hτ L ϕ)
    ((continuous_fdeSolution hτ L ϕ).continuousOn : ContinuousOn _ (Ici (-τ)))
    (t.toNNReal : ℝ) t.toNNReal.coe_nonneg‖ ≤ Real.exp (‖L‖ * t) * ‖ϕ‖
  simpa [Real.coe_toNNReal t ht] using norm_historyMap_fdeSolution_le hτ L ϕ t.toNNReal.coe_nonneg

private lemma norm_fdeSolution_sub_le_of_mem_Icc {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) {T s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T) :
    ‖fdeSolution hτ L ϕ s₁ - fdeSolution hτ L ϕ s₂‖ ≤
      (‖L‖ * Real.exp (‖L‖ * T) * ‖ϕ‖) * |s₁ - s₂| := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [norm_sub_rev, abs_sub_comm]; exact this hs₂ hs₁ (le_of_not_ge hle)
  let hcont_u : ContinuousOn (fdeSolution hτ L ϕ) (Ici (-τ)) :=
    (continuous_fdeSolution hτ L ϕ).continuousOn
  let H : C(ℝ, C(Icc (-τ) 0, Fin m → ℝ)) := ContinuousMap.curry
    ⟨fun p : ℝ × Icc (-τ) 0 ↦ fdeSolution hτ L ϕ (max p.1 0 + p.2.1),
      (continuous_fdeSolution hτ L ϕ).comp
        (((continuous_id.max continuous_const).comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd))⟩
  let g : ℝ → Fin m → ℝ := fun s ↦ L (H s)
  have hg_cont : Continuous g := L.continuous.comp H.continuous
  have hint₁ := fdeSolution_eq_integral hτ L ϕ hs₁.1
  have hint₂ := fdeSolution_eq_integral hτ L ϕ hs₂.1
  have hHeq : ∀ s : ℝ, historyMap (τ := τ) (fdeSolution hτ L ϕ) hcont_u
      (max s 0) (le_max_right s 0) = H s := fun s ↦ by ext θ i; rfl
  simp_rw [hHeq] at hint₁ hint₂
  have hdiff : fdeSolution hτ L ϕ s₁ - fdeSolution hτ L ϕ s₂ =
      -(∫ s in s₁..s₂, g s ∂MeasureTheory.volume) := by
    rw [hint₁, hint₂]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 s₁)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) s₁ s₂)
    dsimp only [g] at hsplit ⊢
    rw [← hsplit]; abel
  rw [hdiff, norm_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr hle)])
  rw [uIoc_of_le hle] at hs
  have hs0 : 0 ≤ s := hs₁.1.trans hs.1.le
  have hsT : s ≤ T := hs.2.trans hs₂.2
  dsimp only [g]; rw [← hHeq s]
  refine (L.le_opNorm _).trans ?_
  have hhist := norm_historyMap_fdeSolution_le hτ L ϕ (le_max_right s 0)
  have hmax_eq : historyMap (τ := τ) (fdeSolution hτ L ϕ) hcont_u (max s 0) (le_max_right s 0) =
      historyMap (τ := τ) (fdeSolution hτ L ϕ) hcont_u s hs0 := by
    ext θ i; simp [max_eq_left hs0]
  rw [hmax_eq] at hhist ⊢
  rw [max_eq_left hs0] at hhist
  calc ‖L‖ * ‖historyMap (τ := τ) (fdeSolution hτ L ϕ) hcont_u s hs0‖
      ≤ ‖L‖ * (Real.exp (‖L‖ * s) * ‖ϕ‖) := mul_le_mul_of_nonneg_left hhist (norm_nonneg L)
    _ ≤ ‖L‖ * (Real.exp (‖L‖ * T) * ‖ϕ‖) := by gcongr
    _ = ‖L‖ * Real.exp (‖L‖ * T) * ‖ϕ‖ := by ring

/-- **Compactness of the FDE solution semigroup for $t > \tau$** via Arzelà–Ascoli. -/
theorem isCompactOperator_fdeSemigroup_of_gt {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {t : ℝ≥0} (ht : τ < (t : ℝ)) :
    IsCompactOperator (fdeSemigroup hτ L t) := by
  let X := C(Icc (-τ) 0, Fin m → ℝ)
  let T_op : X →L[ℝ] X := fdeSemigroup hτ L t
  refine (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image ⇑T_op).mpr
    ⟨closedBall 0 1, closedBall_mem_nhds 0 zero_lt_one, ?_⟩
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc (-τ) 0) (Fin m → ℝ)
  let A_set : Set X := ⇑T_op '' closedBall 0 1
  let B_set : Set (BoundedContinuousFunction (Icc (-τ) 0) (Fin m → ℝ)) := e '' A_set
  let K_val : Set (Fin m → ℝ) := closedBall 0 (Real.exp (‖L‖ * (t : ℝ)))
  have hin_K : ∀ (f : BoundedContinuousFunction (Icc (-τ) 0) (Fin m → ℝ)) (θ : Icc (-τ) 0),
      f ∈ B_set → f θ ∈ K_val := by
    rintro _ θ ⟨_, ⟨ϕ, hϕ, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hϕ ⊢
    have hs_nn : 0 ≤ (t : ℝ) + θ.1 := by linarith [θ.2.1]
    have hs_le : (t : ℝ) + θ.1 ≤ (t : ℝ) := by linarith [θ.2.2]
    change ‖fdeSolution hτ L ϕ ((t : ℝ) + θ.1)‖ ≤ Real.exp (‖L‖ * (t : ℝ))
    calc ‖fdeSolution hτ L ϕ ((t : ℝ) + θ.1)‖
        ≤ Real.exp (‖L‖ * ((t : ℝ) + θ.1)) * ‖ϕ‖ := norm_fdeSolution_le hτ L ϕ hs_nn
      _ ≤ Real.exp (‖L‖ * (t : ℝ)) * 1 := by gcongr
      _ = Real.exp (‖L‖ * (t : ℝ)) := mul_one _
  let M_lip : ℝ := ‖L‖ * Real.exp (‖L‖ * (t : ℝ)) + 1
  have hM_pos : 0 < M_lip := by positivity
  have hequicont : Equicontinuous (fun f : B_set ↦ (f.1 : Icc (-τ) 0 → (Fin m → ℝ))) := by
    intro θ₁
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / M_lip, div_pos hε hM_pos, fun θ₂ hdist f ↦ ?_⟩
    rcases f with ⟨_, ⟨_, ⟨ϕ, hϕ, rfl⟩, rfl⟩⟩
    rw [mem_closedBall_zero_iff] at hϕ
    change dist (fdeSolution hτ L ϕ ((t : ℝ) + θ₁.1))
      (fdeSolution hτ L ϕ ((t : ℝ) + θ₂.1)) < ε
    rw [dist_eq_norm]
    have hs₁ : (t : ℝ) + θ₁.1 ∈ Icc 0 (t : ℝ) := ⟨by linarith [θ₁.2.1], by linarith [θ₁.2.2]⟩
    have hs₂ : (t : ℝ) + θ₂.1 ∈ Icc 0 (t : ℝ) := ⟨by linarith [θ₂.2.1], by linarith [θ₂.2.2]⟩
    have hlip := norm_fdeSolution_sub_le_of_mem_Icc hτ L ϕ hs₁ hs₂
    rw [show ((t : ℝ) + θ₁.1) - ((t : ℝ) + θ₂.1) = θ₁.1 - θ₂.1 by ring] at hlip
    have hdist' : |θ₁.1 - θ₂.1| < ε / M_lip := by
      simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hdist
    calc ‖fdeSolution hτ L ϕ ((t : ℝ) + θ₁.1) - fdeSolution hτ L ϕ ((t : ℝ) + θ₂.1)‖
        ≤ (‖L‖ * Real.exp (‖L‖ * (t : ℝ)) * ‖ϕ‖) * |θ₁.1 - θ₂.1| := hlip
      _ ≤ M_lip * |θ₁.1 - θ₂.1| := mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (by positivity) hϕ).trans (by dsimp only [M_lip]; linarith))
          (abs_nonneg _)
      _ < M_lip * (ε / M_lip) := mul_lt_mul_of_pos_left hdist' hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hB_cpt : IsCompact (closure B_set) :=
    BoundedContinuousFunction.arzela_ascoli K_val (isCompact_closedBall 0 _) B_set hin_K hequicont
  have himg_eq : e.symm '' closure B_set = closure A_set := by
    have h1 := e.symm.toHomeomorph.image_closure B_set
    have h2 : e.symm '' B_set = A_set := by ext g; simp [B_set]
    simpa [h2] using h1
  change IsCompact (closure A_set)
  rw [← himg_eq]
  exact hB_cpt.image e.symm.continuous

end Papers.arxiv_2302_12613
