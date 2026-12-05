module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Lotoreichik, "Improved inequalities between Dirichlet and Neumann eigenvalues of the
biharmonic operator", arXiv:2305.18075v1, https://arxiv.org/abs/2305.18075, published in Proc. Amer.
Math. Soc. (2024), https://doi.org/10.1090/proc/16749. Original paper copyright (c) 2023 Vladimir
Lotoreichik (arXiv preprint, 2023; published in Proc. Amer. Math. Soc., 2024), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2305_18075/README.md. -/

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Geometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2305_18075.H2Space
public import Papers.arxiv_2305_18075.TrialModes
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import PaperLib.Analysis.PDE.Biharmonic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2305_18075.UniqueContinuation

/-!
# Reflection-Symmetric Trial Modes and Quadratic-Form Estimates

This module formalizes the reflection-symmetric trial-subspace construction and biharmonic
quadratic-form estimates from Section 4 of Vladimir Lotoreichik,
*Improved inequalities between Dirichlet and Neumann eigenvalues of the biharmonic operator*
(`arXiv:2305.18075v1`, Proc. Amer. Math. Soc. 2024).

## Main declarations

* Hyperplane reflections `TauCeti.PDE.coordReflect` (Equation (1.4)) and domain symmetry
  predicate `Papers.arxiv_2305_18075.IsReflectionSymmetric` (verified on centered balls by
  `Papers.arxiv_2305_18075.isReflectionSymmetric_ball_zero`).
* Symmetric trial family `Papers.arxiv_2305_18075.symmMode` (Equation (4.2)), its linear
  independence `Papers.arxiv_2305_18075.linearIndependent_symmMode`, reflection-induced `L²(Ω)`
  orthogonality (`Papers.arxiv_2305_18075.inner_symmMode_zero_of_two_le`,
  `Papers.arxiv_2305_18075.inner_symmMode_one_of_two_le`,
  `Papers.arxiv_2305_18075.inner_symmMode_of_two_le_ne`; Equations (4.3)–(4.5)),
  disjointness from `H²₀(Ω)` (`Papers.arxiv_2305_18075.disjoint_wkp0Submodule_span_symmMode`),
  cross-term and pure-mode identities (`Papers.arxiv_2305_18075.biharmonicBilin_symmMode_sum`,
  `Papers.arxiv_2305_18075.biharmonicForm_symmMode_sum`; Equations (4.8), (4.9)), and
  the symmetric trial-subspace theorem
  `Papers.arxiv_2305_18075.exists_trialSubspace_add_dim_succ_of_isReflectionSymmetric`.

## Source correspondence

* `arXiv:2305.18075v1` (`ineq_biLap_final.tex`):
  * Equation (1.4), Section 4, Equations (4.2)–(4.9):
    `TauCeti.PDE.coordReflect`, `Papers.arxiv_2305_18075.IsReflectionSymmetric`,
    `Papers.arxiv_2305_18075.symmMode`,
    `Papers.arxiv_2305_18075.linearIndependent_symmMode`,
    `Papers.arxiv_2305_18075.biharmonicBilin_symmMode_sum`,
    `Papers.arxiv_2305_18075.biharmonicForm_symmMode_sum`,
    `Papers.arxiv_2305_18075.exists_trialSubspace_add_dim_succ_of_isReflectionSymmetric`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_18075

open TauCeti TauCeti.PDE.Biharmonic
open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped RealInnerProductSpace Topology

/-! ### Reflection-Symmetric Trial Modes (Section 4) -/

section ReflectionSymmetricModes

/-- Reflection-symmetry predicate on `Ω ⊆ ℝ^d`:
`TauCeti.PDE.coordReflect l '' Ω = Ω` for every coordinate index `l` with `l.1 ≠ 0` (i.e.
1-indexed `l ∈ {2, ..., d}`). -/
def IsReflectionSymmetric {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ l : Fin d, l.1 ≠ 0 → TauCeti.PDE.coordReflect l '' Ω = Ω

theorem isReflectionSymmetric_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsReflectionSymmetric Ω =
      (∀ l : Fin d, l.1 ≠ 0 → TauCeti.PDE.coordReflect l '' Ω = Ω) :=
  rfl

@[simp, grind =]
theorem isReflectionSymmetric_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsReflectionSymmetric Ω ↔
      ∀ l : Fin d, l.1 ≠ 0 → TauCeti.PDE.coordReflect l '' Ω = Ω :=
  Iff.rfl

/-- Every open ball centered at the origin is reflection-symmetric. -/
theorem isReflectionSymmetric_ball_zero {d : ℕ} (r : ℝ) :
    IsReflectionSymmetric (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  intro l _
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right] using hy
  · intro hx
    refine ⟨TauCeti.PDE.coordReflect l x, ?_, TauCeti.PDE.coordReflect_coordReflect l x⟩
    simpa [Metric.mem_ball, dist_zero_right] using hx

/-- The `d + 1` symmetric trial modes in `H²(Ω)` (`hd : 2 ≤ d`):
`v_0(x) = sin(ω x₀)`, `v_1(x) = cos(ω x₀)`, and `v_k(x) = sin(ω x_{k-1})` for `2 ≤ k ≤ d`. -/
def symmMode {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d) (ω : ℝ) :
    Fin (d + 1) → Wkp volume Ω 2 2 := fun k ↦
  if k.1 = 0 then
    sinMode hb (ω • EuclideanSpace.single ⟨0, by omega⟩ 1)
  else if k.1 = 1 then
    cosMode hb (ω • EuclideanSpace.single ⟨0, by omega⟩ 1)
  else
    sinMode hb (ω • EuclideanSpace.single ⟨k.1 - 1, by omega⟩ 1)

theorem symmMode_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d) (ω : ℝ)
    (k : Fin (d + 1)) :
    symmMode hb hd ω k =
      if k.1 = 0 then
        sinMode hb (ω • EuclideanSpace.single ⟨0, by omega⟩ 1)
      else if k.1 = 1 then
        cosMode hb (ω • EuclideanSpace.single ⟨0, by omega⟩ 1)
      else
        sinMode hb (ω • EuclideanSpace.single ⟨k.1 - 1, by omega⟩ 1) :=
  rfl

@[simp, grind =]
theorem symmMode_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d) (ω : ℝ) :
    symmMode hb hd ω 0 = sinMode hb (ω • EuclideanSpace.single ⟨0, by omega⟩ 1) := rfl

@[simp, grind =]
theorem symmMode_one {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d) (ω : ℝ) :
    symmMode hb hd ω 1 = cosMode hb (ω • EuclideanSpace.single ⟨0, by omega⟩ 1) := by
  have h1 : (1 : Fin (d + 1)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < d + 1)]
  simp only [symmMode, h1, one_ne_zero, ↓reduceIte]

theorem symmMode_of_two_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d) (ω : ℝ)
    {k : Fin (d + 1)} (hk : 2 ≤ k.1) :
    symmMode hb hd ω k = sinMode hb (ω • EuclideanSpace.single ⟨k.1 - 1, by omega⟩ 1) := by
  have h0 : k.1 ≠ 0 := by omega
  have h1 : k.1 ≠ 1 := by omega
  simp only [symmMode, h0, ↓reduceIte, h1]

private def symmModeFun {d : ℕ} (hd : 2 ≤ d) (ω : ℝ) (k : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  if k.1 = 0 then
    sinInnerFun (ω • EuclideanSpace.single ⟨0, by omega⟩ 1)
  else if k.1 = 1 then
    cosInnerFun (ω • EuclideanSpace.single ⟨0, by omega⟩ 1)
  else
    sinInnerFun (ω • EuclideanSpace.single ⟨k.1 - 1, by omega⟩ 1)

private theorem symmModeFun_contDiff {d : ℕ} (hd : 2 ≤ d) (ω : ℝ) (k : Fin (d + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (symmModeFun hd ω k) := by
  dsimp only [symmModeFun]
  split_ifs <;> [exact contDiff_sinInnerFun _; exact contDiff_cosInnerFun _;
    exact contDiff_sinInnerFun _]

private theorem inner_smul_single_eq {d : ℕ} (ω : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪ω • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = ω * x i := by
  rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left]
  simp

private theorem norm_smul_single_sq {d : ℕ} (ω : ℝ) (i : Fin d) :
    ‖ω • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ω ^ 2 := by
  have hsingle : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  rw [norm_smul, Real.norm_eq_abs, hsingle, mul_one, sq_abs]

private theorem norm_smul_single_pow_four {d : ℕ} (ω : ℝ) (i : Fin d) :
    ‖ω • EuclideanSpace.single i (1 : ℝ)‖ ^ 4 = ω ^ 4 := by
  calc ‖ω • EuclideanSpace.single i (1 : ℝ)‖ ^ 4
      = (‖ω • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) ^ 2 := by ring
    _ = (ω ^ 2) ^ 2 := by rw [norm_smul_single_sq]
    _ = ω ^ 4 := by ring

private theorem value_symmMode_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d) (ω : ℝ)
    (k : Fin (d + 1)) :
    (Wkp.value 2 (symmMode hb hd ω k) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] symmModeFun hd ω k := by
  by_cases h0 : k.1 = 0
  · have hk0 : k = 0 := Fin.ext h0
    subst hk0
    rw [symmMode_zero]
    exact (value_sinMode_ae hb _).trans (ae_of_all _ fun _ ↦ rfl)
  · by_cases h1 : k.1 = 1
    · have h1v : (1 : Fin (d + 1)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < d + 1)]
      have hk1 : k = 1 := Fin.ext (h1.trans h1v.symm)
      subst hk1
      rw [symmMode_one]
      refine (value_cosMode_ae hb _).trans (ae_of_all _ fun x ↦ ?_)
      rw [symmModeFun, ite_eq_right (by rw [h1v]; omega), ite_eq_left h1v]
    · rw [symmMode_of_two_le hb hd ω (by omega)]
      refine (value_sinMode_ae hb _).trans (ae_of_all _ fun x ↦ ?_)
      simp [symmModeFun, h0, h1]

private theorem partialDeriv_sinInner_single {d : ℕ} (ω : ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv j (sinInnerFun (ω • EuclideanSpace.single i 1)) x =
      if j = i then ω * Real.cos (ω * x i) else 0 := by
  rw [partialDeriv_sinInnerFun, cosInnerFun_apply, inner_smul_single_eq]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem partialDeriv_cosInner_single {d : ℕ} (ω : ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv j (cosInnerFun (ω • EuclideanSpace.single i 1)) x =
      if j = i then -ω * Real.sin (ω * x i) else 0 := by
  rw [partialDeriv_cosInnerFun, sinInnerFun_apply, inner_smul_single_eq]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem partialDeriv2_sinInner_single {d : ℕ} (ω : ℝ) (i j k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j
        (sinInnerFun (ω • EuclideanSpace.single k 1))) x =
      if i = k ∧ j = k then -(ω ^ 2) * Real.sin (ω * x k) else 0 := by
  rw [partialDeriv2_sinInnerFun, sinInnerFun_apply, inner_smul_single_eq]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hik; subst hjk
    simp [PiLp.smul_apply, smul_eq_mul, sq]
  · simp [hik, hjk]
  · simp [hik, hjk]
  · simp [hik, hjk]

private theorem partialDeriv2_cosInner_single {d : ℕ} (ω : ℝ) (i j k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j
        (cosInnerFun (ω • EuclideanSpace.single k 1))) x =
      if i = k ∧ j = k then -(ω ^ 2) * Real.cos (ω * x k) else 0 := by
  rw [partialDeriv2_cosInnerFun, cosInnerFun_apply, inner_smul_single_eq]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hik; subst hjk
    simp [PiLp.smul_apply, smul_eq_mul, sq]
  · simp [hik, hjk]
  · simp [hik, hjk]
  · simp [hik, hjk]

private theorem partialDeriv_symmModeFun_eq {d : ℕ} (hd : 2 ≤ d) (ω : ℝ) (j : Fin d)
    (k : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv j (symmModeFun hd ω k) x =
      if k.1 = 0 then
        if j = ⟨0, by omega⟩ then ω * Real.cos (ω * x ⟨0, by omega⟩) else 0
      else if k.1 = 1 then
        if j = ⟨0, by omega⟩ then -ω * Real.sin (ω * x ⟨0, by omega⟩) else 0
      else
        if j = ⟨k.1 - 1, by omega⟩ then ω * Real.cos (ω * x ⟨k.1 - 1, by omega⟩) else 0 := by
  by_cases h0 : k.1 = 0
  · simp only [symmModeFun, h0, ↓reduceIte, partialDeriv_sinInner_single]
  · by_cases h1 : k.1 = 1
    · rw [show symmModeFun hd ω k = cosInnerFun (ω • EuclideanSpace.single ⟨0, by omega⟩ 1) from by
        simp [symmModeFun, h1]]
      rw [partialDeriv_cosInner_single]
      simp [h1]
    · simp only [symmModeFun, h0, ↓reduceIte, h1, partialDeriv_sinInner_single]

private theorem partialDeriv2_symmModeFun_eq {d : ℕ} (hd : 2 ≤ d) (ω : ℝ) (j : Fin d)
    (k : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv j
        (PaperLib.Analysis.PDE.partialDeriv j (symmModeFun hd ω k)) x =
      if k.1 = 0 then
        if j = ⟨0, by omega⟩ then -(ω ^ 2) * Real.sin (ω * x ⟨0, by omega⟩) else 0
      else if k.1 = 1 then
        if j = ⟨0, by omega⟩ then -(ω ^ 2) * Real.cos (ω * x ⟨0, by omega⟩) else 0
      else
        if j = ⟨k.1 - 1, by omega⟩ then -(ω ^ 2) * Real.sin (ω * x ⟨k.1 - 1, by omega⟩) else 0 := by
  by_cases h0 : k.1 = 0
  · simp only [symmModeFun, h0, ↓reduceIte, partialDeriv2_sinInner_single, and_self]
  · by_cases h1 : k.1 = 1
    · rw [show symmModeFun hd ω k = cosInnerFun (ω • EuclideanSpace.single ⟨0, by omega⟩ 1) from by
        simp [symmModeFun, h1]]
      rw [partialDeriv2_cosInner_single]
      simp [h1]
    · simp only [symmModeFun, h0, ↓reduceIte, h1, partialDeriv2_sinInner_single, and_self]

private theorem partialDeriv_sum_symmModeFun_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ω : ℝ} (c : Fin (d + 1) → ℝ)
    (hF_zero_on : EqOn (fun x ↦ ∑ l : Fin (d + 1), c l * symmModeFun hd ω l x) 0
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (j : Fin d) :
    ∑ l : Fin (d + 1), c l * PaperLib.Analysis.PDE.partialDeriv j (symmModeFun hd ω l) x₀ = 0 := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ l : Fin (d + 1), c l * symmModeFun hd ω l x
  have hF_nhds : F =ᶠ[𝓝 x₀] 0 :=
    Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx₀) fun y hy ↦ hF_zero_on hy
  have h0 : PaperLib.Analysis.PDE.partialDeriv j F x₀ = 0 := by
    rw [PaperLib.Analysis.PDE.partialDeriv_congr_nhds j hF_nhds,
      PaperLib.Analysis.PDE.partialDeriv_zero]
  rw [← h0]
  have hdiff : ∀ l ∈ Finset.univ,
      DifferentiableAt ℝ (fun y ↦ c l * symmModeFun hd ω l y) x₀ := fun l _ ↦
    ((symmModeFun_contDiff hd ω l).differentiable (by simp) x₀).const_mul (c l)
  rw [show F = fun y ↦ ∑ l : Fin (d + 1), c l * symmModeFun hd ω l y from rfl,
    PaperLib.Analysis.PDE.partialDeriv_sum Finset.univ j hdiff]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simpa only [smul_eq_mul] using (PaperLib.Analysis.PDE.partialDeriv_const_smul j (c l)
    ((symmModeFun_contDiff hd ω l).differentiable (by simp) x₀)).symm

private theorem partialDeriv2_sum_symmModeFun_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ω : ℝ} (c : Fin (d + 1) → ℝ)
    (hF_zero_on : EqOn (fun x ↦ ∑ l : Fin (d + 1), c l * symmModeFun hd ω l x) 0
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (j : Fin d) :
    ∑ l : Fin (d + 1),
      c l * PaperLib.Analysis.PDE.partialDeriv j
        (PaperLib.Analysis.PDE.partialDeriv j (symmModeFun hd ω l)) x₀ =
      0 := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ l : Fin (d + 1), c l * symmModeFun hd ω l x
  have hderiv_nhds : PaperLib.Analysis.PDE.partialDeriv j F =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [Ω.isOpen.eventually_mem hx₀] with y hy
    have hy_nhds : F =ᶠ[𝓝 y] 0 :=
      Filter.eventually_of_mem (Ω.isOpen.mem_nhds hy) fun z hz ↦ hF_zero_on hz
    rw [PaperLib.Analysis.PDE.partialDeriv_congr_nhds j hy_nhds]
    exact PaperLib.Analysis.PDE.partialDeriv_zero j y
  have h0 :
      PaperLib.Analysis.PDE.partialDeriv j (PaperLib.Analysis.PDE.partialDeriv j F) x₀ = 0 := by
    rw [PaperLib.Analysis.PDE.partialDeriv_congr_nhds j hderiv_nhds]
    exact PaperLib.Analysis.PDE.partialDeriv_zero j x₀
  rw [← h0]
  have hfun : PaperLib.Analysis.PDE.partialDeriv j F =
      fun y ↦ ∑ l : Fin (d + 1), c l *
        PaperLib.Analysis.PDE.partialDeriv j (symmModeFun hd ω l) y := by
    funext y
    have hdiff : ∀ l ∈ Finset.univ,
        DifferentiableAt ℝ (fun z ↦ c l * symmModeFun hd ω l z) y := fun l _ ↦
      ((symmModeFun_contDiff hd ω l).differentiable (by simp) y).const_mul (c l)
    rw [show F = fun z ↦ ∑ l : Fin (d + 1), c l * symmModeFun hd ω l z from rfl,
      PaperLib.Analysis.PDE.partialDeriv_sum Finset.univ j hdiff]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simpa only [smul_eq_mul] using PaperLib.Analysis.PDE.partialDeriv_const_smul j (c l)
      ((symmModeFun_contDiff hd ω l).differentiable (by simp) y)
  have hdiff2 : ∀ l ∈ Finset.univ,
      DifferentiableAt ℝ
        (fun y ↦ c l * PaperLib.Analysis.PDE.partialDeriv j (symmModeFun hd ω l) y) x₀ :=
    fun l _ ↦
      ((contDiff_partialDeriv (m := 1)
        ((symmModeFun_contDiff hd ω l).of_le
          (by simp : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
        (by norm_num) j).differentiable one_ne_zero x₀).const_mul (c l)
  rw [hfun, PaperLib.Analysis.PDE.partialDeriv_sum Finset.univ j hdiff2]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simpa only [smul_eq_mul] using (PaperLib.Analysis.PDE.partialDeriv_const_smul j (c l)
    ((contDiff_partialDeriv (m := 1)
      ((symmModeFun_contDiff hd ω l).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
      (by norm_num) j).differentiable one_ne_zero x₀)).symm

private theorem coeff_zero_one_eq_zero_of_symmModeFun {d : ℕ} (hd : 2 ≤ d)
    {ω : ℝ} (hω : ω ≠ 0) (c : Fin (d + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hsum1 : ∑ l : Fin (d + 1),
      c l * PaperLib.Analysis.PDE.partialDeriv ⟨0, by omega⟩ (symmModeFun hd ω l) x₀ = 0)
    (hsum2 : ∑ l : Fin (d + 1),
      c l * PaperLib.Analysis.PDE.partialDeriv ⟨0, by omega⟩
        (PaperLib.Analysis.PDE.partialDeriv ⟨0, by omega⟩ (symmModeFun hd ω l)) x₀ = 0) :
    c 0 = 0 ∧ c 1 = 0 := by
  let j0 : Fin d := ⟨0, by omega⟩
  have hfin_split : ∀ (f : Fin d → ℝ),
      (∑ i : Fin d, f i) = f ⟨0, by omega⟩ + ∑ m : Fin (d - 1), f ⟨m.1 + 1, by omega⟩ := by
    intro f
    have hd_eq : d = (d - 1) + 1 := by omega
    have h1 : ∀ {n : ℕ} (hn : d = n + 1) (g : Fin d → ℝ),
        (∑ i : Fin d, g i) = g ⟨0, by omega⟩ + ∑ m : Fin n, g ⟨m.1 + 1, by omega⟩ := by
      intro n hn g; subst hn; rw [Fin.sum_univ_succ]; rfl
    exact h1 hd_eq f
  have h1v : (1 : Fin (d + 1)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < d + 1)]
  have hsucc0 : (Fin.succ ⟨0, by omega⟩ : Fin (d + 1)) = 1 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < d + 1)])
  change ∑ l : Fin (d + 1),
      c l * PaperLib.Analysis.PDE.partialDeriv j0 (symmModeFun hd ω l) x₀ = 0 at hsum1
  change ∑ l : Fin (d + 1),
      c l * PaperLib.Analysis.PDE.partialDeriv j0
        (PaperLib.Analysis.PDE.partialDeriv j0 (symmModeFun hd ω l)) x₀ = 0 at hsum2
  rw [Fin.sum_univ_succ] at hsum1 hsum2
  have hsum1_tail :
      (∑ i : Fin d, c i.succ * PaperLib.Analysis.PDE.partialDeriv j0 (symmModeFun hd ω i.succ) x₀) =
        c 1 * (-ω * Real.sin (ω * x₀ j0)) := by
    rw [hfin_split]
    have htail : ∑ m : Fin (d - 1),
        c (Fin.succ ⟨m.1 + 1, by omega⟩) *
          PaperLib.Analysis.PDE.partialDeriv j0
            (symmModeFun hd ω (Fin.succ ⟨m.1 + 1, by omega⟩)) x₀ =
        0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        have hm0 : (Fin.succ ⟨m.1 + 1, by omega⟩ : Fin (d + 1)).1 ≠ 0 := by simp
        have hm1 : (Fin.succ ⟨m.1 + 1, by omega⟩ : Fin (d + 1)).1 ≠ 1 := by simp
        have hne_j : j0 ≠ ⟨(Fin.succ ⟨m.1 + 1, by omega⟩ : Fin (d + 1)).1 - 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; simp [j0] at this
        rw [partialDeriv_symmModeFun_eq hd ω j0 _ x₀, ite_eq_right hm0, ite_eq_right hm1,
          ite_eq_right hne_j, mul_zero]
    rw [hsucc0, partialDeriv_symmModeFun_eq hd ω j0 1 x₀]
    simp only [h1v, one_ne_zero, ↓reduceIte]
    rw [htail, add_zero]
    rfl
  have hsum2_tail :
      (∑ i : Fin d,
        c i.succ *
          PaperLib.Analysis.PDE.partialDeriv j0
            (PaperLib.Analysis.PDE.partialDeriv j0 (symmModeFun hd ω i.succ)) x₀) =
        c 1 * (-(ω ^ 2) * Real.cos (ω * x₀ j0)) := by
    rw [hfin_split]
    have htail : ∑ m : Fin (d - 1),
        c (Fin.succ ⟨m.1 + 1, by omega⟩) * PaperLib.Analysis.PDE.partialDeriv j0
          (PaperLib.Analysis.PDE.partialDeriv j0
            (symmModeFun hd ω (Fin.succ ⟨m.1 + 1, by omega⟩))) x₀ =
        0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        have hm0 : (Fin.succ ⟨m.1 + 1, by omega⟩ : Fin (d + 1)).1 ≠ 0 := by simp
        have hm1 : (Fin.succ ⟨m.1 + 1, by omega⟩ : Fin (d + 1)).1 ≠ 1 := by simp
        have hne_j : j0 ≠ ⟨(Fin.succ ⟨m.1 + 1, by omega⟩ : Fin (d + 1)).1 - 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; simp [j0] at this
        rw [partialDeriv2_symmModeFun_eq hd ω j0 _ x₀, ite_eq_right hm0, ite_eq_right hm1,
          ite_eq_right hne_j, mul_zero]
    rw [hsucc0, partialDeriv2_symmModeFun_eq hd ω j0 1 x₀]
    simp only [h1v, one_ne_zero, ↓reduceIte]
    rw [htail, add_zero]
    rfl
  rw [hsum1_tail, partialDeriv_symmModeFun_eq] at hsum1
  rw [hsum2_tail, partialDeriv2_symmModeFun_eq] at hsum2
  simp only [j0, Fin.val_zero, ↓reduceIte] at hsum1 hsum2
  have hmul1 : ω * (c 0 * Real.cos (ω * x₀ j0) - c 1 * Real.sin (ω * x₀ j0)) = 0 := by
    linarith
  have e1 : c 0 * Real.cos (ω * x₀ j0) - c 1 * Real.sin (ω * x₀ j0) = 0 :=
    (mul_eq_zero.mp hmul1).resolve_left hω
  have hmul2 : -(ω ^ 2) * (c 0 * Real.sin (ω * x₀ j0) + c 1 * Real.cos (ω * x₀ j0)) = 0 := by
    linarith
  have e2 : c 0 * Real.sin (ω * x₀ j0) + c 1 * Real.cos (ω * x₀ j0) = 0 :=
    (mul_eq_zero.mp hmul2).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hω))
  have htrig := Real.sin_sq_add_cos_sq (ω * x₀ j0)
  refine ⟨?_, ?_⟩
  · calc c 0 = c 0 * (Real.sin (ω * x₀ j0) ^ 2 + Real.cos (ω * x₀ j0) ^ 2) := by
            rw [htrig, mul_one]
      _ = (c 0 * Real.cos (ω * x₀ j0) - c 1 * Real.sin (ω * x₀ j0)) * Real.cos (ω * x₀ j0) +
            (c 0 * Real.sin (ω * x₀ j0) + c 1 * Real.cos (ω * x₀ j0)) * Real.sin (ω * x₀ j0) := by
              ring
      _ = 0 := by rw [e1, e2]; ring
  · calc c 1 = c 1 * (Real.sin (ω * x₀ j0) ^ 2 + Real.cos (ω * x₀ j0) ^ 2) := by
            rw [htrig, mul_one]
      _ = -(c 0 * Real.cos (ω * x₀ j0) - c 1 * Real.sin (ω * x₀ j0)) * Real.sin (ω * x₀ j0) +
            (c 0 * Real.sin (ω * x₀ j0) + c 1 * Real.cos (ω * x₀ j0)) * Real.cos (ω * x₀ j0) := by
              ring
      _ = 0 := by rw [e1, e2]; ring

/-- **Linear independence of `{v_0, v_1, ..., v_d}`**:
for `2 ≤ d`, nonempty bounded open `Ω`, and `ω ≠ 0`, `symmMode hb hd ω` is linearly
independent in `H²(Ω)`. -/
theorem linearIndependent_symmMode {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {ω : ℝ} (hω : ω ≠ 0) :
    LinearIndependent ℝ (symmMode hb hd ω) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
  have hval : Wkp.value 2 (∑ l : Fin (d + 1), c l • symmMode hb hd ω l) = 0 := by
    rw [hc, ← Wkp.valueL_apply, map_zero]
  have hval_sum : Wkp.value 2 (∑ l : Fin (d + 1), c l • symmMode hb hd ω l) =
      ∑ l : Fin (d + 1), c l • Wkp.value 2 (symmMode hb hd ω l) := by
    simp only [← Wkp.valueL_apply, map_sum, map_smul]
  rw [hval_sum] at hval
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ l : Fin (d + 1), c l * symmModeFun hd ω l x
  have hF_ae : F =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    have hcoeff := Lp.coeFn_fun_finsetSum Finset.univ
      fun l ↦ c l • Wkp.value 2 (symmMode hb hd ω l)
    have hsmul := fun l : Fin (d + 1) ↦ Lp.coeFn_smul (c l) (Wkp.value 2 (symmMode hb hd ω l))
    have hzero : (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
      Lp.coeFn_zero ℝ 2 _
    filter_upwards [hcoeff, ae_all_iff.mpr hsmul,
      ae_all_iff.mpr fun l ↦ value_symmMode_ae hb hd ω l, hzero] with x hx1 hx2 hx3 hx0
    have heval : (∑ l : Fin (d + 1), c l • Wkp.value 2 (symmMode hb hd ω l)) x = 0 := by
      rw [hval]; exact hx0
    rw [hx1] at heval
    refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) heval
    rw [hx2 l, Pi.smul_apply, smul_eq_mul, hx3 l]
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    ContDiff.sum fun l _ ↦ contDiff_const.mul (symmModeFun_contDiff hd ω l)
  have hF_zero_on : EqOn F 0 (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Measure.eqOn_open_of_ae_eq hF_ae Ω.isOpen hF_smooth.continuous.continuousOn continuousOn_const
  obtain ⟨x₀, hx₀⟩ := hne
  have hd1 := partialDeriv_sum_symmModeFun_eq_zero hd c hF_zero_on hx₀
  have hd2 := partialDeriv2_sum_symmModeFun_eq_zero hd c hF_zero_on hx₀
  have hc01 : c 0 = 0 ∧ c 1 = 0 :=
    coeff_zero_one_eq_zero_of_symmModeFun hd hω c x₀ (hd1 ⟨0, by omega⟩) (hd2 ⟨0, by omega⟩)
  by_cases hk0 : k.1 = 0
  · exact (show k = 0 from Fin.ext hk0) ▸ hc01.1
  · by_cases hk1 : k.1 = 1
    · exact (show k = 1 from Fin.ext (hk1.trans
        (by simp [Nat.mod_eq_of_lt (by omega : 1 < d + 1)]))) ▸ hc01.2
    · let j : Fin d := ⟨k.1 - 1, by omega⟩
      have hj0 : j ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp [j] at this; omega
      have h1 : c k * (ω * Real.cos (ω * x₀ j)) = 0 := by
        have hsum := hd1 j
        rw [Finset.sum_eq_single k] at hsum
        · rwa [partialDeriv_symmModeFun_eq hd ω j k x₀, ite_eq_right hk0,
            ite_eq_right hk1, ite_eq_left rfl] at hsum
        · intro l _ hlk
          rw [partialDeriv_symmModeFun_eq]
          by_cases hl0 : l.1 = 0
          · simp [hl0, hj0]
          · by_cases hl1 : l.1 = 1
            · simp [hl1, hj0]
            · have hlj : j ≠ ⟨l.1 - 1, by omega⟩ := fun heq ↦
                hlk (Fin.ext (by have := congrArg Fin.val heq; simp [j] at this; omega))
              simp [hl0, hl1, hlj]
        · exact fun hk_mem ↦ (hk_mem (Finset.mem_univ k)).elim
      have h2 : c k * (-(ω ^ 2) * Real.sin (ω * x₀ j)) = 0 := by
        have hsum := hd2 j
        rw [Finset.sum_eq_single k] at hsum
        · rwa [partialDeriv2_symmModeFun_eq hd ω j k x₀, ite_eq_right hk0,
            ite_eq_right hk1, ite_eq_left rfl] at hsum
        · intro l _ hlk
          rw [partialDeriv2_symmModeFun_eq]
          by_cases hl0 : l.1 = 0
          · simp [hl0, hj0]
          · by_cases hl1 : l.1 = 1
            · simp [hl1, hj0]
            · have hlj : j ≠ ⟨l.1 - 1, by omega⟩ := fun heq ↦
                hlk (Fin.ext (by have := congrArg Fin.val heq; simp [j] at this; omega))
              simp [hl0, hl1, hlj]
        · exact fun hk_mem ↦ (hk_mem (Finset.mem_univ k)).elim
      have hcos : c k * Real.cos (ω * x₀ j) = 0 :=
        (mul_eq_zero.mp (by linarith)).resolve_left hω
      have hsin : c k * Real.sin (ω * x₀ j) = 0 :=
        (mul_eq_zero.mp (by linarith)).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hω))
      have hsq : c k ^ 2 = 0 := by
        calc c k ^ 2 = c k ^ 2 * (Real.sin (ω * x₀ j) ^ 2 + Real.cos (ω * x₀ j) ^ 2) := by
              rw [Real.sin_sq_add_cos_sq, mul_one]
          _ = (c k * Real.sin (ω * x₀ j)) ^ 2 + (c k * Real.cos (ω * x₀ j)) ^ 2 := by ring
          _ = 0 := by rw [hsin, hcos]; norm_num
      exact sq_eq_zero_iff.mp hsq

private theorem setIntegral_eq_zero_of_coordReflect_odd {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hsym : IsReflectionSymmetric Ω)
    {l : Fin d} (hl : l.1 ≠ 0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hodd : ∀ x, f (TauCeti.PDE.coordReflect l x) = -f x) :
    ∫ x in Ω, f x = 0 := by
  have himg : TauCeti.PDE.coordReflect l '' Ω = Ω := hsym l hl
  have hchange : ∫ x in TauCeti.PDE.coordReflect l '' Ω, f x =
      ∫ y in Ω, f (TauCeti.PDE.coordReflect l y) :=
    (LinearIsometryEquiv.measurePreserving (TauCeti.PDE.coordReflect l)).setIntegral_image_emb
      (TauCeti.PDE.coordReflect l).toHomeomorph.measurableEmbedding f Ω
  rw [himg] at hchange
  have hneg : ∫ y in Ω, f (TauCeti.PDE.coordReflect l y) = -∫ y in Ω, f y := by
    simp_rw [hodd]
    exact integral_neg f
  linarith

private theorem inner_smul_single_coordReflect {d : ℕ} (ω : ℝ) (i l : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪ω • EuclideanSpace.single i (1 : ℝ), TauCeti.PDE.coordReflect l x⟫_ℝ =
      if i = l then -⟪ω • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ
      else ⟪ω • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
  simp only [inner_smul_single_eq, TauCeti.PDE.coordReflect_apply]
  split_ifs <;> simp

private theorem setIntegral_sin_mul_sin_single_eq_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hsym : IsReflectionSymmetric Ω)
    {i l : Fin d} (hl : l.1 ≠ 0) (hil : i ≠ l) (ω : ℝ) :
    ∫ x in Ω, Real.sin ⟪ω • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ *
        Real.sin ⟪ω • EuclideanSpace.single l (1 : ℝ), x⟫_ℝ = 0 := by
  refine setIntegral_eq_zero_of_coordReflect_odd hsym hl fun x ↦ ?_
  rw [inner_smul_single_coordReflect, ite_eq_right hil,
    inner_smul_single_coordReflect, ite_eq_left rfl, Real.sin_neg, mul_neg]

/-- **Orthogonality of `v_0` and `v_k` (`2 ≤ k`)**: under `IsReflectionSymmetric Ω`, `v_0` is
orthogonal in `L²(Ω)` to `v_k` for all `2 ≤ k`. -/
theorem inner_symmMode_zero_of_two_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsym : IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : ℝ) {k : Fin (d + 1)} (hk : 2 ≤ k.1) :
    ⟪Wkp.value 2 (symmMode hb hd ω 0), Wkp.value 2 (symmMode hb hd ω k)⟫_ℝ = 0 := by
  rw [symmMode_zero, symmMode_of_two_le hb hd ω hk, inner_value_sinMode hb]
  let l : Fin d := ⟨k.1 - 1, by omega⟩
  have hl : l.1 ≠ 0 := by simp [l]; omega
  have h0l : (⟨0, by omega⟩ : Fin d) ≠ l := fun heq ↦ hl (congrArg Fin.val heq).symm
  exact setIntegral_sin_mul_sin_single_eq_zero hsym hl h0l ω

/-- **Orthogonality of `v_1` and `v_k` (`2 ≤ k`)**: under `IsReflectionSymmetric Ω`, `v_1` is
orthogonal in `L²(Ω)` to `v_k` for all `2 ≤ k`. -/
theorem inner_symmMode_one_of_two_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsym : IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : ℝ) {k : Fin (d + 1)} (hk : 2 ≤ k.1) :
    ⟪Wkp.value 2 (symmMode hb hd ω 1), Wkp.value 2 (symmMode hb hd ω k)⟫_ℝ = 0 := by
  rw [symmMode_one, symmMode_of_two_le hb hd ω hk, L2.inner_def]
  let l : Fin d := ⟨k.1 - 1, by omega⟩
  have hl : l.1 ≠ 0 := by simp [l]; omega
  have h0l : (⟨0, by omega⟩ : Fin d) ≠ l := fun heq ↦ hl (congrArg Fin.val heq).symm
  have hinter : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪Wkp.value 2 (cosMode hb (ω • EuclideanSpace.single ⟨0, by omega⟩ 1)) x,
          Wkp.value 2 (sinMode hb (ω • EuclideanSpace.single l 1)) x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.cos ⟪ω • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), x⟫_ℝ *
          Real.sin ⟪ω • EuclideanSpace.single l (1 : ℝ), x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [value_cosMode_ae hb (ω • EuclideanSpace.single ⟨0, by omega⟩ 1),
      value_sinMode_ae hb (ω • EuclideanSpace.single l 1)] with x h1 h2
    rw [h1, h2, cosInnerFun_apply, sinInnerFun_apply, real_inner_eq_re_inner,
      RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
  rw [hinter]
  refine setIntegral_eq_zero_of_coordReflect_odd hsym hl fun x ↦ ?_
  rw [inner_smul_single_coordReflect, ite_eq_right h0l,
    inner_smul_single_coordReflect, ite_eq_left rfl, Real.sin_neg, mul_neg]

/-- **Orthogonality of distinct tail modes**: under `IsReflectionSymmetric Ω`, distinct modes
`v_i, v_j` (`2 ≤ i, j`, `i ≠ j`) are orthogonal in `L²(Ω)`. -/
theorem inner_symmMode_of_two_le_ne {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsym : IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : ℝ) {i j : Fin (d + 1)} (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hij : i ≠ j) :
    ⟪Wkp.value 2 (symmMode hb hd ω i), Wkp.value 2 (symmMode hb hd ω j)⟫_ℝ = 0 := by
  rw [symmMode_of_two_le hb hd ω hi, symmMode_of_two_le hb hd ω hj, inner_value_sinMode hb]
  let l : Fin d := ⟨j.1 - 1, by omega⟩
  have hl : l.1 ≠ 0 := by simp [l]; omega
  have hil : (⟨i.1 - 1, by omega⟩ : Fin d) ≠ l := fun heq ↦
    hij (Fin.ext (by have := congrArg Fin.val heq; simp [l] at this; omega))
  exact setIntegral_sin_mul_sin_single_eq_zero hsym hl hil ω

/-- Disjointness of `H²₀(Ω)` and the span of the symmetric modes `{v_0, ..., v_d}`. -/
theorem disjoint_wkp0Submodule_span_symmMode {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : ℝ) :
    Disjoint (wkp0Submodule volume Ω 2 2).toSubmodule
      (Submodule.span ℝ (Set.range (symmMode hb hd ω))) := by
  rw [Submodule.disjoint_def]
  intro w hw0 hwspan
  rw [Submodule.mem_span_range_iff_exists_fun] at hwspan
  obtain ⟨c, rfl⟩ := hwspan
  have htr : ∀ k : Fin (d + 1),
      (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (Wkp.iteratedGradient 1 (symmMode hb hd ω k) x)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ -(ω ^ 2) * Wkp.value 2 (symmMode hb hd ω k) x := by
    intro k
    by_cases h0 : k.1 = 0
    · have hk0 : k = 0 := Fin.ext h0
      subst hk0
      rw [symmMode_zero]
      filter_upwards [trace_iteratedGradient_ofContDiff_ae_laplacian hb
        ((contDiff_sinInnerFun _).of_le (by simp)), value_sinMode_ae hb _] with x hx hv
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (Wkp.iteratedGradient 1 (sinMode hb _) x) = Δ (sinInnerFun _) x at hx
      rw [hx, laplacian_sinInnerFun, norm_smul_single_sq, hv]
    · by_cases h1 : k.1 = 1
      · have hk1 : k = 1 := Fin.ext (h1.trans (Nat.mod_eq_of_lt (by omega)).symm)
        subst hk1
        rw [symmMode_one]
        filter_upwards [trace_iteratedGradient_ofContDiff_ae_laplacian hb
          ((contDiff_cosInnerFun _).of_le (by simp)), value_cosMode_ae hb _] with x hx hv
        change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (Wkp.iteratedGradient 1 (cosMode hb _) x) = Δ (cosInnerFun _) x at hx
        rw [hx, laplacian_cosInnerFun, norm_smul_single_sq, hv]
      · rw [symmMode_of_two_le hb hd ω (by omega)]
        filter_upwards [trace_iteratedGradient_ofContDiff_ae_laplacian hb
          ((contDiff_sinInnerFun _).of_le (by simp)), value_sinMode_ae hb _] with x hx hv
        change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (Wkp.iteratedGradient 1 (sinMode hb _) x) = Δ (sinInnerFun _) x at hx
        rw [hx, laplacian_sinInnerFun, norm_smul_single_sq, hv]
  exact eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean (by omega) hb (ω ^ 2) hw0
    (neg_trace_sum_ae_eq (symmMode hb hd ω) (ω ^ 2) htr c)

/-- **Cross-term identity** for symmetric trial modes: for `u ∈ H²₀(Ω)` and `ω ^ 4 = lam`,
`biharmonicBilin Ω u (∑ k, c k • symmMode hb hd ω k) = lam * biharmonicL2Bilin Ω u (∑ k, ...)`. -/
theorem biharmonicBilin_symmMode_sum {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : Wkp volume Ω 2 2} (hu : u ∈ wkp0Submodule volume Ω 2 2)
    {lam ω : ℝ} (hω : ω ^ 4 = lam) (c : Fin (d + 1) → ℝ) :
    biharmonicBilin Ω u (∑ k : Fin (d + 1), c k • symmMode hb hd ω k) =
      lam * biharmonicL2Bilin Ω u (∑ k : Fin (d + 1), c k • symmMode hb hd ω k) := by
  simp only [map_sum, LinearMap.map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hibp : biharmonicBilin Ω u (symmMode hb hd ω k) =
      lam * biharmonicL2Bilin Ω u (symmMode hb hd ω k) := by
    by_cases h0 : k.1 = 0
    · have hk0 : k = 0 := Fin.ext h0
      subst hk0
      rw [symmMode_zero, biharmonicBilin_sinMode hb hu, norm_smul_single_pow_four, hω]
    · by_cases h1 : k.1 = 1
      · have hk1 : k = 1 := Fin.ext (h1.trans (Nat.mod_eq_of_lt (by omega)).symm)
        subst hk1
        rw [symmMode_one, biharmonicBilin_cosMode hb hu, norm_smul_single_pow_four, hω]
      · rw [symmMode_of_two_le hb hd ω (by omega), biharmonicBilin_sinMode hb hu,
          norm_smul_single_pow_four, hω]
  rw [hibp]
  ring

private theorem partialDeriv2_sinMode_single {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : ℝ) (i j l : Fin d) :
    partialDeriv2 Ω i j (sinMode hb (ω • EuclideanSpace.single l 1)) =
      if i = l ∧ j = l then -(ω ^ 2) • Wkp.value 2 (sinMode hb (ω • EuclideanSpace.single l 1))
      else 0 := by
  rw [partialDeriv2_sinMode]
  by_cases hil : i = l <;> by_cases hjl : j = l
  · subst hil; subst hjl
    simp [PiLp.smul_apply, smul_eq_mul, sq]
  · simp [hil, hjl]
  · simp [hil, hjl]
  · simp [hil, hjl]

private theorem partialDeriv2_cosMode_single {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : ℝ) (i j l : Fin d) :
    partialDeriv2 Ω i j (cosMode hb (ω • EuclideanSpace.single l 1)) =
      if i = l ∧ j = l then -(ω ^ 2) • Wkp.value 2 (cosMode hb (ω • EuclideanSpace.single l 1))
      else 0 := by
  rw [partialDeriv2_cosMode]
  by_cases hil : i = l <;> by_cases hjl : j = l
  · subst hil; subst hjl
    simp [PiLp.smul_apply, smul_eq_mul, sq]
  · simp [hil, hjl]
  · simp [hil, hjl]
  · simp [hil, hjl]

private theorem partialDeriv2_symmMode {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : ℝ) (i j : Fin d) (k : Fin (d + 1)) :
    partialDeriv2 Ω i j (symmMode hb hd ω k) =
      if k.1 = 0 then
        if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then
          -(ω ^ 2) • Wkp.value 2 (symmMode hb hd ω 0) else 0
      else if k.1 = 1 then
        if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then
          -(ω ^ 2) • Wkp.value 2 (symmMode hb hd ω 1) else 0
      else
        if i = ⟨k.1 - 1, by omega⟩ ∧ j = ⟨k.1 - 1, by omega⟩ then
          -(ω ^ 2) • Wkp.value 2 (symmMode hb hd ω k) else 0 := by
  by_cases h0 : k.1 = 0
  · have hk0 : k = 0 := Fin.ext h0
    subst hk0
    simp only [Fin.val_zero, ↓reduceIte, symmMode_zero, partialDeriv2_sinMode_single]
  · by_cases h1 : k.1 = 1
    · have h1v : (1 : Fin (d + 1)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < d + 1)]
      have hk1 : k = 1 := Fin.ext (h1.trans h1v.symm)
      subst hk1
      simp only [h1v, one_ne_zero, ↓reduceIte, symmMode_one, partialDeriv2_cosMode_single]
    · rw [ite_eq_right h0, ite_eq_right h1, symmMode_of_two_le hb hd ω (by omega),
        partialDeriv2_sinMode_single]

/-- **Pure-mode identity** for symmetric modes under `IsReflectionSymmetric Ω`:
`biharmonicForm Ω (∑ k, c k • symmMode hb hd ω k) =`
`lam * ‖Wkp.value 2 (∑ k, c k • symmMode hb hd ω k)‖ ^ 2`. -/
theorem biharmonicForm_symmMode_sum {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsym : IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam ω : ℝ} (hω : ω ^ 4 = lam) (c : Fin (d + 1) → ℝ) :
    biharmonicForm Ω (∑ k : Fin (d + 1), c k • symmMode hb hd ω k) =
      lam * ‖Wkp.value 2 (∑ k : Fin (d + 1), c k • symmMode hb hd ω k)‖ ^ 2 := by
  let v01 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    c 0 • Wkp.value 2 (symmMode hb hd ω 0) + c 1 • Wkp.value 2 (symmMode hb hd ω 1)
  let tail : Fin (d - 1) → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun m ↦ c ⟨m.1 + 2, by omega⟩ • Wkp.value 2 (symmMode hb hd ω ⟨m.1 + 2, by omega⟩)
  have hsum_split : ∀ {E : Type} [AddCommMonoid E] (f : Fin (d + 1) → E),
      (∑ k : Fin (d + 1), f k) =
        (f 0 + f 1) + ∑ m : Fin (d - 1), f ⟨m.1 + 2, by omega⟩ := by
    intro E _ f
    have hd_eq : d = (d - 1) + 1 := by omega
    have h1 : ∀ {n : ℕ} (hn : d = n + 1) (g : Fin (d + 1) → E),
        (∑ k : Fin (d + 1), g k) = (g 0 + g 1) + ∑ m : Fin n, g ⟨m.1 + 2, by omega⟩ := by
      intro n hn g
      subst hn
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
      rfl
    exact h1 hd_eq f
  have hval_split : Wkp.value 2 (∑ k : Fin (d + 1), c k • symmMode hb hd ω k) =
      v01 + ∑ m : Fin (d - 1), tail m := by
    have hsum : Wkp.value 2 (∑ k : Fin (d + 1), c k • symmMode hb hd ω k) =
        ∑ k : Fin (d + 1), c k • Wkp.value 2 (symmMode hb hd ω k) := by
      simp only [← Wkp.valueL_apply, map_sum, map_smul]
    rw [hsum]
    exact hsum_split fun k ↦ c k • Wkp.value 2 (symmMode hb hd ω k)
  have hval_norm_sq : ‖Wkp.value 2 (∑ k : Fin (d + 1), c k • symmMode hb hd ω k)‖ ^ 2 =
      ‖v01‖ ^ 2 + ∑ m : Fin (d - 1), ‖tail m‖ ^ 2 := by
    have hortho_v01 : ∀ m : Fin (d - 1), ⟪v01, tail m⟫_ℝ = 0 := fun m ↦ by
      have hm2 : 2 ≤ (⟨m.1 + 2, by omega⟩ : Fin (d + 1)).1 := by simp
      simp only [v01, tail, inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [inner_symmMode_zero_of_two_le hd hb hsym ω hm2,
        inner_symmMode_one_of_two_le hd hb hsym ω hm2]
      ring
    have hortho_tail : ∀ m₁ ∈ (Finset.univ : Finset (Fin (d - 1))),
        ∀ m₂ ∈ (Finset.univ : Finset (Fin (d - 1))), m₁ ≠ m₂ → ⟪tail m₁, tail m₂⟫_ℝ = 0 := by
      intro m₁ _ m₂ _ hne
      have hm1 : 2 ≤ (⟨m₁.1 + 2, by omega⟩ : Fin (d + 1)).1 := by simp
      have hm2 : 2 ≤ (⟨m₂.1 + 2, by omega⟩ : Fin (d + 1)).1 := by simp
      have hsucc : (⟨m₁.1 + 2, by omega⟩ : Fin (d + 1)) ≠ ⟨m₂.1 + 2, by omega⟩ := fun h ↦
        hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      simp only [tail, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [inner_symmMode_of_two_le_ne hd hb hsym ω hm1 hm2 hsucc]
      ring
    have hortho_sum : ⟪v01, ∑ m : Fin (d - 1), tail m⟫_ℝ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun m _ ↦ hortho_v01 m
    rw [hval_split, norm_add_sq_real, hortho_sum, mul_zero, add_zero]
    congr 1
    exact norm_sum_sq_eq_sum_norm_sq Finset.univ tail hortho_tail
  have hp2_apply : ∀ i j : Fin d,
      partialDeriv2 Ω i j (∑ k : Fin (d + 1), c k • symmMode hb hd ω k) =
        if i = j then
          if i.1 = 0 then -(ω ^ 2) • v01 else -(ω ^ 2) • tail ⟨i.1 - 1, by omega⟩
        else 0 := by
    intro i j
    have hsum_p2 : partialDeriv2 Ω i j (∑ k : Fin (d + 1), c k • symmMode hb hd ω k) =
        ∑ k : Fin (d + 1), c k • partialDeriv2 Ω i j (symmMode hb hd ω k) := by
      simp only [partialDeriv2_def, map_sum, map_smul]
    rw [hsum_p2, hsum_split fun k ↦ c k • partialDeriv2 Ω i j (symmMode hb hd ω k)]
    rw [partialDeriv2_symmMode hd hb ω i j 0, partialDeriv2_symmMode hd hb ω i j 1]
    simp only [Fin.val_zero, ↓reduceIte,
      show (1 : Fin (d + 1)).1 = 1 from by simp [Nat.mod_eq_of_lt (by omega : 1 < d + 1)],
      one_ne_zero]
    have htail_sum : ∑ m : Fin (d - 1),
          c ⟨m.1 + 2, by omega⟩ • partialDeriv2 Ω i j (symmMode hb hd ω ⟨m.1 + 2, by omega⟩) =
        if i = j then
          if i.1 = 0 then 0 else -(ω ^ 2) • tail ⟨i.1 - 1, by omega⟩
        else 0 := by
      have hterm : ∀ m : Fin (d - 1),
          c ⟨m.1 + 2, by omega⟩ • partialDeriv2 Ω i j (symmMode hb hd ω ⟨m.1 + 2, by omega⟩) =
            if i = j ∧ i.1 = m.1 + 1 then -(ω ^ 2) • tail m else 0 := by
        intro m
        have hm0 : (⟨m.1 + 2, by omega⟩ : Fin (d + 1)).1 ≠ 0 := by simp
        have hm1 : (⟨m.1 + 2, by omega⟩ : Fin (d + 1)).1 ≠ 1 := by simp
        have hm_sub : (⟨m.1 + 2, by omega⟩ : Fin (d + 1)).1 - 1 = m.1 + 1 := by simp
        rw [partialDeriv2_symmMode hd hb ω i j ⟨m.1 + 2, by omega⟩]
        simp only [hm0, ↓reduceIte, hm1, hm_sub]
        by_cases hcond : i = ⟨m.1 + 1, by omega⟩ ∧ j = ⟨m.1 + 1, by omega⟩
        · have hij : i = j := hcond.1.trans hcond.2.symm
          have hi_val : i.1 = m.1 + 1 := congrArg Fin.val hcond.1
          rw [ite_eq_left hcond, ite_eq_left ⟨hij, hi_val⟩]
          dsimp only [tail]
          rw [smul_smul, smul_smul]
          congr 1
          ring
        · have hncond : ¬(i = j ∧ i.1 = m.1 + 1) := by
            rintro ⟨rfl, hi_val⟩
            exact hcond ⟨Fin.ext hi_val, Fin.ext hi_val⟩
          simp [hcond, hncond]
      simp_rw [hterm]
      by_cases hij : i = j
      · subst hij
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · let m₀ : Fin (d - 1) := ⟨i.1 - 1, by omega⟩
          rw [Finset.sum_eq_single m₀]
          · simp [m₀, hi0, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
          · intro m _ hmm₀
            have hneq : i.1 ≠ m.1 + 1 := fun heq ↦
              hmm₀ (Fin.ext (by simp [m₀]; omega))
            simp [hneq]
          · exact fun hm_mem ↦ (hm_mem (Finset.mem_univ m₀)).elim
      · simp [hij]
    rw [htail_sum]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i.1 = 0
      · have hi_fin : i = ⟨0, by omega⟩ := Fin.ext hi0
        simp [hi_fin, v01, smul_add, smul_smul]; ring_nf
      · have hi_fin : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
        simp [hi0, hi_fin]
    · have hn0 : ¬(i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩) :=
        fun ⟨hi0, hj0⟩ ↦ hij (hi0.trans hj0.symm)
      simp [hij, hn0]
  rw [biharmonicForm_eq_sum_norm_sq]
  have hdiag : ∑ i : Fin d, ∑ j : Fin d,
        ‖partialDeriv2 Ω i j (∑ k : Fin (d + 1), c k • symmMode hb hd ω k)‖ ^ 2 =
      ∑ i : Fin d,
        ‖if i.1 = 0 then -(ω ^ 2) • v01 else -(ω ^ 2) • tail ⟨i.1 - 1, by omega⟩‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [hp2_apply i i]
    · intro j _ hji
      rw [hp2_apply i j]
      simp [Ne.symm hji]
    · exact fun hi_mem ↦ (hi_mem (Finset.mem_univ i)).elim
  rw [hdiag, hval_norm_sq, mul_add, Finset.mul_sum]
  have hreindex : ∀ {n : ℕ} (hn : d = n + 1) (f : Fin d → ℝ),
      (∑ i : Fin d, f i) = f ⟨0, by omega⟩ + ∑ m : Fin n, f ⟨m.1 + 1, by omega⟩ := by
    intro n hn f; subst hn; rw [Fin.sum_univ_succ]; rfl
  rw [hreindex (by omega : d = (d - 1) + 1)]
  have hw4 : (ω ^ 2) ^ 2 = lam := by linarith [hω]
  congr 1
  · simp only [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, hw4, ↓reduceIte]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_ne : (⟨m.1 + 1, by omega⟩ : Fin d).1 ≠ 0 := by simp
    have hm_idx : (⟨(⟨m.1 + 1, by omega⟩ : Fin d).1 - 1, by omega⟩ : Fin (d - 1)) = m :=
      Fin.ext (by simp)
    rw [ite_eq_right hm_ne, hm_idx, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, hw4]

/-- **Reflection-symmetric trial-subspace construction**:
given `2 ≤ d`, nonempty bounded open `Ω` with `IsReflectionSymmetric (Ω : Set _)`, `0 < lam`, and
a finite-dimensional `L ≤ (wkp0Submodule volume Ω 2 2).toSubmodule` with
`biharmonicForm Ω u ≤ lam * ‖Wkp.value 2 u‖ ^ 2` on `L`, there exists a finite-dimensional
subspace `K` of `Wkp volume Ω 2 2` with `finrank ℝ K = finrank ℝ L + d + 1` and
`biharmonicForm Ω v ≤ lam * ‖Wkp.value 2 v‖ ^ 2` for all `v ∈ K`. -/
theorem exists_trialSubspace_add_dim_succ_of_isReflectionSymmetric {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hsym : IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} (hlam : 0 < lam)
    (L : Submodule ℝ (Wkp volume Ω 2 2))
    (hL_fin : Module.Finite ℝ L)
    (hL_le : L ≤ (wkp0Submodule volume Ω 2 2).toSubmodule)
    (hL_bound : ∀ u ∈ L, biharmonicForm Ω u ≤ lam * ‖Wkp.value 2 u‖ ^ 2) :
    ∃ K : Submodule ℝ (Wkp volume Ω 2 2),
      Module.Finite ℝ K ∧
      Module.finrank ℝ K = Module.finrank ℝ L + d + 1 ∧
      ∀ v ∈ K, biharmonicForm Ω v ≤ lam * ‖Wkp.value 2 v‖ ^ 2 := by
  let ω : ℝ := Real.sqrt (Real.sqrt lam)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlam)
  have hω4 : ω ^ 4 = lam := by
    have hsq : ω ^ 2 = Real.sqrt lam := Real.sq_sqrt (Real.sqrt_nonneg lam)
    calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
      _ = (Real.sqrt lam) ^ 2 := by rw [hsq]
      _ = lam := Real.sq_sqrt hlam.le
  let V : Submodule ℝ (Wkp volume Ω 2 2) :=
    Submodule.span ℝ (Set.range (symmMode hb hd ω))
  have hV_fin : Module.Finite ℝ V :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hV_rank : Module.finrank ℝ V = d + 1 := by
    have hli := linearIndependent_symmMode hd hb hne hω_pos.ne'
    simpa [V] using finrank_span_eq_card hli
  have hdisj : Disjoint L V :=
    (disjoint_wkp0Submodule_span_symmMode hd hb ω).mono_left hL_le
  refine ⟨L ⊔ V, inferInstance, ?_, ?_⟩
  · have hsum := Submodule.finrank_sup_add_finrank_inf_eq L V
    rw [hdisj.eq_bot, finrank_bot, add_zero, hV_rank] at hsum
    omega
  · intro v hv
    rw [Submodule.mem_sup] at hv
    obtain ⟨u, huL, w, hwV, rfl⟩ := hv
    have hw_range : w ∈ Submodule.span ℝ (Set.range (symmMode hb hd ω)) := hwV
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_range
    obtain ⟨c, rfl⟩ := hw_range
    exact quadForm_add_le_of_cross u _ lam (hL_bound u huL)
      (biharmonicBilin_symmMode_sum hd hb (hL_le huL) hω4 c)
      (biharmonicForm_symmMode_sum hd hb hsym hω4 c)

end ReflectionSymmetricModes

end Papers.arxiv_2305_18075

end
