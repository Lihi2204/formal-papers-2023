module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Dissipation and the
   information content of the deviation from hamiltonian dynamics", arXiv:2304.14158,
   https://arxiv.org/abs/2304.14158, DOI: https://doi.org/10.56082/annalsarscimath.2023.1-2.366.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14158.Defs
public import PaperLib.Analysis.LocallyConvex.BastianiSmooth
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.LocallyConvex.Basic

import Mathlib.Analysis.Asymptotics.TVS
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duality Symplectic Form, Symplectic Gradients, and Hamiltonian Dynamics

This module formalizes Section 1 of Marius Buliga, *Dissipation and the information content of the
deviation from hamiltonian dynamics* (`arXiv:2304.14158v1`, Version: 27.04.2023), building on the
shared definitions in `Papers.arxiv-2304.14158.Defs`.

## Main declarations

* `Papers.arxiv_2304_14158.IsTopDualPair.separatingLeft`,
  `Papers.arxiv_2304_14158.IsTopDualPair.separatingRight`,
  `Papers.arxiv_2304_14158.IsTopDualPair.nondegenerate`,
  `Papers.arxiv_2304_14158.IsTopDualPair.t2Space_left`,
  `Papers.arxiv_2304_14158.IsTopDualPair.t2Space_right`,
  `Papers.arxiv_2304_14158.dualitySymplecticForm_represents_dual`: separation, Hausdorffness,
  slice continuity, and representation for topological dual pairs `(Q, P, B)`.
* `Papers.arxiv_2304_14158.HasPartialT.unique`, `Papers.arxiv_2304_14158.HasPartialP.unique`,
  `Papers.arxiv_2304_14158.HasPartialQ.unique`,
  `Papers.arxiv_2304_14158.dualitySymplecticForm_symplecticGradient`,
  `Papers.arxiv_2304_14158.symplecticGradient_eq_neg_hamiltonianVectorField`: partial derivatives
  and symplectic gradient `XH`.
* `Papers.arxiv_2304_14158.hasHamiltonianChainRule_of_contDiffBastianiOn`,
  `Papers.arxiv_2304_14158.hasDerivAt_hamiltonian_of_isHamiltonianCurve`,
  `Papers.arxiv_2304_14158.deriv_hamiltonian_sub_partialT_eq_zero`,
  `Papers.arxiv_2304_14158.isHamiltonianCurve_iff_components`: locally convex Bastiani `C¹`
  chain rule, Hamilton's equations, and energy balance along Hamiltonian curves.

## Source correspondence

* Topological dual pair and symplectic form (`main.tex:160–167`): `IsTopDualPair.*`,
  `dualitySymplecticForm_continuous_{left,right}`, `dualitySymplecticForm_represents_dual*`.
* Partial derivatives and symplectic gradient (`\label{sympgrad}`, `main.tex:169–184`):
  `HasPartial{T,P,Q}.unique`, `partial{T,P,Q}_eq_of_hasPartial{T,P,Q}`, `symplecticGradient_*`.
* Hamilton's equations and energy conservation (`\label{hamilton}`, `main.tex:188–206`):
  `hasHamiltonianChainRule_of_contDiffBastianiOn`, `hasDerivAt_hamiltonian_of_isHamiltonianCurve`,
  `deriv_hamiltonian_sub_partialT_eq_zero`, `isHamiltonianCurve_iff_components`.

## Formalization notes

* At `main.tex:204`, the second pairing in the expansion of `d/dt H(z(t), t) - ∂H/∂t(z(t), t)`
  prints `⟨q', ∂H/∂q(q, p, t)⟩` instead of `⟨q̇, ∂H/∂q(q, p, t)⟩`; formalized with time
  derivatives in `hasDerivAt_hamiltonian_of_isHamiltonianCurve` and
  `isHamiltonianCurve_iff_components`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14158

open TauCeti
open scoped Topology

/-! ### Topological dual pairs and the induced symplectic form on `Q × P` -/

section DualPair

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- A topological dual pair separates points in the left argument. -/
theorem IsTopDualPair.separatingLeft [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) : B.SeparatingLeft := by
  intro q hq
  obtain ⟨_, _, huniq⟩ := hB.existsUnique_left 0
  exact (huniq q (fun p ↦ hq p)).trans (huniq 0 (fun _ ↦ by simp)).symm

/-- A topological dual pair separates points in the right argument. -/
theorem IsTopDualPair.separatingRight [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) : B.SeparatingRight := by
  intro p hp
  obtain ⟨_, _, huniq⟩ := hB.existsUnique_right 0
  exact (huniq p (fun q ↦ hp q)).trans (huniq 0 (fun _ ↦ by simp)).symm

/-- A topological dual pair is nondegenerate. -/
theorem IsTopDualPair.nondegenerate [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) : B.Nondegenerate :=
  ⟨hB.separatingLeft, hB.separatingRight⟩

/-- A topological dual pair induces a Hausdorff topology on `Q`. -/
theorem IsTopDualPair.t2Space_left [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) : T2Space Q := by
  refine ⟨fun {q₁ q₂} hne ↦ ?_⟩
  have hsub : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
  have hex : ∃ p : P, B q₁ p ≠ B q₂ p := by
    by_contra h
    push Not at h
    exact hsub (hB.separatingLeft (q₁ - q₂) fun p ↦ by
      rw [map_sub, LinearMap.sub_apply, h p, sub_self])
  obtain ⟨p, hp⟩ := hex
  obtain ⟨u, v, hu, hv, hqu, hqv, huv⟩ := t2_separation hp
  exact ⟨(fun q : Q ↦ B q p) ⁻¹' u, (fun q : Q ↦ B q p) ⁻¹' v,
    hu.preimage (hB.continuous_left p), hv.preimage (hB.continuous_left p),
    hqu, hqv, huv.preimage _⟩

/-- A topological dual pair induces a Hausdorff topology on `P`. -/
theorem IsTopDualPair.t2Space_right [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) : T2Space P := by
  refine ⟨fun {p₁ p₂} hne ↦ ?_⟩
  have hsub : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hex : ∃ q : Q, B q p₁ ≠ B q p₂ := by
    by_contra h
    push Not at h
    exact hsub (hB.separatingRight (p₁ - p₂) fun q ↦ by rw [map_sub, h q, sub_self])
  obtain ⟨q, hq⟩ := hex
  obtain ⟨u, v, hu, hv, hpu, hpv, huv⟩ := t2_separation hq
  exact ⟨(fun p : P ↦ B q p) ⁻¹' u, (fun p : P ↦ B q p) ⁻¹' v,
    hu.preimage (hB.continuous_right q), hv.preimage (hB.continuous_right q),
    hpu, hpv, huv.preimage _⟩

/-- Right slices of `dualitySymplecticForm` are continuous for a topological dual pair. -/
theorem dualitySymplecticForm_continuous_right [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) (z' : Q × P) :
    Continuous fun z'' : Q × P ↦ dualitySymplecticForm hB.nondegenerate z' z'' := by
  simp_rw [dualitySymplecticForm_apply]
  exact ((hB.continuous_left z'.2).comp continuous_fst).sub
    ((hB.continuous_right z'.1).comp continuous_snd)

/-- Left slices of `dualitySymplecticForm` are continuous for a topological dual pair. -/
theorem dualitySymplecticForm_continuous_left [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) (z'' : Q × P) :
    Continuous fun z' : Q × P ↦ dualitySymplecticForm hB.nondegenerate z' z'' := by
  have heq : (fun z' : Q × P ↦ dualitySymplecticForm hB.nondegenerate z' z'') =
      fun z' : Q × P ↦ -(dualitySymplecticForm hB.nondegenerate z'' z') := by
    funext z'
    exact ((dualitySymplecticForm hB.nondegenerate).neg_eq z'' z').symm
  rw [heq]
  exact (dualitySymplecticForm_continuous_right hB z'').neg

/-- Every continuous linear functional on `Q × P` is uniquely represented via
`dualitySymplecticForm`. -/
theorem dualitySymplecticForm_represents_dual [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) (ℓ : (Q × P) →L[ℝ] ℝ) :
    ∃! z' : Q × P, ∀ z'' : Q × P, dualitySymplecticForm hB.nondegenerate z'' z' = ℓ z'' := by
  obtain ⟨p', hp', hp'_uniq⟩ := hB.existsUnique_right (-ℓ.comp (ContinuousLinearMap.inl ℝ Q P))
  obtain ⟨q', hq', hq'_uniq⟩ := hB.existsUnique_left (ℓ.comp (ContinuousLinearMap.inr ℝ Q P))
  refine ⟨(q', p'), fun z'' ↦ ?_, fun w hw ↦ ?_⟩
  · have hsplit : z'' = (z''.1, 0) + (0, z''.2) := by ext <;> simp
    have h1 := hq' z''.2
    have h2 := hp' z''.1
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply] at h1 h2
    calc
      dualitySymplecticForm hB.nondegenerate z'' (q', p')
          = B q' z''.2 - B z''.1 p' := rfl
      _ = ℓ (0, z''.2) - -ℓ (z''.1, 0) := by rw [h1, h2]
      _ = ℓ (z''.1, 0) + ℓ (0, z''.2) := by ring
      _ = ℓ z'' := by rw [← map_add, ← hsplit]
  · have hw1 : w.1 = q' := hq'_uniq w.1 fun p'' ↦ by
      have h0 := hw (0, p'')
      simp only [dualitySymplecticForm_apply, map_zero, LinearMap.zero_apply, sub_zero] at h0
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using h0
    have hw2 : w.2 = p' := hp'_uniq w.2 fun q'' ↦ by
      have h0 := hw (q'', 0)
      simp only [dualitySymplecticForm_apply, map_zero, zero_sub] at h0
      simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      linarith
    exact Prod.ext hw1 hw2

/-- Every continuous linear functional on `Q × P` is represented in the right slot of
`dualitySymplecticForm`. -/
theorem dualitySymplecticForm_represents_dual_right [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) (ℓ : (Q × P) →L[ℝ] ℝ) :
    ∃ z'' : Q × P, ∀ z' : Q × P, dualitySymplecticForm hB.nondegenerate z' z'' = ℓ z' :=
  (dualitySymplecticForm_represents_dual hB ℓ).exists

/-- Every continuous linear functional on `Q × P` is represented in the left slot of
`dualitySymplecticForm`. -/
theorem dualitySymplecticForm_represents_dual_left [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) (ℓ : (Q × P) →L[ℝ] ℝ) :
    ∃ z' : Q × P, ∀ z'' : Q × P, dualitySymplecticForm hB.nondegenerate z' z'' = ℓ z'' := by
  obtain ⟨z', hz', -⟩ := dualitySymplecticForm_represents_dual hB (-ℓ)
  refine ⟨z', fun z'' ↦ ?_⟩
  rw [← (dualitySymplecticForm hB.nondegenerate).neg_eq z'' z', hz' z'', neg_apply, neg_neg]

/-- Every continuous linear functional on `Q × P` is represented via
`(dualitySymplecticForm hB.nondegenerate).toBilinForm.flip`. -/
theorem dualitySymplecticForm_flip_represents_dual [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) (ℓ : (Q × P) →L[ℝ] ℝ) :
    ∃ z' : Q × P, ∀ z'' : Q × P,
      (dualitySymplecticForm hB.nondegenerate).toBilinForm.flip z'' z' = ℓ z'' := by
  simpa [LinearMap.flip_apply] using dualitySymplecticForm_represents_dual_left hB ℓ

end DualPair

/-! ### Partial derivatives and symplectic gradient of a time-dependent Hamiltonian -/

section TimePartial

variable {Q P : Type*}

/-- Uniqueness of `∂H/∂t (q, p, t)`. -/
theorem HasPartialT.unique {H : (Q × P) → ℝ → ℝ} {q : Q} {p : P} {t dt₁ dt₂ : ℝ}
    (h₁ : HasPartialT H q p t dt₁) (h₂ : HasPartialT H q p t dt₂) :
    dt₁ = dt₂ :=
  HasDerivAt.unique h₁ h₂

/-- Whenever `HasPartialT H q p t dt` holds, `partialT H q p t = dt`. -/
theorem partialT_eq_of_hasPartialT {H : (Q × P) → ℝ → ℝ} {q : Q} {p : P} {t dt : ℝ}
    (h : HasPartialT H q p t dt) :
    partialT H q p t = dt :=
  h.deriv

end TimePartial

section SymplecticGradient

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- Uniqueness of `∂H/∂p (q, p, t)` when `B` separates points in `Q`. -/
theorem HasPartialP.unique {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hsep : B.SeparatingLeft)
    {H : (Q × P) → ℝ → ℝ} {q : Q} {p : P} {t : ℝ} {dp₁ dp₂ : Q}
    (h₁ : HasPartialP B H q p t dp₁) (h₂ : HasPartialP B H q p t dp₂) :
    dp₁ = dp₂ := by
  rw [← sub_eq_zero]
  refine hsep (dp₁ - dp₂) fun p' ↦ ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact (h₁ p').unique (h₂ p')

/-- Uniqueness of `∂H/∂q (q, p, t)` when `B` separates points in `P`. -/
theorem HasPartialQ.unique {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hsep : B.SeparatingRight)
    {H : (Q × P) → ℝ → ℝ} {q : Q} {p : P} {t : ℝ} {dq₁ dq₂ : P}
    (h₁ : HasPartialQ B H q p t dq₁) (h₂ : HasPartialQ B H q p t dq₂) :
    dq₁ = dq₂ := by
  rw [← sub_eq_zero]
  refine hsep (dq₁ - dq₂) fun q' ↦ ?_
  rw [map_sub, sub_eq_zero]
  exact (h₁ q').unique (h₂ q')

/-- Whenever `HasPartialP B H q p t dp` holds and `B` separates points in `Q`, `partialP` equals
`dp`. -/
theorem partialP_eq_of_hasPartialP {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hsep : B.SeparatingLeft)
    {H : (Q × P) → ℝ → ℝ} {q : Q} {p : P} {t : ℝ} {dp : Q}
    (h : HasPartialP B H q p t dp) :
    partialP B H q p t = dp := by
  classical
  have hex : ∃ d : Q, HasPartialP B H q p t d := ⟨dp, h⟩
  simp only [partialP_def, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique hsep h

/-- Whenever `HasPartialQ B H q p t dq` holds and `B` separates points in `P`, `partialQ` equals
`dq`. -/
theorem partialQ_eq_of_hasPartialQ {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hsep : B.SeparatingRight)
    {H : (Q × P) → ℝ → ℝ} {q : Q} {p : P} {t : ℝ} {dq : P}
    (h : HasPartialQ B H q p t dq) :
    partialQ B H q p t = dq := by
  classical
  have hex : ∃ d : P, HasPartialQ B H q p t d := ⟨dq, h⟩
  simp only [partialQ_def, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique hsep h

/-- Defining coordinate formula for `symplecticGradient`. -/
theorem symplecticGradient_def (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (q : Q) (p : P) (t : ℝ) :
    symplecticGradient B H (q, p) t = (partialP B H q p t, -partialQ B H q p t) :=
  rfl

/-- Component formula for `symplecticGradient` at a general state `z : Q × P`. -/
theorem symplecticGradient_apply (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (z : Q × P) (t : ℝ) :
    symplecticGradient B H z t = (partialP B H z.1 z.2 t, -partialQ B H z.1 z.2 t) :=
  rfl

/-- First component of `symplecticGradient` is `∂H/∂p`. -/
@[simp, grind =]
theorem symplecticGradient_fst (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (z : Q × P) (t : ℝ) :
    (symplecticGradient B H z t).1 = partialP B H z.1 z.2 t :=
  rfl

/-- Second component of `symplecticGradient` is `-∂H/∂q`. -/
@[simp, grind =]
theorem symplecticGradient_snd (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (z : Q × P) (t : ℝ) :
    (symplecticGradient B H z t).2 = -partialQ B H z.1 z.2 t :=
  rfl

/-- Pairing any variation `z' = (q', p')` with `XH(z, t)` under `dualitySymplecticForm` yields
`B (∂H/∂p) p' + B q' (∂H/∂q)`. -/
theorem dualitySymplecticForm_symplecticGradient {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (H : (Q × P) → ℝ → ℝ) (z z' : Q × P) (t : ℝ) :
    dualitySymplecticForm hB z' (symplecticGradient B H z t) =
      B (partialP B H z.1 z.2 t) z'.2 + B z'.1 (partialQ B H z.1 z.2 t) := by
  simp only [dualitySymplecticForm_apply, symplecticGradient_fst, symplecticGradient_snd, map_neg,
    sub_neg_eq_add]

end SymplecticGradient

section SymplecticGradientNormed

/-- On finite-dimensional real normed spaces, `symplecticGradient B H z t` coincides with
`-(dualitySymplecticForm hB).hamiltonianVectorField (fun w ↦ H w t) z` whenever `H (·, t)` is
differentiable at `z` and admits partial derivatives `HasPartialP`, `HasPartialQ`. -/
theorem symplecticGradient_eq_neg_hamiltonianVectorField
    {Q P : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    {H : (Q × P) → ℝ → ℝ} {z : Q × P} {t : ℝ}
    (hH : DifferentiableAt ℝ (fun w : Q × P ↦ H w t) z)
    {dp : Q} (hdp : HasPartialP B H z.1 z.2 t dp)
    {dq : P} (hdq : HasPartialQ B H z.1 z.2 t dq) :
    symplecticGradient B H z t =
      -((dualitySymplecticForm hB).hamiltonianVectorField (fun w ↦ H w t) z) := by
  rw [neg_eq_iff_eq_neg.symm,
    (dualitySymplecticForm hB).eq_hamiltonianVectorField_iff (fun w ↦ H w t) z]
  intro v
  have hneg : dualitySymplecticForm hB (-symplecticGradient B H z t) v =
      dualitySymplecticForm hB v (symplecticGradient B H z t) := by
    change (dualitySymplecticForm hB).toBilinForm (-symplecticGradient B H z t) v =
      (dualitySymplecticForm hB).toBilinForm v (symplecticGradient B H z t)
    rw [map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg]
    exact ((dualitySymplecticForm hB).neg_eq v (symplecticGradient B H z t)).symm
  rw [hneg, dualitySymplecticForm_symplecticGradient,
    partialP_eq_of_hasPartialP hB.1 hdp, partialQ_eq_of_hasPartialQ hB.2 hdq]
  have hp_line : HasDerivAt (fun ε : ℝ ↦ (z.1, z.2 + ε • v.2)) ((0 : Q), v.2) 0 := by
    have h2 : HasDerivAt (fun ε : ℝ ↦ z.2 + ε • v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add z.2
    simpa using (hasDerivAt_const (0 : ℝ) z.1).prodMk h2
  have hq_line : HasDerivAt (fun ε : ℝ ↦ (z.1 + ε • v.1, z.2)) (v.1, (0 : P)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ z.1 + ε • v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add z.1
    simpa using h1.prodMk (hasDerivAt_const (0 : ℝ) z.2)
  have hfp : B dp v.2 = fderiv ℝ (fun w : Q × P ↦ H w t) z ((0 : Q), v.2) := by
    have hH0 : HasFDerivAt (fun w : Q × P ↦ H w t)
        (fderiv ℝ (fun w : Q × P ↦ H w t) z) (z.1, z.2 + (0 : ℝ) • v.2) := by
      simpa using hH.hasFDerivAt
    have hcomp : HasDerivAt (fun ε : ℝ ↦ H (z.1, z.2 + ε • v.2) t)
        (fderiv ℝ (fun w : Q × P ↦ H w t) z ((0 : Q), v.2)) 0 := by
      simpa [Function.comp_def] using hH0.comp_hasDerivAt (0 : ℝ) hp_line
    exact (hdp v.2).unique hcomp
  have hfq : B v.1 dq = fderiv ℝ (fun w : Q × P ↦ H w t) z (v.1, (0 : P)) := by
    have hH0 : HasFDerivAt (fun w : Q × P ↦ H w t)
        (fderiv ℝ (fun w : Q × P ↦ H w t) z) (z.1 + (0 : ℝ) • v.1, z.2) := by
      simpa using hH.hasFDerivAt
    have hcomp : HasDerivAt (fun ε : ℝ ↦ H (z.1 + ε • v.1, z.2) t)
        (fderiv ℝ (fun w : Q × P ↦ H w t) z (v.1, (0 : P))) 0 := by
      simpa [Function.comp_def] using hH0.comp_hasDerivAt (0 : ℝ) hq_line
    exact (hdq v.1).unique hcomp
  have hvsplit : v = ((0 : Q), v.2) + (v.1, (0 : P)) := by ext <;> simp
  rw [hfp, hfq, ← map_add, ← hvsplit]

end SymplecticGradientNormed

/-! ### Hamiltonian evolution equations and energy conservation -/

section HamiltonianDynamics

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- Rewriting the chain-rule derivative in terms of `dualitySymplecticForm` and
`symplecticGradient`. -/
theorem HasHamiltonianChainRule.hasDerivAt_symplectic {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ}
    (hB : B.Nondegenerate) {H : (Q × P) → ℝ → ℝ} {c dc : ℝ → Q × P} {t : ℝ}
    (hcr : HasHamiltonianChainRule B H c dc t) :
    HasDerivAt (fun τ : ℝ ↦ H (c τ) τ)
      (partialT H (c t).1 (c t).2 t +
        dualitySymplecticForm hB (dc t) (symplecticGradient B H (c t) t)) t := by
  rw [dualitySymplecticForm_symplecticGradient]
  exact hcr

/-- In any real topological vector space, a curve `g : ℝ → G` has derivative `y` at `t` if and
only if it has directional derivative `y` at `t` in direction `1`. -/
theorem hasDerivAt_iff_hasDirectionalDerivAt_one
    {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    {g : ℝ → G} {y : G} {t : ℝ} :
    HasDerivAt g y t ↔ LocallyConvex.HasDirectionalDerivAt g y t 1 := by
  rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  have hprod : 𝓝 t ×ˢ pure t = Filter.map (fun s : ℝ ↦ (t + s, t)) (𝓝 0) := by
    have hmap : Filter.map (fun s : ℝ ↦ (t + s, t)) (𝓝 0) =
        Filter.map (fun x : ℝ ↦ (x, t)) (Filter.map (fun s : ℝ ↦ t + s) (𝓝 0)) := rfl
    rw [hmap, map_add_left_nhds_zero, Filter.prod_pure]
  rw [hprod, Asymptotics.isLittleOTVS_map]
  simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, add_sub_cancel_left,
    LocallyConvex.hasDirectionalDerivAt_def, smul_eq_mul, mul_one]
  have hins : (fun s : ℝ ↦ g (t + s) - g t - s • y) =o[ℝ; 𝓝 0] (fun s : ℝ ↦ s) ↔
      (fun s : ℝ ↦ g (t + s) - g t - s • y) =o[ℝ; nhdsWithin 0 ({0}ᶜ)] (fun s : ℝ ↦ s) := by
    have h0 : g (t + (0 : ℝ)) - g t - (0 : ℝ) • y = 0 := by simp
    have hcov : insert (0 : ℝ) ({0}ᶜ : Set ℝ) = Set.univ := by
      ext x
      simp [Classical.em (x = 0)]
    have h1 := Asymptotics.isLittleOTVS_insert (𝕜 := ℝ)
      (f := fun s : ℝ ↦ g (t + s) - g t - s • y) (x := (0 : ℝ))
      (s := ({0}ᶜ : Set ℝ)) (g := fun s : ℝ ↦ s) h0
    rw [hcov, nhdsWithin_univ] at h1
    exact h1
  rw [hins, Asymptotics.isLittleOTVS_iff_tendsto_inv_smul
    (eventually_mem_nhdsWithin.mono fun s (hs : s ≠ 0) h0 ↦ absurd h0 hs)]
  have hcongr : (fun s : ℝ ↦ s⁻¹ • (g (t + s) - g t - s • y)) =ᶠ[nhdsWithin 0 {0}ᶜ]
      fun s : ℝ ↦ s⁻¹ • (g (t + s) - g t) - y :=
    eventually_mem_nhdsWithin.mono fun s (hs : s ≠ 0) ↦ by
      dsimp only
      rw [smul_sub, inv_smul_smul₀ hs]
  rw [Filter.tendsto_congr' hcongr, tendsto_sub_nhds_zero_iff]

/-- A product curve `f : ℝ → E × F` into real topological vector spaces has derivative `df` at `t`
if and only if each component has derivative `df.1`, resp. `df.2`, at `t`. -/
theorem hasDerivAt_prod_iff
    {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {f : ℝ → E × F} {df : E × F} {t : ℝ} :
    HasDerivAt f df t ↔
      HasDerivAt (fun τ : ℝ ↦ (f τ).1) df.1 t ∧
        HasDerivAt (fun τ : ℝ ↦ (f τ).2) df.2 t := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  exact Asymptotics.isLittleOTVS_prodMk_left

end HamiltonianDynamics

section BastianiChainRule

variable {Q P : Type*}
  [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q]
  [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
  [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]
  [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]

/-- Existence of `∂H/∂p` for a Bastiani `C¹` Hamiltonian on an open subset `U ⊆ (Q × P) × ℝ`. -/
theorem exists_hasPartialP_of_contDiffBastianiOn
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {q : Q} {p : P} {t : ℝ} (htU : ((q, p), t) ∈ U) :
    ∃ dp : Q, HasPartialP B H q p t dp := by
  let DF := LocallyConvex.bastianiDerivCLM hH hU htU
  let LP : P →L[ℝ] (Q × P) × ℝ :=
    (ContinuousLinearMap.inl ℝ (Q × P) ℝ).comp (ContinuousLinearMap.inr ℝ Q P)
  obtain ⟨dp, hdp, -⟩ := hPair.existsUnique_left (DF.comp LP)
  refine ⟨dp, fun p' ↦ ?_⟩
  rw [hasDerivAt_iff_hasDirectionalDerivAt_one, hdp p']
  have hdir := hH.hasDirectionalDerivAt htU (LP p')
  rw [← LocallyConvex.bastianiDerivCLM_apply hH hU htU (LP p')] at hdir
  refine hdir.congr' (Filter.Eventually.of_forall fun s ↦ ?_)
  simp [LP]

/-- Existence of `∂H/∂q` for a Bastiani `C¹` Hamiltonian on an open subset `U ⊆ (Q × P) × ℝ`. -/
theorem exists_hasPartialQ_of_contDiffBastianiOn
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {q : Q} {p : P} {t : ℝ} (htU : ((q, p), t) ∈ U) :
    ∃ dq : P, HasPartialQ B H q p t dq := by
  let DF := LocallyConvex.bastianiDerivCLM hH hU htU
  let LQ : Q →L[ℝ] (Q × P) × ℝ :=
    (ContinuousLinearMap.inl ℝ (Q × P) ℝ).comp (ContinuousLinearMap.inl ℝ Q P)
  obtain ⟨dq, hdq, -⟩ := hPair.existsUnique_right (DF.comp LQ)
  refine ⟨dq, fun q' ↦ ?_⟩
  rw [hasDerivAt_iff_hasDirectionalDerivAt_one, hdq q']
  have hdir := hH.hasDirectionalDerivAt htU (LQ q')
  rw [← LocallyConvex.bastianiDerivCLM_apply hH hU htU (LQ q')] at hdir
  refine hdir.congr' (Filter.Eventually.of_forall fun s ↦ ?_)
  simp [LQ]

/-- Existence and formula for `∂H/∂t` for a Bastiani `C¹` Hamiltonian on an open subset
`U ⊆ (Q × P) × ℝ`. -/
theorem hasPartialT_of_contDiffBastianiOn
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {q : Q} {p : P} {t : ℝ} (htU : ((q, p), t) ∈ U) :
    HasPartialT H q p t
      (LocallyConvex.bastianiDerivCLM hH hU htU (((0 : Q), (0 : P)), (1 : ℝ))) := by
  rw [hasPartialT_def, hasDerivAt_iff_hasDirectionalDerivAt_one,
    LocallyConvex.bastianiDerivCLM_apply]
  refine (hH.hasDirectionalDerivAt htU (((0 : Q), (0 : P)), (1 : ℝ))).congr'
    (Filter.Eventually.of_forall fun s ↦ ?_)
  simp

/-- Chain rule for a Bastiani `C¹` Hamiltonian on locally convex spaces in topological duality. -/
theorem hasHamiltonianChainRule_of_contDiffBastianiOn
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {c dc : ℝ → Q × P} {t : ℝ}
    (hc : HasDerivAt c (dc t) t) (htU : (c t, t) ∈ U) :
    HasHamiltonianChainRule B H c dc t := by
  let DF := LocallyConvex.bastianiDerivCLM hH hU htU
  have hcurve : HasDerivAt (fun τ : ℝ ↦ (c τ, τ)) (dc t, (1 : ℝ)) t :=
    hasDerivAt_prod_iff.mpr ⟨hc, hasDerivAt_id t⟩
  have hcomp : HasDerivAt (fun τ : ℝ ↦ H (c τ) τ) (DF (dc t, (1 : ℝ))) t := by
    rw [hasDerivAt_iff_hasDirectionalDerivAt_one, LocallyConvex.bastianiDerivCLM_apply]
    exact (hasDerivAt_iff_hasDirectionalDerivAt_one.mp hcurve).comp hH hU htU
  have hdt : HasPartialT H (c t).1 (c t).2 t (DF (((0 : Q), (0 : P)), (1 : ℝ))) :=
    hasPartialT_of_contDiffBastianiOn hH hU htU
  obtain ⟨dp, hdp⟩ := exists_hasPartialP_of_contDiffBastianiOn hPair hH hU htU
  obtain ⟨dq, hdq⟩ := exists_hasPartialQ_of_contDiffBastianiOn hPair hH hU htU
  have hfp : B dp (dc t).2 = DF (((0 : Q), (dc t).2), (0 : ℝ)) := by
    refine (hdp (dc t).2).unique ((hasDerivAt_iff_hasDirectionalDerivAt_one).mpr ?_)
    rw [LocallyConvex.bastianiDerivCLM_apply]
    refine (hH.hasDirectionalDerivAt htU (((0 : Q), (dc t).2), (0 : ℝ))).congr'
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hpt : ((c t, t) + s • (((0 : Q), (dc t).2), (0 : ℝ)) : (Q × P) × ℝ) =
        (((c t).1, (c t).2 + s • (dc t).2), t) := by
      ext <;> simp
    simp only [hpt, zero_add, zero_smul, add_zero, smul_eq_mul, mul_one]
  have hfq : B (dc t).1 dq = DF (((dc t).1, (0 : P)), (0 : ℝ)) := by
    refine (hdq (dc t).1).unique ((hasDerivAt_iff_hasDirectionalDerivAt_one).mpr ?_)
    rw [LocallyConvex.bastianiDerivCLM_apply]
    refine (hH.hasDirectionalDerivAt htU (((dc t).1, (0 : P)), (0 : ℝ))).congr'
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hpt : ((c t, t) + s • (((dc t).1, (0 : P)), (0 : ℝ)) : (Q × P) × ℝ) =
        (((c t).1 + s • (dc t).1, (c t).2), t) := by
      ext <;> simp
    simp only [hpt, zero_add, zero_smul, add_zero, smul_eq_mul, mul_one]
  have hsplit : ((dc t, (1 : ℝ)) : (Q × P) × ℝ) =
      (((0 : Q), (0 : P)), (1 : ℝ)) +
        ((((0 : Q), (dc t).2), (0 : ℝ)) + (((dc t).1, (0 : P)), (0 : ℝ))) := by
    ext <;> simp
  have hval : DF (dc t, (1 : ℝ)) =
      partialT H (c t).1 (c t).2 t +
        (B (partialP B H (c t).1 (c t).2 t) (dc t).2 +
          B (dc t).1 (partialQ B H (c t).1 (c t).2 t)) := by
    rw [partialT_eq_of_hasPartialT hdt, partialP_eq_of_hasPartialP hPair.separatingLeft hdp,
      partialQ_eq_of_hasPartialQ hPair.separatingRight hdq, hfp, hfq, ← map_add, ← map_add,
      ← hsplit]
  rw [hasHamiltonianChainRule_def, ← hval]
  exact hcomp

/-- **Conservation of energy along Hamiltonian dynamics.** Along any Hamiltonian evolution curve
`c`, `d/dt H(c(t), t) = ∂H/∂t(c(t), t)`. -/
theorem hasDerivAt_hamiltonian_of_isHamiltonianCurve
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {c : ℝ → Q × P} {s : Set ℝ}
    (hc : IsHamiltonianCurve B H c s) {t : ℝ} (ht : t ∈ s) (htU : (c t, t) ∈ U) :
    HasDerivAt (fun τ : ℝ ↦ H (c τ) τ) (partialT H (c t).1 (c t).2 t) t := by
  have hcr := hasHamiltonianChainRule_of_contDiffBastianiOn hPair hH hU (hc t ht) htU
  have hd := hcr.hasDerivAt_symplectic hPair.nondegenerate
  rw [(dualitySymplecticForm hPair.nondegenerate).self_eq_zero, add_zero] at hd
  exact hd

/-- Differential energy balance along a Hamiltonian evolution curve:
`d/dt H(c(t), t) - ∂H/∂t(c(t), t) = 0`. -/
theorem deriv_hamiltonian_sub_partialT_eq_zero
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {c : ℝ → Q × P} {s : Set ℝ}
    (hc : IsHamiltonianCurve B H c s) {t : ℝ} (ht : t ∈ s) (htU : (c t, t) ∈ U) :
    deriv (fun τ : ℝ ↦ H (c τ) τ) t - partialT H (c t).1 (c t).2 t = 0 := by
  rw [(hasDerivAt_hamiltonian_of_isHamiltonianCurve hPair hH hU hc ht htU).deriv, sub_self]

end BastianiChainRule

section HamiltonianDynamicsNormed

/-- On real normed spaces, any Fréchet-differentiable Hamiltonian `H : (Q × P) → ℝ → ℝ` with
topological duality `B` satisfies `HasHamiltonianChainRule` along every differentiable curve `c`. -/
theorem hasHamiltonianChainRule_of_differentiableAt
    {Q P : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {c dc : ℝ → Q × P} {t : ℝ}
    (hc : HasDerivAt c (dc t) t)
    (hH : DifferentiableAt ℝ (fun w : (Q × P) × ℝ ↦ H w.1 w.2) (c t, t)) :
    HasHamiltonianChainRule B H c dc t := by
  set H' : (Q × P) × ℝ → ℝ := fun w ↦ H w.1 w.2
  set DF : ((Q × P) × ℝ) →L[ℝ] ℝ := fderiv ℝ H' (c t, t)
  have hcurve : HasDerivAt (fun τ : ℝ ↦ (c τ, τ)) (dc t, (1 : ℝ)) t :=
    hc.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun τ : ℝ ↦ H (c τ) τ) (DF (dc t, (1 : ℝ))) t := by
    simpa [H', Function.comp_def] using
      hH.hasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ (c τ, τ)) t hcurve
  have hdt : HasPartialT H (c t).1 (c t).2 t (DF (((0 : Q), (0 : P)), (1 : ℝ))) := by
    have ht_line : HasDerivAt (fun τ : ℝ ↦ ((c t, τ) : (Q × P) × ℝ))
        (((0 : Q), (0 : P)), (1 : ℝ)) t :=
      (hasDerivAt_const t (c t)).prodMk (hasDerivAt_id t)
    rw [hasPartialT_def]
    simpa [H', Function.comp_def] using
      hH.hasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ ((c t, τ) : (Q × P) × ℝ)) t ht_line
  let LP : P →L[ℝ] (Q × P) × ℝ :=
    (ContinuousLinearMap.inl ℝ (Q × P) ℝ).comp (ContinuousLinearMap.inr ℝ Q P)
  obtain ⟨dp, hdp_eq, -⟩ := hPair.existsUnique_left (DF.comp LP)
  have hdp : HasPartialP B H (c t).1 (c t).2 t dp := fun p' ↦ by
    rw [hdp_eq p']
    have hp_line : HasDerivAt (fun ε : ℝ ↦ (((c t).1, (c t).2 + ε • p'), t)) (LP p') 0 := by
      have h2 : HasDerivAt (fun ε : ℝ ↦ (c t).2 + ε • p') p' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p').const_add (c t).2
      simpa [LP] using ((hasDerivAt_const (0 : ℝ) (c t).1).prodMk h2).prodMk
        (hasDerivAt_const (0 : ℝ) t)
    have hH0 : HasFDerivAt H' DF (((c t).1, (c t).2 + (0 : ℝ) • p'), t) := by
      simpa using hH.hasFDerivAt
    simpa [H', Function.comp_def] using
      hH0.comp_hasDerivAt (f := fun ε : ℝ ↦ (((c t).1, (c t).2 + ε • p'), t)) (0 : ℝ) hp_line
  let LQ : Q →L[ℝ] (Q × P) × ℝ :=
    (ContinuousLinearMap.inl ℝ (Q × P) ℝ).comp (ContinuousLinearMap.inl ℝ Q P)
  obtain ⟨dq, hdq_eq, -⟩ := hPair.existsUnique_right (DF.comp LQ)
  have hdq : HasPartialQ B H (c t).1 (c t).2 t dq := fun q' ↦ by
    rw [hdq_eq q']
    have hq_line : HasDerivAt (fun ε : ℝ ↦ (((c t).1 + ε • q', (c t).2), t)) (LQ q') 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ (c t).1 + ε • q') q' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q').const_add (c t).1
      simpa [LQ] using (h1.prodMk (hasDerivAt_const (0 : ℝ) (c t).2)).prodMk
        (hasDerivAt_const (0 : ℝ) t)
    have hH0 : HasFDerivAt H' DF (((c t).1 + (0 : ℝ) • q', (c t).2), t) := by
      simpa using hH.hasFDerivAt
    simpa [H', Function.comp_def] using
      hH0.comp_hasDerivAt (f := fun ε : ℝ ↦ (((c t).1 + ε • q', (c t).2), t)) (0 : ℝ) hq_line
  have hsplit : ((dc t, (1 : ℝ)) : (Q × P) × ℝ) =
      (((0 : Q), (0 : P)), (1 : ℝ)) + (LP (dc t).2 + LQ (dc t).1) := by
    ext <;> simp [LP, LQ]
  have hval : DF (dc t, (1 : ℝ)) =
      partialT H (c t).1 (c t).2 t +
        (B (partialP B H (c t).1 (c t).2 t) (dc t).2 +
          B (dc t).1 (partialQ B H (c t).1 (c t).2 t)) := by
    rw [partialT_eq_of_hasPartialT hdt, partialP_eq_of_hasPartialP hPair.separatingLeft hdp,
      partialQ_eq_of_hasPartialQ hPair.separatingRight hdq, hdp_eq (dc t).2, hdq_eq (dc t).1]
    simp only [ContinuousLinearMap.comp_apply, ← map_add, ← hsplit]
  rw [hasHamiltonianChainRule_def, ← hval]
  exact hcomp

/-- Conservation of energy along Hamiltonian dynamics on real normed spaces for a
Fréchet-differentiable Hamiltonian. -/
theorem hasDerivAt_hamiltonian_of_isHamiltonianCurve_of_differentiableAt
    {Q P : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {c : ℝ → Q × P} {s : Set ℝ}
    (hc : IsHamiltonianCurve B H c s) {t : ℝ} (ht : t ∈ s)
    (hH : DifferentiableAt ℝ (fun w : (Q × P) × ℝ ↦ H w.1 w.2) (c t, t)) :
    HasDerivAt (fun τ : ℝ ↦ H (c τ) τ) (partialT H (c t).1 (c t).2 t) t := by
  have hcr := hasHamiltonianChainRule_of_differentiableAt hPair (hc t ht) hH
  have hd := hcr.hasDerivAt_symplectic hPair.nondegenerate
  rw [(dualitySymplecticForm hPair.nondegenerate).self_eq_zero, add_zero] at hd
  exact hd

/-- Differential energy balance along a Hamiltonian evolution curve on real normed spaces for a
Fréchet-differentiable Hamiltonian. -/
theorem deriv_hamiltonian_sub_partialT_eq_zero_of_differentiableAt
    {Q P : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {c : ℝ → Q × P} {s : Set ℝ}
    (hc : IsHamiltonianCurve B H c s) {t : ℝ} (ht : t ∈ s)
    (hH : DifferentiableAt ℝ (fun w : (Q × P) × ℝ ↦ H w.1 w.2) (c t, t)) :
    deriv (fun τ : ℝ ↦ H (c τ) τ) t - partialT H (c t).1 (c t).2 t = 0 := by
  rw [(hasDerivAt_hamiltonian_of_isHamiltonianCurve_of_differentiableAt hPair hc ht hH).deriv,
    sub_self]

/-- Component form of Hamilton's equations on real topological vector spaces:
`q'(t) = ∂H/∂p(q, p, t)` and `p'(t) = -∂H/∂q(q, p, t)`. -/
theorem isHamiltonianCurve_iff_components
    {Q P : Type*}
    [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [ContinuousSMul ℝ P]
    (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (c : ℝ → Q × P) (s : Set ℝ) :
    IsHamiltonianCurve B H c s ↔
      ∀ t ∈ s,
        HasDerivAt (fun τ : ℝ ↦ (c τ).1) (partialP B H (c t).1 (c t).2 t) t ∧
          HasDerivAt (fun τ : ℝ ↦ (c τ).2) (-partialQ B H (c t).1 (c t).2 t) t := by
  refine forall₂_congr fun t _ ↦ ?_
  simpa [symplecticGradient_apply] using
    (hasDerivAt_prod_iff (f := c) (df := symplecticGradient B H (c t) t) (t := t))

end HamiltonianDynamicsNormed

end Papers.arxiv_2304_14158

end
