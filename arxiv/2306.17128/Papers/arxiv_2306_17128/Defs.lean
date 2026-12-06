/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Galloway, "A note on null
   distance and causality encoding", arXiv:2306.17128 (v1), https://arxiv.org/abs/2306.17128v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.AcausalSurface
public import PaperLib.Geometry.Lorentzian.Chronology
public import PaperLib.Geometry.Lorentzian.NullDistance

/-!
# Future and Past Causal Completeness and Piecewise-Smooth Null Distance

Formalizes Galloway's notions of future and past causal completeness for acausal `C⁰` spacelike
hypersurfaces (`IsFutureCausallyComplete`, `IsPastCausallyComplete`), together with their basic
unfolding API, ambient-space closure characterization, time-reversal duality, subsequence
extraction in `S`, compactness criteria, and the piecewise-smooth null length and null distance
(`IsPastCausalCurveOn`, `IsPiecewiseCausalCurveOn`, `piecewiseNullEDist`, `piecewiseNullDist`).

## Source correspondence

* `main.tex` (arXiv:2306.17128v1, lines 318–325, 363–366):
  - `IsPiecewiseCausalCurveOn`, `piecewiseNullLength_eq_sum`, `piecewiseNullEDist`,
    `piecewiseNullDist`: piecewise-smooth null length and Sormani--Vega null distance.
  - `IsFutureCausallyComplete`, `IsPastCausallyComplete`: definition of future and past causal
    completeness (`J⁻(p) ∩ S` has compact closure in `S` for all `p ∈ J⁺(S)`, and time-dually).
  - `isFutureCausallyComplete_of_isCompact`, `isPastCausallyComplete_of_isCompact`: every compact
    acausal `C⁰` hypersurface is future and past causally complete.
-/

public section

open Filter Set Topology
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace Papers.arxiv_2306_17128

open Manifold PaperLib.Geometry.Lorentzian TauCeti TauCeti.Manifold

section CausalCompleteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

private theorem reverseTimeOrientation_reverseTimeOrientation (τ_or : TimeOrientation g) :
    reverseTimeOrientation (reverseTimeOrientation τ_or) = τ_or := by
  refine TimeOrientation.ext (ContMDiffSection.ext fun x ↦ ?_)
  change (reverseTimeOrientation (reverseTimeOrientation τ_or)) x = τ_or x
  simp only [reverseTimeOrientation_apply, neg_neg]

/-- An acausal hypersurface `S ⊆ X` is **future causally complete** if for every `p ∈ J⁺(S)`, the
subset `J⁻(p) ∩ S` has compact closure in the subspace topology of `S`. -/
@[nolint defsWithUnderscore]
def IsFutureCausallyComplete (τ_or : TimeOrientation g) (S : Set X) : Prop :=
  IsAcausalHypersurface τ_or S ∧
    ∀ p ∈ lipCausalFutureSet τ_or S,
      IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalPast τ_or p))

/-- An acausal hypersurface `S ⊆ X` is **past causally complete** if for every `p ∈ J⁻(S)`, the
subset `J⁺(p) ∩ S` has compact closure in the subspace topology of `S`. -/
@[nolint defsWithUnderscore]
def IsPastCausallyComplete (τ_or : TimeOrientation g) (S : Set X) : Prop :=
  IsAcausalHypersurface τ_or S ∧
    ∀ p ∈ lipCausalPastSet τ_or S,
      IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalFuture τ_or p))

theorem isFutureCausallyComplete_def (τ_or : TimeOrientation g) (S : Set X) :
    IsFutureCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalFutureSet τ_or S,
          IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalPast τ_or p)) := Iff.rfl

theorem isPastCausallyComplete_def (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalPastSet τ_or S,
          IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalFuture τ_or p)) := Iff.rfl

@[simp, grind =]
theorem isFutureCausallyComplete_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsFutureCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalFutureSet τ_or S,
          IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalPast τ_or p)) := Iff.rfl

@[simp, grind =]
theorem isPastCausallyComplete_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalPastSet τ_or S,
          IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalFuture τ_or p)) := Iff.rfl

theorem IsFutureCausallyComplete.isAcausalHypersurface {τ_or : TimeOrientation g} {S : Set X}
    (h : IsFutureCausallyComplete τ_or S) : IsAcausalHypersurface τ_or S := h.1

theorem IsFutureCausallyComplete.isCompact_closure {τ_or : TimeOrientation g} {S : Set X}
    (h : IsFutureCausallyComplete τ_or S) {p : X} (hp : p ∈ lipCausalFutureSet τ_or S) :
    IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalPast τ_or p)) :=
  h.2 p hp

theorem IsPastCausallyComplete.isAcausalHypersurface {τ_or : TimeOrientation g} {S : Set X}
    (h : IsPastCausallyComplete τ_or S) : IsAcausalHypersurface τ_or S := h.1

theorem IsPastCausallyComplete.isCompact_closure {τ_or : TimeOrientation g} {S : Set X}
    (h : IsPastCausallyComplete τ_or S) {p : X} (hp : p ∈ lipCausalPastSet τ_or S) :
    IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalFuture τ_or p)) :=
  h.2 p hp

/-- Compactness of the closure of `J⁻(p) ∩ S` in the subspace topology of `S` is equivalent to
compactness of `closure (J⁻(p) ∩ S) ∩ S` in `X`. -/
theorem isCompact_closure_preimage_iff (S A : Set X) :
    IsCompact (closure ((Subtype.val : S → X) ⁻¹' A)) ↔ IsCompact (closure (A ∩ S) ∩ S) := by
  have himg : (Subtype.val : S → X) '' closure ((Subtype.val : S → X) ⁻¹' A) =
      closure (A ∩ S) ∩ S := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      Subtype.image_preimage_coe, Subtype.image_preimage_coe, inter_comm S A,
      inter_comm S (closure (A ∩ S))]
  rw [← himg]
  exact Topology.IsEmbedding.subtypeVal.isCompact_iff

theorem isFutureCausallyComplete_iff_ambient (τ_or : TimeOrientation g) (S : Set X) :
    IsFutureCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalFutureSet τ_or S, IsCompact (closure (lipCausalPast τ_or p ∩ S) ∩ S) := by
  simp only [isFutureCausallyComplete_iff, isCompact_closure_preimage_iff]

theorem isPastCausallyComplete_iff_ambient (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalPastSet τ_or S, IsCompact (closure (lipCausalFuture τ_or p ∩ S) ∩ S) := by
  simp only [isPastCausallyComplete_iff, isCompact_closure_preimage_iff]

theorem isFutureCausallyComplete_reverseTimeOrientation_iff (τ_or : TimeOrientation g)
    (S : Set X) :
    IsFutureCausallyComplete (reverseTimeOrientation τ_or) S ↔ IsPastCausallyComplete τ_or S := by
  have hrev_past :
      ∀ p : X, lipCausalPast (reverseTimeOrientation τ_or) p = lipCausalFuture τ_or p :=
    fun p ↦ by
      ext x
      simp only [mem_lipCausalPast_iff, mem_lipCausalFuture_iff,
        lipCausalLe_reverseTimeOrientation_iff]
  simp only [isFutureCausallyComplete_iff, isPastCausallyComplete_iff, isAcausalHypersurface_iff,
    isAcausal_reverseTimeOrientation_iff, edgeSet_reverseTimeOrientation,
    lipCausalFutureSet_reverseTimeOrientation, hrev_past]

theorem isPastCausallyComplete_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCausallyComplete (reverseTimeOrientation τ_or) S ↔ IsFutureCausallyComplete τ_or S := by
  have h := isFutureCausallyComplete_reverseTimeOrientation_iff (reverseTimeOrientation τ_or) S
  rw [reverseTimeOrientation_reverseTimeOrientation] at h
  exact h.symm

/-- Every sequence inside `J⁻(p) ∩ S` for a future causally complete hypersurface `S` and
`p ∈ J⁺(S)` has a subsequence converging in `X` to a point of `S`. -/
theorem IsFutureCausallyComplete.exists_tendsto_of_mem_lipCausalPast [SecondCountableTopology X]
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsFutureCausallyComplete τ_or S) {p : X}
    (hp : p ∈ lipCausalFutureSet τ_or S) {r : ℕ → X} (hrS : ∀ k, r k ∈ S)
    (hr_past : ∀ k, LipCausalLe τ_or (r k) p) :
    ∃ r₀ ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ r (φ k)) atTop (𝓝 r₀) := by
  let K : Set S := closure ((Subtype.val : S → X) ⁻¹' lipCausalPast τ_or p)
  have hK : IsCompact K := hS.isCompact_closure hp
  let r' : ℕ → S := fun k ↦ ⟨r k, hrS k⟩
  have hr'_mem : ∀ k, r' k ∈ K :=
    fun k ↦ subset_closure ((mem_lipCausalPast_iff τ_or p (r k)).mpr (hr_past k))
  obtain ⟨r₀', _, φ, hφ, hr'_tend⟩ := hK.isSeqCompact hr'_mem
  exact ⟨r₀'.1, r₀'.2, φ, hφ, (continuous_subtype_val.tendsto r₀').comp hr'_tend⟩

/-- Every compact acausal hypersurface is future causally complete. -/
theorem isFutureCausallyComplete_of_isCompact {τ_or : TimeOrientation g} {S : Set X}
    (hS_ac : IsAcausalHypersurface τ_or S) (hS_comp : IsCompact S) :
    IsFutureCausallyComplete τ_or S := by
  refine ⟨hS_ac, fun p _ ↦ ?_⟩
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  exact isClosed_closure.isCompact

/-- Every compact acausal hypersurface is past causally complete. -/
theorem isPastCausallyComplete_of_isCompact {τ_or : TimeOrientation g} {S : Set X}
    (hS_ac : IsAcausalHypersurface τ_or S) (hS_comp : IsCompact S) :
    IsPastCausallyComplete τ_or S :=
  (isFutureCausallyComplete_reverseTimeOrientation_iff τ_or S).mp <|
    isFutureCausallyComplete_of_isCompact
      ((isAcausalHypersurface_iff (reverseTimeOrientation τ_or) S).mpr
        ⟨(isAcausal_reverseTimeOrientation_iff τ_or S).mpr hS_ac.isAcausal, by
          rw [edgeSet_reverseTimeOrientation]; exact hS_ac.disjoint_edgeSet⟩)
      hS_comp

end CausalCompleteness

/-! ### Piecewise-Smooth Causal Curves and Null Distance -/

section PiecewiseSmoothNullDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- Time-orientation reversal along a piecewise-smooth future-pointing causal curve yields a
piecewise-smooth future-pointing causal curve for `reverseTimeOrientation τ_or`. -/
theorem isFutureCausalCurveOn_reverse_reverseTimeOrientation {τ_or : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsFutureCausalCurveOn τ_or γ a b) (c : ℝ) :
    IsFutureCausalCurveOn (reverseTimeOrientation τ_or) (fun t ↦ γ (c - t)) (c - b) (c - a) :=
  h.induction_on
    (P := fun u v ↦
      IsFutureCausalCurveOn (reverseTimeOrientation τ_or) (fun t ↦ γ (c - t)) (c - v) (c - u))
    (fun u v huv hsm hvel ↦ by
      have huv' : c - v < c - u := sub_lt_sub_left huv c
      have hmaps : MapsTo (fun t : ℝ ↦ c - t) (Icc (c - v) (c - u)) (Icc u v) := fun t ht ↦
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine .of_contMDiffOn huv'
        (hsm.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmaps) fun t ht ↦ ?_
      have hvc := curveVelocityWithin_comp (I := I) (γ := γ) (φ := fun t : ℝ ↦ c - t)
        (s := Icc u v) (u := Icc (c - v) (c - u)) (t := t) (c := (-1 : ℝ))
        ((hasDerivAt_id t).const_sub c).hasDerivWithinAt hmaps
        (hsm.mdifferentiableOn (by simp) _ (hmaps ht)) (uniqueDiffOn_Icc huv' t ht)
      rw [neg_one_smul] at hvc
      change IsFutureCausalVector (reverseTimeOrientation τ_or) (γ (c - t))
        (curveVelocityWithin I (γ ∘ fun t : ℝ ↦ c - t) (Icc (c - v) (c - u)) t)
      rw [hvc, isFutureCausalVector_reverseTimeOrientation_iff, neg_neg]
      exact hvel (c - t) (hmaps ht))
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₂.trans ih₁)

/-- A curve `η : ℝ → X` is **piecewise-smooth past-pointing causal on `[a, b]`** if it is
piecewise-smooth future-pointing causal with respect to `reverseTimeOrientation τ_or`. -/
@[nolint defsWithUnderscore]
def IsPastCausalCurveOn (τ_or : TimeOrientation g) (η : ℝ → X) (a b : ℝ) : Prop :=
  IsFutureCausalCurveOn (reverseTimeOrientation τ_or) η a b

theorem isPastCausalCurveOn_def (τ_or : TimeOrientation g) (η : ℝ → X) (a b : ℝ) :
    IsPastCausalCurveOn τ_or η a b ↔
      IsFutureCausalCurveOn (reverseTimeOrientation τ_or) η a b := Iff.rfl

theorem isPastCausalCurveOn_iff (τ_or : TimeOrientation g) (η : ℝ → X) (a b : ℝ) :
    IsPastCausalCurveOn τ_or η a b ↔
      IsFutureCausalCurveOn (reverseTimeOrientation τ_or) η a b := Iff.rfl

theorem IsPastCausalCurveOn.isLipPastCausalCurveOn {τ_or : TimeOrientation g}
    {η : ℝ → X} {a b : ℝ} (h : IsPastCausalCurveOn τ_or η a b) :
    IsLipPastCausalCurveOn τ_or η a b :=
  (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or η a b).mpr h.isLipFutureCausalCurveOn

/-- A curve `β : ℝ → X` is **piecewise-smooth piecewise causal on `[a, b]`** (`main.tex:318`) if
there exists a finite strict partition `a = s₀ < s₁ < ... < s_{k+1} = b` such that on each
subinterval `[sᵢ, sᵢ₊₁]`, `β` is smooth and either everywhere future-pointing causal or everywhere
past-pointing causal. -/
@[nolint defsWithUnderscore]
def IsPiecewiseCausalCurveOn (τ_or : TimeOrientation g) (β : ℝ → X) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
    p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      ∀ i : Fin (k + 1),
        ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β (Icc (p i.castSucc) (p i.succ)) ∧
          ((∀ t ∈ Icc (p i.castSucc) (p i.succ),
              IsFutureCausalVector τ_or (β t)
                (curveVelocityWithin I β (Icc (p i.castSucc) (p i.succ)) t)) ∨
            (∀ t ∈ Icc (p i.castSucc) (p i.succ),
              IsFutureCausalVector (reverseTimeOrientation τ_or) (β t)
                (curveVelocityWithin I β (Icc (p i.castSucc) (p i.succ)) t)))

theorem isPiecewiseCausalCurveOn_def (τ_or : TimeOrientation g) (β : ℝ → X) (a b : ℝ) :
    IsPiecewiseCausalCurveOn τ_or β a b ↔
      ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
        p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
          ∀ i : Fin (k + 1),
            ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β (Icc (p i.castSucc) (p i.succ)) ∧
              ((∀ t ∈ Icc (p i.castSucc) (p i.succ),
                  IsFutureCausalVector τ_or (β t)
                    (curveVelocityWithin I β (Icc (p i.castSucc) (p i.succ)) t)) ∨
                (∀ t ∈ Icc (p i.castSucc) (p i.succ),
                  IsFutureCausalVector (reverseTimeOrientation τ_or) (β t)
                    (curveVelocityWithin I β (Icc (p i.castSucc) (p i.succ)) t))) := Iff.rfl

theorem isPiecewiseCausalCurveOn_iff (τ_or : TimeOrientation g) (β : ℝ → X) (a b : ℝ) :
    IsPiecewiseCausalCurveOn τ_or β a b ↔
      ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
        p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
          ∀ i : Fin (k + 1),
            ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β (Icc (p i.castSucc) (p i.succ)) ∧
              ((∀ t ∈ Icc (p i.castSucc) (p i.succ),
                  IsFutureCausalVector τ_or (β t)
                    (curveVelocityWithin I β (Icc (p i.castSucc) (p i.succ)) t)) ∨
                (∀ t ∈ Icc (p i.castSucc) (p i.succ),
                  IsFutureCausalVector (reverseTimeOrientation τ_or) (β t)
                    (curveVelocityWithin I β (Icc (p i.castSucc) (p i.succ)) t))) := Iff.rfl

theorem IsPiecewiseCausalCurveOn.of_smooth_future {τ_or : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (hab : a < b) (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β (Icc a b))
    (hvel : ∀ t ∈ Icc a b, IsFutureCausalVector τ_or (β t) (curveVelocityWithin I β (Icc a b) t)) :
    IsPiecewiseCausalCurveOn τ_or β a b :=
  ⟨0, ![a, b], rfl, rfl, Fin.forall_fin_one.2 hab, Fin.forall_fin_one.2 ⟨hsm, Or.inl hvel⟩⟩

theorem IsPiecewiseCausalCurveOn.of_smooth_past {τ_or : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (hab : a < b) (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β (Icc a b))
    (hvel : ∀ t ∈ Icc a b,
      IsFutureCausalVector (reverseTimeOrientation τ_or) (β t)
        (curveVelocityWithin I β (Icc a b) t)) :
    IsPiecewiseCausalCurveOn τ_or β a b :=
  ⟨0, ![a, b], rfl, rfl, Fin.forall_fin_one.2 hab, Fin.forall_fin_one.2 ⟨hsm, Or.inr hvel⟩⟩

@[elab_as_elim]
theorem IsPiecewiseCausalCurveOn.induction_on {τ_or : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    {P : ℝ → ℝ → Prop} (h : IsPiecewiseCausalCurveOn τ_or β a b)
    (single : ∀ u v, u < v → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β (Icc u v) →
      ((∀ t ∈ Icc u v, IsFutureCausalVector τ_or (β t) (curveVelocityWithin I β (Icc u v) t)) ∨
        (∀ t ∈ Icc u v,
          IsFutureCausalVector (reverseTimeOrientation τ_or) (β t)
            (curveVelocityWithin I β (Icc u v) t))) →
      P u v)
    (join : ∀ u v w, u < v → v < w → P u v → P v w → P u w) : P a b := by
  obtain ⟨k, p, rfl, rfl, hp, hpc⟩ := h
  induction k with
  | zero => exact single _ _ (hp 0) (hpc 0).1 (hpc 0).2
  | succ k ih =>
    rw [← Fin.succ_last]
    refine join _ (p (Fin.last (k + 1)).castSucc) _
      (Fin.strictMono_iff_lt_succ.mpr hp (Fin.castSucc_pos Fin.last_pos'))
      (hp (Fin.last (k + 1))) ?_
      (single _ _ (hp (Fin.last (k + 1))) (hpc (Fin.last (k + 1))).1 (hpc (Fin.last (k + 1))).2)
    exact ih (fun i ↦ p i.castSucc)
      (fun i ↦ by have h' := hp i.castSucc; rwa [Fin.succ_castSucc] at h')
      (fun i ↦ by have h' := hpc i.castSucc; rwa [Fin.succ_castSucc] at h')

private theorem IsPiecewiseCausalCurveOn.trans_smooth {τ_or : TimeOrientation g} {β : ℝ → X}
    {a b c : ℝ} (h : IsPiecewiseCausalCurveOn τ_or β a b) (hbc : b < c)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β (Icc b c))
    (hvel : (∀ t ∈ Icc b c, IsFutureCausalVector τ_or (β t)
        (curveVelocityWithin I β (Icc b c) t)) ∨
      (∀ t ∈ Icc b c, IsFutureCausalVector (reverseTimeOrientation τ_or) (β t)
        (curveVelocityWithin I β (Icc b c) t))) :
    IsPiecewiseCausalCurveOn τ_or β a c := by
  obtain ⟨k, p, hpa, hpb, hp, hpc⟩ := h
  refine ⟨k + 1, Fin.snoc p c, ?_, Fin.snoc_last _ _, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hpa
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb] using hbc
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb] using ⟨hsm, hvel⟩
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hpc j

theorem IsPiecewiseCausalCurveOn.trans {τ_or : TimeOrientation g} {β : ℝ → X} {a b c : ℝ}
    (h : IsPiecewiseCausalCurveOn τ_or β a b) (h' : IsPiecewiseCausalCurveOn τ_or β b c) :
    IsPiecewiseCausalCurveOn τ_or β a c :=
  h'.induction_on
    (P := fun u v ↦ IsPiecewiseCausalCurveOn τ_or β a u → IsPiecewiseCausalCurveOn τ_or β a v)
    (fun _ _ huv hsm hvel h ↦ h.trans_smooth huv hsm hvel)
    (fun _ _ _ _ _ ih₁ ih₂ h ↦ ih₂ (ih₁ h)) h

theorem IsPiecewiseCausalCurveOn.of_future {τ_or : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsFutureCausalCurveOn τ_or γ a b) : IsPiecewiseCausalCurveOn τ_or γ a b :=
  h.induction_on (P := IsPiecewiseCausalCurveOn τ_or γ)
    (fun _ _ huv hsm hvel ↦ .of_smooth_future huv hsm hvel)
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

theorem IsPiecewiseCausalCurveOn.of_past {τ_or : TimeOrientation g} {η : ℝ → X} {a b : ℝ}
    (h : IsPastCausalCurveOn τ_or η a b) : IsPiecewiseCausalCurveOn τ_or η a b :=
  h.induction_on (P := IsPiecewiseCausalCurveOn τ_or η)
    (fun _ _ huv hsm hvel ↦ .of_smooth_past huv hsm hvel)
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

theorem IsPiecewiseCausalCurveOn.of_futureTimelike {τ_or : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsFutureTimelikeCurveOn τ_or γ a b) : IsPiecewiseCausalCurveOn τ_or γ a b :=
  .of_future h.isFutureCausalCurveOn

theorem IsPiecewiseCausalCurveOn.lt {τ_or : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (h : IsPiecewiseCausalCurveOn τ_or β a b) : a < b :=
  h.induction_on (P := fun u v ↦ u < v)
    (fun _ _ huv _ _ ↦ huv)
    fun _ _ _ _ _ huv hvw ↦ huv.trans hvw

/-- Every piecewise-smooth piecewise causal curve is locally Lipschitz piecewise causal. -/
theorem IsPiecewiseCausalCurveOn.isLipPiecewiseCausalCurveOn {τ_or : TimeOrientation g}
    {β : ℝ → X} {a b : ℝ} (h : IsPiecewiseCausalCurveOn τ_or β a b) :
    IsLipPiecewiseCausalCurveOn τ_or β a b :=
  h.induction_on (P := IsLipPiecewiseCausalCurveOn τ_or β)
    (fun u v huv hsm hvel ↦ hvel.elim
      (fun hf ↦ .of_future <|
        (IsFutureCausalCurveOn.of_contMDiffOn huv hsm hf).isLipFutureCausalCurveOn)
      (fun hp ↦ .of_past <|
        (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or β u v).mpr
          (IsFutureCausalCurveOn.of_contMDiffOn huv hsm hp).isLipFutureCausalCurveOn))
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

theorem IsPiecewiseCausalCurveOn.continuousOn {τ_or : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (h : IsPiecewiseCausalCurveOn τ_or β a b) : ContinuousOn β (Icc a b) :=
  h.isLipPiecewiseCausalCurveOn.continuousOn

theorem IsPiecewiseCausalCurveOn.congr {τ_or : TimeOrientation g} {β δ : ℝ → X} {a b : ℝ}
    (h : IsPiecewiseCausalCurveOn τ_or β a b) (he : EqOn δ β (Icc a b)) :
    IsPiecewiseCausalCurveOn τ_or δ a b :=
  h.induction_on (P := fun u v ↦ EqOn δ β (Icc u v) → IsPiecewiseCausalCurveOn τ_or δ u v)
    (fun _ _ huv hsm hvel he' ↦ hvel.elim
      (fun hf ↦ .of_future ((IsFutureCausalCurveOn.of_contMDiffOn huv hsm hf).congr he'))
      (fun hp ↦ .of_past ((IsFutureCausalCurveOn.of_contMDiffOn huv hsm hp).congr he')))
    (fun _ _ _ huv hvw ih₁ ih₂ he' ↦
      (ih₁ (he'.mono (Icc_subset_Icc le_rfl hvw.le))).trans
        (ih₂ (he'.mono (Icc_subset_Icc huv.le le_rfl)))) he

theorem IsPiecewiseCausalCurveOn.comp_add_const {τ_or : TimeOrientation g} {β : ℝ → X} {a b c : ℝ}
    (h : IsPiecewiseCausalCurveOn τ_or β a b) :
    IsPiecewiseCausalCurveOn τ_or (fun t ↦ β (t + c)) (a - c) (b - c) :=
  h.induction_on (P := fun u v ↦ IsPiecewiseCausalCurveOn τ_or (fun t ↦ β (t + c)) (u - c) (v - c))
    (fun _ _ huv hsm hvel ↦ hvel.elim
      (fun hf ↦ .of_future ((IsFutureCausalCurveOn.of_contMDiffOn huv hsm hf).comp_add_const))
      (fun hp ↦ .of_past ((IsFutureCausalCurveOn.of_contMDiffOn huv hsm hp).comp_add_const)))
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

theorem IsPiecewiseCausalCurveOn.comp_sub_left {τ_or : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (h : IsPiecewiseCausalCurveOn τ_or β a b) (c : ℝ) :
    IsPiecewiseCausalCurveOn τ_or (fun t ↦ β (c - t)) (c - b) (c - a) :=
  h.induction_on (P := fun u v ↦ IsPiecewiseCausalCurveOn τ_or (fun t ↦ β (c - t)) (c - v) (c - u))
    (fun u v huv hsm hvel ↦ hvel.elim
      (fun hf ↦ .of_past <|
        isFutureCausalCurveOn_reverse_reverseTimeOrientation
          (IsFutureCausalCurveOn.of_contMDiffOn huv hsm hf) c)
      (fun hp ↦ .of_future <| by
        have h' := isFutureCausalCurveOn_reverse_reverseTimeOrientation
          (IsFutureCausalCurveOn.of_contMDiffOn huv hsm hp) c
        rwa [reverseTimeOrientation_reverseTimeOrientation] at h'))
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₂.trans ih₁)

/-- Time reversal `t ↦ β (a + b - t)` preserves piecewise-smooth piecewise causal curves. -/
theorem IsPiecewiseCausalCurveOn.reverse {τ_or : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (h : IsPiecewiseCausalCurveOn τ_or β a b) :
    IsPiecewiseCausalCurveOn τ_or (fun t ↦ β (a + b - t)) a b := by
  have h' := h.comp_sub_left (a + b)
  rwa [add_sub_cancel_right, add_sub_cancel_left] at h'

/-- Concatenating two piecewise-smooth piecewise causal curves meeting at a common endpoint produces
a piecewise-smooth piecewise causal curve between their outer endpoints with additive extended null
length. -/
theorem IsPiecewiseCausalCurveOn.exists_concat {τ_or : TimeOrientation g} (τ : X → ℝ)
    {β₁ β₂ : ℝ → X} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsPiecewiseCausalCurveOn τ_or β₁ a₁ b₁)
    (h₂ : IsPiecewiseCausalCurveOn τ_or β₂ a₂ b₂) (hjoin : β₁ b₁ = β₂ a₂) :
    ∃ (β : ℝ → X) (a b : ℝ),
      IsPiecewiseCausalCurveOn τ_or β a b ∧ β a = β₁ a₁ ∧ β b = β₂ b₂ ∧
        nullELength τ β a b = nullELength τ β₁ a₁ b₁ + nullELength τ β₂ a₂ b₂ := by
  classical
  set c : ℝ := a₂ - b₁
  set β₂' : ℝ → X := fun t ↦ β₂ (t + c)
  have h₂' : IsPiecewiseCausalCurveOn τ_or β₂' b₁ (b₂ - c) := by
    simpa only [c, sub_sub_cancel] using h₂.comp_add_const (c := c)
  set β : ℝ → X := fun t ↦ if t ≤ b₁ then β₁ t else β₂' t
  have hβ₁ : EqOn β β₁ (Icc a₁ b₁) := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have hβ₂ : EqOn β β₂' (Icc b₁ (b₂ - c)) := fun _ ht ↦ ht.1.eq_or_lt.elim
    (fun h ↦ by subst h; simp only [β, le_rfl, ↓reduceIte, β₂', c, add_sub_cancel]; exact hjoin)
    (fun h ↦ ite_eq_right_iff.mpr fun hn ↦ (not_le.mpr h hn).elim)
  have hlt1 : a₁ ≤ b₁ := h₁.lt.le
  have hlt2 : b₁ ≤ b₂ - c := by dsimp [c]; linarith [h₂.lt]
  refine ⟨β, a₁, b₂ - c, (h₁.congr hβ₁).trans (h₂'.congr hβ₂), hβ₁ (left_mem_Icc.mpr hlt1),
    by simpa only [β₂', c, sub_add_cancel] using hβ₂ (right_mem_Icc.mpr hlt2), ?_⟩
  rw [← nullELength_add_of_mem_Icc τ β hlt1 hlt2, nullELength_congr hβ₁, nullELength_congr hβ₂]
  congr 1
  simpa only [c, sub_sub_cancel] using nullELength_comp_add_const τ β₂ a₂ b₂ c

/-- Along any piecewise-smooth piecewise causal curve `β` with break points `p`, `nullLength τ β`
equals `∑ i, |τ (β (p i.succ)) - τ (β (p i.castSucc))|` (`main.tex:320`). -/
theorem piecewiseNullLength_eq_sum {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) {β : ℝ → X} {a b : ℝ} {k : ℕ} (p : Fin (k + 2) → ℝ)
    (hpa : p 0 = a) (hpb : p (Fin.last (k + 1)) = b)
    (hp : ∀ i : Fin (k + 1), p i.castSucc < p i.succ)
    (hpc : ∀ i : Fin (k + 1),
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β (Icc (p i.castSucc) (p i.succ)) ∧
        ((∀ t ∈ Icc (p i.castSucc) (p i.succ),
            IsFutureCausalVector τ_or (β t)
              (curveVelocityWithin I β (Icc (p i.castSucc) (p i.succ)) t)) ∨
          (∀ t ∈ Icc (p i.castSucc) (p i.succ),
            IsFutureCausalVector (reverseTimeOrientation τ_or) (β t)
              (curveVelocityWithin I β (Icc (p i.castSucc) (p i.succ)) t)))) :
    nullLength τ β a b = ∑ i : Fin (k + 1), |τ (β (p i.succ)) - τ (β (p i.castSucc))| := by
  have hpiece : ∀ i : Fin (k + 1),
      nullELength τ β (p i.castSucc) (p i.succ) =
        ENNReal.ofReal |τ (β (p i.succ)) - τ (β (p i.castSucc))| := fun i ↦ by
    rcases (hpc i).2 with hf | hp'
    · exact nullELength_eq_ofReal_abs_sub_of_isLipFutureCausalCurveOn hτ
        (IsFutureCausalCurveOn.of_contMDiffOn (hp i) (hpc i).1 hf).isLipFutureCausalCurveOn
    · exact nullELength_eq_ofReal_abs_sub_of_isLipPastCausalCurveOn hτ <|
        (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or β (p i.castSucc) (p i.succ)).mpr
          (IsFutureCausalCurveOn.of_contMDiffOn (hp i) (hpc i).1 hp').isLipFutureCausalCurveOn
  rw [nullLength_def, nullELength_eq_sum_of_partition τ β k p hpa hpb fun i ↦ (hp i).le]
  simp_rw [hpiece]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)]

/-- The **piecewise-smooth extended null distance** between `x` and `y` (`main.tex:324`): `0` if
`x = y`, and otherwise the infimum of `nullELength τ β a b` over all piecewise-smooth piecewise
causal curves joining `x` to `y`. -/
@[expose, nolint defsWithUnderscore] def piecewiseNullEDist
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (x = y) (Classical.propDecidable _) 0
    (⨅ (β : ℝ → X) (a : ℝ) (b : ℝ) (_ : IsPiecewiseCausalCurveOn τ_or β a b)
      (_ : β a = x) (_ : β b = y), nullELength τ β a b)

/-- The **piecewise-smooth null distance** (`main.tex:324`). -/
@[expose, nolint defsWithUnderscore] def piecewiseNullDist
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) : ℝ :=
  (piecewiseNullEDist τ_or τ x y).toReal

theorem piecewiseNullEDist_def (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) :
    piecewiseNullEDist τ_or τ x y =
      @ite ℝ≥0∞ (x = y) (Classical.propDecidable _) 0
        (⨅ (β : ℝ → X) (a : ℝ) (b : ℝ) (_ : IsPiecewiseCausalCurveOn τ_or β a b)
          (_ : β a = x) (_ : β b = y), nullELength τ β a b) := rfl

theorem piecewiseNullDist_def (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) :
    piecewiseNullDist τ_or τ x y = (piecewiseNullEDist τ_or τ x y).toReal := rfl

theorem piecewiseNullEDist_eq_iInf_of_ne (τ_or : TimeOrientation g) (τ : X → ℝ) {x y : X}
    (hxy : x ≠ y) :
    piecewiseNullEDist τ_or τ x y =
      ⨅ (β : ℝ → X) (a : ℝ) (b : ℝ) (_ : IsPiecewiseCausalCurveOn τ_or β a b)
        (_ : β a = x) (_ : β b = y), nullELength τ β a b := by
  classical
  rw [piecewiseNullEDist_def]; exact ite_eq_right_iff.mpr fun h ↦ (hxy h).elim

@[simp]
theorem piecewiseNullEDist_self (τ_or : TimeOrientation g) (τ : X → ℝ) (x : X) :
    piecewiseNullEDist τ_or τ x x = 0 := by
  classical
  rw [piecewiseNullEDist_def]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

@[simp]
theorem piecewiseNullDist_self (τ_or : TimeOrientation g) (τ : X → ℝ) (x : X) :
    piecewiseNullDist τ_or τ x x = 0 := by
  rw [piecewiseNullDist_def, piecewiseNullEDist_self, ENNReal.toReal_zero]

theorem piecewiseNullEDist_le_nullELength {τ_or : TimeOrientation g} {τ : X → ℝ}
    {β : ℝ → X} {a b : ℝ} {x y : X} (hβ : IsPiecewiseCausalCurveOn τ_or β a b)
    (ha : β a = x) (hb : β b = y) :
    piecewiseNullEDist τ_or τ x y ≤ nullELength τ β a b := by
  by_cases hxy : x = y
  · subst hxy; simp only [piecewiseNullEDist_self, zero_le]
  · rw [piecewiseNullEDist_eq_iInf_of_ne τ_or τ hxy]
    exact iInf_le_of_le β (iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le hβ
      (iInf_le_of_le ha (iInf_le_of_le hb le_rfl)))))

theorem piecewiseNullDist_le_nullLength {τ_or : TimeOrientation g} {τ : X → ℝ}
    {β : ℝ → X} {a b : ℝ} {x y : X} (hβ : IsPiecewiseCausalCurveOn τ_or β a b)
    (ha : β a = x) (hb : β b = y) (hne : nullELength τ β a b ≠ ⊤) :
    piecewiseNullDist τ_or τ x y ≤ nullLength τ β a b :=
  ENNReal.toReal_mono hne (piecewiseNullEDist_le_nullELength hβ ha hb)

theorem nullEDist_le_piecewiseNullEDist (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) :
    nullEDist τ_or τ x y ≤ piecewiseNullEDist τ_or τ x y := by
  by_cases hxy : x = y
  · subst hxy; simp only [nullEDist_self, piecewiseNullEDist_self, le_rfl]
  · rw [piecewiseNullEDist_eq_iInf_of_ne τ_or τ hxy]
    exact le_iInf fun β ↦ le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hβ ↦
      le_iInf fun ha ↦ le_iInf fun hb ↦
        nullEDist_le_nullELength hβ.isLipPiecewiseCausalCurveOn ha hb

theorem piecewiseNullEDist_comm (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) :
    piecewiseNullEDist τ_or τ x y = piecewiseNullEDist τ_or τ y x := by
  have hle : ∀ u v : X,
      piecewiseNullEDist τ_or τ u v ≤ piecewiseNullEDist τ_or τ v u := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · rw [piecewiseNullEDist_eq_iInf_of_ne τ_or τ (Ne.symm huv)]
      refine le_iInf fun β ↦ le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hβ ↦
        le_iInf fun ha ↦ le_iInf fun hb ↦ ?_
      simpa only [nullELength_reverse] using
        piecewiseNullEDist_le_nullELength hβ.reverse
          (by simpa only [add_sub_cancel_left] using hb)
          (by simpa only [add_sub_cancel_right] using ha)
  exact le_antisymm (hle x y) (hle y x)

theorem piecewiseNullDist_comm (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) :
    piecewiseNullDist τ_or τ x y = piecewiseNullDist τ_or τ y x := by
  rw [piecewiseNullDist_def, piecewiseNullDist_def, piecewiseNullEDist_comm]

end PiecewiseSmoothNullDistance

end Papers.arxiv_2306_17128

end
