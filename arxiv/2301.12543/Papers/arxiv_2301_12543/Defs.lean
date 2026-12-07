module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v3, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Covariant Lyapunov Vectors and Covariant Lyapunov Fields

Foundational definitions, linearized-flow invariance, linear independence of distinct exponents,
nondegeneracy, Riemannian metric-independence, and unit-norm normalization for Sections 2–3 of
Massimo Marino and Doriano Brogioli, `arXiv:2301.12543v3`
(`lyapunov.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_12543.IsFlowInvariant`: invariance of `D ⊆ X` under `TauCeti.flowOf F`.
* `Papers.arxiv_2301_12543.IsCovariantLyapunovVector`: covariant Lyapunov vector at `x₀` with
  two-sided Lyapunov exponent `lam`.
* `Papers.arxiv_2301_12543.linearIndependent_of_isCovariantLyapunovVector`: linear independence
  of covariant Lyapunov vectors with pairwise distinct Lyapunov exponents.
* `Papers.arxiv_2301_12543.isCovariantLyapunovVector_withMetric_iff`,
  `Papers.arxiv_2301_12543.isCovariantLyapunovVector_withMetric_iff_of_compactSpace`: invariance
  under bi-Lipschitz and compact-manifold Riemannian metric changes.
* `Papers.arxiv_2301_12543.IsNondegenerateLyapunovExponentOn`,
  `Papers.arxiv_2301_12543.nondegenerateCLVSubmodule`,
  `Papers.arxiv_2301_12543.finrank_nondegenerateCLVSubmodule`: rank-one Oseledets line bundle
  characterization of nondegenerate Lyapunov exponents.
* `Papers.arxiv_2301_12543.IsCovariantLyapunovField`,
  `Papers.arxiv_2301_12543.normalizeVectorField`,
  `Papers.arxiv_2301_12543.IsCovariantLyapunovField.normalizeVectorField`: continuous covariant
  Lyapunov fields and unit-norm gauge normalization.

## Source correspondence

* Section 2 (Def. 2.1, `lyapunov.tex` lines 297–339 of `arXiv:2301.12543v3`):
  `IsFlowInvariant`, `IsCovariantLyapunovVector`, `IsCovariantLyapunovVector.mfderiv_flowOf`,
  `linearIndependent_of_isCovariantLyapunovVector`, `isCovariantLyapunovVector_withMetric_iff`,
  `isCovariantLyapunovVector_withMetric_iff_of_compactSpace`, `IsNondegenerateLyapunovExponentOn`,
  `nondegenerateCLVSubmodule`, `finrank_nondegenerateCLVSubmodule`.
* Section 3 (Def. 3.1, `lyapunov.tex` lines 455–465 of `arXiv:2301.12543v3`):
  `IsCovariantLyapunovField`, `normalizeVectorField`,
  `IsCovariantLyapunovField.normalizeVectorField`, `contDiff_norm_flowOf_of_contMDiffOn`.

## Formalization notes

* `IsCovariantLyapunovField` requires `ContDiff ℝ 1` flow-trajectory norm regularity
  (`fun t ↦ ‖v (TauCeti.flowOf F t x)‖`) rather than bare differentiability (`lyapunov.tex`,
  line 460), as `IntervalIntegrable` and FTC in Lemma 4.2 fail under bare differentiability (see
  `Papers.arxiv_2301_12543.TrajectoryNormCounterexample`). Ambient manifolds, Riemannian metrics,
  and generating vector fields `F` are taken smooth (`C^∞`).
-/

public section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Flow-invariant sets and linearized flow identities -/

section FlowInvariance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A subset `D ⊆ X` is invariant under `F` if `TauCeti.flowOf F t x ∈ D` for all `x ∈ D` and
`t : ℝ`. -/
def IsFlowInvariant (F : (x : X) → TangentSpace I x) (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ t : ℝ, TauCeti.flowOf F t x ∈ D
theorem isFlowInvariant_def (F : (x : X) → TangentSpace I x) (D : Set X) :
    IsFlowInvariant F D = (∀ x ∈ D, ∀ t : ℝ, TauCeti.flowOf F t x ∈ D) := by rfl
@[simp, grind =] theorem isFlowInvariant_iff {F : (x : X) → TangentSpace I x} {D : Set X} :
    IsFlowInvariant F D ↔ ∀ x ∈ D, ∀ t : ℝ, TauCeti.flowOf F t x ∈ D := by rfl
theorem isFlowInvariant_empty (F : (x : X) → TangentSpace I x) :
    IsFlowInvariant F (∅ : Set X) := by intro _ hx _; exact hx.elim
theorem isFlowInvariant_univ (F : (x : X) → TangentSpace I x) :
    IsFlowInvariant F (univ : Set X) := by intro _ _ _; exact mem_univ _
theorem IsFlowInvariant.inter {F : (x : X) → TangentSpace I x} {D₁ D₂ : Set X}
    (h₁ : IsFlowInvariant F D₁) (h₂ : IsFlowInvariant F D₂) : IsFlowInvariant F (D₁ ∩ D₂) := by
  intro x hx t; exact ⟨h₁ x hx.1 t, h₂ x hx.2 t⟩
theorem IsFlowInvariant.union {F : (x : X) → TangentSpace I x} {D₁ D₂ : Set X}
    (h₁ : IsFlowInvariant F D₁) (h₂ : IsFlowInvariant F D₂) : IsFlowInvariant F (D₁ ∪ D₂) := by
  intro x hx t; exact hx.elim (fun h ↦ Or.inl (h₁ x h t)) (fun h ↦ Or.inr (h₂ x h t))
private lemma mfderiv_flowOf_zero_eq (F : (x : X) → TangentSpace I x) (x : X) :
    mfderiv I I (TauCeti.flowOf F 0) x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [show TauCeti.flowOf F 0 = id from funext (TauCeti.flowOf_zero F), mfderiv_id]
section CompleteFlow
variable [IsManifold I 1 X] [T2Space X] [BoundarylessManifold I X]
  {F : (x : X) → TangentSpace I x}
theorem flowOf_add_apply (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    (s t : ℝ) (x : X) :
    TauCeti.flowOf F (s + t) x = TauCeti.flowOf F t (TauCeti.flowOf F s x) :=
  (TauCeti.flowOf_add hF (hcomp.mem_flowDomain s x)
    (hcomp.mem_flowDomain t (TauCeti.flowOf F s x))).2.symm
theorem IsFlowInvariant.compl (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} (hD : IsFlowInvariant F D) : IsFlowInvariant F Dᶜ := by
  intro x hx t hmem; apply hx; have hb := hD (TauCeti.flowOf F t x) hmem (-t)
  rwa [TauCeti.flowOf_neg_flowOf hF (hcomp.mem_flowDomain t x)] at hb
theorem IsFlowInvariant.sdiff (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D₁ D₂ : Set X} (h₁ : IsFlowInvariant F D₁) (h₂ : IsFlowInvariant F D₂) :
    IsFlowInvariant F (D₁ \ D₂) := by rw [sdiff_eq]; exact h₁.inter (h₂.compl hF hcomp)
theorem IsFlowInvariant.mem_flowOf_iff (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) {D : Set X} (hD : IsFlowInvariant F D)
    (x : X) (t : ℝ) : TauCeti.flowOf F t x ∈ D ↔ x ∈ D :=
  ⟨fun h ↦ by
    have hb := hD (TauCeti.flowOf F t x) h (-t)
    rwa [TauCeti.flowOf_neg_flowOf hF (hcomp.mem_flowDomain t x)] at hb, fun h ↦ hD x h t⟩

section CompleteModel
variable [CompleteSpace E]

theorem contMDiff_flowOf (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    (t : ℝ) : ContMDiff I I 1 (TauCeti.flowOf F t) := fun x ↦
  TauCeti.contMDiffAt_flowOf_comp le_rfl hF contMDiffAt_const contMDiffAt_id
    (hcomp.mem_flowDomain t x)
theorem mdifferentiable_flowOf (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    (t : ℝ) : MDifferentiable I I (TauCeti.flowOf F t) := fun x ↦
  ((contMDiff_flowOf hF hcomp t) x).mdifferentiableAt one_ne_zero
theorem mfderiv_flowOf_add (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    (s t : ℝ) (x : X) : mfderiv I I (TauCeti.flowOf F (s + t)) x =
      (mfderiv I I (TauCeti.flowOf F t) (TauCeti.flowOf F s x)).comp
        (mfderiv I I (TauCeti.flowOf F s) x) := by
  rw [show TauCeti.flowOf F (s + t) = TauCeti.flowOf F t ∘ TauCeti.flowOf F s from
    funext (flowOf_add_apply hF hcomp s t)]
  exact mfderiv_comp x (mdifferentiable_flowOf hF hcomp t _) (mdifferentiable_flowOf hF hcomp s x)
theorem mfderiv_flowOf_add_apply (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    (s t : ℝ) (x : X) (v : TangentSpace I x) : mfderiv I I (TauCeti.flowOf F (s + t)) x v =
      mfderiv I I (TauCeti.flowOf F t) (TauCeti.flowOf F s x)
        (mfderiv I I (TauCeti.flowOf F s) x v) :=
  DFunLike.congr_fun (mfderiv_flowOf_add hF hcomp s t x) v
private lemma cast_mfderiv_flowOf_add (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) (s t : ℝ) (x : X) (v : TangentSpace I x) :
    tangentSpaceCastModel I _ (mfderiv I I (TauCeti.flowOf F (s + t)) x v) =
      tangentSpaceCastModel I _ (mfderiv I I (TauCeti.flowOf F t) (TauCeti.flowOf F s x)
        (mfderiv I I (TauCeti.flowOf F s) x v)) := mfderiv_flowOf_add_apply hF hcomp s t x v
theorem mfderiv_flowOf_comp_flowOf (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) (t : ℝ) (x : X) :
    (mfderiv I I (TauCeti.flowOf F (-t)) (TauCeti.flowOf F t x)).comp
      (mfderiv I I (TauCeti.flowOf F t) x) = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [← mfderiv_flowOf_add hF hcomp t (-t) x, add_neg_cancel, mfderiv_flowOf_zero_eq]
theorem mfderiv_flowOf_neg_apply_mfderiv_flowOf (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) (t : ℝ) (x : X) (v : TangentSpace I x) :
    mfderiv I I (TauCeti.flowOf F (-t)) (TauCeti.flowOf F t x)
      (mfderiv I I (TauCeti.flowOf F t) x v) = v :=
  DFunLike.congr_fun (mfderiv_flowOf_comp_flowOf hF hcomp t x) v
private lemma cast_mfderiv_flowOf_neg_apply (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) (t : ℝ) (x : X) (v : TangentSpace I x) :
    tangentSpaceCastModel I _ (mfderiv I I (TauCeti.flowOf F (-t)) (TauCeti.flowOf F t x)
      (mfderiv I I (TauCeti.flowOf F t) x v)) = tangentSpaceCastModel I x v :=
  mfderiv_flowOf_neg_apply_mfderiv_flowOf hF hcomp t x v
theorem mfderiv_flowOf_apply_mfderiv_flowOf_neg (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) (t : ℝ) (x : X) (v : TangentSpace I x) :
    mfderiv I I (TauCeti.flowOf F t) (TauCeti.flowOf F (-t) x)
      (mfderiv I I (TauCeti.flowOf F (-t)) x v) = v := by
  have h := mfderiv_flowOf_neg_apply_mfderiv_flowOf hF hcomp (-t) x v; rwa [neg_neg] at h
theorem mfderiv_flowOf_eq_zero_iff (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) (t : ℝ) (x : X) (v : TangentSpace I x) :
    mfderiv I I (TauCeti.flowOf F t) x v = 0 ↔ v = 0 :=
  ⟨fun h ↦ by
    have hinv := mfderiv_flowOf_neg_apply_mfderiv_flowOf hF hcomp t x v
    rw [h, map_zero] at hinv; exact @Eq.symm E 0 v hinv, fun h ↦ by simp [h]⟩
end CompleteModel
end CompleteFlow
end FlowInvariance

/-! ### Covariant Lyapunov vectors, linear independence, nondegeneracy, and metric independence -/

section CovariantLyapunovVector
private lemma tendsto_log_div_of_abs_atTop {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop)
    {f : ℝ → ℝ} (hbdd : ∃ m > 0, ∃ M > 0, ∀ t : ℝ, m ≤ f t ∧ f t ≤ M) :
    Tendsto (fun t : ℝ ↦ Real.log (f t) / t) l (𝓝 0) := by
  obtain ⟨m, hm, M, _, h⟩ := hbdd
  refine squeeze_zero_norm (fun t ↦ ?_)
    ((tendsto_const_nhds (x := max |Real.log m| |Real.log M|)).div_atTop hl)
  have h1 := Real.log_le_log hm (h t).1; have h2 := Real.log_le_log (hm.trans_le (h t).1) (h t).2
  rw [Real.norm_eq_abs, abs_div]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg t)
  · linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log M|]
  · linarith [le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]
theorem tendsto_log_div_atTop_of_bdd {f : ℝ → ℝ}
    (hbdd : ∃ m > 0, ∃ M > 0, ∀ t : ℝ, m ≤ f t ∧ f t ≤ M) :
    Tendsto (fun t : ℝ ↦ Real.log (f t) / t) atTop (𝓝 0) :=
  tendsto_log_div_of_abs_atTop tendsto_abs_atTop_atTop hbdd
theorem tendsto_log_div_atBot_of_bdd {f : ℝ → ℝ}
    (hbdd : ∃ m > 0, ∃ M > 0, ∀ t : ℝ, m ≤ f t ∧ f t ≤ M) :
    Tendsto (fun t : ℝ ↦ Real.log (f t) / t) atBot (𝓝 0) :=
  tendsto_log_div_of_abs_atTop tendsto_abs_atBot_atTop hbdd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

section BaseMetric
variable [RiemannianBundle (TangentSpace I : X → Type _)]

variable (I) in
/-- A nonzero tangent vector `v : TangentSpace I x₀` is a covariant Lyapunov vector at `x₀` with
Lyapunov exponent `lam` for `F` if `(ln ‖d(φ_t)_{x₀} v‖) / t → lam` as `t → ±∞`. -/
def IsCovariantLyapunovVector (F : (x : X) → TangentSpace I x) (x₀ : X)
    (v : TangentSpace I x₀) (lam : ℝ) : Prop :=
  v ≠ 0 ∧
    Tendsto (fun t : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ v‖ / t) atTop (𝓝 lam) ∧
    Tendsto (fun t : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ v‖ / t) atBot (𝓝 lam)
variable (I) in
theorem isCovariantLyapunovVector_def (F : (x : X) → TangentSpace I x) (x₀ : X)
    (v : TangentSpace I x₀) (lam : ℝ) : IsCovariantLyapunovVector I F x₀ v lam =
      (v ≠ 0 ∧
        Tendsto (fun t : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ v‖ / t) atTop (𝓝 lam) ∧
        Tendsto (fun t : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ v‖ / t) atBot
          (𝓝 lam)) := by rfl
@[simp, grind =] theorem isCovariantLyapunovVector_iff {F : (x : X) → TangentSpace I x}
    {x₀ : X} {v : TangentSpace I x₀} {lam : ℝ} : IsCovariantLyapunovVector I F x₀ v lam ↔
      v ≠ 0 ∧
        Tendsto (fun t : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ v‖ / t) atTop (𝓝 lam) ∧
        Tendsto (fun t : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ v‖ / t) atBot
          (𝓝 lam) := by rfl

section CLVBasic
variable {F : (x : X) → TangentSpace I x} {x₀ : X} {v : TangentSpace I x₀} {lam : ℝ}
theorem IsCovariantLyapunovVector.ne_zero (hv : IsCovariantLyapunovVector I F x₀ v lam) :
    v ≠ 0 := by exact hv.1
theorem IsCovariantLyapunovVector.norm_pos (hv : IsCovariantLyapunovVector I F x₀ v lam) :
    0 < ‖v‖ := norm_pos_iff.mpr hv.ne_zero
theorem IsCovariantLyapunovVector.tendsto_atTop (hv : IsCovariantLyapunovVector I F x₀ v lam) :
    Tendsto (fun t : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ v‖ / t) atTop (𝓝 lam) :=
  hv.2.1
theorem IsCovariantLyapunovVector.tendsto_atBot (hv : IsCovariantLyapunovVector I F x₀ v lam) :
    Tendsto (fun t : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ v‖ / t) atBot (𝓝 lam) :=
  hv.2.2
theorem IsCovariantLyapunovVector.eq {lam₁ lam₂ : ℝ}
    (h₁ : IsCovariantLyapunovVector I F x₀ v lam₁)
    (h₂ : IsCovariantLyapunovVector I F x₀ v lam₂) : lam₁ = lam₂ :=
  tendsto_nhds_unique h₁.tendsto_atTop h₂.tendsto_atTop

private lemma tendsto_log_norm_smul_div_sub {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop) {c : ℝ} (hc : c ≠ 0)
    (w : ℝ → X) (u : (t : ℝ) → TangentSpace I (w t)) :
    Tendsto (fun t : ℝ ↦ Real.log ‖c • u t‖ / t - Real.log ‖u t‖ / t) l (𝓝 0) := by
  refine squeeze_zero_norm (fun t ↦ ?_)
    ((tendsto_const_nhds (x := |Real.log (|c|)|)).div_atTop hl)
  rw [Real.norm_eq_abs]
  by_cases hut : u t = 0
  · rw [hut, smul_zero, norm_zero, Real.log_zero, zero_div, sub_self, abs_zero]
    exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs, Real.log_mul (abs_ne_zero.mpr hc) (norm_ne_zero_iff.mpr hut),
      add_div, add_sub_cancel_right, abs_div]
theorem IsCovariantLyapunovVector.smul {c : ℝ} (hc : c ≠ 0)
    (hv : IsCovariantLyapunovVector I F x₀ v lam) :
    IsCovariantLyapunovVector I F x₀ (c • v) lam := by
  rw [isCovariantLyapunovVector_iff]; refine ⟨smul_ne_zero hc hv.ne_zero, ?_, ?_⟩
  · simpa only [map_smul, add_zero, add_sub_cancel] using hv.tendsto_atTop.add
      (tendsto_log_norm_smul_div_sub (I := I) tendsto_abs_atTop_atTop hc
        (fun t ↦ TauCeti.flowOf F t x₀) (fun t ↦ mfderiv I I (TauCeti.flowOf F t) x₀ v))
  · simpa only [map_smul, add_zero, add_sub_cancel] using hv.tendsto_atBot.add
      (tendsto_log_norm_smul_div_sub (I := I) tendsto_abs_atBot_atTop hc
        (fun t ↦ TauCeti.flowOf F t x₀) (fun t ↦ mfderiv I I (TauCeti.flowOf F t) x₀ v))
theorem isCovariantLyapunovVector_smul_iff {c : ℝ} (hc : c ≠ 0) :
    IsCovariantLyapunovVector I F x₀ (c • v) lam ↔ IsCovariantLyapunovVector I F x₀ v lam :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul (inv_ne_zero hc), fun h ↦ h.smul hc⟩
end CLVBasic
private lemma norm_tangentSpace_congr {x₁ x₂ : X} {v₁ : TangentSpace I x₁}
    {v₂ : TangentSpace I x₂} (hx : x₁ = x₂)
    (hv : tangentSpaceCastModel I x₁ v₁ = tangentSpaceCastModel I x₂ v₂) : ‖v₁‖ = ‖v₂‖ := by
  subst hx; obtain rfl := (tangentSpaceCastModel I x₁).injective hv; rfl
private lemma isCovariantLyapunovVector_congr {F : (x : X) → TangentSpace I x} {lam : ℝ}
    {x₁ x₂ : X} {v₁ : TangentSpace I x₁} {v₂ : TangentSpace I x₂} (hx : x₁ = x₂)
    (hv : tangentSpaceCastModel I x₁ v₁ = tangentSpaceCastModel I x₂ v₂) :
    IsCovariantLyapunovVector I F x₁ v₁ lam ↔ IsCovariantLyapunovVector I F x₂ v₂ lam := by
  subst hx; obtain rfl := (tangentSpaceCastModel I x₁).injective hv; rfl
section LinearizedFlowInvariance
variable [CompleteSpace E] [IsManifold I 1 X] [T2Space X] [BoundarylessManifold I X]
private lemma tendsto_shift_div {l : Filter ℝ} (hl : Tendsto (fun s : ℝ ↦ |s|) l atTop)
    (t : ℝ) : Tendsto (fun s : ℝ ↦ (t + s) / s) l (𝓝 1) := by
  have h0 : Tendsto (fun s : ℝ ↦ t / s) l (𝓝 0) :=
    squeeze_zero_norm (fun s ↦ by rw [Real.norm_eq_abs, abs_div])
      ((tendsto_const_nhds (x := |t|)).div_atTop hl)
  refine (by simpa using h0.add (tendsto_const_nhds (x := (1 : ℝ))) :
      Tendsto (fun s ↦ t / s + 1) l (𝓝 1)).congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with s hs; rw [add_div, div_self (abs_pos.mp hs)]
/-- Invariance of covariant Lyapunov vectors under the linearized flow of a complete `C¹` vector
field `F`. -/
theorem IsCovariantLyapunovVector.mfderiv_flowOf {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {x₀ : X} {v : TangentSpace I x₀} {lam : ℝ}
    (hv : IsCovariantLyapunovVector I F x₀ v lam) (t : ℝ) :
    IsCovariantLyapunovVector I F (TauCeti.flowOf F t x₀)
      (mfderiv I I (TauCeti.flowOf F t) x₀ v) lam := by
  have hlim {l : Filter ℝ} (hsh : Tendsto (fun s : ℝ ↦ t + s) l l)
      (hab : Tendsto (fun s : ℝ ↦ |s|) l atTop) (hne : ∀ᶠ s : ℝ in l, t + s ≠ 0)
      (hvl : Tendsto (fun s : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F s) x₀ v‖ / s)
        l (𝓝 lam)) :
      Tendsto (fun s : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F s) (TauCeti.flowOf F t x₀)
        (mfderiv I I (TauCeti.flowOf F t) x₀ v)‖ / s) l (𝓝 lam) := by
    refine (mul_one lam ▸ (hvl.comp hsh).mul (tendsto_shift_div hab t)).congr' ?_
    filter_upwards [hne] with s hts; dsimp only [Function.comp_apply]
    rw [norm_tangentSpace_congr (flowOf_add_apply hF hcomp t s x₀)
      (cast_mfderiv_flowOf_add hF hcomp t s x₀ v), div_mul_div_cancel₀ hts]
  exact isCovariantLyapunovVector_iff.mpr
    ⟨(mfderiv_flowOf_eq_zero_iff hF hcomp t x₀ v).not.mpr hv.ne_zero,
      hlim (tendsto_atTop_add_const_left atTop t tendsto_id) tendsto_abs_atTop_atTop
        ((eventually_gt_atTop (-t)).mono fun s hs ↦ by linarith) hv.tendsto_atTop,
      hlim (tendsto_atBot_add_const_left atBot t tendsto_id) tendsto_abs_atBot_atTop
        ((eventually_lt_atBot (-t)).mono fun s hs ↦ by linarith) hv.tendsto_atBot⟩
theorem isCovariantLyapunovVector_mfderiv_flowOf_iff {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {x₀ : X} {v : TangentSpace I x₀} {lam : ℝ} (t : ℝ) :
    IsCovariantLyapunovVector I F (TauCeti.flowOf F t x₀)
      (mfderiv I I (TauCeti.flowOf F t) x₀ v) lam ↔ IsCovariantLyapunovVector I F x₀ v lam :=
  ⟨fun h ↦ (isCovariantLyapunovVector_congr
      (TauCeti.flowOf_neg_flowOf hF (hcomp.mem_flowDomain t x₀))
      (cast_mfderiv_flowOf_neg_apply hF hcomp t x₀ v)).mp (h.mfderiv_flowOf hF hcomp (-t)),
    fun h ↦ h.mfderiv_flowOf hF hcomp t⟩
theorem isFlowInvariant_setOf_exists_isCovariantLyapunovVector {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F) (lam : ℝ) :
    IsFlowInvariant F {x : X | ∃ v : TangentSpace I x, IsCovariantLyapunovVector I F x v lam} :=
  isFlowInvariant_iff.mpr fun x ⟨v, hv⟩ t ↦
    ⟨mfderiv I I (TauCeti.flowOf F t) x v, hv.mfderiv_flowOf hF hcomp t⟩
end LinearizedFlowInvariance
private lemma not_le_sum_of_tendsto_log_div {ι : Type*} [DecidableEq ι] {s : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∈ s) {N : ι → ℝ → ℝ} {μ : ι → ℝ} (hpos : 0 < μ i₀)
    (hlt : ∀ i ∈ s.erase i₀, μ i < μ i₀) (hN : ∀ i ∈ s, ∀ t, 0 ≤ N i t)
    (htend : ∀ i ∈ s, Tendsto (fun t : ℝ ↦ Real.log (N i t) / t) atTop (𝓝 (μ i)))
    (hle : ∀ t, N i₀ t ≤ ∑ i ∈ s.erase i₀, N i t) : False := by
  by_cases hrem : (s.erase i₀).Nonempty
  · let m : ℝ := (s.erase i₀).sup' hrem μ
    have hm : m < μ i₀ := (Finset.sup'_lt_iff hrem).mpr hlt
    let μ₁ : ℝ := (2 * max 0 m + μ i₀) / 3; let μ₂ : ℝ := (max 0 m + 2 * μ i₀) / 3
    have hμ₂_pos : 0 < μ₂ := by positivity
    have hm_lt : m < μ₁ := by have := le_max_right 0 m; dsimp only [μ₁]; linarith
    have hμ₁₂ : μ₁ < μ₂ := by have := max_lt hpos hm; dsimp only [μ₁, μ₂]; linarith
    have hμ₂_lt : μ₂ < μ i₀ := by have := max_lt hpos hm; dsimp only [μ₂]; linarith
    have hev_other : ∀ᶠ t : ℝ in atTop, ∀ i ∈ s.erase i₀, Real.log (N i t) / t < μ₁ :=
      (Filter.eventually_all_finset (s.erase i₀)).mpr fun i hi ↦
        (htend i (Finset.mem_of_mem_erase hi)).eventually
          (Iio_mem_nhds ((Finset.le_sup' μ hi).trans_lt hm_lt))
    have hexp := Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (sub_pos.mpr hμ₁₂) tendsto_id)
    obtain ⟨t, ⟨⟨ht_pos, ht₀⟩, ht_other, ht_big⟩⟩ :=
      (((eventually_gt_atTop (0 : ℝ)).and ((htend i₀ hi₀).eventually (Ioi_mem_nhds hμ₂_lt))).and
        (hev_other.and (hexp.eventually_gt_atTop ((s.erase i₀).card : ℝ)))).exists
    have hNi₀_ne : N i₀ t ≠ 0 := fun h0 ↦ by
      rw [h0, Real.log_zero, zero_div] at ht₀; exact (hμ₂_pos.trans ht₀).false
    have hlow : Real.exp (μ₂ * t) < N i₀ t :=
      (Real.exp_log (lt_of_le_of_ne (hN i₀ hi₀ t) hNi₀_ne.symm)) ▸
        Real.exp_lt_exp.mpr ((lt_div_iff₀ ht_pos).mp ht₀)
    have hhigh : ∑ i ∈ s.erase i₀, N i t ≤ ((s.erase i₀).card : ℝ) * Real.exp (μ₁ * t) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (s.erase i₀) _ (Real.exp (μ₁ * t))
        fun i hi ↦ if h0 : N i t = 0 then h0 ▸ (Real.exp_pos _).le else
          (Real.exp_log (lt_of_le_of_ne (hN i (Finset.mem_of_mem_erase hi) t) (Ne.symm h0))) ▸
            Real.exp_le_exp.mpr ((div_lt_iff₀ ht_pos).mp (ht_other i hi)).le
    have hdiv : Real.exp ((μ₂ - μ₁) * t) < ((s.erase i₀).card : ℝ) := by
      rw [sub_mul, Real.exp_sub]
      exact (div_lt_iff₀ (Real.exp_pos _)).mpr (hlow.trans_le ((hle t).trans hhigh))
    exact (hdiv.trans ht_big).false
  · rw [Finset.not_nonempty_iff_eq_empty] at hrem
    obtain ⟨t, ht⟩ := ((htend i₀ hi₀).eventually (Ioi_mem_nhds (half_lt_self hpos))).exists
    rw [le_antisymm (by simpa [hrem] using hle t) (hN i₀ hi₀ t), Real.log_zero, zero_div] at ht
    exact ((half_pos hpos).trans ht).false
/-- Covariant Lyapunov vectors at `x₀` with pairwise distinct Lyapunov exponents are linearly
independent over `ℝ`. -/
theorem linearIndependent_of_isCovariantLyapunovVector {ι : Type*}
    {F : (x : X) → TangentSpace I x} {x₀ : X} {v : ι → TangentSpace I x₀} {lam : ι → ℝ}
    (hlam : Function.Injective lam)
    (hv : ∀ i, IsCovariantLyapunovVector I F x₀ (v i) (lam i)) : LinearIndependent ℝ v := by
  classical
  rw [linearIndependent_iff']; intro s c hsum i hi; by_contra hci
  let s' : Finset ι := s.filter (fun j ↦ c j ≠ 0)
  have hs'_ne : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  have hsum' : ∑ j ∈ s', c j • v j = 0 := by
    rw [← hsum]; refine Finset.sum_subset (Finset.filter_subset _ s) fun j hjs hj ↦ ?_
    have hcj : c j = 0 := by simpa [s', hjs] using hj
    simp [hcj]
  let w : ι → TangentSpace I x₀ := fun j ↦ c j • v j
  have hw : ∀ j ∈ s', IsCovariantLyapunovVector I F x₀ (w j) (lam j) := fun j hj ↦
    (hv j).smul (Finset.mem_filter.mp hj).2
  obtain ⟨i₀, hi₀, hmax⟩ := s'.exists_max_image lam hs'_ne
  obtain ⟨i₁, hi₁, hmin⟩ := s'.exists_min_image lam hs'_ne
  have hbound (j₀ : ι) (hj₀ : j₀ ∈ s') (t : ℝ) :
      ‖mfderiv I I (TauCeti.flowOf F t) x₀ (w j₀)‖ ≤
        ∑ j ∈ s'.erase j₀, ‖mfderiv I I (TauCeti.flowOf F t) x₀ (w j)‖ := by
    have hadd := Finset.add_sum_erase s' w hj₀; rw [hsum'] at hadd
    rw [eq_neg_of_add_eq_zero_left hadd, map_neg, norm_neg, map_sum]; exact norm_sum_le _ _
  by_cases hlt_pos : 0 < lam i₀
  · exact not_le_sum_of_tendsto_log_div
      (N := fun j t ↦ ‖mfderiv I I (TauCeti.flowOf F t) x₀ (w j)‖) hi₀ hlt_pos
      (fun j hj ↦ lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
        (hlam.ne (Finset.ne_of_mem_erase hj)))
      (fun _ _ _ ↦ norm_nonneg _) (fun j hj ↦ (hw j hj).tendsto_atTop) (hbound i₀ hi₀)
  · by_cases herase : (s'.erase i₀).Nonempty
    · obtain ⟨j, hj⟩ := herase
      have hi₁_neg : lam i₁ < 0 := ((hmin j (Finset.mem_of_mem_erase hj)).trans_lt
        (lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
          (hlam.ne (Finset.ne_of_mem_erase hj)))).trans_le (not_lt.mp hlt_pos)
      refine not_le_sum_of_tendsto_log_div
        (N := fun k t ↦ ‖mfderiv I I (TauCeti.flowOf F (-t)) x₀ (w k)‖) (μ := fun k ↦ -lam k)
        hi₁ (neg_pos.mpr hi₁_neg) (fun k hk ↦ neg_lt_neg (lt_of_le_of_ne
          (hmin k (Finset.mem_of_mem_erase hk)) (hlam.ne (Finset.ne_of_mem_erase hk)).symm))
        (fun _ _ _ ↦ norm_nonneg _) (fun k hk ↦ ?_) (fun t ↦ hbound i₁ hi₁ (-t))
      simpa [div_neg] using ((hw k hk).tendsto_atBot.comp tendsto_neg_atTop_atBot).neg
    · have hadd := Finset.add_sum_erase s' w hi₀
      rw [Finset.not_nonempty_iff_eq_empty.mp herase, Finset.sum_empty, add_zero, hsum'] at hadd
      exact (hw i₀ hi₀).ne_zero hadd
variable (I) in
/-- A real number `lam` is a nondegenerate Lyapunov exponent of `F` on `D ⊆ X` if every point of
`D` admits a covariant Lyapunov vector with exponent `lam`, unique up to scalar multiplication. -/
def IsNondegenerateLyapunovExponentOn (F : (x : X) → TangentSpace I x) (D : Set X)
    (lam : ℝ) : Prop :=
  (∀ x ∈ D, ∃ v : TangentSpace I x, IsCovariantLyapunovVector I F x v lam) ∧
    ∀ x ∈ D, ∀ u w : TangentSpace I x,
      IsCovariantLyapunovVector I F x u lam → IsCovariantLyapunovVector I F x w lam →
      ∃ c : ℝ, w = c • u
variable (I) in
theorem isNondegenerateLyapunovExponentOn_def (F : (x : X) → TangentSpace I x) (D : Set X)
    (lam : ℝ) : IsNondegenerateLyapunovExponentOn I F D lam =
      ((∀ x ∈ D, ∃ v : TangentSpace I x, IsCovariantLyapunovVector I F x v lam) ∧
        ∀ x ∈ D, ∀ u w : TangentSpace I x, IsCovariantLyapunovVector I F x u lam →
          IsCovariantLyapunovVector I F x w lam → ∃ c : ℝ, w = c • u) := by rfl
@[simp, grind =] theorem isNondegenerateLyapunovExponentOn_iff {F : (x : X) → TangentSpace I x}
    {D : Set X} {lam : ℝ} : IsNondegenerateLyapunovExponentOn I F D lam ↔
      (∀ x ∈ D, ∃ v : TangentSpace I x, IsCovariantLyapunovVector I F x v lam) ∧
        ∀ x ∈ D, ∀ u w : TangentSpace I x, IsCovariantLyapunovVector I F x u lam →
          IsCovariantLyapunovVector I F x w lam → ∃ c : ℝ, w = c • u := by rfl
theorem IsNondegenerateLyapunovExponentOn.mono {F : (x : X) → TangentSpace I x} {D D' : Set X}
    {lam : ℝ} (h : IsNondegenerateLyapunovExponentOn I F D lam) (hsub : D' ⊆ D) :
    IsNondegenerateLyapunovExponentOn I F D' lam := by
  rw [isNondegenerateLyapunovExponentOn_iff] at h ⊢
  exact ⟨fun x hx ↦ h.1 x (hsub hx), fun x hx ↦ h.2 x (hsub hx)⟩
theorem setOf_zero_or_isCovariantLyapunovVector_eq_span {F : (x : X) → TangentSpace I x}
    {D : Set X} {lam : ℝ} (hnd : IsNondegenerateLyapunovExponentOn I F D lam) {x : X} (hx : x ∈ D)
    {v₀ : TangentSpace I x} (hv₀ : IsCovariantLyapunovVector I F x v₀ lam) :
    {v : TangentSpace I x | v = 0 ∨ IsCovariantLyapunovVector I F x v lam} =
      (ℝ ∙ v₀ : Set (TangentSpace I x)) := by
  rw [isNondegenerateLyapunovExponentOn_iff] at hnd; ext v
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨?_, fun ⟨c, hw⟩ ↦ hw ▸
    if hc : c = 0 then Or.inl (by simp [hc]) else Or.inr (hv₀.smul hc)⟩
  rintro (rfl | hv); · exact ⟨0, zero_smul ℝ v₀⟩
  obtain ⟨c, rfl⟩ := hnd.2 x hx v₀ v hv₀ hv; exact ⟨c, rfl⟩

/-- The 1-dimensional `ℝ`-submodule `{v | v = 0 ∨ IsCovariantLyapunovVector I F x v lam}` of
`TangentSpace I x` associated with a nondegenerate Lyapunov exponent `lam` at `x ∈ D`. -/
noncomputable def nondegenerateCLVSubmodule {F : (x : X) → TangentSpace I x} {D : Set X} {lam : ℝ}
    (hnd : IsNondegenerateLyapunovExponentOn I F D lam) {x : X} (hx : x ∈ D) :
    Submodule ℝ (TangentSpace I x) where
  carrier := {v : TangentSpace I x | v = 0 ∨ IsCovariantLyapunovVector I F x v lam}
  zero_mem' := Or.inl rfl
  add_mem' {u w} hu hw := by
    obtain ⟨v₀, hv₀⟩ := (isNondegenerateLyapunovExponentOn_iff.mp hnd).1 x hx
    have hset := setOf_zero_or_isCovariantLyapunovVector_eq_span hnd hx hv₀
    exact hset.symm ▸ SetLike.mem_coe.mpr ((ℝ ∙ v₀).add_mem
      (SetLike.mem_coe.mp (hset ▸ hu)) (SetLike.mem_coe.mp (hset ▸ hw)))
  smul_mem' c {u} hu := hu.elim (fun h ↦ Or.inl (by simp [h]))
    (fun h ↦ if hc : c = 0 then Or.inl (by simp [hc]) else Or.inr (h.smul hc))
@[simp, grind =] theorem mem_nondegenerateCLVSubmodule_iff {F : (x : X) → TangentSpace I x}
    {D : Set X} {lam : ℝ} (hnd : IsNondegenerateLyapunovExponentOn I F D lam) {x : X} (hx : x ∈ D)
    {v : TangentSpace I x} :
    v ∈ nondegenerateCLVSubmodule hnd hx ↔ v = 0 ∨ IsCovariantLyapunovVector I F x v lam := by rfl
theorem nondegenerateCLVSubmodule_eq_span {F : (x : X) → TangentSpace I x} {D : Set X} {lam : ℝ}
    (hnd : IsNondegenerateLyapunovExponentOn I F D lam) {x : X} (hx : x ∈ D)
    {v₀ : TangentSpace I x} (hv₀ : IsCovariantLyapunovVector I F x v₀ lam) :
    nondegenerateCLVSubmodule hnd hx = ℝ ∙ v₀ :=
  SetLike.coe_injective (setOf_zero_or_isCovariantLyapunovVector_eq_span hnd hx hv₀)
theorem finrank_nondegenerateCLVSubmodule {F : (x : X) → TangentSpace I x} {D : Set X} {lam : ℝ}
    (hnd : IsNondegenerateLyapunovExponentOn I F D lam) {x : X} (hx : x ∈ D) :
    Module.finrank ℝ (nondegenerateCLVSubmodule hnd hx) = 1 := by
  obtain ⟨v₀, hv₀⟩ := (isNondegenerateLyapunovExponentOn_iff.mp hnd).1 x hx
  rw [nondegenerateCLVSubmodule_eq_span hnd hx hv₀, finrank_span_singleton hv₀.ne_zero]
end BaseMetric

section MetricIndependence
open TauCeti.WithMetric
variable [IsManifold I 1 X]

/-- Transport of a vector field `F` on `X` to `TauCeti.WithMetric g`. -/
noncomputable def withMetricVectorField {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : X → Type _))
    (F : (x : X) → TangentSpace I x) (x : TauCeti.WithMetric g) : TangentSpace I x :=
  mfderiv I I (toWithMetric g) x.ofWithMetric (F x.ofWithMetric)
theorem withMetricVectorField_def {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : X → Type _))
    (F : (x : X) → TangentSpace I x) : withMetricVectorField g F = fun x : TauCeti.WithMetric g ↦
      mfderiv I I (toWithMetric g) x.ofWithMetric (F x.ofWithMetric) := by rfl
@[simp, grind =] theorem withMetricVectorField_apply {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : X → Type _))
    (F : (x : X) → TangentSpace I x) (x : TauCeti.WithMetric g) :
    withMetricVectorField g F x =
      mfderiv I I (toWithMetric g) x.ofWithMetric (F x.ofWithMetric) := by rfl

section TrajectoryMetricIndependence
variable [FiniteDimensional ℝ E] [T2Space X] [BoundarylessManifold I X]

private lemma norm_sq_mfderiv_flowOf_withMetric {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : X → Type _))
    {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F)) (t : ℝ) (x₀ : X)
    (v : TangentSpace I x₀) :
    ‖mfderiv I I (TauCeti.flowOf (withMetricVectorField g F) t) (toWithMetric g x₀)
        (mfderiv I I (toWithMetric g) x₀ v)‖ ^ 2 =
      g.inner (TauCeti.flowOf F t x₀)
        (mfderiv I I (TauCeti.flowOf F t) x₀ v) (mfderiv I I (TauCeti.flowOf F t) x₀ v) := by
  let ψ := diffeomorph g 1; let y₀ := toWithMetric g x₀
  have hflow (x : X) : TauCeti.flowOf (withMetricVectorField g F) t (toWithMetric g x) =
      toWithMetric g (TauCeti.flowOf F t x) := by
    have hrel (z : TauCeti.WithMetric g) :
        mfderiv I I ψ z (withMetricVectorField g F z) = F (ψ z) := by
      rw [withMetricVectorField_apply, coe_diffeomorph, mfderiv_ofWithMetric_apply,
        mfderiv_toWithMetric_apply]
    have hconj := ψ.apply_flowOf one_ne_zero hF hrel t (toWithMetric g x)
    rw [coe_diffeomorph, ofWithMetric_toWithMetric] at hconj
    exact ofWithMetric_injective
      (hconj.trans (ofWithMetric_toWithMetric (g := g) (TauCeti.flowOf F t x)).symm)
  have hcomp_eq : TauCeti.flowOf (withMetricVectorField g F) t =
      toWithMetric g ∘ TauCeti.flowOf F t ∘ ofWithMetric :=
    funext fun z ↦ by
      simpa [Function.comp_apply, toWithMetric_ofWithMetric] using hflow z.ofWithMetric
  have hmfd : tangentSpaceCastModel I _
        (mfderiv I I (TauCeti.flowOf (withMetricVectorField g F) t) y₀
          (mfderiv I I (toWithMetric g) x₀ v)) =
      tangentSpaceCastModel I _ (mfderiv I I (toWithMetric g) (TauCeti.flowOf F t x₀)
        (mfderiv I I (TauCeti.flowOf F t) x₀ v)) := by
    change (mfderiv I I (TauCeti.flowOf (withMetricVectorField g F) t) y₀
        (mfderiv I I (toWithMetric g) x₀ v) : E) =
      (mfderiv I I (toWithMetric g) (TauCeti.flowOf F t x₀)
        (mfderiv I I (TauCeti.flowOf F t) x₀ v) : E)
    by_cases hd : MDifferentiableAt I I (TauCeti.flowOf F t) x₀
    · rw [hcomp_eq, mfderiv_comp y₀ (hasMFDerivAt_toWithMetric _).mdifferentiableAt
          (hd.comp y₀ (hasMFDerivAt_ofWithMetric y₀).mdifferentiableAt),
        mfderiv_comp y₀ hd (hasMFDerivAt_ofWithMetric y₀).mdifferentiableAt]
      dsimp only [ContinuousLinearMap.comp_apply, Function.comp_apply, y₀]
      rw [ofWithMetric_toWithMetric, mfderiv_ofWithMetric_mfderiv_toWithMetric]
    · have hd' : ¬ MDifferentiableAt I I (TauCeti.flowOf (withMetricVectorField g F) t) y₀ :=
        fun h ↦ hd <| by
          have hb : TauCeti.flowOf F t =
              ofWithMetric ∘ TauCeti.flowOf (withMetricVectorField g F) t ∘ toWithMetric g :=
            funext fun x ↦ by dsimp [Function.comp_apply]; rw [hflow x, ofWithMetric_toWithMetric]
          exact hb ▸ (hasMFDerivAt_ofWithMetric _).mdifferentiableAt.comp x₀
            (h.comp x₀ (hasMFDerivAt_toWithMetric x₀).mdifferentiableAt)
      rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd',
        zero_apply, zero_apply, map_zero]; rfl
  rw [norm_tangentSpace_congr (hflow x₀) hmfd, ← real_inner_self_eq_norm_sq, inner_def,
    ofWithMetric_toWithMetric, mfderiv_ofWithMetric_mfderiv_toWithMetric]
/-- Invariance of `IsCovariantLyapunovVector` between two Riemannian metrics `g₁` and `g₂`
bi-Lipschitz equivalent along the trajectory of `x₀`. -/
theorem isCovariantLyapunovVector_withMetric_iff {n₁ n₂ : ℕ∞ω}
    (g₁ : ContMDiffRiemannianMetric I n₁ E (TangentSpace I : X → Type _))
    (g₂ : ContMDiffRiemannianMetric I n₂ E (TangentSpace I : X → Type _))
    {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    {x₀ : X} {v : TangentSpace I x₀} {lam : ℝ}
    (hbi : ∃ c > 0, ∃ C > 0, ∀ t : ℝ, ∀ w : TangentSpace I (TauCeti.flowOf F t x₀),
      c * g₁.inner (TauCeti.flowOf F t x₀) w w ≤ g₂.inner (TauCeti.flowOf F t x₀) w w ∧
      g₂.inner (TauCeti.flowOf F t x₀) w w ≤ C * g₁.inner (TauCeti.flowOf F t x₀) w w) :
    IsCovariantLyapunovVector I (withMetricVectorField g₁ F) (toWithMetric g₁ x₀)
        (mfderiv I I (toWithMetric g₁) x₀ v) lam ↔
      IsCovariantLyapunovVector I (withMetricVectorField g₂ F) (toWithMetric g₂ x₀)
        (mfderiv I I (toWithMetric g₂) x₀ v) lam := by
  have transfer {m₁ m₂ : ℕ∞ω}
      (k₁ : ContMDiffRiemannianMetric I m₁ E (TangentSpace I : X → Type _))
      (k₂ : ContMDiffRiemannianMetric I m₂ E (TangentSpace I : X → Type _))
      (hk : ∃ c > 0, ∃ C > 0, ∀ t : ℝ, ∀ w : TangentSpace I (TauCeti.flowOf F t x₀),
        c * k₁.inner (TauCeti.flowOf F t x₀) w w ≤ k₂.inner (TauCeti.flowOf F t x₀) w w ∧
        k₂.inner (TauCeti.flowOf F t x₀) w w ≤ C * k₁.inner (TauCeti.flowOf F t x₀) w w)
      (hv₁ : IsCovariantLyapunovVector I (withMetricVectorField k₁ F) (toWithMetric k₁ x₀)
        (mfderiv I I (toWithMetric k₁) x₀ v) lam) :
      IsCovariantLyapunovVector I (withMetricVectorField k₂ F) (toWithMetric k₂ x₀)
        (mfderiv I I (toWithMetric k₂) x₀ v) lam := by
    obtain ⟨c, hc, C, hC, hbd⟩ := hk
    have hv₂_ne : mfderiv I I (toWithMetric k₂) x₀ v ≠ 0 := fun h0 ↦ hv₁.ne_zero (by
      have hv0 := congrArg (mfderiv I I ofWithMetric (toWithMetric k₂ x₀)) h0
      rw [map_zero, mfderiv_ofWithMetric_mfderiv_toWithMetric] at hv0; simp [hv0])
    let N₁ (t : ℝ) : ℝ := ‖mfderiv I I (TauCeti.flowOf (withMetricVectorField k₁ F) t)
      (toWithMetric k₁ x₀) (mfderiv I I (toWithMetric k₁) x₀ v)‖
    let N₂ (t : ℝ) : ℝ := ‖mfderiv I I (TauCeti.flowOf (withMetricVectorField k₂ F) t)
      (toWithMetric k₂ x₀) (mfderiv I I (toWithMetric k₂) x₀ v)‖
    let K : ℝ := max |(1 / 2 : ℝ) * Real.log c| |(1 / 2 : ℝ) * Real.log C|
    have hlim {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop) :
        Tendsto (fun t : ℝ ↦ Real.log (N₂ t) / t - Real.log (N₁ t) / t) l (𝓝 0) := by
      refine squeeze_zero_norm (fun t ↦ ?_) ((tendsto_const_nhds (x := K)).div_atTop hl)
      rw [Real.norm_eq_abs]; let w := mfderiv I I (TauCeti.flowOf F t) x₀ v
      have hsq₁ : N₁ t ^ 2 = k₁.inner (TauCeti.flowOf F t x₀) w w :=
        norm_sq_mfderiv_flowOf_withMetric k₁ hF t x₀ v
      have hsq₂ : N₂ t ^ 2 = k₂.inner (TauCeti.flowOf F t x₀) w w :=
        norm_sq_mfderiv_flowOf_withMetric k₂ hF t x₀ v
      by_cases hw : w = 0
      · have hz₁ : N₁ t = 0 := sq_eq_zero_iff.mp (by simp [hsq₁, hw])
        have hz₂ : N₂ t = 0 := sq_eq_zero_iff.mp (by simp [hsq₂, hw])
        rw [hz₁, hz₂, Real.log_zero, zero_div, sub_self, abs_zero]
        exact div_nonneg (by positivity) (abs_nonneg t)
      · have hg₁_pos := k₁.pos _ w hw; have hg₂_pos := k₂.pos _ w hw; obtain ⟨hlo, hhi⟩ := hbd t w
        have hlog₁ : Real.log (N₁ t ^ 2) = 2 * Real.log (N₁ t) := by rw [Real.log_pow]; norm_num
        have hlog₂ : Real.log (N₂ t ^ 2) = 2 * Real.log (N₂ t) := by rw [Real.log_pow]; norm_num
        have hsub_lo : (1 / 2 : ℝ) * Real.log c ≤ Real.log (N₂ t) - Real.log (N₁ t) := by
          have hle := Real.log_le_log (mul_pos hc hg₁_pos) (hsq₂ ▸ hlo)
          rw [Real.log_mul hc.ne' hg₁_pos.ne', ← hsq₁, hlog₁, hlog₂] at hle; linarith
        have hsub_hi : Real.log (N₂ t) - Real.log (N₁ t) ≤ (1 / 2 : ℝ) * Real.log C := by
          have hle := Real.log_le_log (hsq₂ ▸ hg₂_pos) (hsq₂ ▸ hsq₁ ▸ hhi)
          rw [Real.log_mul hC.ne' (hsq₁ ▸ hg₁_pos).ne', hlog₁, hlog₂] at hle; linarith
        rw [← sub_div, abs_div]
        refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg t)
        · linarith [neg_abs_le ((1 / 2 : ℝ) * Real.log c),
            le_max_left |(1 / 2 : ℝ) * Real.log c| |(1 / 2 : ℝ) * Real.log C|]
        · linarith [le_abs_self ((1 / 2 : ℝ) * Real.log C),
            le_max_right |(1 / 2 : ℝ) * Real.log c| |(1 / 2 : ℝ) * Real.log C|]
    refine isCovariantLyapunovVector_iff.mpr ⟨hv₂_ne, ?_, ?_⟩
    · exact (add_zero lam ▸ hv₁.tendsto_atTop.add (hlim tendsto_abs_atTop_atTop)).congr
        fun t ↦ by dsimp only [N₁, N₂]; ring
    · exact (add_zero lam ▸ hv₁.tendsto_atBot.add (hlim tendsto_abs_atBot_atTop)).congr
        fun t ↦ by dsimp only [N₁, N₂]; ring
  obtain ⟨c, hc, C, hC, hbd⟩ := hbi
  exact ⟨transfer g₁ g₂ ⟨c, hc, C, hC, hbd⟩, transfer g₂ g₁ ⟨C⁻¹, inv_pos.mpr hC, c⁻¹,
    inv_pos.mpr hc, fun t w ↦ ⟨(inv_mul_le_iff₀ hC).mpr (by linarith [(hbd t w).2]),
      (le_inv_mul_iff₀ hc).mpr (by linarith [(hbd t w).1])⟩⟩⟩
end TrajectoryMetricIndependence
/-- On a compact finite-dimensional manifold, any two Riemannian metrics are globally bi-Lipschitz
equivalent on all tangent fibres. -/
theorem exists_inner_le_of_compactSpace [FiniteDimensional ℝ E] [CompactSpace X] {n₁ n₂ : ℕ∞ω}
    (g₁ : ContMDiffRiemannianMetric I n₁ E (TangentSpace I : X → Type _))
    (g₂ : ContMDiffRiemannianMetric I n₂ E (TangentSpace I : X → Type _)) :
    ∃ c > 0, ∃ C > 0, ∀ (x : X) (w : TangentSpace I x),
      c * g₁.inner x w w ≤ g₂.inner x w w ∧ g₂.inner x w w ≤ C * g₁.inner x w w := by
  let norm₁ : TangentBundle I (TauCeti.WithMetric g₁) → ℝ := fun z ↦ ‖z.2‖
  let norm₂ : TangentBundle I (TauCeti.WithMetric g₂) → ℝ := fun z ↦ ‖z.2‖
  have hnorm₁ : Continuous norm₁ := TauCeti.continuous_norm_bundle (F := E)
    (E := (TangentSpace I : TauCeti.WithMetric g₁ → Type _))
  have hnorm₂ : Continuous norm₂ := TauCeti.continuous_norm_bundle (F := E)
    (E := (TangentSpace I : TauCeti.WithMetric g₂ → Type _))
  let S : Set (TangentBundle I (TauCeti.WithMetric g₁)) :=
    {z | z.proj ∈ (univ : Set (TauCeti.WithMetric g₁)) ∧ ‖z.2‖ ≤ 1} ∩ norm₁ ⁻¹' {1}
  have unitVec {x : X} {w : TangentSpace I x} (hw : w ≠ 0) :
      ∃ z ∈ S, z.1 = toWithMetric g₁ x ∧ z.2 = ‖mfderiv I I (toWithMetric g₁) x w‖⁻¹ •
        mfderiv I I (toWithMetric g₁) x w ∧
        ‖mfderiv I I (toWithMetric g₁) x w‖ ^ 2 = g₁.inner x w w := by
    let x₁ := toWithMetric g₁ x; let w₁ : TangentSpace I x₁ := mfderiv I I (toWithMetric g₁) x w
    have hw₁_sq : ‖w₁‖ ^ 2 = g₁.inner x w w := by
      rw [← real_inner_self_eq_norm_sq, inner_def, ofWithMetric_toWithMetric,
        mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have hw₁_ne : w₁ ≠ 0 := fun h0 ↦
      (g₁.pos x w hw).ne' (by rw [← hw₁_sq, h0, norm_zero, sq]; ring)
    have hz_norm : ‖‖w₁‖⁻¹ • w₁‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₁_ne)]
    exact ⟨⟨x₁, ‖w₁‖⁻¹ • w₁⟩, ⟨⟨mem_univ _, hz_norm.le⟩, hz_norm⟩, rfl, rfl, hw₁_sq⟩
  by_cases hS : S.Nonempty
  · have hS_compact : IsCompact S :=
      (IsCompact.norm_le_bundle (F := E) isCompact_univ 1).inter_right
        (isClosed_singleton.preimage hnorm₁)
    let ψ : TauCeti.WithMetric g₁ → TauCeti.WithMetric g₂ := toWithMetric g₂ ∘ ofWithMetric
    have hψ : ContMDiff I I 1 ψ := contMDiff_toWithMetric.comp contMDiff_ofWithMetric
    let f (z : TangentBundle I (TauCeti.WithMetric g₁)) : ℝ := (norm₂ (tangentMap I I ψ z)) ^ 2
    have hf_cont : Continuous f :=
      (hnorm₂.comp (hψ.contMDiff_tangentMap (m := 0) (by norm_num)).continuous).pow 2
    have hf_eq (z : TangentBundle I (TauCeti.WithMetric g₁)) :
        f z = g₂.inner z.1.ofWithMetric (mfderiv I I ofWithMetric z.1 z.2)
          (mfderiv I I ofWithMetric z.1 z.2) := by
      dsimp only [f, norm₂, tangentMap, ψ]
      rw [← real_inner_self_eq_norm_sq, inner_def, Function.comp_apply, ofWithMetric_toWithMetric,
        mfderiv_comp z.1 (hasMFDerivAt_toWithMetric _).mdifferentiableAt
          (hasMFDerivAt_ofWithMetric z.1).mdifferentiableAt, ContinuousLinearMap.comp_apply,
        mfderiv_ofWithMetric_mfderiv_toWithMetric]
    obtain ⟨z_min, hz_min, hmin⟩ := hS_compact.exists_isMinOn hS hf_cont.continuousOn
    obtain ⟨z_max, hz_max, hmax⟩ := hS_compact.exists_isMaxOn hS hf_cont.continuousOn
    have hz_ne : mfderiv I I ofWithMetric z_min.1 z_min.2 ≠ 0 := fun h0 ↦ by
      let y_min : TauCeti.WithMetric g₁ := z_min.1; let v_min : TangentSpace I y_min := z_min.2
      have h1 : ‖v_min‖ ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hz_min.2
      rw [← real_inner_self_eq_norm_sq, inner_def, h0, map_zero] at h1; norm_num at h1
    have hc_pos : 0 < f z_min := hf_eq z_min ▸ g₂.pos _ _ hz_ne
    refine ⟨f z_min, hc_pos, f z_max, hc_pos.trans_le (hmin hz_max), fun x w ↦ ?_⟩
    by_cases hw : w = 0; · simp [hw]
    obtain ⟨z, hzS, hz1, hz2, hw₁_sq⟩ := unitVec hw; have hg₁_pos := g₁.pos x w hw
    have hfz : f z = (g₁.inner x w w)⁻¹ * g₂.inner x w w := by
      rw [hf_eq, hz1, hz2, ofWithMetric_toWithMetric, map_smul,
        mfderiv_ofWithMetric_mfderiv_toWithMetric]
      simp only [map_smul, smul_apply, smul_eq_mul]; rw [← mul_assoc, ← sq, inv_pow, hw₁_sq]
    have hlo : f z_min ≤ f z := hmin hzS; have hhi : f z ≤ f z_max := hmax hzS
    rw [hfz] at hlo hhi
    exact ⟨by linarith [(le_inv_mul_iff₀ hg₁_pos).mp hlo],
      by linarith [(inv_mul_le_iff₀ hg₁_pos).mp hhi]⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x w ↦ ?_⟩
    by_cases hw : w = 0; · simp [hw]
    obtain ⟨z, hzS, _⟩ := unitVec hw; exact (hS ⟨z, hzS⟩).elim
/-- On a compact manifold, `IsCovariantLyapunovVector` and its Lyapunov exponent are independent
of the Riemannian metric on `X`. -/
theorem isCovariantLyapunovVector_withMetric_iff_of_compactSpace
    [FiniteDimensional ℝ E] [T2Space X] [BoundarylessManifold I X] [CompactSpace X] {n₁ n₂ : ℕ∞ω}
    (g₁ : ContMDiffRiemannianMetric I n₁ E (TangentSpace I : X → Type _))
    (g₂ : ContMDiffRiemannianMetric I n₂ E (TangentSpace I : X → Type _))
    {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    {x₀ : X} {v : TangentSpace I x₀} {lam : ℝ} :
    IsCovariantLyapunovVector I (withMetricVectorField g₁ F) (toWithMetric g₁ x₀)
        (mfderiv I I (toWithMetric g₁) x₀ v) lam ↔
      IsCovariantLyapunovVector I (withMetricVectorField g₂ F) (toWithMetric g₂ x₀)
        (mfderiv I I (toWithMetric g₂) x₀ v) lam := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_inner_le_of_compactSpace g₁ g₂
  exact isCovariantLyapunovVector_withMetric_iff g₁ g₂ hF ⟨c, hc, C, hC, fun _ w ↦ hbd _ w⟩
end MetricIndependence
end CovariantLyapunovVector
/-! ### Covariant Lyapunov fields and unit-norm normalization -/
section CovariantLyapunovField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [RiemannianBundle (TangentSpace I : X → Type _)]

/-- Pointwise unit-norm rescaling `w(x) = ‖v(x)‖⁻¹ • v(x)` of a vector field `v` on `X`. -/
noncomputable def normalizeVectorField (v : (x : X) → TangentSpace I x) (x : X) :
    TangentSpace I x := ‖v x‖⁻¹ • v x
theorem normalizeVectorField_def (v : (x : X) → TangentSpace I x) :
    normalizeVectorField v = fun x ↦ ‖v x‖⁻¹ • v x := by rfl
@[simp, grind =] theorem normalizeVectorField_apply (v : (x : X) → TangentSpace I x) (x : X) :
    normalizeVectorField v x = ‖v x‖⁻¹ • v x := by rfl
theorem norm_normalizeVectorField {v : (x : X) → TangentSpace I x} {x : X} (hv : v x ≠ 0) :
    ‖normalizeVectorField v x‖ = 1 := by
  rw [normalizeVectorField_apply, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
theorem smul_normalizeVectorField (v : (x : X) → TangentSpace I x) (x : X) :
    ‖v x‖ • normalizeVectorField v x = v x := by
  by_cases hv : v x = 0; · simp [hv]
  rw [normalizeVectorField_apply, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

variable [IsManifold I 1 X]

variable (I) in
/-- A vector field `v` is a covariant Lyapunov field on `D ⊆ X` with Lyapunov exponent `lam` for
`F` if `D` is flow-invariant, `v` is continuous on `D` as a section into `TangentBundle I X`, its
norm along every trajectory in `D` is `C¹` in time (`ContDiff ℝ 1`, sharpening bare
differentiability in Definition 3.1 of `lyapunov.tex` at line 460 so FTC holds in Lemma 4.2; see
`TrajectoryNormCounterexample`), and `v x` is a CLV with exponent `lam` on `D`. -/
def IsCovariantLyapunovField (F : (x : X) → TangentSpace I x) (D : Set X)
    (v : (x : X) → TangentSpace I x) (lam : ℝ) : Prop :=
  IsFlowInvariant F D ∧ ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D ∧
    (∀ x ∈ D, ContDiff ℝ 1 (fun t : ℝ ↦ ‖v (TauCeti.flowOf F t x)‖)) ∧
    ∀ x ∈ D, IsCovariantLyapunovVector I F x (v x) lam
variable (I) in
theorem isCovariantLyapunovField_def (F : (x : X) → TangentSpace I x) (D : Set X)
    (v : (x : X) → TangentSpace I x) (lam : ℝ) :
    IsCovariantLyapunovField I F D v lam =
      (IsFlowInvariant F D ∧ ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D ∧
        (∀ x ∈ D, ContDiff ℝ 1 (fun t : ℝ ↦ ‖v (TauCeti.flowOf F t x)‖)) ∧
        ∀ x ∈ D, IsCovariantLyapunovVector I F x (v x) lam) := by rfl
@[simp, grind =] theorem isCovariantLyapunovField_iff {F : (x : X) → TangentSpace I x}
    {D : Set X} {v : (x : X) → TangentSpace I x} {lam : ℝ} :
    IsCovariantLyapunovField I F D v lam ↔
      IsFlowInvariant F D ∧ ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D ∧
        (∀ x ∈ D, ContDiff ℝ 1 (fun t : ℝ ↦ ‖v (TauCeti.flowOf F t x)‖)) ∧
        ∀ x ∈ D, IsCovariantLyapunovVector I F x (v x) lam := by rfl

section CLFProjections
variable {F v : (x : X) → TangentSpace I x} {D : Set X} {lam : ℝ}
theorem IsCovariantLyapunovField.isFlowInvariant
    (hv : IsCovariantLyapunovField I F D v lam) : IsFlowInvariant F D := by exact hv.1
theorem IsCovariantLyapunovField.continuousOn (hv : IsCovariantLyapunovField I F D v lam) :
    ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D := by exact hv.2.1
theorem IsCovariantLyapunovField.contDiff_norm_flowOf
    (hv : IsCovariantLyapunovField I F D v lam) {x : X} (hx : x ∈ D) :
    ContDiff ℝ 1 (fun t : ℝ ↦ ‖v (TauCeti.flowOf F t x)‖) := by exact hv.2.2.1 x hx
theorem IsCovariantLyapunovField.isCovariantLyapunovVector
    (hv : IsCovariantLyapunovField I F D v lam) {x : X} (hx : x ∈ D) :
    IsCovariantLyapunovVector I F x (v x) lam := by exact hv.2.2.2 x hx
theorem IsCovariantLyapunovField.ne_zero
    (hv : IsCovariantLyapunovField I F D v lam) {x : X} (hx : x ∈ D) : v x ≠ 0 :=
  (hv.isCovariantLyapunovVector hx).ne_zero
theorem IsCovariantLyapunovField.norm_pos
    (hv : IsCovariantLyapunovField I F D v lam) {x : X} (hx : x ∈ D) : 0 < ‖v x‖ :=
  (hv.isCovariantLyapunovVector hx).norm_pos
theorem IsCovariantLyapunovField.mono {D' : Set X}
    (hv : IsCovariantLyapunovField I F D v lam) (hsub : D' ⊆ D) (hinv : IsFlowInvariant F D') :
    IsCovariantLyapunovField I F D' v lam :=
  isCovariantLyapunovField_iff.mpr ⟨hinv, hv.continuousOn.mono hsub,
    fun _ hx ↦ hv.contDiff_norm_flowOf (hsub hx),
    fun _ hx ↦ hv.isCovariantLyapunovVector (hsub hx)⟩
theorem IsCovariantLyapunovField.eq (hD : D.Nonempty) {lam₁ lam₂ : ℝ}
    (h₁ : IsCovariantLyapunovField I F D v lam₁)
    (h₂ : IsCovariantLyapunovField I F D v lam₂) : lam₁ = lam₂ :=
  let ⟨_, hx⟩ := hD; (h₁.isCovariantLyapunovVector hx).eq (h₂.isCovariantLyapunovVector hx)
end CLFProjections
omit [RiemannianBundle (TangentSpace I : X → Type _)] in
theorem continuousOn_tangentBundle_smul {D : Set X} {φ : X → ℝ} {v : (x : X) → TangentSpace I x}
    (hφ : ContinuousOn φ D) (hv : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D) :
    ContinuousOn (fun x ↦ (⟨x, φ x • v x⟩ : TangentBundle I X)) D := fun x₀ hx₀ ↦ by
  let tr := trivializationAt E (TangentSpace I) x₀
  rw [FiberBundle.continuousWithinAt_section (F := E) (E := (TangentSpace I : X → Type _))]
  have hv₀ := (FiberBundle.continuousWithinAt_section (F := E)
    (E := (TangentSpace I : X → Type _))).mp (hv x₀ hx₀)
  have hpt (x : X) (hx : x ∈ tr.baseSet) : (tr ⟨x, φ x • v x⟩).2 = φ x • (tr ⟨x, v x⟩).2 := by
    have hlin := tr.coe_linearMapAt_of_mem (R := ℝ) hx
    rw [← congrFun hlin (φ x • v x), map_smul, congrFun hlin (v x)]
  exact ((hφ x₀ hx₀).smul hv₀).congr_of_eventuallyEq (eventuallyEq_of_mem (nhdsWithin_le_nhds
    (tr.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))) hpt)
    (hpt x₀ (FiberBundle.mem_baseSet_trivializationAt' x₀))
theorem IsCovariantLyapunovField.normalizeVectorField_of_continuous
    [IsContinuousRiemannianBundle E (TangentSpace I : X → Type _)]
    {F v : (x : X) → TangentSpace I x} {D : Set X} {lam : ℝ}
    (hv : IsCovariantLyapunovField I F D v lam) :
    IsCovariantLyapunovField I F D (Papers.arxiv_2301_12543.normalizeVectorField v) lam := by
  refine isCovariantLyapunovField_iff.mpr ⟨hv.isFlowInvariant, ?_, fun x hx ↦ ?_, fun x hx ↦
    (hv.isCovariantLyapunovVector hx).smul (inv_ne_zero (norm_ne_zero_iff.mpr (hv.ne_zero hx)))⟩
  · have hnorm : ContinuousOn (fun x ↦ ‖v x‖) D := (Real.continuous_sqrt.comp_continuousOn
      (ContinuousOn.inner_bundle (F := E) hv.continuousOn hv.continuousOn)).congr
      fun x _ ↦ (norm_eq_sqrt_real_inner (v x)).symm
    exact continuousOn_tangentBundle_smul
      (hnorm.inv₀ fun x hx ↦ norm_ne_zero_iff.mpr (hv.ne_zero hx)) hv.continuousOn
  · rw [show (fun t : ℝ ↦ ‖Papers.arxiv_2301_12543.normalizeVectorField v
        (TauCeti.flowOf F t x)‖) = fun _ ↦ (1 : ℝ) from
      funext fun t ↦ norm_normalizeVectorField (hv.ne_zero (hv.isFlowInvariant x hx t))]
    exact contDiff_const
theorem IsCovariantLyapunovField.normalizeVectorField
    [IsContMDiffRiemannianBundle I 0 E (TangentSpace I : X → Type _)]
    {F v : (x : X) → TangentSpace I x} {D : Set X} {lam : ℝ}
    (hv : IsCovariantLyapunovField I F D v lam) :
    IsCovariantLyapunovField I F D (Papers.arxiv_2301_12543.normalizeVectorField v) lam := by
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : X → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  exact hv.normalizeVectorField_of_continuous

end CovariantLyapunovField

section TrajectoryNormRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [RiemannianBundle (TangentSpace I : X → Type _)]

/-- If `v` is `C¹` on an open neighborhood `U` of a flow-invariant domain `D` and nowhere zero on
`D`, then `t ↦ ‖v(φ_t x)‖` is `C¹` for every `x ∈ D`. -/
theorem contDiff_norm_flowOf_of_contMDiffOn [CompleteSpace E] [IsManifold I 2 X]
    [T2Space X] [BoundarylessManifold I X]
    [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : X → Type _)]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) {D U : Set X} (hinv : IsFlowInvariant F D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hv : CMDiff[U] 1 (T% v)) (hne : ∀ x ∈ D, v x ≠ 0) :
    ∀ x ∈ D, ContDiff ℝ 1 (fun t : ℝ ↦ ‖v (TauCeti.flowOf F t x)‖) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := 2) (by norm_num)
  let _ : IsManifold I (1 + 1) X := by simpa [one_add_one_eq_two] using ‹IsManifold I 2 X›
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x hx; rw [contDiff_iff_contDiffAt]; intro t
  let y := TauCeti.flowOf F t x; have hyD : y ∈ D := hinv x hx t
  have hv_y : CMDiffAt 1 (T% v) y := hv.contMDiffAt (hU.mem_nhds (hDU hyD))
  have hinner_y : CMDiffAt 1 (fun z : X ↦ inner ℝ (v z) (v z)) y :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun z : X ↦ TangentSpace I z) (b := id)
      hv_y hv_y
  have hcomp_inner : ContDiffAt ℝ 1
      (fun s : ℝ ↦ inner ℝ (v (TauCeti.flowOf F s x)) (v (TauCeti.flowOf F s x))) t :=
    contMDiffAt_iff_contDiffAt.mp (ContMDiffAt.comp t hinner_y
      (TauCeti.contMDiffAt_flowOf_comp le_rfl hF contMDiffAt_id contMDiffAt_const
        (hcomp.mem_flowDomain t x)))
  exact (hcomp_inner.sqrt (real_inner_self_eq_norm_sq (v y) ▸
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne y hyD)))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ norm_eq_sqrt_real_inner (v (TauCeti.flowOf F s x)))

end TrajectoryNormRegularity

end Papers.arxiv_2301_12543
