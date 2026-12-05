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

public import PaperLib.Analysis.Semigroups.Duhamel
public import Papers.arxiv_2302_12613.AbstractHistory

import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Mild Solutions of Abstract Autonomous Linear FDEs

This module formalizes mild solutions (`IsAbstractFdeMildSolution`) and global well-posedness
(existence, uniqueness, continuity, and Picard fixed-point characterization `abstractFdeSolution`)
for the abstract autonomous linear FDE $u'(t) = A u(t) + B(u_t)$ in Section 3 of Xiao-Qiang Zhao,
*The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs* (`arXiv:2302.12613`),
under standard Lean axioms.

## Main declarations

* `IsAbstractFdeMildSolution`: variation-of-constants mild solution predicate
* `abstractFdeSolution`, `continuous_abstractFdeSolution`, `abstractFdeSolution_of_mem_Icc`
* `isAbstractFdeMildSolution_abstractFdeSolution`,
  `IsAbstractFdeMildSolution.eqOn_abstractFdeSolution`

## Source correspondence

* `main.tex`, Section 3 (lines 402–418):
  unique mild solution $u(t, \phi)$ of abstract autonomous FDE $u'(t) = A u(t) + B(u_t)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

section ExtendHelper

variable {X : Type*} [NormedAddCommGroup X]

/-- Extend a continuous curve on `[-τ, T]` continuously to `ℝ` via `Set.IccExtend`. -/
def extendFromHorizon {τ T : ℝ} (_hτ : 0 ≤ τ) (_hT : 0 ≤ T)
    (u : C(Set.Icc (-τ) T, X)) : ℝ → X :=
  Set.IccExtend (by linarith : -τ ≤ T) u

theorem extendFromHorizon_def {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (u : C(Set.Icc (-τ) T, X)) :
    extendFromHorizon hτ hT u = Set.IccExtend (by linarith : -τ ≤ T) u := rfl

@[simp, grind =]
theorem extendFromHorizon_apply_of_mem {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (u : C(Set.Icc (-τ) T, X)) {t : ℝ} (ht : t ∈ Set.Icc (-τ) T) :
    extendFromHorizon hτ hT u t = u ⟨t, ht⟩ := by
  rw [extendFromHorizon_def, Set.IccExtend_of_mem _ u ht]

theorem continuousOn_extendFromHorizon {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (u : C(Set.Icc (-τ) T, X)) :
    ContinuousOn (extendFromHorizon hτ hT u) (Set.Ici (-τ)) :=
  (u.continuous.Icc_extend').continuousOn

theorem norm_clampedHistorySegment_sub_le {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (u v : C(Set.Icc (-τ) T, X)) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    ‖clampedHistorySegment τ (extendFromHorizon hτ hT u)
        (continuousOn_extendFromHorizon hτ hT u) s -
      clampedHistorySegment τ (extendFromHorizon hτ hT v)
        (continuousOn_extendFromHorizon hτ hT v) s‖ ≤
      ⨆ r : Set.Icc (-τ) s, ‖u ⟨(r : ℝ), ⟨r.2.1, r.2.2.trans hsT⟩⟩ -
        v ⟨(r : ℝ), ⟨r.2.1, r.2.2.trans hsT⟩⟩‖ := by
  have hbdd : BddAbove (Set.range fun r : Set.Icc (-τ) s ↦
      ‖u ⟨(r : ℝ), ⟨r.2.1, r.2.2.trans hsT⟩⟩ - v ⟨(r : ℝ), ⟨r.2.1, r.2.2.trans hsT⟩⟩‖) :=
    ⟨‖u - v‖, by
      rintro _ ⟨r, rfl⟩
      exact (u - v).norm_coe_le_norm ⟨(r : ℝ), ⟨r.2.1, r.2.2.trans hsT⟩⟩⟩
  have hne : Nonempty (Set.Icc (-τ) s) := ⟨⟨-τ, ⟨le_rfl, by linarith⟩⟩⟩
  have hsup_nn : 0 ≤ ⨆ r : Set.Icc (-τ) s,
      ‖u ⟨(r : ℝ), ⟨r.2.1, r.2.2.trans hsT⟩⟩ - v ⟨(r : ℝ), ⟨r.2.1, r.2.2.trans hsT⟩⟩‖ :=
    le_ciSup_of_le hbdd ⟨-τ, ⟨le_rfl, by linarith⟩⟩ (norm_nonneg _)
  refine (ContinuousMap.norm_le _ hsup_nn).mpr fun θ ↦ ?_
  rw [ContinuousMap.sub_apply, clampedHistorySegment_apply_of_nonneg _ hs0,
    clampedHistorySegment_apply_of_nonneg _ hs0]
  have hθ1 := θ.2.1
  have hθ2 := θ.2.2
  have hmemT : s + (θ : ℝ) ∈ Set.Icc (-τ) T := ⟨by linarith, by linarith⟩
  have hmems : s + (θ : ℝ) ∈ Set.Icc (-τ) s := ⟨by linarith, by linarith⟩
  rw [extendFromHorizon, extendFromHorizon,
    Set.IccExtend_of_mem _ u hmemT, Set.IccExtend_of_mem _ v hmemT]
  exact le_ciSup hbdd ⟨s + (θ : ℝ), hmems⟩

end ExtendHelper

section AbstractFdeMild

open TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A curve `u : ℝ → X` is a **mild solution** on `[-τ, ∞)` of the abstract autonomous FDE
`u'(t) = A u(t) + B(u_t)` with initial history `u_0 = φ` (for `T_A` the `C₀`-semigroup generated
by `A`) if `u` is continuous on `Set.Ici (-τ)`, agrees with `φ` on `[-τ, 0]`, and satisfies the
variation-of-constants integral identity on `[0, ∞)`. -/
def IsAbstractFdeMildSolution (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ : C(Set.Icc (-τ) 0, X)) (u : ℝ → X) : Prop :=
  ∃ hu : ContinuousOn u (Set.Ici (-τ)),
    (∀ θ : Set.Icc (-τ) 0, u (θ : ℝ) = φ θ) ∧
    ∀ t : ℝ, 0 ≤ t →
      u t = T_A.duhamel (fun s ↦ B (clampedHistorySegment τ u hu s))
        (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) t

theorem isAbstractFdeMildSolution_def (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ : C(Set.Icc (-τ) 0, X)) (u : ℝ → X) :
    IsAbstractFdeMildSolution T_A hτ B φ u =
      ∃ hu : ContinuousOn u (Set.Ici (-τ)),
        (∀ θ : Set.Icc (-τ) 0, u (θ : ℝ) = φ θ) ∧
        ∀ t : ℝ, 0 ≤ t →
          u t = T_A.duhamel (fun s ↦ B (clampedHistorySegment τ u hu s))
            (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) t := rfl

section MildWellPosed

variable [CompleteSpace X]

/-- Variation-of-constants Picard contraction map on `C([-τ, T], X)` whose fixed point is the
unique mild solution of `u'(t) = A u(t) + B(u_t)` with initial history `φ`. -/
def fdePicardMap (T_A : StronglyContinuousSemigroup X) {τ T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X)
    (φ : C(Set.Icc (-τ) 0, X)) (u : C(Set.Icc (-τ) T, X)) : C(Set.Icc (-τ) T, X) where
  toFun t :=
    if ht : (t : ℝ) ≤ 0 then
      φ ⟨(t : ℝ), ⟨t.2.1, ht⟩⟩
    else
      T_A.duhamel
        (fun s ↦ B (clampedHistorySegment τ (extendFromHorizon hτ hT u)
          (continuousOn_extendFromHorizon hτ hT u) s))
        (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) (t : ℝ)
  continuous_toFun := by
    let f : ℝ → X := fun s ↦
      B (clampedHistorySegment τ (extendFromHorizon hτ hT u)
        (continuousOn_extendFromHorizon hτ hT u) s)
    have hf : Continuous f := B.continuous.comp
      (continuous_clampedHistorySegment hτ (continuousOn_extendFromHorizon hτ hT u))
    have hduh : ContinuousOn (T_A.duhamel f (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩)) (Set.Ici 0) :=
      T_A.continuousOn_duhamel hf.continuousOn _
    let S₁ : Set (Set.Icc (-τ) T) := {t | (t : ℝ) ≤ 0}
    let S₂ : Set (Set.Icc (-τ) T) := {t | 0 ≤ (t : ℝ)}
    have hS₁ : IsClosed S₁ := isClosed_le continuous_subtype_val continuous_const
    have hS₂ : IsClosed S₂ := isClosed_le continuous_const continuous_subtype_val
    have hcov : S₁ ∪ S₂ = Set.univ := Set.eq_univ_of_forall fun t ↦ le_total (t : ℝ) 0
    have hc₁ : ContinuousOn (fun t : Set.Icc (-τ) T ↦
        if ht : (t : ℝ) ≤ 0 then φ ⟨(t : ℝ), ⟨t.2.1, ht⟩⟩
        else T_A.duhamel f (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) (t : ℝ)) S₁ := by
      have hφc : ContinuousOn (fun t : Set.Icc (-τ) T ↦
          φ ⟨max (-τ) (min (t : ℝ) 0), ⟨le_max_left _ _,
            max_le (neg_nonpos.mpr hτ) (min_le_right _ _)⟩⟩) S₁ :=
        (φ.continuous.comp (Continuous.subtype_mk
          (continuous_const.max (continuous_subtype_val.min continuous_const)) _)).continuousOn
      refine hφc.congr fun t ht ↦ ?_
      have ht' : (t : ℝ) ≤ 0 := ht
      rw [dite_eq_left ht']
      congr 1; apply Subtype.ext
      change (t : ℝ) = max (-τ) (min (t : ℝ) 0)
      rw [min_eq_left ht', max_eq_right t.2.1]
    have hc₂ : ContinuousOn (fun t : Set.Icc (-τ) T ↦
        if ht : (t : ℝ) ≤ 0 then φ ⟨(t : ℝ), ⟨t.2.1, ht⟩⟩
        else T_A.duhamel f (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) (t : ℝ)) S₂ := by
      refine (hduh.comp continuous_subtype_val.continuousOn fun t ht ↦ ht).congr fun t ht ↦ ?_
      have ht0 : 0 ≤ (t : ℝ) := ht
      split_ifs with hle
      · have heq0 : (t : ℝ) = 0 := le_antisymm hle ht0
        have hsub : (⟨(t : ℝ), ⟨t.2.1, hle⟩⟩ : Set.Icc (-τ) 0) =
            ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩ := Subtype.ext heq0
        change φ ⟨(t : ℝ), ⟨t.2.1, hle⟩⟩ =
          T_A.duhamel f (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) (t : ℝ)
        rw [hsub, heq0, T_A.duhamel_zero_right]
      · rfl
    rw [← continuousOn_univ, ← hcov]
    exact hc₁.union_of_isClosed hc₂ hS₁ hS₂

theorem fdePicardMap_def (T_A : StronglyContinuousSemigroup X) {τ T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X)
    (φ : C(Set.Icc (-τ) 0, X)) (u : C(Set.Icc (-τ) T, X)) (t : Set.Icc (-τ) T) :
    fdePicardMap T_A hτ hT B φ u t =
      if ht : (t : ℝ) ≤ 0 then
        φ ⟨(t : ℝ), ⟨t.2.1, ht⟩⟩
      else
        T_A.duhamel
          (fun s ↦ B (clampedHistorySegment τ (extendFromHorizon hτ hT u)
            (continuousOn_extendFromHorizon hτ hT u) s))
          (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) (t : ℝ) := rfl

theorem fdePicardMap_apply_of_le (T_A : StronglyContinuousSemigroup X) {τ T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X)
    (φ : C(Set.Icc (-τ) 0, X)) (u : C(Set.Icc (-τ) T, X)) {t : Set.Icc (-τ) T}
    (ht : (t : ℝ) ≤ 0) :
    fdePicardMap T_A hτ hT B φ u t = φ ⟨(t : ℝ), ⟨t.2.1, ht⟩⟩ := by
  rw [fdePicardMap_def, dite_eq_left ht]

theorem fdePicardMap_apply_of_pos (T_A : StronglyContinuousSemigroup X) {τ T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X)
    (φ : C(Set.Icc (-τ) 0, X)) (u : C(Set.Icc (-τ) T, X)) {t : Set.Icc (-τ) T}
    (ht : 0 < (t : ℝ)) :
    fdePicardMap T_A hτ hT B φ u t =
      T_A.duhamel
        (fun s ↦ B (clampedHistorySegment τ (extendFromHorizon hτ hT u)
          (continuousOn_extendFromHorizon hτ hT u) s))
        (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) (t : ℝ) := by
  rw [fdePicardMap_def, dite_eq_right ht.not_ge]

theorem dist_iterate_fdePicardMap_le (T_A : StronglyContinuousSemigroup X) {τ T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ : C(Set.Icc (-τ) 0, X))
    {ω M : ℝ} (hb : T_A.HasGrowthBound ω M) (n : ℕ) (u v : C(Set.Icc (-τ) T, X))
    (t : Set.Icc (-τ) T) :
    let K : ℝ := M * Real.exp (max ω 0 * T) * ‖B‖
    ‖(fdePicardMap T_A hτ hT B φ)^[n] u t - (fdePicardMap T_A hτ hT B φ)^[n] v t‖ ≤
      (K * max (t : ℝ) 0) ^ n / n.factorial * ‖u - v‖ := by
  intro K
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)) (norm_nonneg B)
  induction n generalizing t with
  | zero =>
    simpa using (u - v).norm_coe_le_norm t
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set U := (fdePicardMap T_A hτ hT B φ)^[n] u
    set V := (fdePicardMap T_A hτ hT B φ)^[n] v
    by_cases ht : (t : ℝ) ≤ 0
    · have h0 : fdePicardMap T_A hτ hT B φ U t - fdePicardMap T_A hτ hT B φ V t = 0 := by
        simp [fdePicardMap, ht]
      rw [h0, norm_zero]
      exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hK_nn (le_max_right _ _)) _)
        (Nat.cast_nonneg _)) (norm_nonneg _)
    · push Not at ht
      have hmax : max (t : ℝ) 0 = (t : ℝ) := max_eq_left ht.le
      rw [hmax]
      let fU : ℝ → X := fun s ↦ B (clampedHistorySegment τ (extendFromHorizon hτ hT U)
        (continuousOn_extendFromHorizon hτ hT U) s)
      let fV : ℝ → X := fun s ↦ B (clampedHistorySegment τ (extendFromHorizon hτ hT V)
        (continuousOn_extendFromHorizon hτ hT V) s)
      have hfU : Continuous fU := B.continuous.comp
        (continuous_clampedHistorySegment hτ (continuousOn_extendFromHorizon hτ hT U))
      have hfV : Continuous fV := B.continuous.comp
        (continuous_clampedHistorySegment hτ (continuousOn_extendFromHorizon hτ hT V))
      have hval : fdePicardMap T_A hτ hT B φ U t - fdePicardMap T_A hτ hT B φ V t =
          ∫ s in Set.Ioc 0 (t : ℝ), T_A.realOperator ((t : ℝ) - s) (fU s - fV s) := by
        change (if h : (t : ℝ) ≤ 0 then _ else _) - (if h : (t : ℝ) ≤ 0 then _ else _) = _
        rw [dite_eq_right ht.not_ge, dite_eq_right ht.not_ge,
          ← T_A.duhamel_sub hfU.continuousOn hfV.continuousOn, sub_self, T_A.duhamel_apply,
          ContinuousLinearMap.map_zero, zero_add]
        rfl
      rw [hval]
      have hint_norm : IntegrableOn
          (fun s ↦ ‖T_A.realOperator ((t : ℝ) - s) (fU s - fV s)‖) (Set.Ioc 0 (t : ℝ)) volume := by
        have hc : ContinuousOn (fun s ↦ ‖T_A.realOperator ((t : ℝ) - s) (fU s - fV s)‖)
            (Set.Icc 0 (t : ℝ)) :=
          (T_A.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
            (hfU.sub hfV).continuousOn).norm
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hint_rhs : IntegrableOn
          (fun s : ℝ ↦ K * ((K * s) ^ n / n.factorial * ‖u - v‖)) (Set.Ioc 0 (t : ℝ)) volume :=
        ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hpoint : ∀ s ∈ Set.Ioc 0 (t : ℝ),
          ‖T_A.realOperator ((t : ℝ) - s) (fU s - fV s)‖ ≤
            K * ((K * s) ^ n / n.factorial * ‖u - v‖) := by
        intro s hs
        have hsT : s ≤ T := hs.2.trans t.2.2
        have hTA_le : ‖T_A.realOperator ((t : ℝ) - s)‖ ≤ M * Real.exp (max ω 0 * T) :=
          hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2)
            (by linarith [hs.1, t.2.2])
        have hsup_le : ⨆ r : Set.Icc (-τ) s,
            ‖U ⟨(r : ℝ), ⟨r.2.1, r.2.2.trans hsT⟩⟩ - V ⟨(r : ℝ), ⟨r.2.1, r.2.2.trans hsT⟩⟩‖ ≤
              (K * s) ^ n / n.factorial * ‖u - v‖ := by
          have : Nonempty (Set.Icc (-τ) s) := ⟨⟨-τ, ⟨le_rfl, by linarith [hs.1]⟩⟩⟩
          refine ciSup_le fun r ↦ ?_
          refine (ih ⟨(r : ℝ), ⟨r.2.1, r.2.2.trans hsT⟩⟩).trans ?_
          have hmr : max (r : ℝ) 0 ≤ s := max_le r.2.2 hs.1.le
          gcongr
        have hf_le : ‖fU s - fV s‖ ≤ ‖B‖ * ((K * s) ^ n / n.factorial * ‖u - v‖) := by
          change ‖B _ - B _‖ ≤ _
          rw [← map_sub]
          exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((norm_clampedHistorySegment_sub_le hτ hT U V hs.1.le hsT).trans hsup_le)
            (norm_nonneg B))
        calc ‖T_A.realOperator ((t : ℝ) - s) (fU s - fV s)‖
            ≤ ‖T_A.realOperator ((t : ℝ) - s)‖ * ‖fU s - fV s‖ :=
              (T_A.realOperator ((t : ℝ) - s)).le_opNorm _
          _ ≤ (M * Real.exp (max ω 0 * T)) * (‖B‖ * ((K * s) ^ n / n.factorial * ‖u - v‖)) :=
              mul_le_mul hTA_le hf_le (norm_nonneg _)
                (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _))
          _ = K * ((K * s) ^ n / n.factorial * ‖u - v‖) := by dsimp only [K]; ring
      calc ‖∫ s in Set.Ioc 0 (t : ℝ), T_A.realOperator ((t : ℝ) - s) (fU s - fV s)‖
          ≤ ∫ s in Set.Ioc 0 (t : ℝ), ‖T_A.realOperator ((t : ℝ) - s) (fU s - fV s)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc 0 (t : ℝ), K * ((K * s) ^ n / n.factorial * ‖u - v‖) :=
            setIntegral_mono_on hint_norm hint_rhs measurableSet_Ioc hpoint
        _ = ∫ s in (0 : ℝ)..(t : ℝ), K * ((K * s) ^ n / n.factorial * ‖u - v‖) :=
            (intervalIntegral.integral_of_le ht.le).symm
        _ = (K * (t : ℝ)) ^ (n + 1) / (n + 1).factorial * ‖u - v‖ := by
            have hpull : (fun s : ℝ ↦ K * ((K * s) ^ n / n.factorial * ‖u - v‖)) =
                fun s : ℝ ↦ (K ^ (n + 1) * ‖u - v‖ / n.factorial) * s ^ n := by
              ext s; rw [mul_pow, pow_succ]; ring
            rw [hpull, intervalIntegral.integral_const_mul, integral_pow,
              zero_pow n.succ_ne_zero, sub_zero, Nat.factorial_succ]
            push_cast
            have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
            have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp
            ring

theorem existsUnique_fixedPt_fdePicardMap (T_A : StronglyContinuousSemigroup X)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X)
    (φ : C(Set.Icc (-τ) 0, X)) :
    ∃! u : C(Set.Icc (-τ) T, X), fdePicardMap T_A hτ hT B φ u = u := by
  obtain ⟨ω, M, hb⟩ := T_A.existsGrowthBound
  let K : ℝ := M * Real.exp (max ω 0 * T) * ‖B‖
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)) (norm_nonneg B)
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (K * T)).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have hKT_nn : 0 ≤ (K * T) ^ n / n.factorial := by positivity
  have hC : ContractingWith ((K * T) ^ n / n.factorial).toNNReal
      (fdePicardMap T_A hτ hT B φ)^[n] := by
    refine ⟨Real.toNNReal_lt_one.mpr hn, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Real.coe_toNNReal _ hKT_nn, dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    refine (dist_iterate_fdePicardMap_le T_A hτ hT B φ hb n u v t).trans ?_
    have hmax_le : max (t : ℝ) 0 ≤ T := max_le t.2.2 hT
    gcongr
  refine ⟨hC.fixedPoint ((fdePicardMap T_A hτ hT B φ)^[n]), hC.isFixedPt_fixedPoint_iterate, ?_⟩
  intro v hv
  have hvn : Function.IsFixedPt ((fdePicardMap T_A hτ hT B φ)^[n]) v :=
    Function.IsFixedPt.iterate hv n
  exact hC.fixedPoint_unique hvn

private theorem fdePicardMap_fixedPt_restrict_eq (T_A : StronglyContinuousSemigroup X)
    {τ T₁ T₂ : ℝ} (hτ : 0 ≤ τ) (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ : C(Set.Icc (-τ) 0, X))
    {u₁ : C(Set.Icc (-τ) T₁, X)} (hu₁ : fdePicardMap T_A hτ hT₁ B φ u₁ = u₁)
    {u₂ : C(Set.Icc (-τ) T₂, X)} (hu₂ : fdePicardMap T_A hτ (hT₁.trans hT₁₂) B φ u₂ = u₂)
    (t : Set.Icc (-τ) T₁) :
    u₁ t = u₂ ⟨(t : ℝ), ⟨t.2.1, t.2.2.trans hT₁₂⟩⟩ := by
  let u₂_res : C(Set.Icc (-τ) T₁, X) :=
    { toFun := fun s ↦ u₂ ⟨(s : ℝ), ⟨s.2.1, s.2.2.trans hT₁₂⟩⟩
      continuous_toFun := u₂.continuous.comp (Continuous.subtype_mk continuous_subtype_val _) }
  suffices hfix : fdePicardMap T_A hτ hT₁ B φ u₂_res = u₂_res by
    have heq := (existsUnique_fixedPt_fdePicardMap T_A hτ hT₁ B φ).unique hu₁ hfix
    exact congrArg (fun f : C(Set.Icc (-τ) T₁, X) ↦ f t) heq
  ext s
  conv_rhs => change u₂ ⟨(s : ℝ), ⟨s.2.1, s.2.2.trans hT₁₂⟩⟩; rw [← hu₂]
  by_cases hs : (s : ℝ) ≤ 0
  · simp [fdePicardMap, hs]
  · push Not at hs
    simp only [fdePicardMap, ContinuousMap.coe_mk, dite_eq_right hs.not_ge, T_A.duhamel_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    congr 2
    ext θ
    rw [clampedHistorySegment_apply_of_nonneg _ hr.1.le,
      clampedHistorySegment_apply_of_nonneg _ hr.1.le]
    have hθ1 := θ.2.1
    have hθ2 := θ.2.2
    have hs2 := s.2.2
    have hm1 : r + (θ : ℝ) ∈ Set.Icc (-τ) T₁ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hm2 : r + (θ : ℝ) ∈ Set.Icc (-τ) T₂ := ⟨hm1.1, hm1.2.trans hT₁₂⟩
    rw [extendFromHorizon, extendFromHorizon,
      Set.IccExtend_of_mem _ u₂_res hm1, Set.IccExtend_of_mem _ u₂ hm2]
    rfl

/-- The unique global mild solution `u(t, φ)` of `u'(t) = A u(t) + B(u_t)`, `u_0 = φ`, defined for
all `t ∈ ℝ` (equal to `φ(-τ)` for `t < -τ`). -/
def abstractFdeSolution (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ : C(Set.Icc (-τ) 0, X)) (t : ℝ) : X :=
  if ht : t < -τ then
    φ ⟨-τ, ⟨le_rfl, neg_nonpos.mpr hτ⟩⟩
  else
    let T : ℝ := max t 0 + 1
    have hT : 0 ≤ T := by dsimp only [T]; positivity
    (existsUnique_fixedPt_fdePicardMap T_A hτ hT B φ).choose
      ⟨t, ⟨not_lt.mp ht, by dsimp only [T]; linarith [le_max_left t 0]⟩⟩

theorem abstractFdeSolution_eq_fixedPt (T_A : StronglyContinuousSemigroup X) {τ T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X)
    (φ : C(Set.Icc (-τ) 0, X)) {u : C(Set.Icc (-τ) T, X)}
    (hu : fdePicardMap T_A hτ hT B φ u = u) {t : ℝ} (ht : t ∈ Set.Icc (-τ) T) :
    abstractFdeSolution T_A hτ B φ t = u ⟨t, ht⟩ := by
  rw [abstractFdeSolution, dite_eq_right (not_lt.mpr ht.1)]
  set T₁ : ℝ := max t 0 + 1
  have hT₁ : 0 ≤ T₁ := by dsimp only [T₁]; positivity
  set T₂ : ℝ := max T₁ T
  have hT₂ : 0 ≤ T₂ := hT₁.trans (le_max_left _ _)
  let u₁ := (existsUnique_fixedPt_fdePicardMap T_A hτ hT₁ B φ).choose
  have hu₁ := (existsUnique_fixedPt_fdePicardMap T_A hτ hT₁ B φ).choose_spec.1
  let u₂ := (existsUnique_fixedPt_fdePicardMap T_A hτ hT₂ B φ).choose
  have hu₂ := (existsUnique_fixedPt_fdePicardMap T_A hτ hT₂ B φ).choose_spec.1
  have h1 := fdePicardMap_fixedPt_restrict_eq T_A hτ hT₁ (le_max_left T₁ T) B φ hu₁ hu₂
    ⟨t, ⟨ht.1, by dsimp only [T₁]; linarith [le_max_left t 0]⟩⟩
  have h2 := fdePicardMap_fixedPt_restrict_eq T_A hτ hT (le_max_right T₁ T) B φ hu hu₂ ⟨t, ht⟩
  exact h1.trans h2.symm

theorem continuous_abstractFdeSolution (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ : C(Set.Icc (-τ) 0, X)) :
    Continuous (abstractFdeSolution T_A hτ B φ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀ < -τ
  · refine (continuousAt_const (y := φ ⟨-τ, ⟨le_rfl, neg_nonpos.mpr hτ⟩⟩)).congr ?_
    filter_upwards [Iio_mem_nhds ht₀] with t (ht : t < -τ)
    rw [abstractFdeSolution, dite_eq_left ht]
  · push Not at ht₀
    set T : ℝ := max t₀ 0 + 1
    have hT : 0 ≤ T := by dsimp only [T]; positivity
    set u := (existsUnique_fixedPt_fdePicardMap T_A hτ hT B φ).choose
    have hu : fdePicardMap T_A hτ hT B φ u = u :=
      (existsUnique_fixedPt_fdePicardMap T_A hτ hT B φ).choose_spec.1
    let g : ℝ → X := extendFromHorizon hτ hT u
    have hg_cont : Continuous g := u.continuous.Icc_extend'
    have ht₀_lt : t₀ < T := by linarith [le_max_left t₀ 0]
    by_cases hleft : -τ < t₀
    · refine hg_cont.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hleft ht₀_lt] with t ht
      have ht_mem : t ∈ Set.Icc (-τ) T := ⟨ht.1.le, ht.2.le⟩
      dsimp only [g, extendFromHorizon]
      rw [Set.IccExtend_of_mem _ u ht_mem, abstractFdeSolution_eq_fixedPt T_A hτ hT B φ hu ht_mem]
    · refine hg_cont.continuousAt.congr ?_
      filter_upwards [Iio_mem_nhds ht₀_lt] with t (ht : t < T)
      by_cases hlt : t < -τ
      · dsimp only [g, extendFromHorizon]
        rw [Set.IccExtend_of_le_left _ u hlt.le, abstractFdeSolution, dite_eq_left hlt]
        have h := congrArg (fun f : C(Set.Icc (-τ) T, X) ↦ f ⟨-τ, ⟨le_rfl, by linarith⟩⟩) hu.symm
        simpa [fdePicardMap, neg_nonpos.mpr hτ] using h
      · have ht_mem : t ∈ Set.Icc (-τ) T := ⟨not_lt.mp hlt, ht.le⟩
        dsimp only [g, extendFromHorizon]
        rw [Set.IccExtend_of_mem _ u ht_mem, abstractFdeSolution_eq_fixedPt T_A hτ hT B φ hu ht_mem]

@[simp, grind =]
theorem abstractFdeSolution_of_mem_Icc (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ : C(Set.Icc (-τ) 0, X)) (θ : Set.Icc (-τ) 0) :
    abstractFdeSolution T_A hτ B φ (θ : ℝ) = φ θ := by
  set u := (existsUnique_fixedPt_fdePicardMap T_A hτ le_rfl B φ).choose
  have hu : fdePicardMap T_A hτ le_rfl B φ u = u :=
    (existsUnique_fixedPt_fdePicardMap T_A hτ le_rfl B φ).choose_spec.1
  rw [abstractFdeSolution_eq_fixedPt T_A hτ le_rfl B φ hu θ.2]
  have h := congrArg (fun f : C(Set.Icc (-τ) 0, X) ↦ f θ) hu.symm
  simpa [fdePicardMap, θ.2.2] using h

theorem isAbstractFdeMildSolution_abstractFdeSolution (T_A : StronglyContinuousSemigroup X)
    {τ : ℝ} (hτ : 0 ≤ τ) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ : C(Set.Icc (-τ) 0, X)) :
    IsAbstractFdeMildSolution T_A hτ B φ (abstractFdeSolution T_A hτ B φ) := by
  have hu_cont : ContinuousOn (abstractFdeSolution T_A hτ B φ) (Set.Ici (-τ)) :=
    (continuous_abstractFdeSolution T_A hτ B φ).continuousOn
  refine ⟨hu_cont, abstractFdeSolution_of_mem_Icc T_A hτ B φ, fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    simpa [T_A.duhamel_zero_right] using
      abstractFdeSolution_of_mem_Icc T_A hτ B φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩
  · have ht_pos : 0 < t := ht.lt_of_ne' ht0
    set u := (existsUnique_fixedPt_fdePicardMap T_A hτ ht B φ).choose
    have hu : fdePicardMap T_A hτ ht B φ u = u :=
      (existsUnique_fixedPt_fdePicardMap T_A hτ ht B φ).choose_spec.1
    have ht_mem : t ∈ Set.Icc (-τ) t := ⟨by linarith, le_rfl⟩
    rw [abstractFdeSolution_eq_fixedPt T_A hτ ht B φ hu ht_mem]
    have hpt := congrArg (fun f : C(Set.Icc (-τ) t, X) ↦ f ⟨t, ht_mem⟩) hu.symm
    rw [hpt]
    simp only [fdePicardMap, ContinuousMap.coe_mk, dite_eq_right ht_pos.not_ge, T_A.duhamel_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    congr 2
    ext θ
    rw [clampedHistorySegment_apply_of_nonneg _ hs.1.le,
      clampedHistorySegment_apply_of_nonneg _ hs.1.le]
    have hθ1 := θ.2.1
    have hθ2 := θ.2.2
    have hms : s + (θ : ℝ) ∈ Set.Icc (-τ) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    dsimp only [extendFromHorizon]
    rw [Set.IccExtend_of_mem _ u hms, abstractFdeSolution_eq_fixedPt T_A hτ ht B φ hu hms]

/-- **Uniqueness of mild solutions**: any mild solution of `u'(t) = A u(t) + B(u_t)`, `u_0 = φ`,
coincides with `abstractFdeSolution T_A hτ B φ` on `[-τ, ∞)`. -/
theorem IsAbstractFdeMildSolution.eqOn_abstractFdeSolution {T_A : StronglyContinuousSemigroup X}
    {τ : ℝ} {hτ : 0 ≤ τ} {B : C(Set.Icc (-τ) 0, X) →L[ℝ] X} {φ : C(Set.Icc (-τ) 0, X)}
    {v : ℝ → X} (hv : IsAbstractFdeMildSolution T_A hτ B φ v) :
    Set.EqOn v (abstractFdeSolution T_A hτ B φ) (Set.Ici (-τ)) := by
  obtain ⟨hv_cont, hv_init, hv_duh⟩ := hv
  intro t ht
  set T : ℝ := max t 0
  have hT : 0 ≤ T := le_max_right t 0
  let v_res : C(Set.Icc (-τ) T, X) :=
    { toFun := fun s ↦ v (s : ℝ)
      continuous_toFun := hv_cont.comp_continuous continuous_subtype_val fun s ↦ s.2.1 }
  have hv_fix : fdePicardMap T_A hτ hT B φ v_res = v_res := by
    ext s
    by_cases hs : (s : ℝ) ≤ 0
    · simp only [fdePicardMap, ContinuousMap.coe_mk, dite_eq_left hs]
      exact (hv_init ⟨(s : ℝ), ⟨s.2.1, hs⟩⟩).symm
    · push Not at hs
      simp only [fdePicardMap, ContinuousMap.coe_mk, dite_eq_right hs.not_ge]
      change T_A.duhamel _ _ (s : ℝ) = v (s : ℝ)
      rw [hv_duh (s : ℝ) hs.le, T_A.duhamel_apply, T_A.duhamel_apply]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      congr 2
      ext θ
      rw [clampedHistorySegment_apply_of_nonneg _ hr.1.le,
        clampedHistorySegment_apply_of_nonneg _ hr.1.le]
      have hθ1 := θ.2.1
      have hθ2 := θ.2.2
      have hs2 := s.2.2
      have hmr : r + (θ : ℝ) ∈ Set.Icc (-τ) T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      dsimp only [extendFromHorizon]
      rw [Set.IccExtend_of_mem _ v_res hmr]
      rfl
  have ht_mem : t ∈ Set.Icc (-τ) T := ⟨ht, le_max_left t 0⟩
  exact (abstractFdeSolution_eq_fixedPt T_A hτ hT B φ hv_fix ht_mem).symm

end MildWellPosed

end AbstractFdeMild

end Papers.arxiv_2302_12613

end
