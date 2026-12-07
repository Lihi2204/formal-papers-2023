module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert L. Strawderman, Benjamin R. Baer,
   "On the Role of Volterra Integral Equations in Self-Consistent, Product-Limit, Inverse
   Probability of Censoring Weighted, and Redistribution-to-the-Right Estimators for the
   Survival Function", arXiv:2301.09020 (v4), https://arxiv.org/abs/2301.09020. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.CompetingRisks
public import PaperLib.Statistics.Survival.KaplanMeier.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Separation.Hausdorff

/-!
# Efron's Self-Consistency Equation and Rogers Convergence

Formalization under standard Lean axioms of Section 2.1 of
Robert L. Strawderman and Benjamin R. Baer, *On the Role of Volterra Integral Equations in
Self-Consistent, Product-Limit, Inverse Probability of Censoring Weighted, and
Redistribution-to-the-Right Estimators for the Survival Function* (`arXiv:2301.09020v4`).

## Main declarations

- `Papers.arxiv_2301_09020.efronPhi`: Efron's self-consistency kernel
  $\phi_{S(\cdot)}(t; x, d) = \mathbf{1}_{x > t} + (1 - d)\mathbf{1}_{x \le t} S(t) / S(x)$
  (under `0 / 0 = 0`), together with measurability, bounds, and monotonicity.
- `Papers.arxiv_2301_09020.efronPhi_ae_eq_condExp` and
  `Papers.arxiv_2301_09020.integral_efronPhi_eq_survivalFun`: conditional expectation identity
  identifying $\phi_{S(\cdot)}(t; X, D)$ with $P[T > t \mid X, D]$ and its expectation with $S(t)$
  under independent censoring, holding unconditionally (strictly generalizing the paper's positive
  denominator probability hypothesis $P\{S(U) > 0\} > 0$).
- `Papers.arxiv_2301_09020.naiveSurvival` and `Papers.arxiv_2301_09020.posNaiveSet`:
  the naive estimator $\widehat{S}_0(t) = n^{-1} \sum_{i} \mathbf{1}_{X_i > t}$, its support
  $\mathcal{D}_0 = \{t \ge 0 : \widehat{S}_0(t) > 0\}$, right-continuity, left limit, and relation
  to `ProbabilityTheory.atRiskCount`.
- `Papers.arxiv_2301_09020.iterScheme`, `Papers.arxiv_2301_09020.IsSelfConsistent`,
  `Papers.arxiv_2301_09020.IsLeftSelfConsistent`, and
  `Papers.arxiv_2301_09020.selfConsistentSurvival`: Efron's iterative scheme $\widehat{S}_k$,
  right-continuous and left-continuous self-consistency equations, Rogers (1980) pointwise
  convergence `tendsto_iterScheme`, and verification that `selfConsistentSurvival` solves the
  self-consistency equation everywhere on $\mathbb{R}$.

## Source correspondence

Cited from compiled `main.tex` (`arXiv:2301.09020v4`):
- Section 2.1: overall subsection scope.
- Eq. (1): `efronPhi`, `efronPhi_ae_eq_condExp`, `integral_efronPhi_eq_survivalFun`.
- Eq. (2): `naiveSurvival`, `posNaiveSet`, `iterScheme`, `tendsto_iterScheme`.
- Eq. (3): `IsSelfConsistent`, `selfConsistentSurvival`,
  `isSelfConsistent_selfConsistentSurvival`,
  `selfConsistentSurvival_eq_zero_of_naiveSurvival_eq_zero`, `isSelfConsistent_at_zero`.
- Left-continuous Remark following Eq. (3): `IsLeftSelfConsistent`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2301_09020

private lemma tendsto_sum_univ {α β : Type*} [Fintype α] {l : Filter β}
    {f : α → β → ℝ} {g : α → ℝ} (hf : ∀ a, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun b ↦ ∑ a : α, f a b) l (𝓝 (∑ a : α, g a)) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

/-! ### Efron's kernel and conditional expectation under independent censoring -/

section EfronPhi

/-- Efron's self-consistency kernel
$\phi_{S(\cdot)}(t; x, d) = \mathbf{1}_{x > t} + (1 - d)\mathbf{1}_{x \le t} S(t) / S(x)$,
using Lean's totalized division `0 / 0 = 0`. -/
noncomputable def efronPhi (S : ℝ → ℝ) (t x : ℝ) (d : Bool) : ℝ :=
  if t < x then 1 else if d then 0 else S t / S x

/-- Definitional expansion of `efronPhi`. -/
theorem efronPhi_def (S : ℝ → ℝ) (t x : ℝ) (d : Bool) :
    efronPhi S t x d = if t < x then 1 else if d then 0 else S t / S x := by rfl

/-- When `t < x`, Efron's kernel evaluates to `1`. -/
@[simp, grind =]
theorem efronPhi_of_lt (S : ℝ → ℝ) {t x : ℝ} (h : t < x) (d : Bool) :
    efronPhi S t x d = 1 := by
  rw [efronPhi_def]
  simp [h]

/-- When `x ≤ t` and `d = true` (uncensored failure at or before `t`), `efronPhi` vanishes. -/
theorem efronPhi_true_of_le (S : ℝ → ℝ) {t x : ℝ} (h : x ≤ t) :
    efronPhi S t x true = 0 := by
  rw [efronPhi_def]
  simp [not_lt_of_ge h]

/-- When `x ≤ t` and `d = false` (censored observation at or before `t`), `efronPhi` equals
`S t / S x`. -/
theorem efronPhi_false_of_le (S : ℝ → ℝ) {t x : ℝ} (h : x ≤ t) :
    efronPhi S t x false = S t / S x := by
  rw [efronPhi_def]
  simp [not_lt_of_ge h]

/-- Indicator decomposition of Efron's kernel into `Set.Ioi t` and `Set.Iic t`. -/
theorem efronPhi_eq_indicator (S : ℝ → ℝ) (t x : ℝ) (d : Bool) :
    efronPhi S t x d =
      (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) x +
        if d = false then (Set.Iic t).indicator (fun u ↦ S t / S u) x else 0 := by
  by_cases htx : t < x
  · rw [efronPhi_of_lt _ htx, Set.indicator_of_mem htx,
      Set.indicator_of_notMem (Set.notMem_Iic.mpr htx)]
    simp
  · have hle : x ≤ t := not_lt.mp htx
    rw [Set.indicator_of_notMem htx, Set.indicator_of_mem hle, zero_add]
    cases d
    · rw [efronPhi_false_of_le _ hle]
      simp
    · rw [efronPhi_true_of_le _ hle]
      simp

/-- Measurability of `ω ↦ efronPhi S t (X ω) (D ω)` when `S`, `X`, and `D` are measurable. -/
@[fun_prop]
theorem measurable_efronPhi {Ω : Type*} [MeasurableSpace Ω] {S : ℝ → ℝ}
    (hS : Measurable S) (t : ℝ) {X : Ω → ℝ} {D : Ω → Bool}
    (hX : Measurable X) (hD : Measurable D) :
    Measurable (fun ω ↦ efronPhi S t (X ω) (D ω)) := by
  simp_rw [efronPhi_def]
  refine Measurable.ite (measurableSet_lt measurable_const hX) measurable_const ?_
  refine Measurable.ite (hD (MeasurableSet.singleton true)) measurable_const ?_
  exact measurable_const.div (hS.comp hX)

/-- Efron's kernel is nonnegative whenever `S` is everywhere nonnegative. -/
theorem efronPhi_nonneg {S : ℝ → ℝ} (hS : ∀ u, 0 ≤ S u) (t x : ℝ) (d : Bool) :
    0 ≤ efronPhi S t x d := by
  rw [efronPhi_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (hS t) (hS x)

/-- Efron's kernel is bounded above by `1` whenever `S` is antitone and nonnegative. -/
theorem efronPhi_le_one {S : ℝ → ℝ} (hS_anti : Antitone S) (hS_nn : ∀ u, 0 ≤ S u)
    (t x : ℝ) (d : Bool) : efronPhi S t x d ≤ 1 := by
  rw [efronPhi_def]
  split_ifs with htx hd
  · exact le_rfl
  · exact zero_le_one
  · have hle : x ≤ t := not_lt.mp htx
    rcases (hS_nn x).eq_or_lt with hx0 | hxpos
    · rw [← hx0, div_zero]
      exact zero_le_one
    · exact (div_le_one hxpos).mpr (hS_anti hle)

/-- For fixed `(x, d)` and antitone nonnegative `S`, `t ↦ efronPhi S t x d` is antitone. -/
theorem antitone_efronPhi {S : ℝ → ℝ} (hS_anti : Antitone S) (hS_nn : ∀ u, 0 ≤ S u)
    (x : ℝ) (d : Bool) : Antitone (fun t ↦ efronPhi S t x d) := by
  intro t₁ t₂ hle
  dsimp only
  by_cases ht₂ : t₂ < x
  · rw [efronPhi_of_lt S ht₂ d, efronPhi_of_lt S (hle.trans_lt ht₂) d]
  · have hxt₂ : x ≤ t₂ := not_lt.mp ht₂
    by_cases ht₁ : t₁ < x
    · rw [efronPhi_of_lt S ht₁ d]
      exact efronPhi_le_one hS_anti hS_nn t₂ x d
    · have hxt₁ : x ≤ t₁ := not_lt.mp ht₁
      cases d
      · rw [efronPhi_false_of_le S hxt₂, efronPhi_false_of_le S hxt₁]
        exact div_le_div_of_nonneg_right (hS_anti hle) (hS_nn x)
      · rw [efronPhi_true_of_le S hxt₂, efronPhi_true_of_le S hxt₁]

private lemma efronPhi_prod_integral_eq {μT : Measure ℝ} [IsProbabilityMeasure μT]
    (t : ℝ) (B : Set (ℝ × Bool)) (u : ℝ) :
    ∫ τ, B.indicator (fun q ↦ efronPhi (survivalFun μT) t q.1 q.2)
        (min τ u, decide (τ ≤ u)) ∂μT =
      ∫ τ, B.indicator (fun _ ↦ (1 : ℝ)) (min τ u, decide (τ ≤ u)) *
        (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) τ ∂μT := by
  let S : ℝ → ℝ := survivalFun μT
  by_cases hBu : (u, false) ∈ B ∧ u ≤ t
  · rcases hBu with ⟨hB_mem, hut⟩
    have hL : (fun τ ↦ B.indicator (fun q ↦ efronPhi S t q.1 q.2)
        (min τ u, decide (τ ≤ u))) =
        (Set.Ioi u).indicator (fun _ ↦ S t / S u) := by
      ext τ
      by_cases hτu : u < τ
      · have hpair : (min τ u, decide (τ ≤ u)) = (u, false) :=
          Prod.ext (min_eq_right hτu.le) (decide_eq_false (not_le.mpr hτu))
        rw [Set.indicator_of_mem (s := Set.Ioi u) hτu, hpair,
          Set.indicator_of_mem (s := B) hB_mem]
        exact efronPhi_false_of_le S hut
      · have hle : τ ≤ u := not_lt.mp hτu
        have hpair : (min τ u, decide (τ ≤ u)) = (τ, true) :=
          Prod.ext (min_eq_left hle) (decide_eq_true hle)
        rw [Set.indicator_of_notMem (s := Set.Ioi u) hτu, hpair]
        by_cases hmem : (τ, true) ∈ B
        · rw [Set.indicator_of_mem (s := B) hmem]
          exact efronPhi_true_of_le S (hle.trans hut)
        · rw [Set.indicator_of_notMem (s := B) hmem]
    have hR : (fun τ ↦ B.indicator (fun _ ↦ (1 : ℝ)) (min τ u, decide (τ ≤ u)) *
        (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) τ) =
        (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) := by
      ext τ
      by_cases htτ : t < τ
      · have huτ : u < τ := hut.trans_lt htτ
        have hpair : (min τ u, decide (τ ≤ u)) = (u, false) :=
          Prod.ext (min_eq_right huτ.le) (decide_eq_false (not_le.mpr huτ))
        rw [Set.indicator_of_mem (s := Set.Ioi t) htτ, hpair,
          Set.indicator_of_mem (s := B) hB_mem, one_mul]
      · rw [Set.indicator_of_notMem (s := Set.Ioi t) htτ, mul_zero]
    rw [hL, hR, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
      ← survivalFun_eq_measureReal_Ioi μT u, ← survivalFun_eq_measureReal_Ioi μT t]
    rcases (survivalFun_nonneg μT u).eq_or_lt with hu0 | hupos
    · have ht0 : S t = 0 :=
        le_antisymm ((antitone_survivalFun μT hut).trans hu0.symm.le) (survivalFun_nonneg μT t)
      have hSu0 : S u = 0 := hu0.symm
      change S u * (S t / S u) = S t
      rw [hSu0, zero_mul, ht0]
    · change S u * (S t / S u) = S t
      exact mul_div_cancel₀ (S t) hupos.ne'
  · congr 1
    ext τ
    by_cases hτu : u < τ
    · have hpair : (min τ u, decide (τ ≤ u)) = (u, false) :=
        Prod.ext (min_eq_right hτu.le) (decide_eq_false (not_le.mpr hτu))
      rw [hpair]
      rcases not_and_or.mp hBu with hnotB | hnotle
      · rw [Set.indicator_of_notMem (s := B) hnotB, Set.indicator_of_notMem (s := B) hnotB,
          zero_mul]
      · have htu : t < u := lt_of_not_ge hnotle
        have htτ : t < τ := htu.trans hτu
        by_cases hmem : (u, false) ∈ B
        · rw [Set.indicator_of_mem (s := B) hmem, Set.indicator_of_mem (s := B) hmem, one_mul,
            Set.indicator_of_mem (s := Set.Ioi t) htτ, efronPhi_of_lt S htu false]
        · rw [Set.indicator_of_notMem (s := B) hmem, Set.indicator_of_notMem (s := B) hmem,
            zero_mul]
    · have hle : τ ≤ u := not_lt.mp hτu
      have hpair : (min τ u, decide (τ ≤ u)) = (τ, true) :=
        Prod.ext (min_eq_left hle) (decide_eq_true hle)
      rw [hpair]
      by_cases hmem : (τ, true) ∈ B
      · rw [Set.indicator_of_mem (s := B) hmem, Set.indicator_of_mem (s := B) hmem, one_mul]
        by_cases hlt : t < τ
        · rw [Set.indicator_of_mem (s := Set.Ioi t) hlt, efronPhi_of_lt S hlt true]
        · rw [Set.indicator_of_notMem (s := Set.Ioi t) hlt,
            efronPhi_true_of_le S (not_lt.mp hlt)]
      · rw [Set.indicator_of_notMem (s := B) hmem, Set.indicator_of_notMem (s := B) hmem,
          zero_mul]

/-- Conditional expectation identity for Efron's kernel under independent right censoring:
`efronPhi (survivalFun (P.map T)) t (censoredTime T U ω) (eventIndicator T U ω)` is a version
of `P[fun ω ↦ if t < T ω then 1 else 0 | comap (censoredObs T U) _]`. This holds unconditionally,
strictly generalizing the paper's `P{S(U) > 0} > 0` condition because `survivalFun (P.map T)` is
antitone and nonnegative. -/
theorem efronPhi_ae_eq_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T U : Ω → ℝ} (hT : Measurable T) (hU : Measurable U)
    (hTU : IndepFun T U P) (t : ℝ) :
    (fun ω ↦ efronPhi (survivalFun (P.map T)) t
      (censoredTime T U ω) (eventIndicator T U ω)) =ᵐ[P]
      P[fun ω ↦ if t < T ω then (1 : ℝ) else 0 |
        MeasurableSpace.comap (censoredObs T U) inferInstance] := by
  let S : ℝ → ℝ := survivalFun (P.map T)
  let g : Ω → ℝ := fun ω ↦ efronPhi S t (censoredTime T U ω) (eventIndicator T U ω)
  let f : Ω → ℝ := fun ω ↦ if t < T ω then (1 : ℝ) else 0
  have hm : MeasurableSpace.comap (censoredObs T U) inferInstance ≤ mΩ :=
    (measurable_censoredObs hT hU).comap_le
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const hT) measurable_const measurable_const
  have hf_int : Integrable f P := by
    refine (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    change ‖if t < T ω then (1 : ℝ) else 0‖ ≤ 1
    split_ifs <;> norm_num
  have hg_m : @Measurable Ω ℝ (MeasurableSpace.comap (censoredObs T U) inferInstance) _ g := by
    have hpair : Measurable (fun p : ℝ × Bool ↦ efronPhi S t p.1 p.2) :=
      measurable_efronPhi (measurable_survivalFun (P.map T)) t measurable_fst measurable_snd
    have hg_eq : g = (fun p : ℝ × Bool ↦ efronPhi S t p.1 p.2) ∘ censoredObs T U := by
      ext ω
      simp only [g, Function.comp_apply, fst_censoredObs, snd_censoredObs]
    rw [hg_eq]
    exact Measurable.comp (mα := MeasurableSpace.comap (censoredObs T U) inferInstance)
      hpair (comap_measurable (censoredObs T U))
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap (censoredObs T U) inferInstance] g :=
    Measurable.stronglyMeasurable (mα := MeasurableSpace.comap (censoredObs T U) inferInstance) hg_m
  have hg_meas : Measurable g := hg_m.mono hm le_rfl
  have hg_int : Integrable g P := by
    refine (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (efronPhi_nonneg (survivalFun_nonneg _) _ _ _)]
    exact efronPhi_le_one (antitone_survivalFun _) (survivalFun_nonneg _) _ _ _
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun s _ _ ↦ hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable
  intro s hs _
  rw [MeasurableSpace.measurableSet_comap] at hs
  rcases hs with ⟨B, hB, rfl⟩
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    B.indicator (fun q ↦ efronPhi S t q.1 q.2) (censoredObs Prod.fst Prod.snd p)
  let Ψ : ℝ × ℝ → ℝ := fun p ↦
    B.indicator (fun _ ↦ (1 : ℝ)) (censoredObs Prod.fst Prod.snd p) *
      (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) p.1
  have hobs_meas : Measurable (censoredObs (Prod.fst : ℝ × ℝ → ℝ) Prod.snd) :=
    measurable_censoredObs measurable_fst measurable_snd
  have hΦ_meas : Measurable Φ :=
    (measurable_efronPhi (measurable_survivalFun _) t measurable_fst measurable_snd).indicator
      hB |>.comp hobs_meas
  have hΨ_meas : Measurable Ψ :=
    ((measurable_const.indicator hB).comp hobs_meas).mul
      (measurable_const.indicator (measurableSet_Ioi.preimage measurable_fst))
  have hprod : P.map (fun ω ↦ (T ω, U ω)) = (P.map T).prod (P.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable hU.aemeasurable).mp hTU
  have hΦ_int : Integrable Φ ((P.map T).prod (P.map U)) := by
    refine (integrable_const (1 : ℝ)).mono' hΦ_meas.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [Φ]
    by_cases hmem : censoredObs Prod.fst Prod.snd p ∈ B
    · rw [Set.indicator_of_mem hmem,
        Real.norm_of_nonneg (efronPhi_nonneg (survivalFun_nonneg _) _ _ _)]
      exact efronPhi_le_one (antitone_survivalFun _) (survivalFun_nonneg _) _ _ _
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact zero_le_one
  have hΨ_int : Integrable Ψ ((P.map T).prod (P.map U)) := by
    refine (integrable_const (1 : ℝ)).mono' hΨ_meas.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [Ψ]
    by_cases hmem : censoredObs Prod.fst Prod.snd p ∈ B
    · rw [Set.indicator_of_mem (s := B) hmem, one_mul]
      by_cases htp : t < p.1
      · rw [Set.indicator_of_mem (s := Set.Ioi t) htp, norm_one]
      · rw [Set.indicator_of_notMem (s := Set.Ioi t) htp, norm_zero]; exact zero_le_one
    · rw [Set.indicator_of_notMem (s := B) hmem, zero_mul, norm_zero]; exact zero_le_one
  have hpre_meas : MeasurableSet (censoredObs T U ⁻¹' B) :=
    (measurable_censoredObs hT hU) hB
  have hobs_eq : ∀ ω, censoredObs Prod.fst Prod.snd (T ω, U ω) = censoredObs T U ω := by
    intro ω
    simp only [censoredObs_apply, censoredTime_apply, eventIndicator_apply]
  have hLHS_eq : (∫ ω in censoredObs T U ⁻¹' B, g ω ∂P) =
      ∫ p, Φ p ∂((P.map T).prod (P.map U)) := by
    rw [← integral_indicator hpre_meas, ← hprod,
      integral_map (hT.prodMk hU).aemeasurable hΦ_meas.aestronglyMeasurable]
    congr 1
    ext ω
    dsimp only [Φ]
    rw [hobs_eq ω]
    by_cases hmem : censoredObs T U ω ∈ B
    · rw [Set.indicator_of_mem (s := censoredObs T U ⁻¹' B) hmem,
        Set.indicator_of_mem (s := B) hmem]
      simp only [g, fst_censoredObs, snd_censoredObs]
    · rw [Set.indicator_of_notMem (s := censoredObs T U ⁻¹' B) hmem,
        Set.indicator_of_notMem (s := B) hmem]
  have hRHS_eq : (∫ ω in censoredObs T U ⁻¹' B, f ω ∂P) =
      ∫ p, Ψ p ∂((P.map T).prod (P.map U)) := by
    rw [← integral_indicator hpre_meas, ← hprod,
      integral_map (hT.prodMk hU).aemeasurable hΨ_meas.aestronglyMeasurable]
    congr 1
    ext ω
    dsimp only [Ψ, f]
    rw [hobs_eq ω]
    by_cases hmem : censoredObs T U ω ∈ B
    · rw [Set.indicator_of_mem (s := censoredObs T U ⁻¹' B) hmem,
        Set.indicator_of_mem (s := B) hmem, one_mul]
      by_cases htω : t < T ω
      · rw [Set.indicator_of_mem (s := Set.Ioi t) htω]; simp [htω]
      · rw [Set.indicator_of_notMem (s := Set.Ioi t) htω]; simp [htω]
    · rw [Set.indicator_of_notMem (s := censoredObs T U ⁻¹' B) hmem,
        Set.indicator_of_notMem (s := B) hmem, zero_mul]
  rw [hLHS_eq, hRHS_eq, integral_prod_symm Φ hΦ_int, integral_prod_symm Ψ hΨ_int]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hΦ_simp : (fun τ ↦ Φ (τ, u)) = fun τ ↦
      B.indicator (fun q ↦ efronPhi S t q.1 q.2) (min τ u, decide (τ ≤ u)) := by
    ext τ
    simp only [Φ, censoredObs_apply, censoredTime_apply, eventIndicator_apply]
  have hΨ_simp : (fun τ ↦ Ψ (τ, u)) = fun τ ↦
      B.indicator (fun _ ↦ (1 : ℝ)) (min τ u, decide (τ ≤ u)) *
        (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) τ := by
    ext τ
    simp only [Ψ, censoredObs_apply, censoredTime_apply, eventIndicator_apply]
  rw [hΦ_simp, hΨ_simp]
  exact efronPhi_prod_integral_eq t B u

/-- Expectation identity for Efron's kernel under independent right censoring:
$\mathbb{E}[\phi_{S(\cdot)}(t; X, D)] = S(t)$. -/
theorem integral_efronPhi_eq_survivalFun {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T U : Ω → ℝ} (hT : Measurable T) (hU : Measurable U)
    (hTU : IndepFun T U P) (t : ℝ) :
    ∫ ω, efronPhi (survivalFun (P.map T)) t (censoredTime T U ω) (eventIndicator T U ω) ∂P =
      survivalFun (P.map T) t := by
  classical
  have hm : MeasurableSpace.comap (censoredObs T U) inferInstance ≤ mΩ :=
    (measurable_censoredObs hT hU).comap_le
  rw [integral_congr_ae (efronPhi_ae_eq_condExp P hT hU hTU t), integral_condExp hm]
  have hind : (fun ω ↦ if t < T ω then (1 : ℝ) else 0) =
      (T ⁻¹' Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : t < T ω
    · simp [h]
    · simp [h]
  rw [hind, integral_indicator_const (1 : ℝ) (hT measurableSet_Ioi), smul_eq_mul, mul_one,
    ← map_measureReal_apply hT measurableSet_Ioi, ← survivalFun_eq_measureReal_Ioi]

end EfronPhi

/-! ### Naive survival estimator, iterative scheme, and self-consistency -/

section NaiveAndIterScheme

variable {ι : Type*} [Fintype ι]

/-- The naive empirical survival estimator
$\widehat{S}_0(t) = n^{-1} \sum_{i} \mathbf{1}_{X_i > t}$. -/
noncomputable def naiveSurvival (X : ι → ℝ) (t : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if t < X i then 1 else 0

/-- Definitional expansion of `naiveSurvival`. -/
theorem naiveSurvival_def (X : ι → ℝ) (t : ℝ) :
    naiveSurvival X t = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if t < X i then 1 else 0 := by rfl

/-- The naive survival estimator is everywhere nonnegative. -/
theorem naiveSurvival_nonneg (X : ι → ℝ) (t : ℝ) : 0 ≤ naiveSurvival X t := by
  rw [naiveSurvival_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

/-- The naive survival estimator is everywhere bounded above by `1`. -/
theorem naiveSurvival_le_one (X : ι → ℝ) (t : ℝ) : naiveSurvival X t ≤ 1 := by
  rw [naiveSurvival_def]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hc0 | hcpos
  · simp [hc0]
  · have hsum : ∑ i : ι, (if t < X i then (1 : ℝ) else 0) ≤ Fintype.card ι := by
      calc ∑ i : ι, (if t < X i then (1 : ℝ) else 0)
          ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
        _ = Fintype.card ι := by simp
    have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcpos
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (if t < X i then (1 : ℝ) else 0)
        ≤ (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hc_pos.ne'

/-- The naive survival estimator is antitone on `ℝ`. -/
theorem antitone_naiveSurvival (X : ι → ℝ) : Antitone (naiveSurvival X) := by
  intro t₁ t₂ hle
  rw [naiveSurvival_def, naiveSurvival_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  split_ifs with h₂ h₁
  · exact le_rfl
  · exact absurd (hle.trans_lt h₂) h₁
  · exact zero_le_one
  · exact le_rfl

/-- Right-continuity of `naiveSurvival X` at every point `t : ℝ`. -/
theorem rightContinuous_naiveSurvival (X : ι → ℝ) (t : ℝ) :
    ContinuousWithinAt (naiveSurvival X) (Set.Ici t) t := by
  rw [ContinuousWithinAt]
  have hfun : naiveSurvival X =
      fun s ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if s < X i then 1 else 0 := by
    ext s; rw [naiveSurvival_def]
  rw [hfun]
  refine tendsto_const_nhds.mul (tendsto_sum_univ fun i ↦ ?_)
  by_cases hti : t < X i
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsGE hti] with s hs
    simp [hti, hs.2]
  · have hle : X i ≤ t := not_lt.mp hti
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    simp [hti, not_lt.mpr (hle.trans hs)]

/-- Strictly predictable left limit of `naiveSurvival X` along `𝓝[<] t`, equal to
`atRiskCount X t / Fintype.card ι`. -/
theorem tendsto_naiveSurvival_nhdsLT (X : ι → ℝ) (t : ℝ) :
    Tendsto (naiveSurvival X) (𝓝[<] t)
      (𝓝 ((atRiskCount X t : ℝ) / (Fintype.card ι : ℝ))) := by
  have hsum : (atRiskCount X t : ℝ) / (Fintype.card ι : ℝ) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if t ≤ X i then (1 : ℝ) else 0 := by
    rw [atRiskCount_def, Finset.sum_boole, div_eq_inv_mul]
  have hfun : naiveSurvival X =
      fun s ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if s < X i then 1 else 0 := by
    ext s; rw [naiveSurvival_def]
  rw [hsum, hfun]
  refine tendsto_const_nhds.mul (tendsto_sum_univ fun i ↦ ?_)
  by_cases hti : t ≤ X i
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    simp [hti, hs.trans_le hti]
  · have hlt : X i < t := not_le.mp hti
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
    simp [hti, not_lt.mpr hs.1.le]

/-- The left limit `leftLim (naiveSurvival X) t` equals `atRiskCount X t / Fintype.card ι`. -/
theorem leftLim_naiveSurvival (X : ι → ℝ) (t : ℝ) :
    leftLim (naiveSurvival X) t = (atRiskCount X t : ℝ) / (Fintype.card ι : ℝ) :=
  leftLim_eq_of_tendsto (tendsto_naiveSurvival_nhdsLT X t)

/-- When `ι` is nonempty and all observations are strictly positive, `naiveSurvival X 0 = 1`. -/
theorem naiveSurvival_zero_eq_one [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i) :
    naiveSurvival X 0 = 1 := by
  rw [naiveSurvival_def]
  have hsum : ∑ i : ι, (if (0 : ℝ) < X i then (1 : ℝ) else 0) = Fintype.card ι := by
    calc ∑ i : ι, (if (0 : ℝ) < X i then (1 : ℝ) else 0)
        = ∑ _i : ι, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
            split_ifs with h0
            · rfl
            · exact absurd (hX i) h0
      _ = Fintype.card ι := by simp
  rw [hsum]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Filter cardinality representation of `naiveSurvival`. -/
theorem naiveSurvival_eq_card_filter_gt (X : ι → ℝ) (t : ℝ) :
    naiveSurvival X t =
      ((Finset.univ.filter fun i ↦ t < X i).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [naiveSurvival_def, Finset.sum_boole, div_eq_inv_mul]

/-- Relation between `naiveSurvival X t` and `atRiskCount X t` subtracting ties at `t`. -/
theorem naiveSurvival_eq_atRiskCount_sub (X : ι → ℝ) (t : ℝ) :
    naiveSurvival X t =
      ((atRiskCount X t : ℝ) - ((Finset.univ.filter fun i ↦ X i = t).card : ℝ)) /
        (Fintype.card ι : ℝ) := by
  classical
  rw [naiveSurvival_eq_card_filter_gt, atRiskCount_def]
  have hpart : (Finset.univ.filter fun i ↦ t ≤ X i) =
      (Finset.univ.filter fun i ↦ t < X i) ∪ (Finset.univ.filter fun i ↦ X i = t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ h.lt_or_eq.imp id Eq.symm, fun h ↦ h.elim le_of_lt (fun heq ↦ heq ▸ le_rfl)⟩
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ t < X i)
      (Finset.univ.filter fun i ↦ X i = t) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [Finset.mem_filter] at hi₁ hi₂
    exact hi₁.2.ne' hi₂.2
  have hcard : (Finset.univ.filter fun i ↦ t ≤ X i).card =
      (Finset.univ.filter fun i ↦ t < X i).card + (Finset.univ.filter fun i ↦ X i = t).card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hcast : ((Finset.univ.filter fun i ↦ t ≤ X i).card : ℝ) =
      ((Finset.univ.filter fun i ↦ t < X i).card : ℝ) +
        ((Finset.univ.filter fun i ↦ X i = t).card : ℝ) := by
    exact_mod_cast hcard
  rw [hcast, add_sub_cancel_right]

/-- The support $\mathcal{D}_0 = \{t \ge 0 : \widehat{S}_0(t) > 0\}$ of the naive survival
estimator. -/
def posNaiveSet (X : ι → ℝ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ 0 < naiveSurvival X t}

/-- Definitional expansion of `posNaiveSet`. -/
theorem posNaiveSet_def (X : ι → ℝ) :
    posNaiveSet X = {t : ℝ | 0 ≤ t ∧ 0 < naiveSurvival X t} := by rfl

/-- Membership characterization for `posNaiveSet`. -/
@[simp, grind =]
theorem mem_posNaiveSet_iff (X : ι → ℝ) (t : ℝ) :
    t ∈ posNaiveSet X ↔ 0 ≤ t ∧ 0 < naiveSurvival X t := by rfl

/-- When `ι` is nonempty and all observations are strictly positive, `0 ∈ posNaiveSet X`. -/
theorem zero_mem_posNaiveSet [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i) :
    0 ∈ posNaiveSet X :=
  ⟨le_rfl, by rw [naiveSurvival_zero_eq_one hX]; exact zero_lt_one⟩

/-- Positivity of `naiveSurvival X t` is equivalent to `t < sup' X`. -/
theorem naiveSurvival_pos_iff_lt_sup' [Nonempty ι] (X : ι → ℝ) (t : ℝ) :
    0 < naiveSurvival X t ↔ t < Finset.univ.sup' Finset.univ_nonempty X := by
  rw [naiveSurvival_eq_card_filter_gt]
  have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_pos_iff_of_pos_right hc_pos, Nat.cast_pos, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter] at hi
    exact hi.2.trans_le (Finset.le_sup' X (Finset.mem_univ i))
  · intro hlt
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ hlt⟩⟩

/-- Exact interval characterization of `posNaiveSet X` as `[0, max_i X_i)`. -/
theorem mem_posNaiveSet_iff_lt_sup' [Nonempty ι] (X : ι → ℝ) (t : ℝ) :
    t ∈ posNaiveSet X ↔ 0 ≤ t ∧ t < Finset.univ.sup' Finset.univ_nonempty X := by
  rw [mem_posNaiveSet_iff, naiveSurvival_pos_iff_lt_sup']

/-- Efron's iterative self-consistency scheme $\widehat{S}_k(t)$ initialized at `naiveSurvival X`.
-/
noncomputable def iterScheme (X : ι → ℝ) (D : ι → Bool) : ℕ → ℝ → ℝ
  | 0, t => naiveSurvival X t
  | k + 1, t => (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, efronPhi (iterScheme X D k) t (X i) (D i)

/-- Base case `k = 0` of `iterScheme`. -/
theorem iterScheme_zero (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    iterScheme X D 0 t = naiveSurvival X t := by rfl

/-- Inductive step `k + 1` of `iterScheme`. -/
theorem iterScheme_succ (X : ι → ℝ) (D : ι → Bool) (k : ℕ) (t : ℝ) :
    iterScheme X D (k + 1) t =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, efronPhi (iterScheme X D k) t (X i) (D i) := by rfl

/-- Every iterate `iterScheme X D k` is everywhere nonnegative. -/
theorem iterScheme_nonneg (X : ι → ℝ) (D : ι → Bool) (k : ℕ) (t : ℝ) :
    0 ≤ iterScheme X D k t := by
  induction k generalizing t with
  | zero => exact naiveSurvival_nonneg X t
  | succ k ih =>
    rw [iterScheme_succ]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ efronPhi_nonneg ih t (X i) (D i))

/-- Every iterate `iterScheme X D k` is antitone on `ℝ`. -/
theorem antitone_iterScheme (X : ι → ℝ) (D : ι → Bool) (k : ℕ) :
    Antitone (iterScheme X D k) := by
  induction k with
  | zero => exact antitone_naiveSurvival X
  | succ k ih =>
    intro t₁ t₂ hle
    rw [iterScheme_succ, iterScheme_succ]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    exact antitone_efronPhi ih (iterScheme_nonneg X D k) (X i) (D i) hle

/-- Every iterate `iterScheme X D k` is everywhere bounded above by `1`. -/
theorem iterScheme_le_one (X : ι → ℝ) (D : ι → Bool) (k : ℕ) (t : ℝ) :
    iterScheme X D k t ≤ 1 := by
  cases k with
  | zero => exact naiveSurvival_le_one X t
  | succ k =>
    rw [iterScheme_succ]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hc0 | hcpos
    · simp [hc0]
    · have hsum : ∑ i : ι, efronPhi (iterScheme X D k) t (X i) (D i) ≤ Fintype.card ι := by
        calc ∑ i : ι, efronPhi (iterScheme X D k) t (X i) (D i)
            ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
              efronPhi_le_one (antitone_iterScheme X D k)
                (iterScheme_nonneg X D k) t (X i) (D i)
          _ = Fintype.card ι := by simp
      have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcpos
      calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, efronPhi (iterScheme X D k) t (X i) (D i)
          ≤ (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := inv_mul_cancel₀ hc_pos.ne'

/-- Every iterate `iterScheme X D k` dominates `naiveSurvival X`. -/
theorem naiveSurvival_le_iterScheme (X : ι → ℝ) (D : ι → Bool) (k : ℕ) (t : ℝ) :
    naiveSurvival X t ≤ iterScheme X D k t := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [naiveSurvival_def, iterScheme_succ]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    split_ifs with hti
    · rw [efronPhi_of_lt _ hti]
    · exact efronPhi_nonneg (iterScheme_nonneg X D k) t (X i) (D i)

private lemma forall_le_of_naiveSurvival_eq_zero {X : ι → ℝ} {t : ℝ}
    (hcpos : 0 < Fintype.card ι) (ht : naiveSurvival X t = 0) (i : ι) : X i ≤ t := by
  have hinv : (Fintype.card ι : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr hcpos).ne'
  have hsum0 : ∑ j : ι, (if t < X j then (1 : ℝ) else 0) = 0 := by
    have ht' := ht
    rw [naiveSurvival_def] at ht'
    exact (mul_eq_zero.mp ht').resolve_left hinv
  by_contra hlt
  have hti : t < X i := not_le.mp hlt
  have hpos : 0 < ∑ j : ι, (if t < X j then (1 : ℝ) else 0) :=
    Finset.sum_pos' (fun j _ ↦ by split_ifs <;> norm_num)
      ⟨i, Finset.mem_univ i, by simp [hti]⟩
  exact hpos.ne' hsum0

/-- Whenever `naiveSurvival X t = 0`, every iterate `iterScheme X D k t` remains `0`. -/
theorem iterScheme_eq_zero_of_naiveSurvival_eq_zero {X : ι → ℝ} (D : ι → Bool) {t : ℝ}
    (ht : naiveSurvival X t = 0) (k : ℕ) : iterScheme X D k t = 0 := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [iterScheme_succ]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hc0 | hcpos
    · simp [hc0]
    · have hle_all : ∀ i : ι, X i ≤ t := forall_le_of_naiveSurvival_eq_zero hcpos ht
      have hterm0 : ∀ i : ι, efronPhi (iterScheme X D k) t (X i) (D i) = 0 := by
        intro i
        cases hDi : D i
        · rw [efronPhi_false_of_le _ (hle_all i), ih, zero_div]
        · rw [efronPhi_true_of_le _ (hle_all i)]
      simp [hterm0]

/-- When `ι` is nonempty and all observations are strictly positive, `iterScheme X D k 0 = 1`. -/
theorem iterScheme_zero_eq_one [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (D : ι → Bool) (k : ℕ) : iterScheme X D k 0 = 1 :=
  le_antisymm (iterScheme_le_one X D k 0)
    (naiveSurvival_zero_eq_one hX ▸ naiveSurvival_le_iterScheme X D k 0)

/-- Right-continuous self-consistency fixed-point equation at `t` for a survival candidate `f`. -/
def IsSelfConsistent (X : ι → ℝ) (D : ι → Bool) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  f t = naiveSurvival X t +
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if D i = false ∧ X i ≤ t then f t / f (X i) else 0

/-- Definitional expansion of `IsSelfConsistent`. -/
theorem isSelfConsistent_def (X : ι → ℝ) (D : ι → Bool) (f : ℝ → ℝ) (t : ℝ) :
    IsSelfConsistent X D f t ↔
      f t = naiveSurvival X t +
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, if D i = false ∧ X i ≤ t then f t / f (X i) else 0 := by rfl

/-- Equivalence between `IsSelfConsistent` and the average of `efronPhi`. -/
theorem isSelfConsistent_iff_efronPhi (X : ι → ℝ) (D : ι → Bool) (f : ℝ → ℝ) (t : ℝ) :
    IsSelfConsistent X D f t ↔
      f t = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, efronPhi f t (X i) (D i) := by
  rw [isSelfConsistent_def, naiveSurvival_def, ← mul_add, ← Finset.sum_add_distrib]
  have hsum : ∑ i : ι,
      ((if t < X i then (1 : ℝ) else 0) +
        if D i = false ∧ X i ≤ t then f t / f (X i) else 0) =
      ∑ i : ι, efronPhi f t (X i) (D i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [efronPhi_def]
    by_cases htx : t < X i
    · have hnot : ¬ X i ≤ t := not_le.mpr htx
      simp [htx, hnot]
    · have hle : X i ≤ t := not_lt.mp htx
      cases hDi : D i <;> simp [htx, hle]
  rw [hsum]

/-- When `ι` is nonempty and all observations are strictly positive, self-consistency at `0`
characterizes `f 0 = 1`. -/
theorem isSelfConsistent_zero_iff [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (D : ι → Bool) (f : ℝ → ℝ) : IsSelfConsistent X D f 0 ↔ f 0 = 1 := by
  rw [isSelfConsistent_def, naiveSurvival_zero_eq_one hX]
  have hsum : ∑ i : ι, (if D i = false ∧ X i ≤ 0 then f 0 / f (X i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hcond : D i = false ∧ X i ≤ 0
    · exact absurd hcond.2 (not_le.mpr (hX i))
    · simp [hcond]
  rw [hsum, mul_zero, add_zero]

/-- When `ι` is nonempty and all observations are strictly positive, any self-consistent function at
`0` satisfies `f 0 = 1`. -/
theorem isSelfConsistent_at_zero [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (D : ι → Bool) {f : ℝ → ℝ} (hf : IsSelfConsistent X D f 0) : f 0 = 1 :=
  (isSelfConsistent_zero_iff hX D f).mp hf

/-- Any nonnegative function satisfying the self-consistency equation at `t` dominates
`naiveSurvival X t`. -/
theorem naiveSurvival_le_of_isSelfConsistent {X : ι → ℝ} {D : ι → Bool} {f : ℝ → ℝ}
    (hf_nn : ∀ u, 0 ≤ f u) {t : ℝ} (hSC : IsSelfConsistent X D f t) :
    naiveSurvival X t ≤ f t := by
  rw [isSelfConsistent_def] at hSC
  rw [hSC]
  refine le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_))
  split_ifs
  · exact div_nonneg (hf_nn t) (hf_nn (X i))
  · exact le_rfl

/-- Left-continuous self-consistency fixed-point equation at `t` for a survival candidate `f`. -/
def IsLeftSelfConsistent (X : ι → ℝ) (D : ι → Bool) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  leftLim f t = leftLim (naiveSurvival X) t +
    (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, if D i = false ∧ X i < t then leftLim f t / leftLim f (X i) else 0

/-- Definitional expansion of `IsLeftSelfConsistent`. -/
theorem isLeftSelfConsistent_def (X : ι → ℝ) (D : ι → Bool) (f : ℝ → ℝ) (t : ℝ) :
    IsLeftSelfConsistent X D f t ↔
      leftLim f t = leftLim (naiveSurvival X) t +
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι,
            if D i = false ∧ X i < t then leftLim f t / leftLim f (X i) else 0 := by rfl

/-- The self-consistent survival estimator $\widehat{S}_{\mathrm{SC}}(t)$ defined as the pointwise
limit of Efron's iterative scheme $\widehat{S}_k(t)$ as $k \to \infty$. -/
noncomputable def selfConsistentSurvival (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun k ↦ iterScheme X D k t)

/-- Definitional expansion of `selfConsistentSurvival`. -/
theorem selfConsistentSurvival_def (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    selfConsistentSurvival X D t =
      Filter.limUnder Filter.atTop (fun k ↦ iterScheme X D k t) := by rfl

end NaiveAndIterScheme

/-! ### Rogers convergence theorem and self-consistency fixed-point properties -/

section RogersConvergence

private lemma tendsto_of_succ_eq_add_mul {x c : ℕ → ℝ} {b c_inf : ℝ}
    (hb : 0 < b) (hx_nn : ∀ k, 0 ≤ x k) (hx_le : ∀ k, x k ≤ 1)
    (hc_nn : ∀ k, 0 ≤ c k) (hc_lim : Tendsto c atTop (𝓝 c_inf))
    (hrec : ∀ k, x (k + 1) = b + c k * x k) :
    c_inf < 1 ∧ Tendsto x atTop (𝓝 (b / (1 - c_inf))) := by
  have hc_inf_nn : 0 ≤ c_inf := ge_of_tendsto hc_lim (Eventually.of_forall hc_nn)
  have hc_lt : c_inf < 1 := by
    by_contra hnot
    have hge : 1 ≤ c_inf := not_lt.mp hnot
    have hlt_c : 1 - b / 2 < c_inf := by linarith
    have hev : ∀ᶠ k in atTop, 1 - b / 2 < c k :=
      hc_lim (Ioi_mem_nhds hlt_c)
    rw [eventually_atTop] at hev
    rcases hev with ⟨K, hK⟩
    have hstep : ∀ k ≥ K, x k + b / 2 ≤ x (k + 1) := by
      intro k hk
      have hck : 1 - b / 2 ≤ c k := (hK k hk).le
      have hmul : (1 - b / 2) * x k ≤ c k * x k :=
        mul_le_mul_of_nonneg_right hck (hx_nn k)
      have hsub : (b / 2) * x k ≤ b / 2 := by
        calc (b / 2) * x k ≤ (b / 2) * 1 := mul_le_mul_of_nonneg_left (hx_le k) (by positivity)
          _ = b / 2 := mul_one _
      rw [hrec k]
      linarith
    have hgrow : ∀ n : ℕ, x K + (n : ℝ) * (b / 2) ≤ x (K + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstepn := hstep (K + n) (Nat.le_add_right K n)
        rw [← Nat.add_assoc]
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (b / 2))
    have hb2 : 0 < b / 2 := by positivity
    have hnb : 1 < (n : ℝ) * (b / 2) := (div_lt_iff₀ hb2).mp hn
    have hbad := hgrow n
    have hle1 := hx_le (K + n)
    have hnnK := hx_nn K
    linarith
  refine ⟨hc_lt, ?_⟩
  let L : ℝ := b / (1 - c_inf)
  have h1c : 0 < 1 - c_inf := sub_pos.mpr hc_lt
  have hL_eq : b + c_inf * L = L := by
    dsimp only [L]
    field_simp [h1c.ne']
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := (1 + c_inf) / 2
  have hcr : c_inf < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hr0 : 0 ≤ r := hc_inf_nn.trans hcr.le
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let δ : ℝ := min (r - c_inf) ((1 - r) * ε / (2 * (|L| + 1)))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hcr) (by positivity)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc_lim δ hδ
  have herr : ∀ n : ℕ, |x (K + n) - L| ≤ r ^ n * |x K - L| + ε / 2 := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ n ih =>
      have hk := hK (K + n) (Nat.le_add_right K n)
      rw [Real.dist_eq] at hk
      have hck_r : c (K + n) ≤ r := by
        have h1 : |c (K + n) - c_inf| < r - c_inf := hk.trans_le (min_le_left _ _)
        linarith [(abs_lt.mp h1).2]
      have hck_L : |c (K + n) - c_inf| * |L| ≤ (1 - r) * ε / 2 := by
        have h1 : |c (K + n) - c_inf| ≤ (1 - r) * ε / (2 * (|L| + 1)) :=
          hk.le.trans (min_le_right _ _)
        calc |c (K + n) - c_inf| * |L|
            ≤ ((1 - r) * ε / (2 * (|L| + 1))) * |L| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg L)
          _ ≤ ((1 - r) * ε / (2 * (|L| + 1))) * (|L| + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
          _ = (1 - r) * ε / 2 := by
              have hL1 : |L| + 1 ≠ 0 := by positivity
              field_simp [hL1]
      have hdiff : x (K + (n + 1)) - L =
          c (K + n) * (x (K + n) - L) + (c (K + n) - c_inf) * L := by
        rw [← Nat.add_assoc, hrec (K + n)]
        calc b + c (K + n) * x (K + n) - L
            = b + c (K + n) * x (K + n) - (b + c_inf * L) := by rw [hL_eq]
          _ = c (K + n) * (x (K + n) - L) + (c (K + n) - c_inf) * L := by ring
      calc |x (K + (n + 1)) - L|
          ≤ |c (K + n) * (x (K + n) - L)| + |(c (K + n) - c_inf) * L| := by
            rw [hdiff]; exact abs_add_le _ _
        _ = c (K + n) * |x (K + n) - L| + |c (K + n) - c_inf| * |L| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hc_nn (K + n))]
        _ ≤ r * |x (K + n) - L| + (1 - r) * ε / 2 := by
            gcongr
        _ ≤ r * (r ^ n * |x K - L| + ε / 2) + (1 - r) * ε / 2 := by
            gcongr
        _ = r ^ (n + 1) * |x K - L| + ε / 2 := by ring
  have hpow : Tendsto (fun n : ℕ ↦ r ^ n * |x K - L|) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const |x K - L|
    rwa [zero_mul] at h0
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨N, hN⟩ := hpow (ε / 2) (by positivity)
  refine ⟨K + N, fun m hm ↦ ?_⟩
  have hmK : K ≤ m := (Nat.le_add_right K N).trans hm
  have hNmK : N ≤ m - K := Nat.le_sub_of_add_le' hm
  have hpow_lt : r ^ (m - K) * |x K - L| < ε / 2 := by
    have h1 := hN (m - K) hNmK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (abs_nonneg _))] at h1
    exact h1
  rw [Real.dist_eq]
  have hmain : |x (K + (m - K)) - L| ≤ r ^ (m - K) * |x K - L| + ε / 2 := herr (m - K)
  rw [Nat.add_sub_of_le hmK] at hmain
  linarith

private lemma exists_tendsto_iterScheme_aux {ι : Type*} [Fintype ι] (X : ι → ℝ) (D : ι → Bool) :
    ∀ m : ℕ, ∀ t : ℝ, ((Finset.univ.image X).filter (· < t)).card = m →
      0 < naiveSurvival X t → ∃ L : ℝ, Tendsto (fun k ↦ iterScheme X D k t) atTop (𝓝 L) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t hm ht_pos
    let b : ℝ := naiveSurvival X t +
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if X i = t ∧ D i = false then (1 : ℝ) else 0
    let c : ℕ → ℝ := fun k ↦
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, if X i < t ∧ D i = false then (iterScheme X D k (X i))⁻¹ else 0
    have hb_pos : 0 < b := by
      refine lt_of_lt_of_le ht_pos (le_add_of_nonneg_right ?_)
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      split_ifs <;> norm_num
    have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      split_ifs
      · exact inv_nonneg.mpr (iterScheme_nonneg X D k (X i))
      · exact le_rfl
    have hrec : ∀ k, iterScheme X D (k + 1) t = b + c k * iterScheme X D k t := by
      intro k
      have hxt_pos : 0 < iterScheme X D k t :=
        lt_of_lt_of_le ht_pos (naiveSurvival_le_iterScheme X D k t)
      rw [iterScheme_succ]
      have hterm : ∀ i : ι, efronPhi (iterScheme X D k) t (X i) (D i) =
          (if t < X i then (1 : ℝ) else 0) +
            (if X i = t ∧ D i = false then (1 : ℝ) else 0) +
            (if X i < t ∧ D i = false then (iterScheme X D k (X i))⁻¹ else 0) *
              iterScheme X D k t := by
        intro i
        rcases lt_trichotomy t (X i) with hlt | heq | hgt
        · have hne : X i ≠ t := hlt.ne'
          have hnot : ¬ X i < t := hlt.not_gt
          rw [efronPhi_of_lt _ hlt]
          simp [hlt, hne, hnot]
        · have hnot1 : ¬ t < X i := by simp [heq]
          cases hDi : D i
          · rw [efronPhi_false_of_le _ heq.ge, ← heq, div_self hxt_pos.ne']
            simp [heq]
          · rw [efronPhi_true_of_le _ heq.ge]
            simp [hnot1]
        · have hnot1 : ¬ t < X i := hgt.not_gt
          have hne : X i ≠ t := hgt.ne
          cases hDi : D i
          · rw [efronPhi_false_of_le _ hgt.le, div_eq_inv_mul]
            simp [hnot1, hne, hgt]
          · rw [efronPhi_true_of_le _ hgt.le]
            simp [hnot1]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      dsimp only [b, c]
      rw [naiveSurvival_def]
      ring
    have hterm_lim : ∀ i : ι, ∃ L_i : ℝ,
        Tendsto (fun k ↦ if X i < t ∧ D i = false then (iterScheme X D k (X i))⁻¹ else 0)
          atTop (𝓝 L_i) := by
      intro i
      by_cases hcond : X i < t ∧ D i = false
      · have hs_lt : X i < t := hcond.1
        have hs_pos : 0 < naiveSurvival X (X i) :=
          lt_of_lt_of_le ht_pos (antitone_naiveSurvival X hs_lt.le)
        have hsub : (Finset.univ.image X).filter (· < X i) ⊂
            (Finset.univ.image X).filter (· < t) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨X i, ?_, fun hmem ↦ lt_irrefl (X i) (Finset.mem_filter.mp hmem).2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ i), hs_lt⟩
          · intro u hu
            obtain ⟨hu_img, hu_lt⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨hu_img, hu_lt.trans hs_lt⟩
        have hm' : ((Finset.univ.image X).filter (· < X i)).card < m := by
          rw [← hm]
          exact Finset.card_lt_card hsub
        obtain ⟨L_i, hL_i⟩ := ih _ hm' (X i) rfl hs_pos
        have hL_pos : 0 < L_i :=
          lt_of_lt_of_le hs_pos
            (ge_of_tendsto hL_i
              (Eventually.of_forall fun k ↦ naiveSurvival_le_iterScheme X D k (X i)))
        refine ⟨L_i⁻¹, ?_⟩
        simpa [hcond] using hL_i.inv₀ hL_pos.ne'
      · refine ⟨0, ?_⟩
        have hzero : (fun k ↦
            if X i < t ∧ D i = false then (iterScheme X D k (X i))⁻¹ else 0) =
            fun _ ↦ 0 := by
          ext k
          simp [hcond]
        rw [hzero]
        exact tendsto_const_nhds
    choose L_fn hL_fn using hterm_lim
    let c_inf : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, L_fn i
    have hc_lim : Tendsto c atTop (𝓝 c_inf) :=
      tendsto_const_nhds.mul (tendsto_sum_univ fun i ↦ hL_fn i)
    obtain ⟨_, hx_lim⟩ := tendsto_of_succ_eq_add_mul hb_pos
      (fun k ↦ iterScheme_nonneg X D k t) (fun k ↦ iterScheme_le_one X D k t) hc_nn hc_lim hrec
    exact ⟨b / (1 - c_inf), hx_lim⟩

private lemma exists_tendsto_iterScheme {ι : Type*} [Fintype ι] (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    ∃ L : ℝ, Tendsto (fun k ↦ iterScheme X D k t) atTop (𝓝 L) := by
  rcases (naiveSurvival_nonneg X t).eq_or_lt with h0 | hpos
  · refine ⟨0, tendsto_const_nhds.congr fun k ↦ ?_⟩
    exact (iterScheme_eq_zero_of_naiveSurvival_eq_zero D h0.symm k).symm
  · exact exists_tendsto_iterScheme_aux X D ((Finset.univ.image X).filter (· < t)).card t rfl hpos

/-- Rogers (1980) pointwise convergence of Efron's iterative scheme $\widehat{S}_k(t)$ to
`selfConsistentSurvival X D t` for every `t : ℝ`. -/
theorem tendsto_iterScheme {ι : Type*} [Fintype ι] (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    Tendsto (fun k ↦ iterScheme X D k t) atTop (𝓝 (selfConsistentSurvival X D t)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_iterScheme X D t
  rwa [selfConsistentSurvival_def, hL.limUnder_eq]

variable {ι : Type*} [Fintype ι]

/-- The self-consistent survival estimator is everywhere nonnegative. -/
theorem selfConsistentSurvival_nonneg (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    0 ≤ selfConsistentSurvival X D t :=
  ge_of_tendsto (tendsto_iterScheme X D t)
    (Eventually.of_forall fun k ↦ iterScheme_nonneg X D k t)

/-- The self-consistent survival estimator is everywhere bounded above by `1`. -/
theorem selfConsistentSurvival_le_one (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    selfConsistentSurvival X D t ≤ 1 :=
  le_of_tendsto (tendsto_iterScheme X D t)
    (Eventually.of_forall fun k ↦ iterScheme_le_one X D k t)

/-- The self-consistent survival estimator is antitone on `ℝ`. -/
theorem antitone_selfConsistentSurvival (X : ι → ℝ) (D : ι → Bool) :
    Antitone (selfConsistentSurvival X D) :=
  fun t₁ t₂ hle ↦ le_of_tendsto_of_tendsto'
    (tendsto_iterScheme X D t₂) (tendsto_iterScheme X D t₁)
    fun k ↦ antitone_iterScheme X D k hle

/-- The self-consistent survival estimator dominates `naiveSurvival X`. -/
theorem naiveSurvival_le_selfConsistentSurvival (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    naiveSurvival X t ≤ selfConsistentSurvival X D t :=
  ge_of_tendsto (tendsto_iterScheme X D t)
    (Eventually.of_forall fun k ↦ naiveSurvival_le_iterScheme X D k t)

/-- Wherever `naiveSurvival X t > 0`, `selfConsistentSurvival X D t > 0`. -/
theorem selfConsistentSurvival_pos_of_pos {X : ι → ℝ} (D : ι → Bool) {t : ℝ}
    (ht : 0 < naiveSurvival X t) : 0 < selfConsistentSurvival X D t :=
  lt_of_lt_of_le ht (naiveSurvival_le_selfConsistentSurvival X D t)

/-- On `posNaiveSet X`, `selfConsistentSurvival X D t` is strictly positive. -/
theorem selfConsistentSurvival_pos_of_mem_posNaiveSet {X : ι → ℝ} (D : ι → Bool) {t : ℝ}
    (ht : t ∈ posNaiveSet X) : 0 < selfConsistentSurvival X D t :=
  selfConsistentSurvival_pos_of_pos D (mem_posNaiveSet_iff X t |>.mp ht).2

/-- Wherever `naiveSurvival X t = 0`, `selfConsistentSurvival X D t = 0`. -/
theorem selfConsistentSurvival_eq_zero_of_naiveSurvival_eq_zero {X : ι → ℝ} (D : ι → Bool) {t : ℝ}
    (ht : naiveSurvival X t = 0) : selfConsistentSurvival X D t = 0 := by
  have hconst : Tendsto (fun k ↦ iterScheme X D k t) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ (iterScheme_eq_zero_of_naiveSurvival_eq_zero D ht k).symm
  exact tendsto_nhds_unique (tendsto_iterScheme X D t) hconst

/-- When `ι` is nonempty and all observations are strictly positive,
`selfConsistentSurvival X D 0 = 1`. -/
theorem selfConsistentSurvival_zero_eq_one [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (D : ι → Bool) : selfConsistentSurvival X D 0 = 1 :=
  le_antisymm (selfConsistentSurvival_le_one X D 0)
    (naiveSurvival_zero_eq_one hX ▸ naiveSurvival_le_selfConsistentSurvival X D 0)

/-- The limiting estimator `selfConsistentSurvival X D` solves Efron's self-consistency equation
at every `t : ℝ` (both on `posNaiveSet X` and where `naiveSurvival X t = 0`). -/
theorem isSelfConsistent_selfConsistentSurvival (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    IsSelfConsistent X D (selfConsistentSurvival X D) t := by
  rw [isSelfConsistent_iff_efronPhi]
  rcases (naiveSurvival_nonneg X t).eq_or_lt with h0 | hpos
  · have hSC0 : selfConsistentSurvival X D t = 0 :=
      selfConsistentSurvival_eq_zero_of_naiveSurvival_eq_zero D h0.symm
    rw [hSC0]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hc0 | hcpos
    · simp [hc0]
    · have hle_all : ∀ i : ι, X i ≤ t := forall_le_of_naiveSurvival_eq_zero hcpos h0.symm
      have hterm0 : ∀ i : ι, efronPhi (selfConsistentSurvival X D) t (X i) (D i) = 0 := by
        intro i
        cases hDi : D i
        · rw [efronPhi_false_of_le _ (hle_all i), hSC0, zero_div]
        · rw [efronPhi_true_of_le _ (hle_all i)]
      simp [hterm0]
  · have hLHS : Tendsto (fun k ↦ iterScheme X D (k + 1) t) atTop
        (𝓝 (selfConsistentSurvival X D t)) :=
      (tendsto_iterScheme X D t).comp (tendsto_add_atTop_nat 1)
    have hterm_lim : ∀ i : ι,
        Tendsto (fun k ↦ efronPhi (iterScheme X D k) t (X i) (D i)) atTop
          (𝓝 (efronPhi (selfConsistentSurvival X D) t (X i) (D i))) := by
      intro i
      by_cases htx : t < X i
      · simp_rw [efronPhi_of_lt _ htx]
        exact tendsto_const_nhds
      · have hle : X i ≤ t := not_lt.mp htx
        cases hDi : D i
        · simp_rw [efronPhi_false_of_le _ hle]
          have hxi_pos : 0 < selfConsistentSurvival X D (X i) :=
            selfConsistentSurvival_pos_of_pos D (lt_of_lt_of_le hpos (antitone_naiveSurvival X hle))
          exact (tendsto_iterScheme X D t).div (tendsto_iterScheme X D (X i)) hxi_pos.ne'
        · simp_rw [efronPhi_true_of_le _ hle]
          exact tendsto_const_nhds
    have hRHS : Tendsto (fun k ↦ iterScheme X D (k + 1) t) atTop
        (𝓝 ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, efronPhi (selfConsistentSurvival X D) t (X i) (D i))) := by
      simp_rw [iterScheme_succ]
      exact tendsto_const_nhds.mul (tendsto_sum_univ fun i ↦ hterm_lim i)
    exact tendsto_nhds_unique hLHS hRHS

end RogersConvergence

end Papers.arxiv_2301_09020
