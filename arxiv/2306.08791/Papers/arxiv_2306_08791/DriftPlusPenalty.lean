module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08791.PotentialGame
public import Papers.arxiv_2306_08791.RolloutDrift

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Drift-Plus-Penalty Mixture Strategy and Performance Guarantees for Algorithm 1

Formalizes the rollout-generated uniform mixture strategy `algo1MixedStrategy`, the pure
worst-case opponent strategy `algo1WorstCaseStrategyB`, Equation (395) on both `worstCaseObj`
(`worstCaseObj_avg_expectedXVec_eq`) and game payoff `condUtilityA`
(`integral_condUtilityA_algo1WorstCaseStrategyB_eq`,
`condUtilityA_algo1WorstCaseStrategyB_eq_worstCaseObj_avg_XVec`,
`algo1MixedUtilityA_le_integral_condUtilityA`,
`integral_prod_pluggedUtilityA_algo1MixedStrategy_eq`), the optimal value `optimalWorstCaseVal`
(`f^{\text{opt}}`) of `(P1)` and its maximin characterization
(`optimalWorstCaseVal_eq_iSup_iInf_condUtilityA`), Lemma `lemma:final_step`
(`worstCaseObj_avg_gamma_le`), the finite-horizon worst-case expected utility guarantees Theorem
`lemma:perf_eval` (`algo1_worstCase_perf_eval`, `algo1_condUtilityA_perf_eval`), and the `O(ε)`
parameter-scaling corollaries (`algo1_eps_optimal_of_params`,
`algo1_condUtilityA_eps_optimal_of_params`) from `main_v3.tex` lines 376–551.

## Formalization notes
- In `eqn:ageq0_1` (line 456), Lemma `lemma:push_back` is applied on `boxSet`, which is convex;
  `p3Obj_pushBack_le` supplies that convexity automatically.
-/

public section

namespace Papers.arxiv_2306_08791

open MeasureTheory ProbabilityTheory Finset

private lemma integrable_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hfm : Measurable f) (hgi : Integrable g μ)
    (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ g ω) : Integrable f μ :=
  hgi.mono' hfm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact hle ω)

private lemma integrable_finset_sup' {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Fin n → Ω → ℝ} (hfm : ∀ j, Measurable (f j))
    (hfi : ∀ j, Integrable (f j) μ) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j ω)) μ := by
  have hm : Measurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j ω)) := by
    convert Finset.measurable_sup' Finset.univ_nonempty (f := f) (fun j _ ↦ hfm j) using 1
    ext ω; simp [Finset.sup'_apply]
  refine (integrable_finsetSum Finset.univ fun k _ ↦ (hfi k).norm).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hle : ∀ j, |f j ω| ≤ ∑ k : Fin n, ‖f k ω‖ := fun j ↦ by
    simpa only [Real.norm_eq_abs] using
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (f k ω)) (Finset.mem_univ j)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [Finset.le_sup' (fun j ↦ f j ω) (Finset.mem_univ (0 : Fin n)), hle 0,
      neg_abs_le (f 0 ω)], Finset.sup'_le _ _ fun j _ ↦ by linarith [hle j, le_abs_self (f j ω)]⟩

private lemma integrable_of_sq_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hfm : Measurable f) (hfsq : Integrable (fun ω ↦ f ω ^ 2) μ) : Integrable f μ :=
  ((integrable_const (1 : ℝ)).add hfsq).mono' hfm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f ω| - 1), abs_nonneg (f ω), sq_abs (f ω)])

private lemma measurable_worstCaseOmega {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ}
    (hW_meas : ∀ k, Measurable (W k)) (z : P.AB → ℝ) (k : Fin n) :
    Measurable (worstCaseOmega P μ W z k) := by
  rw [funext (worstCaseOmega_def P μ W z k)]
  split_ifs <;> [exact measurable_const; exact hW_meas k; exact measurable_const]

private lemma integrable_worstCaseOmega {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hW_int : ∀ k, Integrable (W k) μ) (z : P.AB → ℝ) (k : Fin n) :
    Integrable (worstCaseOmega P μ W z k) μ := by
  rw [funext (worstCaseOmega_def P μ W z k)]
  split_ifs <;> [exact integrable_const _; exact hW_int k; exact integrable_const _]

private lemma integrable_mul_ind {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) {α : Ω → Fin n} (hα : Measurable α) (k : Fin n) :
    Integrable (fun ω ↦ f ω * (if α ω = k then (1 : ℝ) else 0)) μ :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul
    (Measurable.ite (hα (measurableSet_singleton k)) measurable_const
      measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by by_cases h : α ω = k <;> simp [h])

private lemma sum_mul_ite_eq' {n : ℕ} (f : Fin n → ℝ) (k₀ : Fin n) :
    ∑ k : Fin n, f k * (if k₀ = k then (1 : ℝ) else 0) = f k₀ := by
  rw [Finset.sum_congr rfl fun k _ ↦ show f k * (if k₀ = k then (1 : ℝ) else 0) =
    if k = k₀ then f k₀ else 0 from by by_cases h : k₀ = k <;> simp [h, Ne.symm]]
  simp [Finset.sum_ite_eq']

/-! ### 1. Mixture Strategy `algo1MixedStrategy`, Worst-Case Opponent, & Eq. (395) -/

/-- Clamps a natural number `m` into `Fin n` (`n ≠ 0`) as `min m (n - 1)`. -/
def clampFin {n : ℕ} [NeZero n] (m : ℕ) : Fin n :=
  ⟨min m (n - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos n) Nat.one_pos)⟩

theorem clampFin_def {n : ℕ} [NeZero n] (m : ℕ) : clampFin (n := n) m =
    ⟨min m (n - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos n) Nat.one_pos)⟩ := (rfl)

/-- Uniform mixture strategy `g^A` over `{g^A_{Q(s + 1)}}_{s=0}^{T-1}` generated by Algorithm 1
along rollout sample `ω : ΩT`. -/
noncomputable def algo1MixedStrategy {n : ℕ} [NeZero n] {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (WSeq : ℕ → Fin n → ΩT → ℝ)
    (T : ℕ) [NeZero T] (ω : ΩT) : StrategyA P where
  toFun u x z' := thresholdStrategy P
    (algo1RolloutQ P μ hW hz V α WSeq (clampFin (n := T) (Nat.floor ((T : ℝ) * u))).1 ω) u x z'
  measurable_toFun := by
    let idx : ℝ → Fin T := fun u ↦ clampFin (n := T) (Nat.floor ((T : ℝ) * u))
    have hidx : Measurable idx := (measurable_from_top : Measurable (clampFin (n := T))).comp
      ((Monotone.measurable Nat.floor_mono).comp (measurable_const.mul measurable_id))
    let f : Fin T → ℝ × (P.A → ℝ) × (P.AB → ℝ) → Fin n := fun s p ↦
      thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s.1 ω) p.1 p.2.1 p.2.2
    intro S hS
    rw [show (fun p : ℝ × (P.A → ℝ) × (P.AB → ℝ) ↦ f (idx p.1) p) ⁻¹' S =
        ⋃ s : Fin T, ((fun p : ℝ × (P.A → ℝ) × (P.AB → ℝ) ↦ idx p.1) ⁻¹' {s}) ∩ (f s ⁻¹' S) by
      ext p; simp [Set.mem_iUnion]]
    exact MeasurableSet.iUnion fun s ↦ MeasurableSet.inter
      ((hidx.comp measurable_fst) (measurableSet_singleton s))
      ((thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s.1 ω)).measurable_toFun hS)

theorem algo1MixedStrategy_apply {n : ℕ} [NeZero n] {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (WSeq : ℕ → Fin n → ΩT → ℝ)
    (T : ℕ) [NeZero T] (ω : ΩT) (u : ℝ) (x : P.A → ℝ) (z' : P.AB → ℝ) :
    algo1MixedStrategy P μ hW hz V α WSeq T ω u x z' = thresholdStrategy P
      (algo1RolloutQ P μ hW hz V α WSeq (clampFin (n := T) (Nat.floor ((T : ℝ) * u))).1 ω)
      u x z' := (rfl)

/-- Expected worst-case utility of the rollout-averaged Algorithm 1 mixture strategy. -/
noncomputable def algo1MixedUtilityA {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) (UA : Ω → ℝ) {z : P.AB → ℝ}
    (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (μT : Measure ΩT) (WSeq : ℕ → Fin n → ΩT → ℝ)
    (T : ℕ) [NeZero T] : ℝ := worstCaseObj P μ W z fun j ↦
  ∫ ω, strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z j ∂μT

theorem algo1MixedUtilityA_def {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) (UA : Ω → ℝ) {z : P.AB → ℝ}
    (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (μT : Measure ΩT) (WSeq : ℕ → Fin n → ΩT → ℝ)
    (T : ℕ) [NeZero T] :
    algo1MixedUtilityA P μ hW UA hz V α μT WSeq T = worstCaseObj P μ W z fun j ↦
      ∫ ω, strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z j ∂μT := (rfl)

private lemma integrable_strategyA_prod {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW_meas : ∀ k, Measurable (W k)) {φ : (Fin n → ℝ) → ℝ}
    (hφm : Measurable φ) (hφi : Integrable (fun ω ↦ φ (fun j : Fin n ↦ W j ω)) μ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    Integrable (fun uw : ℝ × (Fin n → ℝ) ↦
        φ uw.2 * (if gA uw.1 (fun j : P.A ↦ uw.2 j.1) z = k then (1 : ℝ) else 0))
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (μ.map fun ω j ↦ W j ω)) := by
  have hg := gA.measurable_toFun.comp (measurable_fst.prodMk
    ((Measurable.of_eval fun j : P.A ↦ (measurable_pi_apply j.1).comp measurable_snd).prodMk
      (measurable_const : Measurable fun _ : ℝ × (Fin n → ℝ) ↦ z)))
  exact (((integrable_map_measure hφm.aestronglyMeasurable
      (Measurable.of_eval hW_meas).aemeasurable).2 hφi).comp_snd
    (volume.restrict (Set.Ico (0 : ℝ) 1))).mono
    ((hφm.comp measurable_snd).mul
      (Measurable.ite (hg (measurableSet_singleton k)) measurable_const
        measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun uw ↦ by by_cases h : gA uw.1 (fun j : P.A ↦ uw.2 j.1) z = k <;> simp [h])

private lemma integral_strategyA_comp_eq_setIntegral' {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA)
    (hIndep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ) (hUA_meas : Measurable UA)
    (hW_meas : ∀ k, Measurable (W k)) {φ : (Fin n → ℝ) → ℝ} (hφm : Measurable φ)
    (hφi : Integrable (fun ω ↦ φ (fun j : Fin n ↦ W j ω)) μ) (gA : StrategyA P)
    (z : P.AB → ℝ) (k : Fin n) :
    ∫ ω, φ (fun j : Fin n ↦ W j ω) *
        (if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ =
      ∫ u in Set.Ico (0 : ℝ) 1, ∫ w, φ w *
        (if gA u (fun j : P.A ↦ w j.1) z = k then (1 : ℝ) else 0) ∂(μ.map fun ω j ↦ W j ω) := by
  have hH := integrable_strategyA_prod P μ hW_meas hφm hφi gA z k
  have hprod : μ.map (fun ω ↦ (UA ω, fun j : Fin n ↦ W j ω)) =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (μ.map fun ω j ↦ W j ω) := by
    rw [hIndep.map_prod_eq_prod_map_map hUA_meas.aemeasurable
      (Measurable.of_eval hW_meas).aemeasurable, isUniformUnit_iff.mp hUA_unif]
  have hH' := hprod ▸ hH
  rw [← integral_map (μ := μ)
    (hUA_meas.prodMk (Measurable.of_eval hW_meas)).aemeasurable hH'.aestronglyMeasurable, hprod]
  exact integral_prod _ hH

private lemma integral_algo1MixedStrategy_comp {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {UA : Ω → ℝ}
    (hUA_unif : IsUniformUnit μ UA) (hIndep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ)
    (hUA_meas : Measurable UA) (hW_meas : ∀ k, Measurable (W k))
    {φ : (Fin n → ℝ) → ℝ} (hφm : Measurable φ)
    (hφi : Integrable (fun ω ↦ φ (fun j : Fin n ↦ W j ω)) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (T : ℕ) [NeZero T] (ω : ΩT) (k : Fin n) :
    ∫ ω', φ (fun j : Fin n ↦ W j ω') *
        (if algo1MixedStrategy P μ hW hz V α WSeq T ω (UA ω') (fun j : P.A ↦ W j.1 ω') z = k
         then (1 : ℝ) else 0) ∂μ =
      (1 / (T : ℝ)) * ∑ s ∈ Finset.range T, ∫ ω', φ (fun j : Fin n ↦ W j ω') *
        (if thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s ω)
          (UA ω') (fun j : P.A ↦ W j.1 ω') z = k then (1 : ℝ) else 0) ∂μ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  let Φ : StrategyA P → ℝ → ℝ := fun g u ↦
    ∫ w, φ w * (if g u (fun j : P.A ↦ w j.1) z = k then (1 : ℝ) else 0)
      ∂(μ.map fun ω' j ↦ W j ω')
  let gMix := algo1MixedStrategy P μ hW hz V α WSeq T ω
  have hint_mix : IntegrableOn (Φ gMix) (Set.Ico (0 : ℝ) 1) volume :=
    (integrable_strategyA_prod P μ hW_meas hφm hφi gMix z k).integral_prod_left
  have hsplit : ∀ m ≤ T, (∫ u in Set.Ico (0 : ℝ) ((m : ℝ) / (T : ℝ)), Φ gMix u) =
      ∑ s ∈ Finset.range m,
        ∫ u in Set.Ico ((s : ℝ) / (T : ℝ)) (((s + 1 : ℕ) : ℝ) / (T : ℝ)), Φ gMix u := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hmm1 : (m : ℝ) / (T : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (T : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hT_pos.le
      have hint_sub : IntegrableOn (Φ gMix)
          (Set.Ico (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (T : ℝ))) volume :=
        hint_mix.mono_set
          (Set.Ico_subset_Ico_right ((div_le_one hT_pos).mpr (by exact_mod_cast hm)))
      rw [← Set.Ico_union_Ico_eq_Ico (by positivity) hmm1,
        setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
          (hint_sub.mono_set (Set.Ico_subset_Ico_right hmm1))
          (hint_sub.mono_set (Set.Ico_subset_Ico_left (by positivity))),
        ih (Nat.le_of_succ_le hm), Finset.sum_range_succ]
  have hterm : ∀ s ∈ Finset.range T,
      (∫ u in Set.Ico ((s : ℝ) / (T : ℝ)) (((s + 1 : ℕ) : ℝ) / (T : ℝ)), Φ gMix u) =
        (1 / (T : ℝ)) * ∫ u in Set.Ico (0 : ℝ) 1,
          Φ (thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s ω)) u := fun s hs ↦ by
    have hsT := Finset.mem_range.mp hs
    have hcongr : (∫ u in Set.Ico ((s : ℝ) / (T : ℝ)) (((s + 1 : ℕ) : ℝ) / (T : ℝ)), Φ gMix u) =
        ∫ u in Set.Ico ((s : ℝ) / (T : ℝ)) (((s + 1 : ℕ) : ℝ) / (T : ℝ)),
          Φ (thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s ω)) u :=
      setIntegral_congr_fun measurableSet_Ico fun u hu ↦ by
        have hfl : Nat.floor ((T : ℝ) * u) = s := (Nat.floor_eq_iff (by
          linarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s,
            (div_le_iff₀' hT_pos).mp hu.1])).mpr ⟨(div_le_iff₀' hT_pos).mp hu.1, by
            have := (lt_div_iff₀' hT_pos).mp hu.2; rwa [Nat.cast_add, Nat.cast_one] at this⟩
        have hcl : (clampFin (n := T) (Nat.floor ((T : ℝ) * u))).1 = s := by
          simp [clampFin_def, hfl]; omega
        simp only [Φ, gMix, algo1MixedStrategy_apply, hcl]
    have hab : (s : ℝ) / (T : ℝ) ≤ ((s + 1 : ℕ) : ℝ) / (T : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ s) hT_pos.le
    rw [hcongr]
    simp only [Φ, thresholdStrategy_apply, setIntegral_const, Measure.real_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal zero_le_one, sub_zero,
      smul_eq_mul, one_mul]
    rw [show (((s + 1 : ℕ) : ℝ) / (T : ℝ) - (s : ℝ) / (T : ℝ)) = 1 / (T : ℝ) by
      rw [Nat.cast_add, Nat.cast_one]; ring]
  rw [integral_strategyA_comp_eq_setIntegral' P μ hUA_unif hIndep hUA_meas hW_meas hφm hφi gMix z k]
  conv_lhs => rw [show Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) ((T : ℝ) / (T : ℝ)) by
    rw [div_self hT_pos.ne'], hsplit T le_rfl, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦
    (integral_strategyA_comp_eq_setIntegral' P μ hUA_unif hIndep hUA_meas hW_meas hφm hφi
      (thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s ω)) z k).symm

/-- For every rollout `ω : ΩT`, `strategyMoment` of `algo1MixedStrategy` equals the uniform
average of `strategyMoment` over the `T` threshold strategies `algo1RolloutQ ... s ω`. -/
theorem strategyMoment_algo1MixedStrategy {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA)
    (hUA_indep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ) (hUA_meas : Measurable UA)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (T : ℕ) [NeZero T] (ω : ΩT) :
    strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z =
      (1 / (T : ℝ)) • ∑ s ∈ Finset.range T,
        strategyMoment P μ W UA (thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s ω)) z := by
  ext j; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; by_cases hj : j ∈ P.A
  · simp only [strategyMoment_of_mem_A _ _ _ _ _ _ hj, rewardMassA_def]
    exact integral_algo1MixedStrategy_comp P μ hW hUA_unif hUA_indep hUA_meas hW_meas
      (φ := fun w ↦ w j) (measurable_pi_apply j)
      (integrable_of_sq_integrable (hW_meas j) (hW_sq j)) hz V α WSeq T ω j
  · simp only [strategyMoment_of_notMem_A _ _ _ _ _ _ hj, probA_def]
    simpa only [one_mul] using integral_algo1MixedStrategy_comp P μ hW hUA_unif hUA_indep hUA_meas
      hW_meas (φ := fun _ ↦ (1 : ℝ)) measurable_const (integrable_const _) hz V α WSeq T ω j

/-- Identity expressing `algo1MixedUtilityA` as `worstCaseObj` evaluated at the time-averaged
expected realized vector `algo1RolloutXVec`. -/
theorem worstCaseObj_avg_expectedXVec_eq {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA)
    (hUA_indep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ) (hUA_meas : Measurable UA)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (μT : Measure ΩT) [IsProbabilityMeasure μT]
    (WSeq : ℕ → Fin n → ΩT → ℝ) (UASeq : ℕ → ΩT → ℝ)
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hUASeq_meas : ∀ s, Measurable (UASeq s))
    (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (hRollout_indep : iIndepFun (fun s ω ↦ (UASeq s ω, fun k : Fin n ↦ WSeq s k ω)) μT)
    (T : ℕ) [NeZero T] :
    algo1MixedUtilityA P μ hW UA hz V α μT WSeq T =
      worstCaseObj P μ W z ((1 / (T : ℝ)) • ∑ s ∈ Finset.range T,
        fun j ↦ ∫ ω, algo1RolloutXVec P μ hW hz V α WSeq s ω j ∂μT) := by
  rw [algo1MixedUtilityA_def]; congr 1; ext j
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hmom : ∀ ω, strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z j =
      (1 / (T : ℝ)) * ∑ s ∈ Finset.range T, strategyMoment P μ W UA
        (thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s ω)) z j := fun ω ↦ by
    rw [strategyMoment_algo1MixedStrategy P μ hW hW_meas hW_sq hUA_unif hUA_indep hUA_meas hz V α]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  let Ψ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun qg w ↦
    actionXVec P (fun i : P.A ↦ w i.1) (thresholdStrategy P qg.1 0 (fun i : P.A ↦ w i.1) 0) j
  have hact : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦
      thresholdStrategy P p.1.1 0 (fun i : P.A ↦ p.2 i.1) 0) :=
    (measurable_thresholdAction_pi P).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hΨm : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦ Ψ p.1 p.2) := by
    by_cases hj : j ∈ P.A
    · simp only [Ψ, actionXVec_of_mem_A P _ _ hj]
      exact ((measurable_pi_apply j).comp measurable_snd).mul
        (Measurable.ite (hact (measurableSet_singleton j)) measurable_const measurable_const)
    · simp only [Ψ, actionXVec_of_notMem_A P _ _ hj]
      exact Measurable.ite (hact (measurableSet_singleton j)) measurable_const measurable_const
  have hstep : ∀ s : ℕ, (∫ ω, strategyMoment P μ W UA
        (thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s ω)) z j ∂μT) =
      (∫ ω, algo1RolloutXVec P μ hW hz V α WSeq s ω j ∂μT) ∧
      Integrable (fun ω ↦ strategyMoment P μ W UA
        (thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s ω)) z j) μT := fun s ↦ by
    have hΨ_eq : (fun ω ↦ Ψ (algo1RolloutQ P μ hW hz V α WSeq s ω,
        algo1RolloutGamma P μ hW hz V α WSeq s ω) (fun k ↦ WSeq s k ω)) =
        fun ω ↦ algo1RolloutXVec P μ hW hz V α WSeq s ω j := funext fun ω ↦ by
      rw [algo1RolloutXVec_eq_actionXVec]; dsimp only [Ψ]
      rw [show (fun i : P.A ↦ WSeq s i.1 ω) = xSampOfWSeq P WSeq s ω from
        funext fun i ↦ (xSampOfWSeq_def P WSeq s ω i).symm]
    have hstep_id := integral_rollout_indep_step P μ hW hW_meas hz V α hWSeq_meas hUASeq_meas
      hWSeq_ident hRollout_indep hΨm s (hΨ_eq.symm ▸ (integrable_algo1RolloutGamma_and_XVec P hW
        hW_meas hW_sq hz V α hWSeq_meas hWSeq_nonneg hWSeq_ident s j).2.1)
    have heq_f : (fun ω ↦ strategyMoment P μ W UA
        (thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s ω)) z j) =
        fun ω ↦ ∫ ω', Ψ (algo1RolloutQ P μ hW hz V α WSeq s ω,
          algo1RolloutGamma P μ hW hz V α WSeq s ω) (fun k ↦ W k ω') ∂μ := funext fun ω ↦ by
      by_cases hj : j ∈ P.A <;>
        [rw [strategyMoment_of_mem_A _ _ _ _ _ _ hj, rewardMassA_def];
         rw [strategyMoment_of_notMem_A _ _ _ _ _ _ hj, probA_def]] <;>
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by
          dsimp only [Ψ]
          first
          | rw [actionXVec_of_mem_A P _ _ hj, thresholdStrategy_apply, thresholdStrategy_apply]
          | rw [actionXVec_of_notMem_A P _ _ hj, thresholdStrategy_apply, thresholdStrategy_apply])
    rw [heq_f, ← hΨ_eq]; exact ⟨hstep_id.1.symm, hstep_id.2⟩
  simp_rw [hmom]; rw [integral_const_mul, integral_finsetSum _ fun s _ ↦ (hstep s).2]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ (hstep s).1

/-- Pure worst-case opponent strategy against player A's rollout-generated mixture over `μT`,
selecting the lowest-index maximizer of the expected moment-weighted worst-case weight. -/
noncomputable def algo1WorstCaseStrategyB {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) (UA : Ω → ℝ) {z : P.AB → ℝ}
    (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (μT : Measure ΩT) (WSeq : ℕ → Fin n → ΩT → ℝ)
    (T : ℕ) [NeZero T] : StrategyB P :=
  StrategyB.ofPure P
    (fun y _ ↦ argMaxFin fun k : Fin n ↦
      (if k ∈ P.A then (1 : ℝ)
       else if hkB : k ∈ P.B then y ⟨k, hkB⟩ else condMeanReward P μ W z k) *
        ∫ ω, strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k ∂μT)
    (measurable_argMaxFin _ fun k ↦ by
      by_cases hk : k ∈ P.A <;> [simp only [hk, ↓reduceIte]; by_cases hkB : k ∈ P.B]
      · exact measurable_const
      · simp only [hk, ↓reduceIte, hkB, ↓reduceDIte]
        exact ((measurable_pi_apply (⟨k, hkB⟩ : P.B)).comp measurable_fst).mul_const _
      · simp only [hk, ↓reduceIte, hkB, ↓reduceDIte]; exact measurable_const)

@[simp] theorem algo1WorstCaseStrategyB_apply {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) (UA : Ω → ℝ) {z : P.AB → ℝ}
    (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (μT : Measure ΩT) (WSeq : ℕ → Fin n → ΩT → ℝ)
    (T : ℕ) [NeZero T] (u : ℝ) (ω' : Ω) (z' : P.AB → ℝ) :
    algo1WorstCaseStrategyB P μ hW UA hz V α μT WSeq T u (fun j : P.B ↦ W j.1 ω') z' =
      argMaxFin fun k : Fin n ↦ worstCaseOmega P μ W z k ω' *
        ∫ ω, strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k ∂μT := by
  rw [algo1WorstCaseStrategyB, StrategyB.ofPure_apply]
  congr 1; ext k; rw [worstCaseOmega_def]
  by_cases hkA : k ∈ P.A <;> [simp [hkA]; by_cases hkB : k ∈ P.B <;> simp [hkA, hkB]]

/-- The rollout worst-case opponent strategy `algo1WorstCaseStrategyB` is pure. -/
theorem isPureStrategyB_algo1WorstCaseStrategyB {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) (UA : Ω → ℝ) {z : P.AB → ℝ}
    (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (μT : Measure ΩT) (WSeq : ℕ → Fin n → ΩT → ℝ)
    (T : ℕ) [NeZero T] :
    IsPureStrategyB (algo1WorstCaseStrategyB P μ hW UA hz V α μT WSeq T) :=
  isPureStrategyB_ofPure P _ _

private lemma measurable_algo1MixedAction_prod {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) (hW_meas : ∀ k, Measurable (W k))
    {UA : Ω → ℝ} (hUA_meas : Measurable UA) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (T : ℕ) [NeZero T] :
    Measurable (fun p : ΩT × Ω ↦
      algo1MixedStrategy P μ hW hz V α WSeq T p.1 (UA p.2) (fun j : P.A ↦ W j.1 p.2) z) := by
  let idx : ΩT × Ω → Fin T := fun p ↦ clampFin (n := T) (Nat.floor ((T : ℝ) * UA p.2))
  have hidx : Measurable idx := (measurable_from_top : Measurable (clampFin (n := T))).comp
    ((Monotone.measurable Nat.floor_mono).comp
      (measurable_const.mul (hUA_meas.comp measurable_snd)))
  let actS : Fin T → ΩT × Ω → Fin n := fun s p ↦
    thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s.1 p.1)
      (UA p.2) (fun j : P.A ↦ W j.1 p.2) z
  have hactS : ∀ s : Fin T, Measurable (actS s) := fun s ↦ by
    rw [show actS s = fun p ↦ thresholdStrategy P
        (algo1RolloutQ P μ hW hz V α WSeq s.1 p.1) 0 (fun j : P.A ↦ W j.1 p.2) 0 from
      funext fun p ↦ by simp only [actS, thresholdStrategy_apply]]
    exact (measurable_thresholdAction_pi P).comp
      (((measurable_algo1RolloutQ_gamma P μ hW hz V α hWSeq_meas s.1).1.comp
        measurable_fst).prodMk ((Measurable.of_eval hW_meas).comp measurable_snd))
  intro S hS
  rw [show (fun p : ΩT × Ω ↦ algo1MixedStrategy P μ hW hz V α WSeq T p.1
        (UA p.2) (fun j : P.A ↦ W j.1 p.2) z) ⁻¹' S =
      ⋃ s : Fin T, (idx ⁻¹' {s}) ∩ (actS s ⁻¹' S) by
    ext p; simp [algo1MixedStrategy_apply, idx, actS, Set.mem_iUnion]]
  exact MeasurableSet.iUnion fun s ↦
    MeasurableSet.inter (hidx (measurableSet_singleton s)) (hactS s hS)

private lemma integrable_moments_algo1MixedStrategy {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    [IsFiniteMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_int : ∀ k, Integrable (W k) μ)
    {UA : Ω → ℝ} (hUA_meas : Measurable UA) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) {μT : Measure ΩT} [IsFiniteMeasure μT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (T : ℕ) [NeZero T] (k : Fin n) :
    Integrable (fun ω ↦ probA P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k) μT ∧
      Integrable
        (fun ω ↦ rewardMassA P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k) μT ∧
      Integrable
        (fun ω ↦ strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k) μT := by
  have hind : Measurable (fun p : ΩT × Ω ↦
      if algo1MixedStrategy P μ hW hz V α WSeq T p.1 (UA p.2) (fun j : P.A ↦ W j.1 p.2) z = k
      then (1 : ℝ) else 0) :=
    Measurable.ite ((measurable_algo1MixedAction_prod P μ hW hW_meas hUA_meas hz V α hWSeq_meas
      T) (measurableSet_singleton k)) measurable_const measurable_const
  have hp_int : Integrable (fun ω ↦
      probA P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k) μT :=
    (integrable_const (∫ _ : Ω, (1 : ℝ) ∂μ)).mono'
      (by simp only [probA_def]
          exact (hind.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [probA_def, Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun _ ↦ by dsimp only; split_ifs <;> norm_num)]
        exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by dsimp only; split_ifs <;> norm_num)
          (integrable_const 1) (ae_of_all _ fun _ ↦ by dsimp only; split_ifs <;> norm_num))
  have hq_int : Integrable (fun ω ↦
      rewardMassA P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k) μT :=
    (integrable_const (∫ ω', W k ω' ∂μ)).mono'
      (by simp only [rewardMassA_def]
          exact (((hW_meas k).comp measurable_snd).mul
            hind).stronglyMeasurable.integral_prod_right' (ν := μ) |>.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [rewardMassA_def, Real.norm_eq_abs, abs_of_nonneg
          (integral_nonneg fun ω' ↦ mul_nonneg (hW k ω') (by split_ifs <;> norm_num))]
        exact integral_mono_of_nonneg (μ := μ)
          (ae_of_all _ fun ω' ↦ mul_nonneg (hW k ω') (by split_ifs <;> norm_num)) (hW_int k)
          (ae_of_all _ fun ω' ↦ by
            by_cases h : algo1MixedStrategy P μ hW hz V α WSeq T ω
              (UA ω') (fun j : P.A ↦ W j.1 ω') z = k <;> simp [h, hW k ω']))
  refine ⟨hp_int, hq_int, ?_⟩
  by_cases hk : k ∈ P.A <;> [simp_rw [strategyMoment_of_mem_A _ _ _ _ _ _ hk];
    simp_rw [strategyMoment_of_notMem_A _ _ _ _ _ _ hk]] <;> [exact hq_int; exact hp_int]

private lemma integral_condUtilityA_algo1MixedStrategy_eq {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    [IsFiniteMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_int : ∀ k, Integrable (W k) μ)
    {UA : Ω → ℝ} (hUA_meas : Measurable UA) (UB : Ω → ℝ) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) (μT : Measure ΩT) [IsFiniteMeasure μT]
    (WSeq : ℕ → Fin n → ΩT → ℝ) (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (T : ℕ) [NeZero T] (gB : StrategyB P)
    (hαB : Measurable (fun ω' ↦ gB (UB ω') (fun j : P.B ↦ W j.1 ω') z)) :
    (∫ ω, condUtilityA P μ W UA UB (algo1MixedStrategy P μ hW hz V α WSeq T ω) gB z ∂μT) =
      (∑ k ∈ P.A,
          ∫ ω, strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k ∂μT) +
        (∑ k ∈ P.Ac, condMeanReward P μ W z k *
          ∫ ω, strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k ∂μT) -
        (1 / 2 : ℝ) * ∫ ω', (∑ k : Fin n, (worstCaseOmega P μ W z k ω' *
            ∫ ω, strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k ∂μT) *
            (if gB (UB ω') (fun j : P.B ↦ W j.1 ω') z = k then (1 : ℝ) else 0)) ∂μ := by
  let gMix := algo1MixedStrategy P μ hW hz V α WSeq T
  let mAvg : Fin n → ℝ := fun k ↦ ∫ ω, strategyMoment P μ W UA (gMix ω) z k ∂μT
  have hmom := integrable_moments_algo1MixedStrategy P μ hW hW_meas hW_int hUA_meas hz V α
    (μT := μT) hWSeq_meas T
  let f1 : ΩT → ℝ := fun a ↦ ∑ k ∈ P.A, rewardMassA P μ W UA (gMix a) z k
  let f2 : ΩT → ℝ := fun a ↦ ∑ k ∈ P.Ac, condMeanReward P μ W z k * probA P μ W UA (gMix a) z k
  let g1 : ΩT → ℝ := fun a ↦ ∑ k ∈ P.A, rewardMassA P μ W UA (gMix a) z k * probB P μ W UB gB z k
  let g2 : ΩT → ℝ := fun a ↦ ∑ k ∈ P.B, probA P μ W UA (gMix a) z k * rewardMassB P μ W UB gB z k
  let g3 : ΩT → ℝ := fun a ↦
    ∑ k ∈ P.C ∪ P.AB, condMeanReward P μ W z k * probA P μ W UA (gMix a) z k * probB P μ W UB gB z k
  have hlin1 : Integrable f1 μT := integrable_finsetSum P.A fun k _ ↦ (hmom k).2.1
  have hlin2 : Integrable f2 μT := integrable_finsetSum P.Ac fun k _ ↦ (hmom k).1.const_mul _
  have hcA : Integrable g1 μT := integrable_finsetSum P.A fun k _ ↦ (hmom k).2.1.mul_const _
  have hcB : Integrable g2 μT := integrable_finsetSum P.B fun k _ ↦ (hmom k).1.mul_const _
  have hcCAB : Integrable g3 μT :=
    integrable_finsetSum (P.C ∪ P.AB) fun k _ ↦ ((hmom k).1.const_mul _).mul_const _
  simp_rw [condUtilityA_def]
  rw [integral_sub (f := fun ω ↦ f1 ω + f2 ω) (g := fun ω ↦ (1 / 2 : ℝ) * (g1 ω + g2 ω + g3 ω))
      (hlin1.add hlin2) (((hcA.add hcB).add hcCAB).const_mul _),
    integral_add (f := f1) (g := f2) hlin1 hlin2,
    integral_const_mul (1 / 2 : ℝ) (fun ω ↦ g1 ω + g2 ω + g3 ω),
    integral_add (f := fun ω ↦ g1 ω + g2 ω) (g := g3) (hcA.add hcB) hcCAB,
    integral_add (f := g1) (g := g2) hcA hcB]
  dsimp only [f1, f2, g1, g2, g3]
  rw [integral_finsetSum P.A fun k _ ↦ (hmom k).2.1,
    integral_finsetSum P.Ac fun k _ ↦ (hmom k).1.const_mul _,
    integral_finsetSum P.A fun k _ ↦ (hmom k).2.1.mul_const _,
    integral_finsetSum P.B fun k _ ↦ (hmom k).1.mul_const _,
    integral_finsetSum (P.C ∪ P.AB) fun k _ ↦ ((hmom k).1.const_mul _).mul_const _]
  have hA_eq : (∑ k ∈ P.A, ∫ ω, rewardMassA P μ W UA (gMix ω) z k ∂μT) = ∑ k ∈ P.A, mAvg k :=
    Finset.sum_congr rfl fun k hk ↦ by simp_rw [mAvg, strategyMoment_of_mem_A _ _ _ _ _ _ hk]
  have hAc_eq : (∑ k ∈ P.Ac, ∫ ω, condMeanReward P μ W z k * probA P μ W UA (gMix ω) z k ∂μT) =
      ∑ k ∈ P.Ac, condMeanReward P μ W z k * mAvg k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [integral_const_mul]; simp_rw [mAvg, strategyMoment_of_mem_Ac _ _ _ _ _ _ hk]
  have hcol_eq : (∑ k ∈ P.A, ∫ ω, rewardMassA P μ W UA (gMix ω) z k * probB P μ W UB gB z k ∂μT) +
      (∑ k ∈ P.B, ∫ ω, probA P μ W UA (gMix ω) z k * rewardMassB P μ W UB gB z k ∂μT) +
      (∑ k ∈ P.C ∪ P.AB,
        ∫ ω, condMeanReward P μ W z k * probA P μ W UA (gMix ω) z k * probB P μ W UB gB z k ∂μT) =
      ∫ ω', (∑ k : Fin n, (worstCaseOmega P μ W z k ω' * mAvg k) *
        (if gB (UB ω') (fun j : P.B ↦ W j.1 ω') z = k then (1 : ℝ) else 0)) ∂μ := by
    rw [integral_finsetSum Finset.univ fun k _ ↦
        integrable_mul_ind ((integrable_worstCaseOmega P μ hW_int z k).mul_const (mAvg k)) hαB k,
      P.sum_eq_sum_A_add_sum_Ac, P.sum_Ac_eq, ← add_assoc]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp_rw [worstCaseOmega_of_mem_A _ _ _ _ hk, one_mul, integral_const_mul, ← probB_def,
        integral_mul_const, mAvg, strategyMoment_of_mem_A _ _ _ _ _ _ hk]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp_rw [worstCaseOmega_of_mem_B _ _ _ _ hk, mul_assoc, mul_left_comm (W k _),
        integral_const_mul, ← rewardMassB_def, integral_mul_const, mAvg,
        strategyMoment_of_notMem_A _ _ _ _ _ _ (Finset.disjoint_right.mp P.disjoint_AB hk)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp_rw [worstCaseOmega_of_mem_CAB _ _ _ _ hk, integral_const_mul, ← probB_def, mAvg,
        strategyMoment_of_notMem_A _ _ _ _ _ _ (Finset.disjoint_right.mp P.disjoint_A_CAB hk)]
      rw [integral_mul_const, integral_const_mul, mul_assoc]
  rw [hA_eq, hAc_eq, hcol_eq]

/-- Rollout-averaged conditional expected utility of `algo1MixedStrategy` against the pure
worst-case opponent `algo1WorstCaseStrategyB` equals `algo1MixedUtilityA`. -/
theorem integral_condUtilityA_algo1WorstCaseStrategyB_eq {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    [IsFiniteMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_int : ∀ k, Integrable (W k) μ)
    {UA : Ω → ℝ} (hUA_meas : Measurable UA) (UB : Ω → ℝ) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) (μT : Measure ΩT) [IsFiniteMeasure μT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (T : ℕ) [NeZero T] :
    (∫ ω, condUtilityA P μ W UA UB (algo1MixedStrategy P μ hW hz V α WSeq T ω)
        (algo1WorstCaseStrategyB P μ hW UA hz V α μT WSeq T) z ∂μT) =
      algo1MixedUtilityA P μ hW UA hz V α μT WSeq T := by
  let mAvg : Fin n → ℝ := fun k ↦
    ∫ ω, strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k ∂μT
  have hαB : Measurable (fun ω' ↦ algo1WorstCaseStrategyB P μ hW UA hz V α μT WSeq T (UB ω')
      (fun j : P.B ↦ W j.1 ω') z) := by
    simp only [algo1WorstCaseStrategyB_apply]
    exact measurable_argMaxFin _ fun k ↦ (measurable_worstCaseOmega P μ hW_meas z k).mul_const _
  rw [integral_condUtilityA_algo1MixedStrategy_eq P μ hW hW_meas hW_int hUA_meas UB hz V α μT
    WSeq hWSeq_meas T _ hαB, algo1MixedUtilityA_def, worstCaseObj_def]
  congr 2; refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
  dsimp only [mAvg]
  rw [sum_mul_ite_eq' (fun k ↦ worstCaseOmega P μ W z k ω' * mAvg k), algo1WorstCaseStrategyB_apply]
  exact le_antisymm (Finset.le_sup' (fun k ↦ worstCaseOmega P μ W z k ω' * mAvg k)
      (Finset.mem_univ _))
    (Finset.sup'_le _ _ fun k _ ↦
      le_apply_argMaxFin (fun j ↦ worstCaseOmega P μ W z j ω' * mAvg j) k)

/-- Rollout-averaged conditional expected utility of `algo1MixedStrategy` against
`algo1WorstCaseStrategyB` equals `worstCaseObj` at the time-averaged expected `algo1RolloutXVec`. -/
theorem condUtilityA_algo1WorstCaseStrategyB_eq_worstCaseObj_avg_XVec {n : ℕ} [NeZero n]
    {Ω ΩT : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA)
    (hUA_indep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ) (hUA_meas : Measurable UA)
    (UB : Ω → ℝ) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (μT : Measure ΩT) [IsProbabilityMeasure μT]
    (WSeq : ℕ → Fin n → ΩT → ℝ) (UASeq : ℕ → ΩT → ℝ)
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hUASeq_meas : ∀ s, Measurable (UASeq s))
    (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (hRollout_indep : iIndepFun (fun s ω ↦ (UASeq s ω, fun k : Fin n ↦ WSeq s k ω)) μT)
    (T : ℕ) [NeZero T] :
    (∫ ω, condUtilityA P μ W UA UB (algo1MixedStrategy P μ hW hz V α WSeq T ω)
        (algo1WorstCaseStrategyB P μ hW UA hz V α μT WSeq T) z ∂μT) =
      worstCaseObj P μ W z ((1 / (T : ℝ)) • ∑ s ∈ Finset.range T,
        fun j ↦ ∫ ω, algo1RolloutXVec P μ hW hz V α WSeq s ω j ∂μT) :=
  (integral_condUtilityA_algo1WorstCaseStrategyB_eq P μ hW hW_meas
    (fun k ↦ integrable_of_sq_integrable (hW_meas k) (hW_sq k)) hUA_meas UB hz V α μT
    hWSeq_meas T).trans
    (worstCaseObj_avg_expectedXVec_eq P μ hW hW_meas hW_sq hUA_unif hUA_indep hUA_meas hz V α
      μT WSeq UASeq hWSeq_meas hUASeq_meas hWSeq_nonneg hWSeq_ident hRollout_indep T)

/-- For every opponent strategy `gB : StrategyB P`, `algo1MixedUtilityA` lower-bounds player A's
rollout-averaged conditional expected utility against `gB`. -/
theorem algo1MixedUtilityA_le_integral_condUtilityA {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    [IsFiniteMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_int : ∀ k, Integrable (W k) μ)
    {UA : Ω → ℝ} (hUA_meas : Measurable UA) {UB : Ω → ℝ} (hUB_meas : Measurable UB)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (μT : Measure ΩT) [IsFiniteMeasure μT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (T : ℕ) [NeZero T] (gB : StrategyB P) :
    algo1MixedUtilityA P μ hW UA hz V α μT WSeq T ≤
      ∫ ω, condUtilityA P μ W UA UB (algo1MixedStrategy P μ hW hz V α WSeq T ω) gB z ∂μT := by
  let mAvg : Fin n → ℝ := fun k ↦
    ∫ ω, strategyMoment P μ W UA (algo1MixedStrategy P μ hW hz V α WSeq T ω) z k ∂μT
  have hαB : Measurable (fun ω' ↦ gB (UB ω') (fun j : P.B ↦ W j.1 ω') z) :=
    gB.measurable_toFun.comp (hUB_meas.prodMk
      ((Measurable.of_eval fun j : P.B ↦ hW_meas j.1).prodMk measurable_const))
  rw [integral_condUtilityA_algo1MixedStrategy_eq P μ hW hW_meas hW_int hUA_meas UB hz V α μT
    WSeq hWSeq_meas T gB hαB, algo1MixedUtilityA_def, worstCaseObj_def]
  have hw_i : ∀ k, Integrable (fun ω' ↦ worstCaseOmega P μ W z k ω' * mAvg k) μ := fun k ↦
    (integrable_worstCaseOmega P μ hW_int z k).mul_const _
  have hle := integral_mono
    (integrable_finsetSum Finset.univ fun k _ ↦ integrable_mul_ind (hw_i k) hαB k)
    (integrable_finset_sup' (fun k ↦ (measurable_worstCaseOmega P μ hW_meas z k).mul_const _) hw_i)
    fun ω' ↦ by
      rw [sum_mul_ite_eq' (fun k ↦ worstCaseOmega P μ W z k ω' * mAvg k)]
      exact Finset.le_sup' (fun j ↦ worstCaseOmega P μ W z j ω' * mAvg j) (Finset.mem_univ _)
  dsimp only [mAvg] at hle; linarith

/-- Joint expectation on `μ.prod μT` of the realized conditional payoff `pluggedUtilityA` under
`algo1MixedStrategy` equals the rollout expectation of `condUtilityA`. -/
theorem integral_prod_pluggedUtilityA_algo1MixedStrategy_eq {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {UA UB : Ω → ℝ} (hIndep : iIndepFun (jointRV W UA UB) μ)
    (hW_meas : ∀ k, Measurable (W k)) (hW_int : ∀ k, Integrable (W k) μ)
    (hUA_meas : Measurable UA) (hUB_meas : Measurable UB)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (μT : Measure ΩT) [IsFiniteMeasure μT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (T : ℕ) [NeZero T] (gB : StrategyB P) :
    (∫ p, pluggedUtilityA P W UA UB
        (algo1MixedStrategy P μ hW hz V α WSeq T p.2) gB z p.1 ∂(μ.prod μT)) =
      ∫ ω, condUtilityA P μ W UA UB (algo1MixedStrategy P μ hW hz V α WSeq T ω) gB z ∂μT := by
  let F : Ω × ΩT → ℝ := fun p ↦ pluggedUtilityA P W UA UB
    (algo1MixedStrategy P μ hW hz V α WSeq T p.2) gB z p.1
  have hactA : Measurable (fun p : Ω × ΩT ↦
      actionA (algo1MixedStrategy P μ hW hz V α WSeq T p.2) (substZ P W z) UA p.1) := by
    simp_rw [actionA_substZ]
    exact (measurable_algo1MixedAction_prod P μ hW hW_meas hUA_meas hz V α hWSeq_meas T).comp
      measurable_swap
  have hactB : Measurable (fun p : Ω × ΩT ↦ actionB gB (substZ P W z) UB p.1) := by
    simp_rw [actionB_substZ]
    exact (gB.measurable_toFun.comp (hUB_meas.prodMk
      ((Measurable.of_eval fun j : P.B ↦ hW_meas j.1).prodMk measurable_const))).comp measurable_fst
  have hsubZ_m : ∀ k : Fin n, Measurable (substZ P W z k) := fun k ↦ by
    rw [funext (substZ_def P W z k)]; split_ifs <;> [exact measurable_const; exact hW_meas k]
  have hsubZ_i : ∀ k : Fin n, Integrable (substZ P W z k) μ := fun k ↦ by
    by_cases hk : k ∈ P.AB
    · exact (integrable_const _).congr (ae_of_all _ fun ω' ↦ (substZ_of_mem_AB P W z hk ω').symm)
    · exact (hW_int k).congr (ae_of_all _ fun ω' ↦ (substZ_of_notMem_AB P W z hk ω').symm)
  have hFm : Measurable F := by
    simp_rw [F, pluggedUtilityA_def, utilityA_def]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ((hsubZ_m k).comp measurable_fst).mul ?_
    exact (Measurable.ite (hactA (measurableSet_singleton k)) measurable_const
      measurable_const).sub ((measurable_const.mul
        (Measurable.ite (hactA (measurableSet_singleton k)) measurable_const measurable_const)).mul
        (Measurable.ite (hactB (measurableSet_singleton k)) measurable_const measurable_const))
  have h_prod_sup_int : Integrable F (μ.prod μT) := by
    refine ((integrable_finsetSum Finset.univ fun k _ ↦ (hsubZ_i k).norm).comp_fst μT).mono'
      hFm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [F]; rw [pluggedUtilityA_def, utilityA_eq_ite]
    let k₀ := actionA (algo1MixedStrategy P μ hW hz V α WSeq T p.2) (substZ P W z) UA p.1
    have hk₀_le := Finset.single_le_sum (f := fun k : Fin n ↦ ‖substZ P W z k p.1‖)
      (fun k _ ↦ norm_nonneg _) (Finset.mem_univ k₀)
    have hnn : 0 ≤ substZ P W z k₀ p.1 := by
      rw [substZ_def]; split_ifs with hk <;> [exact hz ⟨k₀, hk⟩; exact hW k₀ p.1]
    change ‖if _ = _ then substZ P W z k₀ p.1 / 2 else substZ P W z k₀ p.1‖ ≤ _
    split_ifs <;> rw [Real.norm_eq_abs]
    · rw [abs_of_nonneg (by positivity)]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hk₀_le; linarith
    · simpa only [Real.norm_eq_abs] using hk₀_le
  rw [integral_prod_symm F h_prod_sup_int]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ integral_pluggedUtilityA_eq_condUtilityA hIndep
    hW_meas hUA_meas hUB_meas hW_int (algo1MixedStrategy P μ hW hz V α WSeq T ω) gB z)

/-- Optimal worst-case expected utility of player A conditioned on `Z = z`, defined as the
supremum of `worstCaseObj` over all achievable conditional moment pairs. -/
noncomputable def optimalWorstCaseVal {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (z : P.AB → ℝ) : ℝ :=
  sSup ((fun qp : (P.A → ℝ) × (Fin n → ℝ) ↦
    worstCaseObj P μ W z (mergedMoment P qp.1 qp.2)) '' achievableSet P μ W UA z)

theorem optimalWorstCaseVal_def {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (z : P.AB → ℝ) :
    optimalWorstCaseVal P μ W UA z =
      sSup ((fun qp : (P.A → ℝ) × (Fin n → ℝ) ↦
        worstCaseObj P μ W z (mergedMoment P qp.1 qp.2)) '' achievableSet P μ W UA z) := (rfl)

/-- The achievable conditional moment set is nonempty whenever `n ≠ 0`. -/
theorem achievableSet_nonempty {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (z : P.AB → ℝ) : (achievableSet P μ W UA z).Nonempty :=
  let g0 : StrategyA P := StrategyA.ofPure P (fun _ _ ↦ 0) measurable_const
  ⟨(fun k ↦ rewardMassA P μ W UA g0 z k.1, probA P μ W UA g0 z),
    (mem_achievableSet_iff P μ W UA z _).mpr ⟨g0, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- The image of `achievableSet` under `worstCaseObj ∘ mergedMoment` is bounded above. -/
theorem bddAbove_worstCaseObj_achievableSet {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) (hW_meas : ∀ k, Measurable (W k))
    (hW_int : ∀ k, Integrable (W k) μ) (UA : Ω → ℝ) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) :
    BddAbove ((fun qp : (P.A → ℝ) × (Fin n → ℝ) ↦
      worstCaseObj P μ W z (mergedMoment P qp.1 qp.2)) '' achievableSet P μ W UA z) :=
  ⟨worstCaseObj P μ W z (boxUpper P μ W z), fun _ ⟨_, hqp, h⟩ ↦ h ▸
    worstCaseObj_monotone P μ hW hW_meas hW_int hz fun j ↦
      ((mem_boxSet_iff P μ W z).mp
        (mergedMoment_mem_boxSet_of_mem_achievableSet P μ hW hW_int hqp) j).2⟩

/-- Maximin game characterization: `optimalWorstCaseVal` equals player A's maximin conditional
expected utility `⨆ gA, ⨅ gB, condUtilityA P μ W UA UB gA gB z`. -/
theorem optimalWorstCaseVal_eq_iSup_iInf_condUtilityA {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hW_meas : ∀ k, Measurable (W k))
    (hW_int : ∀ k, Integrable (W k) μ) (UA : Ω → ℝ) {UB : Ω → ℝ} (hUB_meas : Measurable UB)
    (z : P.AB → ℝ) :
    optimalWorstCaseVal P μ W UA z =
      ⨆ gA : StrategyA P, ⨅ gB : StrategyB P, condUtilityA P μ W UA UB gA gB z := by
  let _ : Nonempty (StrategyB P) := ⟨StrategyB.ofPure P (fun _ _ ↦ 0) measurable_const⟩
  have hiInf : ∀ gA : StrategyA P,
      (⨅ gB : StrategyB P, condUtilityA P μ W UA UB gA gB z) =
        worstCaseObj P μ W z (strategyMoment P μ W UA gA z) := fun gA ↦ by
    have hbdd : BddBelow (Set.range fun gB : StrategyB P ↦ condUtilityA P μ W UA UB gA gB z) :=
      ⟨condUtilityA P μ W UA UB gA (worstCaseStrategyB P μ W UA gA z) z, fun _ ⟨gB, h⟩ ↦ h ▸
        condUtilityA_worstCaseStrategyB_le P μ hUB_meas hW_meas hW_int gA gB z⟩
    exact le_antisymm
      ((ciInf_le hbdd (worstCaseStrategyB P μ W UA gA z)).trans_eq
        (condUtilityA_worstCaseStrategyB_eq_worstCaseObj P μ hW_meas hW_int UA UB gA z))
      (le_ciInf fun gB ↦ (condUtilityA_worstCaseStrategyB_eq_worstCaseObj
          P μ hW_meas hW_int UA UB gA z).symm.trans_le
        (condUtilityA_worstCaseStrategyB_le P μ hUB_meas hW_meas hW_int gA gB z))
  simp_rw [hiInf]; rw [optimalWorstCaseVal_def, iSup]; congr 1; ext v; constructor
  · rintro ⟨qp, hqp, rfl⟩; rw [mem_achievableSet_iff] at hqp; obtain ⟨gA, hp, hq⟩ := hqp
    refine ⟨gA, congr_arg (worstCaseObj P μ W z) (funext fun k ↦ ?_)⟩
    by_cases hk : k ∈ P.A
    · rw [strategyMoment_of_mem_A _ _ _ _ _ _ hk, mergedMoment_of_mem_A _ _ _ hk, hq ⟨k, hk⟩]
    · rw [strategyMoment_of_notMem_A _ _ _ _ _ _ hk, mergedMoment_of_notMem_A _ _ _ hk, hp k]
  · rintro ⟨gA, rfl⟩
    refine ⟨(fun k ↦ rewardMassA P μ W UA gA z k.1, probA P μ W UA gA z),
      (mem_achievableSet_iff P μ W UA z _).mpr ⟨gA, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      congr_arg (worstCaseObj P μ W z) (funext fun k ↦ by
        by_cases hk : k ∈ P.A <;> simp [mergedMoment_of_mem_A, mergedMoment_of_notMem_A,
          strategyMoment_of_mem_A, strategyMoment_of_notMem_A, hk])⟩

/-! ### 2. Queue-Stability Bridge (`lemma:final_step`) -/

/-- Bounds `worstCaseObj` at the time-averaged primal iterate `(1 / T) ∑_{s=0}^{T-1} E[γ(s)]` by
`worstCaseObj` at `(1 / T) ∑_{s=0}^{T-1} E[x(s + 1)]` plus the `O(√α / T)` queue-stability
remainder. -/
theorem worstCaseObj_avg_gamma_le {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (μT : Measure ΩT) [IsProbabilityMeasure μT] (WSeq : ℕ → Fin n → ΩT → ℝ)
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (hV : 0 ≤ V) (hα : 0 < α) (hVα : V ^ 2 ≤ α) (T : ℕ) (hT : 0 < T) :
    worstCaseObj P μ W z ((1 / (T : ℝ)) • ∑ s ∈ Finset.range T,
        fun j ↦ ∫ ω, algo1RolloutGamma P μ hW hz V α WSeq s ω j ∂μT) ≤
      worstCaseObj P μ W z ((1 / (T : ℝ)) • ∑ s ∈ Finset.range T,
        fun j ↦ ∫ ω, algo1RolloutXVec P μ hW hz V α WSeq s ω j ∂μT) +
        (3 / (2 * (T : ℝ))) * ∑ k ∈ P.A,
          (Real.sqrt α + condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) +
        (3 / (2 * (T : ℝ))) * ∑ k ∈ P.Ac,
          (condMeanReward P μ W z k ^ 2 * Real.sqrt α +
            condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hW_int : ∀ k, Integrable (W k) μ := fun k ↦ integrable_of_sq_integrable (hW_meas k) (hW_sq k)
  have hE_nn := condMeanReward_nonneg P μ hW hz
  let gBar : Fin n → ℝ := (1 / (T : ℝ)) • ∑ s ∈ Finset.range T,
    fun j ↦ ∫ ω, algo1RolloutGamma P μ hW hz V α WSeq s ω j ∂μT
  let xBar : Fin n → ℝ := (1 / (T : ℝ)) • ∑ s ∈ Finset.range T,
    fun j ↦ ∫ ω, algo1RolloutXVec P μ hW hz V α WSeq s ω j ∂μT
  let d : Fin n → ℝ := fun j ↦ max ((1 / (T : ℝ)) * ∑ s ∈ Finset.range (T - 1),
    ∫ ω, (algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j -
      algo1RolloutXVec P μ hW hz V α WSeq s ω j) ∂μT) 0
  have hg_le : gBar ≤ xBar + d := fun j ↦ by
    have hT_eq : T = (T - 1) + 1 := (Nat.sub_add_cancel hT).symm
    have hg_shift : gBar j = (1 / (T : ℝ)) * ∑ s ∈ Finset.range (T - 1),
        ∫ ω, algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j ∂μT := by
      dsimp only [gBar]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      conv_lhs => rw [hT_eq, Finset.sum_range_succ']; rw [← hT_eq]; simp
      simp only [one_div]
    have hx_split : xBar j = ((1 / (T : ℝ)) * ∑ s ∈ Finset.range (T - 1),
        ∫ ω, algo1RolloutXVec P μ hW hz V α WSeq s ω j ∂μT) +
        (1 / (T : ℝ)) * ∫ ω, algo1RolloutXVec P μ hW hz V α WSeq (T - 1) ω j ∂μT := by
      dsimp only [xBar]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      conv_lhs => rw [hT_eq, Finset.sum_range_succ]; rw [← hT_eq]; rw [mul_add]
    have hx_last_nn : 0 ≤ (1 / (T : ℝ)) *
        ∫ ω, algo1RolloutXVec P μ hW hz V α WSeq (T - 1) ω j ∂μT := mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ by
        rw [algo1RolloutXVec_eq_actionXVec P μ hW hz V α WSeq (T - 1) ω j]
        exact actionXVec_nonneg P
          (fun k ↦ (xSampOfWSeq_def P WSeq (T - 1) ω k).symm ▸ hWSeq_nonneg (T - 1) k.1 ω) _ j)
    have hdiff_eq : (1 / (T : ℝ)) * ∑ s ∈ Finset.range (T - 1),
        ∫ ω, (algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j -
          algo1RolloutXVec P μ hW hz V α WSeq s ω j) ∂μT =
        ((1 / (T : ℝ)) * ∑ s ∈ Finset.range (T - 1),
          ∫ ω, algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j ∂μT) -
        ((1 / (T : ℝ)) * ∑ s ∈ Finset.range (T - 1),
          ∫ ω, algo1RolloutXVec P μ hW hz V α WSeq s ω j ∂μT) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]; exact congr_arg _ <| Finset.sum_congr rfl fun s _ ↦
        have hi := integrable_algo1RolloutGamma_and_XVec P hW hW_meas hW_sq hz V α
          hWSeq_meas hWSeq_nonneg hWSeq_ident s j
        integral_sub hi.1 hi.2.1
    simp only [Pi.add_apply]; linarith [le_max_left ((1 / (T : ℝ)) * ∑ s ∈ Finset.range (T - 1),
      ∫ ω, (algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j -
        algo1RolloutXVec P μ hW hz V α WSeq s ω j) ∂μT) 0]
  have hmono := worstCaseObj_monotone P μ hW hW_meas hW_int hz hg_le
  have hlip : worstCaseObj P μ W z (xBar + d) - worstCaseObj P μ W z xBar ≤
      (3 / 2 : ℝ) * ∑ k ∈ P.A, d k +
        (3 / 2 : ℝ) * ∑ k ∈ P.Ac, condMeanReward P μ W z k * d k := by
    have hd_nn : ∀ j, 0 ≤ d j := fun _ ↦ le_max_right _ _
    simpa [abs_of_nonneg (hd_nn _)] using (le_abs_self _).trans
      (abs_worstCaseObj_sub_le P μ hW hW_meas hW_int hz (xBar + d) xBar)
  have hd_bound : ∀ k : Fin n, d k ≤
      ((baseWeight P (condMeanReward P μ W z) k + 2 * Real.sqrt 2 * boxUpper P μ W z k) *
        Real.sqrt α + boxUpper P μ W z k) / (T : ℝ) := fun k ↦
    (max_avg_expected_algo1RolloutGamma_sub_XVec_le P μ hW hW_meas hW_sq hz V α μT WSeq
      hWSeq_meas hWSeq_nonneg hWSeq_ident hT k).trans <| (div_le_div_of_nonneg_right (integral_mono
        (integrable_algo1RolloutQ_and_sq P μ hW hz V α (μT := μT) hWSeq_meas hWSeq_nonneg
          (T - 1) k).1 (integrable_const _) fun ω ↦ by
          rw [algo1RolloutQ_def]
          exact algo1Q_le P (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) V α
            (condMeanReward P μ W z) (fun t ↦ xSampOfWSeq P WSeq t ω)
            (fun t ↦ ωSampOfWSeq P μ W z WSeq t ω) hV hα hVα hE_nn
            (fun t i ↦ (xSampOfWSeq_def P WSeq t ω i).symm ▸ hWSeq_nonneg t i.1 ω)
            (fun t i ↦ ωSampOfWSeq_nonneg P μ hW hz hWSeq_nonneg t ω i) k (T - 1))
        hT_pos.le).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have hsumA_le : (3 / 2 : ℝ) * ∑ k ∈ P.A, d k ≤ (3 / (2 * (T : ℝ))) * ∑ k ∈ P.A,
      (Real.sqrt α + condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ (hd_bound k).trans_eq <| by
      rw [baseWeight_of_mem_A _ _ hk, boxUpper_of_mem_A _ _ _ _ hk]) (by positivity)).trans_eq ?_
    rw [← Finset.sum_div, show ∑ k ∈ P.A, ((1 + 2 * Real.sqrt 2 * condMeanReward P μ W z k) *
      Real.sqrt α + condMeanReward P μ W z k) = ∑ k ∈ P.A, (Real.sqrt α +
      condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have hsumAc_le : (3 / 2 : ℝ) * ∑ k ∈ P.Ac, condMeanReward P μ W z k * d k ≤
      (3 / (2 * (T : ℝ))) * ∑ k ∈ P.Ac, (condMeanReward P μ W z k ^ 2 * Real.sqrt α +
        condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦
      (mul_le_mul_of_nonneg_left (hd_bound k) (hE_nn k)).trans_eq <| by
        have hkA := P.mem_Ac_iff.mp hk
        rw [baseWeight_of_notMem_A _ _ hkA, boxUpper_of_notMem_A _ _ _ _ hkA])
      (by positivity)).trans_eq ?_
    rw [show ∑ k ∈ P.Ac, condMeanReward P μ W z k *
        (((condMeanReward P μ W z k + 2 * Real.sqrt 2 * 1) * Real.sqrt α + 1) / (T : ℝ)) =
        (∑ k ∈ P.Ac, (condMeanReward P μ W z k ^ 2 * Real.sqrt α +
          condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1))) / (T : ℝ) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  linarith

/-! ### 3. Main Theorem `lemma:perf_eval` and `O(ε)` Optimality Corollary -/

section PerfEval
variable {n : ℕ} [NeZero n] {Ω ΩT : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩT]
  (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
  {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
  (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
  {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA)
  (hUA_indep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ) (hUA_meas : Measurable UA)
  {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
  (μT : Measure ΩT) [IsProbabilityMeasure μT]
  (WSeq : ℕ → Fin n → ΩT → ℝ) (UASeq : ℕ → ΩT → ℝ)
  (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hUASeq_meas : ∀ s, Measurable (UASeq s))
  (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
  (hWSeq_ident : ∀ s,
    μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
  (hUASeq_unif : ∀ s, IsUniformUnit μT (UASeq s))
  (hRollout_indep : iIndepFun (fun s ω ↦ (UASeq s ω, fun k : Fin n ↦ WSeq s k ω)) μT)
  (hStep_indep : ∀ s, IndepFun (UASeq s) (fun ω (k : Fin n) ↦ WSeq s k ω) μT)

omit hUA_unif hUA_indep hUA_meas hUASeq_unif hStep_indep in
include hW_meas hW_sq hWSeq_meas hWSeq_nonneg hWSeq_ident hUASeq_meas hRollout_indep in
private lemma integral_onlineObj_and_worstCaseObj_gamma (s : ℕ) :
    (∫ ω, onlineObj P (condMeanReward P μ W z) (ωSampOfWSeq P μ W z WSeq s ω)
      (algo1RolloutGamma P μ hW hz V α WSeq s ω) ∂μT) =
      ∫ ω, worstCaseObj P μ W z (algo1RolloutGamma P μ hW hz V α WSeq s ω) ∂μT ∧
    (∫ ω, worstCaseObj P μ W z (algo1RolloutGamma P μ hW hz V α WSeq s ω) ∂μT) ≤
      worstCaseObj P μ W z (fun j ↦ ∫ ω, algo1RolloutGamma P μ hW hz V α WSeq s ω j ∂μT) := by
  have hW_int : ∀ k, Integrable (W k) μ := fun k ↦ integrable_of_sq_integrable (hW_meas k) (hW_sq k)
  let γ := algo1RolloutGamma P μ hW hz V α WSeq s
  have hγm := (measurable_algo1RolloutQ_gamma P μ hW hz V α hWSeq_meas s).2
  have hγ_int := integrable_algo1RolloutGamma P μ hW hz V α (μT := μT) hWSeq_meas s
  let Ψ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun qg w ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ qg.2 k * rolloutOmegaVal P μ W z w k
  have hΨm : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦ Ψ p.1 p.2) := by
    convert Finset.measurable_sup' Finset.univ_nonempty
      (f := fun k (p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) ↦
        p.1.2 k * rolloutOmegaVal P μ W z p.2 k)
      (fun k _ ↦ ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_rolloutOmegaVal P μ W z k).comp measurable_snd)) using 1
    ext p; simp [Ψ, Finset.sup'_apply]
  have hΨi : Integrable (fun ω ↦ Ψ (algo1RolloutQ P μ hW hz V α WSeq s ω, γ ω)
      (fun k ↦ WSeq s k ω)) μT := integrable_of_nonneg_le
    (hΨm.comp (((measurable_algo1RolloutQ_gamma P μ hW hz V α hWSeq_meas s).1.prodMk hγm).prodMk
      (Measurable.of_eval (hWSeq_meas s))))
    (integrable_finsetSum _ fun k _ ↦ (integrable_ωSampOfWSeq P hW_meas hW_sq hWSeq_meas
      hWSeq_ident z s k).const_mul (boxUpper P μ W z k))
    (fun ω ↦ ((mul_nonneg (algo1RolloutGamma_bounds P μ hW hz V α WSeq s ω 0).1
        (ωSampOfWSeq_nonneg P μ hW hz hWSeq_nonneg s ω 0)).trans_eq
        (by rw [rolloutOmegaVal_wSeq])).trans
      (Finset.le_sup' (fun k ↦ γ ω k * rolloutOmegaVal P μ W z (fun j ↦ WSeq s j ω) k)
        (Finset.mem_univ 0)))
    (fun ω ↦ Finset.sup'_le _ _ fun k _ ↦ by
      dsimp only [Ψ]; rw [rolloutOmegaVal_wSeq]
      exact (mul_le_mul_of_nonneg_right (algo1RolloutGamma_bounds P μ hW hz V α WSeq s ω k).2
        (ωSampOfWSeq_nonneg P μ hW hz hWSeq_nonneg s ω k)).trans
        (Finset.single_le_sum (fun r _ ↦ mul_nonneg (boxUpper_nonneg P μ hW hz r)
          (ωSampOfWSeq_nonneg P μ hW hz hWSeq_nonneg s ω r)) (Finset.mem_univ k)))
  have hstep := integral_rollout_indep_step P μ hW hW_meas hz V α hWSeq_meas hUASeq_meas
    hWSeq_ident hRollout_indep hΨm s hΨi
  have hinner_id : ∀ ω, (∫ ω', Ψ (algo1RolloutQ P μ hW hz V α WSeq s ω, γ ω) (fun k ↦ W k ω') ∂μ) =
      ∫ ω', Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ worstCaseOmega P μ W z j ω' * γ ω j) ∂μ := fun ω ↦
    integral_congr_ae (ae_of_all _ fun ω' ↦ by
      dsimp only [Ψ]; congr 1; ext j; rw [mul_comm, rolloutOmegaVal_def, worstCaseOmega_def])
  have hsup_int_T := (funext hinner_id) ▸ hstep.2
  have hlin_int : Integrable (fun ω ↦ (∑ j ∈ P.A, γ ω j) +
      ∑ j ∈ P.Ac, condMeanReward P μ W z j * γ ω j) μT :=
    (integrable_finsetSum P.A fun j _ ↦ hγ_int j).add
      (integrable_finsetSum P.Ac fun j _ ↦ (hγ_int j).const_mul _)
  have hΨ_eq_ω : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin n ↦ γ ω k * ωSampOfWSeq P μ W z WSeq s ω k)) =
      fun ω ↦ Ψ (algo1RolloutQ P μ hW hz V α WSeq s ω, γ ω) (fun k ↦ WSeq s k ω) :=
    funext fun ω ↦ by dsimp only [Ψ]; simp_rw [rolloutOmegaVal_wSeq]
  have heq_part : (∫ ω, onlineObj P (condMeanReward P μ W z) (ωSampOfWSeq P μ W z WSeq s ω)
      (γ ω) ∂μT) = ∫ ω, worstCaseObj P μ W z (γ ω) ∂μT := by
    simp_rw [onlineObj_def, worstCaseObj_def]
    rw [integral_sub hlin_int ((hΨ_eq_ω.symm ▸ hΨi).const_mul _),
      integral_sub hlin_int (hsup_int_T.const_mul _), integral_const_mul, integral_const_mul]
    congr 2; rw [hΨ_eq_ω]; exact hstep.1.trans (integral_congr_ae (ae_of_all _ hinner_id))
  let G : Ω × ΩT → ℝ := fun p ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin n ↦ worstCaseOmega P μ W z j p.1 * γ p.2 j)
  have hω_m := measurable_worstCaseOmega P μ hW_meas z
  have hGm : Measurable G := by
    convert Finset.measurable_sup' Finset.univ_nonempty
      (f := fun j (p : Ω × ΩT) ↦ worstCaseOmega P μ W z j p.1 * γ p.2 j)
      (fun j _ ↦ ((hω_m j).comp measurable_fst).mul
        ((measurable_pi_apply j).comp (hγm.comp measurable_snd))) using 1
    ext p; simp only [G, Finset.sup'_apply]
  have hw0 : ∀ ω' : Ω, ∀ k, 0 ≤ worstCaseOmega P μ W z k ω' := fun ω' k ↦ by
    rw [worstCaseOmega_def]; split_ifs <;>
      [exact zero_le_one; exact hW k ω'; exact condMeanReward_nonneg P μ hW hz k]
  have hG_int : Integrable G (μ.prod μT) := integrable_of_nonneg_le hGm
    (integrable_finsetSum _ fun j _ ↦
      ((integrable_worstCaseOmega P μ hW_int z j).mul_const (boxUpper P μ W z j)).comp_fst μT)
    (fun p ↦ (mul_nonneg (hw0 p.1 0) (algo1RolloutGamma_bounds P μ hW hz V α WSeq s p.2 0).1).trans
      (Finset.le_sup' (fun j ↦ worstCaseOmega P μ W z j p.1 * γ p.2 j) (Finset.mem_univ 0)))
    (fun p ↦ Finset.sup'_le _ _ fun j _ ↦
      (mul_le_mul_of_nonneg_left (algo1RolloutGamma_bounds P μ hW hz V α WSeq s p.2 j).2
        (hw0 p.1 j)).trans (Finset.single_le_sum (fun r _ ↦ mul_nonneg (hw0 p.1 r)
          (boxUpper_nonneg P μ hW hz r)) (Finset.mem_univ j)))
  have hsup_ge : (∫ ω', Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ worstCaseOmega P μ W z j ω' * ∫ ω, γ ω j ∂μT) ∂μ) ≤
      ∫ ω, (∫ ω', G (ω', ω) ∂μ) ∂μT := by
    calc ∫ ω', Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ worstCaseOmega P μ W z j ω' * ∫ ω, γ ω j ∂μT) ∂μ
        ≤ ∫ ω', (∫ ω, G (ω', ω) ∂μT) ∂μ :=
          integral_mono (integrable_finset_sup' (fun j ↦ (hω_m j).mul_const _) fun j ↦
              (integrable_worstCaseOmega P μ hW_int z j).mul_const (∫ ω, γ ω j ∂μT))
            hG_int.integral_prod_left fun ω' ↦ Finset.sup'_le _ _ fun j _ ↦ by
              rw [← integral_const_mul]
              exact integral_mono ((hγ_int j).const_mul _) (integrable_finset_sup'
                (fun i ↦ (measurable_const :
                    Measurable (fun _ : ΩT ↦ worstCaseOmega P μ W z i ω')).mul
                  ((measurable_pi_apply i).comp hγm))
                (fun i ↦ (hγ_int i).const_mul (worstCaseOmega P μ W z i ω')))
                fun ω ↦ Finset.le_sup' (fun k ↦ worstCaseOmega P μ W z k ω' * γ ω k)
                  (Finset.mem_univ j)
      _ = ∫ p, G p ∂(μ.prod μT) := (integral_prod G hG_int).symm
      _ = ∫ ω, (∫ ω', G (ω', ω) ∂μ) ∂μT := integral_prod_symm G hG_int
  refine ⟨heq_part, ?_⟩; simp_rw [worstCaseObj_def]
  rw [integral_sub hlin_int (hsup_int_T.const_mul _),
    integral_add (integrable_finsetSum P.A fun j _ ↦ hγ_int j)
      (integrable_finsetSum P.Ac fun j _ ↦ (hγ_int j).const_mul _),
    integral_finsetSum P.A fun j _ ↦ hγ_int j,
    integral_finsetSum P.Ac fun j _ ↦ (hγ_int j).const_mul _, integral_const_mul]
  simp_rw [integral_const_mul]; linarith

include hW_meas hW_sq hUA_unif hUA_indep hUA_meas hWSeq_meas hUASeq_meas hWSeq_nonneg
  hWSeq_ident hUASeq_unif hRollout_indep hStep_indep in
private lemma algo1_one_step_drift_penalty (hV : 0 < V) (hα : 0 < α)
    {qpStar : (P.A → ℝ) × (Fin n → ℝ)} (hqpStar : qpStar ∈ achievableSet P μ W UA z) (s : ℕ) :
    (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, algo1RolloutQ P μ hW hz V α WSeq (s + 1) ω j ^ 2 ∂μT -
      (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, algo1RolloutQ P μ hW hz V α WSeq s ω j ^ 2 ∂μT -
      V * (V * algo1D2 P μ W z / (16 * α)) ≤
      algo1D1 P μ W z - V * worstCaseObj P μ W z (mergedMoment P qpStar.1 qpStar.2) +
        V * ∫ ω, worstCaseObj P μ W z (algo1RolloutGamma P μ hW hz V α WSeq s ω) ∂μT +
        α * ∑ j : Fin n, ∫ ω, (mergedMoment P qpStar.1 qpStar.2 j -
          algo1RolloutGamma P μ hW hz V α WSeq s ω j) ^ 2 ∂μT -
        α * ∑ j : Fin n, ∫ ω, (mergedMoment P qpStar.1 qpStar.2 j -
          algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j) ^ 2 ∂μT := by
  have hW_int : ∀ k, Integrable (W k) μ := fun k ↦ integrable_of_sq_integrable (hW_meas k) (hW_sq k)
  have hE_nn := condMeanReward_nonneg P μ hW hz
  let Q := algo1RolloutQ P μ hW hz V α WSeq; let γ := algo1RolloutGamma P μ hW hz V α WSeq
  let E := condMeanReward P μ W z; let u := boxUpper P μ W z
  let yStar := mergedMoment P qpStar.1 qpStar.2; let ωS := ωSampOfWSeq P μ W z WSeq s
  have hyStar_box := (mem_boxSet_iff P μ W z).mp
    (mergedMoment_mem_boxSet_of_mem_achievableSet P μ hW hW_int hqpStar)
  let L1 : ΩT → ℝ := fun ω ↦ -(V ^ 2 / (4 * α)) * ((P.A.card : ℝ) + ∑ j ∈ P.Ac, E j ^ 2) -
    V ^ 2 / (16 * α) * ∑ j : Fin n, ωS ω j ^ 2
  let L2 : ΩT → ℝ := fun ω ↦ ∑ j : Fin n, Q s ω j * (γ (s + 1) ω j - yStar j)
  let R1 : ΩT → ℝ := fun ω ↦ -V * (onlineObj P E (ωS ω) yStar - onlineObj P E (ωS ω) (γ s ω))
  let R2 : ΩT → ℝ := fun ω ↦ α * ∑ j : Fin n, (yStar j - γ s ω j) ^ 2
  let R3 : ΩT → ℝ := fun ω ↦ α * ∑ j : Fin n, (yStar j - γ (s + 1) ω j) ^ 2
  have hpt_step : ∀ ω : ΩT, L1 ω + L2 ω ≤ R1 ω + R2 ω - R3 ω := fun ω ↦ by
    let g' := onlineSubgrad P E (ωS ω) (γ s ω)
    have hγ_succ : γ (s + 1) ω = p3Sol u (boxUpper_nonneg P μ hW hz) α V (Q s ω) g' (γ s ω) := by
      dsimp only [γ, Q, g', E, u, ωS]
      rw [algo1RolloutGamma_def, algo1Gamma_succ, ← algo1RolloutQ_def, ← algo1RolloutGamma_def]
    have hpush := p3Obj_pushBack_le u (boxUpper_nonneg P μ hW hz) hα V (Q s ω) g' (γ s ω)
      yStar (mem_coordBox_iff.mpr hyStar_box)
    rw [← hγ_succ] at hpush; simp only [p3Obj_def] at hpush
    have hnabla := bound_on_nabla P hE_nn (ωSampOfWSeq_nonneg P μ hW hz hWSeq_nonneg s ω)
      hα V (γ s ω) (γ (s + 1) ω)
    have hV_subg : -V * ∑ j : Fin n, g' j * (yStar j - γ s ω j) ≤ R1 ω := by
      have := onlineObj_sub_le_inner_onlineSubgrad P E (ωS ω) (γ s ω) yStar; nlinarith
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hnabla hV_subg ⊢
    change -(V ^ 2 / (4 * α)) * (↑(#P.A) + ∑ j ∈ P.Ac, E j ^ 2) -
        V ^ 2 / (16 * α) * ∑ j : Fin n, ωS ω j ^ 2 ≤
      -V * (∑ j, g' j * γ (s + 1) ω j - ∑ j, g' j * γ s ω j) +
        α * ∑ j, (γ (s + 1) ω j - γ s ω j) ^ 2 at hnabla
    have hL2 : L2 ω = ∑ j, Q s ω j * γ (s + 1) ω j - ∑ j, Q s ω j * yStar j := by
      dsimp only [L2]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    dsimp only [L1, R1, R2, R3]; linarith
  have hω_sq :=
    integrable_and_integral_sum_ωSampOfWSeq_sq P hW_meas hW_sq hWSeq_meas hWSeq_ident z s
  have hγ_diff_sq_int : ∀ t : ℕ, ∀ j : Fin n, Integrable (fun ω ↦ (yStar j - γ t ω j) ^ 2) μT :=
    fun t j ↦ integrable_of_nonneg_le ((measurable_const.sub ((measurable_pi_apply j).comp
        (measurable_algo1RolloutQ_gamma P μ hW hz V α hWSeq_meas t).2)).pow_const 2)
      (integrable_const ((|yStar j| + u j) ^ 2)) (fun _ ↦ sq_nonneg _) (fun ω ↦ by
        have hγb := algo1RolloutGamma_bounds P μ hW hz V α WSeq t ω j
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (yStar j - γ t ω j))
          (abs_le.mpr ⟨by linarith [neg_abs_le (yStar j), hγb.2],
            by linarith [le_abs_self (yStar j), hγb.1]⟩) 2)
  have hQγy_int : ∀ j : Fin n, Integrable (fun ω ↦ Q s ω j * (γ (s + 1) ω j - yStar j)) μT :=
    fun j ↦ by
      simp_rw [mul_sub]; exact (integrable_algo1RolloutGamma_and_XVec P hW hW_meas hW_sq hz V α
        hWSeq_meas hWSeq_nonneg hWSeq_ident s j).2.2.1.sub ((integrable_algo1RolloutQ_and_sq P μ
          hW hz V α (μT := μT) hWSeq_meas hWSeq_nonneg s j).1.mul_const _)
  have hsup_yStar : Integrable (fun ω ↦
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ yStar k * ωS ω k) μT :=
    integrable_finset_sup'
      (fun k ↦ measurable_const.mul (measurable_ωSampOfWSeq P μ W z hWSeq_meas s k))
      (fun k ↦ (integrable_ωSampOfWSeq P hW_meas hW_sq hWSeq_meas hWSeq_ident z s k).const_mul _)
  have hon_yStar_int : Integrable (fun ω ↦ onlineObj P E (ωS ω) yStar) μT := by
    simp only [onlineObj_def]; exact (integrable_const _).sub (hsup_yStar.const_mul _)
  have hon_γ_int : Integrable (fun ω ↦ onlineObj P E (ωS ω) (γ s ω)) μT := by
    simp only [onlineObj_def]
    have hγm := (measurable_algo1RolloutQ_gamma P μ hW hz V α hWSeq_meas s).2
    have hγi := integrable_algo1RolloutGamma P μ hW hz V α (μT := μT) hWSeq_meas s
    refine ((integrable_finsetSum _ fun j _ ↦ hγi j).add
      (integrable_finsetSum _ fun j _ ↦ (hγi j).const_mul _)).sub
      ((integrable_finset_sup' (fun k ↦ ((measurable_pi_apply k).comp hγm).mul
          (measurable_ωSampOfWSeq P μ W z hWSeq_meas s k)) fun k ↦ integrable_of_nonneg_le
        (((measurable_pi_apply k).comp hγm).mul (measurable_ωSampOfWSeq P μ W z hWSeq_meas s k))
        ((integrable_ωSampOfWSeq P hW_meas hW_sq hWSeq_meas hWSeq_ident z s k).const_mul (u k))
        (fun ω ↦ mul_nonneg (algo1RolloutGamma_bounds P μ hW hz V α WSeq s ω k).1
          (ωSampOfWSeq_nonneg P μ hW hz hWSeq_nonneg s ω k))
        (fun ω ↦ mul_le_mul_of_nonneg_right (algo1RolloutGamma_bounds P μ hW hz V α WSeq s ω k).2
          (ωSampOfWSeq_nonneg P μ hW hz hWSeq_nonneg s ω k))).const_mul _)
  have hl1 : Integrable L1 μT := (integrable_const _).sub (hω_sq.1.const_mul _)
  have hl2 : Integrable L2 μT := integrable_finsetSum _ fun j _ ↦ hQγy_int j
  have hr1 : Integrable R1 μT := (hon_yStar_int.sub hon_γ_int).const_mul (-V)
  have hr2 : Integrable R2 μT := (integrable_finsetSum _ fun j _ ↦ hγ_diff_sq_int s j).const_mul α
  have hr3 : Integrable R3 μT :=
    (integrable_finsetSum _ fun j _ ↦ hγ_diff_sq_int (s + 1) j).const_mul α
  have hr12 : Integrable (fun ω ↦ R1 ω + R2 ω) μT := hr1.add hr2
  have hint_step := integral_mono (hl1.add hl2) (hr12.sub hr3) hpt_step
  change (∫ ω, L1 ω + L2 ω ∂μT) ≤ ∫ ω, (R1 ω + R2 ω) - R3 ω ∂μT at hint_step
  rw [integral_add hl1 hl2, integral_sub hr12 hr3, integral_add hr1 hr2] at hint_step
  dsimp only [L1, L2, R1, R2, R3] at hint_step
  rw [integral_sub (integrable_const _) (hω_sq.1.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_finsetSum _ fun j _ ↦ hQγy_int j,
    integral_const_mul (-V), integral_sub hon_yStar_int hon_γ_int, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun j _ ↦ hγ_diff_sq_int s j,
    integral_finsetSum _ fun j _ ↦ hγ_diff_sq_int (s + 1) j] at hint_step
  have hD2_id : (V ^ 2 / (4 * α)) * ((P.A.card : ℝ) + ∑ j ∈ P.Ac, E j ^ 2) +
      V ^ 2 / (16 * α) * ∫ ω, ∑ j : Fin n, ωS ω j ^ 2 ∂μT =
      V * (V * algo1D2 P μ W z / (16 * α)) := by
    rw [hω_sq.2, algo1D2_def, ← Finset.mul_sum]; dsimp only [E]; field_simp; ring
  have hyStar_obj : (∫ ω, onlineObj P E (ωS ω) yStar ∂μT) = worstCaseObj P μ W z yStar := by
    dsimp only [E, ωS]; simp only [onlineObj_def, worstCaseObj_def]
    rw [integral_sub (integrable_const _) (hsup_yStar.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul,
      integral_sup_ωSampOfWSeq_eq P hW_meas hWSeq_meas hWSeq_ident z s yStar]
  have hγ_obj := (integral_onlineObj_and_worstCaseObj_gamma P μ hW hW_meas hW_sq hz V α μT
    WSeq UASeq hWSeq_meas hUASeq_meas hWSeq_nonneg hWSeq_ident hRollout_indep s).1
  have hdrf := lyapunovDrift_le P μ hW hW_meas hW_sq hUA_unif hUA_indep hUA_meas hz V α μT
    WSeq UASeq hWSeq_meas hUASeq_meas hWSeq_nonneg hWSeq_ident hUASeq_unif hRollout_indep
    hStep_indep hqpStar s
  dsimp only [Q, γ, yStar, ωS] at hint_step; rw [hyStar_obj, hγ_obj] at hint_step
  linarith [hint_step, hD2_id, hdrf]

include hW_meas hW_sq hUA_unif hUA_indep hUA_meas hWSeq_meas hUASeq_meas hWSeq_nonneg
  hWSeq_ident hUASeq_unif hRollout_indep hStep_indep in
/-- Finite-horizon worst-case expected utility guarantee of Algorithm 1 against any achievable
conditional moment pair `(qStar, pStar)`. -/
theorem algo1_worstCase_perf_eval (hV : 0 < V) (hα : 0 < α) (hVα : V ^ 2 ≤ α)
    {qpStar : (P.A → ℝ) × (Fin n → ℝ)} (hqpStar : qpStar ∈ achievableSet P μ W UA z)
    (T : ℕ) [NeZero T] :
    worstCaseObj P μ W z (mergedMoment P qpStar.1 qpStar.2) -
        algo1D1 P μ W z / V - V * algo1D2 P μ W z / (16 * α) -
        α * algo1D3 P μ W z / (V * (T : ℝ)) -
        (3 / (2 * (T : ℝ))) * ∑ k ∈ P.A,
          (Real.sqrt α + condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) -
        (3 / (2 * (T : ℝ))) * ∑ k ∈ P.Ac,
          (condMeanReward P μ W z k ^ 2 * Real.sqrt α +
            condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) ≤
      algo1MixedUtilityA P μ hW UA hz V α μT WSeq T := by
  have hT := NeZero.pos T; have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hW_int : ∀ k, Integrable (W k) μ := fun k ↦ integrable_of_sq_integrable (hW_meas k) (hW_sq k)
  let Q := algo1RolloutQ P μ hW hz V α WSeq; let γ := algo1RolloutGamma P μ hW hz V α WSeq
  let yStar := mergedMoment P qpStar.1 qpStar.2
  have hyStar_box := (mem_boxSet_iff P μ W z).mp
    (mergedMoment_mem_boxSet_of_mem_achievableSet P μ hW hW_int hqpStar)
  have htele := Finset.sum_le_sum (s := Finset.range T) fun s _ ↦
    algo1_one_step_drift_penalty P μ hW hW_meas hW_sq hUA_unif hUA_indep hUA_meas hz
      V α μT WSeq UASeq hWSeq_meas hUASeq_meas hWSeq_nonneg hWSeq_ident hUASeq_unif hRollout_indep
      hStep_indep hV hα hqpStar s
  have htele_L : ∑ s ∈ Finset.range T, ((1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, Q (s + 1) ω j ^ 2 ∂μT -
        (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, Q s ω j ^ 2 ∂μT) =
      (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, Q T ω j ^ 2 ∂μT := by
    rw [Finset.sum_range_sub (fun s ↦ (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, Q s ω j ^ 2 ∂μT) T]; simp [Q]
  have htele_γ : ∑ s ∈ Finset.range T, (α * ∑ j : Fin n, ∫ ω, (yStar j - γ s ω j) ^ 2 ∂μT -
        α * ∑ j : Fin n, ∫ ω, (yStar j - γ (s + 1) ω j) ^ 2 ∂μT) ≤ α * algo1D3 P μ W z := by
    rw [Finset.sum_range_sub' (fun s ↦ α * ∑ j : Fin n, ∫ ω, (yStar j - γ s ω j) ^ 2 ∂μT) T]
    have h0 : ∑ j : Fin n, ∫ ω, (yStar j - γ 0 ω j) ^ 2 ∂μT ≤ algo1D3 P μ W z := by
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        ((sum_indicator_A_Ac P _ 1).trans (by rw [mul_one, algo1D3_def]))
      simp only [γ, algo1RolloutGamma_zero, Pi.zero_apply, sub_zero, integral_const,
        probReal_univ, one_smul]; have h1 := hyStar_box j; by_cases hj : j ∈ P.A <;>
        [simp only [hj, ↓reduceIte]; simp only [hj, ↓reduceIte]]
      · rw [boxUpper_of_mem_A _ _ _ _ hj] at h1; exact pow_le_pow_left₀ h1.1 h1.2 2
      · rw [boxUpper_of_notMem_A _ _ _ _ hj] at h1; nlinarith [h1.1, h1.2]
    nlinarith [mul_nonneg hα.le (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _ :
      0 ≤ ∑ j : Fin n, ∫ ω, (yStar j - γ T ω j) ^ 2 ∂μT)]
  have hjensen : ∑ s ∈ Finset.range T, ∫ ω, worstCaseObj P μ W z (γ s ω) ∂μT ≤
      (T : ℝ) * worstCaseObj P μ W z ((1 / (T : ℝ)) • ∑ s ∈ Finset.range T,
        fun j ↦ ∫ ω, γ s ω j ∂μT) := by
    have hconc := (concaveOn_worstCaseObj P μ hW_meas hW_int z).le_map_sum
      (t := Finset.range T) (w := fun _ ↦ (1 / (T : ℝ))) (p := fun s j ↦ ∫ ω, γ s ω j ∂μT)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hT_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    conv_rhs at hconc => rw [← Finset.smul_sum]
    calc ∑ s ∈ Finset.range T, ∫ ω, worstCaseObj P μ W z (γ s ω) ∂μT
        ≤ ∑ s ∈ Finset.range T, worstCaseObj P μ W z (fun j ↦ ∫ ω, γ s ω j ∂μT) :=
          Finset.sum_le_sum fun s _ ↦ (integral_onlineObj_and_worstCaseObj_gamma P μ hW hW_meas
            hW_sq hz V α μT WSeq UASeq hWSeq_meas hUASeq_meas hWSeq_nonneg hWSeq_ident
            hRollout_indep s).2
      _ = (T : ℝ) * ∑ s ∈ Finset.range T,
            (1 / (T : ℝ)) • worstCaseObj P μ W z (fun j ↦ ∫ ω, γ s ω j ∂μT) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [hT_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hconc hT_pos.le
  rw [Finset.sum_sub_distrib, htele_L, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show ∑ s ∈ Finset.range T, (algo1D1 P μ W z - V * worstCaseObj P μ W z yStar +
        V * ∫ ω, worstCaseObj P μ W z (γ s ω) ∂μT +
        α * ∑ j : Fin n, ∫ ω, (yStar j - γ s ω j) ^ 2 ∂μT -
        α * ∑ j : Fin n, ∫ ω, (yStar j - γ (s + 1) ω j) ^ 2 ∂μT) =
      (T : ℝ) * algo1D1 P μ W z - (T : ℝ) * (V * worstCaseObj P μ W z yStar) +
        V * ∑ s ∈ Finset.range T, ∫ ω, worstCaseObj P μ W z (γ s ω) ∂μT +
        ∑ s ∈ Finset.range T, (α * ∑ j : Fin n, ∫ ω, (yStar j - γ s ω j) ^ 2 ∂μT -
          α * ∑ j : Fin n, ∫ ω, (yStar j - γ (s + 1) ω j) ^ 2 ∂μT) by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]; ring] at htele
  have hmain : worstCaseObj P μ W z yStar - algo1D1 P μ W z / V -
      V * algo1D2 P μ W z / (16 * α) - α * algo1D3 P μ W z / (V * (T : ℝ)) ≤
      worstCaseObj P μ W z ((1 / (T : ℝ)) • ∑ s ∈ Finset.range T, fun j ↦ ∫ ω, γ s ω j ∂μT) := by
    refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_ hV) hT_pos
    rw [show V * ((T : ℝ) * (worstCaseObj P μ W z yStar - algo1D1 P μ W z / V -
        V * algo1D2 P μ W z / (16 * α) - α * algo1D3 P μ W z / (V * (T : ℝ)))) =
        (T : ℝ) * (V * worstCaseObj P μ W z yStar) - (T : ℝ) * algo1D1 P μ W z -
          (T : ℝ) * (V * (V * algo1D2 P μ W z / (16 * α))) - α * algo1D3 P μ W z by
      have hV0 := hV.ne'; have hT0 := hT_pos.ne'; field_simp]
    linarith [mul_le_mul_of_nonneg_left hjensen hV.le, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _ :
        0 ≤ ∑ j : Fin n, ∫ ω, Q T ω j ^ 2 ∂μT)]
  linarith [worstCaseObj_avg_gamma_le P μ hW hW_meas hW_sq hz V α μT WSeq hWSeq_meas hWSeq_nonneg
    hWSeq_ident hV.le hα hVα T hT,
    worstCaseObj_avg_expectedXVec_eq P μ hW hW_meas hW_sq hUA_unif hUA_indep hUA_meas hz V α μT
      WSeq UASeq hWSeq_meas hUASeq_meas hWSeq_nonneg hWSeq_ident hRollout_indep T]

include hW_meas hW_sq hUA_unif hUA_indep hUA_meas hWSeq_meas hUASeq_meas hWSeq_nonneg
  hWSeq_ident hUASeq_unif hRollout_indep hStep_indep in
/-- Game-level finite-horizon expected utility guarantee: for every opponent strategy `gB` of
player B, player A's rollout-averaged conditional expected utility under `algo1MixedStrategy` is
at least `optimalWorstCaseVal` minus the explicit drift-plus-penalty error bound. -/
theorem algo1_condUtilityA_perf_eval {UB : Ω → ℝ} (hUB_meas : Measurable UB)
    (hV : 0 < V) (hα : 0 < α) (hVα : V ^ 2 ≤ α) (T : ℕ) [NeZero T] (gB : StrategyB P) :
    optimalWorstCaseVal P μ W UA z -
        algo1D1 P μ W z / V - V * algo1D2 P μ W z / (16 * α) -
        α * algo1D3 P μ W z / (V * (T : ℝ)) -
        (3 / (2 * (T : ℝ))) * ∑ k ∈ P.A,
          (Real.sqrt α + condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) -
        (3 / (2 * (T : ℝ))) * ∑ k ∈ P.Ac,
          (condMeanReward P μ W z k ^ 2 * Real.sqrt α +
            condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) ≤
      ∫ ω, condUtilityA P μ W UA UB (algo1MixedStrategy P μ hW hz V α WSeq T ω) gB z ∂μT := by
  refine le_trans ?_ (algo1MixedUtilityA_le_integral_condUtilityA P μ hW hW_meas
    (fun k ↦ integrable_of_sq_integrable (hW_meas k) (hW_sq k)) hUA_meas hUB_meas hz V α μT
    hWSeq_meas T gB)
  rw [optimalWorstCaseVal_def, sub_le_iff_le_add, sub_le_iff_le_add, sub_le_iff_le_add,
    sub_le_iff_le_add, sub_le_iff_le_add]
  refine csSup_le ((achievableSet_nonempty P μ W UA z).image _) fun _ ⟨qp, hqp, h⟩ ↦ h ▸ ?_
  linarith [algo1_worstCase_perf_eval P μ hW hW_meas hW_sq hUA_unif hUA_indep hUA_meas hz
    V α μT WSeq UASeq hWSeq_meas hUASeq_meas hWSeq_nonneg hWSeq_ident hUASeq_unif
    hRollout_indep hStep_indep hV hα hVα hqp T]

end PerfEval

/-- Parameter constant `C₁` scaling `V = C₁ / ε` in the `O(ε)` optimality corollary. -/
noncomputable def algo1ParamC1 {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) : ℝ :=
  4 * (algo1D1 P μ W z + algo1D2 P μ W z / 16 + 1)

theorem algo1ParamC1_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) :
    algo1ParamC1 P μ W z = 4 * (algo1D1 P μ W z + algo1D2 P μ W z / 16 + 1) := (rfl)

/-- Parameter constant `C₂` scaling the `1 / ε` horizon term in the `O(ε)` corollary. -/
noncomputable def algo1ParamC2 {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) : ℝ :=
  4 * ((3 / 2 : ℝ) * ∑ k : Fin n, condMeanReward P μ W z k + 1)

theorem algo1ParamC2_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) :
    algo1ParamC2 P μ W z = 4 * ((3 / 2 : ℝ) * ∑ k : Fin n, condMeanReward P μ W z k + 1) := (rfl)

/-- Parameter constant `C₃` scaling `T = ⌈C₃ / ε²⌉` in the `O(ε)` optimality corollary. -/
noncomputable def algo1ParamC3 {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) : ℝ :=
  2 * algo1ParamC1 P μ W z * (algo1D3 P μ W z + (3 / 2 : ℝ) * ((P.A.card : ℝ) +
    (∑ k ∈ P.A, 2 * Real.sqrt 2 * condMeanReward P μ W z k) +
    ∑ k ∈ P.Ac, (condMeanReward P μ W z k ^ 2 +
      2 * Real.sqrt 2 * condMeanReward P μ W z k)) + 1) + algo1ParamC2 P μ W z

theorem algo1ParamC3_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) :
    algo1ParamC3 P μ W z =
      2 * algo1ParamC1 P μ W z * (algo1D3 P μ W z + (3 / 2 : ℝ) * ((P.A.card : ℝ) +
        (∑ k ∈ P.A, 2 * Real.sqrt 2 * condMeanReward P μ W z k) +
        ∑ k ∈ P.Ac, (condMeanReward P μ W z k ^ 2 +
          2 * Real.sqrt 2 * condMeanReward P μ W z k)) + 1) + algo1ParamC2 P μ W z := (rfl)

/-- Strict positivity of `algo1ParamC1`. -/
theorem algo1ParamC1_pos {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) :
    0 < algo1ParamC1 P μ W z := by
  rw [algo1ParamC1_def]; linarith [algo1D1_nonneg P μ W z, algo1D2_nonneg P μ W z]

/-- Strict positivity of `algo1ParamC2` under nonnegative rewards and observations. -/
theorem algo1ParamC2_pos {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) : 0 < algo1ParamC2 P μ W z := by
  rw [algo1ParamC2_def]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ condMeanReward_nonneg P μ hW hz k]

/-- Strict positivity of `algo1ParamC3` under nonnegative rewards and observations. -/
theorem algo1ParamC3_pos {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) : 0 < algo1ParamC3 P μ W z := by
  rw [algo1ParamC3_def]; have hE := condMeanReward_nonneg P μ hW hz
  have hC1 := algo1ParamC1_pos P μ W z; have hC2 := algo1ParamC2_pos P μ hW hz
  have hD3 := algo1D3_nonneg P μ W z
  have hA : 0 ≤ ∑ k ∈ P.A, 2 * Real.sqrt 2 * condMeanReward P μ W z k :=
    Finset.sum_nonneg fun k _ ↦ by have := hE k; positivity
  have hAc : 0 ≤ ∑ k ∈ P.Ac,
      (condMeanReward P μ W z k ^ 2 + 2 * Real.sqrt 2 * condMeanReward P μ W z k) :=
    Finset.sum_nonneg fun k _ ↦ by have := hE k; positivity
  positivity

/-- Choosing `V = C₁ / ε`, `α = V ^ 2`, and `T = Nat.ceil (C₃ / ε ^ 2)` (for `0 < ε ≤ 1`)
guarantees worst-case expected utility within `ε` of any achievable moment pair in
`achievableSet P μ W UA z`. -/
theorem algo1_eps_optimal_of_params {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA)
    (hUA_indep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ) (hUA_meas : Measurable UA)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (μT : Measure ΩT) [IsProbabilityMeasure μT]
    (WSeq : ℕ → Fin n → ΩT → ℝ) (UASeq : ℕ → ΩT → ℝ)
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hUASeq_meas : ∀ s, Measurable (UASeq s))
    (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (hUASeq_unif : ∀ s, IsUniformUnit μT (UASeq s))
    (hRollout_indep : iIndepFun (fun s ω ↦ (UASeq s ω, fun k : Fin n ↦ WSeq s k ω)) μT)
    (hStep_indep : ∀ s, IndepFun (UASeq s) (fun ω (k : Fin n) ↦ WSeq s k ω) μT)
    {qpStar : (P.A → ℝ) × (Fin n → ℝ)} (hqpStar : qpStar ∈ achievableSet P μ W UA z)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := algo1ParamC1 P μ W z / ε; let α := V ^ 2
    let T := Nat.ceil (algo1ParamC3 P μ W z / ε ^ 2)
    let _ : NeZero T := ⟨(Nat.ceil_pos.mpr
      (div_pos (algo1ParamC3_pos P μ hW hz) (sq_pos_of_pos hε))).ne'⟩
    worstCaseObj P μ W z (mergedMoment P qpStar.1 qpStar.2) - ε ≤
      algo1MixedUtilityA P μ hW UA hz V α μT WSeq T := by
  intro V α T _
  have hC1 := algo1ParamC1_pos P μ W z; have hC2 := algo1ParamC2_pos P μ hW hz
  have hC3 := algo1ParamC3_pos P μ hW hz; have hV : 0 < V := div_pos hC1 hε
  have hα : 0 < α := sq_pos_of_pos hV; have hsqrt_α : Real.sqrt α = V := Real.sqrt_sq hV.le
  have hT_ge : algo1ParamC3 P μ W z / ε ^ 2 ≤ (T : ℝ) := Nat.le_ceil _
  have hperf := algo1_worstCase_perf_eval P μ hW hW_meas hW_sq hUA_unif hUA_indep hUA_meas hz
    V α μT WSeq UASeq hWSeq_meas hUASeq_meas hWSeq_nonneg hWSeq_ident hUASeq_unif
    hRollout_indep hStep_indep hV hα le_rfl hqpStar T
  have hE := condMeanReward_nonneg P μ hW hz
  have herr12 : algo1D1 P μ W z / V + V * algo1D2 P μ W z / (16 * α) ≤ (1 / 4 : ℝ) * ε := by
    rw [show algo1D1 P μ W z / V + V * algo1D2 P μ W z / (16 * α) =
        ((algo1D1 P μ W z + algo1D2 P μ W z / 16) / algo1ParamC1 P μ W z) * ε by
      dsimp only [α, V]; field_simp]
    exact mul_le_mul_of_nonneg_right
      (by rw [div_le_div_iff₀ hC1 (by positivity), algo1ParamC1_def]; linarith) hε.le
  let E := condMeanReward P μ W z; let S1 := ∑ k ∈ P.A, 2 * Real.sqrt 2 * E k
  let S2 := ∑ k ∈ P.Ac, (E k ^ 2 + 2 * Real.sqrt 2 * E k)
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun k _ ↦ by have := hE k; positivity
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun k _ ↦ by have := hE k; positivity
  have hT_ge_C2 : algo1ParamC2 P μ W z / ε ≤ (T : ℝ) :=
    (div_le_div_of_nonneg_left hC2.le (sq_pos_of_pos hε) (by nlinarith)).trans
      ((div_le_div_of_nonneg_right (by
        rw [algo1ParamC3_def]; have hD3 := algo1D3_nonneg P μ W z
        have hterm : 0 ≤ 2 * algo1ParamC1 P μ W z *
            (algo1D3 P μ W z + (3 / 2 : ℝ) * ((P.A.card : ℝ) + S1 + S2) + 1) := by positivity
        dsimp only [S1, S2, E] at hterm; linarith) (sq_nonneg ε)).trans hT_ge)
  have herr_const : (3 / (2 * (T : ℝ))) * ∑ k ∈ P.A, E k +
      (3 / (2 * (T : ℝ))) * ∑ k ∈ P.Ac, E k ≤ (1 / 4 : ℝ) * ε := by
    rw [show (3 / (2 * (T : ℝ))) * ∑ k ∈ P.A, E k + (3 / (2 * (T : ℝ))) * ∑ k ∈ P.Ac, E k =
        ((3 / 2 : ℝ) * ∑ k : Fin n, E k) / (T : ℝ) by
      rw [← mul_add, ← P.sum_eq_sum_A_add_sum_Ac]; ring]
    calc ((3 / 2 : ℝ) * ∑ k : Fin n, E k) / (T : ℝ)
        ≤ ((3 / 2 : ℝ) * ∑ k : Fin n, E k) / (algo1ParamC2 P μ W z / ε) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun k _ ↦ hE k)) (div_pos hC2 hε) hT_ge_C2
      _ = (((3 / 2 : ℝ) * ∑ k : Fin n, E k) / algo1ParamC2 P μ W z) * ε := by field_simp
      _ ≤ (1 / 4 : ℝ) * ε := mul_le_mul_of_nonneg_right
          (by rw [div_le_div_iff₀ hC2 (by positivity), algo1ParamC2_def]; linarith) hε.le
  let M : ℝ := algo1D3 P μ W z + (3 / 2 : ℝ) * ((P.A.card : ℝ) + S1 + S2)
  have herr_V : α * algo1D3 P μ W z / (V * (T : ℝ)) +
      (3 / (2 * (T : ℝ))) * ∑ k ∈ P.A, (Real.sqrt α + E k * (2 * Real.sqrt 2 * Real.sqrt α)) +
      (3 / (2 * (T : ℝ))) * ∑ k ∈ P.Ac,
        (E k ^ 2 * Real.sqrt α + E k * (2 * Real.sqrt 2 * Real.sqrt α)) ≤ (1 / 2 : ℝ) * ε := by
    rw [show α * algo1D3 P μ W z / (V * (T : ℝ)) + (3 / (2 * (T : ℝ))) * ∑ k ∈ P.A, (Real.sqrt α +
          E k * (2 * Real.sqrt 2 * Real.sqrt α)) + (3 / (2 * (T : ℝ))) * ∑ k ∈ P.Ac,
          (E k ^ 2 * Real.sqrt α + E k * (2 * Real.sqrt 2 * Real.sqrt α)) = (M * V) / (T : ℝ) by
      rw [show α * algo1D3 P μ W z / (V * (T : ℝ)) = V * algo1D3 P μ W z / (T : ℝ) by
          dsimp only [α]; field_simp,
        show ∑ k ∈ P.A, (Real.sqrt α + E k * (2 * Real.sqrt 2 * Real.sqrt α)) =
            V * ((P.A.card : ℝ) + S1) by
          rw [hsqrt_α, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
          exact congr_arg₂ (· + ·) (by ring) (by
            dsimp only [S1]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring),
        show ∑ k ∈ P.Ac, (E k ^ 2 * Real.sqrt α + E k * (2 * Real.sqrt 2 * Real.sqrt α)) =
            V * S2 by
          rw [hsqrt_α]; simp only [S2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      dsimp only [M]; ring]
    have hM_nn : 0 ≤ M := by dsimp only [M]; have hD3 := algo1D3_nonneg P μ W z; positivity
    calc (M * V) / (T : ℝ) ≤ (M * V) / (algo1ParamC3 P μ W z / ε ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg hM_nn hV.le) (div_pos hC3 (sq_pos_of_pos hε)) hT_ge
      _ = ((M * algo1ParamC1 P μ W z) / algo1ParamC3 P μ W z) * ε := by dsimp only [V]; field_simp
      _ ≤ (1 / 2 : ℝ) * ε := mul_le_mul_of_nonneg_right (by
          rw [div_le_div_iff₀ hC3 (by positivity), algo1ParamC3_def]
          dsimp only [M, S1, S2, E]; linarith) hε.le
  have h1 : ∑ k ∈ P.A, (Real.sqrt α + E k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) =
      (∑ k ∈ P.A, (Real.sqrt α + E k * (2 * Real.sqrt 2 * Real.sqrt α))) + ∑ k ∈ P.A, E k := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ k ∈ P.Ac, (E k ^ 2 * Real.sqrt α + E k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) =
      (∑ k ∈ P.Ac, (E k ^ 2 * Real.sqrt α + E k * (2 * Real.sqrt 2 * Real.sqrt α))) +
        ∑ k ∈ P.Ac, E k := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [E] at h1 h2 herr_const herr_V; rw [h1, h2] at hperf; linarith

/-- Game-level `ε`-optimality: choosing `V = C₁ / ε`, `α = V ^ 2`, and
`T = Nat.ceil (C₃ / ε ^ 2)` (for `0 < ε ≤ 1`) guarantees rollout-averaged conditional expected
utility within `ε` of `optimalWorstCaseVal` against every opponent strategy `gB : StrategyB P`. -/
theorem algo1_condUtilityA_eps_optimal_of_params {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA)
    (hUA_indep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ) (hUA_meas : Measurable UA)
    {UB : Ω → ℝ} (hUB_meas : Measurable UB)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (μT : Measure ΩT) [IsProbabilityMeasure μT]
    (WSeq : ℕ → Fin n → ΩT → ℝ) (UASeq : ℕ → ΩT → ℝ)
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hUASeq_meas : ∀ s, Measurable (UASeq s))
    (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (hUASeq_unif : ∀ s, IsUniformUnit μT (UASeq s))
    (hRollout_indep : iIndepFun (fun s ω ↦ (UASeq s ω, fun k : Fin n ↦ WSeq s k ω)) μT)
    (hStep_indep : ∀ s, IndepFun (UASeq s) (fun ω (k : Fin n) ↦ WSeq s k ω) μT)
    (gB : StrategyB P) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := algo1ParamC1 P μ W z / ε; let α := V ^ 2
    let T := Nat.ceil (algo1ParamC3 P μ W z / ε ^ 2)
    let _ : NeZero T := ⟨(Nat.ceil_pos.mpr
      (div_pos (algo1ParamC3_pos P μ hW hz) (sq_pos_of_pos hε))).ne'⟩
    optimalWorstCaseVal P μ W UA z - ε ≤
      ∫ ω, condUtilityA P μ W UA UB (algo1MixedStrategy P μ hW hz V α WSeq T ω) gB z ∂μT := by
  intro V α T _
  refine le_trans ?_ (algo1MixedUtilityA_le_integral_condUtilityA P μ hW hW_meas
    (fun k ↦ integrable_of_sq_integrable (hW_meas k) (hW_sq k)) hUA_meas hUB_meas hz V α μT
    hWSeq_meas T gB)
  rw [optimalWorstCaseVal_def, sub_le_iff_le_add]
  refine csSup_le ((achievableSet_nonempty P μ W UA z).image _) fun _ ⟨qp, hqp, h⟩ ↦ h ▸ ?_
  have h1 := algo1_eps_optimal_of_params P μ hW hW_meas hW_sq hUA_unif hUA_indep hUA_meas hz
    μT WSeq UASeq hWSeq_meas hUASeq_meas hWSeq_nonneg hWSeq_ident hUASeq_unif hRollout_indep
    hStep_indep hqp hε hε1
  dsimp only at h1; linarith

end Papers.arxiv_2306_08791
