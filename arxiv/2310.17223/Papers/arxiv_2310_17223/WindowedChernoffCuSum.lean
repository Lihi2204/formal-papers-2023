module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venugopal V. Veeravalli, Georgios
   Fellouris, George V. Moustakides, "Quickest Change Detection with Controlled Sensing",
   arXiv:2310.17223 (v1), https://arxiv.org/abs/2310.17223. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17223.Appendix
public import Papers.arxiv_2310_17223.WindowedDriftBounds

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.UniformOn

/-!
# Asymptotic Upper Bound and First-Order Optimality of WCC

This module formalizes the initial-action conditioning events `initActionEvent`, non-asymptotic
conditional delayed hitting-time bounds for the Windowed Chernoff-CuSum (WCC) procedure, the
asymptotic upper bound `th_aub` (`paper.tex:831-835`), the uniform-in-`ν` Lorden delay upper bound
`wcc_lorden_delay_upper`, asymptotic optimality `wcc_asymptotic_optimality` (`Corollary`,
`paper.tex:879-884`), and a concrete joint non-vacuity witness
`exists_joint_wcc_asymptotic_witness` on `multichannelBernoulliWitness`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».initActionEvent`: initial action cylinder
  `{ω | ∀ j ∈ [1, w], A_j = a_j}` with exact probability `(Fintype.card 𝔸 : ℝ≥0∞)⁻¹ ^ w` under
  `wccPolicy`.
* `Papers.«arxiv-2310.17223».exists_const_setLIntegral_wccStoppingTime_sub_le`: unified
  non-asymptotic conditional delayed hitting-time bound via `th_appen_ii_slack`.
* `Papers.«arxiv-2310.17223».th_aub_nonasymp`, `Papers.«arxiv-2310.17223».th_aub`: non-asymptotic
  and asymptotic conditional expected delay upper bounds (`th:aub`).
* `Papers.«arxiv-2310.17223».wcc_lorden_delay_upper_nonasymp`,
  `Papers.«arxiv-2310.17223».wcc_lorden_delay_upper`: Lorden delay upper bounds.
* `Papers.«arxiv-2310.17223».wcc_asymptotic_optimality`: asymptotic optimality of WCC in `𝒞_γ`.
* `Papers.«arxiv-2310.17223».exists_joint_wcc_asymptotic_witness`: joint asymptotic optimality
  witness on `multichannelBernoulliWitness`.
-/

open Filter MeasureTheory PaperLib.MeasureTheory PaperLib.ProbabilityTheory Preorder
  ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v w

public section

namespace Papers.arxiv_2310_17223

/-! ### Initial action event and exact probability under `wccPolicy` -/

section InitActionEvent

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- Initial-window action cylinder event `{ω | ∀ j ∈ [1, w], A.act j ω = a j}`. -/
def initActionEvent [MeasurableSpace 𝔸] [Nonempty 𝔸] (A : ControlPolicy 𝓧 𝔸) (w : ℕ)
    (a : ℕ → 𝔸) : Set (PathSpace 𝓧) :=
  {ω | ∀ j ∈ Finset.Icc 1 w, A.act j ω = a j}

/-- Definitional formula for `initActionEvent`. -/
theorem initActionEvent_def [MeasurableSpace 𝔸] [Nonempty 𝔸] (A : ControlPolicy 𝓧 𝔸) (w : ℕ)
    (a : ℕ → 𝔸) :
    initActionEvent A w a = {ω | ∀ j ∈ Finset.Icc 1 w, A.act j ω = a j} := by rfl

/-- Membership characterization for `initActionEvent`. -/
@[simp]
theorem initActionEvent_apply [MeasurableSpace 𝔸] [Nonempty 𝔸] (A : ControlPolicy 𝓧 𝔸)
    (w : ℕ) (a : ℕ → 𝔸) (ω : PathSpace 𝓧) :
    ω ∈ initActionEvent A w a ↔ ∀ j ∈ Finset.Icc 1 w, A.act j ω = a j := by rfl

/-- `initActionEvent A w a` is measurable with respect to `preRandSigma 𝓧 w`. -/
theorem measurableSet_initActionEvent_preRandSigma [MeasurableSpace 𝔸] [Nonempty 𝔸]
    [MeasurableSingletonClass 𝔸] (A : ControlPolicy 𝓧 𝔸) (w : ℕ) (a : ℕ → 𝔸) :
    MeasurableSet[preRandSigma 𝓧 w] (initActionEvent A w a) := by
  rw [show initActionEvent A w a = ⋂ j ∈ Finset.Icc 1 w, A.act j ⁻¹' {a j} by ext ω; simp]
  let _ : MeasurableSpace (PathSpace 𝓧) := preRandSigma 𝓧 w
  exact Finset.measurableSet_biInter _ fun j hj ↦
    (measurable_act_preRandSigma_of_le A (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
      (measurableSet_singleton (a j))

/-- `initActionEvent A w a` is measurable with respect to `obsFiltration 𝓧 w`. -/
theorem measurableSet_initActionEvent_obsFiltration [MeasurableSpace 𝔸] [Nonempty 𝔸]
    [MeasurableSingletonClass 𝔸] (A : ControlPolicy 𝓧 𝔸) (w : ℕ) (a : ℕ → 𝔸) :
    MeasurableSet[obsFiltration 𝓧 w] (initActionEvent A w a) :=
  preRandSigma_le_obsFiltration w _ (measurableSet_initActionEvent_preRandSigma A w a)

/-- Exact probability of `initActionEvent (wccPolicy M w 𝒩) w a` under `Ppost M ν θ`. -/
theorem Ppost_initActionEvent_wccPolicy [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ) (w : ℕ) (𝒩 : Set ℕ) (a : ℕ → 𝔸) :
    Ppost M ν θ (wccPolicy M w 𝒩) (initActionEvent (wccPolicy M w 𝒩) w a) =
      ((Fintype.card 𝔸 : ℝ≥0∞)⁻¹) ^ w := by
  let A := wccPolicy (𝓧 := 𝓧) M w 𝒩
  let P := Ppost M ν θ A
  have hrec : ∀ k ≤ w, P (initActionEvent A k a) = ((Fintype.card 𝔸 : ℝ≥0∞)⁻¹) ^ k := by
    intro k hk
    induction k with
    | zero =>
      rw [pow_zero]
      have h0 : initActionEvent A 0 a = Set.univ := by ext ω; simp
      rw [h0, measure_univ]
    | succ k ih =>
      have hsplit : initActionEvent A (k + 1) a =
          initActionEvent A k a ∩ {ω | A.act (k + 1) ω = a (k + 1)} := by
        ext ω
        simp only [initActionEvent_apply, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨fun j hj ↦ h j ⟨hj.1, by omega⟩, h (k + 1) ⟨by omega, le_rfl⟩⟩,
          fun ⟨h1, h2⟩ j hj ↦ by
            rcases eq_or_lt_of_le hj.2 with rfl | hlt
            · exact h2
            · exact h1 j ⟨hj.1, Nat.lt_succ_iff.mp hlt⟩⟩
      have hact : {ω | A.act (k + 1) ω = a (k + 1)} =
          (fun ω ↦ unifAction 𝔸 (randVar k ω)) ⁻¹' {a (k + 1)} := by
        ext ω
        have heq := wccPolicy_act_of_le_or_mem M w 𝒩 (by omega : 1 ≤ k + 1) (Or.inl hk) ω
        simp [A, heq]
      have hmeas_rand : MeasurableSet[MeasurableSpace.comap (randVar (𝓧 := 𝓧) k) inferInstance]
          ((fun ω ↦ unifAction 𝔸 (randVar k ω)) ⁻¹' {a (k + 1)}) :=
        ⟨unifAction 𝔸 ⁻¹' {a (k + 1)}, measurable_unifAction (measurableSet_singleton _), rfl⟩
      have hind := (Indep_iff _ _ _).mp
        (indep_preRandSigma_randVar_trajMeasure (M.postStepLaw ν θ) A k)
        (initActionEvent A k a)
        ((fun ω ↦ unifAction 𝔸 (randVar k ω)) ⁻¹' {a (k + 1)})
        (measurableSet_initActionEvent_preRandSigma A k a) hmeas_rand
      have hprob_step : P ((fun ω ↦ unifAction 𝔸 (randVar k ω)) ⁻¹' {a (k + 1)}) =
          (Fintype.card 𝔸 : ℝ≥0∞)⁻¹ := by
        change P ((unifAction 𝔸 ∘ randVar k) ⁻¹' {a (k + 1)}) = _
        rw [← Measure.map_apply (measurable_unifAction.comp (measurable_randVar k))
            (measurableSet_singleton _),
          ← Measure.map_map measurable_unifAction (measurable_randVar k)]
        change ((Measure.map (randVar k) (Ppost M ν θ A)).map (unifAction 𝔸)) {a (k + 1)} = _
        rw [Ppost_def, map_randVar_trajMeasure, map_unifAction_uniform, uniformOn_univ,
          Measure.count_singleton, one_div]
      dsimp only [P] at hprob_step ih ⊢
      rw [← Ppost_def] at hind
      rw [hsplit, hact, hind, ih (Nat.le_of_succ_le hk), hprob_step, pow_succ]
  exact hrec w le_rfl

/-- `Ppost M ν θ (wccPolicy M w 𝒩) (initActionEvent (wccPolicy M w 𝒩) w a)` is positive. -/
theorem Ppost_initActionEvent_wccPolicy_pos [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ) (w : ℕ) (𝒩 : Set ℕ) (a : ℕ → 𝔸) :
    0 < Ppost M ν θ (wccPolicy M w 𝒩) (initActionEvent (wccPolicy M w 𝒩) w a) := by
  rw [Ppost_initActionEvent_wccPolicy M]
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) _

/-- `Ppost M ν θ (wccPolicy M w 𝒩) (initActionEvent (wccPolicy M w 𝒩) w a)` is finite. -/
theorem Ppost_initActionEvent_wccPolicy_lt_top [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ) (w : ℕ) (𝒩 : Set ℕ) (a : ℕ → 𝔸) :
    Ppost M ν θ (wccPolicy M w 𝒩) (initActionEvent (wccPolicy M w 𝒩) w a) < ⊤ :=
  measure_lt_top (Ppost M ν θ (wccPolicy M w 𝒩)) _

end InitActionEvent

/-! ### Private conditioning and shifted hitting-time comparison helpers -/

section ConditioningHelpers

private lemma memLp_cond {Ω : Type*} {mΩ₀ : MeasurableSpace Ω} {P : Measure Ω}
    {E : Set Ω} (hE0 : P E ≠ 0) {p : ℝ≥0∞} {f : Ω → ℝ} (hf : MemLp f p P) :
    MemLp f p (P[|E]) := by
  change MemLp f p ((P E)⁻¹ • P.restrict E)
  exact (hf.restrict E).smul_measure (ENNReal.inv_ne_top.mpr hE0)

private lemma integrable_cond {Ω : Type*} {mΩ₀ : MeasurableSpace Ω} {P : Measure Ω}
    {E : Set Ω} (hE0 : P E ≠ 0) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable f (P[|E]) :=
  memLp_one_iff_integrable.mp (memLp_cond hE0 (memLp_one_iff_integrable.mpr hf))

private lemma condExp_cond_ae_eq {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ₀)
    {E : Set Ω} (hE_meas : MeasurableSet[m] E) (hE0 : P E ≠ 0)
    {f : Ω → ℝ} (hf : Integrable f P) :
    (P[|E])[f | m] =ᵐ[P[|E]] P[f | m] := by
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure hE0
  have hf_cond : Integrable f (P[|E]) := integrable_cond hE0 hf
  have hce_cond : Integrable (P[f | m]) (P[|E]) := integrable_cond hE0 integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_cond
    (fun _ _ _ ↦ hce_cond.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have hsE : MeasurableSet[m] (s ∩ E) := hs.inter hE_meas
  change ∫ ω in s, P[f | m] ω ∂((P E)⁻¹ • P.restrict E) =
    ∫ ω in s, f ω ∂((P E)⁻¹ • P.restrict E)
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    Measure.restrict_restrict (hm s hs), setIntegral_condExp hm hf hsE]

private lemma condExp_le_of_le_cond {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ₀) {E : Set Ω} (hE_meas : MeasurableSet[m₁] E)
    (hE0 : P E ≠ 0) {f : Ω → ℝ} (hf : Integrable f P) {C : ℝ}
    (hC : P[f | m₂] ≤ᵐ[P] fun _ ↦ C) :
    (P[|E])[f | m₁] ≤ᵐ[P[|E]] fun _ ↦ C := by
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure hE0
  have hm₁ : m₁ ≤ mΩ₀ := hm₁₂.trans hm₂
  have hP : P[f | m₁] ≤ᵐ[P] fun _ ↦ C := by
    have htower : P[P[f | m₂] | m₁] =ᵐ[P] P[f | m₁] := condExp_condExp_of_le hm₁₂ hm₂
    have hmono := condExp_mono integrable_condExp (integrable_const C) hC (m := m₁)
    rw [condExp_const hm₁] at hmono
    exact htower.symm.le.trans hmono
  filter_upwards [condExp_cond_ae_eq hm₁ hE_meas hE0 hf, cond_absolutelyContinuous hP]
    with ω h1 h2
  exact h1.le.trans h2

private lemma condExp_ge_of_le_cond {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ₀) {E : Set Ω} (hE_meas : MeasurableSet[m₁] E)
    (hE0 : P E ≠ 0) {f : Ω → ℝ} (hf : Integrable f P) {C : ℝ}
    (hC : (fun _ : Ω ↦ C) ≤ᵐ[P] P[f | m₂]) :
    (fun _ : Ω ↦ C) ≤ᵐ[P[|E]] (P[|E])[f | m₁] := by
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure hE0
  have hm₁ : m₁ ≤ mΩ₀ := hm₁₂.trans hm₂
  have hP : (fun _ : Ω ↦ C) ≤ᵐ[P] P[f | m₁] := by
    have htower : P[P[f | m₂] | m₁] =ᵐ[P] P[f | m₁] := condExp_condExp_of_le hm₁₂ hm₂
    have hmono := condExp_mono (integrable_const C) integrable_condExp hC (m := m₁)
    rw [condExp_const hm₁] at hmono
    exact hmono.trans htower.le
  filter_upwards [condExp_cond_ae_eq hm₁ hE_meas hE0 hf, cond_absolutelyContinuous hP]
    with ω h1 h2
  exact h2.trans_eq h1.symm

private lemma wccStoppingTime_le_add_delayedHittingTime {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w}
    [MeasurableSpace 𝓧] {lam : Measure 𝓧} [MeasurableSpace 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [Nonempty Θ] (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸)
    (w m₀ : ℕ) (b : ℝ) (ω : PathSpace 𝓧) :
    let Y' : ℕ → PathSpace 𝓧 → ℝ := fun k ω' ↦
      if w < m₀ + k then llrStep M (mleθ M A w (m₀ + k) ω') A (m₀ + k) ω' else 0
    wccStoppingTime M A w b ω ≤ (m₀ : WithTop ℕ) + delayedHittingTime Y' (2 * w) b ω := by
  intro Y'
  have hsum_le : ∀ k : ℕ, 2 * w ≤ k →
      delayedPartialSum Y' (2 * w) k ω ≤ max (wccStat M A w (m₀ + k) ω) 0 ∧
      (2 * w < k → delayedPartialSum Y' (2 * w) k ω ≤ wccStat M A w (m₀ + k) ω) := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction t with
    | zero =>
      rw [zero_add, delayedPartialSum_self]
      exact ⟨le_max_right _ _, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
    | succ t ih =>
      rw [show t + 1 + 2 * w = t + 2 * w + 1 by omega]
      obtain ⟨ih_max, _⟩ := ih (by omega)
      have hsucc := delayedPartialSum_succ_of_le Y' (by omega : 2 * w ≤ t + 2 * w) ω
      have hw_lt : w < m₀ + (t + 2 * w + 1) := by omega
      have hY' : Y' (t + 2 * w + 1) ω =
          llrStep M (mleθ M A w (m₀ + (t + 2 * w) + 1) ω) A (m₀ + (t + 2 * w) + 1) ω := by
        dsimp only [Y']
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hw_lt h,
          show m₀ + (t + 2 * w + 1) = m₀ + (t + 2 * w) + 1 by omega]
      have hwcc := wccStat_succ_of_gt M A (by omega : w < m₀ + (t + 2 * w) + 1) ω
      have hle_stat : delayedPartialSum Y' (2 * w) (t + 2 * w + 1) ω ≤
          wccStat M A w (m₀ + (t + 2 * w + 1)) ω := by
        rw [show m₀ + (t + 2 * w + 1) = m₀ + (t + 2 * w) + 1 by omega, hwcc, hsucc, hY']
        exact add_le_add ih_max le_rfl
      exact ⟨hle_stat.trans (le_max_left _ _), fun _ ↦ hle_stat⟩
  by_cases htop : delayedHittingTime Y' (2 * w) b ω = ⊤
  · rw [htop, add_top]; exact le_top
  · lift delayedHittingTime Y' (2 * w) b ω to ℕ using htop with k hk
    have hgt : 2 * w < k := by
      have h := lt_delayedHittingTime Y' (2 * w) b ω
      rw [← hk] at h
      exact WithTop.coe_lt_coe.mp h
    have hb_le : b ≤ delayedPartialSum Y' (2 * w) k ω := by
      have h := le_delayedPartialSum_delayedHittingTime (by rw [← hk]; exact WithTop.coe_ne_top)
      have huntop : (delayedHittingTime Y' (2 * w) b ω).untopA = k := by rw [← hk]; rfl
      rwa [huntop] at h
    have hmk : wccStoppingTime M A w b ω ≤ ((m₀ + k : ℕ) : WithTop ℕ) :=
      wccStoppingTime_le_iff.mpr
        ⟨m₀ + k, by omega, le_rfl, hb_le.trans ((hsum_le k hgt.le).2 hgt)⟩
    exact hmk.trans_eq (Nat.cast_add m₀ k)

private lemma toENNReal_wccStoppingTime_sub_le {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w}
    [MeasurableSpace 𝓧] {lam : Measure 𝓧} [MeasurableSpace 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [Nonempty Θ] (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸)
    {w ν m₀ : ℕ} (hνm : ν - 1 ≤ m₀) (b : ℝ) (ω : PathSpace 𝓧) :
    let Y' : ℕ → PathSpace 𝓧 → ℝ := fun k ω' ↦
      if w < m₀ + k then llrStep M (mleθ M A w (m₀ + k) ω') A (m₀ + k) ω' else 0
    ENat.toENNReal (wccStoppingTime M A w b ω) - ((ν - 1 : ℕ) : ℝ≥0∞) ≤
      ((m₀ - (ν - 1) : ℕ) : ℝ≥0∞) + ENat.toENNReal (delayedHittingTime Y' (2 * w) b ω) := by
  intro Y'
  have hle : ENat.toENNReal (wccStoppingTime M A w b ω) ≤
      (m₀ : ℝ≥0∞) + ENat.toENNReal (delayedHittingTime Y' (2 * w) b ω) := by
    calc ENat.toENNReal (wccStoppingTime M A w b ω)
        ≤ ENat.toENNReal ((m₀ : WithTop ℕ) + delayedHittingTime Y' (2 * w) b ω) :=
          ENat.toENNReal_mono (wccStoppingTime_le_add_delayedHittingTime M A w m₀ b ω)
      _ = ENat.toENNReal (m₀ : ℕ∞) + ENat.toENNReal (delayedHittingTime Y' (2 * w) b ω) :=
          ENat.toENNReal_add (m₀ : ℕ∞) _
      _ = (m₀ : ℝ≥0∞) + ENat.toENNReal (delayedHittingTime Y' (2 * w) b ω) := by
          rw [ENat.toENNReal_coe]
  refine (tsub_le_tsub_right hle _).trans_eq ?_
  have hm₀_eq : (m₀ : ℝ≥0∞) = ((m₀ - (ν - 1) : ℕ) : ℝ≥0∞) + ((ν - 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (Nat.sub_add_cancel hνm).symm
  rw [hm₀_eq, add_right_comm]
  exact ENNReal.add_sub_cancel_right (ENNReal.natCast_ne_top _)

end ConditioningHelpers

/-! ### Unified non-asymptotic conditional delayed hitting-time bound -/

section UnifiedBound

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- Unified non-asymptotic conditional delayed hitting-time bound for `wccStoppingTime` over any
`obsFiltration 𝓧 m₀`-measurable conditioning event `E` (`ν - 1 ≤ m₀`). -/
theorem exists_const_setLIntegral_wccStoppingTime_sub_le
    [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M)
    (hA2 : AssumpA2 M) (hA3 : AssumpA3 M) (θ : Θ) :
    ∃ Q₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {w q ν m₀ : ℕ} {𝒩 : Set ℕ} {b : ℝ},
        1 ≤ w → q < w → Q₀ ≤ q → 1 ≤ ν → ν - 1 ≤ m₀ → 0 < b →
        WindowExploreSet w q 𝒩 →
        ∀ {E : Set (PathSpace 𝓧)}, MeasurableSet[obsFiltration 𝓧 m₀] E →
        let A := wccPolicy (𝓧 := 𝓧) M w 𝒩
        let μ_high := maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q
        0 < μ_high ∧
        ∫⁻ ω in E, (ENat.toENNReal (wccStoppingTime M A w b ω) - ((ν - 1 : ℕ) : ℝ≥0∞))
            ∂(Ppost M ν θ A) ≤
          ENNReal.ofReal ((m₀ - (ν - 1) : ℕ) +
            (b + 2 * (w : ℝ) * maxKL M θ + μ_high * q +
              C * (1 + Real.sqrt b + Real.sqrt (2 * (w : ℝ)))) /
              (μ_high * (1 - (q : ℝ) / w))) * Ppost M ν θ A E := by
  obtain ⟨Q₀, hQ₀⟩ := lem_lb_exp_pos_of_large_q hA2 hA3
  obtain ⟨V, hV⟩ := (assumpA1Cross_iff M).mp hA1c
  have hV_pos : 0 < V := pos_of_assumpA1_bound fun θ' a ↦ hV θ' θ' a
  have hI_pos : 0 < maxKL M θ := maxKL_pos_of_assumpA2 hA2 θ
  obtain ⟨hρ_nn, hρ_le⟩ := maxBhatCoeff_bounds M
  let μ_hi (q : ℕ) : ℝ := maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q
  let μ_lo (q : ℕ) : ℝ := (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸,
    (klStep M θ a - actDriftPenalty M θ a * maxBhatCoeff M ^ q)
  let m_drift : ℝ := min (μ_hi Q₀) (μ_lo Q₀)
  have hm_drift : 0 < m_drift := lt_min (hQ₀ θ Q₀ le_rfl).1 (hQ₀ θ Q₀ le_rfl).2
  obtain ⟨C, hC_pos, hC⟩ := th_appen_ii_slack hm_drift hI_pos hV_pos
  refine ⟨Q₀, C, hC_pos, fun {w q ν m₀ 𝒩 b} hw hqw hqQ hν hνm hb h𝒩 {E} hE ↦ ?_⟩
  have hpow_le : maxBhatCoeff M ^ q ≤ maxBhatCoeff M ^ Q₀ :=
    pow_le_pow_of_le_one hρ_nn hρ_le hqQ
  have hμ_hi_ge : m_drift ≤ μ_hi q := (min_le_left _ _).trans <|
    sub_le_sub_left (mul_le_mul_of_nonneg_left hpow_le (optDriftPenalty_nonneg hsupp hA1c θ)) _
  have hμ_lo_ge : m_drift ≤ μ_lo q := (min_le_right _ _).trans <|
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ sub_le_sub_left
      (mul_le_mul_of_nonneg_left hpow_le (actDriftPenalty_nonneg hsupp hA1c θ a)) _) (by positivity)
  have hμ_hi_pos : 0 < μ_hi q := lt_of_lt_of_le hm_drift hμ_hi_ge
  have hμ_lo_pos : 0 < μ_lo q := lt_of_lt_of_le hm_drift hμ_lo_ge
  refine ⟨hμ_hi_pos, ?_⟩
  let A := wccPolicy (𝓧 := 𝓧) M w 𝒩
  let P := Ppost M ν θ A
  by_cases hE0 : P E = 0
  · change ∫⁻ ω in E, (ENat.toENNReal (wccStoppingTime M A w b ω) - ((ν - 1 : ℕ) : ℝ≥0∞)) ∂P ≤
      _ * P E
    simp [Measure.restrict_eq_zero.mpr hE0, hE0]
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure hE0
  let 𝒢 := shiftFiltration 𝓧 (m₀ + 1)
  let Y' : ℕ → PathSpace 𝓧 → ℝ := fun k ω ↦
    if w < m₀ + k then llrStep M (mleθ M A w (m₀ + k) ω) A (m₀ + k) ω else 0
  let 𝒩' : Set ℕ := {k | m₀ + k ∈ 𝒩}
  have h𝒢_apply (j : ℕ) : 𝒢 j = obsFiltration 𝓧 (m₀ + j) := by simp [𝒢]
  have hY'_eq (k : ℕ) (hk : w < m₀ + k) :
      Y' k = fun ω ↦ llrStep M (mleθ M A w (m₀ + k) ω) A (m₀ + k) ω := by
    ext ω; simp [Y', hk]
  have hY'_meas : ∀ k, 1 ≤ k → StronglyMeasurable[𝒢 k] (Y' k) := fun k _ ↦ by
    by_cases hlt : w < m₀ + k
    · rw [hY'_eq k hlt, h𝒢_apply]
      exact (measurable_llrStep_mle M A hlt).stronglyMeasurable
    · rw [show Y' k = fun _ ↦ 0 by ext ω; simp [Y', hlt]]; exact stronglyMeasurable_const
  have hY'_L2 : ∀ k, 1 ≤ k → MemLp (Y' k) 2 (P[|E]) := fun k _ ↦ by
    by_cases hlt : w < m₀ + k
    · rw [hY'_eq k hlt]
      exact memLp_cond hE0 (memLp_llrStep_mle_Ppost hA1c θ A (by omega) hlt)
    · rw [show Y' k = fun _ ↦ 0 by ext ω; simp [Y', hlt]]; exact MemLp.zero
  have hY'_int : ∀ k, 2 * w < k → Integrable (Y' k) P := fun k hk ↦ by
    rw [hY'_eq k (by omega)]; exact integrable_llrStep_mle hA1c θ A (by omega) (by omega)
  have hE_ge : ∀ {j : ℕ}, m₀ ≤ j → MeasurableSet[obsFiltration 𝓧 j] E := fun {j} hj ↦
    (obsFiltration 𝓧).mono hj _ hE
  have h_low_out : ∀ k, 2 * w < k → k ∉ 𝒩' →
      (fun _ : PathSpace 𝓧 ↦ μ_hi q) ≤ᵐ[P[|E]] (P[|E])[Y' k | 𝒢 (k - 2 * w - 1)] :=
    fun k hk hk𝒩 ↦ by
      rw [hY'_eq k (by omega), h𝒢_apply]
      exact condExp_ge_of_le_cond
        ((obsFiltration 𝓧).mono (by omega : m₀ + (k - 2 * w - 1) ≤ m₀ + k - w - 2))
        ((obsFiltration 𝓧).le (m₀ + k - w - 2)) (hE_ge (by omega : m₀ ≤ m₀ + (k - 2 * w - 1)))
        hE0 (hY'_eq k (by omega) ▸ hY'_int k hk)
        (lem_lb_exp_repaired_notMem hsupp hA1c hw hν (by omega) h𝒩 θ hk𝒩)
  have h_low_in : ∀ k, 2 * w < k → k ∈ 𝒩' →
      (fun _ : PathSpace 𝓧 ↦ μ_lo q) ≤ᵐ[P[|E]] (P[|E])[Y' k | 𝒢 (k - 2 * w - 1)] :=
    fun k hk hk𝒩 ↦ by
      rw [hY'_eq k (by omega), h𝒢_apply]
      exact condExp_ge_of_le_cond
        ((obsFiltration 𝓧).mono (by omega : m₀ + (k - 2 * w - 1) ≤ m₀ + k - w - 2))
        ((obsFiltration 𝓧).le (m₀ + k - w - 2)) (hE_ge (by omega : m₀ ≤ m₀ + (k - 2 * w - 1)))
        hE0 (hY'_eq k (by omega) ▸ hY'_int k hk)
        (lem_lb_exp_repaired_mem hsupp hA1c hw hν (by omega) h𝒩 θ hk𝒩)
  have h_up : ∀ k, 2 * w < k →
      (P[|E])[Y' k | 𝒢 (k - 1)] ≤ᵐ[P[|E]] fun _ ↦ maxKL M θ := fun k hk ↦ by
    rw [hY'_eq k (by omega), h𝒢_apply, show m₀ + (k - 1) = m₀ + k - 1 by omega]
    exact condExp_le_of_le_cond le_rfl ((obsFiltration 𝓧).le (m₀ + k - 1))
      (hE_ge (by omega : m₀ ≤ m₀ + k - 1)) hE0 (hY'_eq k (by omega) ▸ hY'_int k hk)
      (condExp_llrStep_mle_le_maxKL hsupp hA1c θ A hw (by omega) (by omega))
  have h_var : ∀ k, 2 * w < k →
      (P[|E])[fun ω ↦ Y' k ω ^ 2 | 𝒢 (k - 1)] ≤ᵐ[P[|E]] fun _ ↦ V := fun k hk ↦ by
    have hsq_eq : (fun ω ↦ Y' k ω ^ 2) =
        fun ω ↦ llrStep M (mleθ M A w (m₀ + k) ω) A (m₀ + k) ω ^ 2 :=
      funext fun ω ↦ congrArg (· ^ 2) (congrFun (hY'_eq k (by omega)) ω)
    have hsq_int : Integrable (fun ω ↦ Y' k ω ^ 2) P := by
      rw [hsq_eq]
      exact (memLp_llrStep_mle_Ppost hA1c θ A (by omega : ν ≤ m₀ + k)
        (by omega : w < m₀ + k)).integrable_sq
    rw [hsq_eq, h𝒢_apply, show m₀ + (k - 1) = m₀ + k - 1 by omega]
    exact condExp_le_of_le_cond le_rfl ((obsFiltration 𝓧).le (m₀ + k - 1))
      (hE_ge (by omega : m₀ ≤ m₀ + k - 1)) hE0 (hsq_eq ▸ hsq_int)
      (condExp_llrStep_mle_sq_le hV θ A hw (by omega : ν ≤ m₀ + k) (by omega : w < m₀ + k))
  have h_samp : ∀ n : ℕ, 1 ≤ n →
      ((Set.Icc (2 * w + 1) (2 * w + n) ∩ 𝒩').ncard : ℝ) ≤
        (n : ℝ) / ((2 * w : ℕ) : ℝ) * ((2 * q : ℕ) : ℝ) + (q : ℝ) := fun n _ ↦ by
    have himg : (fun k ↦ m₀ + k) '' (Set.Icc (2 * w + 1) (2 * w + n) ∩ 𝒩') =
        Set.Icc (m₀ + 2 * w + 1) (m₀ + 2 * w + n) ∩ 𝒩 := by
      ext m; constructor
      · rintro ⟨k, ⟨⟨hk1, hk2⟩, hk𝒩⟩, rfl⟩; dsimp only; exact ⟨⟨by omega, by omega⟩, hk𝒩⟩
      · rintro ⟨⟨hm1, hm2⟩, hm𝒩⟩
        have hm_sub : m₀ + (m - m₀) = m := Nat.add_sub_cancel' (by omega)
        exact ⟨m - m₀, ⟨⟨by omega, by omega⟩, by change m₀ + (m - m₀) ∈ 𝒩; rwa [hm_sub]⟩,
          hm_sub⟩
    have hinj : Function.Injective (fun k : ℕ ↦ m₀ + k) := fun _ _ h ↦ Nat.add_left_cancel h
    rw [← Set.ncard_image_of_injective _ hinj, himg]
    have hle := h𝒩.ncard_Icc_le hw (by omega : w ≤ m₀ + 2 * w) n
    refine hle.trans_eq ?_
    have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hw0]
  have hne_top : ∫⁻ ω, ENat.toENNReal (delayedHittingTime Y' (2 * w) b ω) ∂(P[|E]) ≠ ⊤ :=
    (th_appen_i hY'_meas hY'_L2 (2 * w) 𝒩' hb hμ_lo_pos hμ_hi_pos hI_pos hV_pos
      h_low_out h_low_in h_up h_var).1
  have htoReal := hC hY'_meas hY'_L2 (2 * w) (by omega) 𝒩' (q := 2 * q) (q_off := q)
    hb (by omega) (Nat.cast_nonneg q) hμ_lo_ge hμ_hi_ge h_low_out h_low_in h_up h_var h_samp
  have hQ_le : ∫⁻ ω, ENat.toENNReal (delayedHittingTime Y' (2 * w) b ω) ∂(P[|E]) ≤
      ENNReal.ofReal ((b + 2 * (w : ℝ) * maxKL M θ + μ_hi q * q +
        C * (1 + Real.sqrt b + Real.sqrt (2 * (w : ℝ)))) /
        (μ_hi q * (1 - (q : ℝ) / w))) := by
    have hB_nn : 0 ≤ (b + ((2 * w : ℕ) : ℝ) * maxKL M θ + μ_hi q * q +
        C * (1 + Real.sqrt b + Real.sqrt ((2 * w : ℕ) : ℝ))) /
        (μ_hi q * (1 - ((2 * q : ℕ) : ℝ) / ((2 * w : ℕ) : ℝ))) := by
      have h1mq : 0 < 1 - ((2 * q : ℕ) : ℝ) / ((2 * w : ℕ) : ℝ) :=
        sub_pos.mpr ((div_lt_one (by exact_mod_cast (by omega : 0 < 2 * w))).mpr
          (by exact_mod_cast (by omega : 2 * q < 2 * w)))
      positivity
    have hrew : ((b + ((2 * w : ℕ) : ℝ) * maxKL M θ + μ_hi q * q +
          C * (1 + Real.sqrt b + Real.sqrt ((2 * w : ℕ) : ℝ))) /
          (μ_hi q * (1 - ((2 * q : ℕ) : ℝ) / ((2 * w : ℕ) : ℝ)))) =
        (b + 2 * (w : ℝ) * maxKL M θ + μ_hi q * q +
          C * (1 + Real.sqrt b + Real.sqrt (2 * (w : ℝ)))) /
          (μ_hi q * (1 - (q : ℝ) / w)) := by
      push_cast; rw [mul_div_mul_left _ _ two_ne_zero]
    exact hrew ▸ (ENNReal.le_ofReal_iff_toReal_le hne_top hB_nn).mpr htoReal
  have hrest_eq : P.restrict E = P E • P[|E] := by
    change P.restrict E = P E • ((P E)⁻¹ • P.restrict E)
    rw [smul_smul, ENNReal.mul_inv_cancel hE0 (measure_ne_top P E), one_smul]
  calc ∫⁻ ω in E, (ENat.toENNReal (wccStoppingTime M A w b ω) - ((ν - 1 : ℕ) : ℝ≥0∞)) ∂P
      ≤ ∫⁻ ω in E, (((m₀ - (ν - 1) : ℕ) : ℝ≥0∞) +
          ENat.toENNReal (delayedHittingTime Y' (2 * w) b ω)) ∂P :=
        setLIntegral_mono_ae' ((obsFiltration 𝓧).le m₀ E hE)
          (Eventually.of_forall fun ω _ ↦ toENNReal_wccStoppingTime_sub_le M A hνm b ω)
    _ = P E * (((m₀ - (ν - 1) : ℕ) : ℝ≥0∞) +
          ∫⁻ ω, ENat.toENNReal (delayedHittingTime Y' (2 * w) b ω) ∂(P[|E])) := by
        rw [hrest_eq, lintegral_smul_measure, smul_eq_mul, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ (((m₀ - (ν - 1) : ℕ) : ℝ≥0∞) + ENNReal.ofReal ((b + 2 * (w : ℝ) * maxKL M θ +
          μ_hi q * q + C * (1 + Real.sqrt b + Real.sqrt (2 * (w : ℝ)))) /
          (μ_hi q * (1 - (q : ℝ) / w)))) * P E := by
        rw [mul_comm]; exact mul_le_mul_left (add_le_add le_rfl hQ_le) (P E)
    _ = ENNReal.ofReal ((m₀ - (ν - 1) : ℕ) +
          (b + 2 * (w : ℝ) * maxKL M θ + μ_hi q * q +
            C * (1 + Real.sqrt b + Real.sqrt (2 * (w : ℝ)))) /
            (μ_hi q * (1 - (q : ℝ) / w))) * P E := by
        rw [← ENNReal.ofReal_natCast (m₀ - (ν - 1)), ENNReal.ofReal_add (Nat.cast_nonneg _)]
        have h1mq : 0 < 1 - (q : ℝ) / w :=
          sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hw)).mpr (Nat.cast_lt.mpr hqw))
        positivity

end UnifiedBound

/-! ### Asymptotic upper bound (`th:aub`) and Lorden delay upper bound -/

section AsymptoticUpperBounds

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

private lemma eventually_appen_bound_wcc
    {M : DensityModel lam 𝔸 Θ} [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    (hA2 : AssumpA2 M) (hA3 : AssumpA3 M) (θ : Θ) (C : ℝ)
    {ι : Type*} {l : Filter ι} {w q : ι → ℕ} {b : ι → ℝ}
    (hq_top : Tendsto q l atTop) (hw_top : Tendsto w l atTop) (hb_top : Tendsto b l atTop)
    (hq_o_w : Tendsto (fun i ↦ (q i : ℝ) / (w i : ℝ)) l (𝓝 0))
    (hw_o_b : Tendsto (fun i ↦ (w i : ℝ) / b i) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l,
      (b i + 2 * (w i : ℝ) * maxKL M θ +
          (maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q i) * (q i : ℝ) +
          C * (1 + Real.sqrt (b i) + Real.sqrt (2 * (w i : ℝ)))) /
        ((maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q i) *
          (1 - (q i : ℝ) / (w i : ℝ))) ≤ (1 + ε) * (b i / maxKL M θ) := by
  obtain ⟨hρ_nn, _⟩ := maxBhatCoeff_bounds M
  have hρ_tend : Tendsto (fun n : ℕ ↦ maxBhatCoeff M ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn (maxBhatCoeff_lt_one hA3)
  have hμ_lim : Tendsto (fun i ↦ maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q i)
      l (𝓝 (maxKL M θ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (hρ_tend.comp hq_top))
  have hw2_o_w2 : Tendsto (fun i ↦ ((2 * q i : ℕ) : ℝ) / ((2 * w i : ℕ) : ℝ)) l (𝓝 0) :=
    hq_o_w.congr fun i ↦ by push_cast; rw [mul_div_mul_left _ _ two_ne_zero]
  have hw2_o_b : Tendsto (fun i ↦ ((2 * w i : ℕ) : ℝ) / b i) l (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (2 : ℝ)) l (𝓝 2)).mul
      hw_o_b
  have hq_o_b : Tendsto (fun i ↦ (q i : ℝ) / b i) l (𝓝 0) := by
    have hmul : Tendsto (fun i ↦ ((q i : ℝ) / (w i : ℝ)) * ((w i : ℝ) / b i)) l (𝓝 0) := by
      simpa using hq_o_w.mul hw_o_b
    refine hmul.congr' ?_
    filter_upwards [hw_top.eventually (eventually_ge_atTop 1)] with i hwi
    have hwi_ne : (w i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hwi_ne]
  have hbd := appen_bound_eventually_le (C := C) (maxKL_pos_of_assumpA2 hA2 θ) hb_top
    hw2_o_w2 hw2_o_b hq_o_b hμ_lim hε
  filter_upwards [hbd] with i hi
  have h2qw : ((2 * q i : ℕ) : ℝ) / ((2 * w i : ℕ) : ℝ) = (q i : ℝ) / (w i : ℝ) := by
    push_cast; rw [mul_div_mul_left _ _ two_ne_zero]
  rw [h2qw] at hi
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hi

/-- **Non-asymptotic conditional delay upper bound (`th:aub`, `paper.tex:831-835`)**:
for `1 ≤ w`, `q < w`, `Q₀ ≤ q`, `0 < b`, and `WindowExploreSet w q 𝒩`, the conditional
expected stopping time given any initial action sequence `a₁, …, a_w` is uniformly bounded. -/
theorem th_aub_nonasymp
    [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M)
    (hA2 : AssumpA2 M) (hA3 : AssumpA3 M) (θ : Θ) :
    ∃ Q₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {w q : ℕ} {𝒩 : Set ℕ} {b : ℝ},
        1 ≤ w → q < w → Q₀ ≤ q → 0 < b → WindowExploreSet w q 𝒩 →
        let A := wccPolicy (𝓧 := 𝓧) M w 𝒩
        let μ_high := maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q
        ⨆ a : ℕ → 𝔸,
          ∫⁻ ω, ENat.toENNReal (wccStoppingTime M A w b ω)
            ∂((Ppost M 1 θ A)[|initActionEvent A w a]) ≤
          ENNReal.ofReal ((w : ℝ) +
            (b + 2 * (w : ℝ) * maxKL M θ + μ_high * q +
              C * (1 + Real.sqrt b + Real.sqrt (2 * (w : ℝ)))) /
              (μ_high * (1 - (q : ℝ) / w))) := by
  obtain ⟨Q₀, C, hC_pos, hbd⟩ :=
    exists_const_setLIntegral_wccStoppingTime_sub_le (𝓧 := 𝓧) hsupp hA1c hA2 hA3 θ
  refine ⟨Q₀, C, hC_pos, fun {w q 𝒩 b} hw hqw hqQ hb h𝒩 ↦ ?_⟩
  refine iSup_le fun a ↦ ?_
  let A := wccPolicy (𝓧 := 𝓧) M w 𝒩
  let E := initActionEvent A w a
  have hE_meas : MeasurableSet[obsFiltration 𝓧 w] E :=
    measurableSet_initActionEvent_obsFiltration A w a
  have hE_pos : 0 < Ppost M 1 θ A E := Ppost_initActionEvent_wccPolicy_pos M 1 θ w 𝒩 a
  have hE_ne_top : Ppost M 1 θ A E ≠ ⊤ := measure_ne_top _ _
  have hsub := (hbd hw hqw hqQ le_rfl (by simp) hb h𝒩 hE_meas).2
  simp only [Nat.sub_self, Nat.cast_zero, tsub_zero] at hsub
  change ∫⁻ ω, ENat.toENNReal (wccStoppingTime M A w b ω)
      ∂((Ppost M 1 θ A E)⁻¹ • (Ppost M 1 θ A).restrict E) ≤ _
  rw [lintegral_smul_measure]
  calc (Ppost M 1 θ A E)⁻¹ * ∫⁻ ω in E, ENat.toENNReal (wccStoppingTime M A w b ω)
        ∂(Ppost M 1 θ A)
      ≤ (Ppost M 1 θ A E)⁻¹ * (ENNReal.ofReal ((w : ℝ) +
          (b + 2 * (w : ℝ) * maxKL M θ +
            (maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q) * q +
            C * (1 + Real.sqrt b + Real.sqrt (2 * (w : ℝ)))) /
            ((maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q) * (1 - (q : ℝ) / w))) *
          Ppost M 1 θ A E) := mul_le_mul_right hsub _
    _ = ENNReal.ofReal _ * ((Ppost M 1 θ A E)⁻¹ * Ppost M 1 θ A E) := by ring
    _ = ENNReal.ofReal _ := by rw [ENNReal.inv_mul_cancel hE_pos.ne' hE_ne_top, mul_one]

/-- **Theorem 2 (`th:aub`, `paper.tex:831-835`)**:
as `q, w, b → ∞` with `q = o(w)`, `w = o(b)`, and `WindowExploreSet (w i) (q i) (𝒩 i)`,
eventually `⨆ a, E_{1, A*}^θ[T_{b, A*} | A*_1 = a_1, …, A*_w = a_w] ≤ (1 + ε) * (b / I^θ)`. -/
theorem th_aub
    [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    [Fintype Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M)
    (hA2 : AssumpA2 M) (hA3 : AssumpA3 M) (θ : Θ)
    {ι : Type*} {l : Filter ι} {w q : ι → ℕ} {𝒩 : ι → Set ℕ} {b : ι → ℝ}
    (hq_top : Tendsto q l atTop) (hw_top : Tendsto w l atTop) (hb_top : Tendsto b l atTop)
    (hq_o_w : Tendsto (fun i ↦ (q i : ℝ) / (w i : ℝ)) l (𝓝 0))
    (hw_o_b : Tendsto (fun i ↦ (w i : ℝ) / b i) l (𝓝 0))
    (h𝒩 : ∀ᶠ i in l, WindowExploreSet (w i) (q i) (𝒩 i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l,
      ⨆ a : ℕ → 𝔸,
        ∫⁻ ω, ENat.toENNReal (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (b i) ω)
          ∂((Ppost M 1 θ (wccPolicy M (w i) (𝒩 i)))[|
            initActionEvent (wccPolicy M (w i) (𝒩 i)) (w i) a]) ≤
        ENNReal.ofReal ((1 + ε) * (b i / maxKL M θ)) := by
  classical
  obtain ⟨Q₀, C, _, hnonas⟩ := th_aub_nonasymp (𝓧 := 𝓧) hsupp hA1c hA2 hA3 θ
  have hI_pos : 0 < maxKL M θ := maxKL_pos_of_assumpA2 hA2 θ
  have hε2 : 0 < ε / 2 := half_pos hε
  have hbd := eventually_appen_bound_wcc hA2 hA3 θ C hq_top hw_top hb_top hq_o_w hw_o_b hε2
  have hw_le_half : ∀ᶠ i in l, (w i : ℝ) ≤ (ε / 2) * (b i / maxKL M θ) := by
    have hlt := hw_o_b.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) / maxKL M θ))
    filter_upwards [hlt, hb_top.eventually (eventually_gt_atTop 0)] with i hdiv hbi
    calc (w i : ℝ) = ((w i : ℝ) / b i) * b i := by field_simp [hbi.ne']
      _ ≤ ((ε / 2) / maxKL M θ) * b i := mul_le_mul_of_nonneg_right hdiv.le hbi.le
      _ = (ε / 2) * (b i / maxKL M θ) := by ring
  have hq_lt : ∀ᶠ i in l, q i < w i := by
    filter_upwards [hw_top.eventually (eventually_ge_atTop 1),
      hq_o_w.eventually (gt_mem_nhds one_pos)] with i hwi hdiv
    exact Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr hwi)).mp hdiv)
  filter_upwards [hw_top.eventually (eventually_ge_atTop 1), hq_lt,
    hq_top.eventually (eventually_ge_atTop Q₀), hb_top.eventually (eventually_gt_atTop 0),
    h𝒩, hbd, hw_le_half] with i hwi hqli hqiQ hbi h𝒩i hB hwh
  refine (hnonas hwi hqli hqiQ hbi h𝒩i).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

/-- Non-asymptotic uniform-in-`ν` Lorden delay upper bound for `wccStoppingTime`. -/
theorem wcc_lorden_delay_upper_nonasymp
    [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M)
    (hA2 : AssumpA2 M) (hA3 : AssumpA3 M) (θ : Θ) :
    ∃ Q₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {w q : ℕ} {𝒩 : Set ℕ} {b : ℝ},
        1 ≤ w → q < w → Q₀ ≤ q → 0 < b → WindowExploreSet w q 𝒩 →
        let A := wccPolicy (𝓧 := 𝓧) M w 𝒩
        let μ_high := maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q
        lordenCost M θ A (wccStoppingTime M A w b) ≤
          ENNReal.ofReal
            ((b + 2 * (w : ℝ) * maxKL M θ + μ_high * q +
              C * (1 + Real.sqrt b + Real.sqrt (2 * (w : ℝ)))) /
              (μ_high * (1 - (q : ℝ) / w))) := by
  obtain ⟨Q₀, C, hC_pos, hbd⟩ :=
    exists_const_setLIntegral_wccStoppingTime_sub_le (𝓧 := 𝓧) hsupp hA1c hA2 hA3 θ
  refine ⟨Q₀, C, hC_pos, fun {w q 𝒩 b} hw hqw hqQ hb h𝒩 ↦ ?_⟩
  dsimp only
  rw [lordenCost_def, lordenDelay_def]
  refine iSup_le fun ν ↦ iSup_le fun hν ↦ ?_
  refine (essSup_condLExp_le_iff ((obsFiltration 𝓧).le (ν - 1))).mpr fun E hE ↦ ?_
  have hsub := (hbd hw hqw hqQ hν le_rfl hb h𝒩 hE).2
  simpa only [Nat.sub_self, Nat.cast_zero, zero_add] using hsub

/-- Asymptotic Lorden delay upper bound for the WCC procedure along any filter where
`q, w, b → ∞`, `q = o(w)`, `w = o(b)`, and `WindowExploreSet (w i) (q i) (𝒩 i)`. -/
theorem wcc_lorden_delay_upper
    [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    [Fintype Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M)
    (hA2 : AssumpA2 M) (hA3 : AssumpA3 M) (θ : Θ)
    {ι : Type*} {l : Filter ι} {w q : ι → ℕ} {𝒩 : ι → Set ℕ} {b : ι → ℝ}
    (hq_top : Tendsto q l atTop) (hw_top : Tendsto w l atTop) (hb_top : Tendsto b l atTop)
    (hq_o_w : Tendsto (fun i ↦ (q i : ℝ) / (w i : ℝ)) l (𝓝 0))
    (hw_o_b : Tendsto (fun i ↦ (w i : ℝ) / b i) l (𝓝 0))
    (h𝒩 : ∀ᶠ i in l, WindowExploreSet (w i) (q i) (𝒩 i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l,
      lordenCost M θ (wccPolicy M (w i) (𝒩 i))
          (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (b i)) ≤
        ENNReal.ofReal ((1 + ε) * (b i / maxKL M θ)) := by
  classical
  obtain ⟨Q₀, C, _, hnonas⟩ :=
    wcc_lorden_delay_upper_nonasymp (𝓧 := 𝓧) hsupp hA1c hA2 hA3 θ
  have hbd := eventually_appen_bound_wcc hA2 hA3 θ C hq_top hw_top hb_top hq_o_w hw_o_b hε
  have hq_lt : ∀ᶠ i in l, q i < w i := by
    filter_upwards [hw_top.eventually (eventually_ge_atTop 1),
      hq_o_w.eventually (gt_mem_nhds one_pos)] with i hwi hdiv
    exact Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr hwi)).mp hdiv)
  filter_upwards [hw_top.eventually (eventually_ge_atTop 1), hq_lt,
    hq_top.eventually (eventually_ge_atTop Q₀), hb_top.eventually (eventually_gt_atTop 0),
    h𝒩, hbd] with i hwi hqli hqiQ hbi h𝒩i hB
  exact (hnonas hwi hqli hqiQ hbi h𝒩i).trans (ENNReal.ofReal_le_ofReal hB)

end AsymptoticUpperBounds

/-! ### First-order asymptotic optimality (`Corollary`) and joint concrete witness -/

section AsymptoticOptimality

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- **Corollary (`paper.tex:879-884`)**: setting `b i = Real.log (γ i)` with `γ → ∞`,
`q, w → ∞`, `q = o(w)`, `w = o(log γ)`, and `WindowExploreSet (w i) (q i) (𝒩 i)` guarantees
eventual admissibility `(A*, T) ∈ 𝒞_γ` together with finiteness and asymptotic optimality
`𝒥_θ(A*, T) ~ inf_{(A, T) ∈ 𝒞_γ} 𝒥_θ(A, T) ~ log γ / I^θ` for every `θ : Θ`. -/
theorem wcc_asymptotic_optimality
    [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    [Fintype Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M)
    (hA2 : AssumpA2 M) (hA3 : AssumpA3 M)
    {ι : Type*} {l : Filter ι} {w q : ι → ℕ} {𝒩 : ι → Set ℕ} {γ : ι → ℝ}
    (hγ_top : Tendsto γ l atTop) (hq_top : Tendsto q l atTop) (hw_top : Tendsto w l atTop)
    (hq_o_w : Tendsto (fun i ↦ (q i : ℝ) / (w i : ℝ)) l (𝓝 0))
    (hw_o_log : Tendsto (fun i ↦ (w i : ℝ) / Real.log (γ i)) l (𝓝 0))
    (h𝒩 : ∀ᶠ i in l, WindowExploreSet (w i) (q i) (𝒩 i)) :
    (∀ᶠ i in l, inProcClass M (γ i) (wccPolicy M (w i) (𝒩 i))
      (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i)))) ∧
    (∀ θ : Θ,
      (∀ᶠ i in l, lordenCost M θ (wccPolicy M (w i) (𝒩 i))
        (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i))) ≠ ⊤) ∧
      (∀ᶠ i in l, optDelay M (γ i) θ ≠ ⊤) ∧
      Tendsto (fun i ↦ (lordenCost M θ (wccPolicy M (w i) (𝒩 i))
          (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i)))).toReal /
          (Real.log (γ i) / maxKL M θ)) l (𝓝 1) ∧
      Tendsto (fun i ↦ (optDelay M (γ i) θ).toReal /
          (Real.log (γ i) / maxKL M θ)) l (𝓝 1) ∧
      Tendsto (fun i ↦ (lordenCost M θ (wccPolicy M (w i) (𝒩 i))
          (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i)))).toReal /
          (optDelay M (γ i) θ).toReal) l (𝓝 1)) := by
  classical
  have hlog_top : Tendsto (fun i ↦ Real.log (γ i)) l atTop :=
    Real.tendsto_log_atTop.comp hγ_top
  have hin : ∀ᶠ i in l, inProcClass M (γ i) (wccPolicy M (w i) (𝒩 i))
      (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i))) := by
    filter_upwards [hw_top.eventually (eventually_ge_atTop 1),
      hγ_top.eventually (eventually_gt_atTop 1)] with i hwi hγi
    exact lem1 hsupp (wccPolicy M (w i) (𝒩 i)) hwi hγi
  refine ⟨hin, fun θ ↦ ?_⟩
  have hI_pos : 0 < maxKL M θ := maxKL_pos_of_assumpA2 hA2 θ
  have hub1 := wcc_lorden_delay_upper (𝓧 := 𝓧) hsupp hA1c hA2 hA3 θ
    hq_top hw_top hlog_top hq_o_w hw_o_log h𝒩 one_pos
  have hJ_fin : ∀ᶠ i in l, lordenCost M θ (wccPolicy M (w i) (𝒩 i))
      (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i))) ≠ ⊤ := by
    filter_upwards [hub1] with i hi
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  have hopt_fin : ∀ᶠ i in l, optDelay M (γ i) θ ≠ ⊤ := by
    filter_upwards [hin, hJ_fin] with i hini hJi
    exact ne_top_of_le_ne_top hJi (optDelay_le_of_inProcClass θ hini)
  have hsand : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ i in l,
      1 - ε ≤ (optDelay M (γ i) θ).toReal / (Real.log (γ i) / maxKL M θ) ∧
      (optDelay M (γ i) θ).toReal / (Real.log (γ i) / maxKL M θ) ≤
        (lordenCost M θ (wccPolicy M (w i) (𝒩 i))
          (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i)))).toReal /
          (Real.log (γ i) / maxKL M θ) ∧
      (lordenCost M θ (wccPolicy M (w i) (𝒩 i))
          (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i)))).toReal /
          (Real.log (γ i) / maxKL M θ) ≤ 1 + ε := fun {ε} hε ↦ by
    obtain ⟨γ₀, _, hlb_bd⟩ := th_LB (𝓧 := 𝓧) hsupp hA1c.to_assumpA1 hA2 θ ε hε
    have hub := wcc_lorden_delay_upper (𝓧 := 𝓧) hsupp hA1c hA2 hA3 θ
      hq_top hw_top hlog_top hq_o_w hw_o_log h𝒩 hε
    filter_upwards [hin, hJ_fin, hopt_fin, hγ_top.eventually (eventually_ge_atTop γ₀),
      hlog_top.eventually (eventually_gt_atTop 0), hub]
      with i hini hJi hopti hγi hlogi hubi
    have hL_pos : 0 < Real.log (γ i) / maxKL M θ := div_pos hlogi hI_pos
    have hle_opt := optDelay_le_of_inProcClass θ hini
    have hreal1 : (1 - ε) * (Real.log (γ i) / maxKL M θ) ≤ (optDelay M (γ i) θ).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hopti).mp (hlb_bd (γ i) hγi)
    have hreal2 : (optDelay M (γ i) θ).toReal ≤ (lordenCost M θ (wccPolicy M (w i) (𝒩 i))
        (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i)))).toReal :=
      ENNReal.toReal_mono hJi hle_opt
    have hreal3 : (lordenCost M θ (wccPolicy M (w i) (𝒩 i))
        (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i)))).toReal ≤
        (1 + ε) * (Real.log (γ i) / maxKL M θ) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hubi
    refine ⟨(le_div_iff₀ hL_pos).mpr hreal1,
      div_le_div_of_nonneg_right hreal2 hL_pos.le,
      (div_le_iff₀ hL_pos).mpr hreal3⟩
  have hJ_lim : Tendsto (fun i ↦ (lordenCost M θ (wccPolicy M (w i) (𝒩 i))
      (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i)))).toReal /
      (Real.log (γ i) / maxKL M θ)) l (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hsand (half_pos hε)] with i ⟨h1, h2, h3⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hopt_lim : Tendsto (fun i ↦ (optDelay M (γ i) θ).toReal /
      (Real.log (γ i) / maxKL M θ)) l (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hsand (half_pos hε)] with i ⟨h1, h2, h3⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hratio_lim : Tendsto (fun i ↦ (lordenCost M θ (wccPolicy M (w i) (𝒩 i))
      (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i)))).toReal /
      (optDelay M (γ i) θ).toReal) l (𝓝 1) := by
    have hdiv : Tendsto (fun i ↦ ((lordenCost M θ (wccPolicy M (w i) (𝒩 i))
        (wccStoppingTime M (wccPolicy M (w i) (𝒩 i)) (w i) (Real.log (γ i)))).toReal /
        (Real.log (γ i) / maxKL M θ)) /
        ((optDelay M (γ i) θ).toReal / (Real.log (γ i) / maxKL M θ))) l (𝓝 (1 / 1)) :=
      hJ_lim.div hopt_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hlog_top.eventually (eventually_gt_atTop 0)] with i hlogi
    have hL_ne : Real.log (γ i) / maxKL M θ ≠ 0 := (div_pos hlogi hI_pos).ne'
    exact div_div_div_cancel_right₀ hL_ne _ _
  exact ⟨hJ_fin, hopt_fin, hJ_lim, hopt_lim, hratio_lim⟩

/-- Joint concrete asymptotic optimality witness on `multichannelBernoulliWitness` (`Bool`,
`Fin 3`, `Fin 3`) with `γ n = exp ((n + 2)^3)`, `w n = (n + 2)^2`, `q n = n + 2`, and
`𝒩 n = periodicExploreSet (w n) (q n)`. -/
theorem exists_joint_wcc_asymptotic_witness :
    let M := multichannelBernoulliWitness
    let γ : ℕ → ℝ := fun n ↦ Real.exp ((n + 2 : ℝ) ^ 3)
    let w : ℕ → ℕ := fun n ↦ (n + 2) ^ 2
    let q : ℕ → ℕ := fun n ↦ n + 2
    let 𝒩 : ℕ → Set ℕ := fun n ↦ periodicExploreSet (w n) (q n)
    (∀ᶠ n in atTop, inProcClass M (γ n) (wccPolicy M (w n) (𝒩 n))
      (wccStoppingTime M (wccPolicy M (w n) (𝒩 n)) (w n) (Real.log (γ n)))) ∧
    (∀ θ : Fin 3,
      (∀ᶠ n in atTop, lordenCost M θ (wccPolicy M (w n) (𝒩 n))
        (wccStoppingTime M (wccPolicy M (w n) (𝒩 n)) (w n) (Real.log (γ n))) ≠ ⊤) ∧
      (∀ᶠ n in atTop, optDelay M (γ n) θ ≠ ⊤) ∧
      Tendsto (fun n ↦ (lordenCost M θ (wccPolicy M (w n) (𝒩 n))
          (wccStoppingTime M (wccPolicy M (w n) (𝒩 n)) (w n) (Real.log (γ n)))).toReal /
          (Real.log (γ n) / maxKL M θ)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (optDelay M (γ n) θ).toReal /
          (Real.log (γ n) / maxKL M θ)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (lordenCost M θ (wccPolicy M (w n) (𝒩 n))
          (wccStoppingTime M (wccPolicy M (w n) (𝒩 n)) (w n) (Real.log (γ n)))).toReal /
          (optDelay M (γ n) θ).toReal) atTop (𝓝 1)) := by
  obtain ⟨hsupp, hA1c, _, hA2, hA3, _⟩ := exists_joint_assumptions_multichannel
  have hγ_top : Tendsto (fun n : ℕ ↦ Real.exp ((n + 2 : ℝ) ^ 3)) atTop atTop :=
    Real.tendsto_exp_atTop.comp <|
      tendsto_atTop_mono (fun n : ℕ ↦ by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        calc (n : ℝ) ≤ n + 2 := by linarith
          _ ≤ (n + 2) ^ 3 := le_self_pow₀ (by linarith) (by omega)) tendsto_natCast_atTop_atTop
  have hq_top : Tendsto (fun n : ℕ ↦ n + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hw_top : Tendsto (fun n : ℕ ↦ (n + 2) ^ 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by nlinarith⟩
  have hq_o_w : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / (((n + 2) ^ 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine hinv.congr fun n ↦ ?_
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hn2]
  have hw_o_log : Tendsto (fun n : ℕ ↦ (((n + 2) ^ 2 : ℕ) : ℝ) /
      Real.log (Real.exp ((n + 2 : ℝ) ^ 3))) atTop (𝓝 0) := by
    refine hq_o_w.congr fun n ↦ ?_
    rw [Real.log_exp]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hn2]
  have h𝒩 : ∀ᶠ n in atTop,
      WindowExploreSet ((n + 2) ^ 2) (n + 2) (periodicExploreSet ((n + 2) ^ 2) (n + 2)) :=
    Eventually.of_forall fun n ↦
      periodicExploreSet_isWindowExploreSet (Nat.one_le_pow 2 (n + 2) (by omega)) (by nlinarith)
  exact wcc_asymptotic_optimality hsupp hA1c hA2 hA3 hγ_top hq_top hw_top hq_o_w hw_o_log h𝒩

end AsymptoticOptimality

end Papers.arxiv_2310_17223
