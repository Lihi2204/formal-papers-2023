module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ubl, Benjamin D. Robinson, Matthew
   T. Hale, "Anomaly Search Over Many Sequences With Switching Costs", arXiv:2303.09647 (v1),
   https://arxiv.org/abs/2303.09647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09647.Defs
public import Papers.arxiv_2303_09647.StageSequential
public import Papers.arxiv_2303_09647.MultiStreamSearch
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi

/-!
# Multi-Stream Wald Identities, Exact Error Rate, and Algorithm 1 Execution

Real-valued multi-stream Wald identities for total observations and switching cost, combined
Problem 1 objective `E[τ + s]`, exact multi-stream false-alarm probability and SPRT threshold
feasibility, and execution equivalence for Algorithm 1 (`algStep`) in Matthew Ubl, Benjamin D.
Robinson, and Matthew T. Hale, *Anomaly Search Over Many Sequences With Switching Costs*
(`arXiv:2303.09647v1`), proved under standard Lean axioms.

## Main results

* Multi-stream Wald identities: `integrable_totalObservations`, `integral_totalObservations_eq`,
  `indepFun_prefixStreams_switchCost`, `integrable_totalSwitchingCost`,
  `integral_totalSwitchingCost_eq`, and combined Problem 1 objective
  `integral_totalObservations_add_totalSwitchingCost_eq` (`E[τ + s]`).
* Exact multi-stream false-alarm probability and Problem 1 constraint feasibility:
  `measureReal_falseAlarmEvent`, `falseAlarmFromRates_le_of_mul_le`,
  `falseAlarmFromRates_le_of_exp_mul_le`, `falseAlarmFromRates_le_eps_of_deltaUStar_le`, and
  `measureReal_falseAlarmEvent_le_eps`.
* Execution equivalence for the state-machine transition `algStep`: `algStep_iterate_stage`,
  `algStep_iterate_switch`, `algStep_iterate_prefix`, and `algStep_iterate_terminal`.

## Source correspondence

* Problem 1 (`E[τ] + E[s]` subject to `P(H^{k_τ} = H₀) ≤ ε`) and multi-stream Wald identities:
  `main.tex` lines 225–232 and 269–271
  (`[label=prob1]`, `[label=eqn:optprob]`, `[label=eqn:constraint]`).
* Overall false-alarm probability `(1 - π) α / ((1 - π) α + π (1 - β))` and SPRT upper-bound
  feasibility: `main.tex` line 317.
* Algorithm 1 (`Quickest Search Algorithm with Switching Costs`): `main.tex` lines 362–382
  (`[label=alg1]`).
-/

public section

namespace Papers.arxiv_2303_09647

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### Multi-stream Wald identities for total observations and switching cost -/

section MultiStreamWald

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

private lemma identDistrib_stageStoppingTime_untopA {P : Measure Ω}
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hident : ∀ k, IdentDistrib (fun ω n ↦ X k n ω) (fun ω n ↦ X 0 n ω) P P) (k : ℕ) :
    IdentDistrib (fun ω ↦ ((stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA : ℝ))
      (fun ω ↦ ((stageStoppingTime μ₀ μ₁ (X 0) γL γU ω).untopA : ℝ)) P P := by
  have heq : ∀ j, (fun ω ↦ ((stageStoppingTime μ₀ μ₁ (X j) γL γU ω).untopA : ℝ)) =
      (fun s : ℕ → 𝒳 ↦
        ((stageStoppingTime μ₀ μ₁ (fun m (s' : ℕ → 𝒳) ↦ s' m) γL γU s).untopA : ℝ)) ∘
      (fun ω n ↦ X j n ω) := by
    intro j
    ext ω
    simp only [Function.comp_apply, stageStoppingTime_comp_stream μ₀ μ₁ (X j) γL γU ω]
  rw [heq k, heq 0]
  exact (hident k).comp (measurable_from_nat.comp
    (measurable_stageStoppingTime μ₀ μ₁ (fun n ↦ measurable_pi_apply n) γL γU).untopA)

private lemma stageTargetEvent_real_eq {P : Measure Ω}
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hident : ∀ k, IdentDistrib (fun ω n ↦ X k n ω) (fun ω n ↦ X 0 n ω) P P) (k : ℕ) :
    P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU) := by
  rw [← preimage_stageTargetEvent_coordStream (Y := X k),
    ← preimage_stageTargetEvent_coordStream (Y := X 0)]
  exact congrArg ENNReal.toReal ((hident k).measure_mem_eq
    (measurableSet_stageTargetEvent μ₀ μ₁ (fun n ↦ measurable_pi_apply n) γL γU))

private lemma ae_ne_top_stageStoppingTime_of_identDistrib {P : Measure Ω}
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hident : ∀ k, IdentDistrib (fun ω n ↦ X k n ω) (fun ω n ↦ X 0 n ω) P P)
    (hτ₀ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ (X 0) γL γU ω) ∂P ≠ ⊤)
    (k : ℕ) :
    ∀ᵐ ω ∂P, stageStoppingTime μ₀ μ₁ (X k) γL γU ω ≠ ⊤ := by
  have h0 : ∀ᵐ ω ∂P, stageStoppingTime μ₀ μ₁ (X 0) γL γU ω ≠ ⊤ :=
    ae_ne_top_of_lintegral_toENNReal_ne_top
      (measurable_stageStoppingTime μ₀ μ₁ (hX 0) γL γU) hτ₀
  have hcoord_meas : MeasurableSet
      {s : ℕ → 𝒳 | stageStoppingTime μ₀ μ₁ (fun m (s' : ℕ → 𝒳) ↦ s' m) γL γU s = ⊤} :=
    (measurable_stageStoppingTime μ₀ μ₁ (fun m ↦ measurable_pi_apply m) γL γU)
      (measurableSet_singleton ⊤)
  have hpre : ∀ j, {ω | stageStoppingTime μ₀ μ₁ (X j) γL γU ω = ⊤} =
      (fun ω n ↦ X j n ω) ⁻¹'
        {s : ℕ → 𝒳 | stageStoppingTime μ₀ μ₁ (fun m (s' : ℕ → 𝒳) ↦ s' m) γL γU s = ⊤} := by
    intro j
    ext ω
    simp only [mem_ofPred_eq, mem_preimage]
    rw [stageStoppingTime_comp_stream]
  have h0_null : P {ω | stageStoppingTime μ₀ μ₁ (X 0) γL γU ω = ⊤} = 0 := by
    have h0' := ae_iff.mp h0
    simpa only [not_not] using h0'
  rw [ae_iff]
  simp only [not_not]
  rw [hpre k, (hident k).measure_mem_eq hcoord_meas, ← hpre 0]
  exact h0_null

private lemma totalObservations_stopped_setup {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hident : ∀ k, IdentDistrib (fun ω n ↦ X k n ω) (fun ω n ↦ X 0 n ω) P P)
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hτ₀ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ (X 0) γL γU ω) ∂P ≠ ⊤) :
    let A : ℕ → Set Ω := fun k ↦ {ω | (k : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω}
    let Z : ℕ → Ω → ℝ := fun k ω ↦ ((stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA : ℝ)
    Integrable (totalObservations μ₀ μ₁ X γL γU) P ∧
      ∫ ω, totalObservations μ₀ μ₁ X γL γU ω ∂P =
        ∑' k : ℕ, P.real (A k) * ∫ ω, Z k ω ∂P := by
  intro A Z
  have ht0 : Integrable (fun ω ↦ ((stageStoppingTime μ₀ μ₁ (X 0) γL γU ω).untopA : ℝ)) P :=
    (integrable_and_integral_untopA_of_lintegral_ne_top
      (measurable_stageStoppingTime μ₀ μ₁ (hX 0) γL γU) hτ₀).1
  let h𝒴 : ∀ j, Measurable (fun ω n ↦ X j n ω) := fun j ↦ measurable_pi_iff.mpr (hX j)
  let ℱ := prefixFiltration (fun j ω n ↦ X j n ω) h𝒴
  have hp_eq := stageTargetEvent_real_eq (μ₀ := μ₀) (μ₁ := μ₁) (γL := γL) (γU := γU) hident
  have hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P :=
    identDistrib_stageStoppingTime_untopA hident
  have hsum_prob : Summable fun k ↦ P.real (A k) := by
    simp_rw [A, measureReal_le_firstTargetIdx hX hindep hp_eq]
    exact summable_geometric_of_lt_one (sub_nonneg.mpr measureReal_le_one) (sub_lt_self 1 hp_pos)
  have hindep_ind : ∀ k, (A k).indicator (1 : Ω → ℝ) ⟂ᵢ[P] Z k := by
    intro k
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le (hindep.indep_prefixFiltration h𝒴 k) ?_ ?_
    · exact (measurable_const.indicator
        (measurableSet_le_firstTargetIdx_prefixFiltration hX γL γU k)).comap_le
    · have heq : Z k = (fun s : ℕ → 𝒳 ↦
          ((stageStoppingTime μ₀ μ₁ (fun m (s' : ℕ → 𝒳) ↦ s' m) γL γU s).untopA : ℝ)) ∘
          (fun ω n ↦ X k n ω) := by
        ext ω
        simp only [Z, Function.comp_apply, stageStoppingTime_comp_stream μ₀ μ₁ (X k) γL γU ω]
      rw [heq]
      exact ((measurable_from_nat.comp
        (measurable_stageStoppingTime μ₀ μ₁
          (fun n ↦ measurable_pi_apply n) γL γU).untopA).comp (comap_measurable _)).comap_le
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    ℱ.le k _ (measurableSet_le_firstTargetIdx_prefixFiltration hX γL γU k)
  have hZ_int : ∀ k, Integrable (Z k) P := fun k ↦ (hidZ k).symm.integrable_snd ht0
  have hae_first := ae_ne_top_firstTargetIdx hX hindep hp_eq hp_pos
  have hae_eq : totalObservations μ₀ μ₁ X γL γU =ᵐ[P] fun ω ↦ ∑' k, (A k).indicator (Z k) ω := by
    filter_upwards [hae_first] with ω hK
    lift firstTargetIdx μ₀ μ₁ X γL γU ω to ℕ using hK with K hK_eq
    have hlhs : totalObservations μ₀ μ₁ X γL γU ω = ∑ k ∈ Finset.range (K + 1), Z k ω := by
      rw [totalObservations_def, ← hK_eq]
      rfl
    rw [hlhs, tsum_eq_sum (s := Finset.range (K + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hmem : ω ∈ A k := by
        simp only [A, mem_ofPred_eq, ← hK_eq]
        exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      exact (indicator_of_mem hmem _).symm
    · intro k hk
      have hnot : ω ∉ A k := by
        simp only [A, mem_ofPred_eq, ← hK_eq]
        intro hle
        exact Finset.mem_range.not.mp hk (Nat.lt_succ_iff.mpr (Nat.cast_le.mp hle))
      exact indicator_of_notMem hnot _
  have hS_meas : AEStronglyMeasurable (totalObservations μ₀ μ₁ X γL γU) P := by
    refine aestronglyMeasurable_stopped_prefix_sum (τ := fun ω ↦ firstTargetIdx μ₀ μ₁ X γL γU ω + 1)
      hA_meas (fun k ↦ (hZ_int k).aestronglyMeasurable) ?_ ?_ ?_
    · filter_upwards [hae_first] with ω hK
      lift firstTargetIdx μ₀ μ₁ X γL γU ω to ℕ using hK with K hK_eq
      change ((K : WithTop ℕ) + 1) ≠ ⊤
      exact WithTop.coe_ne_top
    · intro ω hK
      have hK' : firstTargetIdx μ₀ μ₁ X γL γU ω ≠ ⊤ := fun htop ↦ hK (by rw [htop]; rfl)
      have huntop : (firstTargetIdx μ₀ μ₁ X γL γU ω + 1).untopA =
          (firstTargetIdx μ₀ μ₁ X γL γU ω).untopA + 1 := by
        lift firstTargetIdx μ₀ μ₁ X γL γU ω to ℕ using hK' with K
        rfl
      rw [huntop]
      exact totalObservations_def μ₀ μ₁ X γL γU ω
    · intro ω K hK k
      have hK' : firstTargetIdx μ₀ μ₁ X γL γU ω ≠ ⊤ := fun htop ↦
        WithTop.top_ne_coe (by rwa [htop] at hK)
      lift firstTargetIdx μ₀ μ₁ X γL γU ω to ℕ using hK' with M hM
      have hKM : M + 1 = K := Nat.cast_inj.mp hK
      simp only [A, mem_ofPred_eq, ← hM, ← hKM]
      exact (Nat.cast_le (m := k) (n := M)).trans Nat.le_iff_lt_add_one
  exact integrable_and_integral_stopped_sum hA_meas hZ_int hindep_ind hsum_prob
    ⟨∫ ω, ‖Z 0 ω‖ ∂P, integral_nonneg fun _ ↦ norm_nonneg _, fun k ↦ (hidZ k).norm.integral_eq.le⟩
    hae_eq hS_meas

/-- `L¹(P)` integrability of `totalObservations` when `0 < p` and the single-stage stopping time
has finite `ℝ≥0∞`-expectation with identically distributed streams. -/
theorem integrable_totalObservations {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hident : ∀ k, IdentDistrib (fun ω n ↦ X k n ω) (fun ω n ↦ X 0 n ω) P P)
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hτ₀ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ (X 0) γL γU ω) ∂P ≠ ⊤) :
    Integrable (totalObservations μ₀ μ₁ X γL γU) P :=
  (totalObservations_stopped_setup hX hindep hident hp_pos hτ₀).1

/-- Real-valued multi-stream Wald identity `E[τ] = E[k_τ] * E[t̂]` for total observations across
mutually independent identically distributed streams (`main.tex` line 269). -/
theorem integral_totalObservations_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hident : ∀ k, IdentDistrib (fun ω n ↦ X k n ω) (fun ω n ↦ X 0 n ω) P P)
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hτ₀ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ (X 0) γL γU ω) ∂P ≠ ⊤) :
    ∫ ω, totalObservations μ₀ μ₁ X γL γU ω ∂P =
      (∫ ω, ((streamsVisited μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P) *
        ∫ ω, ((stageStoppingTime μ₀ μ₁ (X 0) γL γU ω).untopA : ℝ) ∂P := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦ ((stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA : ℝ)
  set p := P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)
  have hp_eq : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) = p :=
    stageTargetEvent_real_eq hident
  have hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P :=
    identDistrib_stageStoppingTime_untopA hident
  rw [(totalObservations_stopped_setup hX hindep hident hp_pos hτ₀).2]
  have hterm : (fun k : ℕ ↦
        P.real {ω | (k : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω} * ∫ ω, Z k ω ∂P) =
      fun k : ℕ ↦ (1 - p) ^ k * ∫ ω, Z 0 ω ∂P := by
    ext k
    rw [measureReal_le_firstTargetIdx hX hindep hp_eq k, (hidZ k).integral_eq]
  rw [hterm, tsum_mul_right,
    tsum_geometric_of_lt_one (sub_nonneg.mpr measureReal_le_one) (sub_lt_self 1 hp_pos),
    sub_sub_cancel, ← one_div, ← integral_streamsVisited_eq hX hindep hp_eq hp_pos]

private lemma indepFun_prodMk_of_indepFun_pair {α β γ : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hABC : A ⟂ᵢ[P] fun ω ↦ (B ω, C ω)) (hBC : B ⟂ᵢ[P] C) :
    (fun ω ↦ (A ω, B ω)) ⟂ᵢ[P] C := by
  rw [IndepFun_iff_Indep]
  let p1 : Set (Set Ω) :=
    {s | ∃ (SA : Set α) (SB : Set β),
      MeasurableSet SA ∧ MeasurableSet SB ∧ s = A ⁻¹' SA ∩ B ⁻¹' SB}
  let p2 : Set (Set Ω) := {t | ∃ SC : Set γ, MeasurableSet SC ∧ t = C ⁻¹' SC}
  have hp1 : IsPiSystem p1 := by
    rintro s₁ ⟨SA₁, SB₁, hSA₁, hSB₁, rfl⟩ s₂ ⟨SA₂, SB₂, hSA₂, hSB₂, rfl⟩ _
    refine ⟨SA₁ ∩ SA₂, SB₁ ∩ SB₂, hSA₁.inter hSA₂, hSB₁.inter hSB₂, ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_preimage]
    tauto
  have hp2 : IsPiSystem p2 := by
    rintro t₁ ⟨SC₁, hSC₁, rfl⟩ t₂ ⟨SC₂, hSC₂, rfl⟩ _
    exact ⟨SC₁ ∩ SC₂, hSC₁.inter hSC₂, rfl⟩
  have hgen1 : MeasurableSpace.comap (fun ω ↦ (A ω, B ω)) inferInstance =
      MeasurableSpace.generateFrom p1 := by
    apply le_antisymm
    · have hprod : (inferInstance : MeasurableSpace (α × β)) =
          MeasurableSpace.comap Prod.fst mα ⊔ MeasurableSpace.comap Prod.snd mβ := rfl
      rw [hprod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
        MeasurableSpace.comap_comp]
      refine sup_le ?_ ?_
      · rintro _ ⟨SA, hSA, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨SA, Set.univ, hSA, MeasurableSet.univ, (Set.inter_univ _).symm⟩
      · rintro _ ⟨SB, hSB, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, SB, MeasurableSet.univ, hSB, (Set.univ_inter _).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨SA, SB, hSA, hSB, rfl⟩
      exact ⟨SA ×ˢ SB, hSA.prod hSB, rfl⟩
  have hgen2 : MeasurableSpace.comap C mγ = MeasurableSpace.generateFrom p2 := by
    apply le_antisymm
    · rintro _ ⟨SC, hSC, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨SC, hSC, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨SC, hSC, rfl⟩
      exact ⟨SC, hSC, rfl⟩
  have hAB : A ⟂ᵢ[P] B := hABC.comp measurable_id measurable_fst
  refine IndepSets.indep (hA.prodMk hB).comap_le hC.comap_le hp1 hp2 hgen1 hgen2 ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨SA, SB, hSA, hSB, rfl⟩ ⟨SC, hSC, rfl⟩
  have hinter : (A ⁻¹' SA ∩ B ⁻¹' SB) ∩ C ⁻¹' SC =
      A ⁻¹' SA ∩ (fun ω ↦ (B ω, C ω)) ⁻¹' (SB ×ˢ SC) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  have hBC_pre : (fun ω ↦ (B ω, C ω)) ⁻¹' (SB ×ˢ SC) = B ⁻¹' SB ∩ C ⁻¹' SC := rfl
  rw [hinter, hABC.meas_inter ⟨SA, hSA, rfl⟩ ⟨SB ×ˢ SC, hSB.prod hSC, rfl⟩,
    hBC_pre, hBC.meas_inter ⟨SB, hSB, rfl⟩ ⟨SC, hSC, rfl⟩,
    hAB.meas_inter ⟨SA, hSA, rfl⟩ ⟨SB, hSB, rfl⟩, mul_assoc]

/-- Independence between the prefix of streams `(X 0, …, X k)` and the `k`-th switching cost
`switchCost k` whenever stages `((H j, X j), switchCost j)` are mutually independent across `j`
and `(H k, X k)` is independent of `switchCost k`. -/
theorem indepFun_prefixStreams_switchCost {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℕ → Ω → Bool} {X : ℕ → ℕ → Ω → 𝒳} {switchCost : ℕ → Ω → ℝ}
    (hH : ∀ j, Measurable (H j)) (hX : ∀ j n, Measurable (X j n))
    (hsc : ∀ j, Measurable (switchCost j))
    (hindep_stages : iIndepFun (fun j ω ↦ ((H j ω, fun n ↦ X j n ω), switchCost j ω)) P)
    (hindep_within : ∀ j, IndepFun (fun ω ↦ (H j ω, fun n ↦ X j n ω)) (switchCost j) P)
    (k : ℕ) :
    IndepFun (fun ω (j : Fin (k + 1)) n ↦ X j n ω) (switchCost k) P := by
  let U : ℕ → Ω → (ℕ → 𝒳) := fun j ω n ↦ X j n ω
  have hU : ∀ j, Measurable (U j) := fun j ↦ measurable_pi_iff.mpr (hX j)
  have hZ : ∀ j, Measurable (fun ω ↦ ((H j ω, U j ω), switchCost j ω)) :=
    fun j ↦ ((hH j).prodMk (hU j)).prodMk (hsc j)
  have hfin := hindep_stages.indepFun_finset (Finset.range k) {k}
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hZ
  let A : Ω → (Finset.range k → (ℕ → 𝒳)) := fun ω i ↦ U i ω
  have hA_meas : Measurable A := measurable_pi_iff.mpr fun i ↦ hU i
  have hA_BC : A ⟂ᵢ[P] fun ω ↦ (U k ω, switchCost k ω) := by
    have hcomp := hfin.comp
      (φ := fun f (i : Finset.range k) ↦ (f i).1.2)
      (ψ := fun g ↦ ((g ⟨k, Finset.mem_singleton_self k⟩).1.2,
        (g ⟨k, Finset.mem_singleton_self k⟩).2))
      (Measurable.of_eval fun i ↦
        measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i)))
      ((measurable_snd.comp (measurable_fst.comp (measurable_pi_apply _))).prodMk
        (measurable_snd.comp (measurable_pi_apply _)))
    exact hcomp
  have hBC : U k ⟂ᵢ[P] switchCost k := (hindep_within k).comp measurable_snd measurable_id
  have hAB_C := indepFun_prodMk_of_indepFun_pair hA_meas (hU k) (hsc k) hA_BC hBC
  let glue : ((Finset.range k → (ℕ → 𝒳)) × (ℕ → 𝒳)) → (Fin (k + 1) → (ℕ → 𝒳)) :=
    fun p j ↦ if hj : (j : ℕ) < k then p.1 ⟨j, Finset.mem_range.mpr hj⟩ else p.2
  have hglue_meas : Measurable glue := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : (j : ℕ) < k
    · simp only [glue, hj, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [glue, hj, ↓reduceDIte]
      exact measurable_snd
  have hglue_eq : (glue ∘ fun ω ↦ (A ω, U k ω)) = fun ω (j : Fin (k + 1)) n ↦ X j n ω := by
    ext ω j n
    simp only [Function.comp_apply, glue, A, U]
    split_ifs with hj
    · rfl
    · have hjk : (j : ℕ) = k := by omega
      rw [hjk]
  rw [← hglue_eq]
  exact hAB_C.comp hglue_meas measurable_id

private lemma indepFun_indicator_le_succ_switchCost {P : Measure Ω}
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {switchCost : ℕ → Ω → ℝ} {γL γU : ℝ}
    (hindep_sc : ∀ k, IndepFun (fun ω (j : Fin (k + 1)) n ↦ X j n ω) (switchCost k) P)
    (k : ℕ) :
    {ω : Ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω}.indicator
      (1 : Ω → ℝ) ⟂ᵢ[P] switchCost k := by
  let B : Set (Fin (k + 1) → (ℕ → 𝒳)) :=
    ⋂ j : Fin (k + 1),
      (fun f : Fin (k + 1) → (ℕ → 𝒳) ↦ f j) ⁻¹'
        (stageTargetEvent μ₀ μ₁ (fun m (s : ℕ → 𝒳) ↦ s m) γL γU)ᶜ
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iInter fun j ↦ (measurable_pi_apply j)
      (measurableSet_stageTargetEvent μ₀ μ₁ (fun n ↦ measurable_pi_apply n) γL γU).compl
  have hpre : (fun ω (j : Fin (k + 1)) n ↦ X j n ω) ⁻¹' B =
      {ω : Ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω} := by
    ext ω
    simp only [B, mem_preimage, mem_iInter, mem_ofPred_eq, le_firstTargetIdx_iff]
    constructor
    · intro h j hj
      have h' := h ⟨j, hj⟩
      rwa [← preimage_stageTargetEvent_coordStream (Y := X j)]
    · intro h j
      have h' := h j.1 j.2
      rwa [← preimage_stageTargetEvent_coordStream (Y := X j.1)] at h'
  have hind_comp :
      (B.indicator (1 : (Fin (k + 1) → (ℕ → 𝒳)) → ℝ) ∘
        fun ω (j : Fin (k + 1)) n ↦ X j n ω) =
      {ω : Ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω}.indicator
        (1 : Ω → ℝ) := by
    ext ω
    simp only [Function.comp_apply]
    have heq := indicator_comp_right (fun ω (j : Fin (k + 1)) n ↦ X j n ω)
      (g := (1 : (Fin (k + 1) → (ℕ → 𝒳)) → ℝ)) (s := B) (x := ω)
    rw [hpre] at heq
    exact heq.symm
  rw [← hind_comp]
  exact (hindep_sc k).comp (measurable_const.indicator hB_meas) measurable_id

private lemma indepFun_indicator_nomPrefix_switchCost {P : Measure Ω}
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {switchCost : ℕ → Ω → ℝ} {γL γU : ℝ}
    (hindep_sc : ∀ k, IndepFun (fun ω (j : Fin (k + 1)) n ↦ X j n ω) (switchCost k) P)
    (k : ℕ) :
    (⋂ j ∈ Finset.range (k + 1), stageNominalEvent μ₀ μ₁ (X j) γL γU).indicator
      (1 : Ω → ℝ) ⟂ᵢ[P] switchCost k := by
  let B : Set (Fin (k + 1) → (ℕ → 𝒳)) :=
    ⋂ j : Fin (k + 1),
      (fun f : Fin (k + 1) → (ℕ → 𝒳) ↦ f j) ⁻¹'
        stageNominalEvent μ₀ μ₁ (fun m (s : ℕ → 𝒳) ↦ s m) γL γU
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iInter fun j ↦ (measurable_pi_apply j)
      (measurableSet_stageNominalEvent μ₀ μ₁ (fun n ↦ measurable_pi_apply n) γL γU)
  have hpre : (fun ω (j : Fin (k + 1)) n ↦ X j n ω) ⁻¹' B =
      ⋂ j ∈ Finset.range (k + 1), stageNominalEvent μ₀ μ₁ (X j) γL γU := by
    ext ω
    simp only [B, mem_preimage, mem_iInter, Finset.mem_range]
    constructor
    · intro h j hj
      have h' := h ⟨j, hj⟩
      rwa [← preimage_stageNominalEvent_coordStream (Y := X j)]
    · intro h j
      have h' := h j.1 j.2
      rwa [← preimage_stageNominalEvent_coordStream (Y := X j.1)] at h'
  have hind_comp :
      (B.indicator (1 : (Fin (k + 1) → (ℕ → 𝒳)) → ℝ) ∘
        fun ω (j : Fin (k + 1)) n ↦ X j n ω) =
      (⋂ j ∈ Finset.range (k + 1), stageNominalEvent μ₀ μ₁ (X j) γL γU).indicator
        (1 : Ω → ℝ) := by
    ext ω
    simp only [Function.comp_apply]
    have heq := indicator_comp_right (fun ω (j : Fin (k + 1)) n ↦ X j n ω)
      (g := (1 : (Fin (k + 1) → (ℕ → 𝒳)) → ℝ)) (s := B) (x := ω)
    rw [hpre] at heq
    exact heq.symm
  rw [← hind_comp]
  exact (hindep_sc k).comp (measurable_const.indicator hB_meas) measurable_id

private lemma totalSwitchingCost_stopped_setup {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {switchCost : ℕ → Ω → ℝ} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hLU : γL ≤ γU)
    (hfin : ∀ k, ∀ᵐ ω ∂P, stageStoppingTime μ₀ μ₁ (X k) γL γU ω ≠ ⊤)
    (hident_sc : ∀ k, IdentDistrib (switchCost k) (switchCost 0) P P)
    (hsc0 : Integrable (switchCost 0) P)
    (hindep_sc : ∀ k, IndepFun (fun ω (j : Fin (k + 1)) n ↦ X j n ω) (switchCost k) P) :
    let A : ℕ → Set Ω :=
      fun k ↦ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω}
    Integrable (totalSwitchingCost μ₀ μ₁ X switchCost γL γU) P ∧
      ∫ ω, totalSwitchingCost μ₀ μ₁ X switchCost γL γU ω ∂P =
        ∑' k : ℕ, P.real (A k) * ∫ ω, switchCost k ω ∂P := by
  intro A
  let B : ℕ → Set Ω :=
    fun k ↦ ⋂ j ∈ Finset.range (k + 1), stageNominalEvent μ₀ μ₁ (X j) γL γU
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurable_firstTargetIdx hX γL γU) measurableSet_Ici
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_stageNominalEvent μ₀ μ₁ (hX j) γL γU
  have hBA_ae : ∀ k, (B k : Set Ω) =ᵐ[P] A k := by
    intro k
    filter_upwards [ae_all_iff.mpr hfin] with ω hω
    refine ⟨fun hB ↦ ?_, fun hA ↦ ?_⟩
    · simp only [B, mem_iInter, Finset.mem_range] at hB
      simp only [A, mem_ofPred_eq, le_firstTargetIdx_iff]
      intro j hj
      exact Set.disjoint_left.mp (disjoint_stageTargetEvent_stageNominalEvent hLU).symm (hB j hj)
    · simp only [A, mem_ofPred_eq, le_firstTargetIdx_iff] at hA
      simp only [B, mem_iInter, Finset.mem_range]
      intro j hj
      have hu : ω ∈ stageTargetEvent μ₀ μ₁ (X j) γL γU ∪
          stageNominalEvent μ₀ μ₁ (X j) γL γU := by
        rw [stageTargetEvent_union_stageNominalEvent]
        exact hω j
      exact hu.elim (fun htar ↦ absurd htar (hA j hj)) id
  have hBA_prob : ∀ k, P.real (B k) = P.real (A k) := fun k ↦ measureReal_congr (hBA_ae k)
  have hsum_prob : Summable fun k ↦ P.real (B k) := by
    simp_rw [hBA_prob, A, measureReal_le_firstTargetIdx hX hindep hp]
    exact (summable_geometric_of_lt_one (sub_nonneg.mpr measureReal_le_one)
      (sub_lt_self 1 hp_pos)).comp_injective Nat.succ_injective
  have hae_first := ae_ne_top_firstTargetIdx hX hindep hp hp_pos
  have hae_eq : totalSwitchingCost μ₀ μ₁ X switchCost γL γU =ᵐ[P]
      fun ω ↦ ∑' k : ℕ, (B k).indicator (switchCost k) ω := by
    filter_upwards [hae_first, ae_all_iff.mpr hfin] with ω hK hω_fin
    lift firstTargetIdx μ₀ μ₁ X γL γU ω to ℕ using hK with K hK_eq
    have hlhs : totalSwitchingCost μ₀ μ₁ X switchCost γL γU ω =
        ∑ k ∈ Finset.range K, switchCost k ω := by
      rw [totalSwitchingCost_def, ← hK_eq]
      rfl
    have hK_iff : ∀ k, ω ∈ B k ↔ k < K := by
      intro k
      have hA_iff : ω ∈ A k ↔ k < K := by
        simp only [A, mem_ofPred_eq, ← hK_eq]
        change ((k + 1 : ℕ) : WithTop ℕ) ≤ (K : WithTop ℕ) ↔ k < K
        rw [Nat.cast_le]
        exact Nat.lt_iff_add_one_le.symm
      rw [← hA_iff]
      constructor
      · intro hB
        simp only [B, mem_iInter, Finset.mem_range] at hB
        simp only [A, mem_ofPred_eq, le_firstTargetIdx_iff]
        intro j hj
        exact Set.disjoint_left.mp (disjoint_stageTargetEvent_stageNominalEvent hLU).symm (hB j hj)
      · intro hA
        simp only [A, mem_ofPred_eq, le_firstTargetIdx_iff] at hA
        simp only [B, mem_iInter, Finset.mem_range]
        intro j hj
        have hu : ω ∈ stageTargetEvent μ₀ μ₁ (X j) γL γU ∪
            stageNominalEvent μ₀ μ₁ (X j) γL γU := by
          rw [stageTargetEvent_union_stageNominalEvent]
          exact hω_fin j
        exact hu.elim (fun htar ↦ absurd htar (hA j hj)) id
    rw [hlhs, tsum_eq_sum (s := Finset.range K)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact (indicator_of_mem ((hK_iff k).mpr (Finset.mem_range.mp hk)) _).symm
    · intro k hk
      exact indicator_of_notMem (mt (hK_iff k).mp (Finset.mem_range.not.mp hk)) _
  have hsc_int : ∀ k, Integrable (switchCost k) P :=
    fun k ↦ (hident_sc k).symm.integrable_snd hsc0
  have hS_meas : AEStronglyMeasurable (totalSwitchingCost μ₀ μ₁ X switchCost γL γU) P := by
    refine aestronglyMeasurable_stopped_prefix_sum (τ := firstTargetIdx μ₀ μ₁ X γL γU)
      hA_meas (fun k ↦ (hsc_int k).aestronglyMeasurable) hae_first
      (fun ω _ ↦ totalSwitchingCost_def μ₀ μ₁ X switchCost γL γU ω) ?_
    intro ω K hK k
    simp only [A, mem_ofPred_eq, hK, Nat.cast_le]
    exact Nat.lt_iff_add_one_le.symm
  have hres := integrable_and_integral_stopped_sum hB_meas hsc_int
    (indepFun_indicator_nomPrefix_switchCost hindep_sc) hsum_prob
    ⟨∫ ω, ‖switchCost 0 ω‖ ∂P, integral_nonneg fun _ ↦ norm_nonneg _,
      fun k ↦ (hident_sc k).norm.integral_eq.le⟩
    hae_eq hS_meas
  simpa only [hBA_prob] using hres

/-- `L¹(P)` integrability of `totalSwitchingCost` when `0 < p`, `γL ≤ γU`, every stage stopping
time terminates almost surely, switching costs have identically distributed `L¹` law across
switches, and each `switchCost k` is independent of the prefix `(X 0, …, X k)`. -/
theorem integrable_totalSwitchingCost {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {switchCost : ℕ → Ω → ℝ} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hLU : γL ≤ γU)
    (hfin : ∀ k, ∀ᵐ ω ∂P, stageStoppingTime μ₀ μ₁ (X k) γL γU ω ≠ ⊤)
    (hident_sc : ∀ k, IdentDistrib (switchCost k) (switchCost 0) P P)
    (hsc0 : Integrable (switchCost 0) P)
    (hindep_sc : ∀ k, IndepFun (fun ω (j : Fin (k + 1)) n ↦ X j n ω) (switchCost k) P) :
    Integrable (totalSwitchingCost μ₀ μ₁ X switchCost γL γU) P :=
  (totalSwitchingCost_stopped_setup hX hindep hp hp_pos hLU hfin hident_sc hsc0 hindep_sc).1

/-- Multi-stream Wald identity for total switching cost `E[s] = E[k_τ - 1] * E[λ₀]`
(`main.tex` line 270). -/
theorem integral_totalSwitchingCost_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {switchCost : ℕ → Ω → ℝ} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hLU : γL ≤ γU)
    (hfin : ∀ k, ∀ᵐ ω ∂P, stageStoppingTime μ₀ μ₁ (X k) γL γU ω ≠ ⊤)
    (hident_sc : ∀ k, IdentDistrib (switchCost k) (switchCost 0) P P)
    (hsc0 : Integrable (switchCost 0) P)
    (hindep_sc : ∀ k, IndepFun (fun ω (j : Fin (k + 1)) n ↦ X j n ω) (switchCost k) P) :
    ∫ ω, totalSwitchingCost μ₀ μ₁ X switchCost γL γU ω ∂P =
      (∫ ω, ((firstTargetIdx μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P) * ∫ ω, switchCost 0 ω ∂P := by
  set p := P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)
  have hp_le : p ≤ 1 := measureReal_le_one
  rw [(totalSwitchingCost_stopped_setup hX hindep hp hp_pos hLU hfin hident_sc hsc0 hindep_sc).2]
  have hterm : (fun k ↦ P.real {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω} *
        ∫ ω, switchCost k ω ∂P) =
      fun k ↦ (1 - p) * (1 - p) ^ k * ∫ ω, switchCost 0 ω ∂P := by
    ext k
    rw [measureReal_le_firstTargetIdx hX hindep hp (k + 1), (hident_sc k).integral_eq,
      pow_succ']
  simp_rw [hterm, mul_assoc, tsum_mul_left, tsum_mul_right,
    tsum_geometric_of_lt_one (sub_nonneg.mpr hp_le) (sub_lt_self 1 hp_pos),
    sub_sub_cancel]
  rw [integral_firstTargetIdx_eq hX hindep hp hp_pos, div_eq_mul_inv, mul_assoc]

/-- Combined Problem 1 objective formula `E[τ] + E[s] = E[k_τ] * E[t̂] + E[k_τ - 1] * E[λ₀]`
(`eqn:optprob`, `main.tex` line 228). -/
theorem integral_totalObservations_add_totalSwitchingCost_eq
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {switchCost : ℕ → Ω → ℝ} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hident : ∀ k, IdentDistrib (fun ω n ↦ X k n ω) (fun ω n ↦ X 0 n ω) P P)
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hLU : γL ≤ γU)
    (hτ₀ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ (X 0) γL γU ω) ∂P ≠ ⊤)
    (hident_sc : ∀ k, IdentDistrib (switchCost k) (switchCost 0) P P)
    (hsc0 : Integrable (switchCost 0) P)
    (hindep_sc : ∀ k, IndepFun (fun ω (j : Fin (k + 1)) n ↦ X j n ω) (switchCost k) P) :
    ∫ ω, (totalObservations μ₀ μ₁ X γL γU ω +
        totalSwitchingCost μ₀ μ₁ X switchCost γL γU ω) ∂P =
      (∫ ω, ((streamsVisited μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P) *
          ∫ ω, ((stageStoppingTime μ₀ μ₁ (X 0) γL γU ω).untopA : ℝ) ∂P +
        (∫ ω, ((firstTargetIdx μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P) * ∫ ω, switchCost 0 ω ∂P := by
  have hp := stageTargetEvent_real_eq (μ₀ := μ₀) (μ₁ := μ₁) (γL := γL) (γU := γU) hident
  have hfin := ae_ne_top_stageStoppingTime_of_identDistrib hX hident hτ₀
  have hint_obs := integrable_totalObservations hX hindep hident hp_pos hτ₀
  have hint_sc := integrable_totalSwitchingCost hX hindep hp hp_pos hLU hfin
    hident_sc hsc0 hindep_sc
  rw [integral_add hint_obs hint_sc,
    integral_totalObservations_eq hX hindep hident hp_pos hτ₀,
    integral_totalSwitchingCost_eq hX hindep hp hp_pos hLU hfin hident_sc hsc0 hindep_sc]

end MultiStreamWald

/-! ### Exact multi-stream false-alarm probability and Problem 1 constraint feasibility -/

section FalseAlarm

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- Exact multi-stream false-alarm probability
`P(H^{k_τ} = H₀) = (1 - π) α / ((1 - π) α + π (1 - β))` (`main.tex` line 317) when streams
`(H k, X k)` are mutually independent with marginal law `streamMixtureMeasure μ₀ μ₁ π`,
assuming `γL ≤ γU`, almost-sure stage termination, and positive stage target probability. -/
theorem measureReal_falseAlarmEvent {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {H : ℕ → Ω → Bool} {X : ℕ → ℕ → Ω → 𝒳} {π γL γU : ℝ}
    (hH : ∀ k, Measurable (H k)) (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω ↦ (H k ω, fun n ↦ X k n ω)) P)
    (hmap : ∀ k, P.map (fun ω ↦ (H k ω, fun n ↦ X k n ω)) = streamMixtureMeasure μ₀ μ₁ π)
    (hπ : π ∈ Set.Icc 0 1) (hLU : γL ≤ γU)
    (hstop₀ : ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ ↦ μ₀),
      stageStoppingTime μ₀ μ₁ (fun n (s' : ℕ → 𝒳) ↦ s' n) γL γU s ≠ ⊤)
    (hpos : 0 < (1 - π) * stageFPR (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₀ μ₁
          (fun n (s : ℕ → 𝒳) ↦ s n) γL γU +
        π * (1 - stageFNR (Measure.infinitePi fun _ : ℕ ↦ μ₁) μ₀ μ₁
          (fun n (s : ℕ → 𝒳) ↦ s n) γL γU)) :
    P.real (falseAlarmEvent μ₀ μ₁ H X γL γU) =
      falseAlarmFromRates π
        (stageFPR (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU)
        (stageFNR (Measure.infinitePi fun _ : ℕ ↦ μ₁) μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU) := by
  let P₀ : Measure (ℕ → 𝒳) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let P₁ : Measure (ℕ → 𝒳) := Measure.infinitePi fun _ : ℕ ↦ μ₁
  let α := stageFPR P₀ μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU
  let β := stageFNR P₁ μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU
  let q := (1 - π) * (1 - α) + π * β
  let Tcoord : Set (ℕ → 𝒳) := stageTargetEvent μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU
  let Ncoord : Set (ℕ → 𝒳) := stageNominalEvent μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU
  let A_fa : ℕ → Set Ω := fun k ↦
    (⋂ j ∈ Finset.range k, stageNominalEvent μ₀ μ₁ (X j) γL γU) ∩
      (stageTargetEvent μ₀ μ₁ (X k) γL γU ∩ {ω | H k ω = false})
  have hZ : ∀ k, Measurable (fun ω ↦ (H k ω, fun n ↦ X k n ω)) :=
    fun k ↦ (hH k).prodMk (measurable_pi_iff.mpr (hX k))
  have hT_meas : MeasurableSet Tcoord :=
    measurableSet_stageTargetEvent μ₀ μ₁ (fun n ↦ measurable_pi_apply n) γL γU
  have hN_meas : MeasurableSet Ncoord :=
    measurableSet_stageNominalEvent μ₀ μ₁ (fun n ↦ measurable_pi_apply n) γL γU
  have hA_eq : falseAlarmEvent μ₀ μ₁ H X γL γU = ⋃ k : ℕ, A_fa k := by
    ext ω
    simp only [mem_falseAlarmEvent_iff, mem_iUnion, A_fa, mem_inter_iff, mem_iInter,
      Finset.mem_range, mem_ofPred_eq]
  have hA_disj : Pairwise (Function.onFun Disjoint A_fa) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hN : ω ∈ stageNominalEvent μ₀ μ₁ (X k₁) γL γU :=
        (mem_iInter₂.mp h₂.1) k₁ (Finset.mem_range.mpr hlt)
      exact Set.disjoint_left.mp (disjoint_stageTargetEvent_stageNominalEvent hLU) h₁.2.1 hN
    · have hN : ω ∈ stageNominalEvent μ₀ μ₁ (X k₂) γL γU :=
        (mem_iInter₂.mp h₁.1) k₂ (Finset.mem_range.mpr hgt)
      exact Set.disjoint_left.mp (disjoint_stageTargetEvent_stageNominalEvent hLU) h₂.2.1 hN
  have hA_meas : ∀ k, MeasurableSet (A_fa k) := fun k ↦
    (Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_stageNominalEvent μ₀ μ₁ (hX j) γL γU).inter
      ((measurableSet_stageTargetEvent μ₀ μ₁ (hX k) γL γU).inter
        ((hH k) (measurableSet_singleton false)))
  have hnom_prob : ∀ j, P.real (stageNominalEvent μ₀ μ₁ (X j) γL γU) = q := by
    intro j
    have hE : MeasurableSet ({p : Bool × (ℕ → 𝒳) | p.2 ∈ Ncoord}) := measurable_snd hN_meas
    have hpre : (fun ω ↦ (H j ω, fun n ↦ X j n ω)) ⁻¹'
        {p : Bool × (ℕ → 𝒳) | p.2 ∈ Ncoord} = stageNominalEvent μ₀ μ₁ (X j) γL γU := by
      rw [← preimage_stageNominalEvent_coordStream (Y := X j)]
      rfl
    have hval : (streamMixtureMeasure μ₀ μ₁ π).real {p : Bool × (ℕ → 𝒳) | p.2 ∈ Ncoord} =
        P.real (stageNominalEvent μ₀ μ₁ (X j) γL γU) := by
      rw [← hmap j, map_measureReal_apply (hZ j) hE, hpre]
    rw [← hval, measureReal_streamMixtureMeasure_snd_mem μ₀ μ₁ hπ]
    dsimp only [Ncoord]
    rw [← one_sub_stageFPR_eq (fun n ↦ measurable_pi_apply n) hLU hstop₀, priorExpectation_def]
    simp only [q, α, β, P₀, P₁, stageFNR_def]
    ring
  have htar_prob : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU ∩ {ω | H k ω = false}) =
      (1 - π) * α := by
    intro k
    have hE : MeasurableSet ({p : Bool × (ℕ → 𝒳) | p.2 ∈ Tcoord ∧ p.1 = false}) :=
      (measurable_snd hT_meas).inter (measurable_fst (measurableSet_singleton false))
    have hpre : (fun ω ↦ (H k ω, fun n ↦ X k n ω)) ⁻¹'
        {p : Bool × (ℕ → 𝒳) | p.2 ∈ Tcoord ∧ p.1 = false} =
        stageTargetEvent μ₀ μ₁ (X k) γL γU ∩ {ω | H k ω = false} := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff]
      rw [← preimage_stageTargetEvent_coordStream (Y := X k)]
      rfl
    have hval : (streamMixtureMeasure μ₀ μ₁ π).real
        {p : Bool × (ℕ → 𝒳) | p.2 ∈ Tcoord ∧ p.1 = false} =
        P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU ∩ {ω | H k ω = false}) := by
      rw [← hmap k, map_measureReal_apply (hZ k) hE, hpre]
    rw [← hval, measureReal_streamMixtureMeasure_snd_mem_and_fst_eq_false μ₀ μ₁ hπ.2 Tcoord]
    simp only [α, P₀, Tcoord, stageFPR_def]
  have hA_prob : ∀ k, P.real (A_fa k) = q ^ k * ((1 - π) * α) := by
    intro k
    let S : ℕ → Set Ω := fun j ↦
      if j = k then stageTargetEvent μ₀ μ₁ (X k) γL γU ∩ {ω | H k ω = false}
      else stageNominalEvent μ₀ μ₁ (X j) γL γU
    have hS_eq : A_fa k = ⋂ j ∈ Finset.range (k + 1), S j := by
      ext ω
      simp only [A_fa, mem_inter_iff, mem_iInter, Finset.mem_range, S]
      constructor
      · rintro ⟨hprev, htar, hH0⟩ j hj
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          exact ⟨htar, hH0⟩
        · have hjlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
          rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
          exact hprev j hjlt
      · intro hall
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · have h := hall j (Nat.lt_succ_of_lt hj)
          rwa [ite_eq_right_iff.mpr fun hne ↦ (hj.ne hne).elim] at h
        · have h := hall k (Nat.lt_succ_self k)
          rwa [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at h
    have hS_meas : ∀ j ∈ Finset.range (k + 1),
        MeasurableSet[MeasurableSpace.comap (fun ω ↦ (H j ω, fun n ↦ X j n ω)) inferInstance]
          (S j) := by
      intro j _
      by_cases hjk : j = k
      · subst hjk
        refine ⟨{p : Bool × (ℕ → 𝒳) | p.2 ∈ Tcoord ∧ p.1 = false},
          (measurable_snd hT_meas).inter (measurable_fst (measurableSet_singleton false)), ?_⟩
        ext ω
        simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, S, ↓reduceIte]
        rw [← preimage_stageTargetEvent_coordStream (Y := X j)]
        rfl
      · refine ⟨{p : Bool × (ℕ → 𝒳) | p.2 ∈ Ncoord}, measurable_snd hN_meas, ?_⟩
        simp only [S, hjk, ↓reduceIte]
        rw [← preimage_stageNominalEvent_coordStream (Y := X j)]
        rfl
    have hprod_meas := hindep.meas_biInter (S := Finset.range (k + 1)) hS_meas
    rw [← hS_eq] at hprod_meas
    have hreal : P.real (A_fa k) = ∏ j ∈ Finset.range (k + 1), P.real (S j) := by
      rw [Measure.real, hprod_meas, ENNReal.toReal_prod]
      rfl
    rw [hreal, Finset.prod_range_succ]
    have hk_eq : P.real (S k) = (1 - π) * α := by
      simp [S, htar_prob k]
    have hprev_eq : ∀ j ∈ Finset.range k, P.real (S j) = q := by
      intro j hj
      simp [S, (Finset.mem_range.mp hj).ne, hnom_prob j]
    rw [hk_eq, Finset.prod_congr rfl hprev_eq, Finset.prod_const, Finset.card_range]
  have hq_nn : 0 ≤ q := by
    have h1 : 0 ≤ 1 - α := by
      dsimp only [α]
      rw [stageFPR_def]
      exact sub_nonneg.mpr measureReal_le_one
    have h2 : 0 ≤ β := by
      dsimp only [β]
      rw [stageFNR_def]
      exact measureReal_nonneg
    nlinarith [hπ.1, hπ.2]
  have hq_lt : q < 1 := by
    have hsum : q + ((1 - π) * α + π * (1 - β)) = 1 := by ring
    linarith
  have hα_pos_or_le : 1 - q = (1 - π) * α + π * (1 - β) := by ring
  rw [hA_eq, Measure.real, measure_iUnion hA_disj hA_meas,
    ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top P (A_fa k)]
  simp_rw [← measureReal_def, hA_prob, tsum_mul_right, tsum_geometric_of_lt_one hq_nn hq_lt,
    hα_pos_or_le, falseAlarmFromRates_def]
  ring

/-- Upper bound `falseAlarmFromRates π α β ≤ (1 - π) / (1 + π * (δU - 1))` whenever
`δU * α ≤ 1 - β` (`main.tex` line 317). -/
theorem falseAlarmFromRates_le_of_mul_le {π α β δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hδU : 0 ≤ δU) (hmul : δU * α ≤ 1 - β) (hden : 0 < (1 - π) * α + π * (1 - β)) :
    falseAlarmFromRates π α β ≤ (1 - π) / (1 + π * (δU - 1)) := by
  rw [falseAlarmFromRates_def]
  have hq : 0 < 1 + π * (δU - 1) := by nlinarith [hπ.1, hπ.2]
  rw [div_le_div_iff₀ hden hq]
  have h1 : π * (δU * α) ≤ π * (1 - β) := mul_le_mul_of_nonneg_left hmul hπ.1.le
  nlinarith [hπ.1, hπ.2, h1]

/-- Exponential SPRT upper bound on `falseAlarmFromRates`: if `exp γU * α ≤ 1 - β`, then
`falseAlarmFromRates π α β ≤ (1 - π) / (1 + π * (exp γU - 1))`. -/
theorem falseAlarmFromRates_le_of_exp_mul_le {π α β γU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hmul : Real.exp γU * α ≤ 1 - β) (hden : 0 < (1 - π) * α + π * (1 - β)) :
    falseAlarmFromRates π α β ≤ (1 - π) / (1 + π * (Real.exp γU - 1)) :=
  falseAlarmFromRates_le_of_mul_le hπ (Real.exp_pos γU).le hmul hden

/-- Problem 1 error-rate feasibility from `deltaUStar π ε ≤ δU` and `δU * α ≤ 1 - β`:
`falseAlarmFromRates π α β ≤ ε` (`main.tex` line 317). -/
theorem falseAlarmFromRates_le_eps_of_deltaUStar_le {π ε α β δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hδU : deltaUStar π ε ≤ δU) (hmul : δU * α ≤ 1 - β)
    (hden : 0 < (1 - π) * α + π * (1 - β)) :
    falseAlarmFromRates π α β ≤ ε := by
  have hδU_pos : 0 < deltaUStar π ε := by
    rw [deltaUStar_def]
    exact mul_pos (div_pos (sub_pos.mpr hπ.2) hπ.1) (div_pos (sub_pos.mpr hε.2) hε.1)
  have h1 := falseAlarmFromRates_le_of_mul_le hπ (hδU_pos.le.trans hδU) hmul hden
  have h2 : (1 - π) / (1 + π * (δU - 1)) ≤ ε := by
    have hδU' : ((1 - π) / π) * ((1 - ε) / ε) ≤ δU := by
      simpa only [deltaUStar_def] using hδU
    have hprod : (1 - π) * (1 - ε) ≤ δU * (π * ε) := by
      have := mul_le_mul_of_nonneg_right hδU' (mul_pos hπ.1 hε.1).le
      calc (1 - π) * (1 - ε) = ((1 - π) / π * ((1 - ε) / ε)) * (π * ε) := by
              field_simp [hπ.1.ne', hε.1.ne']
        _ ≤ δU * (π * ε) := this
    have hq : 0 < 1 + π * (δU - 1) := by nlinarith [hπ.1, hπ.2, hδU_pos.le.trans hδU]
    rw [div_le_iff₀ hq]
    nlinarith
  exact h1.trans h2

/-- End-to-end Problem 1 false-alarm feasibility (`eqn:constraint`, `main.tex` lines 229, 317):
for mutually independent streams with marginal law `streamMixtureMeasure μ₀ μ₁ π`, if `μ₀ ≪ μ₁`,
`γL ≤ γU`, and `deltaUStar π ε ≤ exp γU` (equivalently `gammaUStar π ε ≤ γU`), then
`P(falseAlarmEvent μ₀ μ₁ H X γL γU) ≤ ε`. -/
theorem measureReal_falseAlarmEvent_le_eps {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h01 : μ₀ ≪ μ₁) {H : ℕ → Ω → Bool} {X : ℕ → ℕ → Ω → 𝒳} {π ε γL γU : ℝ}
    (hH : ∀ k, Measurable (H k)) (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω ↦ (H k ω, fun n ↦ X k n ω)) P)
    (hmap : ∀ k, P.map (fun ω ↦ (H k ω, fun n ↦ X k n ω)) = streamMixtureMeasure μ₀ μ₁ π)
    (hπ : π ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hLU : γL ≤ γU)
    (hδU : deltaUStar π ε ≤ Real.exp γU)
    (hstop₀ : ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ ↦ μ₀),
      stageStoppingTime μ₀ μ₁ (fun n (s' : ℕ → 𝒳) ↦ s' n) γL γU s ≠ ⊤)
    (hpos : 0 < (1 - π) * stageFPR (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₀ μ₁
          (fun n (s : ℕ → 𝒳) ↦ s n) γL γU +
        π * (1 - stageFNR (Measure.infinitePi fun _ : ℕ ↦ μ₁) μ₀ μ₁
          (fun n (s : ℕ → 𝒳) ↦ s n) γL γU)) :
    P.real (falseAlarmEvent μ₀ μ₁ H X γL γU) ≤ ε := by
  let P₀ : Measure (ℕ → 𝒳) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let P₁ : Measure (ℕ → 𝒳) := Measure.infinitePi fun _ : ℕ ↦ μ₁
  let coordX : ℕ → (ℕ → 𝒳) → 𝒳 := fun n s ↦ s n
  have hcoordX : ∀ n, Measurable (coordX n) := fun n ↦ measurable_pi_apply n
  have hmap₀ : ∀ n, P₀.map (coordX n) = μ₀ := fun n ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) n
  have hmap₁ : ∀ n, P₁.map (coordX n) = μ₁ := fun n ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) n
  have hindep₀ : iIndepFun coordX P₀ :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ fun x : 𝒳 ↦ x) fun _ ↦ measurable_id
  have hindep₁ : iIndepFun coordX P₁ :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ fun x : 𝒳 ↦ x) fun _ ↦ measurable_id
  have hsprt := exp_mul_stageFPR_le_one_sub_stageFNR h01 hcoordX hindep₀ hmap₀ hindep₁ hmap₁ hLU
  rw [measureReal_falseAlarmEvent hH hX hindep hmap ⟨hπ.1.le, hπ.2.le⟩ hLU hstop₀ hpos]
  exact falseAlarmFromRates_le_eps_of_deltaUStar_le hπ hε hδU hsprt hpos

end FalseAlarm

/-! ### Execution equivalence for Algorithm 1 (`algStep`) -/

section AlgorithmExecution

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

private lemma algStep_iterate_within_stage (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) (k t0 : ℕ) :
    ∀ n : ℕ, (n : WithTop ℕ) ≤ stageStoppingTime μ₀ μ₁ (X k) γL γU ω →
      (algStep μ₀ μ₁ X γL γU ω)^[n]
        { streamIdx := k, stageObs := 0, totalObs := t0, stat := 0 } =
      { streamIdx := k, stageObs := n, totalObs := t0 + n,
        stat := stageStatistic μ₀ μ₁ (X k) n ω } := by
  intro n hn
  induction n with
  | zero => simp [stageStatistic_zero]
  | succ m ih =>
    have hm_lt : (m : WithTop ℕ) < stageStoppingTime μ₀ μ₁ (X k) γL γU ω :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hn
    have hmem := mem_Ico_of_lt_stageStoppingTime hm_lt
    rw [Function.iterate_succ_apply', ih hm_lt.le, algStep_of_mem_Ico hmem.1 hmem.2,
      stageStatistic_succ]
    rfl

/-- Executing `t̂_k = (stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA` iterations of `algStep`
from the start of stage `k` with cumulative observation count `t0` reaches the stage terminal
state `{ streamIdx := k, stageObs := t̂_k, totalObs := t0 + t̂_k, stat := Λ^k_{t̂_k} }`. -/
theorem algStep_iterate_stage (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) (k t0 : ℕ)
    (hfin : stageStoppingTime μ₀ μ₁ (X k) γL γU ω ≠ ⊤) :
    (algStep μ₀ μ₁ X γL γU ω)^[(stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA]
      { streamIdx := k, stageObs := 0, totalObs := t0, stat := 0 } =
      { streamIdx := k,
        stageObs := (stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA,
        totalObs := t0 + (stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA,
        stat := stoppedValue (stageStatistic μ₀ μ₁ (X k))
          (stageStoppingTime μ₀ μ₁ (X k) γL γU) ω } := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hle : (n : WithTop ℕ) ≤ stageStoppingTime μ₀ μ₁ (X k) γL γU ω := le_of_eq hn
  have hres := algStep_iterate_within_stage μ₀ μ₁ X γL γU ω k t0 n hle
  have huntop : (stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA = n := by
    rw [← hn]
    rfl
  have hsv : stoppedValue (stageStatistic μ₀ μ₁ (X k))
      (stageStoppingTime μ₀ μ₁ (X k) γL γU) ω = stageStatistic μ₀ μ₁ (X k) n ω := by
    change stageStatistic μ₀ μ₁ (X k)
      (stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA ω = _
    rw [huntop]
  rw [huntop, hsv]
  exact hres

/-- When stage `k` terminates on `stageNominalEvent` (`Λ^k_{t̂_k} < γL`) and `γL ≤ γU`, one
additional switch step after the `t̂_k` observation steps advances `streamIdx` to `k + 1`, resets
`stageObs` and `stat` to `0`, and preserves `totalObs = t0 + t̂_k`. -/
theorem algStep_iterate_switch (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    {γL γU : ℝ} (hLU : γL ≤ γU) (ω : Ω) (k t0 : ℕ)
    (hnom : ω ∈ stageNominalEvent μ₀ μ₁ (X k) γL γU) :
    (algStep μ₀ μ₁ X γL γU ω)^[(stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA + 1]
      { streamIdx := k, stageObs := 0, totalObs := t0, stat := 0 } =
      { streamIdx := k + 1,
        stageObs := 0,
        totalObs := t0 + (stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA,
        stat := 0 } := by
  obtain ⟨hfin, hlt⟩ := mem_stageNominalEvent_iff.mp hnom
  rw [Function.iterate_succ_apply', algStep_iterate_stage μ₀ μ₁ X γL γU ω k t0 hfin]
  exact algStep_of_lt hlt hLU

/-- Prefix execution invariant over `m` nominal stages: when every stage `j < m` belongs to
`stageNominalEvent`, iterating `algStep` from `algInitState` for
`∑ j < m, (stageStoppingTime ... (X j) ...).untopA + m` steps lands at the fresh start of stage
`m` with `totalObs = ∑ j < m, (stageStoppingTime ... (X j) ...).untopA`. -/
theorem algStep_iterate_prefix (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    {γL γU : ℝ} (hLU : γL ≤ γU) (ω : Ω) (m : ℕ)
    (hnom : ∀ j < m, ω ∈ stageNominalEvent μ₀ μ₁ (X j) γL γU) :
    (algStep μ₀ μ₁ X γL γU ω)^[
      (∑ j ∈ Finset.range m, (stageStoppingTime μ₀ μ₁ (X j) γL γU ω).untopA) + m]
      algInitState =
      { streamIdx := m,
        stageObs := 0,
        totalObs := ∑ j ∈ Finset.range m, (stageStoppingTime μ₀ μ₁ (X j) γL γU ω).untopA,
        stat := 0 } := by
  induction m with
  | zero => simp [algInitState_def]
  | succ m ih =>
    have hprev : ∀ j < m, ω ∈ stageNominalEvent μ₀ μ₁ (X j) γL γU :=
      fun j hj ↦ hnom j (Nat.lt_succ_of_lt hj)
    have hm_nom : ω ∈ stageNominalEvent μ₀ μ₁ (X m) γL γU := hnom m (Nat.lt_succ_self m)
    let Nprev := ∑ j ∈ Finset.range m, (stageStoppingTime μ₀ μ₁ (X j) γL γU ω).untopA
    let tm := (stageStoppingTime μ₀ μ₁ (X m) γL γU ω).untopA
    have hsplit : (∑ j ∈ Finset.range (m + 1), (stageStoppingTime μ₀ μ₁ (X j) γL γU ω).untopA) +
        (m + 1) = (tm + 1) + (Nprev + m) := by
      rw [Finset.sum_range_succ]
      dsimp [Nprev, tm]
      omega
    rw [hsplit, Function.iterate_add_apply, ih hprev,
      algStep_iterate_switch μ₀ μ₁ X hLU ω m Nprev hm_nom, Finset.sum_range_succ]

/-- Faithful execution equivalence of Algorithm 1 (`main.tex` lines 362–382): when `γL ≤ 0 < γU`
and on sample `ω` the search visits finite stage stopping times with `firstTargetIdx = K`
(meaning every earlier stream `j < K` stops finitely and switches via `Λ^j_{t̂_j} < γL`, and
stream `K` terminates finitely on `stageTargetEvent` with `γU ≤ Λ^K_{t̂_K}`), executing
`algStep` from `algInitState` for `N = totalObservations + firstTargetIdx` steps (and all later
steps `M ≥ N`) reaches a halted fixed-point state (`algHalted γU`) with
`streamIdx = K = (firstTargetIdx ...).untopA`,
`stageObs = (stageStoppingTime μ₀ μ₁ (X K) γL γU ω).untopA`,
`totalObs = ∑ k < K + 1, t̂_k` (matching `totalObservations`), and
`stat = stoppedValue (stageStatistic μ₀ μ₁ (X K)) (stageStoppingTime μ₀ μ₁ (X K) γL γU) ω`. -/
theorem algStep_iterate_terminal (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU) (ω : Ω)
    (hfirst : firstTargetIdx μ₀ μ₁ X γL γU ω ≠ ⊤)
    (hvis : ∀ j ≤ (firstTargetIdx μ₀ μ₁ X γL γU ω).untopA,
      stageStoppingTime μ₀ μ₁ (X j) γL γU ω ≠ ⊤) :
    let K := (firstTargetIdx μ₀ μ₁ X γL γU ω).untopA
    let obsSum := ∑ k ∈ Finset.range (K + 1), (stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA
    let N := obsSum + K
    (∀ M ≥ N,
      (algStep μ₀ μ₁ X γL γU ω)^[M] algInitState =
        { streamIdx := K,
          stageObs := (stageStoppingTime μ₀ μ₁ (X K) γL γU ω).untopA,
          totalObs := obsSum,
          stat := stoppedValue (stageStatistic μ₀ μ₁ (X K))
            (stageStoppingTime μ₀ μ₁ (X K) γL γU) ω }) ∧
      algHalted γU ((algStep μ₀ μ₁ X γL γU ω)^[N] algInitState) ∧
      ((obsSum : ℝ) = totalObservations μ₀ μ₁ X γL γU ω) := by
  have hLU : γL ≤ γU := hL.trans hU.le
  obtain ⟨K, hK_eq⟩ := WithTop.ne_top_iff_exists.mp hfirst
  have huntopK : (firstTargetIdx μ₀ μ₁ X γL γU ω).untopA = K := by
    rw [← hK_eq]
    rfl
  have hK_iff := firstTargetIdx_eq_coe_iff.mp hK_eq.symm
  have hnom : ∀ j < K, ω ∈ stageNominalEvent μ₀ μ₁ (X j) γL γU := by
    intro j hj
    have hfin_j : stageStoppingTime μ₀ μ₁ (X j) γL γU ω ≠ ⊤ :=
      hvis j (huntopK ▸ hj.le)
    have hmem_union : ω ∈ stageTargetEvent μ₀ μ₁ (X j) γL γU ∪
        stageNominalEvent μ₀ μ₁ (X j) γL γU := by
      rw [stageTargetEvent_union_stageNominalEvent]
      exact hfin_j
    exact hmem_union.elim (fun htar ↦ absurd htar (hK_iff.1 j hj)) id
  have hK_fin : stageStoppingTime μ₀ μ₁ (X K) γL γU ω ≠ ⊤ :=
    hvis K (huntopK ▸ le_rfl)
  have hK_tar : ω ∈ stageTargetEvent μ₀ μ₁ (X K) γL γU := hK_iff.2
  have hK_ge : γU ≤ stoppedValue (stageStatistic μ₀ μ₁ (X K))
      (stageStoppingTime μ₀ μ₁ (X K) γL γU) ω := (mem_stageTargetEvent_iff.mp hK_tar).2
  set obsPrev := ∑ j ∈ Finset.range K, (stageStoppingTime μ₀ μ₁ (X j) γL γU ω).untopA
  set tK := (stageStoppingTime μ₀ μ₁ (X K) γL γU ω).untopA
  set obsSum := ∑ k ∈ Finset.range (K + 1), (stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA
  have hobs_split : obsSum = obsPrev + tK := Finset.sum_range_succ _ K
  have hN_split : obsSum + K = tK + (obsPrev + K) := by
    rw [hobs_split]
    omega
  have hterm_at_N : (algStep μ₀ μ₁ X γL γU ω)^[obsSum + K] algInitState =
      { streamIdx := K,
        stageObs := tK,
        totalObs := obsSum,
        stat := stoppedValue (stageStatistic μ₀ μ₁ (X K))
          (stageStoppingTime μ₀ μ₁ (X K) γL γU) ω } := by
    rw [hN_split, Function.iterate_add_apply,
      algStep_iterate_prefix μ₀ μ₁ X hLU ω K hnom,
      algStep_iterate_stage μ₀ μ₁ X γL γU ω K obsPrev hK_fin, ← hobs_split]
  have hfixed : ∀ d : ℕ, (algStep μ₀ μ₁ X γL γU ω)^[d + (obsSum + K)] algInitState =
      { streamIdx := K,
        stageObs := tK,
        totalObs := obsSum,
        stat := stoppedValue (stageStatistic μ₀ μ₁ (X K))
          (stageStoppingTime μ₀ μ₁ (X K) γL γU) ω } := by
    intro d
    induction d with
    | zero => simpa using hterm_at_N
    | succ d ih =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply', ih]
      exact algStep_of_halted hK_ge
  dsimp only
  rw [huntopK]
  refine ⟨fun M hM ↦ ?_, ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hM
    exact hfixed d
  · rw [hterm_at_N, algHalted_iff]
    exact hK_ge
  · rw [totalObservations_def, huntopK]
    change ((obsSum : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (K + 1), (((stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA : ℕ) : ℝ)
    simp [obsSum]

end AlgorithmExecution

end Papers.arxiv_2303_09647
