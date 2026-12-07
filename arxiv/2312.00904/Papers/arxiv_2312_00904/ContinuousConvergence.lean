module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v2),
   https://arxiv.org/abs/2312.00904v2, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.ForwardConvexCombination
public import PaperLib.Probability.WeakConvergence.RaoEquicontinuous
public import Papers.arxiv_2312_00904.ContinuousDefs

import all Papers.arxiv_2312_00904.ContinuousBridge
import all Papers.arxiv_2312_00904.ContinuousDefs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Continuous-State Kyle Game: Rao's Theorem, Narrow Approximation, and Utility Convergence

This file formalizes the analytic convergence tools of Section 4.2 and the Appendix from Kühn and
Lorenz, *Insider trading in discrete time Kyle games* (`arXiv:2312.00904v2`):

- **Rao's uniform weak-convergence theorem**: `lemma_rao_theorem`
  and `lemma_rao_theorem_uniform`.
- **Dyadic narrow-topology approximation**:
  `lemma_approximation_narrow_topology`, approximating any continuous insider strategy `ξ ∈ Ξ` by
  a sequence `ξⁿ ∈ Ξⁿ` in the narrow topology without endpoint exclusions.
- **Noise-smoothing equicontinuity and narrow pairing helpers**: `exClamp`,
  `ContinuousKyleModel.equicontinuous_zeta_smooth_mul`, `ContinuousKyleModel.sndProbMeasure`,
  `ContinuousKyleModel.tendsto_sndProbMeasure_of_narrow`, and
  `ContinuousKyleModel.tendsto_narrow_fst_mul_snd`.
- **Convergence of utilities**:
  `lemma_convergence_utilities` along any strictly monotone subsequence `φ` and forward convex
  combinations `(s, w)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction ENNReal

namespace Papers.arxiv_2312_00904

/-! ### 1. Rao's Theorem -/

section RaoTheorem

/-- **Rao's theorem (supremum form)**: if probability measures `μs`
on `(ℝ, ℬ(ℝ))` converge weakly to `μ` and `f : ι → ℝ → ℝ` is uniformly bounded and pointwise
equicontinuous, then `⨆ i, |∫ y, f i y dμₙ - ∫ y, f i y dμ| → 0`. -/
theorem lemma_rao_theorem {ι : Type*} {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs atTop (𝓝 μ))
    (f : ι → ℝ → ℝ) {C : ℝ} (hbdd : ∀ i x, |f i x| ≤ C) (hequi : Equicontinuous f) :
    Tendsto
      (fun n ↦ ⨆ i : ι, |∫ y, f i y ∂(μs n : Measure ℝ) - ∫ y, f i y ∂(μ : Measure ℝ)|)
      atTop (𝓝 0) :=
  ProbabilityMeasure.tendsto_iSup_abs_integral_sub_of_equicontinuous hμ f hbdd hequi

/-- **Rao's theorem (uniform `ε`-tail form)**: under weak convergence `μs → μ`, uniform
boundedness, and equicontinuity of `f`, for every `ε > 0` the integral difference is eventually
`< ε` uniformly across all `i : ι`. -/
theorem lemma_rao_theorem_uniform {ι : Type*} {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs atTop (𝓝 μ))
    (f : ι → ℝ → ℝ) {C : ℝ} (hbdd : ∀ i x, |f i x| ≤ C) (hequi : Equicontinuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : ι, |∫ y, f i y ∂(μs n : Measure ℝ) - ∫ y, f i y ∂(μ : Measure ℝ)| < ε :=
  ProbabilityMeasure.tendsto_integral_uniformly_of_equicontinuous hμ f hbdd hequi ε hε

end RaoTheorem

/-! ### 2. Narrow Approximation -/

section NarrowApproximation

open ContinuousKyleModel

private lemma integrable_youngPairing_of_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {η : ℝ → Measure ℝ} (hη : IsYoungMeasure η) {f : ℝ → ℝ} (hf : StronglyMeasurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun v ↦ ∫ x, f x ∂(η v)) μ := by
  have hsm : StronglyMeasurable (fun v ↦ ∫ x, f x ∂(η v)) := by
    simpa only [youngPairing_apply] using hη.stronglyMeasurable_youngPairing hf
  refine (integrable_const (max B 0)).mono' hsm.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  have := hη.isProbabilityMeasure v
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
    (Real.norm_eq_abs _).trans_le ((hb x).trans (le_max_left B 0)))).trans_eq
    (by simp [Measure.real])

private lemma dyadicFloor_monotone (n : ℕ) : Monotone (dyadicFloor n) := by
  intro x y hxy
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact div_le_div_of_nonneg_right
    (Int.cast_le.2 (Int.floor_mono (mul_le_mul_of_nonneg_left hxy h2.le))) h2.le

private lemma dyadicFloor_mem_Ico_iff {n : ℕ} {k l : ℤ} {y : ℝ} :
    dyadicFloor n y ∈ Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) ((l : ℝ) / (2 : ℝ) ^ n) ↔
      y ∈ Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) ((l : ℝ) / (2 : ℝ) ^ n) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp only [Set.mem_Ico]
  constructor
  · rintro ⟨hk, hl⟩
    refine ⟨hk.trans (dyadicFloor_le n y), ?_⟩
    let j : ℤ := ⌊(2 : ℝ) ^ n * y⌋
    have hj_eq : dyadicFloor n y = (j : ℝ) / (2 : ℝ) ^ n := rfl
    have hj_lt_int : j < l := by
      have h' : (j : ℝ) / (2 : ℝ) ^ n < (l : ℝ) / (2 : ℝ) ^ n := hl
      rw [div_lt_div_iff_of_pos_right h2] at h'
      exact_mod_cast h'
    have hj1 : ((j : ℝ) + 1) / (2 : ℝ) ^ n ≤ (l : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.2 hj_lt_int) h2.le
    have hlt := lt_dyadicFloor_add n y
    rw [hj_eq] at hlt
    rw [add_div] at hj1
    exact hlt.trans_le hj1
  · rintro ⟨hk, hl⟩
    refine ⟨?_, (dyadicFloor_le n y).trans_lt hl⟩
    rw [← dyadicFloor_int_div n k]
    exact dyadicFloor_monotone n hk

private lemma dyadicFloor_mem_Icc_iff {n : ℕ} {k : ℤ} {y : ℝ} (hy : y ≤ 1) :
    dyadicFloor n y ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ n) 1 ↔
      y ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ n) 1 := by
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨hk, _⟩; exact ⟨hk.trans (dyadicFloor_le n y), hy⟩
  · rintro ⟨hk, _⟩
    refine ⟨?_, (dyadicFloor_le n y).trans hy⟩
    rw [← dyadicFloor_int_div n k]
    exact dyadicFloor_monotone n hk

namespace ContinuousKyleModel

variable (M : ContinuousKyleModel)

private lemma xi_EX_eq_one {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ) (v : ℝ) :
    ξ v M.EX = 1 := by
  have := hξ.1.isProbabilityMeasure v
  rw [← add_zero (ξ v M.EX), ← hξ.2 v,
    ← measure_union disjoint_compl_right M.measurableSet_EX.compl,
    Set.union_compl_self, measure_univ]

private lemma integrableOn_xi_dyadicCell {ξ : ℝ → Measure ℝ}
    (hξ : M.IsContinuousStrategy ξ) (n : ℕ) (x₀ : ℝ) (s : Set ℝ) :
    IntegrableOn (fun v ↦ (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {x₀})).toReal) s M.nu := by
  have hm := measurableSet_dyadicCell n M.EX M.measurableSet_EX x₀
  have hmeas : Measurable (fun v ↦ (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {x₀})).toReal) :=
    (hξ.1.measurable_apply hm).ennreal_toReal
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_ |>.integrableOn
  refine Eventually.of_forall fun v ↦ ?_
  have := hξ.1.isProbabilityMeasure v
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma iUnion_gridEX_dyadicCell (n : ℕ) :
    (⋃ x ∈ (M.discGame n).EX, M.EX ∩ dyadicFloor n ⁻¹' {x}) = M.EX := by
  ext r
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    exists_prop]
  refine ⟨fun ⟨_, _, hr, _⟩ ↦ hr, fun hr ↦ ⟨dyadicFloor n r, ?_, hr, rfl⟩⟩
  rw [M.discGame_EX n]
  exact dyadicFloor_mem_gridEX M hr

private lemma sum_xi_gridEX_eq_one {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ)
    (n : ℕ) (v : ℝ) :
    ∑ x : ↥(M.discGame n).EX, (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {(x : ℝ)})).toReal = 1 := by
  have := hξ.1.isProbabilityMeasure v
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top (ξ v) _),
    Finset.sum_coe_sort (M.discGame n).EX (fun x ↦ ξ v (M.EX ∩ dyadicFloor n ⁻¹' {x})),
    ← measure_biUnion_finset
      (fun a _ b _ hab ↦ pairwiseDisjoint_dyadicCell n M.EX (Set.mem_univ a)
        (Set.mem_univ b) hab)
      (fun x _ ↦ measurableSet_dyadicCell n M.EX M.measurableSet_EX x),
    M.iUnion_gridEX_dyadicCell n, M.xi_EX_eq_one hξ v, ENNReal.toReal_one]

private lemma cellAvgStrategy_mem_Xi {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ)
    (n : ℕ) :
    (fun (τ : DiscreteKyleGame.TXNode (M.discGame n)) (x : ↥(M.discGame n).EX) ↦
      (∫ v in contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v (M.txNodeState n τ)},
        (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {(x : ℝ)})).toReal ∂M.nu) /
          (M.discGame n).nu (M.txNodeState n τ)) ∈ DiscreteKyleGame.Xi (M.discGame n) := by
  refine DiscreteKyleGame.mem_Xi_iff_forall.2 fun τ ↦ ⟨fun x ↦ ?_, ?_⟩
  · exact div_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      ((M.discGame n).nu_pos _).le
  · let i := M.txNodeState n τ
    let CV := contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v i}
    rw [← Finset.sum_div,
      ← integral_finsetSum (Finset.univ : Finset ↥(M.discGame n).EX)
        (fun x _ ↦ M.integrableOn_xi_dyadicCell hξ n (x : ℝ) CV)]
    have hsum_v : (fun v ↦ ∑ x ∈ (Finset.univ : Finset ↥(M.discGame n).EX),
        (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {(x : ℝ)})).toReal) = fun _ ↦ 1 :=
      funext fun v ↦ M.sum_xi_gridEX_eq_one hξ n v
    rw [hsum_v, setIntegral_const, smul_eq_mul, mul_one, ← M.discGame_nu_apply n i]
    exact div_self ((M.discGame n).nu_pos i).ne'

private lemma null_compl_discValuesGrid (n : ℕ) :
    M.nu (⋃ i ∈ (Finset.univ : Finset (Fin (M.discGame n).N)),
      contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v i})ᶜ = 0 := by
  classical
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin (M.discGame n).N)),
      contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v i}) =
      ⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v} := by
    ext v
    simp only [Set.mem_iUnion, Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, M.discGame_v_mem_discValuesGrid n i, hi⟩,
      fun ⟨_, hv', hmem⟩ ↦ ⟨M.discValueIndex n hv', by rwa [M.discGame_v_discValueIndex]⟩⟩
  rw [hU]
  have hsub : (⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v})ᶜ ⊆
      contEVᶜ ∪ (contEV \ ⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) :=
    fun v hv ↦ if hvE : v ∈ contEV then Or.inr ⟨hvE, hv⟩ else Or.inl hvE
  have hdiff : M.nu (contEV \ ⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) = 0 := by
    refine le_antisymm ?_ bot_le
    let Z := (gridEV n).filter (fun c ↦ M.nu (contEV ∩ dyadicFloor n ⁻¹' {c}) = 0)
    have hcov : contEV \ (⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) ⊆
        ⋃ c ∈ Z, contEV ∩ dyadicFloor n ⁻¹' {c} := by
      intro v ⟨hvE, hvU⟩
      have hgv := dyadicFloor_mem_gridEV (n := n) hvE
      refine Set.mem_biUnion (Finset.mem_filter.2 ⟨hgv, ?_⟩) ⟨hvE, rfl⟩
      by_contra hne
      exact hvU (Set.mem_biUnion (Finset.mem_filter.2 ⟨hgv, pos_iff_ne_zero.2 hne⟩) ⟨hvE, rfl⟩)
    calc
      M.nu _ ≤ M.nu (⋃ c ∈ Z, contEV ∩ dyadicFloor n ⁻¹' {c}) := measure_mono hcov
      _ ≤ ∑ c ∈ Z, M.nu (contEV ∩ dyadicFloor n ⁻¹' {c}) := measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero fun c hc ↦ (Finset.mem_filter.1 hc).2
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (by simp [M.nu_support, hdiff]))) bot_le

private lemma integral_nu_partition_discGame (n : ℕ) (f : ℝ → ℝ)
    (g : Fin (M.discGame n).N → ℝ)
    (hfg : ∀ i : Fin (M.discGame n).N,
      ∀ v ∈ contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v i}, f v = g i) :
    ∫ v, f v ∂M.nu = ∑ i : Fin (M.discGame n).N, (M.discGame n).nu i * g i := by
  let CV : Fin (M.discGame n).N → Set ℝ := fun i ↦ contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v i}
  have hCVm : ∀ i ∈ (Finset.univ : Finset (Fin (M.discGame n).N)), MeasurableSet (CV i) :=
    fun _ _ ↦ measurableSet_dyadicCell n contEV measurableSet_Icc _
  have hCVdisj : ((Finset.univ : Finset (Fin (M.discGame n).N)) :
      Set (Fin (M.discGame n).N)).PairwiseDisjoint CV :=
    fun _ _ _ _ hij ↦ pairwiseDisjoint_dyadicCell n contEV (Set.mem_univ _) (Set.mem_univ _)
      (fun heq ↦ hij (M.discGame_v_injective n heq))
  rw [integral_partition_const Finset.univ CV hCVm hCVdisj (M.null_compl_discValuesGrid n) _ _
    (fun i _ ↦ hfg i)]
  dsimp only [CV]
  simp_rw [← M.discGame_nu_apply n]

private lemma narrow_dyadic_step_eval {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ)
    (n : ℕ) (A : Set ℝ) (hA_meas : MeasurableSet A) (hA_fl : ∀ v ∈ contEV, dyadicFloor n v ∈ A ↔
      v ∈ A)
    (f : ℝ →ᵇ ℝ) :
    let p_d : DiscreteKyleGame.BehaviourStrategySpace (M.discGame n) :=
      fun τ x ↦ (∫ v in contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v (M.txNodeState n τ)},
        (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {(x : ℝ)})).toReal ∂M.nu) /
          (M.discGame n).nu (M.txNodeState n τ)
    (∫ v, A.indicator (fun _ ↦ ∫ x, f x ∂(M.embedDiscStrategy n p_d v)) v ∂M.nu) =
      ∫ v, A.indicator (fun _ ↦ ∫ r, f (dyadicFloor n r) ∂(ξ v)) v ∂M.nu := by
  classical
  intro p_d
  let G := M.discGame n
  let ξ_n := M.embedDiscStrategy n p_d
  have hp_mem : p_d ∈ DiscreteKyleGame.Xi G := M.cellAvgStrategy_mem_Xi hξ n
  have hξ_n_mem : ξ_n ∈ M.XiDisc n := M.embedDiscStrategy_mem_XiDisc n hp_mem
  have hLHS : (∫ v, A.indicator (fun _ ↦ ∫ x, f x ∂(ξ_n v)) v ∂M.nu) =
      ∑ i : Fin G.N, (if G.v i ∈ A then 1 else 0) *
        ∑ x : ↥G.EX, (∫ v in contEV ∩ dyadicFloor n ⁻¹' {G.v i},
          (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {(x : ℝ)})).toReal ∂M.nu) * f (x : ℝ) := by
    refine (M.integral_nu_partition_discGame n _
      (fun i ↦ (if G.v i ∈ A then 1 else 0) *
        ∑ x : ↥G.EX, p_d (M.txNodeOfState n i) x * f (x : ℝ)) (fun i v hv ↦ ?_)).trans ?_
    · have hv_A : v ∈ A ↔ G.v i ∈ A := by
        rw [← hA_fl v hv.1, show dyadicFloor n v = G.v i from hv.2]
      have hξ_eq : ξ_n v = ξ_n (G.v i) := by
        have h1 := hξ_n_mem.2.1 v hv.1
        rwa [show dyadicFloor n v = G.v i from hv.2] at h1
      have h_int : (∫ x, f x ∂ξ_n (G.v i)) =
          ∑ x : ↥G.EX, p_d (M.txNodeOfState n i) x * f (x : ℝ) := by
        dsimp only [ξ_n, G]
        rw [M.embedDiscStrategy_apply_discGame_v n p_d i,
          integral_finset_sum_smul_dirac Finset.univ
            (fun x ↦ p_d (M.txNodeOfState n i) x)
            (fun x _ ↦ (DiscreteKyleGame.mem_Xi_iff_forall.1 hp_mem _).1 x)]
      rw [hξ_eq, h_int]
      by_cases hA : G.v i ∈ A
      · simp only [Set.indicator_of_mem (hv_A.2 hA), hA, ↓reduceIte, one_mul]
      · simp only [Set.indicator_of_notMem (mt hv_A.1 hA), hA, ↓reduceIte, zero_mul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnu_ne : G.nu i ≠ 0 := (G.nu_pos i).ne'
      by_cases hA : G.v i ∈ A
      · simp only [hA, ↓reduceIte, one_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [p_d]
        rw [M.txNodeState_txNodeOfState, div_mul_eq_mul_div, ← mul_div_assoc,
          mul_div_cancel_left₀ _ hnu_ne]
      · simp only [hA, ↓reduceIte, zero_mul, mul_zero]
  have hRHS_cell : ∀ i : Fin G.N,
      (if G.v i ∈ A then 1 else 0) *
        ∑ x : ↥G.EX, (∫ v in contEV ∩ dyadicFloor n ⁻¹' {G.v i},
          (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {(x : ℝ)})).toReal ∂M.nu) * f (x : ℝ) =
      ∫ v in contEV ∩ dyadicFloor n ⁻¹' {G.v i},
        A.indicator (fun _ ↦ ∫ r, f (dyadicFloor n r) ∂(ξ v)) v ∂M.nu := by
    intro i
    let CV := contEV ∩ dyadicFloor n ⁻¹' {G.v i}
    have hCVm : MeasurableSet CV := measurableSet_dyadicCell n contEV measurableSet_Icc (G.v i)
    have h_inner : ∀ v : ℝ,
        ∑ x : ↥G.EX, (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {(x : ℝ)})).toReal * f (x : ℝ) =
          ∫ r, f (dyadicFloor n r) ∂(ξ v) := fun v ↦ by
      have := hξ.1.isProbabilityMeasure v
      have hnullX : ξ v (⋃ x ∈ G.EX, M.EX ∩ dyadicFloor n ⁻¹' {x})ᶜ = 0 := by
        rw [M.iUnion_gridEX_dyadicCell n]; exact hξ.2 v
      rw [integral_partition_const G.EX (fun x ↦ M.EX ∩ dyadicFloor n ⁻¹' {x})
        (fun x _ ↦ measurableSet_dyadicCell n M.EX M.measurableSet_EX x)
        (fun a _ b _ hab ↦ pairwiseDisjoint_dyadicCell n M.EX (Set.mem_univ a)
          (Set.mem_univ b) hab)
        hnullX (fun r ↦ f (dyadicFloor n r)) (fun x ↦ f x) (fun x _ r hr ↦ by rw [hr.2]),
        ← Finset.sum_coe_sort G.EX (fun x ↦ (ξ v).real (M.EX ∩ dyadicFloor n ⁻¹' {x}) * f x)]
      rfl
    have hint_x : ∀ x : ↥G.EX,
        IntegrableOn (fun v ↦ (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {(x : ℝ)})).toReal * f (x : ℝ))
          CV M.nu :=
      fun x ↦ (M.integrableOn_xi_dyadicCell hξ n (x : ℝ) CV).mul_const _
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum (Finset.univ : Finset ↥G.EX) (fun x _ ↦ hint_x x),
      setIntegral_congr_fun hCVm (fun v _ ↦ h_inner v)]
    by_cases hA : G.v i ∈ A
    · simp only [hA, ↓reduceIte, one_mul]
      refine setIntegral_congr_fun hCVm fun v hv ↦ ?_
      rw [Set.indicator_of_mem ((hA_fl v hv.1).1 (by rwa [hv.2]))]
    · simp only [hA, ↓reduceIte, zero_mul]
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
      exact Set.indicator_of_notMem (fun hvA ↦ hA (by rw [← hv.2]; exact (hA_fl v hv.1).2 hvA)) _
  rw [hLHS]
  simp_rw [hRHS_cell]
  let CV : Fin G.N → Set ℝ := fun i ↦ contEV ∩ dyadicFloor n ⁻¹' {G.v i}
  have hCVm : ∀ i ∈ (Finset.univ : Finset (Fin G.N)), MeasurableSet (CV i) :=
    fun _ _ ↦ measurableSet_dyadicCell n contEV measurableSet_Icc _
  have hCVdisj : ((Finset.univ : Finset (Fin G.N)) : Set (Fin G.N)).PairwiseDisjoint CV :=
    fun _ _ _ _ hij ↦ pairwiseDisjoint_dyadicCell n contEV (Set.mem_univ _) (Set.mem_univ _)
      (fun heq ↦ hij (M.discGame_v_injective n heq))
  have hint_g : Integrable (fun v ↦ A.indicator (fun _ ↦ ∫ r, f (dyadicFloor n r) ∂(ξ v)) v)
      M.nu :=
    (integrable_youngPairing_of_bound M.nu hξ.1
      (f.continuous.measurable.comp (measurable_dyadicFloor n)).stronglyMeasurable
      (fun r ↦ f.norm_coe_le_norm _)).indicator hA_meas
  rw [← integral_biUnion_finset Finset.univ hCVm hCVdisj (fun _ _ ↦ hint_g.integrableOn)]
  symm
  rw [← integral_add_compl (Finset.measurableSet_biUnion _ hCVm) hint_g,
    show ∫ v in (⋃ i ∈ (Finset.univ : Finset (Fin G.N)), CV i)ᶜ,
      A.indicator (fun _ ↦ ∫ r, f (dyadicFloor n r) ∂(ξ v)) v ∂M.nu = 0 by
      rw [Measure.restrict_eq_zero.2 (M.null_compl_discValuesGrid n), integral_zero_measure],
    add_zero]

private lemma contEV_def : contEV = Set.Icc (0 : ℝ) 1 := rfl

private lemma tendsto_narrow_dyadicPiSystem {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ)
    {S₀ : Set ↥(Set.Icc ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ))} (hS₀ : S₀ ∈ dyadicPiSystem 0 1)
    (f : ℝ →ᵇ ℝ) :
    Tendsto
      (fun n ↦ ∫ v, (Subtype.val '' S₀).indicator (fun _ ↦ ∫ x, f x ∂(M.embedDiscStrategy n
        (fun τ x ↦ (∫ v in contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v (M.txNodeState n τ)},
          (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {(x : ℝ)})).toReal ∂M.nu) /
            (M.discGame n).nu (M.txNodeState n τ)) v)) v ∂M.nu)
      atTop
      (𝓝 (∫ v, (Subtype.val '' S₀).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu)) := by
  let A : Set ℝ := Subtype.val '' S₀
  have hA_meas : MeasurableSet A := by
    rcases hS₀ with (rfl | ⟨m, k, l, _, _, _, rfl⟩) | ⟨m, k, _, _, rfl⟩
    · simp [A]
    · have h_eq : A = contEV ∩ Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) ((l : ℝ) / (2 : ℝ) ^ m) := by
        ext v; rw [contEV_def]; simp [A]
      rw [h_eq]; exact measurableSet_Icc.inter measurableSet_Ico
    · have h_eq : A = contEV ∩ Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) 1 := by
        ext v; rw [contEV_def]; simp [A]
      rw [h_eq]; exact measurableSet_Icc.inter measurableSet_Icc
  have hm_ev : ∃ m : ℕ, ∀ n ≥ m, ∀ v ∈ contEV, dyadicFloor n v ∈ A ↔ v ∈ A := by
    rcases hS₀ with (rfl | ⟨m, k, l, _, _, _, rfl⟩) | ⟨m, k, _, _, rfl⟩
    · refine ⟨0, fun _ _ _ _ ↦ by simp [A]⟩
    · refine ⟨m, fun n hmn v hv ↦ ?_⟩
      have h_eq : A = contEV ∩ Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) ((l : ℝ) / (2 : ℝ) ^ m) := by
        ext y; rw [contEV_def]; simp [A]
      rw [h_eq, dyadic_lift_eq m n hmn k, dyadic_lift_eq m n hmn l]
      simp only [Set.mem_inter_iff, dyadicFloor_mem_contEV hv, hv, true_and]
      exact dyadicFloor_mem_Ico_iff
    · refine ⟨m, fun n hmn v hv ↦ ?_⟩
      have h_eq : A = contEV ∩ Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) 1 := by
        ext y; rw [contEV_def]; simp [A]
      rw [h_eq, dyadic_lift_eq m n hmn k]
      simp only [Set.mem_inter_iff, dyadicFloor_mem_contEV hv, hv, true_and]
      exact dyadicFloor_mem_Icc_iff hv.2
  obtain ⟨m, hm⟩ := hm_ev
  have hpoint : ∀ v : ℝ,
      Tendsto (fun n ↦ A.indicator (fun _ ↦ ∫ r, f (dyadicFloor n r) ∂(ξ v)) v)
        atTop (𝓝 (A.indicator (fun _ ↦ ∫ r, f r ∂(ξ v)) v)) := fun v ↦ by
    by_cases hv : v ∈ A
    · simp only [Set.indicator_of_mem hv]
      have := hξ.1.isProbabilityMeasure v
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (f.continuous.measurable.comp (measurable_dyadicFloor n)).aestronglyMeasurable)
        (integrable_const ‖f‖)
        (fun n ↦ Eventually.of_forall fun r ↦
          (Real.norm_eq_abs _).trans_le (f.norm_coe_le_norm _))
        (Eventually.of_forall fun r ↦ ?_)
      have hfl_tend : Tendsto (fun n ↦ dyadicFloor n r) atTop (𝓝 r) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have hpow : 1 / (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N := by
          rw [one_div, one_div, inv_pow]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
        exact (abs_dyadicFloor_sub_le n r).trans_lt (hpow.trans_lt hN)
      exact (f.continuous.tendsto r).comp hfl_tend
    · simp only [Set.indicator_of_notMem hv, tendsto_const_nhds]
  have houter :
      Tendsto (fun n ↦ ∫ v, A.indicator (fun _ ↦ ∫ r, f (dyadicFloor n r) ∂(ξ v)) v ∂M.nu)
        atTop (𝓝 (∫ v, A.indicator (fun _ ↦ ∫ r, f r ∂(ξ v)) v ∂M.nu)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ ?_) (integrable_const ‖f‖) (fun n ↦ Eventually.of_forall fun v ↦ ?_)
      (Eventually.of_forall hpoint)
    · have hm_f : StronglyMeasurable (fun r ↦ f (dyadicFloor n r)) :=
        (f.continuous.measurable.comp (measurable_dyadicFloor n)).stronglyMeasurable
      have hsm : StronglyMeasurable (fun v ↦ ∫ r, f (dyadicFloor n r) ∂(ξ v)) := by
        simpa only [youngPairing_apply] using hξ.1.stronglyMeasurable_youngPairing hm_f
      exact (hsm.indicator hA_meas).aestronglyMeasurable
    · have := hξ.1.isProbabilityMeasure v
      by_cases hv : v ∈ A
      · rw [Set.indicator_of_mem hv]
        exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ ↦
          (Real.norm_eq_abs _).trans_le (f.norm_coe_le_norm _))).trans_eq (by simp [Measure.real])
      · rw [Set.indicator_of_notMem hv, norm_zero]
        exact norm_nonneg _
  refine houter.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  exact ⟨m, fun n hn ↦ (M.narrow_dyadic_step_eval hξ n A hA_meas (hm n hn) f).symm⟩

end ContinuousKyleModel

open ContinuousKyleModel in
/-- **Dyadic narrow-topology approximation**:
every continuous insider strategy `ξ ∈ Ξ` is the narrow limit of a sequence of embedded discrete
strategies `ξⁿ ∈ Ξⁿ`. -/
theorem lemma_approximation_narrow_topology (M : ContinuousKyleModel)
    {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ) :
    ∃ ξs : ℕ → ℝ → Measure ℝ, (∀ n : ℕ, ξs n ∈ M.XiDisc n) ∧ M.NarrowTendsto ξs ξ := by
  let p_d : ∀ n : ℕ, DiscreteKyleGame.BehaviourStrategySpace (M.discGame n) := fun n τ x ↦
    (∫ v in contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v (M.txNodeState n τ)},
      (ξ v (M.EX ∩ dyadicFloor n ⁻¹' {(x : ℝ)})).toReal ∂M.nu) /
        (M.discGame n).nu (M.txNodeState n τ)
  let ξs : ℕ → ℝ → Measure ℝ := fun n ↦ M.embedDiscStrategy n (p_d n)
  have hξs_mem : ∀ n : ℕ, ξs n ∈ M.XiDisc n :=
    fun n ↦ M.embedDiscStrategy_mem_XiDisc n (M.cellAvgStrategy_mem_Xi hξ n)
  refine ⟨ξs, hξs_mem, fun A hA_meas hA_sub f ↦ ?_⟩
  let S_ev : Set ↥(Set.Icc ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ)) := Subtype.val ⁻¹' A
  have hS_meas : MeasurableSet S_ev := hA_meas.preimage measurable_subtype_coe
  have hS_img : Subtype.val '' S_ev = A := by
    ext v
    refine ⟨fun ⟨_, hvA, hveq⟩ ↦ hveq ▸ hvA, fun hvA ↦ ⟨⟨v, ?_⟩, hvA, rfl⟩⟩
    have hv := hA_sub hvA
    rw [contEV_def] at hv
    simpa using hv
  have ind_eq : ∀ (E : Set ℝ) (g : ℝ → ℝ),
      (fun v ↦ E.indicator (fun _ ↦ g v) v) = E.indicator g := fun E g ↦
    funext fun v ↦ by by_cases hv : v ∈ E <;> simp [hv]
  have h_ind : ∀ (S : Set ↥(Set.Icc ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ))), MeasurableSet S →
      Tendsto
        (fun n ↦ ∫ v, (Subtype.val '' S).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu)
        atTop
        (𝓝 (∫ v, (Subtype.val '' S).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu)) := by
    refine MeasurableSpace.induction_on_inter
      (m := inferInstance) (s := dyadicPiSystem 0 1)
      (C := fun S _ ↦ Tendsto
        (fun n ↦ ∫ v, (Subtype.val '' S).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu)
        atTop
        (𝓝 (∫ v, (Subtype.val '' S).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu)))
      (generateFrom_dyadicPiSystem zero_lt_one)
      (isPiSystem_dyadicPiSystem 0 1) ?_ ?_ ?_ ?_
    · simp
    · intro S₀ hS₀
      exact M.tendsto_narrow_dyadicPiSystem hξ hS₀ f
    · intro S hS hTend
      let B := Subtype.val '' S
      have hB_m : MeasurableSet B :=
        (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.2 hS
      have hB_eq : Subtype.val '' Sᶜ = contEV \ B := by
        ext v
        constructor
        · rintro ⟨⟨x, hx⟩, hxS, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [contEV_def]; simpa using hx
          · rintro ⟨y, hyS, hyx⟩
            exact hxS (Subtype.ext hyx ▸ hyS)
        · rintro ⟨hv, hvB⟩
          have hv' : v ∈ Set.Icc (0 : ℝ) 1 := by rwa [← contEV_def]
          exact ⟨⟨v, by simpa using hv'⟩, fun hvS ↦ hvB ⟨_, hvS, rfl⟩, rfl⟩
      have hB_sub : B ⊆ contEV := by
        rintro _ ⟨v, _, rfl⟩
        rw [contEV_def]
        simpa using v.2
      have h_univ_S :
          (Set.univ : Set ↥(Set.Icc ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ))) ∈ dyadicPiSystem 0 1 :=
        Or.inr ⟨0, 0, le_rfl, zero_le_one, by ext ⟨v, hv⟩; simpa using hv⟩
      have hTend_ev := M.tendsto_narrow_dyadicPiSystem hξ h_univ_S f
      have hev_img :
          Subtype.val '' (Set.univ : Set ↥(Set.Icc ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ))) = contEV := by
        ext v; rw [contEV_def]; simp
      rw [hev_img] at hTend_ev
      have hsplit (η : ℝ → Measure ℝ) (hη : M.IsContinuousStrategy η) :
          (∫ v, (contEV \ B).indicator (fun _ ↦ ∫ x, f x ∂(η v)) v ∂M.nu) =
            (∫ v, contEV.indicator (fun _ ↦ ∫ x, f x ∂(η v)) v ∂M.nu) -
              (∫ v, B.indicator (fun _ ↦ ∫ x, f x ∂(η v)) v ∂M.nu) := by
        have hint_η := integrable_youngPairing_of_bound M.nu hη.1 f.continuous.stronglyMeasurable
          (fun x ↦ f.norm_coe_le_norm x)
        have hcontEV : MeasurableSet contEV := measurableSet_Icc
        rw [ind_eq (contEV \ B), ind_eq contEV, ind_eq B,
          integral_indicator hcontEV, integral_indicator hB_m,
          integral_indicator (hcontEV.diff hB_m)]
        exact setIntegral_sdiff hB_m hint_η.integrableOn hB_sub
      rw [hB_eq, hsplit ξ hξ]
      have hseq_eq : (fun n ↦ ∫ v, (contEV \ B).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) =
          fun n ↦ (∫ v, contEV.indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) -
            (∫ v, B.indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) :=
        funext fun n ↦ hsplit (ξs n) (hξs_mem n).1
      rw [hseq_eq]
      exact hTend_ev.sub hTend
    · intro S hSdisj hSm hTend
      let A_seq : ℕ → Set ℝ := fun k ↦ Subtype.val '' (S k)
      have hA_m : ∀ k, MeasurableSet (A_seq k) := fun k ↦
        (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.2 (hSm k)
      have hA_U : Subtype.val '' (⋃ k, S k) = ⋃ k, A_seq k := Set.image_iUnion
      let U : Set ℝ := ⋃ k, A_seq k
      let T : ℕ → Set ℝ := fun N ↦ U \ ⋃ k ∈ Finset.range N, A_seq k
      have hTm : ∀ N, MeasurableSet (T N) := fun N ↦
        (MeasurableSet.iUnion hA_m).diff (Finset.measurableSet_biUnion _ fun k _ ↦ hA_m k)
      have hT_anti : Antitone T := fun N₁ N₂ hN ↦
        Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left (Finset.range_mono hN))
      have hT_empty : (⋂ N, T N) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Set.mem_iInter] at hv
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hv 0).1
        exact (hv (k + 1)).2 (Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_self k)) hk)
      have hT_lim : Tendsto (fun N ↦ M.nu.real (T N)) atTop (𝓝 0) := by
        have h_enn : Tendsto (fun N ↦ M.nu (T N)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, hT_empty, measure_empty] using
            tendsto_measure_iInter_atTop (fun N ↦ (hTm N).nullMeasurableSet) hT_anti
              ⟨0, measure_ne_top M.nu _⟩
        simpa only [Measure.real_def, ENNReal.toReal_zero, Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_enn
      have hint_bound : ∀ (η : ℝ → Measure ℝ) (hη : M.IsContinuousStrategy η) (E : Set ℝ)
          (hEm : MeasurableSet E),
          |∫ v, E.indicator (fun _ ↦ ∫ x, f x ∂(η v)) v ∂M.nu| ≤ ‖f‖ * M.nu.real E := by
        intro η hη E hEm
        rw [ind_eq E, integral_indicator hEm]
        refine (Real.norm_eq_abs _).symm.trans_le
          ((norm_setIntegral_le_of_norm_le_const (measure_lt_top M.nu E) fun v _ ↦ ?_).trans_eq
            (by rw [Measure.real, mul_comm]))
        have := hη.1.isProbabilityMeasure v
        exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
          (Real.norm_eq_abs _).trans_le (f.norm_coe_le_norm x))).trans_eq (by simp [Measure.real])
      have hsum_part : ∀ (η : ℝ → Measure ℝ) (hη : M.IsContinuousStrategy η) (N : ℕ),
          (∫ v, U.indicator (fun _ ↦ ∫ x, f x ∂(η v)) v ∂M.nu) =
            (∑ k ∈ Finset.range N, ∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(η v)) v ∂M.nu) +
              ∫ v, (T N).indicator (fun _ ↦ ∫ x, f x ∂(η v)) v ∂M.nu := by
        intro η hη N
        have hint_η := integrable_youngPairing_of_bound M.nu hη.1 f.continuous.stronglyMeasurable
          (fun x ↦ f.norm_coe_le_norm x)
        let U_N := ⋃ k ∈ Finset.range N, A_seq k
        have h_disj_N : (Finset.range N : Set ℕ).PairwiseDisjoint A_seq := fun a _ b _ hab ↦
          Set.disjoint_image_of_injective Subtype.val_injective (hSdisj hab)
        have h_part_U : U = U_N ∪ T N :=
          (Set.union_sdiff_cancel (Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion A_seq k)).symm
        have hUm : MeasurableSet U := MeasurableSet.iUnion hA_m
        rw [ind_eq U, ind_eq (T N)]
        simp_rw [ind_eq]
        rw [integral_indicator hUm, h_part_U,
          setIntegral_union disjoint_sdiff_self_right (hTm N)
            hint_η.integrableOn hint_η.integrableOn,
          integral_biUnion_finset (Finset.range N) (fun k _ ↦ hA_m k) h_disj_N
            (fun _ _ ↦ hint_η.integrableOn),
          ← integral_indicator (hTm N)]
        simp_rw [integral_indicator (hA_m _)]
      rw [hA_U, Metric.tendsto_atTop]
      intro ε hε
      have hpos_den : 0 < ‖f‖ + 1 := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hT_lim) (ε / (3 * (‖f‖ + 1))) (by positivity)
      have hTN_bd : ‖f‖ * M.nu.real (T N) < ε / 3 := by
        have h1 : M.nu.real (T N) < ε / (3 * (‖f‖ + 1)) := by
          have := hN N le_rfl
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
        calc ‖f‖ * M.nu.real (T N)
            ≤ (‖f‖ + 1) * M.nu.real (T N) :=
              mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
          _ < (‖f‖ + 1) * (ε / (3 * (‖f‖ + 1))) := mul_lt_mul_of_pos_left h1 hpos_den
          _ = ε / 3 := by field_simp [hpos_den.ne']
      have hev_fin : ∀ᶠ n in atTop, ∀ k ∈ Finset.range N,
          |(∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) -
            (∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu)| <
              ε / (3 * ((N : ℝ) + 1)) := by
        refine (eventually_all_finset _).2 fun k _ ↦ ?_
        obtain ⟨M_k, hM_k⟩ := Metric.tendsto_atTop.1 (hTend k) (ε / (3 * ((N : ℝ) + 1)))
          (by positivity)
        exact eventually_atTop.2 ⟨M_k, fun n hn ↦ by simpa [Real.dist_eq] using hM_k n hn⟩
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev_fin
      refine ⟨M₀, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, hsum_part (ξs n) (hξs_mem n).1 N, hsum_part ξ hξ N]
      have hsplit_sum :
          ((∑ k ∈ Finset.range N, ∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) +
            ∫ v, (T N).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) -
          ((∑ k ∈ Finset.range N, ∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu) +
            ∫ v, (T N).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu) =
          (∑ k ∈ Finset.range N,
            ((∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) -
              (∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu))) +
          ((∫ v, (T N).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) -
            (∫ v, (T N).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu)) := by
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      rw [hsplit_sum]
      have hfin_bound :
          |∑ k ∈ Finset.range N,
            ((∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) -
              (∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu))| ≤
          ε / 3 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsum_le :
            ∑ k ∈ Finset.range N,
              |(∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) -
                (∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu)| ≤
            ∑ _k ∈ Finset.range N, ε / (3 * ((N : ℝ) + 1)) :=
          Finset.sum_le_sum fun k hk ↦ (hM₀ n hn k hk).le
        refine hsum_le.trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (N : ℝ) * (ε / (3 * ((N : ℝ) + 1)))
            ≤ ((N : ℝ) + 1) * (ε / (3 * ((N : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε / 3 := by
              have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
              rw [← mul_div_assoc, mul_comm 3 _, mul_div_mul_left _ _ hN1]
      have htail1 := hint_bound (ξs n) (hξs_mem n).1 (T N) (hTm N)
      have htail2 := hint_bound ξ hξ (T N) (hTm N)
      have htri1 := abs_add_le
        (∑ k ∈ Finset.range N,
          ((∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) -
            (∫ v, (A_seq k).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu)))
        ((∫ v, (T N).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu) -
          (∫ v, (T N).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu))
      have htri2 := abs_sub
        (∫ v, (T N).indicator (fun _ ↦ ∫ x, f x ∂(ξs n v)) v ∂M.nu)
        (∫ v, (T N).indicator (fun _ ↦ ∫ x, f x ∂(ξ v)) v ∂M.nu)
      linarith
  simpa only [hS_img] using h_ind S_ev hS_meas

end NarrowApproximation

/-! ### 3. Clamped Smoothing, Equicontinuity, and Narrow Pairing Helpers -/

section SmoothingAndNarrowHelpers

/-- Continuous clamping of `x : ℝ` onto `M.EX = [xLo, xHi]`. -/
def exClamp (M : ContinuousKyleModel) (x : ℝ) : ℝ :=
  max (M.xLo : ℝ) (min (M.xHi : ℝ) x)

lemma continuous_exClamp (M : ContinuousKyleModel) : Continuous (exClamp M) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma exClamp_mem_EX (M : ContinuousKyleModel) (x : ℝ) : exClamp M x ∈ M.EX := by
  have hlo : (M.xLo : ℝ) ≤ (M.xHi : ℝ) := by exact_mod_cast (M.xLo_neg.trans M.xHi_pos).le
  exact ⟨le_max_left _ _, max_le hlo (min_le_left _ _)⟩

lemma exClamp_eq_self {M : ContinuousKyleModel} {x : ℝ} (hx : x ∈ M.EX) :
    exClamp M x = x := by
  dsimp [exClamp]
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma abs_exClamp_le (M : ContinuousKyleModel) (x : ℝ) : |exClamp M x| ≤ M.exAbsBound :=
  M.abs_le_exAbsBound (exClamp_mem_EX M x)

namespace ContinuousKyleModel

variable (M : ContinuousKyleModel)

/-- **Noise-smoothing equicontinuity**: because `M.zeta ≪ volume`, for any uniformly bounded
measurable family `G : ι → ℝ → ℝ` and bounded continuous `c : ℝ → ℝ`, the smoothed functions
`x ↦ c x * ∫ z, G i (exClamp M x + z) ∂M.zeta` are equicontinuous on `ℝ`. -/
lemma equicontinuous_zeta_smooth_mul {ι : Type*}
    (c : ℝ → ℝ) (hc_cont : Continuous c) {C : ℝ} (hc_bd : ∀ x, |c x| ≤ C)
    (G : ι → ℝ → ℝ) (hG_meas : ∀ i, Measurable (G i)) {B : ℝ} (hG_bd : ∀ i y, |G i y| ≤ B) :
    Equicontinuous (fun i x ↦ c x * ∫ z, G i (exClamp M x + z) ∂M.zeta) := by
  let g : ℝ → ℝ := fun z ↦ (M.zeta.rnDeriv volume z).toReal
  have hg_int : Integrable g volume := M.zeta.integrable_toReal_rnDeriv
  let C' : ℝ := max C 0
  let B' : ℝ := max B 0
  have hC' : ∀ x, |c x| ≤ C' := fun x ↦ (hc_bd x).trans (le_max_left _ _)
  have hB' : ∀ i y, |G i y| ≤ B' := fun i y ↦ (hG_bd i y).trans (le_max_left _ _)
  have hC'_nn : 0 ≤ C' := le_max_right _ _
  have hint_z : ∀ i x, Integrable (fun y ↦ g (y - exClamp M x) * G i y) volume := fun i x ↦ by
    have hgs : Integrable (fun y ↦ g (y - exClamp M x)) volume := by
      simpa only [sub_eq_add_neg] using hg_int.comp_add_right (-exClamp M x)
    refine (hgs.norm.const_mul B').mono'
      (hgs.aestronglyMeasurable.mul (hG_meas i).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_comm B']
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hB' i y))
      ENNReal.toReal_nonneg
  have h_eq_shift : ∀ i x,
      (∫ z, G i (exClamp M x + z) ∂M.zeta) =
        ∫ y, g (y - exClamp M x) * G i y ∂volume := fun i x ↦ by
    rw [← integral_toReal_rnDeriv_mul M.zeta_ac]
    symm
    calc ∫ y, g (y - exClamp M x) * G i y ∂volume
        = ∫ z, g ((z + exClamp M x) - exClamp M x) * G i (z + exClamp M x) ∂volume :=
          (integral_add_right_eq_self (fun y ↦ g (y - exClamp M x) * G i y) (exClamp M x)).symm
      _ = ∫ z, g z * G i (exClamp M x + z) ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          simp only [add_sub_cancel_right, add_comm]
  have hI_bd : ∀ i x, |∫ z, G i (exClamp M x + z) ∂M.zeta| ≤ B' := fun i x ↦
    (Real.norm_eq_abs _).symm.trans_le
      ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun z ↦
        (Real.norm_eq_abs _).trans_le (hB' i (exClamp M x + z)))).trans_eq (by simp [Measure.real]))
  intro x₀ U hU
  obtain ⟨ε, hε, hUε⟩ := Metric.mem_uniformity_dist.1 hU
  let δ : ℝ → ℝ := fun x ↦
    C' * (B' * ∫ y, ‖g (y - exClamp M x) - g (y - exClamp M x₀)‖ ∂volume) + |c x - c x₀| * B'
  have hcont_trans :
      Continuous (fun x ↦ ∫ y, ‖g (y - exClamp M x) - g (y - exClamp M x₀)‖ ∂volume) :=
    (hg_int.continuous_integral_norm_translate_sub (exClamp M x₀)).comp (continuous_exClamp M)
  have hcont_δ : Continuous δ :=
    (continuous_const.mul (continuous_const.mul hcont_trans)).add
      ((hc_cont.sub continuous_const).abs.mul continuous_const)
  have hδ₀ : δ x₀ = 0 := by simp [δ]
  have hnhds : {x : ℝ | δ x < ε} ∈ 𝓝 x₀ :=
    hcont_δ.continuousAt.eventually (Iio_mem_nhds (hδ₀.symm ▸ hε))
  refine mem_of_superset hnhds fun x hx i ↦ hUε ?_
  rw [Real.dist_eq]
  have hdiff_I : |(∫ z, G i (exClamp M x₀ + z) ∂M.zeta) -
      (∫ z, G i (exClamp M x + z) ∂M.zeta)| ≤
      B' * ∫ y, ‖g (y - exClamp M x) - g (y - exClamp M x₀)‖ ∂volume := by
    rw [h_eq_shift i x₀, h_eq_shift i x, ← integral_sub (hint_z i x₀) (hint_z i x)]
    have hnorm : |∫ y, (g (y - exClamp M x₀) * G i y - g (y - exClamp M x) * G i y) ∂volume| ≤
        ∫ y, ‖g (y - exClamp M x₀) * G i y - g (y - exClamp M x) * G i y‖ ∂volume :=
      (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    refine hnorm.trans ?_
    have h1 : Integrable (fun y ↦ g (y - exClamp M x) - g (y - exClamp M x₀)) volume :=
      ((hg_int.comp_add_right (-exClamp M x)).sub
        (hg_int.comp_add_right (-exClamp M x₀))).congr
        (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply, sub_eq_add_neg])
    have hint_norm : Integrable (fun y ↦ B' * ‖g (y - exClamp M x) - g (y - exClamp M x₀)‖)
        volume := h1.norm.const_mul B'
    calc ∫ y, ‖g (y - exClamp M x₀) * G i y - g (y - exClamp M x) * G i y‖ ∂volume
        ≤ ∫ y, B' * ‖g (y - exClamp M x) - g (y - exClamp M x₀)‖ ∂volume := by
          refine integral_mono (((hint_z i x₀).sub (hint_z i x)).norm) hint_norm fun y ↦ ?_
          rw [← sub_mul, norm_mul, norm_sub_rev, mul_comm, Real.norm_eq_abs (G i y)]
          exact mul_le_mul_of_nonneg_right (hB' i y) (norm_nonneg _)
      _ = B' * ∫ y, ‖g (y - exClamp M x) - g (y - exClamp M x₀)‖ ∂volume :=
          integral_const_mul _ _
  have hsplit :
      c x₀ * (∫ z, G i (exClamp M x₀ + z) ∂M.zeta) -
        c x * (∫ z, G i (exClamp M x + z) ∂M.zeta) =
      c x * ((∫ z, G i (exClamp M x₀ + z) ∂M.zeta) - (∫ z, G i (exClamp M x + z) ∂M.zeta)) +
        (c x₀ - c x) * (∫ z, G i (exClamp M x₀ + z) ∂M.zeta) := by ring
  rw [hsplit]
  have h1 : |c x * ((∫ z, G i (exClamp M x₀ + z) ∂M.zeta) -
      (∫ z, G i (exClamp M x + z) ∂M.zeta))| ≤
      C' * (B' * ∫ y, ‖g (y - exClamp M x) - g (y - exClamp M x₀)‖ ∂volume) := by
    rw [abs_mul]
    exact mul_le_mul (hC' x) hdiff_I (abs_nonneg _) hC'_nn
  have h2 : |(c x₀ - c x) * (∫ z, G i (exClamp M x₀ + z) ∂M.zeta)| ≤ |c x - c x₀| * B' := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hI_bd i x₀) (abs_nonneg _)
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_lt hx

/-- Second marginal probability measure `(M.nu ⊗ₘ η.toKernel).snd` on `ℝ` induced by a continuous
insider strategy `η`. -/
def sndProbMeasure {η : ℝ → Measure ℝ} (hη : M.IsContinuousStrategy η) : ProbabilityMeasure ℝ :=
  ⟨(Measure.compProd M.nu hη.1.toKernel).snd, by
    have : ProbabilityTheory.IsMarkovKernel hη.1.toKernel := hη.1.isMarkovKernel_toKernel
    infer_instance⟩

lemma integral_sndProbMeasure {η : ℝ → Measure ℝ} (hη : M.IsContinuousStrategy η)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hφ_bd : ∀ x, |φ x| ≤ B) :
    (∫ x, φ x ∂(M.sndProbMeasure hη : Measure ℝ)) =
      ∫ v, (∫ x, φ x ∂(η v)) ∂M.nu := by
  have : ProbabilityTheory.IsMarkovKernel hη.1.toKernel := hη.1.isMarkovKernel_toKernel
  have hφ_int : Integrable (fun p : ℝ × ℝ ↦ φ p.2) (Measure.compProd M.nu hη.1.toKernel) :=
    Integrable.of_bound (hφ.comp measurable_snd).aestronglyMeasurable (max B 0)
      (Eventually.of_forall fun p ↦
        (Real.norm_eq_abs _).trans_le ((hφ_bd p.2).trans (le_max_left B 0)))
  dsimp [sndProbMeasure]
  rw [Measure.snd, integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable,
    Measure.integral_compProd hφ_int]
  rfl

lemma tendsto_sndProbMeasure_of_narrow
    {ξs : ℕ → ℝ → Measure ℝ} {ξ : ℝ → Measure ℝ}
    (hξs : ∀ n, M.IsContinuousStrategy (ξs n)) (hξ : M.IsContinuousStrategy ξ)
    (hNarrow : M.NarrowTendsto ξs ξ) :
    Tendsto (fun n ↦ M.sndProbMeasure (hξs n)) atTop (𝓝 (M.sndProbMeasure hξ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h_eq (η : ℝ → Measure ℝ) (hη : M.IsContinuousStrategy η) :
      (∫ x, f x ∂(M.sndProbMeasure hη : Measure ℝ)) =
        ∫ v, contEV.indicator (fun _ ↦ ∫ x, f x ∂(η v)) v ∂M.nu := by
    rw [M.integral_sndProbMeasure hη f.continuous.measurable (fun x ↦ f.norm_coe_le_norm x)]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
    simp only [Set.mem_compl_iff, not_not] at hv
    rw [Set.indicator_of_mem hv]
  simp_rw [h_eq _ (hξs _), h_eq _ hξ]
  exact hNarrow contEV measurableSet_Icc Set.Subset.rfl f

/-- Narrow convergence preserves bilinear integrals `∫ v, ψ v * (∫ x, φ x ∂(ξₙ v)) ∂ν` for any
bounded measurable `ψ` on `E_V` and continuous bounded-on-`E_X` `φ`. -/
lemma tendsto_narrow_fst_mul_snd
    {ξs : ℕ → ℝ → Measure ℝ} {ξ : ℝ → Measure ℝ}
    (hξs : ∀ n, M.IsContinuousStrategy (ξs n)) (hξ : M.IsContinuousStrategy ξ)
    (hNarrow : M.NarrowTendsto ξs ξ)
    (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ) {C : ℝ} (hψ_bd : ∀ v ∈ contEV, |ψ v| ≤ C)
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ) {B : ℝ} (hφ_bd : ∀ x ∈ M.EX, |φ x| ≤ B) :
    Tendsto (fun n ↦ ∫ v, ψ v * (∫ x, φ x ∂(ξs n v)) ∂M.nu)
      atTop (𝓝 (∫ v, ψ v * (∫ x, φ x ∂(ξ v)) ∂M.nu)) := by
  let C' := max C 0
  let B' := max B 0
  have hB'_pos : 0 < B' + 1 := by positivity
  let φ_b : ℝ →ᵇ ℝ :=
    { toFun := fun x ↦ φ (exClamp M x)
      continuous_toFun := hφ_cont.comp (continuous_exClamp M)
      map_bounded' := ⟨2 * B', fun x y ↦ by
        rw [Real.dist_eq]
        have hx := (hφ_bd _ (exClamp_mem_EX M x)).trans (le_max_left B 0)
        have hy := (hφ_bd _ (exClamp_mem_EX M y)).trans (le_max_left B 0)
        exact (abs_sub _ _).trans (by linarith)⟩ }
  have hφ_b_bd : ∀ x, |φ_b x| ≤ B' := fun x ↦ (hφ_bd _ (exClamp_mem_EX M x)).trans (le_max_left _ _)
  have hφ_eq (η : ℝ → Measure ℝ) (hη : M.IsContinuousStrategy η) (v : ℝ) :
      (∫ x, φ x ∂(η v)) = ∫ x, φ_b x ∂(η v) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (hη.2 v)] with x hx
    simp only [Set.mem_compl_iff, not_not] at hx
    exact congrArg φ (exClamp_eq_self hx).symm
  simp_rw [hφ_eq _ (hξs _), hφ_eq _ hξ]
  have hint_prod : ∀ (ψ₀ : ℝ → ℝ) (hψ₀_m : Measurable ψ₀) (C₀ : ℝ)
      (hψ₀_bd : ∀ v ∈ contEV, |ψ₀ v| ≤ C₀)
      (η : ℝ → Measure ℝ) (hη : M.IsContinuousStrategy η),
      Integrable (fun v ↦ ψ₀ v * (∫ x, φ_b x ∂(η v))) M.nu := by
    intro ψ₀ hψ₀_m C₀ hψ₀_bd η hη
    have hsm : StronglyMeasurable (fun v ↦ ∫ x, φ_b x ∂(η v)) := by
      simpa only [youngPairing_apply] using
        hη.1.stronglyMeasurable_youngPairing φ_b.continuous.stronglyMeasurable
    refine (integrable_const (max C₀ 0 * B')).mono'
      (hψ₀_m.aestronglyMeasurable.mul hsm.aestronglyMeasurable) ?_
    filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
    simp only [Set.mem_compl_iff, not_not] at hv
    have := hη.1.isProbabilityMeasure v
    have h1 := (hψ₀_bd v hv).trans (le_max_left C₀ 0)
    have h2 : |∫ x, φ_b x ∂(η v)| ≤ B' :=
      (Real.norm_eq_abs _).symm.trans_le
        ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
          (Real.norm_eq_abs _).trans_le (hφ_b_bd x))).trans_eq (by simp [Measure.real]))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right C₀ 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (3 * (B' + 1)))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_lt : 1 / (2 : ℝ) ^ K < ε / (3 * (B' + 1)) := by
    simpa only [one_div, inv_pow] using hK
  let ψ_K : ℝ → ℝ := fun v ↦ dyadicFloor K (ψ v)
  have hψ_K_meas : Measurable ψ_K := (measurable_dyadicFloor K).comp hψ_meas
  have hψ_K_diff : ∀ v ∈ contEV, |ψ v - ψ_K v| ≤ 1 / (2 : ℝ) ^ K := fun v _ ↦ by
    rw [abs_sub_comm]; exact abs_dyadicFloor_sub_le K (ψ v)
  let N_bnd : ℤ := ⌈C' * (2 : ℝ) ^ K⌉ + 1
  let J : Finset ℤ := Finset.Icc (-N_bnd) N_bnd
  let A_j : ℤ → Set ℝ := fun j ↦ contEV ∩ ψ_K ⁻¹' {((j : ℝ) / (2 : ℝ) ^ K)}
  have hA_jm : ∀ j : ℤ, MeasurableSet (A_j j) := fun j ↦
    measurableSet_Icc.inter (hψ_K_meas (measurableSet_singleton _))
  have hA_jsub : ∀ j : ℤ, A_j j ⊆ contEV := fun _ ↦ Set.inter_subset_left
  have h_step_lim :
      Tendsto (fun n ↦ ∫ v, ψ_K v * (∫ x, φ_b x ∂(ξs n v)) ∂M.nu)
        atTop (𝓝 (∫ v, ψ_K v * (∫ x, φ_b x ∂(ξ v)) ∂M.nu)) := by
    have h_decomp (η : ℝ → Measure ℝ) (hη : M.IsContinuousStrategy η) :
        (∫ v, ψ_K v * (∫ x, φ_b x ∂(η v)) ∂M.nu) =
          ∑ j ∈ J, ((j : ℝ) / (2 : ℝ) ^ K) *
            ∫ v, (A_j j).indicator (fun _ ↦ ∫ x, φ_b x ∂(η v)) v ∂M.nu := by
      have h_ae : (fun v ↦ ψ_K v * (∫ x, φ_b x ∂(η v))) =ᵐ[M.nu]
          fun v ↦ ∑ j ∈ J, ((j : ℝ) / (2 : ℝ) ^ K) *
            (A_j j).indicator (fun _ ↦ ∫ x, φ_b x ∂(η v)) v := by
        filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
        simp only [Set.mem_compl_iff, not_not] at hv
        let j₀ : ℤ := ⌊(2 : ℝ) ^ K * ψ v⌋
        have hj₀_eq : ψ_K v = (j₀ : ℝ) / (2 : ℝ) ^ K := rfl
        have hj₀_mem : j₀ ∈ J := by
          have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
          have hbd := abs_le.1 ((hψ_bd v hv).trans (le_max_left C 0))
          have hlo : -N_bnd ≤ j₀ := by
            refine Int.le_floor.2 ?_
            have h1 : -(C' * (2 : ℝ) ^ K) - 1 < (2 : ℝ) ^ K * ψ v := by nlinarith
            have h2 : ((-N_bnd : ℤ) : ℝ) ≤ -(C' * (2 : ℝ) ^ K) - 1 := by
              dsimp [N_bnd]; push_cast; linarith [Int.le_ceil (C' * (2 : ℝ) ^ K)]
            exact h2.trans h1.le
          have hhi : j₀ ≤ N_bnd := by
            refine Int.floor_le_iff.2 ?_
            have h1 : (2 : ℝ) ^ K * ψ v ≤ C' * (2 : ℝ) ^ K := by nlinarith
            have h2 : C' * (2 : ℝ) ^ K < (N_bnd : ℝ) + 1 := by
              dsimp [N_bnd]; push_cast; linarith [Int.le_ceil (C' * (2 : ℝ) ^ K)]
            exact h1.trans_lt h2
          exact Finset.mem_Icc.2 ⟨hlo, hhi⟩
        rw [Finset.sum_eq_single j₀]
        · have hv_mem : v ∈ A_j j₀ := ⟨hv, hj₀_eq⟩
          rw [Set.indicator_of_mem hv_mem, hj₀_eq]
        · intro j _ hj
          have hv_n : v ∉ A_j j := fun hmem ↦ by
            have heq : (j : ℝ) / (2 : ℝ) ^ K = (j₀ : ℝ) / (2 : ℝ) ^ K :=
              hmem.2.symm.trans hj₀_eq
            have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
            rw [div_left_inj₀ h2K.ne', Int.cast_inj] at heq
            exact hj heq
          rw [Set.indicator_of_notMem hv_n, mul_zero]
        · intro hn; exact absurd hj₀_mem hn
      rw [integral_congr_ae h_ae]
      have h_int_j : ∀ j ∈ J, Integrable
          (fun v ↦ ((j : ℝ) / (2 : ℝ) ^ K) *
            (A_j j).indicator (fun _ ↦ ∫ x, φ_b x ∂(η v)) v) M.nu := fun j _ ↦
        ((integrable_youngPairing_of_bound M.nu hη.1 φ_b.continuous.stronglyMeasurable
          hφ_b_bd).indicator (hA_jm j)).const_mul _
      rw [integral_finsetSum J h_int_j]
      refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    simp_rw [h_decomp _ (hξs _), h_decomp _ hξ]
    induction J using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (tendsto_const_nhds.mul (hNarrow (A_j a) (hA_jm a) (hA_jsub a) φ_b)).add ih
  have h_approx (η : ℝ → Measure ℝ) (hη : M.IsContinuousStrategy η) :
      |(∫ v, ψ v * (∫ x, φ_b x ∂(η v)) ∂M.nu) -
        (∫ v, ψ_K v * (∫ x, φ_b x ∂(η v)) ∂M.nu)| ≤ (1 / (2 : ℝ) ^ K) * B' := by
    have hψ_K_bd : ∀ v ∈ contEV, |ψ_K v| ≤ C' + 1 := fun v hv ↦ by
      have h1 := hψ_K_diff v hv
      have h2 := (hψ_bd v hv).trans (le_max_left C 0)
      have hpow1 : 1 / (2 : ℝ) ^ K ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      linarith [abs_sub_abs_le_abs_sub (ψ_K v) (ψ v), abs_sub_comm (ψ v) (ψ_K v)]
    have hint1 := hint_prod ψ hψ_meas C hψ_bd η hη
    have hint2 := hint_prod ψ_K hψ_K_meas (C' + 1) hψ_K_bd η hη
    rw [← integral_sub hint1 hint2]
    refine (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans ?_)
    have h_le_ae : (fun v ↦ ‖ψ v * (∫ x, φ_b x ∂(η v)) - ψ_K v * (∫ x, φ_b x ∂(η v))‖) ≤ᵐ[M.nu]
        fun _ ↦ (1 / (2 : ℝ) ^ K) * B' := by
      filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
      simp only [Set.mem_compl_iff, not_not] at hv
      have := hη.1.isProbabilityMeasure v
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      have h2 : |∫ x, φ_b x ∂(η v)| ≤ B' :=
        (Real.norm_eq_abs _).symm.trans_le
          ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
            (Real.norm_eq_abs _).trans_le (hφ_b_bd x))).trans_eq (by simp))
      exact mul_le_mul (hψ_K_diff v hv) h2 (abs_nonneg _) (by positivity)
    exact (integral_mono_ae (hint1.sub hint2).norm (integrable_const _) h_le_ae).trans_eq
      (by simp)
  have h_err : (1 / (2 : ℝ) ^ K) * B' < ε / 3 := by
    calc (1 / (2 : ℝ) ^ K) * B' ≤ (1 / (2 : ℝ) ^ K) * (B' + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < (ε / (3 * (B' + 1))) * (B' + 1) := mul_lt_mul_of_pos_right hpow_lt hB'_pos
      _ = ε / 3 := by field_simp [hB'_pos.ne']
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h_step_lim (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmid := hN n hn
  rw [Real.dist_eq] at hmid ⊢
  have h1 := h_approx (ξs n) (hξs n)
  have h2 := h_approx ξ hξ
  have hsplit :
      (∫ v, ψ v * (∫ x, φ_b x ∂(ξs n v)) ∂M.nu) - (∫ v, ψ v * (∫ x, φ_b x ∂(ξ v)) ∂M.nu) =
      ((∫ v, ψ v * (∫ x, φ_b x ∂(ξs n v)) ∂M.nu) -
        (∫ v, ψ_K v * (∫ x, φ_b x ∂(ξs n v)) ∂M.nu)) +
      ((∫ v, ψ_K v * (∫ x, φ_b x ∂(ξs n v)) ∂M.nu) -
        (∫ v, ψ_K v * (∫ x, φ_b x ∂(ξ v)) ∂M.nu)) +
      ((∫ v, ψ_K v * (∫ x, φ_b x ∂(ξ v)) ∂M.nu) -
        (∫ v, ψ v * (∫ x, φ_b x ∂(ξ v)) ∂M.nu)) := by ring
  rw [hsplit]
  calc
    |_ + _ + _| ≤ |_| + |_| + |_| := abs_add_three _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm (∫ v, ψ_K v * (∫ x, φ_b x ∂(ξ v)) ∂M.nu)]
        linarith
    _ = ε := by ring

end ContinuousKyleModel

end SmoothingAndNarrowHelpers

/-! ### 4. Convergence of Utilities -/

section ConvergenceUtilities

lemma ae_tendsto_zeta_shift (M : ContinuousKyleModel)
    {F : ℕ → ℝ → ℝ} {S : ℝ → ℝ}
    (hF_conv : ∀ᵐ y ∂(volume.restrict M.EY), Tendsto (fun n ↦ F n y) atTop (𝓝 (S y)))
    (x₀ : ℝ) (hx₀ : x₀ ∈ M.EX) :
    ∀ᵐ z ∂M.zeta, Tendsto (fun n ↦ F n (x₀ + z)) atTop (𝓝 (S (x₀ + z))) := by
  let N₀ : Set ℝ := {y | ¬ Tendsto (fun n ↦ F n y) atTop (𝓝 (S y))}
  have hN₀ : volume.restrict M.EY N₀ = 0 := ae_iff.1 hF_conv
  obtain ⟨N₁, hN₀N₁, hN₁_meas, hN₁_zero⟩ := exists_measurable_superset_of_null hN₀
  let B₁ : Set ℝ := N₁ ∩ M.EY
  have hB₁_meas : MeasurableSet B₁ := hN₁_meas.inter M.measurableSet_EY
  have hB₁_vol : volume B₁ = 0 := by rwa [Measure.restrict_apply hN₁_meas] at hN₁_zero
  have hpre_vol : volume ((fun z ↦ z + x₀) ⁻¹' B₁) = 0 := by
    rw [(measurePreserving_add_right volume x₀).measure_preimage hB₁_meas.nullMeasurableSet,
      hB₁_vol]
  have hpre_zeta : M.zeta ((fun z ↦ x₀ + z) ⁻¹' B₁) = 0 := by
    have h_eq : (fun z ↦ x₀ + z) ⁻¹' B₁ = (fun z ↦ z + x₀) ⁻¹' B₁ := by ext z; simp [add_comm]
    rw [h_eq]; exact M.zeta_ac hpre_vol
  refine ae_iff.2 (measure_mono_null ?_ (measure_union_null M.zeta_support hpre_zeta))
  intro z hz
  by_cases hzEZ : z ∈ contEZ
  · exact Or.inr ⟨hN₀N₁ hz, M.add_mem_EY hx₀ hzEZ⟩
  · exact Or.inl hzEZ

namespace ContinuousKyleModel

variable (M : ContinuousKyleModel)

private lemma abs_exClamp_mul_integral_le {g : ℝ → ℝ} (hg : ∀ y, g y ∈ contEV) (x : ℝ) :
    |exClamp M x * ∫ z, g (exClamp M x + z) ∂M.zeta| ≤ M.exAbsBound := by
  rw [abs_mul]
  refine (mul_le_mul (abs_exClamp_le M x) ?_ (abs_nonneg _) M.exAbsBound_nonneg).trans_eq
    (mul_one _)
  exact (Real.norm_eq_abs _).symm.trans_le
    ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun z ↦
      (Real.norm_eq_abs _).trans_le
        (abs_le.2 ⟨by linarith [(hg (exClamp M x + z)).1],
          (hg (exClamp M x + z)).2⟩))).trans_eq (by simp))

private lemma discExpectedUtility_split (k : ℕ)
    {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ)
    {S : ℝ → ℝ} (hS : IsContinuousPrice S) :
    M.discExpectedUtility k ξ S =
      (∫ v, dyadicFloor k v * (∫ x, exClamp M x ∂(ξ v)) ∂M.nu) -
      (∫ v, (∫ x, exClamp M x * (∫ z, S (exClamp M x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu) := by
  let fS : ℝ → ℝ := fun x ↦ exClamp M x * ∫ z, S (exClamp M x + z) ∂M.zeta
  have hfS_cont : Continuous fS :=
    (M.equicontinuous_zeta_smooth_mul (exClamp M) (continuous_exClamp M)
      (abs_exClamp_le M) (fun _ : Unit ↦ S) (fun _ ↦ hS.1)
      (fun _ y ↦ abs_le.2 ⟨by linarith [(hS.2 y).1], (hS.2 y).2⟩)).continuous ()
  have hfS_bd : ∀ x, |fS x| ≤ M.exAbsBound := fun x ↦ M.abs_exClamp_mul_integral_le hS.2 x
  have h_inner_eq : ∀ v x, x ∈ M.EX →
      (∫ z, x * (dyadicFloor k v - S (x + z)) ∂M.zeta) =
        dyadicFloor k v * exClamp M x - fS x := fun v x hx ↦ by
    have h1 : Integrable (fun _ : ℝ ↦ x * dyadicFloor k v) M.zeta := integrable_const _
    have h2 : Integrable (fun z ↦ x * S (x + z)) M.zeta :=
      (integrable_const (|x|)).mono'
        ((measurable_const.mul (hS.1.comp (measurable_const.add measurable_id))
          ).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left
            (abs_le.2 ⟨by linarith [(hS.2 (x + z)).1], (hS.2 (x + z)).2⟩)
            (abs_nonneg _)).trans_eq (mul_one _))
    have hsub : (fun z ↦ x * (dyadicFloor k v - S (x + z))) =
        fun z ↦ x * dyadicFloor k v - x * S (x + z) := funext fun z ↦ by ring
    rw [hsub, integral_sub h1 h2, integral_const, smul_eq_mul, probReal_univ,
      one_mul, integral_const_mul, exClamp_eq_self hx]
    dsimp [fS]; rw [exClamp_eq_self hx]; ring
  have h_mid_eq : ∀ v,
      (∫ x, (∫ z, x * (dyadicFloor k v - S (x + z)) ∂M.zeta) ∂(ξ v)) =
        dyadicFloor k v * (∫ x, exClamp M x ∂(ξ v)) - ∫ x, fS x ∂(ξ v) := fun v ↦ by
    have := hξ.1.isProbabilityMeasure v
    have hae : (fun x ↦ ∫ z, x * (dyadicFloor k v - S (x + z)) ∂M.zeta) =ᵐ[ξ v]
        fun x ↦ dyadicFloor k v * exClamp M x - fS x := by
      filter_upwards [compl_mem_ae_iff.2 (hξ.2 v)] with x hx
      simp only [Set.mem_compl_iff, not_not] at hx
      exact h_inner_eq v x hx
    have h1 : Integrable (fun x ↦ dyadicFloor k v * exClamp M x) (ξ v) :=
      (integrable_const (|dyadicFloor k v| * M.exAbsBound)).mono'
        ((continuous_const.mul (continuous_exClamp M)).measurable.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_exClamp_le M x) (abs_nonneg _))
    have h2 : Integrable fS (ξ v) :=
      (integrable_const M.exAbsBound).mono' hfS_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hfS_bd x))
    rw [integral_congr_ae hae, integral_sub h1 h2, integral_const_mul]
  have h_out1 : Integrable (fun v ↦ dyadicFloor k v * (∫ x, exClamp M x ∂(ξ v))) M.nu := by
    have hsm : StronglyMeasurable (fun v ↦ ∫ x, exClamp M x ∂(ξ v)) := by
      simpa only [youngPairing_apply] using
        hξ.1.stronglyMeasurable_youngPairing (continuous_exClamp M).stronglyMeasurable
    refine (integrable_const M.exAbsBound).mono'
      ((measurable_dyadicFloor k).aestronglyMeasurable.mul hsm.aestronglyMeasurable) ?_
    filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
    simp only [Set.mem_compl_iff, not_not] at hv
    have := hξ.1.isProbabilityMeasure v
    have hfl : |dyadicFloor k v| ≤ 1 := by
      have hm := dyadicFloor_mem_contEV (n := k) hv
      exact abs_le.2 ⟨by linarith [hm.1], hm.2⟩
    have hx : |∫ x, exClamp M x ∂(ξ v)| ≤ M.exAbsBound :=
      (Real.norm_eq_abs _).symm.trans_le
        ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
          (Real.norm_eq_abs _).trans_le (abs_exClamp_le M x))).trans_eq (by simp))
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hfl hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_out2 : Integrable (fun v ↦ ∫ x, fS x ∂(ξ v)) M.nu :=
    integrable_youngPairing_of_bound M.nu hξ.1 hfS_cont.stronglyMeasurable hfS_bd
  rw [M.discExpectedUtility_def]
  simp_rw [h_mid_eq]
  exact integral_sub h_out1 h_out2

private lemma contExpectedUtility_split
    {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ)
    {S : ℝ → ℝ} (hS : IsContinuousPrice S) :
    M.contExpectedUtility ξ S =
      (∫ v, v * (∫ x, exClamp M x ∂(ξ v)) ∂M.nu) -
      (∫ v, (∫ x, exClamp M x * (∫ z, S (exClamp M x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu) := by
  let fS : ℝ → ℝ := fun x ↦ exClamp M x * ∫ z, S (exClamp M x + z) ∂M.zeta
  have hfS_cont : Continuous fS :=
    (M.equicontinuous_zeta_smooth_mul (exClamp M) (continuous_exClamp M)
      (abs_exClamp_le M) (fun _ : Unit ↦ S) (fun _ ↦ hS.1)
      (fun _ y ↦ abs_le.2 ⟨by linarith [(hS.2 y).1], (hS.2 y).2⟩)).continuous ()
  have hfS_bd : ∀ x, |fS x| ≤ M.exAbsBound := fun x ↦ M.abs_exClamp_mul_integral_le hS.2 x
  have h_inner_eq : ∀ v x, x ∈ M.EX →
      (∫ z, (v - S (x + z)) * x ∂M.zeta) = v * exClamp M x - fS x := fun v x hx ↦ by
    have h1 : Integrable (fun _ : ℝ ↦ v * x) M.zeta := integrable_const _
    have h2 : Integrable (fun z ↦ S (x + z) * x) M.zeta :=
      (integrable_const (|x|)).mono'
        (((hS.1.comp (measurable_const.add measurable_id)).mul_const x).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_right
            (abs_le.2 ⟨by linarith [(hS.2 (x + z)).1], (hS.2 (x + z)).2⟩)
            (abs_nonneg _)).trans_eq (one_mul _))
    have hsub : (fun z ↦ (v - S (x + z)) * x) = fun z ↦ v * x - S (x + z) * x :=
      funext fun z ↦ by ring
    rw [hsub, integral_sub h1 h2, integral_const, smul_eq_mul, probReal_univ,
      one_mul, integral_mul_const, exClamp_eq_self hx]
    dsimp [fS]; rw [exClamp_eq_self hx]; ring
  have h_mid_eq : ∀ v,
      (∫ x, (∫ z, (v - S (x + z)) * x ∂M.zeta) ∂(ξ v)) =
        v * (∫ x, exClamp M x ∂(ξ v)) - ∫ x, fS x ∂(ξ v) := fun v ↦ by
    have := hξ.1.isProbabilityMeasure v
    have hae : (fun x ↦ ∫ z, (v - S (x + z)) * x ∂M.zeta) =ᵐ[ξ v]
        fun x ↦ v * exClamp M x - fS x := by
      filter_upwards [compl_mem_ae_iff.2 (hξ.2 v)] with x hx
      simp only [Set.mem_compl_iff, not_not] at hx
      exact h_inner_eq v x hx
    have h1 : Integrable (fun x ↦ v * exClamp M x) (ξ v) :=
      (integrable_const (|v| * M.exAbsBound)).mono'
        ((continuous_const.mul (continuous_exClamp M)).measurable.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_exClamp_le M x) (abs_nonneg _))
    have h2 : Integrable fS (ξ v) :=
      (integrable_const M.exAbsBound).mono' hfS_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hfS_bd x))
    rw [integral_congr_ae hae, integral_sub h1 h2, integral_const_mul]
  have h_out1 : Integrable (fun v ↦ v * (∫ x, exClamp M x ∂(ξ v))) M.nu := by
    have hsm : StronglyMeasurable (fun v ↦ ∫ x, exClamp M x ∂(ξ v)) := by
      simpa only [youngPairing_apply] using
        hξ.1.stronglyMeasurable_youngPairing (continuous_exClamp M).stronglyMeasurable
    refine (integrable_const M.exAbsBound).mono'
      (measurable_id.aestronglyMeasurable.mul hsm.aestronglyMeasurable) ?_
    filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
    simp only [Set.mem_compl_iff, not_not] at hv
    have := hξ.1.isProbabilityMeasure v
    have hv1 : |v| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], hv.2⟩
    have hx : |∫ x, exClamp M x ∂(ξ v)| ≤ M.exAbsBound :=
      (Real.norm_eq_abs _).symm.trans_le
        ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
          (Real.norm_eq_abs _).trans_le (abs_exClamp_le M x))).trans_eq (by simp))
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hv1 hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_out2 : Integrable (fun v ↦ ∫ x, fS x ∂(ξ v)) M.nu :=
    integrable_youngPairing_of_bound M.nu hξ.1 hfS_cont.stronglyMeasurable hfS_bd
  rw [M.contExpectedUtility_def]
  simp_rw [h_mid_eq]
  exact integral_sub h_out1 h_out2

end ContinuousKyleModel

open ContinuousKyleModel in
/-- **Convergence of utilities**: along any strictly
monotone subsequence `φ`, narrow convergence `ξs → ξ` together with `volume.restrict M.EY`-a.e.
convergence of forward convex combinations `forwardConvexComb s w Ss → S` implies convergence of the
corresponding forward convex combinations of expected utilities to `M.contExpectedUtility ξ S`. -/
theorem lemma_convergence_utilities (M : ContinuousKyleModel)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ξs : ℕ → ℝ → Measure ℝ} {ξ : ℝ → Measure ℝ}
    (hξs : ∀ k, ξs k ∈ M.XiDisc (φ k)) (hξ : M.IsContinuousStrategy ξ)
    (hNarrow : M.NarrowTendsto ξs ξ)
    {Ss : ℕ → ℝ → ℝ} {S : ℝ → ℝ}
    (hSs : ∀ k, Ss k ∈ M.PriceDisc (φ k)) (hS : IsContinuousPrice S)
    {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : IsForwardConvexWeightSeq s w)
    (hS_conv : ∀ᵐ y ∂(volume.restrict M.EY),
      Tendsto (fun n ↦ forwardConvexComb s w Ss n y) atTop (𝓝 (S y))) :
    Tendsto
      (fun n ↦ forwardConvexComb s w (fun k ↦ M.discExpectedUtility (φ k) (ξs k) (Ss k)) n)
      atTop (𝓝 (M.contExpectedUtility ξ S)) := by
  let u_val : ℕ → ℝ := fun k ↦ ∫ v, dyadicFloor (φ k) v * (∫ x, exClamp M x ∂(ξs k v)) ∂M.nu
  let u_val' : ℕ → ℝ := fun k ↦ ∫ v, v * (∫ x, exClamp M x ∂(ξs k v)) ∂M.nu
  let c_val : ℝ := ∫ v, v * (∫ x, exClamp M x ∂(ξ v)) ∂M.nu
  let u_pr : ℕ → ℝ := fun k ↦
    ∫ v, (∫ x, exClamp M x * (∫ z, Ss k (exClamp M x + z) ∂M.zeta) ∂(ξs k v)) ∂M.nu
  let c_pr : ℝ :=
    ∫ v, (∫ x, exClamp M x * (∫ z, S (exClamp M x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu
  have hsplit_k : (fun k ↦ M.discExpectedUtility (φ k) (ξs k) (Ss k)) = u_val - u_pr := by
    ext k; exact M.discExpectedUtility_split (φ k) (hξs k).1 (hSs k).1
  have hsplit_c : M.contExpectedUtility ξ S = c_val - c_pr := M.contExpectedUtility_split hξ hS
  have hu_val'_lim : Tendsto u_val' atTop (𝓝 c_val) :=
    M.tendsto_narrow_fst_mul_snd (fun k ↦ (hξs k).1) hξ hNarrow
      id measurable_id (C := 1) (fun v hv ↦ abs_le.2 ⟨by dsimp; linarith [hv.1], hv.2⟩)
      (exClamp M) (continuous_exClamp M) (fun x _ ↦ abs_exClamp_le M x)
  have hu_val_diff : Tendsto (fun k ↦ u_val k - u_val' k) atTop (𝓝 0) := by
    have h_int1 : ∀ k, Integrable (fun v ↦ dyadicFloor (φ k) v * (∫ x, exClamp M x ∂(ξs k v)))
        M.nu := fun k ↦ by
      have hsm : StronglyMeasurable (fun v ↦ ∫ x, exClamp M x ∂(ξs k v)) := by
        simpa only [youngPairing_apply] using
          (hξs k).1.1.stronglyMeasurable_youngPairing (continuous_exClamp M).stronglyMeasurable
      refine (integrable_const M.exAbsBound).mono'
        ((measurable_dyadicFloor (φ k)).aestronglyMeasurable.mul hsm.aestronglyMeasurable) ?_
      filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
      simp only [Set.mem_compl_iff, not_not] at hv
      have := (hξs k).1.1.isProbabilityMeasure v
      have hfl := dyadicFloor_mem_contEV (n := φ k) hv
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (abs_le.2 ⟨by linarith [hfl.1], hfl.2⟩) ?_ (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
      exact (Real.norm_eq_abs _).symm.trans_le
        ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
          (Real.norm_eq_abs _).trans_le (abs_exClamp_le M x))).trans_eq (by simp))
    have h_int2 : ∀ k, Integrable (fun v ↦ v * (∫ x, exClamp M x ∂(ξs k v))) M.nu := fun k ↦ by
      have hsm : StronglyMeasurable (fun v ↦ ∫ x, exClamp M x ∂(ξs k v)) := by
        simpa only [youngPairing_apply] using
          (hξs k).1.1.stronglyMeasurable_youngPairing (continuous_exClamp M).stronglyMeasurable
      refine (integrable_const M.exAbsBound).mono'
        (measurable_id.aestronglyMeasurable.mul hsm.aestronglyMeasurable) ?_
      filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
      simp only [Set.mem_compl_iff, not_not] at hv
      have := (hξs k).1.1.isProbabilityMeasure v
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (abs_le.2 ⟨by linarith [hv.1], hv.2⟩) ?_ (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
      exact (Real.norm_eq_abs _).symm.trans_le
        ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
          (Real.norm_eq_abs _).trans_le (abs_exClamp_le M x))).trans_eq (by simp))
    have h_bd : ∀ k, ‖u_val k - u_val' k‖ ≤ M.exAbsBound * (1 / 2 : ℝ) ^ k := fun k ↦ by
      dsimp [u_val, u_val']
      rw [← integral_sub (h_int1 k) (h_int2 k), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h_ae : (fun v ↦ ‖dyadicFloor (φ k) v * (∫ x, exClamp M x ∂(ξs k v)) -
          v * (∫ x, exClamp M x ∂(ξs k v))‖) ≤ᵐ[M.nu]
          fun _ ↦ M.exAbsBound * (1 / 2 : ℝ) ^ k := by
        filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v _
        have := (hξs k).1.1.isProbabilityMeasure v
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
        have hx : |∫ x, exClamp M x ∂(ξs k v)| ≤ M.exAbsBound :=
          (Real.norm_eq_abs _).symm.trans_le
            ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
              (Real.norm_eq_abs _).trans_le (abs_exClamp_le M x))).trans_eq (by simp))
        have hfl : |dyadicFloor (φ k) v - v| ≤ (1 / 2 : ℝ) ^ k := by
          refine (abs_dyadicFloor_sub_le (φ k) v).trans ?_
          rw [one_div, one_div, inv_pow]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hφ.id_le k))
        exact mul_le_mul hx hfl (abs_nonneg _) M.exAbsBound_nonneg
      exact (integral_mono_ae ((h_int1 k).sub (h_int2 k)).norm (integrable_const _) h_ae).trans_eq
        (by simp)
    refine squeeze_zero_norm h_bd ?_
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M.exAbsBound
  have hu_val_lim : Tendsto u_val atTop (𝓝 c_val) := by
    have h := hu_val_diff.add hu_val'_lim
    simpa only [zero_add, sub_add_cancel] using h
  have h_conv_val : Tendsto (forwardConvexComb s w u_val) atTop (𝓝 c_val) :=
    hw.tendsto hu_val_lim
  let f_seq : ℕ → ℝ → ℝ := fun m x ↦ exClamp M x * ∫ z, Ss m (exClamp M x + z) ∂M.zeta
  let f_lim : ℝ → ℝ := fun x ↦ exClamp M x * ∫ z, S (exClamp M x + z) ∂M.zeta
  have hf_seq_bd : ∀ m x, |f_seq m x| ≤ M.exAbsBound :=
    fun m x ↦ M.abs_exClamp_mul_integral_le (hSs m).1.2 x
  have hf_seq_equi : Equicontinuous f_seq :=
    M.equicontinuous_zeta_smooth_mul (exClamp M) (continuous_exClamp M) (abs_exClamp_le M)
      Ss (fun m ↦ (hSs m).1.1)
      (fun m y ↦ abs_le.2 ⟨by linarith [((hSs m).1.2 y).1], ((hSs m).1.2 y).2⟩)
  have hf_lim_cont : Continuous f_lim :=
    (M.equicontinuous_zeta_smooth_mul (exClamp M) (continuous_exClamp M) (abs_exClamp_le M)
      (fun _ : Unit ↦ S) (fun _ ↦ hS.1)
      (fun _ y ↦ abs_le.2 ⟨by linarith [(hS.2 y).1], (hS.2 y).2⟩)).continuous ()
  have hf_lim_bd : ∀ x, |f_lim x| ≤ M.exAbsBound :=
    fun x ↦ M.abs_exClamp_mul_integral_le hS.2 x
  have hsnd_lim := M.tendsto_sndProbMeasure_of_narrow (fun k ↦ (hξs k).1) hξ hNarrow
  have hu_pr_eq : ∀ k, u_pr k =
      ∫ x, f_seq k x ∂(M.sndProbMeasure (hξs k).1 : Measure ℝ) := fun k ↦ by
    rw [M.integral_sndProbMeasure (hξs k).1 (hf_seq_equi.continuous k).measurable (hf_seq_bd k)]
  have hc_pr_eq : c_pr = ∫ x, f_lim x ∂(M.sndProbMeasure hξ : Measure ℝ) := by
    rw [M.integral_sndProbMeasure hξ hf_lim_cont.measurable hf_lim_bd]
  let p_ξ : ℕ → ℝ := fun k ↦ ∫ x, f_seq k x ∂(M.sndProbMeasure hξ : Measure ℝ)
  have hp_ξ_lim : Tendsto (forwardConvexComb s w p_ξ) atTop (𝓝 c_pr) := by
    let S_comb : ℕ → ℝ → ℝ := forwardConvexComb s w Ss
    have hS_comb_meas : ∀ n, Measurable (S_comb n) :=
      fun n ↦ measurable_forwardConvexComb s w (fun k ↦ (hSs k).1.1) n
    have hS_comb_bd : ∀ n y, |S_comb n y| ≤ 1 := fun n y ↦ by
      have h1 : ∀ k, |Ss k y| ≤ 1 :=
        fun k ↦ abs_le.2 ⟨by linarith [((hSs k).1.2 y).1], ((hSs k).1.2 y).2⟩
      have h2 := hw.norm_forwardConvexComb_le_of_le (f := fun k ↦ Ss k y) h1 n
      rw [Real.norm_eq_abs, forwardConvexComb_def] at h2
      dsimp only [S_comb]
      rw [forwardConvexComb_apply]
      exact h2
    have hcomb_eq : ∀ n, forwardConvexComb s w p_ξ n =
        ∫ x, exClamp M x * (∫ z, S_comb n (exClamp M x + z) ∂M.zeta)
          ∂(M.sndProbMeasure hξ : Measure ℝ) := fun n ↦ by
      have hf_seq_int : ∀ k, Integrable (f_seq k) (M.sndProbMeasure hξ : Measure ℝ) := fun k ↦
        (integrable_const M.exAbsBound).mono'
          (hf_seq_equi.continuous k).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hf_seq_bd k x))
      rw [← integral_forwardConvexComb s w hf_seq_int n]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hSs_int : ∀ k, Integrable (fun z ↦ Ss k (exClamp M x + z)) M.zeta := fun k ↦
        (integrable_const (1 : ℝ)).mono'
          ((hSs k).1.1.comp (measurable_const.add measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le
            (abs_le.2 ⟨by linarith [((hSs k).1.2 (exClamp M x + z)).1],
              ((hSs k).1.2 (exClamp M x + z)).2⟩))
      simp only [forwardConvexComb_apply, smul_eq_mul, S_comb, f_seq]
      rw [integral_finsetSum (s n) (fun i _ ↦ (hSs_int (n + i)).const_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]; ring
    have hfun : forwardConvexComb s w p_ξ = fun n ↦
        ∫ x, exClamp M x * (∫ z, S_comb n (exClamp M x + z) ∂M.zeta)
          ∂(M.sndProbMeasure hξ : Measure ℝ) := funext hcomb_eq
    rw [hc_pr_eq, hfun]
    have h_inner_tend : ∀ x : ℝ,
        Tendsto (fun n ↦ exClamp M x * (∫ z, S_comb n (exClamp M x + z) ∂M.zeta))
          atTop (𝓝 (f_lim x)) := fun x ↦ by
      refine tendsto_const_nhds.mul ?_
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((hS_comb_meas n).comp (measurable_const.add measurable_id)
          ).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun z ↦
          (Real.norm_eq_abs _).trans_le (hS_comb_bd n _))
        (ae_tendsto_zeta_shift M hS_conv (exClamp M x) (exClamp_mem_EX M x))
    have hS_comb_equi :
        Equicontinuous (fun n x ↦ exClamp M x * ∫ z, S_comb n (exClamp M x + z) ∂M.zeta) :=
      M.equicontinuous_zeta_smooth_mul (exClamp M) (continuous_exClamp M) (abs_exClamp_le M)
        S_comb hS_comb_meas hS_comb_bd
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ M.exAbsBound)
      (fun n ↦ (hS_comb_equi.continuous n).aestronglyMeasurable)
      (integrable_const M.exAbsBound)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul (abs_exClamp_le M x) ?_ (abs_nonneg _) M.exAbsBound_nonneg).trans_eq
          (mul_one _)
        exact (Real.norm_eq_abs _).symm.trans_le
          ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun z ↦
            (Real.norm_eq_abs _).trans_le (hS_comb_bd n _))).trans_eq (by simp)))
      (Eventually.of_forall h_inner_tend)
  have h_conv_pr : Tendsto (forwardConvexComb s w u_pr) atTop (𝓝 c_pr) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      (lemma_rao_theorem_uniform hsnd_lim f_seq hf_seq_bd hf_seq_equi (ε / 4) (by positivity))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hp_ξ_lim (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hdiff_n : |forwardConvexComb s w u_pr n - forwardConvexComb s w p_ξ n| < ε / 2 := by
      have heq_sub : forwardConvexComb s w u_pr n - forwardConvexComb s w p_ξ n =
          ∑ i ∈ s n, w n i * (u_pr (n + i) - p_ξ (n + i)) := by
        simp only [forwardConvexComb_def, smul_eq_mul, ← Finset.sum_sub_distrib, mul_sub]
      rw [heq_sub]
      calc
        |∑ i ∈ s n, w n i * (u_pr (n + i) - p_ξ (n + i))|
            ≤ ∑ i ∈ s n, |w n i * (u_pr (n + i) - p_ξ (n + i))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ s n, w n i * |u_pr (n + i) - p_ξ (n + i)| := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [abs_mul, abs_of_nonneg (hw.nonneg hi)]
        _ ≤ ∑ i ∈ s n, w n i * (ε / 4) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hni : N₁ ≤ n + i := (le_max_left _ _).trans (hn.trans (Nat.le_add_right n i))
              have hrao := hN₁ (n + i) hni (n + i)
              rw [← hu_pr_eq (n + i)] at hrao
              exact mul_le_mul_of_nonneg_left hrao.le (hw.nonneg hi)
        _ = ε / 4 := by rw [← Finset.sum_mul, hw.sum_eq_one n, one_mul]
        _ < ε / 2 := by linarith
    have hp_n : |forwardConvexComb s w p_ξ n - c_pr| < ε / 2 := by
      simpa only [Real.dist_eq] using hN₂ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq]
    calc
      |forwardConvexComb s w u_pr n - c_pr|
          = |(forwardConvexComb s w u_pr n - forwardConvexComb s w p_ξ n) +
              (forwardConvexComb s w p_ξ n - c_pr)| := by ring_nf
      _ ≤ |forwardConvexComb s w u_pr n - forwardConvexComb s w p_ξ n| +
            |forwardConvexComb s w p_ξ n - c_pr| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff_n hp_n
      _ = ε := add_halves ε
  rw [hsplit_k, forwardConvexComb_sub, hsplit_c]
  exact h_conv_val.sub h_conv_pr

end ConvergenceUtilities

end Papers.arxiv_2312_00904
