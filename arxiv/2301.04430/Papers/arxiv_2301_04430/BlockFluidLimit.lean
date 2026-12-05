module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04430.FluidScaling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Block-Typical Arzelà–Ascoli Compactness and Fluid-Limit Existence

Block-typicality `IsBlockTypical`, Markov chain Strong Law of Large Numbers along stationary
ergodic paths, Arzelà–Ascoli subsequential fluid limits under block-typicality, diagonalization
to global `IsFFWTrajectory` limits, and unconditional FFW trajectory existence (`prop:fluid_limit`)
for `arXiv:2301.04430v1` under standard Lean axioms.

## Main declarations

- **Block-typicality & Markov SLLN**: `IsBlockTypical`, `ae_tendsto_empiricalFreq_networkChainLaw`,
  `eventually_isBlockTypical_of_slln`.
- **Arzelà–Ascoli compactness & global fluid limit**:
  `exists_subseq_isFFWTrajectory_of_blockTypical`, `exists_subseq_tendsto_isFFWTrajectory_of_slln`,
  `exists_isFFWTrajectory`.

## Source correspondence

- `prop:fluid_limit`, `eq:differential_equation` (`main.tex` L1104–1116, L1239–1271):
  `IsBlockTypical`, `ae_tendsto_empiricalFreq_networkChainLaw`, `eventually_isBlockTypical_of_slln`,
  `exists_subseq_isFFWTrajectory_of_blockTypical`, `exists_subseq_tendsto_isFFWTrajectory_of_slln`,
  `exists_isFFWTrajectory`.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 3. Block-Typical Arzelà–Ascoli Compactness and Fluid-Limit Existence -/

/-- Block-typicality of `ω : ℕ → C` on `[0, T]` with block duration `Δ`, tolerance `ν`, and step
size `β`: every block `j < ⌈T / Δ⌉₊` of length `L = ⌊Δ / β⌋₊` belongs to `TypicalSet μ L ν`. -/
def IsBlockTypical {C : Type*} [DecidableEq C] (μ : C → ℝ) (T Δ ν β : ℝ) (ω : ℕ → C) : Prop :=
  ∀ j < ⌈T / Δ⌉₊,
    (fun i : Fin ⌊Δ / β⌋₊ ↦ ω (j * ⌊Δ / β⌋₊ + i.1)) ∈ TypicalSet μ ⌊Δ / β⌋₊ ν

theorem isBlockTypical_def {C : Type*} [DecidableEq C] (μ : C → ℝ) (T Δ ν β : ℝ) (ω : ℕ → C) :
    IsBlockTypical μ T Δ ν β ω =
      (∀ j < ⌈T / Δ⌉₊,
        (fun i : Fin ⌊Δ / β⌋₊ ↦ ω (j * ⌊Δ / β⌋₊ + i.1)) ∈ TypicalSet μ ⌊Δ / β⌋₊ ν) := by rfl

@[simp, grind =]
theorem isBlockTypical_iff {C : Type*} [DecidableEq C] {μ : C → ℝ} {T Δ ν β : ℝ} {ω : ℕ → C} :
    IsBlockTypical μ T Δ ν β ω ↔
      ∀ j < ⌈T / Δ⌉₊,
        (fun i : Fin ⌊Δ / β⌋₊ ↦ ω (j * ⌊Δ / β⌋₊ + i.1)) ∈ TypicalSet μ ⌊Δ / β⌋₊ ν := by rfl

section MarkovSLLNAndBlocks

private lemma card_filter_fin_eq_range {C : Type*} [DecidableEq C] (ω : ℕ → C) (a L : ℕ)
    (c : C) :
    ((Finset.univ.filter fun i : Fin L ↦ ω (a + i.1) = c).card : ℝ) =
      (((Finset.range (a + L)).filter fun k ↦ ω k = c).card : ℝ) -
        (((Finset.range a).filter fun k ↦ ω k = c).card : ℝ) := by
  have h1 : ((Finset.univ.filter fun i : Fin L ↦ ω (a + i.1) = c).card : ℝ) =
      ∑ k ∈ Finset.range L, if ω (a + k) = c then (1 : ℝ) else 0 := by
    rw [show ((Finset.univ.filter fun i : Fin L ↦ ω (a + i.1) = c).card : ℝ) =
        ∑ i : Fin L, if ω (a + i.1) = c then (1 : ℝ) else 0 by simp,
      Fin.sum_univ_eq_sum_range (fun k ↦ if ω (a + k) = c then (1 : ℝ) else 0) L]
  have h2 (n : ℕ) : (((Finset.range n).filter fun k ↦ ω k = c).card : ℝ) =
      ∑ k ∈ Finset.range n, if ω k = c then (1 : ℝ) else 0 := by simp
  rw [h1, h2, h2, Finset.sum_range_add]; ring

/-- Strong Law of Large Numbers for stationary ergodic Markov network states via Borel–Cantelli on
`ergodicity_typical_tail_le`. -/
theorem ae_tendsto_empiricalFreq_networkChainLaw {C : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace C] [MeasurableSingletonClass C] {M : Matrix C C ℝ} {μ : C → ℝ}
    (hM : MarkovNetworkAssump C M μ) :
    ∀ᵐ ω ∂hM.networkChainLaw, ∀ c : C,
      Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦ ω k = c).card : ℝ) / (N : ℝ))
        atTop (𝓝 (μ c)) := by
  obtain ⟨hκ, hκ₂, htail⟩ := ergodicity_typical_tail_le hM
  set P := hM.networkChainLaw
  set κ : ℝ := (Fintype.card C : ℝ) * (2 * Real.exp 1)
  set κ₂ : ℝ := Finset.univ.inf' (by have := hM.nonempty; exact Finset.univ_nonempty) μ /
    (72 * ((max 1 (ProbabilityTheory.mixingTime M μ (1 / 8)) : ℕ) : ℝ))
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ r in atTop,
      IsTypicalPrefix μ (1 / ((m : ℝ) + 1)) r ω := fun m ↦ by
    set ν : ℝ := 1 / ((m : ℝ) + 1)
    have hν : ν ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩
    set A : ℕ → Set (ℕ → C) := fun r ↦ {ω | ¬ IsTypicalPrefix μ ν r ω}
    set α : ℝ := κ₂ * ν ^ 2
    have hα_pos : 0 < α := mul_pos hκ₂ (sq_pos_of_pos hν.1)
    have hexp_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    set C₀ : ℝ := κ / (1 - Real.exp (-α))
    have hC₀_pos : 0 < C₀ := div_pos hκ (sub_pos.mpr hexp_lt)
    have hA_le (r : ℕ) : P.real (A r) ≤ C₀ * (Real.exp (-α)) ^ r := by
      have hsub : A r ⊆ {ω | ∃ r' ≥ r, ¬ IsTypicalPrefix μ ν r' ω} :=
        fun _ hnot ↦ ⟨r, le_rfl, hnot⟩
      refine (measureReal_mono hsub).trans ((htail hν r).trans_eq ?_)
      rw [← Real.exp_nat_mul]
      dsimp only [C₀, κ, α]
      congr 2 <;> [congr 2; skip] <;> ring
    have hgeo : Summable (fun r : ℕ ↦ C₀ * (Real.exp (-α)) ^ r) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left C₀
    have htsum_ne : (∑' r : ℕ, P (A r)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' r, C₀ * (Real.exp (-α)) ^ r)) ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeo]
      exact tsum_le_tsum fun r ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (A r))]
        exact ENNReal.ofReal_le_ofReal (hA_le r)
    exact (ae_eventually_notMem htsum_ne).mono fun ω hω ↦ hω.mono fun r hr ↦ by
      by_contra hnot; exact hr hnot
  refine (ae_all_iff.mpr hae_m).mono fun ω hω c ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (μ c / ε)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hν_lt : (1 / ((m : ℝ) + 1)) * μ c < ε := by
    rw [one_div_mul_eq_div, div_lt_iff₀ hm1_pos]
    have h1 : μ c < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hω m)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have htyp := hN₀ N ((le_max_left _ _).trans hN)
  rw [isTypicalPrefix_iff] at htyp
  have hfreq : ProbabilityTheory.empiricalType (fun k : Fin N ↦ ω k.1) c =
      (((Finset.range N).filter fun k ↦ ω k = c).card : ℝ) / (N : ℝ) := by
    rw [ProbabilityTheory.empiricalType_apply]
    have hc := card_filter_fin_eq_range ω 0 N c
    simp only [Nat.zero_add, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, sub_zero] at hc
    rw [hc]
  rw [Real.dist_eq, ← hfreq]
  exact (htyp c).trans_lt hν_lt

/-- Every deterministic path `ω` satisfying the Markov SLLN is `(Δ, ν, β)`-block-typical on
`[0, T]` for all fixed `T > 0`, `Δ > 0`, `ν > 0` and all sufficiently small `β > 0`. -/
theorem eventually_isBlockTypical_of_slln {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix C C ℝ} {μ : C → ℝ} (hM : MarkovNetworkAssump C M μ) {ω : ℕ → C}
    (hω : ∀ c : C, Tendsto
      (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦ ω k = c).card : ℝ) / (N : ℝ))
      atTop (𝓝 (μ c)))
    {T Δ ν : ℝ} (_hT : 0 < T) (hΔ : 0 < Δ) (hν : 0 < ν) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, IsBlockTypical μ T Δ ν β ω := by
  set S_cnt : C → ℕ → ℝ := fun c n ↦ (((Finset.range n).filter fun k ↦ ω k = c).card : ℝ)
  have hscaled (c : C) (a : ℕ) :
      Tendsto (fun L : ℕ ↦ S_cnt c (a * L) / (L : ℝ)) atTop (𝓝 ((a : ℝ) * μ c)) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [S_cnt]
    · have hmul_top : Tendsto (fun L : ℕ ↦ a * L) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun L hL ↦
          le_trans hL (Nat.le_mul_of_pos_left L ha)⟩
      have hcomp := (hω c).comp hmul_top
      have hlim := tendsto_const_nhds (x := (a : ℝ)).mul hcomp
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with L _
      dsimp only [Function.comp_def, S_cnt]
      have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      push_cast; field_simp [ha_ne]
  have hblk_lim (j : ℕ) (c : C) :
      Tendsto (fun L : ℕ ↦ (S_cnt c ((j + 1) * L) - S_cnt c (j * L)) / (L : ℝ))
        atTop (𝓝 (μ c)) := by
    have hsub := (hscaled c (j + 1)).sub (hscaled c j)
    have hval : ((j + 1 : ℕ) : ℝ) * μ c - (j : ℝ) * μ c = μ c := by push_cast; ring
    rw [hval] at hsub
    exact hsub.congr fun L ↦ (sub_div _ _ _).symm
  have hall : ∀ᶠ L : ℕ in atTop, ∀ j ∈ Finset.range ⌈T / Δ⌉₊, ∀ c ∈ (Finset.univ : Finset C),
      |(S_cnt c ((j + 1) * L) - S_cnt c (j * L)) / (L : ℝ) - μ c| ≤ ν * μ c := by
    rw [Filter.eventually_all_finset]
    intro j _
    rw [Filter.eventually_all_finset]
    intro c _
    have hpos : 0 < ν * μ c := mul_pos hν (hM.mu_pos c)
    exact (Metric.tendsto_nhds.mp (hblk_lim j c) (ν * μ c) hpos).mono fun L hL ↦ by
      rw [Real.dist_eq] at hL; exact hL.le
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hall
  set L₁ : ℕ := max L₀ 1
  have hL₁_pos : (0 : ℝ) < (L₁ : ℝ) := Nat.cast_pos.mpr (le_max_right L₀ 1)
  refine ⟨Δ / ((L₁ : ℝ) + 1), div_pos hΔ (by positivity), fun β hβ ↦ ?_⟩
  rw [isBlockTypical_iff]
  intro j hj
  set L := ⌊Δ / β⌋₊
  have hL_ge : L₁ ≤ L := by
    refine Nat.le_floor ?_
    have hlt : β * ((L₁ : ℝ) + 1) < Δ := (lt_div_iff₀ (by positivity)).mp hβ.2
    have hle : (L₁ : ℝ) * β ≤ Δ := by nlinarith [hβ.1]
    exact (le_div_iff₀ hβ.1).mpr hle
  rw [mem_typicalSet_iff, ProbabilityTheory.isTypicalSeq_iff]
  intro c
  have hc_eq : ProbabilityTheory.empiricalType (fun i : Fin L ↦ ω (j * L + i.1)) c =
      (S_cnt c ((j + 1) * L) - S_cnt c (j * L)) / (L : ℝ) := by
    rw [ProbabilityTheory.empiricalType_apply, card_filter_fin_eq_range ω (j * L) L c]
    congr 2; rw [Nat.succ_mul]
  rw [hc_eq]
  exact hL₀ L ((le_max_left _ _).trans hL_ge) j (Finset.mem_range.mpr hj) c (Finset.mem_univ c)

end MarkovSLLNAndBlocks

section StepIntegralHelpers

private lemma measurable_stepSeq {E : Type*} [MeasurableSpace E]
    (z : ℕ → E) {β : ℝ} (hβ : 0 < β) : Measurable (fun u : ℝ ↦ z ⌊u / β⌋₊) :=
  (measurable_of_countable z).comp
    (Monotone.measurable fun _ _ hle ↦ Nat.floor_mono (div_le_div_of_nonneg_right hle hβ.le))

private lemma intervalIntegrable_stepSeq {z : ℕ → ℝ × ℝ} {B : ℝ} (hz : ∀ n, ‖z n‖ ≤ B)
    {β : ℝ} (hβ : 0 < β) (a b : ℝ) :
    IntervalIntegrable (fun u ↦ z ⌊u / β⌋₊) volume a b := by
  have : Fact (volume (Set.uIcc a b) < ⊤) := ⟨isCompact_uIcc.measure_lt_top⟩
  refine IntegrableOn.intervalIntegrable ?_
  exact Integrable.of_bound (measurable_stepSeq z hβ).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun u ↦ hz ⌊u / β⌋₊)

private lemma integral_stepSeq_cell (z : ℕ → ℝ × ℝ) {β : ℝ} (hβ : 0 < β) (n : ℕ) {s : ℝ}
    (hlo : (n : ℝ) * β ≤ s) (hhi : s ≤ ((n + 1 : ℕ) : ℝ) * β) :
    (∫ u in ((n : ℝ) * β)..s, z ⌊u / β⌋₊) = (s - (n : ℝ) * β) • z n := by
  have hae : ∀ᵐ u : ℝ ∂volume, u ≠ s := by
    rw [ae_iff]; simp [measure_singleton]
  have hcongr : (∫ u in ((n : ℝ) * β)..s, z ⌊u / β⌋₊) =
      ∫ _u in ((n : ℝ) * β)..s, z n := by
    refine intervalIntegral.integral_congr_ae (hae.mono fun u hu hmem ↦ ?_)
    rw [Set.uIoc_of_le hlo] at hmem
    have hlt_s : u < s := lt_of_le_of_ne hmem.2 hu
    have hu_nn : 0 ≤ u := (mul_nonneg (Nat.cast_nonneg n) hβ.le).trans hmem.1.le
    have hfl : ⌊u / β⌋₊ = n := by
      rw [Nat.floor_eq_iff (div_nonneg hu_nn hβ.le)]
      exact ⟨(le_div_iff₀ hβ).mpr hmem.1.le,
        (div_lt_iff₀ hβ).mpr (hlt_s.trans_le (by push_cast at hhi ⊢; exact hhi))⟩
    rw [hfl]
  rw [hcongr, intervalIntegral.integral_const]

private lemma integral_stepSeq_block {z : ℕ → ℝ × ℝ} {B : ℝ} (hz : ∀ n, ‖z n‖ ≤ B)
    {β : ℝ} (hβ : 0 < β) (a L : ℕ) :
    (∫ u in ((a : ℝ) * β)..(((a + L : ℕ) : ℝ) * β), z ⌊u / β⌋₊) =
      ∑ i ∈ Finset.range L, β • z (a + i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 := intervalIntegrable_stepSeq hz hβ ((a : ℝ) * β) (((a + L : ℕ) : ℝ) * β)
    have h2 := intervalIntegrable_stepSeq hz hβ (((a + L : ℕ) : ℝ) * β)
      (((a + (L + 1) : ℕ) : ℝ) * β)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih, Finset.sum_range_succ]
    congr 1
    have hcell := integral_stepSeq_cell z hβ (a + L)
      (s := (((a + L + 1 : ℕ) : ℝ) * β))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hβ.le) le_rfl
    have hadd : ((a + (L + 1) : ℕ) : ℝ) * β = ((a + L + 1 : ℕ) : ℝ) * β := by
      rw [Nat.add_assoc]
    rw [hadd, hcell]
    congr 1; push_cast; ring

private lemma biSup_Icc_nonneg_and_le {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) {f : ℝ → ℝ}
    (hf0 : ∀ s ∈ Set.Icc 0 T, 0 ≤ f s) (hfB : ∀ s ∈ Set.Icc 0 T, f s ≤ B) :
    0 ≤ (⨆ s ∈ Set.Icc 0 T, f s) ∧ (⨆ s ∈ Set.Icc 0 T, f s) ≤ B ∧
      ∀ s ∈ Set.Icc 0 T, f s ≤ ⨆ u ∈ Set.Icc 0 T, f u := by
  set g : ℝ → ℝ := fun s ↦ ⨆ (_ : s ∈ Set.Icc 0 T), f s
  have hg_le (s : ℝ) : g s ≤ B := by
    dsimp only [g]
    by_cases hs : s ∈ Set.Icc 0 T
    · rw [ciSup_pos hs]; exact hfB s hs
    · have : IsEmpty (s ∈ Set.Icc 0 T) := ⟨hs⟩
      rw [Real.iSup_of_isEmpty]; exact hB
  have hbdd : BddAbove (Set.range g) := ⟨B, Set.forall_mem_range.mpr hg_le⟩
  have hmem_le (s : ℝ) (hs : s ∈ Set.Icc 0 T) : f s ≤ ⨆ u ∈ Set.Icc 0 T, f u := by
    have h1 : f s = g s := by dsimp only [g]; rw [ciSup_pos hs]
    exact h1.trans_le (le_ciSup hbdd s)
  exact ⟨(hf0 0 ⟨le_rfl, hT⟩).trans (hmem_le 0 ⟨le_rfl, hT⟩), ciSup_le hg_le, hmem_le⟩

private lemma sum_range_sub_eq {E : Type*} [AddCommGroup E] (X : ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.range n, (X (i + 1) - X i) = X n - X 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; abel

private lemma integral_split_blocks {H : ℝ → ℝ × ℝ} (hH : ∀ a b, IntervalIntegrable H volume a b)
    (τ s : ℝ) (B : ℕ) :
    (∫ u in (0 : ℝ)..s, H u) =
      (∑ j ∈ Finset.range B, ∫ u in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), H u) +
        ∫ u in ((B : ℝ) * τ)..s, H u := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    exact (intervalIntegral.integral_add_adjacent_intervals (hH _ _) (hH _ _)).symm

end StepIntegralHelpers

section FluidLimitExistence

variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
  {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
  {M : Matrix C C ℝ} {μ : C → ℝ}

private lemma pairNorm_sub_le (u v : ℝ × ℝ) : pairNorm (u - v) ≤ pairNorm u + pairNorm v := by
  have h : u - v = u + (-1 : ℝ) • v := by ext <;> simp [sub_eq_add_neg]
  rw [h]
  exact (pairNorm_add_le _ _).trans_eq (by rw [pairNorm_smul]; norm_num)

omit [Fintype C] [DecidableEq C] in
private lemma plinInterp_props (hass : ErrorSuffStatAssump m q_max N h)
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : ∀ est c, sel est c ∈ CompVecSet m q_max)
    {r_lo r_hi d_lo d_hi : ℝ} (hr_pos : 0 < r_lo) (hr_lo : r_lo ≤ rMin N h)
    (hr_hi : rMax N h q_max ≤ r_hi) (hd_pos : 0 < d_lo)
    (hd_bounds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {y₀ : ℝ × ℝ}
    (hy₀ : y₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi) (ω : ℕ → C) :
    let K_box := Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi
    let K_norm := Real.sqrt (r_hi ^ 2 + d_hi ^ 2)
    let X := nacflIterFixed N h d_dur sel β y₀ ω
    let V : ℕ → ℝ × ℝ := fun n ↦ (N (vecMap h (sel (X n) (ω n))), d_dur (sel (X n) (ω n)) (ω n))
    let F : ℝ → ℝ × ℝ := fun s ↦ y₀ + ∫ u in (0 : ℝ)..s, (V ⌊u / β⌋₊ - X ⌊u / β⌋₊)
    0 < K_norm ∧ (∀ z ∈ K_box, pairNorm z ≤ K_norm ∧ ‖z‖ ≤ K_norm) ∧
      (∀ n, X n ∈ K_box ∧ V n ∈ K_box) ∧
      (∀ s₁ s₂, ‖F s₁ - F s₂‖ ≤ 2 * K_norm * |s₁ - s₂|) ∧
      (∀ s ≥ 0, F s ∈ K_box ∧
        pairNorm (nacflScaledProcess N h d_dur sel β y₀ ω s - F s) ≤ 2 * β * K_norm) := by
  intro K_box K_norm X V F
  have hr_hi_pos : 0 < r_hi := hr_pos.trans_le (hy₀.1.1.trans hy₀.1.2)
  have hd_hi_pos : 0 < d_hi := hd_pos.trans_le (hy₀.2.1.trans hy₀.2.2)
  have hK_pos : 0 < K_norm := Real.sqrt_pos.mpr (by positivity)
  have hbox_norm : ∀ z ∈ K_box, pairNorm z ≤ K_norm ∧ ‖z‖ ≤ K_norm := fun z hz ↦ by
    have hz1 : z.1 ^ 2 ≤ r_hi ^ 2 := pow_le_pow_left₀ (hr_pos.le.trans hz.1.1) hz.1.2 2
    have hz2 : z.2 ^ 2 ≤ d_hi ^ 2 := pow_le_pow_left₀ (hd_pos.le.trans hz.2.1) hz.2.2 2
    have hpn : pairNorm z ≤ K_norm := Real.sqrt_le_sqrt (by linarith)
    exact ⟨hpn, (norm_le_pairNorm z).trans hpn⟩
  have hXV_mem : ∀ n, X n ∈ K_box ∧ V n ∈ K_box := fun n ↦
    ⟨nacflIterFixed_mem_box hass hsel hr_lo hr_hi hd_bounds ⟨hβ.1.le, hβ.2.le⟩ hy₀ ω n,
     ⟨⟨hr_lo.trans (hass.norm_vecMap_mem_Icc (hsel _ _)).1,
       (hass.norm_vecMap_mem_Icc (hsel _ _)).2.trans hr_hi⟩,
      hd_bounds _ (hsel _ _) _⟩⟩
  set g : ℕ → ℝ × ℝ := fun n ↦ V n - X n
  have hg_norm (n : ℕ) : ‖g n‖ ≤ 2 * K_norm ∧ pairNorm (g n) ≤ 2 * K_norm := by
    have h1 := (hbox_norm _ (hXV_mem n).2).1
    have h2 := (hbox_norm _ (hXV_mem n).1).1
    have hpn : pairNorm (g n) ≤ 2 * K_norm := (pairNorm_sub_le _ _).trans (by linarith)
    exact ⟨(norm_le_pairNorm (g n)).trans hpn, hpn⟩
  have hX_step (n : ℕ) : X (n + 1) - X n = β • g n := by
    dsimp only [X, g, V]
    rw [nacflIterFixed_def, nacflIter_succ, nacflRunningUpdate_def]
    ext <;> simp <;> ring
  have hF_lip (s₁ s₂ : ℝ) : ‖F s₁ - F s₂‖ ≤ 2 * K_norm * |s₁ - s₂| := by
    have hint1 := intervalIntegrable_stepSeq (fun n ↦ (hg_norm n).1) hβ.1 0 s₂
    have hint2 := intervalIntegrable_stepSeq (fun n ↦ (hg_norm n).1) hβ.1 s₂ s₁
    have hsub : F s₁ - F s₂ = ∫ u in s₂..s₁, g ⌊u / β⌋₊ := by
      dsimp only [F, g]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; abel
    rw [hsub]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ (hg_norm ⌊u / β⌋₊).1
  have hF_grid (n : ℕ) : F ((n : ℝ) * β) = X n := by
    dsimp only [F]
    have hblk := integral_stepSeq_block (fun k ↦ (hg_norm k).1) hβ.1 0 n
    simp only [Nat.zero_add, Nat.cast_zero, zero_mul] at hblk
    change y₀ + ∫ u in (0 : ℝ)..((n : ℝ) * β), g ⌊u / β⌋₊ = X n
    rw [hblk, Finset.sum_congr rfl fun i _ ↦ (hX_step i).symm, sum_range_sub_eq X n]
    have hX0 : X 0 = y₀ := by simp [X, nacflIterFixed_def]
    rw [hX0]; abel
  refine ⟨hK_pos, hbox_norm, hXV_mem, hF_lip, fun s hs ↦ ?_⟩
  set n := ⌊s / β⌋₊
  set θ := s / β - (n : ℝ)
  have hn_lo : (n : ℝ) * β ≤ s :=
    (le_div_iff₀ hβ.1).mp (Nat.floor_le (div_nonneg hs hβ.1.le))
  have hn_hi : s ≤ ((n + 1 : ℕ) : ℝ) * β :=
    (div_le_iff₀ hβ.1).mp (by push_cast; exact (Nat.lt_floor_add_one (s / β)).le)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (div_nonneg hs hβ.1.le))
  have hθ1 : θ ≤ 1 := by linarith [(Nat.lt_floor_add_one (s / β)).le]
  have hF_eq : F s = (1 - θ) • X n + θ • X (n + 1) := by
    have hint1 := intervalIntegrable_stepSeq (fun k ↦ (hg_norm k).1) hβ.1 0 ((n : ℝ) * β)
    have hint2 := intervalIntegrable_stepSeq (fun k ↦ (hg_norm k).1) hβ.1 ((n : ℝ) * β) s
    have hcell := integral_stepSeq_cell g hβ.1 n hn_lo hn_hi
    have hsplit : F s = F ((n : ℝ) * β) + ∫ u in ((n : ℝ) * β)..s, g ⌊u / β⌋₊ := by
      dsimp only [F, g]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_assoc]
    rw [hsplit, hF_grid n, hcell,
      show s - (n : ℝ) * β = θ * β by dsimp only [θ]; field_simp [hβ.1.ne'],
      mul_smul, ← hX_step n]
    ext <;> simp <;> ring
  refine ⟨hF_eq ▸ ((convex_Icc r_lo r_hi).prod (convex_Icc d_lo d_hi)) (hXV_mem n).1
    (hXV_mem (n + 1)).1 (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ), ?_⟩
  rw [nacflScaledProcess_apply]
  change pairNorm (X n - F s) ≤ 2 * β * K_norm
  rw [hF_eq]
  have hdiff : X n - ((1 - θ) • X n + θ • X (n + 1)) = (-θ) • (β • g n) := by
    rw [← hX_step n]; ext <;> simp <;> ring
  rw [hdiff, pairNorm_smul, pairNorm_smul, abs_neg, abs_of_nonneg hθ0, abs_of_nonneg hβ.1.le]
  calc θ * (β * pairNorm (g n))
      ≤ 1 * (β * (2 * K_norm)) := mul_le_mul hθ1
          (mul_le_mul_of_nonneg_left (hg_norm n).2 hβ.1.le)
          (mul_nonneg hβ.1.le (pairNorm_nonneg _)) zero_le_one
    _ = 2 * β * K_norm := by ring

private lemma single_block_V_error (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : IsGreedyNACFLSelector m q_max N h d_dur sel)
    {r_lo r_hi d_lo d_hi : ℝ} (hr_pos : 0 < r_lo) (hr_lo : r_lo ≤ rMin N h)
    (hr_hi : rMax N h q_max ≤ r_hi) (hd_pos : 0 < d_lo)
    (hd_bounds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi)
    {β ν ε₁ : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hν : 0 ≤ ν) (_hε₁ : 0 ≤ ε₁)
    {y₀ : ℝ × ℝ} (hy₀ : y₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi) {ω : ℕ → C}
    {L : ℕ} (hL : 1 ≤ L) (j : ℕ)
    (htyp : (fun i : Fin L ↦ ω (j * L + i.1)) ∈ TypicalSet μ L ν)
    (hosc : ∀ i < L,
      let X := nacflIterFixed N h d_dur sel β y₀ ω
      ‖(N (vecMap h (sel (X (j * L + i)) (ω (j * L + i)))),
          d_dur (sel (X (j * L + i)) (ω (j * L + i))) (ω (j * L + i))) -
        (N (vecMap h (sel (X (j * L)) (ω (j * L + i)))),
          d_dur (sel (X (j * L)) (ω (j * L + i))) (ω (j * L + i)))‖ ≤ ε₁) :
    let X := nacflIterFixed N h d_dur sel β y₀ ω
    let V : ℕ → ℝ × ℝ := fun n ↦ (N (vecMap h (sel (X n) (ω n))), d_dur (sel (X n) (ω n)) (ω n))
    ‖(∫ u in (((j * L : ℕ) : ℝ) * β)..(((j * L + L : ℕ) : ℝ) * β), V ⌊u / β⌋₊) -
      ((L : ℝ) * β) • ffwTarget q_max N h d_dur μ (X (j * L))‖ ≤
      ((L : ℝ) * β) * (ε₁ + ν * max r_hi d_hi) := by
  intro X V
  have hsel_mem : ∀ e c, sel e c ∈ CompVecSet m q_max :=
    fun e c ↦ (isGreedyNACFLSelector_iff.mp hsel e c).1
  obtain ⟨_, hbox_norm, hXV_mem, _, _⟩ := plinInterp_props hass hsel_mem
    hr_pos hr_lo hr_hi hd_pos hd_bounds hβ hy₀ ω
  have hblk := integral_stepSeq_block (fun n ↦ (hbox_norm _ (hXV_mem n).2).2) hβ.1 (j * L) L
  rw [hblk]
  set est_j := X (j * L)
  set Φ : C → ℝ × ℝ := fun c ↦ (N (vecMap h (sel est_j c)), d_dur (sel est_j c) c)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hest_box : est_j ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi := (hXV_mem (j * L)).1
  have hest_pos : 0 < est_j.1 ∧ 0 ≤ est_j.2 :=
    ⟨hr_pos.trans_le hest_box.1.1, (hd_pos.trans_le hest_box.2.1).le⟩
  have htarget_eq := tildeRD_eq_ffwTarget_of_isGreedyNACFLSelector hass hd μ hsel hest_pos
  set A : ℝ × ℝ := ∑ i ∈ Finset.range L, β • (V (j * L + i) - Φ (ω (j * L + i)))
  set avgΦ : ℝ × ℝ := ((∑ i ∈ Finset.range L, (Φ (ω (j * L + i))).1) / (L : ℝ),
    (∑ i ∈ Finset.range L, (Φ (ω (j * L + i))).2) / (L : ℝ))
  have hdecomp : (∑ i ∈ Finset.range L, β • V (j * L + i)) -
      ((L : ℝ) * β) • ffwTarget q_max N h d_dur μ est_j =
      A + ((L : ℝ) * β) • (avgΦ - ffwTarget q_max N h d_dur μ est_j) := by
    have hsum_Φ : ∑ i ∈ Finset.range L, β • Φ (ω (j * L + i)) = ((L : ℝ) * β) • avgΦ := by
      ext
      · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, avgΦ, ← Finset.mul_sum]
        field_simp [hL_pos.ne']
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, avgΦ, ← Finset.mul_sum]
        field_simp [hL_pos.ne']
    have hsplit : ∑ i ∈ Finset.range L, β • V (j * L + i) =
        A + ∑ i ∈ Finset.range L, β • Φ (ω (j * L + i)) := by
      dsimp only [A]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, sub_add_cancel]
    rw [hsplit, hsum_Φ, smul_sub]; abel
  have hA_norm : ‖A‖ ≤ ((L : ℝ) * β) * ε₁ := by
    calc ‖A‖ ≤ ∑ i ∈ Finset.range L, ‖β • (V (j * L + i) - Φ (ω (j * L + i)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range L, β * ε₁ := Finset.sum_le_sum fun i hi ↦ by
          rw [norm_smul, Real.norm_of_nonneg hβ.1.le]
          exact mul_le_mul_of_nonneg_left (hosc i (Finset.mem_range.mp hi)) hβ.1.le
      _ = ((L : ℝ) * β) * ε₁ := by simp [mul_assoc]
  have havg_norm : ‖avgΦ - ffwTarget q_max N h d_dur μ est_j‖ ≤ ν * max r_hi d_hi := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    have hb1 := typical_averaging_seq_bounds (g := fun c ↦ (Φ c).1)
      (fun _ ↦ hass.hN.nonneg _) htyp
    have hb2 := typical_averaging_seq_bounds (g := fun c ↦ (Φ c).2)
      (fun c ↦ (hd_pos.trans_le (hd_bounds _ (hsel_mem est_j c) c).1).le) htyp
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (Φ (ω (j * L + i))).1) L] at hb1
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (Φ (ω (j * L + i))).2) L] at hb2
    have hf1 : ∑ c : C, μ c * (Φ c).1 = (ffwTarget q_max N h d_dur μ est_j).1 :=
      congrArg Prod.fst htarget_eq
    have hf2 : ∑ c : C, μ c * (Φ c).2 = (ffwTarget q_max N h d_dur μ est_j).2 :=
      congrArg Prod.snd htarget_eq
    rw [hf1] at hb1; rw [hf2] at hb2
    have htar_hi1 : (ffwTarget q_max N h d_dur μ est_j).1 ≤ r_hi := by
      rw [← hf1]
      exact (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
        ((hass.norm_vecMap_mem_Icc (hsel_mem est_j c)).2.trans hr_hi) (hM.mu_nonneg c)).trans_eq
        ((Finset.sum_mul _ _ r_hi).symm.trans (by rw [hM.sum_mu, one_mul]))
    have htar_hi2 : (ffwTarget q_max N h d_dur μ est_j).2 ≤ d_hi := by
      rw [← hf2]
      exact (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
        (hd_bounds _ (hsel_mem est_j c) c).2 (hM.mu_nonneg c)).trans_eq
        ((Finset.sum_mul _ _ d_hi).symm.trans (by rw [hM.sum_mu, one_mul]))
    dsimp only [avgΦ, Prod.fst_sub, Prod.snd_sub]
    refine ⟨(abs_le.mpr ⟨by linarith [hb1.1], by linarith [hb1.2]⟩).trans
      (mul_le_mul_of_nonneg_left (htar_hi1.trans (le_max_left _ _)) hν),
      (abs_le.mpr ⟨by linarith [hb2.1], by linarith [hb2.2]⟩).trans
      (mul_le_mul_of_nonneg_left (htar_hi2.trans (le_max_right _ _)) hν)⟩
  have hLβ_nn : 0 ≤ (L : ℝ) * β := mul_nonneg hL_pos.le hβ.1.le
  rw [hdecomp]
  calc ‖A + ((L : ℝ) * β) • (avgΦ - ffwTarget q_max N h d_dur μ est_j)‖
      ≤ ‖A‖ + ‖((L : ℝ) * β) • (avgΦ - ffwTarget q_max N h d_dur μ est_j)‖ := norm_add_le _ _
    _ = ‖A‖ + ((L : ℝ) * β) * ‖avgΦ - ffwTarget q_max N h d_dur μ est_j‖ := by
        rw [norm_smul, Real.norm_of_nonneg hLβ_nn]
    _ ≤ ((L : ℝ) * β) * ε₁ + ((L : ℝ) * β) * (ν * max r_hi d_hi) :=
        add_le_add hA_norm (mul_le_mul_of_nonneg_left havg_norm hLβ_nn)
    _ = ((L : ℝ) * β) * (ε₁ + ν * max r_hi d_hi) := by ring

/-- Arzelà–Ascoli subsequential fluid-limit theorem on `[0, T]` under block-typicality
(`main.tex` L1239–1271). -/
theorem exists_subseq_isFFWTrajectory_of_blockTypical (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {T : ℝ} (hT : 0 < T) {sel : (ℝ × ℝ) → C → Fin m → ℝ}
    (hsel : IsGreedyNACFLSelector m q_max N h d_dur sel)
    {r_lo r_hi d_lo d_hi : ℝ} (hr_pos : 0 < r_lo) (hr_lo : r_lo ≤ rMin N h)
    (hr_hi : rMax N h q_max ≤ r_hi) (hd_pos : 0 < d_lo)
    (hd_bounds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi)
    {β Δ ν : ℕ → ℝ} (hβ_mem : ∀ k, β k ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ_pos : ∀ k, 0 < Δ k) (hν_pos : ∀ k, 0 < ν k)
    (hβ_lim : Tendsto β atTop (𝓝 0)) (hΔ_lim : Tendsto Δ atTop (𝓝 0))
    (hν_lim : Tendsto ν atTop (𝓝 0)) (hratio_lim : Tendsto (fun k ↦ β k / Δ k) atTop (𝓝 0))
    {y : ℕ → ℝ × ℝ} (hy_mem : ∀ k, y k ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi)
    {ω : ℕ → ℕ → C} (htyp : ∀ k, IsBlockTypical μ T (Δ k) (ν k) (β k) (ω k)) :
    let K_box := Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ℝ → ℝ × ℝ, Continuous x ∧ x 0 ∈ K_box ∧
      Tendsto (fun k ↦ y (φ k)) atTop (𝓝 (x 0)) ∧
      (∀ s ∈ Set.Icc 0 T, x s ∈ K_box ∧
        x s = x 0 + ∫ u in (0 : ℝ)..s, (ffwTarget q_max N h d_dur μ (x u) - x u)) ∧
      Tendsto (fun k ↦ ⨆ s ∈ Set.Icc 0 T,
        pairNorm (nacflScaledProcess N h d_dur sel (β (φ k)) (y (φ k)) (ω (φ k)) s - x s))
        atTop (𝓝 0) := by
  intro K_box
  set K_norm := Real.sqrt (r_hi ^ 2 + d_hi ^ 2)
  have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hsel_mem : ∀ est c, sel est c ∈ CompVecSet m q_max :=
    fun e c ↦ (isGreedyNACFLSelector_iff.mp hsel e c).1
  have hprops (k : ℕ) := plinInterp_props hass hsel_mem hr_pos hr_lo hr_hi hd_pos hd_bounds
    (hβ_mem k) (hy_mem k) (ω k)
  have hK_pos : 0 < K_norm := (hprops 0).1
  set X : ℕ → ℕ → ℝ × ℝ := fun k ↦ nacflIterFixed N h d_dur sel (β k) (y k) (ω k)
  set V : ℕ → ℕ → ℝ × ℝ := fun k n ↦
    (N (vecMap h (sel (X k n) (ω k n))), d_dur (sel (X k n) (ω k n)) (ω k n))
  set F : ℕ → ℝ → ℝ × ℝ := fun k s ↦
    y k + ∫ u in (0 : ℝ)..s, (V k ⌊u / β k⌋₊ - X k ⌊u / β k⌋₊)
  have hF_cont (k : ℕ) : Continuous (F k) := by
    rw [Metric.continuous_iff]; intro s ε hε
    refine ⟨ε / (2 * K_norm + 1), div_pos hε (by positivity), fun t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := (hprops k).2.2.2.1 t s
    rw [← Real.dist_eq] at h1
    have h2 : 2 * K_norm * dist t s ≤ (2 * K_norm + 1) * dist t s :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    exact (h1.trans h2).trans_lt ((lt_div_iff₀' (by positivity)).mp ht)
  let I := Set.Icc (0 : ℝ) T
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let f_seq : ℕ → BoundedContinuousFunction I (ℝ × ℝ) := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun t : I ↦ F k t.1,
      (hF_cont k).comp continuous_subtype_val⟩
  let A : Set (BoundedContinuousFunction I (ℝ × ℝ)) := Set.range f_seq
  have hin_box : ∀ (f : BoundedContinuousFunction I (ℝ × ℝ)) (t : I), f ∈ A → f t ∈ K_box := by
    rintro _ ⟨s, hs⟩ ⟨k, rfl⟩
    exact ((hprops k).2.2.2.2 s hs.1).1
  have hequi : Equicontinuous (fun a : A ↦ ⇑(a : BoundedContinuousFunction I (ℝ × ℝ))) := by
    intro t₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / (2 * K_norm + 1), div_pos hε (by positivity), fun t ht ⟨_, k, rfl⟩ ↦ ?_⟩
    change dist (F k t₀.1) (F k t.1) < ε
    rw [dist_comm, dist_eq_norm]
    have h1 := (hprops k).2.2.2.1 t.1 t₀.1
    have hdt : |t.1 - t₀.1| = dist t t₀ := (Real.dist_eq t.1 t₀.1).symm
    rw [hdt] at h1
    have h2 : 2 * K_norm * dist t t₀ ≤ (2 * K_norm + 1) * dist t t₀ :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    exact (h1.trans h2).trans_lt ((lt_div_iff₀' (by positivity)).mp ht)
  have hA_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli K_box hK_comp A hin_box hequi
  obtain ⟨f_lim, _, φ, hφ_mono, hφ_lim⟩ := hA_comp.isSeqCompact.subseq_of_frequently_in
    (Filter.Frequently.of_forall fun k ↦ subset_closure ⟨k, rfl⟩)
  let x : ℝ → ℝ × ℝ := fun s ↦ f_lim ⟨max 0 (min T s),
    ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩⟩
  have hx_cont : Continuous x := f_lim.continuous.comp
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  have hx_eq_lim {s : ℝ} (hs : s ∈ I) : x s = f_lim ⟨s, hs⟩ := by
    dsimp only [x]; congr 1
    exact Subtype.ext (by dsimp only; rw [min_eq_right hs.2, max_eq_right hs.1])
  have hpt_lim {s : ℝ} (hs : s ∈ I) : Tendsto (fun r ↦ F (φ r) s) atTop (𝓝 (x s)) := by
    rw [hx_eq_lim hs, Metric.tendsto_nhds]
    intro ε hε
    refine (Metric.tendsto_nhds.mp hφ_lim ε hε).mono fun r hr ↦ ?_
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := f_seq (φ r)) (g := f_lim)
      ⟨s, hs⟩).trans_lt hr
  have hx_mem_box {s : ℝ} (hs : s ∈ I) : x s ∈ K_box :=
    hK_comp.isClosed.mem_of_tendsto (hpt_lim hs)
      (Filter.Eventually.of_forall fun r ↦ ((hprops (φ r)).2.2.2.2 s hs.1).1)
  have hy_lim : Tendsto (fun r ↦ y (φ r)) atTop (𝓝 (x 0)) := by
    have hF0 (k : ℕ) : F k 0 = y k := by simp [F]
    simpa [hF0] using hpt_lim ⟨le_rfl, hT.le⟩
  have hunif_err : Tendsto (fun r ↦ 2 * β (φ r) * K_norm +
      Real.sqrt 2 * dist (f_seq (φ r)) f_lim) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ 2 * β (φ r) * K_norm) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (hβ_lim.comp hφ_mono.tendsto_atTop)).mul
        tendsto_const_nhds
    have h2 : Tendsto (fun r ↦ Real.sqrt 2 * dist (f_seq (φ r)) f_lim) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hφ_lim)
    simpa using h1.add h2
  have hsup_pt_bound (r : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
      pairNorm (nacflScaledProcess N h d_dur sel (β (φ r)) (y (φ r)) (ω (φ r)) s - x s) ≤
        2 * β (φ r) * K_norm + Real.sqrt 2 * dist (f_seq (φ r)) f_lim := by
    have h1 := ((hprops (φ r)).2.2.2.2 s hs.1).2
    have h2 : pairNorm (F (φ r) s - x s) ≤ Real.sqrt 2 * dist (f_seq (φ r)) f_lim := by
      rw [hx_eq_lim hs]
      refine (pairNorm_le_sqrt_two_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_
        (Real.sqrt_nonneg 2))
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := f_seq (φ r)) (g := f_lim) ⟨s, hs⟩
    have hsplit : nacflScaledProcess N h d_dur sel (β (φ r)) (y (φ r)) (ω (φ r)) s - x s =
        (nacflScaledProcess N h d_dur sel (β (φ r)) (y (φ r)) (ω (φ r)) s - F (φ r) s) +
        (F (φ r) s - x s) := by abel
    rw [hsplit]
    exact (pairNorm_add_le _ _).trans (add_le_add h1 h2)
  have hunif : Tendsto (fun r ↦ ⨆ s ∈ Set.Icc 0 T,
      pairNorm (nacflScaledProcess N h d_dur sel (β (φ r)) (y (φ r)) (ω (φ r)) s - x s))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun r ↦ ?_) (fun r ↦ ?_) hunif_err
    · have herr_nn : 0 ≤ 2 * β (φ r) * K_norm + Real.sqrt 2 * dist (f_seq (φ r)) f_lim :=
        add_nonneg (mul_nonneg (mul_nonneg zero_le_two (hβ_mem (φ r)).1.le) hK_pos.le)
          (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)
      exact (biSup_Icc_nonneg_and_le hT.le herr_nn (fun _ _ ↦ pairNorm_nonneg _)
        fun s hs ↦ hsup_pt_bound r hs).1
    · have herr_nn : 0 ≤ 2 * β (φ r) * K_norm + Real.sqrt 2 * dist (f_seq (φ r)) f_lim :=
        add_nonneg (mul_nonneg (mul_nonneg zero_le_two (hβ_mem (φ r)).1.le) hK_pos.le)
          (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)
      exact (biSup_Icc_nonneg_and_le hT.le herr_nn (fun _ _ ↦ pairNorm_nonneg _)
        fun s hs ↦ hsup_pt_bound r hs).2.1
  refine ⟨φ, hφ_mono, x, hx_cont, hx_mem_box ⟨le_rfl, hT.le⟩, hy_lim, fun s hs ↦ ⟨hx_mem_box hs,
    ?_⟩, hunif⟩
  -- Identify the integral limit on `[0, s]` via block averaging and uniform continuity on `K_box`.
  have hK_sub_pos : K_box ⊆ {est : ℝ × ℝ | 0 < est.1 ∧ 0 ≤ est.2} :=
    fun z hz ↦ ⟨hr_pos.trans_le hz.1.1, (hd_pos.trans_le hz.2.1).le⟩
  set Φ_act : C → (ℝ × ℝ) → ℝ × ℝ := fun c est ↦
    (N (vecMap h (sel est c)), d_dur (sel est c) c)
  have hΦ_ucont (c : C) : UniformContinuousOn (Φ_act c) K_box := by
    have hsel_c := (continuousOn_isGreedyNACFLSelector hass hd hsel c).mono hK_sub_pos
    have hmaps : MapsTo (fun est ↦ sel est c) K_box (CompVecSet m q_max) :=
      fun est _ ↦ hsel_mem est c
    have hc1 := hass.hN.continuous.comp_continuousOn
      ((continuousOn_pi.mpr fun j ↦
        hass.h_cont.comp (continuous_apply j).continuousOn
          fun _ hq ↦ (mem_compVecSet_iff.mp hq) j).comp hsel_c hmaps)
    have hc2 := (hd.commDelay.cont c).comp hsel_c hmaps
    exact hK_comp.uniformContinuousOn_of_continuous (hc1.prodMk hc2)
  have htar_ucont : UniformContinuousOn (ffwTarget q_max N h d_dur μ) K_box :=
    hK_comp.uniformContinuousOn_of_continuous ((continuousOn_ffwTarget hass hd μ).mono hK_sub_pos)
  have hx_ucont : UniformContinuousOn x I :=
    isCompact_Icc.uniformContinuousOn_of_continuous hx_cont.continuousOn
  have htar_x_cont : ContinuousOn (fun u ↦ ffwTarget q_max N h d_dur μ (x u)) I :=
    (continuousOn_ffwTarget hass hd μ).comp hx_cont.continuousOn
      fun u hu ↦ hK_sub_pos (hx_mem_box hu)
  have hX_int_lim : Tendsto (fun r ↦ ∫ u in (0 : ℝ)..s, X (φ r) ⌊u / β (φ r)⌋₊)
      atTop (𝓝 (∫ u in (0 : ℝ)..s, x u)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hε' : 0 < ε / (T + 1) := div_pos hε (by positivity)
    refine (Metric.tendsto_nhds.mp hunif_err (ε / (T + 1)) hε').mono fun r hr ↦ ?_
    have herr_nn : 0 ≤ 2 * β (φ r) * K_norm + Real.sqrt 2 * dist (f_seq (φ r)) f_lim :=
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two (hβ_mem (φ r)).1.le) hK_pos.le)
        (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at hr
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      (intervalIntegrable_stepSeq (fun n ↦ ((hprops (φ r)).2.1 _ ((hprops (φ r)).2.2.1 n).1).2)
        (hβ_mem (φ r)).1 0 s) (hx_cont.intervalIntegrable 0 s)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (T + 1))
      fun u hu ↦ ?_).trans_lt ?_
    · rw [Set.uIoc_of_le hs.1] at hu
      have hu_I : u ∈ I := ⟨hu.1.le, hu.2.trans hs.2⟩
      refine (norm_le_pairNorm _).trans ?_
      have h1 := ((hprops (φ r)).2.2.2.2 u hu_I.1).2
      have h2 : pairNorm (F (φ r) u - x u) ≤ Real.sqrt 2 * dist (f_seq (φ r)) f_lim := by
        rw [hx_eq_lim hu_I]
        exact (pairNorm_le_sqrt_two_mul_norm _).trans (mul_le_mul_of_nonneg_left
          (dist_eq_norm (F (φ r) u) (f_lim ⟨u, hu_I⟩) ▸
            BoundedContinuousFunction.dist_coe_le_dist (f := f_seq (φ r)) (g := f_lim)
              ⟨u, hu_I⟩)
          (Real.sqrt_nonneg 2))
      have hsp : X (φ r) ⌊u / β (φ r)⌋₊ - x u =
          (nacflScaledProcess N h d_dur sel (β (φ r)) (y (φ r)) (ω (φ r)) u - F (φ r) u) +
          (F (φ r) u - x u) := by
        dsimp only [X]; rw [nacflScaledProcess_apply]; abel
      rw [hsp]; exact (pairNorm_add_le _ _).trans ((add_le_add h1 h2).trans hr.le)
    · rw [sub_zero, abs_of_nonneg hs.1]
      have hT1 : 0 < T + 1 := by positivity
      calc ε / (T + 1) * s ≤ ε / (T + 1) * T := mul_le_mul_of_nonneg_left hs.2 (by positivity)
        _ < ε / (T + 1) * (T + 1) := mul_lt_mul_of_pos_left (lt_add_one T) hε'
        _ = ε := div_mul_cancel₀ ε hT1.ne'
  have hV_int_lim : Tendsto (fun r ↦ ∫ u in (0 : ℝ)..s, V (φ r) ⌊u / β (φ r)⌋₊)
      atTop (𝓝 (∫ u in (0 : ℝ)..s, ffwTarget q_max N h d_dur μ (x u))) := by
    rw [Metric.tendsto_nhds]; intro ε_goal hε_goal
    set M_scale : ℝ := 3 * T + 2 * K_norm + 1
    set ε : ℝ := ε_goal / (2 * M_scale)
    have hε : 0 < ε := div_pos hε_goal (by positivity)
    have hne_C : (Finset.univ : Finset C).Nonempty := by
      have := hM.nonempty; exact Finset.univ_nonempty
    have hδ₁_ex : ∀ c : C, ∃ δ > 0, ∀ z₁ ∈ K_box, ∀ z₂ ∈ K_box,
        dist z₁ z₂ < δ → dist (Φ_act c z₁) (Φ_act c z₂) < ε :=
      fun c ↦ Metric.uniformContinuousOn_iff.mp (hΦ_ucont c) ε hε
    choose δ₁_of hδ₁_pos hδ₁_spec using hδ₁_ex
    set δ₁ : ℝ := Finset.univ.inf' hne_C δ₁_of
    have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff hne_C).mpr fun c _ ↦ hδ₁_pos c
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.uniformContinuousOn_iff.mp htar_ucont ε hε
    obtain ⟨δ₃, hδ₃, hδ₃_spec⟩ := Metric.uniformContinuousOn_iff.mp hx_ucont (δ₂ / 2)
      (half_pos hδ₂)
    set tail_seq : ℕ → ℝ := fun k ↦ max (Δ k) (T * (β k / Δ k) + β k)
    have htail_lim : Tendsto (tail_seq ∘ φ) atTop (𝓝 0) := by
      have h1 := hΔ_lim.comp hφ_mono.tendsto_atTop
      have h2 : Tendsto (fun r ↦ T * (β (φ r) / Δ (φ r)) + β (φ r)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (hratio_lim.comp hφ_mono.tendsto_atTop)).add
          (hβ_lim.comp hφ_mono.tendsto_atTop)
      simpa [tail_seq, Function.comp_def] using h1.max h2
    have hev1 : ∀ᶠ r in atTop, β (φ r) / Δ (φ r) < 1 / 2 :=
      (Metric.tendsto_nhds.mp (hratio_lim.comp hφ_mono.tendsto_atTop) (1 / 2)
        (by norm_num)).mono fun r hr ↦ by rw [Real.dist_eq, sub_zero] at hr; exact (abs_lt.mp hr).2
    have hev2 : ∀ᶠ r in atTop, Δ (φ r) < min (δ₁ / (2 * K_norm + 1)) δ₃ :=
      (Metric.tendsto_nhds.mp (hΔ_lim.comp hφ_mono.tendsto_atTop)
        (min (δ₁ / (2 * K_norm + 1)) δ₃) (lt_min (div_pos hδ₁ (by positivity)) hδ₃)).mono
        fun r hr ↦ by
          dsimp only [Function.comp_def] at hr
          rw [Real.dist_eq, sub_zero] at hr; exact (abs_lt.mp hr).2
    have hev3 : ∀ᶠ r in atTop, 2 * β (φ r) * K_norm +
        Real.sqrt 2 * dist (f_seq (φ r)) f_lim < δ₂ / 2 :=
      (Metric.tendsto_nhds.mp hunif_err (δ₂ / 2) (half_pos hδ₂)).mono fun r hr ↦ by
        rw [Real.dist_eq, sub_zero] at hr; exact (abs_lt.mp hr).2
    have hev4 : ∀ᶠ r in atTop, ν (φ r) < ε / (max r_hi d_hi + 1) :=
      (Metric.tendsto_nhds.mp (hν_lim.comp hφ_mono.tendsto_atTop) (ε / (max r_hi d_hi + 1))
        (div_pos hε (by
          have : 0 < r_hi := hr_pos.trans_le ((hy_mem 0).1.1.trans (hy_mem 0).1.2)
          positivity))).mono fun r hr ↦ by
            dsimp only [Function.comp_def] at hr
            rw [Real.dist_eq, sub_zero] at hr; exact (abs_lt.mp hr).2
    have hev5 : ∀ᶠ r in atTop, tail_seq (φ r) < ε :=
      (Metric.tendsto_nhds.mp htail_lim ε hε).mono fun r hr ↦ by
        rw [Real.dist_eq, sub_zero] at hr; exact (abs_lt.mp hr).2
    filter_upwards [hev1, hev2, hev3, hev4, hev5] with r hr1 hr2 hr3 hr4 hr5
    set k := φ r
    set L := ⌊Δ k / β k⌋₊
    have hL1 : 1 ≤ L := by
      refine Nat.le_floor ?_
      have h1 : β k < (1 / 2 : ℝ) * Δ k := (div_lt_iff₀ (hΔ_pos k)).mp hr1
      exact (le_div_iff₀ (hβ_mem k).1).mpr (by push_cast; linarith [hΔ_pos k])
    set τ : ℝ := (L : ℝ) * β k
    have hτ_pos : 0 < τ := mul_pos (Nat.cast_pos.mpr hL1) (hβ_mem k).1
    have hτ_le_Δ : τ ≤ Δ k :=
      (le_div_iff₀ (hβ_mem k).1).mp (Nat.floor_le (div_nonneg (hΔ_pos k).le (hβ_mem k).1.le))
    set B_blk : ℕ := min ⌈T / Δ k⌉₊ ⌊s / τ⌋₊
    have hB_tau_le_s : (B_blk : ℝ) * τ ≤ s := by
      have hle : (B_blk : ℝ) ≤ (⌊s / τ⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right hle hτ_pos.le).trans
        ((le_div_iff₀ hτ_pos).mp (Nat.floor_le (div_nonneg hs.1 hτ_pos.le)))
    have htail_len : s - (B_blk : ℝ) * τ ≤ tail_seq k := by
      rcases min_cases ⌈T / Δ k⌉₊ ⌊s / τ⌋₊ with ⟨hBeq, _⟩ | ⟨hBeq, _⟩
      · have hB_cast : (B_blk : ℝ) = (⌈T / Δ k⌉₊ : ℝ) := congrArg Nat.cast hBeq
        rw [hB_cast]
        have hT_le : T ≤ (⌈T / Δ k⌉₊ : ℝ) * Δ k :=
          (div_le_iff₀ (hΔ_pos k)).mp (Nat.le_ceil _)
        have hL_gt : Δ k - β k < τ := by
          have hfl := Nat.sub_one_lt_floor (Δ k / β k)
          have hmul := mul_lt_mul_of_pos_right hfl (hβ_mem k).1
          rw [sub_mul, div_mul_cancel₀ _ (hβ_mem k).1.ne', one_mul] at hmul
          exact hmul
        have hceil_lt : (⌈T / Δ k⌉₊ : ℝ) ≤ T / Δ k + 1 :=
          (Nat.ceil_lt_add_one (div_nonneg hT.le (hΔ_pos k).le)).le
        have h1 : s - (⌈T / Δ k⌉₊ : ℝ) * τ ≤ (⌈T / Δ k⌉₊ : ℝ) * β k := by
          nlinarith [hs.2, (Nat.cast_nonneg (α := ℝ) ⌈T / Δ k⌉₊)]
        have h2 : (⌈T / Δ k⌉₊ : ℝ) * β k ≤ T * (β k / Δ k) + β k := by
          calc (⌈T / Δ k⌉₊ : ℝ) * β k ≤ (T / Δ k + 1) * β k :=
                mul_le_mul_of_nonneg_right hceil_lt (hβ_mem k).1.le
            _ = T * (β k / Δ k) + β k := by ring
        exact (h1.trans h2).trans (le_max_right _ _)
      · have hB_cast : (B_blk : ℝ) = (⌊s / τ⌋₊ : ℝ) := congrArg Nat.cast hBeq
        rw [hB_cast]
        have hlt : s / τ < (⌊s / τ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hs_lt : s - (⌊s / τ⌋₊ : ℝ) * τ ≤ τ := by
          have := (div_lt_iff₀ hτ_pos).mp hlt; linarith
        exact (hs_lt.trans hτ_le_Δ).trans (le_max_left _ _)
    have htar_ext_cont : Continuous (fun u ↦ ffwTarget q_max N h d_dur μ (x u)) :=
      (continuousOn_ffwTarget hass hd μ).comp_continuous hx_cont
        fun u ↦ hK_sub_pos (by
          dsimp only [x]
          exact hx_eq_lim ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩ ▸
            hx_mem_box ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩)
    set H_diff : ℝ → ℝ × ℝ := fun u ↦ V k ⌊u / β k⌋₊ - ffwTarget q_max N h d_dur μ (x u)
    have hH_int (a b : ℝ) : IntervalIntegrable H_diff volume a b :=
      (intervalIntegrable_stepSeq (fun n ↦ ((hprops k).2.1 _ ((hprops k).2.2.1 n).2).2)
        (hβ_mem k).1 a b).sub (htar_ext_cont.intervalIntegrable a b)
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (intervalIntegrable_stepSeq
        (fun n ↦ ((hprops k).2.1 _ ((hprops k).2.2.1 n).2).2) (hβ_mem k).1 0 s)
      (htar_ext_cont.intervalIntegrable 0 s), integral_split_blocks hH_int τ s B_blk]
    have hblk_each (j : ℕ) (hj : j ∈ Finset.range B_blk) :
        ‖∫ u in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), H_diff u‖ ≤ 3 * τ * ε := by
      have hj_lt : j < B_blk := Finset.mem_range.mp hj
      have hj_typ : j < ⌈T / Δ k⌉₊ := hj_lt.trans_le (min_le_left _ _)
      have hj1_le_s : ((j + 1 : ℕ) : ℝ) * τ ≤ s := by
        have hle : ((j + 1 : ℕ) : ℝ) ≤ (B_blk : ℝ) := by exact_mod_cast hj_lt
        exact (mul_le_mul_of_nonneg_right hle hτ_pos.le).trans hB_tau_le_s
      set est_j := X k (j * L)
      have hsplit_j : (∫ u in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), H_diff u) =
          ((∫ u in (((j * L : ℕ) : ℝ) * β k)..(((j * L + L : ℕ) : ℝ) * β k), V k ⌊u / β k⌋₊) -
            τ • ffwTarget q_max N h d_dur μ est_j) +
          ∫ u in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ),
            (ffwTarget q_max N h d_dur μ est_j - ffwTarget q_max N h d_dur μ (x u)) := by
        have ha : ((j * L : ℕ) : ℝ) * β k = (j : ℝ) * τ := by dsimp only [τ]; push_cast; ring
        have hb : ((j * L + L : ℕ) : ℝ) * β k = ((j + 1 : ℕ) : ℝ) * τ := by
          dsimp only [τ]; push_cast; ring
        rw [ha, hb, intervalIntegral.integral_sub
            (intervalIntegrable_stepSeq (fun n ↦ ((hprops k).2.1 _ ((hprops k).2.2.1 n).2).2)
              (hβ_mem k).1 _ _) (htar_ext_cont.intervalIntegrable _ _),
          intervalIntegral.integral_sub intervalIntegrable_const
            (htar_ext_cont.intervalIntegrable _ _), intervalIntegral.integral_const]
        have hlen : ((j + 1 : ℕ) : ℝ) * τ - (j : ℝ) * τ = τ := by push_cast; ring
        rw [hlen]; abel
      have hosc : ∀ i < L,
          ‖(N (vecMap h (sel (X k (j * L + i)) (ω k (j * L + i)))),
              d_dur (sel (X k (j * L + i)) (ω k (j * L + i))) (ω k (j * L + i))) -
            (N (vecMap h (sel est_j (ω k (j * L + i)))),
              d_dur (sel est_j (ω k (j * L + i))) (ω k (j * L + i)))‖ ≤ ε := fun i hi ↦ by
        have hdist_X : dist (X k (j * L + i)) est_j < δ₁ := by
          rw [dist_eq_norm]
          have hpn_lt : pairNorm (X k (j * L + i) - est_j) < δ₁ := by
            have hdist := pairNorm_nacflIterFixed_dist_le hsel_mem
              ⟨(hβ_mem k).1.le, (hβ_mem k).2.le⟩
              ((hprops k).2.1 _ (hy_mem k)).1
              (fun q hq c ↦ ((hprops k).2.1 _ ⟨⟨hr_lo.trans (hass.norm_vecMap_mem_Icc hq).1,
                (hass.norm_vecMap_mem_Icc hq).2.trans hr_hi⟩, hd_bounds q hq c⟩).1)
              (ω k) (j * L + i) (j * L)
            have hsub_i : |((j * L + i : ℕ) : ℝ) - ((j * L : ℕ) : ℝ)| ≤ (L : ℝ) := by
              rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg i)]
              exact_mod_cast hi.le
            have h1 : 2 * β k * K_norm * |((j * L + i : ℕ) : ℝ) - ((j * L : ℕ) : ℝ)| ≤
                2 * K_norm * τ := by
              calc 2 * β k * K_norm * |((j * L + i : ℕ) : ℝ) - ((j * L : ℕ) : ℝ)|
                  ≤ 2 * β k * K_norm * (L : ℝ) :=
                    mul_le_mul_of_nonneg_left hsub_i
                      (by linarith [mul_nonneg (hβ_mem k).1.le hK_pos.le])
                _ = 2 * K_norm * τ := by dsimp only [τ]; ring
            have h2 : Δ k < δ₁ / (2 * K_norm + 1) := hr2.trans_le (min_le_left _ _)
            have h3 : (2 * K_norm + 1) * Δ k < δ₁ := (lt_div_iff₀' (by linarith)).mp h2
            change pairNorm (X k (j * L + i) - est_j) ≤ _ at hdist
            nlinarith [hτ_le_Δ, hK_pos, hΔ_pos k]
          exact (norm_le_pairNorm _).trans_lt hpn_lt
        have hlt_c := hδ₁_spec (ω k (j * L + i)) _ ((hprops k).2.2.1 _).1 _
          ((hprops k).2.2.1 _).1 (hdist_X.trans_le (Finset.inf'_le _ (Finset.mem_univ _)))
        rw [dist_eq_norm] at hlt_c; exact hlt_c.le
      have hp1 := single_block_V_error hass hd hM hsel hr_pos hr_lo hr_hi hd_pos hd_bounds
        (hβ_mem k) (hν_pos k).le hε.le (hy_mem k) hL1 j ((htyp k) j hj_typ) hosc
      have hν_prod : ν k * max r_hi d_hi ≤ ε := by
        have hr_hi_pos : 0 < r_hi := hr_pos.trans_le ((hy_mem 0).1.1.trans (hy_mem 0).1.2)
        have hmx_nn : 0 ≤ max r_hi d_hi := hr_hi_pos.le.trans (le_max_left _ _)
        have h1 := (lt_div_iff₀ (by positivity)).mp hr4
        nlinarith [hν_pos k]
      have hp1' : ‖(∫ u in (((j * L : ℕ) : ℝ) * β k)..(((j * L + L : ℕ) : ℝ) * β k),
          V k ⌊u / β k⌋₊) - τ • ffwTarget q_max N h d_dur μ est_j‖ ≤ 2 * τ * ε :=
        hp1.trans (by nlinarith [hτ_pos])
      have hp2 : ‖∫ u in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ),
          (ffwTarget q_max N h d_dur μ est_j - ffwTarget q_max N h d_dur μ (x u))‖ ≤ τ * ε := by
        have hlo_j : (j : ℝ) * τ ≤ ((j + 1 : ℕ) : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hτ_pos.le
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε)
          fun u hu ↦ ?_).trans_eq ?_
        · rw [Set.uIoc_of_le hlo_j] at hu
          have ht_j_I : (j : ℝ) * τ ∈ I :=
            ⟨mul_nonneg (Nat.cast_nonneg j) hτ_pos.le,
              (hlo_j.trans hj1_le_s).trans hs.2⟩
          have hu_I : u ∈ I := ⟨ht_j_I.1.trans hu.1.le, (hu.2.trans hj1_le_s).trans hs.2⟩
          have hut_dist : dist u ((j : ℝ) * τ) < δ₃ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
            have hlen : ((j + 1 : ℕ) : ℝ) * τ - (j : ℝ) * τ = τ := by push_cast; ring
            exact ((sub_le_sub_right hu.2 _).trans_eq hlen).trans_lt
              (hτ_le_Δ.trans_lt (hr2.trans_le (min_le_right _ _)))
          have hxu_xtj : dist (x u) (x ((j : ℝ) * τ)) < δ₂ / 2 :=
            hδ₃_spec u hu_I ((j : ℝ) * τ) ht_j_I hut_dist
          have hest_xtj : dist est_j (x ((j : ℝ) * τ)) < δ₂ / 2 := by
            have hfl_eq : ⌊((j : ℝ) * τ) / β k⌋₊ = j * L := by
              have : ((j : ℝ) * τ) / β k = ((j * L : ℕ) : ℝ) := by
                dsimp only [τ]; push_cast; field_simp [(hβ_mem k).1.ne']
              rw [this, Nat.floor_natCast]
            have hsc_eq : est_j = nacflScaledProcess N h d_dur sel (β k) (y k) (ω k)
                ((j : ℝ) * τ) := by simp [nacflScaledProcess_apply, hfl_eq, est_j, X]
            rw [hsc_eq, dist_eq_norm]
            refine ((norm_le_pairNorm _).trans ?_).trans_lt hr3
            have h1 := ((hprops k).2.2.2.2 ((j : ℝ) * τ) ht_j_I.1).2
            have h2 : pairNorm (F k ((j : ℝ) * τ) - x ((j : ℝ) * τ)) ≤
                Real.sqrt 2 * dist (f_seq k) f_lim := by
              rw [hx_eq_lim ht_j_I]
              exact (pairNorm_le_sqrt_two_mul_norm _).trans (mul_le_mul_of_nonneg_left
                (dist_eq_norm (F k ((j : ℝ) * τ)) (f_lim ⟨_, ht_j_I⟩) ▸
                  BoundedContinuousFunction.dist_coe_le_dist (f := f_seq k) (g := f_lim)
                    ⟨_, ht_j_I⟩)
                (Real.sqrt_nonneg 2))
            have hsp : nacflScaledProcess N h d_dur sel (β k) (y k) (ω k) ((j : ℝ) * τ) -
                x ((j : ℝ) * τ) =
                (nacflScaledProcess N h d_dur sel (β k) (y k) (ω k) ((j : ℝ) * τ) -
                  F k ((j : ℝ) * τ)) + (F k ((j : ℝ) * τ) - x ((j : ℝ) * τ)) := by abel
            rw [hsp]; exact (pairNorm_add_le _ _).trans (add_le_add h1 h2)
          have hdist_tot : dist est_j (x u) < δ₂ := by
            linarith [dist_triangle est_j (x ((j : ℝ) * τ)) (x u),
              dist_comm (x u) (x ((j : ℝ) * τ))]
          rw [← dist_eq_norm]
          exact (hδ₂_spec est_j ((hprops k).2.2.1 _).1 (x u) (hx_mem_box hu_I) hdist_tot).le
        · have hlen : ((j + 1 : ℕ) : ℝ) * τ - (j : ℝ) * τ = τ := by push_cast; ring
          rw [hlen, abs_of_pos hτ_pos, mul_comm]
      rw [hsplit_j]
      linarith [norm_add_le
        ((∫ u in (((j * L : ℕ) : ℝ) * β k)..(((j * L + L : ℕ) : ℝ) * β k), V k ⌊u / β k⌋₊) -
          τ • ffwTarget q_max N h d_dur μ est_j)
        (∫ u in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ),
          (ffwTarget q_max N h d_dur μ est_j - ffwTarget q_max N h d_dur μ (x u)))]
    have hsum_blk : ‖∑ j ∈ Finset.range B_blk,
        ∫ u in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), H_diff u‖ ≤ 3 * T * ε := by
      calc ‖∑ j ∈ Finset.range B_blk,
            ∫ u in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), H_diff u‖
          ≤ ∑ j ∈ Finset.range B_blk,
              ‖∫ u in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), H_diff u‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range B_blk, 3 * τ * ε := Finset.sum_le_sum hblk_each
        _ = 3 * ((B_blk : ℝ) * τ) * ε := by simp; ring
        _ ≤ 3 * T * ε := by nlinarith [hB_tau_le_s, hs.2, hε]
    have htail_norm : ‖∫ u in ((B_blk : ℝ) * τ)..s, H_diff u‖ ≤ 2 * K_norm * ε := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * K_norm)
        fun u hu ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le hB_tau_le_s] at hu
        have hu_I : u ∈ I :=
          ⟨(mul_nonneg (Nat.cast_nonneg B_blk) hτ_pos.le).trans hu.1.le, hu.2.trans hs.2⟩
        have h1 := ((hprops k).2.1 _ ((hprops k).2.2.1 ⌊u / β k⌋₊).2).2
        have htar_box : ffwTarget q_max N h d_dur μ (x u) ∈ K_box := by
          rw [ffwTarget_apply]
          have hsum {lo hi : ℝ} {g : C → ℝ} (hg : ∀ c, g c ∈ Set.Icc lo hi) :
              (∑ c : C, μ c * g c) ∈ Set.Icc lo hi :=
            ⟨(one_mul lo).symm.trans_le <| hM.sum_mu ▸ (Finset.sum_mul _ _ lo).trans_le
              (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hg c).1 (hM.mu_nonneg c)),
             (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hg c).2
              (hM.mu_nonneg c)).trans_eq
              ((Finset.sum_mul _ _ hi).symm.trans (by rw [hM.sum_mu, one_mul]))⟩
          have hgs := isGreedyNACFLSelector_iff.mp
            (isGreedyNACFLSelector_nacflGreedySel hass hd.commDelay) (x u)
          exact ⟨hsum fun c ↦ ⟨hr_lo.trans (hass.norm_vecMap_mem_Icc (hgs c).1).1,
            (hass.norm_vecMap_mem_Icc (hgs c).1).2.trans hr_hi⟩,
            hsum fun c ↦ hd_bounds _ (hgs c).1 c⟩
        have h2 := ((hprops k).2.1 _ htar_box).2
        exact (norm_sub_le _ _).trans (by linarith)
      · rw [abs_of_nonneg (sub_nonneg.mpr hB_tau_le_s)]
        nlinarith [htail_len, hr5, hK_pos]
    have htot : ‖(∑ j ∈ Finset.range B_blk,
          ∫ u in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), H_diff u) +
        ∫ u in ((B_blk : ℝ) * τ)..s, H_diff u‖ ≤ (3 * T + 2 * K_norm) * ε :=
      (norm_add_le _ _).trans (by linarith)
    have hlt_goal : (3 * T + 2 * K_norm) * ε < ε_goal := by
      dsimp only [ε, M_scale]
      have hpos_M : 0 < 3 * T + 2 * K_norm + 1 := by positivity
      have h1 : (3 * T + 2 * K_norm) * (ε_goal / (2 * (3 * T + 2 * K_norm + 1))) <
          (3 * T + 2 * K_norm + 1) * (ε_goal / (2 * (3 * T + 2 * K_norm + 1))) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε_goal (by positivity))
      have h2 : (3 * T + 2 * K_norm + 1) * (ε_goal / (2 * (3 * T + 2 * K_norm + 1))) =
          ε_goal / 2 := by field_simp [hpos_M.ne']
      linarith
    exact htot.trans_lt hlt_goal
  have hF_rhs_lim : Tendsto (fun r ↦ F (φ r) s) atTop
      (𝓝 (x 0 + ((∫ u in (0 : ℝ)..s, ffwTarget q_max N h d_dur μ (x u)) -
        ∫ u in (0 : ℝ)..s, x u))) := by
    have hF_split (r : ℕ) : F (φ r) s = y (φ r) +
        ((∫ u in (0 : ℝ)..s, V (φ r) ⌊u / β (φ r)⌋₊) -
          ∫ u in (0 : ℝ)..s, X (φ r) ⌊u / β (φ r)⌋₊) := by
      dsimp only [F]
      rw [intervalIntegral.integral_sub
        (intervalIntegrable_stepSeq (fun n ↦ ((hprops (φ r)).2.1 _ ((hprops (φ r)).2.2.1 n).2).2)
          (hβ_mem (φ r)).1 0 s)
        (intervalIntegrable_stepSeq (fun n ↦ ((hprops (φ r)).2.1 _ ((hprops (φ r)).2.2.1 n).1).2)
          (hβ_mem (φ r)).1 0 s)]
    exact (hy_lim.add (hV_int_lim.sub hX_int_lim)).congr fun r ↦ (hF_split r).symm
  have heq_lim := tendsto_nhds_unique (hpt_lim hs) hF_rhs_lim
  have htar_int : IntervalIntegrable (fun u ↦ ffwTarget q_max N h d_dur μ (x u)) volume 0 s :=
    (htar_x_cont.mono (by rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2)
      ).intervalIntegrable
  rw [heq_lim, ← intervalIntegral.integral_sub htar_int (hx_cont.intervalIntegrable 0 s)]

private lemma exists_subseq_horizon_of_slln (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {ω : ℕ → C} (hω : ∀ c : C, Tendsto
      (fun n : ℕ ↦ (((Finset.range n).filter fun k ↦ ω k = c).card : ℝ) / (n : ℝ))
      atTop (𝓝 (μ c)))
    {x₀ : ℝ × ℝ} {r_lo r_hi d_lo d_hi : ℝ} (hr_pos : 0 < r_lo) (hr_lo : r_lo ≤ rMin N h)
    (hr_hi : rMax N h q_max ≤ r_hi) (hd_pos : 0 < d_lo)
    (hd_bounds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi)
    (hx₀_box : x₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi)
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : IsGreedyNACFLSelector m q_max N h d_dur sel)
    {β' : ℕ → ℝ} (hβ'_mem : ∀ k, β' k ∈ Set.Ioo (0 : ℝ) 1) (hβ'_lim : Tendsto β' atTop (𝓝 0))
    {T : ℝ} (hT : 0 < T) :
    let K_box := Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x : ℝ → ℝ × ℝ, Continuous x ∧ x 0 = x₀ ∧
      (∀ s ∈ Set.Icc 0 T, x s ∈ K_box ∧
        x s = x₀ + ∫ u in (0 : ℝ)..s, (ffwTarget q_max N h d_dur μ (x u) - x u)) ∧
      Tendsto (fun k ↦ ⨆ s ∈ Set.Icc 0 T,
        pairNorm (nacflScaledProcess N h d_dur sel (β' (σ k)) x₀ ω s - x s)) atTop (𝓝 0) := by
  intro K_box
  set Δ_r : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 1)
  set ν_r : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 1)
  have hΔ_pos (r : ℕ) : 0 < Δ_r r := by dsimp [Δ_r]; positivity
  have hby_r (r : ℕ) : ∃ b₀ > 0, ∀ b ∈ Set.Ioo 0 b₀, IsBlockTypical μ T (Δ_r r) (ν_r r) b ω :=
    eventually_isBlockTypical_of_slln hM hω hT (hΔ_pos r) (hΔ_pos r)
  choose b₀ hb₀_pos hb₀_typ using hby_r
  have hex_idx (r bound : ℕ) : ∃ k > bound,
      β' k < min (b₀ r) (Δ_r r / ((r : ℝ) + 1)) := by
    have hth : 0 < min (b₀ r) (Δ_r r / ((r : ℝ) + 1)) :=
      lt_min (hb₀_pos r) (div_pos (hΔ_pos r) (by positivity))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hβ'_lim _ hth)
    refine ⟨max N₀ (bound + 1), lt_of_lt_of_le (Nat.lt_succ_self bound) (le_max_right _ _), ?_⟩
    have h1 := hN₀ (max N₀ (bound + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hβ'_mem _).1] at h1
    exact h1
  let ψ : ℕ → ℕ := fun r ↦ Nat.recOn r (hex_idx 0 0).choose
    fun r' prev ↦ (hex_idx (r' + 1) prev).choose
  have hψ_step (r : ℕ) : ψ r < ψ (r + 1) := (hex_idx (r + 1) (ψ r)).choose_spec.1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_step
  have hψ_lt (r : ℕ) : β' (ψ r) < min (b₀ r) (Δ_r r / ((r : ℝ) + 1)) := by
    cases r with
    | zero => exact (hex_idx 0 0).choose_spec.2
    | succ r' => exact (hex_idx (r' + 1) (ψ r')).choose_spec.2
  have hinv_lim : Tendsto Δ_r atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hrat_lim : Tendsto (fun r ↦ β' (ψ r) / Δ_r r) atTop (𝓝 0) := by
    refine squeeze_zero (fun r ↦ div_nonneg (hβ'_mem _).1.le (hΔ_pos r).le) (fun r ↦ ?_) hinv_lim
    have hlt := (div_lt_div_iff_of_pos_right (hΔ_pos r)).mpr
      ((hψ_lt r).trans_le (min_le_right _ _))
    exact hlt.le.trans_eq (by dsimp [Δ_r]; field_simp)
  obtain ⟨φ, hφ_mono, x, hx_cont, _, hx0_lim, hint_eq, hunif⟩ :=
    exists_subseq_isFFWTrajectory_of_blockTypical hass hd hM hT hsel hr_pos hr_lo hr_hi hd_pos
      hd_bounds (fun r ↦ hβ'_mem (ψ r)) hΔ_pos hΔ_pos (hβ'_lim.comp hψ_mono.tendsto_atTop)
      hinv_lim hinv_lim hrat_lim (y := fun _ ↦ x₀) (fun _ ↦ hx₀_box)
      (ω := fun _ ↦ ω) fun r ↦ hb₀_typ r (β' (ψ r))
        ⟨(hβ'_mem (ψ r)).1, (hψ_lt r).trans_le (min_le_left _ _)⟩
  have hx0_eq : x 0 = x₀ := tendsto_nhds_unique hx0_lim tendsto_const_nhds
  exact ⟨ψ ∘ φ, hψ_mono.comp hφ_mono, x, hx_cont, hx0_eq,
    fun s hs ↦ ⟨(hint_eq s hs).1, hx0_eq ▸ (hint_eq s hs).2⟩, hunif⟩

/-- Pathwise subsequential fluid-limit theorem (`prop:fluid_limit`, `main.tex` L1106–1116): for
every deterministic path `ω` satisfying the Markov SLLN, every positive initial state `x₀`, every
greedy selector `sel`, and every step-size sequence `β_k ∈ (0, 1)` with `β_k → 0`, there exists a
subsequence converging uniformly on every compact horizon `[0, T]` to a global `IsFFWTrajectory`. -/
theorem exists_subseq_tendsto_isFFWTrajectory_of_slln (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {ω : ℕ → C} (hω : ∀ c : C, Tendsto
      (fun n : ℕ ↦ (((Finset.range n).filter fun k ↦ ω k = c).card : ℝ) / (n : ℝ))
      atTop (𝓝 (μ c)))
    {x₀ : ℝ × ℝ} (hx₀ : 0 < x₀.1 ∧ 0 < x₀.2)
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : IsGreedyNACFLSelector m q_max N h d_dur sel)
    {β : ℕ → ℝ} (hβ_mem : ∀ k, β k ∈ Set.Ioo (0 : ℝ) 1) (hβ_lim : Tendsto β atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ℝ → ℝ × ℝ,
      IsFFWTrajectory q_max N h d_dur μ x₀ x (fun s ↦ ffwTarget q_max N h d_dur μ (x s)) ∧
      ∀ T > 0, Tendsto (fun k ↦ ⨆ s ∈ Set.Icc 0 T,
        pairNorm (nacflScaledProcess N h d_dur sel (β (φ k)) x₀ ω s - x s)) atTop (𝓝 0) := by
  obtain ⟨d_min, d_max, hd_min_pos, _, hdb⟩ := hd.commDelay.bounded_pos
  set r_lo := min x₀.1 (rMin N h)
  set r_hi := max x₀.1 (rMax N h q_max)
  set d_lo := min x₀.2 d_min
  set d_hi := max x₀.2 d_max
  set K_box := Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi
  have hr_pos : 0 < r_lo := lt_min hx₀.1 hass.rMin_pos
  have hd_pos : 0 < d_lo := lt_min hx₀.2 hd_min_pos
  have hr_lo : r_lo ≤ rMin N h := min_le_right _ _
  have hr_hi : rMax N h q_max ≤ r_hi := le_max_right _ _
  have hd_bds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi :=
    fun q hq c ↦ ⟨(min_le_right _ _).trans (hdb q hq c).1,
      (hdb q hq c).2.trans (le_max_right _ _)⟩
  have hx₀_box : x₀ ∈ K_box :=
    ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩
  let StepType := {Φ : ℕ → ℕ // StrictMono Φ} × (ℝ → ℝ × ℝ)
  have hnext (M_idx : ℕ) (prev : {Φ : ℕ → ℕ // StrictMono Φ}) :
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x_M : ℝ → ℝ × ℝ, Continuous x_M ∧ x_M 0 = x₀ ∧
        (∀ s ∈ Set.Icc 0 ((M_idx : ℝ) + 1), x_M s ∈ K_box ∧
          x_M s = x₀ + ∫ u in (0 : ℝ)..s, (ffwTarget q_max N h d_dur μ (x_M u) - x_M u)) ∧
        Tendsto (fun k ↦ ⨆ s ∈ Set.Icc 0 ((M_idx : ℝ) + 1),
          pairNorm (nacflScaledProcess N h d_dur sel (β (prev.1 (σ k))) x₀ ω s - x_M s))
          atTop (𝓝 0) :=
    exists_subseq_horizon_of_slln hass hd hM hω hr_pos hr_lo hr_hi hd_pos hd_bds hx₀_box hsel
      (fun k ↦ hβ_mem (prev.1 k)) (hβ_lim.comp prev.2.tendsto_atTop) (by positivity)
  let chain : ℕ → StepType := fun M_idx ↦ Nat.recOn M_idx
    (let h0 := hnext 0 ⟨id, strictMono_id⟩
     (⟨h0.choose, h0.choose_spec.1⟩, h0.choose_spec.2.choose))
    fun M' prev ↦
      let hm := hnext (M' + 1) prev.1
      (⟨prev.1.1 ∘ hm.choose, prev.1.2.comp hm.choose_spec.1⟩, hm.choose_spec.2.choose)
  let Φ_seq : ℕ → ℕ → ℕ := fun M_idx ↦ (chain M_idx).1.1
  let x_seq : ℕ → ℝ → ℝ × ℝ := fun M_idx ↦ (chain M_idx).2
  have hΦ_mono (M_idx : ℕ) : StrictMono (Φ_seq M_idx) := (chain M_idx).1.2
  have hstep_spec (M_idx : ℕ) : Continuous (x_seq M_idx) ∧ x_seq M_idx 0 = x₀ ∧
      (∀ s ∈ Set.Icc 0 ((M_idx : ℝ) + 1), x_seq M_idx s ∈ K_box ∧
        x_seq M_idx s = x₀ +
          ∫ u in (0 : ℝ)..s, (ffwTarget q_max N h d_dur μ (x_seq M_idx u) - x_seq M_idx u)) ∧
      Tendsto (fun k ↦ ⨆ s ∈ Set.Icc 0 ((M_idx : ℝ) + 1),
        pairNorm (nacflScaledProcess N h d_dur sel (β (Φ_seq M_idx k)) x₀ ω s - x_seq M_idx s))
        atTop (𝓝 0) := by
    cases M_idx with
    | zero => exact (hnext 0 ⟨id, strictMono_id⟩).choose_spec.2.choose_spec
    | succ M' => exact (hnext (M' + 1) (chain M').1).choose_spec.2.choose_spec
  have hΦ_succ (M_idx : ℕ) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ Φ_seq (M_idx + 1) = Φ_seq M_idx ∘ σ :=
    ⟨(hnext (M_idx + 1) (chain M_idx).1).choose,
     (hnext (M_idx + 1) (chain M_idx).1).choose_spec.1, rfl⟩
  let φ : ℕ → ℕ := fun k ↦ Φ_seq k k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨σ, hσ, heq⟩ := hΦ_succ k
    dsimp only [φ]
    rw [heq, Function.comp_apply]
    exact (hΦ_mono k) (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hσ.id_le (k + 1)))
  have hφ_tail (M_idx : ℕ) : ∀ e z : ℕ, M_idx + e ≤ z →
      ∃ m ≥ z, Φ_seq (M_idx + e) z = Φ_seq M_idx m := by
    intro e; induction e with
    | zero => intro z _; exact ⟨z, le_rfl, rfl⟩
    | succ e ihe =>
      intro z hz
      obtain ⟨σ', hσ', heq'⟩ := hΦ_succ (M_idx + e)
      have hge' : z ≤ σ' z := hσ'.id_le z
      obtain ⟨m, hm, hmeq⟩ := ihe (σ' z) (by omega)
      exact ⟨m, hge'.trans hm, by rw [Nat.add_succ, heq', Function.comp_apply, hmeq]⟩
  have hbdd_M (M_idx k : ℕ) {u : ℝ} (hu : u ∈ Set.Icc 0 ((M_idx : ℝ) + 1)) :
      pairNorm (nacflScaledProcess N h d_dur sel (β (φ k)) x₀ ω u - x_seq M_idx u) ≤
        2 * Real.sqrt (r_hi ^ 2 + d_hi ^ 2) := by
    have hK_norm := plinInterp_props hass (fun e c ↦ (isGreedyNACFLSelector_iff.mp hsel e c).1)
      hr_pos hr_lo hr_hi hd_pos hd_bds (hβ_mem (φ k)) hx₀_box ω
    have h1 := (hK_norm.2.1 _ (hK_norm.2.2.1 ⌊u / β (φ k)⌋₊).1).1
    have h2 := (hK_norm.2.1 _ ((hstep_spec M_idx).2.2.1 u hu).1).1
    rw [nacflScaledProcess_apply]
    exact (pairNorm_sub_le _ _).trans (by linarith)
  have hφ_unif (M_idx : ℕ) : Tendsto (fun k ↦ ⨆ s ∈ Set.Icc 0 ((M_idx : ℝ) + 1),
      pairNorm (nacflScaledProcess N h d_dur sel (β (φ k)) x₀ ω s - x_seq M_idx s))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hstep_spec M_idx).2.2.2 ε hε
    refine ⟨max M_idx N₀, fun k hk ↦ ?_⟩
    have hk_eq : M_idx + (k - M_idx) = k := Nat.add_sub_cancel' ((le_max_left _ _).trans hk)
    obtain ⟨m, hm, hmeq⟩ := hφ_tail M_idx (k - M_idx) k hk_eq.le
    rw [hk_eq] at hmeq
    dsimp only [φ]
    rw [hmeq]
    exact hN₀ m (((le_max_right _ _).trans hk).trans hm)
  have hpt_φ (M_idx : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 ((M_idx : ℝ) + 1)) :
      Tendsto (fun k ↦ nacflScaledProcess N h d_dur sel (β (φ k)) x₀ ω s)
        atTop (𝓝 (x_seq M_idx s)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    refine (Metric.tendsto_nhds.mp (hφ_unif M_idx) ε hε).mono fun k hk ↦ ?_
    rw [Real.dist_eq, sub_zero] at hk
    rw [dist_eq_norm]
    have hle_sup := (biSup_Icc_nonneg_and_le (by positivity) (by positivity)
      (fun _ _ ↦ pairNorm_nonneg _) fun u hu ↦ hbdd_M M_idx k hu).2.2 s hs
    exact ((norm_le_pairNorm _).trans hle_sup).trans_lt (lt_of_le_of_lt (le_abs_self _) hk)
  have hx_agree {M₁ M₂ : ℕ} {s : ℝ} (hs₁ : s ∈ Set.Icc 0 ((M₁ : ℝ) + 1))
      (hs₂ : s ∈ Set.Icc 0 ((M₂ : ℝ) + 1)) : x_seq M₁ s = x_seq M₂ s :=
    tendsto_nhds_unique (hpt_φ M₁ hs₁) (hpt_φ M₂ hs₂)
  let x_nn : ℝ → ℝ × ℝ := fun s ↦ x_seq ⌊max 0 s⌋₊ (max 0 s)
  have hx_nn_eq (M_idx : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 ((M_idx : ℝ) + 1)) :
      x_nn s = x_seq M_idx s := by
    dsimp only [x_nn]
    rw [max_eq_right hs.1]
    exact hx_agree ⟨hs.1, (Nat.lt_floor_add_one s).le⟩ hs
  have hx_nn_cont : ContinuousOn x_nn (Set.Ici 0) := by
    intro s hs
    set M_idx := ⌊s⌋₊ + 1
    have hs_lt : s < (M_idx : ℝ) + 1 := by
      dsimp only [M_idx]; push_cast; linarith [Nat.lt_floor_add_one s]
    have hcont_M : ContinuousWithinAt (x_seq M_idx) (Set.Ici 0) s :=
      (hstep_spec M_idx).1.continuousWithinAt
    refine hcont_M.congr_of_eventuallyEq ?_ (hx_nn_eq M_idx ⟨hs, hs_lt.le⟩)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs_lt), self_mem_nhdsWithin] with u hu₁ hu₂
    exact hx_nn_eq M_idx ⟨hu₂, hu₁.le⟩
  have hK_sub_pos : K_box ⊆ {est : ℝ × ℝ | 0 < est.1 ∧ 0 ≤ est.2} :=
    fun z hz ↦ ⟨hr_pos.trans_le hz.1.1, (hd_pos.trans_le hz.2.1).le⟩
  have hx_nn_box {s : ℝ} (hs : 0 ≤ s) : x_nn s ∈ K_box := by
    rw [hx_nn_eq ⌊s⌋₊ ⟨hs, (Nat.lt_floor_add_one s).le⟩]
    exact ((hstep_spec ⌊s⌋₊).2.2.1 s ⟨hs, (Nat.lt_floor_add_one s).le⟩).1
  let x_clamp : ℝ → ℝ × ℝ := fun u ↦ x_nn (max 0 u)
  have hx_clamp_cont : Continuous x_clamp :=
    hx_nn_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _
  let g_ext : ℝ → ℝ × ℝ := fun u ↦ ffwTarget q_max N h d_dur μ (x_clamp u) - x_clamp u
  have hg_ext_cont : Continuous g_ext :=
    ((continuousOn_ffwTarget hass hd μ).comp_continuous hx_clamp_cont
      fun u ↦ hK_sub_pos (hx_nn_box (le_max_left 0 u))).sub hx_clamp_cont
  let x : ℝ → ℝ × ℝ := fun s ↦ x₀ + ∫ u in (0 : ℝ)..s, g_ext u
  have hx_eq_M (M_idx : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 ((M_idx : ℝ) + 1)) :
      x s = x_seq M_idx s := by
    dsimp only [x]
    rw [((hstep_spec M_idx).2.2.1 s hs).2]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hu
    have hu_M : u ∈ Set.Icc 0 ((M_idx : ℝ) + 1) := ⟨hu.1, hu.2.trans hs.2⟩
    have hcl : x_clamp u = x_seq M_idx u := by
      dsimp only [x_clamp]; rw [max_eq_right hu.1, hx_nn_eq M_idx hu_M]
    dsimp only [g_ext]; rw [hcl]
  refine ⟨φ, hφ_mono, x, ?_, fun T hT ↦ ?_⟩
  · rw [isFFWTrajectory_iff]
    refine ⟨by simp [x], fun s hs ↦ ?_⟩
    have hderiv : HasDerivAt x (g_ext s) s := by
      simpa [x] using (intervalIntegral.integral_hasStrictDerivAt_right
        (hg_ext_cont.intervalIntegrable 0 s)
        (hg_ext_cont.stronglyMeasurableAtFilter volume (𝓝 s))
        hg_ext_cont.continuousAt).hasDerivAt.const_add x₀
    have hxs_eq : x s = x_clamp s := by
      dsimp only [x_clamp]
      rw [max_eq_right hs, hx_nn_eq ⌊s⌋₊ ⟨hs, (Nat.lt_floor_add_one s).le⟩,
        hx_eq_M ⌊s⌋₊ ⟨hs, (Nat.lt_floor_add_one s).le⟩]
    have hg_eq : g_ext s = ffwTarget q_max N h d_dur μ (x s) - x s := by
      dsimp only [g_ext]; rw [← hxs_eq]
    exact ⟨hg_eq ▸ hderiv, ffwTarget_mem_convFeasibleSet hass hd.commDelay μ (x s),
      isMinOn_convFeasibleSet_ffwTarget hass hd.commDelay hM (x s)⟩
  · set M_idx := ⌊T⌋₊
    have hT_le : T ≤ (M_idx : ℝ) + 1 := (Nat.lt_floor_add_one T).le
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) (hφ_unif M_idx)
    · exact (biSup_Icc_nonneg_and_le hT.le (B := 2 * Real.sqrt (r_hi ^ 2 + d_hi ^ 2))
        (by positivity) (fun _ _ ↦ pairNorm_nonneg _) fun s hs ↦ by
          rw [hx_eq_M M_idx ⟨hs.1, hs.2.trans hT_le⟩]
          exact hbdd_M M_idx k ⟨hs.1, hs.2.trans hT_le⟩).1
    · have hsup_M := biSup_Icc_nonneg_and_le (by positivity) (by positivity)
        (fun _ _ ↦ pairNorm_nonneg _) fun u hu ↦ hbdd_M M_idx k hu
      exact (biSup_Icc_nonneg_and_le hT.le hsup_M.1 (fun _ _ ↦ pairNorm_nonneg _) fun s hs ↦ by
        rw [hx_eq_M M_idx ⟨hs.1, hs.2.trans hT_le⟩]
        exact hsup_M.2.2 s ⟨hs.1, hs.2.trans hT_le⟩).2.1

/-- Global existence of a Fluid-Frank-Wolfe trajectory starting from any strictly positive planar
initial state `x₀` (`0 < x₀.1 ∧ 0 < x₀.2`). -/
theorem exists_isFFWTrajectory (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {x₀ : ℝ × ℝ} (hx₀ : 0 < x₀.1 ∧ 0 < x₀.2) :
    ∃ x : ℝ → ℝ × ℝ,
      IsFFWTrajectory q_max N h d_dur μ x₀ x (fun s ↦ ffwTarget q_max N h d_dur μ (x s)) := by
  let _ : MeasurableSpace C := ⊤
  have _ : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  obtain ⟨ω, hω⟩ := (ae_tendsto_empiricalFreq_networkChainLaw hM).exists
  have hβ_mem : ∀ k : ℕ, (1 / ((k : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
    ⟨by positivity, div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hβ_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring
  obtain ⟨_, _, x, hx, _⟩ := exists_subseq_tendsto_isFFWTrajectory_of_slln hass hd hM hω hx₀
    (isGreedyNACFLSelector_nacflGreedySel hass hd.commDelay) hβ_mem hβ_lim
  exact ⟨x, hx⟩

end FluidLimitExistence

end Papers.arxiv_2301_04430
