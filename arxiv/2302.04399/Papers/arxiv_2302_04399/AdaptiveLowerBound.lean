module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v1), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_04399.BatchedDisintegration
public import Papers.arxiv_2302_04399.LowerBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Theorem 5.2: Adaptive Batched Lower Bound

This module formalizes Theorem 5.2 (`\label{thm:lower}`, Section 5, lines 1163–1245) of
Dimitrios Los and Thomas Sauerwald, *Balanced Allocations in Batches: The Tower of Two Choices*
(`arXiv:2302.04399v1`), under standard Lean axioms (`sorry`-free).

For every constant `c_b > 0`, there exists `κ > 0` such that for all `n ≥ 1`, all `b ≥ 1`
with `c_b * n * log n ≤ b`, every adaptive per-batch allocation policy `policy`, and every batch
index `k : ℕ`, under unit ball weights (`Measure.dirac 1`),
`max (Gap(k * b)) (Gap((k + 1) * b)) ≥ κ * √((b / n) * log n)` holds with conditional probability
at least `1 / 2` given `ℱ^{k * b}` (`thm_lower_condExp`) and unconditionally with probability at
least `1 / 2` (`thm_lower`, and `thm_lower_of_dvd` for any `t` divisible by `b`).

## Main declarations

* `Papers.«arxiv-2302.04399».thm_lower_condExp`: conditional probability lower bound given
  `allocFiltration (k * b)`.
* `Papers.«arxiv-2302.04399».thm_lower`: unconditional probability lower bound for consecutive
  batches `k * b` and `(k + 1) * b`.
* `Papers.«arxiv-2302.04399».thm_lower_of_dvd`: unconditional probability lower bound for any
  step `t` divisible by `b`.
-/

public noncomputable section

namespace Papers.arxiv_2302_04399

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

/-! ### 1. Conditional Expectation AE Bridge, Measurability, and Load Helpers -/

private lemma le_condExp_indicator_batch_ae {b k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {E : Set (AllocTraj × (Fin b → BatchStepSpace))}
    (hE : MeasurableSet[(allocFiltration (k * b)).prod inferInstance] E) {α : ℝ}
    (hbound : ∀ᵐ ω ∂allocMeasure μ, α ≤ (batchMeasure b μ).real {z | (ω, z) ∈ E}) :
    ∀ᵐ ω ∂allocMeasure μ,
      α ≤ (allocMeasure μ)[{ω' | (ω', batchDraw b k ω') ∈ E}.indicator (fun _ ↦ (1 : ℝ)) |
        allocFiltration (k * b)] ω := by
  classical
  let F : AllocTraj → (Fin b → BatchStepSpace) → ℝ :=
    fun ω z ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ω, z)
  have hF_meas : Measurable[(allocFiltration (k * b)).prod inferInstance] (Function.uncurry F) :=
    Measurable.ite hE measurable_const measurable_const
  have hjoint_meas : Measurable[inferInstance, (allocFiltration (k * b)).prod inferInstance]
      (fun ω : AllocTraj ↦ (ω, batchDraw b k ω)) :=
    (measurable_id.mono le_rfl (allocFiltration.le (k * b))).prodMk (measurable_batchDraw b k)
  have hF_int : Integrable (fun ω ↦ F ω (batchDraw b k ω)) (allocMeasure μ) := by
    refine (integrable_const (1 : ℝ)).mono' (hF_meas.comp hjoint_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hmem : (ω, batchDraw b k ω) ∈ E <;> simp [F, hmem]
  have hce := condExp_batch_eq_integral hF_meas hF_int
  filter_upwards [hce, hbound] with ω hω hb
  have hind_eq : {ω' | (ω', batchDraw b k ω') ∈ E}.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω' ↦ F ω' (batchDraw b k ω') := by ext ω'; simp [Set.indicator_apply, F]
  rw [hind_eq, hω]
  have hslice : Measurable[inferInstance, (allocFiltration (k * b)).prod inferInstance]
      (fun z : Fin b → BatchStepSpace ↦ (ω, z)) :=
    (@measurable_const AllocTraj (Fin b → BatchStepSpace) (allocFiltration (k * b)) _ ω).prodMk
      measurable_id
  have hEω : MeasurableSet {z | (ω, z) ∈ E} := hslice hE
  have h1 : (fun z ↦ F ω z) = {z | (ω, z) ∈ E}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext z; simp [Set.indicator_apply, F]
  rw [h1, integral_indicator hEω, setIntegral_const, smul_eq_mul, mul_one]
  exact hb

private lemma ae_batchMeasure_weight_eq_one (b : ℕ) :
    ∀ᵐ z ∂batchMeasure b (Measure.dirac (1 : ℝ)), ∀ l : Fin b, (z l).2 = 1 := by
  have hm : MeasurableSet {z : Fin b → BatchStepSpace | ∀ l : Fin b, (z l).2 = 1} := by
    rw [show {z : Fin b → BatchStepSpace | ∀ l : Fin b, (z l).2 = 1} =
        ⋂ l : Fin b, {z : Fin b → BatchStepSpace | (z l).2 = 1} by ext z; simp]
    exact MeasurableSet.iInter fun l ↦
      (measurable_snd.comp (measurable_pi_apply l)) (measurableSet_singleton (1 : ℝ))
  have hlaw := hasLaw_batchDraw b 0 (Measure.dirac (1 : ℝ))
  rw [← hlaw.map_eq, ae_map_iff (measurable_batchDraw b 0).aemeasurable hm]
  exact ae_batchDraw_weight_eq_one b 0

private lemma ae_all_stepWeight_eq_one :
    ∀ᵐ ω ∂allocMeasure (Measure.dirac (1 : ℝ)), ∀ s : ℕ, (ω s).2 = 1 := by
  rw [ae_all_iff]
  intro s
  filter_upwards [ae_batchDraw_weight_eq_one 1 s] with ω hω
  simpa [batchDraw_apply, windowDraw_apply] using hω 0

private lemma measurable_comp_of {α β γ : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSpace γ] {g : β → γ} {f : α → β}
    (hg : Measurable g) (hf : Measurable[mα] f) : Measurable[mα] (g ∘ f) :=
  fun _ hs ↦ hf (hg hs)

private lemma measurable_comp_fil {α β γ : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} [MeasurableSpace γ] {g : β → γ} {f : α → β}
    (hg : Measurable[mβ] g) (hf : Measurable[mα, mβ] f) : Measurable[mα] (g ∘ f) :=
  fun _ hs ↦ hf (hg hs)

private lemma measurable_pi_of {α ι : Type*} {β : ι → Type*} {mα : MeasurableSpace α}
    [∀ i, MeasurableSpace (β i)] {f : α → ∀ i, β i}
    (hf : ∀ i, Measurable[mα] (fun a ↦ f a i)) : Measurable[mα] f :=
  @measurable_pi_iff α ι β mα _ f |>.mpr hf

private lemma measurable_gap (n : ℕ) : Measurable (gap : (Fin n → ℝ) → ℝ) := by
  by_cases hn : 0 < n
  · have hnorm : Measurable (normalizedLoad : (Fin n → ℝ) → Fin n → ℝ) := by
      refine measurable_pi_of fun i ↦ ?_
      rw [show (fun x : Fin n → ℝ ↦ normalizedLoad x i) = fun x ↦ x i - (∑ j, x j) / (n : ℝ) by
        ext x; simp [normalizedLoad_apply, totalWeight_def]]
      exact (measurable_pi_apply i).sub
        ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).div_const _)
    rw [show (gap : (Fin n → ℝ) → ℝ) = fun x ↦ sortDesc (normalizedLoad x) ⟨0, hn⟩ by
      ext x; simp [gap_eq_sortedNormalizedLoad_zero hn, sortedNormalizedLoad_def]]
    exact measurable_comp_of (g := fun y : Fin n → ℝ ↦ y ⟨0, hn⟩)
      (measurable_pi_apply (⟨0, hn⟩ : Fin n)) (measurable_comp_of (measurable_sortDesc n) hnorm)
  · rw [show (gap : (Fin n → ℝ) → ℝ) = fun _ ↦ 0 by ext x; simp [gap_def, hn]]
    exact measurable_const

private lemma measurable_batchSortedUpdate_of {α : Type*} {mα : MeasurableSpace α} {n b : ℕ}
    (hn : 0 < n) {Y P : α → Fin n → ℝ} (hY : Measurable[mα] Y) (hP : Measurable[mα] P)
    {B : α → Fin b → BatchStepSpace} (hB : Measurable[mα] B) :
    Measurable[mα] (fun a ↦
      batchSortedUpdate (Y a) (fun j ↦ sampleBin hn (P a) (B a j).1) (fun j ↦ (B a j).2) b) := by
  have hraw : Measurable[mα] (fun a ↦ batchRawUpdate (Y a)
      (fun j : Fin b ↦ sampleBin hn (P a) (B a j).1) (fun j : Fin b ↦ (B a j).2) b) := by
    refine measurable_pi_of fun i ↦ ?_
    rw [show (fun a ↦ batchRawUpdate (Y a)
          (fun j : Fin b ↦ sampleBin hn (P a) (B a j).1) (fun j : Fin b ↦ (B a j).2) b i) =
        fun a ↦ Y a i + ∑ j : Fin b,
          ((if sampleBin hn (P a) (B a j).1 = i then (B a j).2 else 0) - (B a j).2 / (n : ℝ)) by
      ext a; simp [batchRawUpdate_apply]]
    refine (measurable_comp_of (measurable_pi_apply i) hY).add
      (Finset.measurable_sum _ fun j _ ↦ ?_)
    have hBj := measurable_comp_of (measurable_pi_apply j) hB
    have hw := measurable_comp_of measurable_snd hBj
    have hbin := measurable_comp_of (measurable_uncurry_sampleBin hn)
      (hP.prodMk (measurable_comp_of measurable_fst hBj))
    exact (Measurable.ite (hbin (measurableSet_singleton i)) hw measurable_const).sub
      (hw.div_const _)
  exact measurable_comp_of (g := sortDesc) (measurable_sortDesc n) hraw

private lemma measurable_batchNextGap {n b : ℕ} (hn : 0 < n)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ) :
    Measurable[(allocFiltration (k * b)).prod inferInstance]
      (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦
        gap (batchSortedUpdate (batchSortedLoad hn b policy k p.1)
          (fun j : Fin b ↦ sampleBin hn (policy k p.1) (p.2 j).1)
          (fun j : Fin b ↦ (p.2 j).2) b)) := by
  let mF :=
    (allocFiltration (k * b)).prod (inferInstance : MeasurableSpace (Fin b → BatchStepSpace))
  have hfst : Measurable[mF, allocFiltration (k * b)] Prod.fst :=
    @measurable_fst _ _ (allocFiltration (k * b)) _
  have hsnd : Measurable[mF, inferInstance] Prod.snd :=
    @measurable_snd _ _ (allocFiltration (k * b)) _
  have hY := measurable_comp_fil (measurable_batchSortedLoad hn b hpol.1 k) hfst
  have hP := measurable_comp_fil (hpol.1 k) hfst
  exact measurable_comp_of (measurable_gap n) (measurable_batchSortedUpdate_of hn hY hP hsnd)

private lemma measurable_binCountNat {n b : ℕ} (hn : 0 < n) (p : Fin n → ℝ) (i : Fin n) :
    Measurable (fun w : Fin b → BatchStepSpace ↦
      (Finset.univ.filter (fun l : Fin b ↦ sampleBin hn p (w l).1 = i)).card) := by
  rw [show (fun w : Fin b → BatchStepSpace ↦
        (Finset.univ.filter (fun l : Fin b ↦ sampleBin hn p (w l).1 = i)).card) =
      fun w ↦ ∑ l : Fin b, if sampleBin hn p (w l).1 = i then 1 else 0 by
    ext w; rw [Finset.card_filter]]
  refine Finset.measurable_sum _ fun l _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact ((measurable_sampleBin hn p).comp (measurable_fst.comp (measurable_pi_apply l)))
    (measurableSet_singleton i)

private lemma rawUpdate_dirac_one_apply {n b : ℕ} (hn : 0 < n) (z p : Fin n → ℝ)
    (w : Fin b → BatchStepSpace) (hw : ∀ l : Fin b, (w l).2 = 1) (i : Fin n) :
    batchRawUpdate z (fun l ↦ sampleBin hn p (w l).1) (fun l ↦ (w l).2) b i =
      z i + ((Finset.univ.filter (fun l : Fin b ↦ sampleBin hn p (w l).1 = i)).card : ℝ) -
        (b : ℝ) / (n : ℝ) := by
  simp only [batchRawUpdate_apply, Finset.filter_true_of_mem fun (j : Fin b) _ ↦ j.isLt]
  rw [Finset.sum_sub_distrib]
  have hs1 : (∑ x : Fin b, if sampleBin hn p (w x).1 = i then (w x).2 else 0) =
      ((Finset.univ.filter (fun l : Fin b ↦ sampleBin hn p (w l).1 = i)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_congr rfl (fun l _ ↦ hw l), Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hs2 : (∑ x : Fin b, (w x).2 / (n : ℝ)) = (b : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_congr rfl (fun l _ ↦ hw l), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hs1, hs2]; ring

private lemma gap_batchSortedUpdate_dirac_one_ge_of_count {n b : ℕ} (hn : 0 < n)
    {z : Fin n → ℝ} (hz : (∑ i : Fin n, z i) = 0) (p : Fin n → ℝ)
    (w : Fin b → BatchStepSpace) (hw : ∀ l : Fin b, (w l).2 = 1) (i : Fin n) :
    z i + ((Finset.univ.filter (fun l : Fin b ↦ sampleBin hn p (w l).1 = i)).card : ℝ) -
        (b : ℝ) / (n : ℝ) ≤
      gap (batchSortedUpdate z (fun l ↦ sampleBin hn p (w l).1) (fun l ↦ (w l).2) b) := by
  let raw := batchRawUpdate z (fun l ↦ sampleBin hn p (w l).1) (fun l ↦ (w l).2) b
  have hsum0 : (∑ j : Fin n, raw j) = 0 := by
    dsimp only [raw]; rw [sum_batchRawUpdate_eq hn, hz]
  rw [batchSortedUpdate_def, gap_sortDesc_of_sum_eq_zero hsum0]
  have hnorm : normalizedLoad raw i =
      z i + ((Finset.univ.filter (fun l : Fin b ↦ sampleBin hn p (w l).1 = i)).card : ℝ) -
        (b : ℝ) / (n : ℝ) := by
    rw [normalizedLoad_apply, totalWeight_def, hsum0, zero_div, sub_zero]
    exact rawUpdate_dirac_one_apply hn z p w hw i
  exact hnorm ▸ normalizedLoad_le_gap raw i

private lemma gap_batchSortedUpdate_dirac_one_ge_of_count_neg {n b : ℕ} (hn2 : 2 ≤ n)
    {z : Fin n → ℝ} (hz : (∑ i : Fin n, z i) = 0) (p : Fin n → ℝ)
    (w : Fin b → BatchStepSpace) (hw : ∀ l : Fin b, (w l).2 = 1) (i : Fin n) {θ : ℝ}
    (hi : z i + ((Finset.univ.filter
        (fun l : Fin b ↦ sampleBin (by omega) p (w l).1 = i)).card : ℝ) -
        (b : ℝ) / (n : ℝ) ≤ -(((n : ℝ) - 1) * θ)) :
    θ ≤ gap (batchSortedUpdate z (fun l ↦ sampleBin (by omega) p (w l).1)
        (fun l ↦ (w l).2) b) := by
  have hn : 0 < n := by omega
  let raw := batchRawUpdate z (fun l ↦ sampleBin hn p (w l).1) (fun l ↦ (w l).2) b
  have hsum0 : (∑ j : Fin n, raw j) = 0 := by
    dsimp only [raw]; rw [sum_batchRawUpdate_eq hn, hz]
  have hraw_i := rawUpdate_dirac_one_apply hn z p w hw i
  have hsum_erase : (∑ j ∈ Finset.univ.erase i, raw j) = -raw i := by
    linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin n)) raw (Finset.mem_univ i)]
  have hnorm_eq : ∀ j : Fin n, normalizedLoad raw j = raw j := fun j ↦ by
    rw [normalizedLoad_apply, totalWeight_def, hsum0, zero_div, sub_zero]
  have hsum_le : (∑ j ∈ Finset.univ.erase i, raw j) ≤ ((n : ℝ) - 1) * gap raw := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦
      (hnorm_eq j) ▸ normalizedLoad_le_gap raw j
    have hcard : ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    rwa [Finset.sum_const, nsmul_eq_mul, hcard] at h1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
  have hle : ((n : ℝ) - 1) * θ ≤ ((n : ℝ) - 1) * gap raw := by
    linarith [hraw_i, hsum_erase, hsum_le]
  rw [batchSortedUpdate_def, gap_sortDesc_of_sum_eq_zero hsum0]
  exact le_of_mul_le_mul_left hle hn1_pos

private def goodBatch {n : ℕ} (hn : 0 < n) (b : ℕ) (z p : Fin n → ℝ) (θ : ℝ) :
    Set (Fin b → BatchStepSpace) :=
  {w : Fin b → BatchStepSpace |
    θ ≤ max (z ⟨0, hn⟩)
      (gap (batchSortedUpdate z (fun l : Fin b ↦ sampleBin hn p (w l).1)
        (fun l : Fin b ↦ (w l).2) b))}

private lemma goodBatch_eq_univ_of_le {n : ℕ} (hn : 0 < n) {b : ℕ} {z p : Fin n → ℝ} {θ : ℝ}
    (hz : θ ≤ z ⟨0, hn⟩) : goodBatch hn b z p θ = Set.univ := by
  ext w; simp only [goodBatch, Set.mem_ofPred_eq, Set.mem_univ, iff_true, le_max_iff]
  exact Or.inl hz

private lemma mem_goodBatch_of_le_gap {n : ℕ} (hn : 0 < n) {b : ℕ} {z p : Fin n → ℝ} {θ : ℝ}
    {w : Fin b → BatchStepSpace}
    (h : θ ≤ gap (batchSortedUpdate z (fun l : Fin b ↦ sampleBin hn p (w l).1)
      (fun l : Fin b ↦ (w l).2) b)) : w ∈ goodBatch hn b z p θ :=
  le_max_of_le_right h

private lemma measurableSet_goodBatch {n : ℕ} (hn : 0 < n) (b : ℕ) (z p : Fin n → ℝ) (θ : ℝ) :
    MeasurableSet (goodBatch hn b z p θ) :=
  measurableSet_le measurable_const (measurable_const.max (measurable_comp_of (g := gap)
    (measurable_gap n)
    (measurable_batchSortedUpdate_of hn measurable_const measurable_const measurable_id)))

/-! ### 2. Binomial Concentration, Exact Balance, and Mode Upper Bounds -/

private lemma binomial_chebyshev_lower_le (b : ℕ) (hb : 0 < (b : ℝ)) (p : unitInterval) :
    Bin(b, p).real {k : ℕ | (k : ℝ) < (b : ℝ) * (p : ℝ) - 2 * Real.sqrt (b : ℝ)} ≤ 1 / 16 := by
  have hmean : ∫ x : ℝ, x ∂Bin(ℝ, b, p) = (p : ℝ) * b :=
    integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, b, p)))
  have hsq : ∫ x : ℝ, x ^ 2 ∂Bin(ℝ, b, p) = (p : ℝ) * (1 - p) * b + ((p : ℝ) * b) ^ 2 :=
    TauCeti.Probability.integral_sq_id_map_cast_binomial b p
  have h1 : (∑ k ∈ Finset.Iic b, Bin(b, p).real {k}) = 1 := by
    have htot : ∫ _ : ℝ, (1 : ℝ) ∂Bin(ℝ, b, p) = 1 := by simp
    rw [integral_map_cast_binomial] at htot
    simpa only [binomial_real_singleton, smul_eq_mul, mul_one] using htot
  rw [integral_map_cast_binomial] at hmean hsq
  simp only [smul_eq_mul, ← binomial_real_singleton] at hmean hsq
  have hvar : (∑ k ∈ Finset.Iic b, Bin(b, p).real {k} * ((k : ℝ) - (b : ℝ) * (p : ℝ)) ^ 2) =
      (p : ℝ) * (1 - (p : ℝ)) * (b : ℝ) := by
    have hexp :
        (∑ k ∈ Finset.Iic b, Bin(b, p).real {k} * ((k : ℝ) - (b : ℝ) * (p : ℝ)) ^ 2) =
          (∑ k ∈ Finset.Iic b, Bin(b, p).real {k} * (k : ℝ) ^ 2) -
            2 * ((p : ℝ) * b) * (∑ k ∈ Finset.Iic b, Bin(b, p).real {k} * (k : ℝ)) +
            ((p : ℝ) * b) ^ 2 * (∑ k ∈ Finset.Iic b, Bin(b, p).real {k}) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, hsq, hmean, h1]; ring
  let S : Finset ℕ := (Finset.Iic b).filter
    (fun k : ℕ ↦ (k : ℝ) < (b : ℝ) * (p : ℝ) - 2 * Real.sqrt (b : ℝ))
  have hset_ae : ({k : ℕ | (k : ℝ) < (b : ℝ) * (p : ℝ) - 2 * Real.sqrt (b : ℝ)} : Set ℕ)
      =ᵐ[Bin(b, p)] (S : Set ℕ) :=
    (ProbabilityTheory.ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(b, p)))).mono fun k hk ↦ by
      rw [Set.mem_ofPred_eq, Finset.mem_coe]
      dsimp only [S]
      rw [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨fun h ↦ ⟨hk, h⟩, And.right⟩
  rw [measureReal_congr hset_ae, ← sum_measureReal_singleton]
  have hmul : 4 * (b : ℝ) * (∑ k ∈ S, Bin(b, p).real {k}) ≤ (b : ℝ) / 4 := by
    calc
      4 * (b : ℝ) * (∑ k ∈ S, Bin(b, p).real {k})
        = ∑ k ∈ S, Bin(b, p).real {k} * (4 * (b : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ k ∈ S, Bin(b, p).real {k} * ((k : ℝ) - (b : ℝ) * (p : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          have hsq' := pow_le_pow_left₀ (by positivity)
            (by linarith [(Finset.mem_filter.mp hk).2] :
              2 * Real.sqrt (b : ℝ) ≤ (b : ℝ) * (p : ℝ) - (k : ℝ)) 2
          rw [mul_pow, Real.sq_sqrt hb.le] at hsq'
          linarith [show ((b : ℝ) * (p : ℝ) - (k : ℝ)) ^ 2 = ((k : ℝ) - (b : ℝ) * (p : ℝ)) ^ 2
            by ring]
      _ ≤ ∑ k ∈ Finset.Iic b, Bin(b, p).real {k} * ((k : ℝ) - (b : ℝ) * (p : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            mul_nonneg measureReal_nonneg (sq_nonneg _)
      _ = (p : ℝ) * (1 - (p : ℝ)) * (b : ℝ) := hvar
      _ ≤ (b : ℝ) / 4 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2), hb]
  nlinarith

private lemma goodBatch_ge_of_chebyshev {n b : ℕ} (hn : 0 < n) (hb : 0 < (b : ℝ))
    {z p : Fin n → ℝ} (hz : (∑ i : Fin n, z i) = 0) (hp : IsProbVec p) {θ : ℝ} (j : Fin n)
    (hcheb : 2 * Real.sqrt (b : ℝ) + θ ≤ (b : ℝ) * p j - (b : ℝ) / (n : ℝ) + z j) :
    (1 / 2 : ℝ) ≤ (batchMeasure b (Measure.dirac (1 : ℝ))).real (goodBatch hn b z p θ) := by
  let q : unitInterval := ⟨p j, hp.nonneg j, hp.le_one j⟩
  let f : (Fin b → BatchStepSpace) → ℕ :=
    fun w ↦ (Finset.univ.filter (fun l : Fin b ↦ sampleBin hn p (w l).1 = j)).card
  have hmp := (hasLaw_batchBinCount hn b (Measure.dirac (1 : ℝ)) hp j).measurePreserving
    (measurable_binCountNat hn p j)
  let S : Set ℕ := {k : ℕ | (k : ℝ) < (b : ℝ) * p j - 2 * Real.sqrt (b : ℝ)}
  have hsub_ae : (goodBatch hn b z p θ)ᶜ ≤ᵐ[batchMeasure b (Measure.dirac (1 : ℝ))] f ⁻¹' S := by
    filter_upwards [ae_batchMeasure_weight_eq_one b] with w hw hnot
    by_contra hS
    have hgap := gap_batchSortedUpdate_dirac_one_ge_of_count hn hz p w hw j
    have hge : (b : ℝ) * p j - 2 * Real.sqrt (b : ℝ) ≤ (f w : ℝ) := not_lt.mp hS
    dsimp only [f] at hge
    exact hnot (mem_goodBatch_of_le_gap hn (by linarith [hgap, hge, hcheb]))
  have hcompl_le :
      (batchMeasure b (Measure.dirac (1 : ℝ))).real (goodBatch hn b z p θ)ᶜ ≤ 1 / 16 := by
    refine (measureReal_mono_ae hsub_ae).trans ?_
    rw [hmp.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    exact binomial_chebyshev_lower_le b hb q
  rw [probReal_compl_eq_one_sub (measurableSet_goodBatch hn b z p θ)] at hcompl_le
  linarith

private lemma binomial_real_singleton_succ_mul (m k : ℕ) (p : unitInterval) (hkm : k < m) :
    Bin(m, p).real {k + 1} * ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) =
      Bin(m, p).real {k} * ((m - k : ℕ) : ℝ) * (p : ℝ) := by
  simp only [binomial_real_singleton]
  have hchoose : (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq m k
  have hsub : m - k = (m - (k + 1)) + 1 := by omega
  calc
    (m.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m - (k + 1)) *
        ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))
      = ((m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ k * (p : ℝ)) *
          ((1 - (p : ℝ)) ^ (m - (k + 1)) * (1 - (p : ℝ))) := by rw [pow_succ]; ring
    _ = (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          ((m - k : ℕ) : ℝ) * (p : ℝ) := by rw [hchoose, hsub, pow_succ]; ring

private lemma binomial_real_singleton_le_one_half (n q : ℕ) (hn : 2 ≤ n) (hq : 1 ≤ q)
    (p : unitInterval) :
    Bin(n * q, p).real {q} ≤ 1 / 2 := by
  let m := n * q
  have h2q : 2 * q ≤ m := Nat.mul_le_mul_right q hn
  by_cases hp0 : (p : ℝ) = 0
  · rw [binomial_real_singleton, hp0, zero_pow (by omega)]; simp
  · by_cases hp1 : (p : ℝ) = 1
    · rw [binomial_real_singleton, hp1, sub_self, zero_pow (by omega)]; simp
    · have hp0_pos : 0 < (p : ℝ) := (unitInterval.nonneg p).lt_of_ne' hp0
      have hp1_lt : (p : ℝ) < 1 := (unitInterval.le_one p).lt_of_ne hp1
      let P₀ := Bin(m, p).real {q - 1}
      let P₁ := Bin(m, p).real {q}
      let P₂ := Bin(m, p).real {q + 1}
      have hsum_le1 : P₀ + P₁ + P₂ ≤ 1 := by
        have hsum : P₀ + P₁ + P₂ = ∑ k ∈ ({q - 1, q, q + 1} : Finset ℕ), Bin(m, p).real {k} := by
          rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
        rw [hsum, sum_measureReal_singleton, ← probReal_univ (μ := Bin(m, p))]
        exact measureReal_mono (Set.subset_univ _)
      let A : ℝ := 1 - (p : ℝ)
      let B : ℝ := ((n : ℝ) - 1) * (p : ℝ)
      have hA_pos : 0 < A := sub_pos.mpr hp1_lt
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      have hB_pos : 0 < B := mul_pos hn1_pos hp0_pos
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hmq_cast : ((m - q : ℕ) : ℝ) = ((n : ℝ) - 1) * (q : ℝ) := by
        rw [Nat.cast_sub (by omega)]; dsimp only [m]; push_cast; ring
      have hP0_eq : P₁ * (q : ℝ) * A = P₀ * ((m - (q - 1) : ℕ) : ℝ) * (p : ℝ) := by
        have hrec := binomial_real_singleton_succ_mul m (q - 1) p (by omega)
        rwa [Nat.sub_add_cancel hq] at hrec
      have hA_ineq : P₁ * A ≤ 2 * P₀ * B := by
        have h1 : ((m - (q - 1) : ℕ) : ℝ) ≤ 2 * (((n : ℝ) - 1) * (q : ℝ)) := by
          rw [← hmq_cast]; exact_mod_cast (by omega : m - (q - 1) ≤ 2 * (m - q))
        refine le_of_mul_le_mul_right ((by linarith [hP0_eq] :
          P₁ * A * (q : ℝ) = P₀ * ((m - (q - 1) : ℕ) : ℝ) * (p : ℝ)).le.trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 measureReal_nonneg)
            hp0_pos.le).trans_eq (by dsimp only [B]; ring))) hq_pos
      have hP2_eq : P₂ * ((q + 1 : ℕ) : ℝ) * A = P₁ * ((m - q : ℕ) : ℝ) * (p : ℝ) :=
        binomial_real_singleton_succ_mul m q p (by omega)
      have hB_ineq : P₁ * B ≤ 2 * P₂ * A := by
        have h1 : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ 2 * q)
        refine le_of_mul_le_mul_right ((by dsimp only [B]; rw [hmq_cast]; ring :
          P₁ * B * (q : ℝ) = P₁ * ((m - q : ℕ) : ℝ) * (p : ℝ)).le.trans
          (hP2_eq.symm.le.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 measureReal_nonneg) hA_pos.le).trans_eq (by ring))))
          hq_pos
      have h2AB : 2 * A * B * P₁ ≤ 2 * A * B * (P₀ + P₂) := by
        have h1 : 2 * A * B * P₁ ≤ P₁ * (A ^ 2 + B ^ 2) :=
          mul_comm (2 * A * B) P₁ ▸ mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A - B)])
            measureReal_nonneg
        nlinarith [h1, hA_ineq, hA_pos, hB_ineq, hB_pos]
      have hmid : P₁ ≤ P₀ + P₂ := le_of_mul_le_mul_left h2AB (by positivity)
      linarith

private lemma binomial_real_singleton_le_mode (m k : ℕ) (p : unitInterval) (hp1 : (p : ℝ) < 1) :
    Bin(m, p).real {k} ≤ Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊} := by
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hz₀_le_mp : (z₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ) := Nat.floor_le (by positivity)
  have hmp_lt_z₀ : ((m + 1 : ℕ) : ℝ) * (p : ℝ) < (z₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hz₀_le_m : z₀ ≤ m := Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr
    (mul_lt_of_lt_one_right (Nat.cast_pos.mpr (Nat.succ_pos m)) hp1))
  have hup : ∀ j : ℕ, j < z₀ → Bin(m, p).real {j} ≤ Bin(m, p).real {j + 1} := fun j hj ↦ by
    have hjm : j < m := lt_of_lt_of_le hj hz₀_le_m
    have hrec := binomial_real_singleton_succ_mul m j p hjm
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hj
    have hineq : ((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ≤ ((m - j : ℕ) : ℝ) * (p : ℝ) := by
      rw [Nat.cast_sub hjm.le]; push_cast at hj1 hz₀_le_mp ⊢; linarith
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hineq measureReal_nonneg).trans_eq
      (by linarith [hrec])) (by positivity)
  have hdown : ∀ j : ℕ, z₀ ≤ j → j < m →
      Bin(m, p).real {j + 1} ≤ Bin(m, p).real {j} := fun j hj hjm ↦ by
    have hrec := binomial_real_singleton_succ_mul m j p hjm
    have hj1 : (z₀ : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hj
    have hineq : ((m - j : ℕ) : ℝ) * (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) := by
      rw [Nat.cast_sub hjm.le]; push_cast at hj1 hmp_lt_z₀ ⊢; linarith
    exact le_of_mul_le_mul_right (le_trans (by linarith [hrec])
      (mul_le_mul_of_nonneg_left hineq measureReal_nonneg)) (by positivity)
  have hup_iter : ∀ d j : ℕ, j + d ≤ z₀ → Bin(m, p).real {j} ≤ Bin(m, p).real {j + d} := by
    intro d; induction d with
    | zero => intro j _; simp
    | succ d ih =>
      intro j hjd
      exact (hup j (by omega)).trans
        (by rw [show j + (d + 1) = (j + 1) + d by omega]; exact ih _ (by omega))
  have hdown_iter : ∀ d : ℕ, z₀ + d ≤ m → Bin(m, p).real {z₀ + d} ≤ Bin(m, p).real {z₀} := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hzd
      rw [show z₀ + (d + 1) = (z₀ + d) + 1 by omega]
      exact (hdown (z₀ + d) (by omega) (by omega)).trans (ih (by omega))
  rcases le_or_gt k z₀ with hkz | hkz
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkz; rw [hd]; exact hup_iter d k (by omega)
  · rcases le_or_gt k m with hkm | hkm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkz.le; rw [hd]; exact hdown_iter d (by omega)
    · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hkm]; simp [measureReal_nonneg]

private lemma binomial_mode_add_ge_const {m K : ℕ} {p : unitInterval}
    (hp1 : (p : ℝ) ≤ 1 / 2) (hμ_pos : 0 < (m : ℝ) * (p : ℝ))
    (hK_sq : 8 * (K : ℝ) ^ 2 ≤ (m : ℝ) * (p : ℝ)) (hK_le : 4 * (K : ℝ) ≤ (m : ℝ) * (p : ℝ))
    (hzm : ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊ + K ≤ m) :
    ∀ k ≤ K, Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊} * (3 / 4 : ℝ) ≤
      Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊ + k} := by
  set μ : ℝ := (m : ℝ) * (p : ℝ)
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hz₀_le : (z₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p))
  have hpow : ∀ k ≤ K, Bin(m, p).real {z₀} * (1 - 2 * (K : ℝ) / μ) ^ k ≤
      Bin(m, p).real {z₀ + k} := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hzk_lt_m : z₀ + k < m := by omega
      have hrec := binomial_real_singleton_succ_mul m (z₀ + k) p hzk_lt_m
      set A : ℝ := ((z₀ + k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))
      set B : ℝ := ((m - (z₀ + k) : ℕ) : ℝ) * (p : ℝ)
      have hA_ge : μ / 2 ≤ A := by
        have : ((m + 1 : ℕ) : ℝ) * (p : ℝ) ≤ (z₀ : ℝ) + (k : ℝ) + 1 := by
          linarith [Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * (p : ℝ)), Nat.cast_nonneg (α := ℝ) k]
        dsimp only [μ, A]; push_cast at this ⊢; nlinarith
      have hA_pos : 0 < A := by linarith
      have hAB_le : A - B ≤ (K : ℝ) := by
        have hk1 : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
        dsimp only [A, B]; rw [Nat.cast_sub hzk_lt_m.le]; push_cast at hz₀_le ⊢; linarith
      have hratio : 1 - 2 * (K : ℝ) / μ ≤ B / A := by
        have h1 : (A - B) / A ≤ (K : ℝ) / (μ / 2) :=
          div_le_div₀ (Nat.cast_nonneg K) hAB_le (by linarith) hA_ge
        have h2 : B / A = 1 - (A - B) / A := by field_simp [hA_pos.ne']; ring
        linarith [show (K : ℝ) / (μ / 2) = 2 * (K : ℝ) / μ by ring]
      have hstep_eq : Bin(m, p).real {z₀ + (k + 1)} = Bin(m, p).real {z₀ + k} * (B / A) := by
        rw [show z₀ + (k + 1) = z₀ + k + 1 by omega, ← mul_div_assoc, eq_div_iff hA_pos.ne']
        dsimp only [A, B]; linarith [hrec]
      have hnonneg : 0 ≤ 1 - 2 * (K : ℝ) / μ :=
        sub_nonneg.mpr ((div_le_iff₀ hμ_pos).mpr (by linarith))
      rw [pow_succ, ← mul_assoc, hstep_eq]
      exact mul_le_mul (ih (Nat.le_of_succ_le hk)) hratio hnonneg measureReal_nonneg
  intro k hk
  have hbern : (3 / 4 : ℝ) ≤ (1 - 2 * (K : ℝ) / μ) ^ k := by
    have hneg2 : (-2 : ℝ) ≤ -(2 * (K : ℝ) / μ) :=
      neg_le_neg ((div_le_iff₀ hμ_pos).mpr (by linarith))
    have h1 := one_add_mul_le_pow hneg2 k
    rw [show 1 + -(2 * (K : ℝ) / μ) = 1 - 2 * (K : ℝ) / μ by ring] at h1
    have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hprod : (k : ℝ) * (2 * (K : ℝ) / μ) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hμ_pos]; nlinarith [hK_sq, hk_le, Nat.cast_nonneg (α := ℝ) K]
    linarith [h1, hprod,
      show 1 + (k : ℝ) * -(2 * (K : ℝ) / μ) = 1 - (k : ℝ) * (2 * (K : ℝ) / μ) by ring]
  exact (mul_le_mul_of_nonneg_left hbern measureReal_nonneg).trans (hpow k hk)

private lemma binomial_real_singleton_le_six_div_sqrt {m k : ℕ} {p : unitInterval}
    (hvar : 64 ≤ (m : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :
    Bin(m, p).real {k} ≤ 6 / Real.sqrt ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  suffices hhalf : ∀ (q : unitInterval), (q : ℝ) ≤ 1 / 2 →
      64 ≤ (m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) → ∀ j : ℕ,
      Bin(m, q).real {j} ≤ 6 / Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) by
    rcases le_or_gt (p : ℝ) (1 / 2) with hp | hp
    · exact hhalf p hp hvar k
    · let q : unitInterval := ⟨1 - (p : ℝ), sub_nonneg.mpr (unitInterval.le_one p),
        by linarith [unitInterval.nonneg p]⟩
      have hvar_q : (m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) = (m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
        dsimp only [q]; ring
      by_cases hkm : k ≤ m
      · have hsymm : Bin(m, p).real {k} = Bin(m, q).real {m - k} := by
          simp only [binomial_real_singleton, Nat.choose_symm hkm, Nat.sub_sub_self hkm]
          rw [show 1 - (q : ℝ) = (p : ℝ) by dsimp only [q]; ring]; ring
        rw [hsymm, ← hvar_q]
        exact hhalf q (by dsimp only [q]; linarith) (hvar_q.symm ▸ hvar) (m - k)
      · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hkm)]
        simp only [CharP.cast_eq_zero, zero_mul, ge_iff_le]; positivity
  intro q hq1 hvar_q j
  set μ : ℝ := (m : ℝ) * (q : ℝ)
  have h1q_le : 1 - (q : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg q)
  have hμ_ge64 : 64 ≤ μ := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (unitInterval.nonneg q)]
  have hμ_pos : 0 < μ := by linarith
  have hsqrt_ge8 : 8 ≤ Real.sqrt μ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_sq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ_pos.le
  set K : ℕ := ⌊(1 / 4 : ℝ) * Real.sqrt μ⌋₊
  have hK_le : (K : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt μ := Nat.floor_le (by positivity)
  have hK_gt : (1 / 4 : ℝ) * Real.sqrt μ < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK_sq : 8 * (K : ℝ) ^ 2 ≤ μ := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
    rw [mul_pow, Real.sq_sqrt hμ_pos.le] at h1; linarith
  have h4K_le_μ : 4 * (K : ℝ) ≤ μ := by nlinarith [hsqrt_ge8, hK_le, hsqrt_sq]
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (q : ℝ)⌋₊
  have hz₀_le : (z₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (q : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg q))
  have hm_ge128 : (128 : ℝ) ≤ (m : ℝ) := by nlinarith [hμ_ge64, hq1]
  have hzm : z₀ + K ≤ m := by
    have h1 : ((m + 1 : ℕ) : ℝ) * (q : ℝ) = μ + (q : ℝ) := by dsimp only [μ]; push_cast; ring
    have hμ_le : μ ≤ (m : ℝ) / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m, hq1]
    have hK_μ32 : (K : ℝ) ≤ μ / 32 := by nlinarith [hsqrt_ge8, hK_le, hsqrt_sq]
    have hlt : z₀ + K < m + 1 := by exact_mod_cast (by linarith : (z₀ : ℝ) + (K : ℝ) < (m : ℝ) + 1)
    omega
  have hsum_le1 : (∑ i ∈ Finset.Iic K, Bin(m, q).real {z₀ + i}) ≤ 1 := by
    rw [← Finset.sum_image (f := fun r ↦ Bin(m, q).real {r}) (g := fun i ↦ z₀ + i)
      (fun _ _ _ _ h ↦ add_right_injective z₀ h), sum_measureReal_singleton,
      ← probReal_univ (μ := Bin(m, q))]
    exact measureReal_mono (Set.subset_univ _)
  have hsum_ge : ((K : ℝ) + 1) * (Bin(m, q).real {z₀} * (3 / 4 : ℝ)) ≤ 1 :=
    (by rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]; push_cast; ring :
      ((K : ℝ) + 1) * (Bin(m, q).real {z₀} * (3 / 4 : ℝ)) =
        ∑ _i ∈ Finset.Iic K, Bin(m, q).real {z₀} * (3 / 4 : ℝ)).le.trans
      ((Finset.sum_le_sum fun i hi ↦ binomial_mode_add_ge_const hq1 hμ_pos hK_sq h4K_le_μ hzm i
        (Finset.mem_Iic.mp hi)).trans hsum_le1)
  have hz₀_le_bound : Bin(m, q).real {z₀} ≤ 6 / Real.sqrt μ := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hμ_pos)]
    nlinarith [hsum_ge, hK_gt, measureReal_nonneg (μ := Bin(m, q)) (s := {z₀})]
  have hdiv_le : 6 / Real.sqrt μ ≤ 6 / Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
    refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_sqrt ?_)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (unitInterval.nonneg q)]
  exact (binomial_real_singleton_le_mode m j q (by linarith)).trans (hz₀_le_bound.trans hdiv_le)

private lemma binomial_real_mem_Ioo_le {m : ℕ} {p : unitInterval}
    (hvar : 64 ≤ (m : ℝ) * (p : ℝ) * (1 - (p : ℝ))) {u v : ℝ} (huv : u ≤ v) :
    Bin(m, p).real {k : ℕ | u < (k : ℝ) ∧ (k : ℝ) < v} ≤
      ((v - u) + 1) * (6 / Real.sqrt ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
  let S : Finset ℕ := (Finset.Iic m).filter (fun k : ℕ ↦ u < (k : ℝ) ∧ (k : ℝ) < v)
  have hset_ae : ({k : ℕ | u < (k : ℝ) ∧ (k : ℝ) < v} : Set ℕ) =ᵐ[Bin(m, p)] (S : Set ℕ) :=
    (ProbabilityTheory.ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(m, p)))).mono fun k hk ↦ by
      rw [Set.mem_ofPred_eq, Finset.mem_coe]
      dsimp only [S]
      rw [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨fun h ↦ ⟨hk, h⟩, And.right⟩
  rw [measureReal_congr hset_ae, ← sum_measureReal_singleton]
  have hsum_le : (∑ k ∈ S, Bin(m, p).real {k}) ≤
      (S.card : ℝ) * (6 / Real.sqrt ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) :=
    (Finset.sum_le_sum fun k _ ↦ binomial_real_singleton_le_six_div_sqrt hvar).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_le : (S.card : ℝ) ≤ (v - u) + 1 := by
    by_cases hne : S.Nonempty
    · rcases hne with ⟨k₀, hk₀⟩
      have hv_pos : 0 < v := lt_of_le_of_lt (Nat.cast_nonneg _) (Finset.mem_filter.mp hk₀).2.2
      have hsub : S ⊆ Finset.Icc ⌈u⌉₊ ⌊v⌋₊ := fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hk'.1.le, Nat.le_floor hk'.2.le⟩
      have hk₀_Icc := Finset.mem_Icc.mp (hsub hk₀)
      have hle_lu : ⌈u⌉₊ ≤ ⌊v⌋₊ := hk₀_Icc.1.trans hk₀_Icc.2
      have h1 : (S.card : ℝ) ≤ ((⌊v⌋₊ + 1 - ⌈u⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Nat.card_Icc _ _)
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
      linarith [Nat.floor_le hv_pos.le, Nat.le_ceil u]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; linarith
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))

/-! ### 3. Single-Batch Lower Bounds Across All `(n, b)` Regimes -/

private lemma sqrt_bn_log_le_div_sqrt {c_b : ℝ} (hc_b : 0 < c_b) {n b : ℕ}
    (hn_pos : 0 < (n : ℝ)) (hb0 : 0 ≤ (b : ℝ)) (hbn : c_b * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) :
    Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤ ((b : ℝ) / (n : ℝ)) / Real.sqrt c_b := by
  have hlog_bn : Real.log (n : ℝ) ≤ ((b : ℝ) / (n : ℝ)) / c_b := by
    rw [le_div_iff₀ hc_b, le_div_iff₀ hn_pos]; linarith
  have hbn0 : 0 ≤ (b : ℝ) / (n : ℝ) := div_nonneg hb0 hn_pos.le
  calc
    Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))
      ≤ Real.sqrt (((b : ℝ) / (n : ℝ)) * (((b : ℝ) / (n : ℝ)) / c_b)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_bn hbn0)
    _ = Real.sqrt (((b : ℝ) / (n : ℝ)) ^ 2 / c_b) := by rw [← mul_div_assoc, ← sq]
    _ = ((b : ℝ) / (n : ℝ)) / Real.sqrt c_b := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hbn0]

private lemma large_n_case_small_B {n b : ℕ} (hn : 0 < n) (hb_pos : 0 < (b : ℝ))
    {z p : Fin n → ℝ} (hz : (∑ i : Fin n, z i) = 0) (hp : IsProbVec p) {κ L : ℝ}
    (hκ_le : κ ≤ 1) (hL_nn : 0 ≤ L) (hL_bnd : L ≤ Real.sqrt (b : ℝ))
    (hn25 : (6 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ)) (hn910 : (2 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ))
    (hℬ_small : ((Finset.univ.filter (fun j : Fin n ↦
      -Real.sqrt ((b : ℝ) / (n : ℝ)) < (b : ℝ) * p j - (b : ℝ) / (n : ℝ) + z j)).card : ℝ) <
      (n : ℝ) ^ (1 / 10 : ℝ)) :
    (1 / 2 : ℝ) ≤ (batchMeasure b (Measure.dirac (1 : ℝ))).real (goodBatch hn b z p (κ * L)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let φ : Fin n → ℝ := fun j ↦ (b : ℝ) * p j - (b : ℝ) / (n : ℝ) + z j
  let ℬ : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n ↦ -Real.sqrt ((b : ℝ) / (n : ℝ)) < φ j)
  have hsum_φ : (∑ j : Fin n, φ j) = 0 := by
    simp only [φ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.sum_eq_one,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn_pos.ne', sub_self, hz, add_zero]
  have hn10_le : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) / 2 := by
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hsplit, hn910, Real.rpow_nonneg hn_pos.le (1 / 10 : ℝ)]
  have hcomp_card : (n : ℝ) / 2 ≤ ((Finset.univ \ ℬ).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ ℬ), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_univ ℬ)]
    linarith only [hn10_le, hℬ_small]
  have hsum_ℬ : ((n : ℝ) / 2) * Real.sqrt ((b : ℝ) / (n : ℝ)) ≤ ∑ j ∈ ℬ, φ j := by
    have hsplit := Finset.sum_sdiff (f := φ) (Finset.subset_univ ℬ)
    rw [hsum_φ] at hsplit
    have hneg : ∑ j ∈ Finset.univ \ ℬ, φ j ≤
        ((Finset.univ \ ℬ).card : ℝ) * (-Real.sqrt ((b : ℝ) / (n : ℝ))) :=
      (Finset.sum_le_sum fun j hj ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ℬ, Finset.mem_filter,
          not_lt] at hj; exact hj).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    linarith only [hsplit, hneg,
      mul_le_mul_of_nonneg_right hcomp_card (Real.sqrt_nonneg ((b : ℝ) / (n : ℝ)))]
  have hℬ_ne : ℬ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_ℬ
    linarith only [hsum_ℬ, show 0 < ((n : ℝ) / 2) * Real.sqrt ((b : ℝ) / (n : ℝ)) by positivity]
  have hℬ_pos : 0 < (ℬ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hℬ_ne
  have hex_j : ∃ j ∈ ℬ, (∑ i ∈ ℬ, φ i) / (ℬ.card : ℝ) ≤ φ j := by
    by_contra! hall
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hℬ_ne hall
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hℬ_pos.ne'] at hsum_lt
    exact lt_irrefl _ hsum_lt
  rcases hex_j with ⟨j, _, hjφ⟩
  have h1 : ((n : ℝ) / 2) * Real.sqrt ((b : ℝ) / (n : ℝ)) / (n : ℝ) ^ (1 / 10 : ℝ) ≤
      (∑ i ∈ ℬ, φ i) / (ℬ.card : ℝ) :=
    (div_le_div_of_nonneg_right hsum_ℬ (Real.rpow_nonneg hn_pos.le _)).trans
      (div_le_div_of_nonneg_left (le_trans (by positivity) hsum_ℬ) hℬ_pos hℬ_small.le)
  have h2 : ((n : ℝ) / 2) * Real.sqrt ((b : ℝ) / (n : ℝ)) / (n : ℝ) ^ (1 / 10 : ℝ) =
      (1 / 2 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ) * Real.sqrt (b : ℝ) := by
    have hpow : (n : ℝ) ^ (2 / 5 : ℝ) * Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) = (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
    rw [Real.sqrt_div hb_pos.le]
    have hns : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hn10 : 0 < (n : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    field_simp [hns.ne', hn10.ne']; nlinarith only [hpow]
  have hφ_ge : 3 * Real.sqrt (b : ℝ) ≤ φ j :=
    (mul_le_mul_of_nonneg_right (by linarith only [hn25] :
      (3 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ)) (Real.sqrt_nonneg (b : ℝ))).trans
      (by linarith only [h1, h2, hjφ])
  have hκL_le : κ * L ≤ Real.sqrt (b : ℝ) := by nlinarith only [hκ_le, hL_nn, hL_bnd]
  exact goodBatch_ge_of_chebyshev hn hb_pos hz hp j
    (by dsimp only [φ] at hφ_ge; linarith only [hφ_ge, hκL_le])

private lemma large_n_case_large_B_step {c_b : ℝ} (hc_b : 0 < c_b) {n b : ℕ} (hn : 0 < n)
    {z p : Fin n → ℝ} (hp : IsProbVec p) {κ L b_hi a : ℝ}
    (hb_hi_cb : b_hi ≤ (1 / 16 : ℝ) * Real.sqrt (c_b / 3))
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 40) (hab : 2 * a ≤ b_hi)
    (hexp_le : 2 * (4 * b_hi ^ 2) ≤ 1 / 50)
    (hκ_pos : 0 < κ) (hκ_le : κ ≤ min (a / 10 : ℝ) ((1 / 4 : ℝ) * Real.sqrt c_b))
    (hL_def : L = Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)))
    (hbn : c_b * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ))
    (hcb_log : 16 ≤ c_b * Real.log (n : ℝ))
    (hL4 : 4 ≤ a * Real.sqrt (c_b / 3) * Real.log (n : ℝ))
    (ha_log : 1 ≤ (a / 10 : ℝ) * Real.sqrt (Real.log (n : ℝ)))
    (hrpow : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ min (1 / 8 : ℝ) (min (a / 60 : ℝ) (Real.sqrt c_b / 32)))
    (hpow_bnd : (n : ℝ) ^ (-(4 * b_hi ^ 2)) ≤ (3 * (b_hi - a) / 40) * Real.sqrt (Real.log (n : ℝ)))
    (hlog_ge1 : 1 ≤ Real.log (n : ℝ)) (hz_lt : ∀ i : Fin n, z i < κ * L)
    (ℬ : Finset (Fin n))
    (hℬ_eq : ℬ = Finset.univ.filter
      (fun j : Fin n ↦ -Real.sqrt ((b : ℝ) / (n : ℝ)) < (b : ℝ) * p j - (b : ℝ) / (n : ℝ) + z j))
    (hℬ_ge : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (ℬ.card : ℝ))
    (K : ℕ) (hK_le_rpow : (K : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ))
    (binsList : List (Fin n)) (hnodup : binsList.Nodup) (hlen : binsList.length = K)
    (hmem_small : ∀ r ∈ binsList, r ∈ ℬ ∧ p r ≤ 2 / (ℬ.card : ℝ))
    (prev : List (Fin n)) (j : Fin n) (rest : List (Fin n)) (hsplit : binsList = prev ++ j :: rest)
    (m' : ℕ) (q : Fin n → ℝ) (hprop : ∀ i, i ∉ prev → q i * (1 - ∑ r ∈ prev.toFinset, p r) = p i)
    (hm : (b : ℝ) - ∑ r ∈ prev.toFinset, ((b : ℝ) / (n : ℝ) - z r + κ * L) ≤ (m' : ℝ))
    (hq0 : 0 ≤ q j) (hq1 : q j ≤ 1) :
    (n : ℝ) ^ (-(1 / 50 : ℝ)) ≤
      Bin(m', ⟨q j, hq0, hq1⟩).real {k : ℕ | (b : ℝ) / (n : ℝ) - z j + κ * L ≤ (k : ℝ)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL_nn : 0 ≤ L := hL_def ▸ Real.sqrt_nonneg _
  have hr1 : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 8 := hrpow.trans (min_le_left _ _)
  have hr2 : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ a / 60 :=
    hrpow.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ Real.sqrt c_b / 32 :=
    hrpow.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL_le : L ≤ ((b : ℝ) / (n : ℝ)) / Real.sqrt c_b :=
    hL_def ▸ sqrt_bn_log_le_div_sqrt hc_b hn_pos (Nat.cast_nonneg b) hbn
  have hκL_le_bn : κ * L ≤ (1 / 4 : ℝ) * ((b : ℝ) / (n : ℝ)) :=
    (mul_le_mul (hκ_le.trans (min_le_right _ _)) hL_le hL_nn (by positivity)).trans_eq
      (by field_simp [(Real.sqrt_pos.mpr hc_b).ne'])
  have hsqrt_bn_le : Real.sqrt ((b : ℝ) / (n : ℝ)) ≤ (1 / 4 : ℝ) * ((b : ℝ) / (n : ℝ)) := by
    have hbn_ge16 : (16 : ℝ) ≤ (b : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by nlinarith)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * ((b : ℝ) / (n : ℝ)))]
    exact Real.sqrt_le_sqrt (by nlinarith only [hbn_ge16])
  have hj_mem : j ∈ binsList := by rw [hsplit]; simp
  have hprev_mem : ∀ r ∈ prev, r ∈ binsList := fun r hr ↦ by rw [hsplit]; simp [hr]
  have hp_bound : ∀ r, r ∈ ℬ ∧ p r ≤ 2 / (ℬ.card : ℝ) → p r ≤ 2 * (n : ℝ) ^ (-(1 / 10 : ℝ)) :=
    fun r hr ↦ hr.2.trans ((div_le_div_of_nonneg_left zero_le_two (Real.rpow_pos_of_pos hn_pos _)
      hℬ_ge).trans_eq (by rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]))
  have hprev_len : prev.length < K := by
    rw [hsplit, List.length_append, List.length_cons] at hlen; omega
  have hprev_card : (prev.toFinset.card : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
    le_trans (by exact_mod_cast (List.toFinset_card_le prev).trans hprev_len.le) hK_le_rpow
  have hpow20 : (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ)) = (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hS_le : ∑ r ∈ prev.toFinset, p r ≤ 1 / 4 := by
    have h1 : ∑ r ∈ prev.toFinset, p r ≤
        (prev.toFinset.card : ℝ) * (2 * (n : ℝ) ^ (-(1 / 10 : ℝ))) :=
      (Finset.sum_le_sum fun r hr ↦
        hp_bound r (hmem_small r (hprev_mem r (List.mem_toFinset.mp hr)))).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : (prev.toFinset.card : ℝ) * (2 * (n : ℝ) ^ (-(1 / 10 : ℝ))) ≤
        2 * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ))) :=
      (mul_le_mul_of_nonneg_right hprev_card (by positivity)).trans_eq (by ring)
    rw [hpow20] at h2
    linarith only [h1, h2, hr1]
  have h1S_ge : 3 / 4 ≤ 1 - ∑ r ∈ prev.toFinset, p r := by linarith only [hS_le]
  have h1S_pos : 0 < 1 - ∑ r ∈ prev.toFinset, p r := by linarith only [h1S_ge]
  have hj_not_prev : j ∉ prev := fun hm ↦
    (List.nodup_append.mp (hsplit ▸ hnodup)).2.2 j hm j (by simp) rfl
  have hqj_val : q j = p j / (1 - ∑ r ∈ prev.toFinset, p r) :=
    (eq_div_iff h1S_pos.ne').mpr (hprop j hj_not_prev)
  have hpj_le : p j ≤ 2 * (n : ℝ) ^ (-(1 / 10 : ℝ)) := hp_bound j (hmem_small j hj_mem)
  have hqj_hi : q j ≤ 1 / 2 := by
    have hr10_le : (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 64 := by
      rw [show (n : ℝ) ^ (-(1 / 10 : ℝ)) = ((n : ℝ) ^ (-(1 / 20 : ℝ))) ^ 2 by
        rw [sq, ← Real.rpow_add hn_pos]; congr 1; norm_num]
      nlinarith only [Real.rpow_nonneg hn_pos.le (-(1 / 20 : ℝ)), hr1]
    rw [hqj_val]
    linarith only [div_le_div₀ (by positivity) hpj_le (by norm_num : (0 : ℝ) < 3 / 4) h1S_ge,
      hr10_le]
  have hφ_r : ∀ r ∈ ℬ, (b : ℝ) / (n : ℝ) - z r < (b : ℝ) * p r + Real.sqrt ((b : ℝ) / (n : ℝ)) :=
    fun r hr ↦ by rw [hℬ_eq] at hr; linarith only [(Finset.mem_filter.mp hr).2]
  have hsum_T : ∑ r ∈ prev.toFinset, ((b : ℝ) / (n : ℝ) - z r + κ * L) ≤
      (b : ℝ) * (∑ r ∈ prev.toFinset, p r) +
        (n : ℝ) ^ (1 / 20 : ℝ) * (Real.sqrt ((b : ℝ) / (n : ℝ)) + κ * L) := by
    have hterm : ∑ r ∈ prev.toFinset, ((b : ℝ) / (n : ℝ) - z r + κ * L) ≤
        (b : ℝ) * ∑ r ∈ prev.toFinset, p r +
          (prev.toFinset.card : ℝ) * (Real.sqrt ((b : ℝ) / (n : ℝ)) + κ * L) := by
      calc ∑ r ∈ prev.toFinset, ((b : ℝ) / (n : ℝ) - z r + κ * L)
          ≤ ∑ r ∈ prev.toFinset,
              ((b : ℝ) * p r + (Real.sqrt ((b : ℝ) / (n : ℝ)) + κ * L)) :=
            Finset.sum_le_sum fun r hr ↦ by
              linarith only [hφ_r r (hmem_small r (hprev_mem r (List.mem_toFinset.mp hr))).1]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    linarith only [hterm, mul_le_mul_of_nonneg_right hprev_card
      (by positivity : 0 ≤ Real.sqrt ((b : ℝ) / (n : ℝ)) + κ * L)]
  have hsqrt_le_L : Real.sqrt ((b : ℝ) / (n : ℝ)) ≤ L := by
    rw [hL_def]; exact Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hlog_ge1)
  have hκ_le_one : κ ≤ 1 := by linarith only [hκ_le.trans (min_le_left _ _), ha_le]
  let err : ℝ := (n : ℝ) ^ (1 / 20 : ℝ) * (Real.sqrt ((b : ℝ) / (n : ℝ)) + κ * L) *
    (p j / (1 - ∑ r ∈ prev.toFinset, p r))
  have herr_le : err ≤ (16 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * L := by
    have hfac1 : Real.sqrt ((b : ℝ) / (n : ℝ)) + κ * L ≤ 2 * L := by
      nlinarith only [hsqrt_le_L, hκ_le_one, hL_nn]
    have hfac2 : p j / (1 - ∑ r ∈ prev.toFinset, p r) ≤ (2 * (n : ℝ) ^ (-(1 / 10 : ℝ))) / (3 / 4) :=
      div_le_div₀ (by positivity) hpj_le (by norm_num) h1S_ge
    calc err ≤ (n : ℝ) ^ (1 / 20 : ℝ) * (2 * L) * ((2 * (n : ℝ) ^ (-(1 / 10 : ℝ))) / (3 / 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (Real.rpow_nonneg hn_pos.le _)) hfac2
            (div_nonneg (hp.nonneg j) h1S_pos.le) (by positivity)
      _ = (16 / 3 : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ))) * L := by ring
      _ = (16 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * L := by rw [hpow20]
  set μ : ℝ := (m' : ℝ) * q j
  have hμ_ge_bp_err : (b : ℝ) * p j - err ≤ μ := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith only [hm, hsum_T] : (b : ℝ) * (1 - ∑ r ∈ prev.toFinset, p r) -
        (n : ℝ) ^ (1 / 20 : ℝ) * (Real.sqrt ((b : ℝ) / (n : ℝ)) + κ * L) ≤ (m' : ℝ)) hq0
    dsimp only [μ]; rw [hqj_val] at hmul ⊢
    exact (by dsimp only [err]; field_simp [h1S_pos.ne'] : (b : ℝ) * p j - err =
      ((b : ℝ) * (1 - ∑ r ∈ prev.toFinset, p r) - (n : ℝ) ^ (1 / 20 : ℝ) *
        (Real.sqrt ((b : ℝ) / (n : ℝ)) + κ * L)) *
        (p j / (1 - ∑ r ∈ prev.toFinset, p r))).le.trans hmul
  have hbpj_ge : (1 / 2 : ℝ) * ((b : ℝ) / (n : ℝ)) ≤ (b : ℝ) * p j := by
    have h1 := hφ_r j (hmem_small j hj_mem).1
    have h2 : z j ≤ (1 / 4 : ℝ) * ((b : ℝ) / (n : ℝ)) := (hz_lt j).le.trans hκL_le_bn
    linarith only [h1, h2, hsqrt_bn_le]
  have herr_bn : err ≤ (1 / 6 : ℝ) * ((b : ℝ) / (n : ℝ)) :=
    herr_le.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hr3 (by norm_num)) hL_le hL_nn
      (by positivity)).trans_eq (by field_simp [(Real.sqrt_pos.mpr hc_b).ne']; ring))
  have hμ_ge : (1 / 3 : ℝ) * ((b : ℝ) / (n : ℝ)) ≤ μ := by
    linarith only [hμ_ge_bp_err, hbpj_ge, herr_bn]
  have hμ_ge_log : (c_b / 3 : ℝ) * Real.log (n : ℝ) ≤ μ := by
    have hbn' : c_b * Real.log (n : ℝ) ≤ (b : ℝ) / (n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by rw [mul_right_comm]; exact hbn)
    linarith only [hμ_ge, hbn']
  have hμ_ge4 : 4 ≤ μ := by nlinarith only [hμ_ge_log, hcb_log]
  have hμ_pos : 0 < μ := by linarith only [hμ_ge4]
  have hL'_ge4 : 4 ≤ a * Real.sqrt (μ * Real.log (n : ℝ)) := by
    have hsq : Real.sqrt (c_b / 3) * Real.log (n : ℝ) =
        Real.sqrt ((c_b / 3) * (Real.log (n : ℝ)) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith only [hlog_ge1])]
    have h1 : Real.sqrt (c_b / 3) * Real.log (n : ℝ) ≤ Real.sqrt (μ * Real.log (n : ℝ)) := by
      rw [hsq]; exact Real.sqrt_le_sqrt (by nlinarith only [hμ_ge_log, hlog_ge1])
    nlinarith only [hL4, h1, ha_pos]
  have h4K_le_μ : 4 * b_hi * Real.sqrt (μ * Real.log (n : ℝ)) ≤ μ := by
    have h1 : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt μ / Real.sqrt (c_b / 3) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith only [hμ_ge_log])
    have h2 : Real.sqrt (μ * Real.log (n : ℝ)) ≤ μ / Real.sqrt (c_b / 3) := by
      rw [Real.sqrt_mul hμ_pos.le]
      exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq
        (by rw [← mul_div_assoc, Real.mul_self_sqrt hμ_pos.le])
    have h4K_bound :
        4 * ((1 / 16 : ℝ) * Real.sqrt (c_b / 3)) * (μ / Real.sqrt (c_b / 3)) = μ / 4 := by
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < c_b / 3)).ne']; ring
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hb_hi_cb (by norm_num)) h2 (Real.sqrt_nonneg _)
      (by positivity)).trans (h4K_bound.le.trans (by linarith only [hμ_pos]))
  have hexp_bnd : (n : ℝ) ^ (-(4 * b_hi ^ 2)) ≤ Real.exp (-4 * b_hi ^ 2 * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos,
      show Real.log (n : ℝ) * -(4 * b_hi ^ 2) = -4 * b_hi ^ 2 * Real.log (n : ℝ) by ring]
  have htail := binomial_tail_lower_scaled (p := ⟨q j, hq0, hq1⟩) hqj_hi hμ_ge4 ha_pos hab hL'_ge4
    h4K_le_μ hexp_bnd hpow_bnd hn_pos
  have hpow_mono : (n : ℝ) ^ (-(1 / 50 : ℝ)) ≤ (n : ℝ) ^ (-2 * (4 * b_hi ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith only [hexp_le])
  refine (hpow_mono.trans htail).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro k (hk : μ + a * Real.sqrt (μ * Real.log (n : ℝ)) ≤ (k : ℝ))
  change (b : ℝ) / (n : ℝ) - z j + κ * L ≤ (k : ℝ)
  have herr_aL : err ≤ (a / 10 : ℝ) * L :=
    herr_le.trans (mul_le_mul_of_nonneg_right (by linarith only [hr2, ha_pos]) hL_nn)
  have hsqrt_bn_aL : Real.sqrt ((b : ℝ) / (n : ℝ)) ≤ (a / 10 : ℝ) * L := by
    have h1 := mul_le_mul_of_nonneg_left ha_log (Real.sqrt_nonneg ((b : ℝ) / (n : ℝ)))
    rw [mul_one, mul_left_comm, ← Real.sqrt_mul (by positivity), ← hL_def] at h1
    exact h1
  have hκL_aL : κ * L ≤ (a / 10 : ℝ) * L :=
    mul_le_mul_of_nonneg_right (hκ_le.trans (min_le_left _ _)) hL_nn
  have hL_le_2L' : (1 / 2 : ℝ) * L ≤ Real.sqrt (μ * Real.log (n : ℝ)) := by
    rw [hL_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt
      (by nlinarith only [hμ_ge, hlog_ge1, div_nonneg (Nat.cast_nonneg b) hn_pos.le])
  linarith only [hφ_r j (hmem_small j hj_mem).1, hμ_ge_bp_err, herr_aL, hsqrt_bn_aL, hκL_aL,
    mul_le_mul_of_nonneg_left hL_le_2L' ha_pos.le, mul_nonneg ha_pos.le hL_nn, hk]

private lemma singleBatch_lower_large_n {c_b : ℝ} (hc_b : 0 < c_b) :
    ∃ N₀ ≥ 2000, ∃ κ_A > 0, ∀ {n b : ℕ} (hn : N₀ + 1 ≤ n), 1 ≤ b →
      c_b * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) →
      ∀ {κ : ℝ}, 0 < κ → κ ≤ κ_A →
      ∀ {z p : Fin n → ℝ}, IsSortedNormalized z → IsProbVec p →
      (1 / 2 : ℝ) ≤ (batchMeasure b (Measure.dirac (1 : ℝ))).real
        (goodBatch (by omega) b z p (κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)))) := by
  let b_hi : ℝ := min (1 / 20 : ℝ) ((1 / 16 : ℝ) * Real.sqrt (c_b / 3))
  let a : ℝ := b_hi / 2
  let κ_A : ℝ := min (a / 10 : ℝ) ((1 / 4 : ℝ) * Real.sqrt c_b)
  have hb_hi_pos : 0 < b_hi := lt_min (by norm_num) (by positivity)
  have hb_hi_le : b_hi ≤ 1 / 20 := min_le_left _ _
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 / 40 := by dsimp only [a]; linarith
  have hexp_le : 2 * (4 * b_hi ^ 2) ≤ 1 / 50 := by nlinarith [hb_hi_pos, hb_hi_le]
  have hκA_pos : 0 < κ_A := lt_min (by positivity) (by positivity)
  have hκA_le_one : κ_A ≤ 1 := by have : κ_A ≤ a / 10 := min_le_left _ _; linarith
  let C_log : ℝ :=
    max 1 (max (16 / c_b) (max (4 / (a * Real.sqrt (c_b / 3))) ((10 / a) ^ 2)))
  have hev_log : ∀ᶠ n : ℕ in atTop, C_log ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C_log
  have hev4 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤
      min (1 / 8 : ℝ) (min (a / 60 : ℝ) (Real.sqrt c_b / 32)) :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_neg_atTop (by norm_num)).eventually
      (eventually_le_nhds (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))))
  have hev5 : ∀ᶠ n : ℕ in atTop,
      (6 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) ∧ (2 : ℝ) ≤ (n : ℝ) ^ (3 / 100 : ℝ) ∧
      (2 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
    have ev : ∀ {r : ℝ} (_ : 0 < r) (c : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ r := fun hr c ↦
      ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
    exact (ev (by norm_num) 6).and ((ev (by norm_num) 2).and (ev (by norm_num) 2))
  have hev6 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(4 * b_hi ^ 2)) ≤ (3 * (b_hi - a) / 40) * Real.sqrt (Real.log (n : ℝ)) :=
    tendsto_natCast_atTop_atTop.eventually
      ((((tendsto_rpow_neg_atTop (by positivity)).eventually
        (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))).and
        (((tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
          (by rw [show b_hi - a = a by dsimp only [a]; ring]; positivity)).eventually_ge_atTop
          1)).mono fun _ hx ↦ hx.1.trans hx.2)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev_log.and (hev4.and (hev5.and hev6)))
  refine ⟨max M₀ 2000, le_max_right _ _, κ_A, hκA_pos, ?_⟩
  intro n b hn hb hbn κ hκ0 hκ_le z p hz hp
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨hC_log, hrpow_small, ⟨hn25, hn3100, hn910⟩, hpow_bnd⟩ :=
    hM₀ n ((le_max_left M₀ 2000).trans (by omega))
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hC_log
  have hcb_log : 16 ≤ c_b * Real.log (n : ℝ) := by
    have h1 := ((le_max_right _ _).trans hC_log).trans' (le_max_left _ _)
    rwa [div_le_iff₀ hc_b, mul_comm] at h1
  have hL4 : 4 ≤ a * Real.sqrt (c_b / 3) * Real.log (n : ℝ) := by
    have h1 := ((le_max_right _ _).trans ((le_max_right _ _).trans hC_log)).trans' (le_max_left _ _)
    rwa [div_le_iff₀ (by positivity), mul_comm] at h1
  have ha_log : 1 ≤ (a / 10 : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    have h1 : (10 / a) ^ 2 ≤ Real.log (n : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hC_log))
    have h2 : 10 / a ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 10 / a)]; exact Real.sqrt_le_sqrt h1
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a / 10),
      show (a / 10 : ℝ) * (10 / a) = 1 by field_simp [ha_pos.ne']]
  set L : ℝ := Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))
  by_cases hz_top : κ * L ≤ z ⟨0, hn_pos_nat⟩
  · rw [goodBatch_eq_univ_of_le hn_pos_nat hz_top, probReal_univ]; norm_num
  · have hz_lt : ∀ j : Fin n, z j < κ * L := fun j ↦
      (hz.1 (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.val))).trans_lt (not_le.mp hz_top)
    have hL_le_sqrt_b : L ≤ Real.sqrt (b : ℝ) := by
      have hdiv : Real.log (n : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hn_pos])
      rw [show L = Real.sqrt ((b : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) by
        dsimp only [L]; congr 1; ring]
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiv hb_pos.le)).trans_eq (by simp)
    let ℬ : Finset (Fin n) := Finset.univ.filter
      (fun j : Fin n ↦ -Real.sqrt ((b : ℝ) / (n : ℝ)) < (b : ℝ) * p j - (b : ℝ) / (n : ℝ) + z j)
    by_cases hℬ_small : (ℬ.card : ℝ) < (n : ℝ) ^ (1 / 10 : ℝ)
    · exact large_n_case_small_B hn_pos_nat hb_pos hz.2 hp (hκ_le.trans hκA_le_one)
        (Real.sqrt_nonneg _) hL_le_sqrt_b hn25 hn910 hℬ_small
    · have hℬ_ge : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (ℬ.card : ℝ) := not_lt.mp hℬ_small
      let ℬ_small : Finset (Fin n) := ℬ.filter (fun j : Fin n ↦ p j ≤ 2 / (ℬ.card : ℝ))
      let ℬ_big : Finset (Fin n) := ℬ.filter (fun j : Fin n ↦ ¬ p j ≤ 2 / (ℬ.card : ℝ))
      have hℬ_pos : 0 < (ℬ.card : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hℬ_ge
      have hbig_le : (ℬ_big.card : ℝ) * (2 / (ℬ.card : ℝ)) ≤ 1 :=
        (by rw [Finset.sum_const, nsmul_eq_mul] :
          (ℬ_big.card : ℝ) * (2 / (ℬ.card : ℝ)) = ∑ _j ∈ ℬ_big, 2 / (ℬ.card : ℝ)).le.trans
          ((Finset.sum_le_sum fun j hj ↦ (not_le.mp (Finset.mem_filter.mp hj).2).le).trans
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun j _ _ ↦ hp.nonneg j).trans_eq hp.sum_eq_one))
      have hsmall_ge : (ℬ.card : ℝ) / 2 ≤ (ℬ_small.card : ℝ) := by
        have hdisj : Disjoint ℬ_small ℬ_big := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
        have hunion : ℬ_small ∪ ℬ_big = ℬ := by
          ext j; simp only [ℬ_small, ℬ_big, Finset.mem_union, Finset.mem_filter]; tauto
        have hcast : (ℬ_small.card : ℝ) + (ℬ_big.card : ℝ) = (ℬ.card : ℝ) := by
          exact_mod_cast
            (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
        have hbig2 := mul_le_mul_of_nonneg_right hbig_le hℬ_pos.le
        rw [mul_assoc, div_mul_cancel₀ _ hℬ_pos.ne', one_mul] at hbig2
        linarith only [hcast, hbig2]
      let K : ℕ := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
      have hn120_ge8 : (8 : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
        have hr1 : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 8 := hrpow_small.trans (min_le_left _ _)
        rw [Real.rpow_neg hn_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hr1
        linarith only [hr1]
      have hK_le_rpow : (K : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
      have hK_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) ≤ (K : ℝ) := by
        have h := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 20 : ℝ))
        dsimp only [K] at h ⊢; linarith only [h, hn120_ge8]
      have hK_le_small : K ≤ ℬ_small.card := by
        have h1 : (n : ℝ) ^ (1 / 10 : ℝ) = (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        exact Nat.cast_le.mp
          (hK_le_rpow.trans (by nlinarith only [h1, hℬ_ge, hsmall_ge, hn120_ge8]))
      let binsList : List (Fin n) := ℬ_small.toList.take K
      have hnodup : binsList.Nodup := ℬ_small.nodup_toList.take
      have hlen : binsList.length = K := by
        rw [List.length_take, Finset.length_toList, Nat.min_eq_left hK_le_small]
      let T : Fin n → ℝ := fun r ↦ (b : ℝ) / (n : ℝ) - z r + κ * L
      have h_alpha_le1 : (n : ℝ) ^ (-(1 / 50 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn_pos_nat) (by norm_num)
      have hthin := batchMeasure_real_forall_lt_le hn_pos_nat b (Measure.dirac (1 : ℝ)) hp
        binsList hnodup T (Real.rpow_nonneg hn_pos.le _) h_alpha_le1
        (fun prev j rest hsplit m' q _ _ hprop hm hq0 hq1 ↦
          large_n_case_large_B_step hc_b hn_pos_nat hp (b_hi := b_hi)
            (min_le_right _ _) ha_pos ha_le (show 2 * a = b_hi by dsimp only [a]; ring).le
            hexp_le hκ0 hκ_le
            rfl hbn hcb_log hL4 ha_log hrpow_small hpow_bnd hlog_ge1 hz_lt ℬ rfl hℬ_ge K
            hK_le_rpow binsList hnodup hlen
            (fun r hr ↦ Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_mem_take hr)))
            prev j rest hsplit m' q hprop hm hq0 hq1)
      let E_draw : Set (Fin b → BatchStepSpace) := {w : Fin b → BatchStepSpace |
        ∀ j ∈ binsList,
          ((Finset.univ.filter (fun l : Fin b ↦ sampleBin hn_pos_nat p (w l).1 = j)).card : ℝ) <
            T j}
      have hsub_ae : (goodBatch hn_pos_nat b z p (κ * L))ᶜ
          ≤ᵐ[batchMeasure b (Measure.dirac (1 : ℝ))] E_draw := by
        filter_upwards [ae_batchMeasure_weight_eq_one b] with w hw hnot
        by_contra hnotE
        simp only [E_draw, Set.mem_ofPred_eq, not_forall, not_lt] at hnotE
        rcases hnotE with ⟨j, _, hjT⟩
        have hgap := gap_batchSortedUpdate_dirac_one_ge_of_count hn_pos_nat hz.2 p w hw j
        exact hnot (mem_goodBatch_of_le_gap hn_pos_nat
          (by dsimp only [T] at hjT; linarith only [hgap, hjT]))
      have hexp_le' : (1 - (n : ℝ) ^ (-(1 / 50 : ℝ))) ^ K ≤ 1 / 2 := by
        have hpow_le := pow_le_pow_left₀ (by linarith only [h_alpha_le1])
          (Real.one_sub_le_exp_neg ((n : ℝ) ^ (-(1 / 50 : ℝ)))) K
        rw [← Real.exp_nat_mul] at hpow_le
        have h1 : (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (-(1 / 50 : ℝ)) = (n : ℝ) ^ (3 / 100 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        have h2 : (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 100 : ℝ) ≤ (K : ℝ) * (n : ℝ) ^ (-(1 / 50 : ℝ)) := by
          rw [← h1, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hK_ge_half (Real.rpow_nonneg hn_pos.le _)
        have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
          linarith only [Real.exp_one_gt_d9]
        exact hpow_le.trans ((Real.exp_le_exp.mpr (by linarith only [h2, hn3100])).trans hexp_neg1)
      rw [hlen] at hthin
      have hcompl_le : (batchMeasure b (Measure.dirac (1 : ℝ))).real
          (goodBatch hn_pos_nat b z p (κ * L))ᶜ ≤ 1 / 2 :=
        (measureReal_mono_ae hsub_ae).trans (hthin.trans hexp_le')
      rw [probReal_compl_eq_one_sub (measurableSet_goodBatch hn_pos_nat b z p (κ * L))] at hcompl_le
      linarith only [hcompl_le]

private lemma singleBatch_lower_small_n_large_b {N₀ : ℕ} (hN₀ : 2 ≤ N₀) :
    ∃ B₀ ≥ 1, ∃ κ_B2 > 0, ∀ {n b : ℕ} (hn2 : 2 ≤ n), n ≤ N₀ → B₀ ≤ b →
      ∀ {κ : ℝ}, 0 < κ → κ ≤ κ_B2 →
      ∀ {z p : Fin n → ℝ}, IsSortedNormalized z → IsProbVec p →
      (1 / 2 : ℝ) ≤ (batchMeasure b (Measure.dirac (1 : ℝ))).real
        (goodBatch (by omega) b z p (κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)))) := by
  let S_log : ℝ := Real.sqrt (Real.log (N₀ : ℝ))
  have hlogN_pos : 0 < Real.log (N₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
  have hS_log_pos : 0 < S_log := Real.sqrt_pos.mpr hlogN_pos
  let κ_B2 : ℝ := 1 / (48 * ((N₀ : ℝ) + 1) ^ 2 * (S_log + 1))
  have hκ_pos : 0 < κ_B2 := by positivity
  let B₀ : ℕ := max 256 (2304 * N₀)
  refine ⟨B₀, by omega, κ_B2, hκ_pos, fun {n b} hn2 hnN hb {κ} hκ0 hκ_le {z p} hz hp ↦ ?_⟩
  have hn_pos_nat : 0 < n := by omega
  have hb_ge256 : (256 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hb
  have hb_ge2304N : (2304 : ℝ) * (N₀ : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb_ge256]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_le_N : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hnN
  set L : ℝ := Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))
  have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
  have hL_le : L ≤ Real.sqrt (b : ℝ) * S_log := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hbn : (b : ℝ) / (n : ℝ) ≤ (b : ℝ) := div_le_self hb_pos.le (by exact_mod_cast hn_pos_nat)
    exact (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hbn hlog_nn).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hn_pos hn_le_N) hb_pos.le))).trans_eq
      (Real.sqrt_mul hb_pos.le _)
  by_cases hz_top : κ * L ≤ z ⟨0, hn_pos_nat⟩
  · rw [goodBatch_eq_univ_of_le hn_pos_nat hz_top, probReal_univ]; norm_num
  · have hz_lt : ∀ i : Fin n, z i < κ * L := fun i ↦
      (hz.1 (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val))).trans_lt (not_le.mp hz_top)
    have hκL_bound : 48 * ((N₀ : ℝ) + 1) ^ 2 * (κ * L) ≤ Real.sqrt (b : ℝ) := by
      have h1 := mul_le_mul hκ_le hL_le hL_nonneg hκ_pos.le
      have h2 : 48 * ((N₀ : ℝ) + 1) ^ 2 * κ_B2 * S_log ≤ 1 := by
        dsimp only [κ_B2]
        have hne : 48 * ((N₀ : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        rw [show 48 * ((N₀ : ℝ) + 1) ^ 2 *
            (1 / (48 * ((N₀ : ℝ) + 1) ^ 2 * (S_log + 1))) * S_log = S_log / (S_log + 1) by
          field_simp [hne]]
        exact (div_le_one (by positivity)).mpr (by linarith only [hS_log_pos])
      nlinarith only [h1, h2, Real.sqrt_nonneg (b : ℝ)]
    by_cases hp_hi : ∃ j : Fin n, (3 / 4 : ℝ) < p j
    · rcases hp_hi with ⟨j, hj⟩
      have hz_lo : -(((n : ℝ) - 1) * (κ * L)) ≤ z j := by
        have hsum_er : z j = -∑ i ∈ Finset.univ.erase j, z i := by
          linarith only [Finset.add_sum_erase Finset.univ z (Finset.mem_univ j), hz.2]
        have hcard : ((Finset.univ.erase j : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub hn_pos_nat, Nat.cast_one]
        have hle := (Finset.sum_le_sum fun i _ ↦ (hz_lt i).le).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
        linarith only [hsum_er, hle]
      have hsqrt_le_b : Real.sqrt (b : ℝ) ≤ (b : ℝ) / 16 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (b : ℝ) / 16)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hb_ge256])
      have hbn_le : (b : ℝ) / (n : ℝ) ≤ (b : ℝ) / 2 :=
        div_le_div_of_nonneg_left hb_pos.le (by norm_num) (by exact_mod_cast hn2)
      have hn_κL : (n : ℝ) * (κ * L) ≤ Real.sqrt (b : ℝ) := by
        have : (n : ℝ) ≤ 48 * ((N₀ : ℝ) + 1) ^ 2 := by nlinarith only [hn_le_N]
        nlinarith only [this, hκL_bound, mul_nonneg hκ0.le hL_nonneg]
      have hcheb : 2 * Real.sqrt (b : ℝ) + κ * L ≤ (b : ℝ) * p j - (b : ℝ) / (n : ℝ) + z j := by
        nlinarith only [hj, hb_pos, hbn_le, hz_lo, hn_κL, hsqrt_le_b]
      exact goodBatch_ge_of_chebyshev hn_pos_nat hb_pos hz.2 hp j hcheb
    · push Not at hp_hi
      have hex_j : ∃ j : Fin n, 1 / (n : ℝ) ≤ p j := by
        by_contra! hall
        have hlt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn_pos_nat⟩, Finset.mem_univ _⟩
          fun i _ ↦ hall i
        rw [hp.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hn_pos.ne'] at hlt
        exact lt_irrefl 1 hlt
      rcases hex_j with ⟨j, hj_lo⟩
      let q : unitInterval := ⟨p j, hp.nonneg j, hp.le_one j⟩
      have hvar_ge : (b : ℝ) / (4 * (N₀ : ℝ)) ≤ (b : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
        have hprod : 1 / (4 * (N₀ : ℝ)) ≤ (q : ℝ) * (1 - (q : ℝ)) :=
          (by ring : 1 / (4 * (N₀ : ℝ)) = (1 / (N₀ : ℝ)) * (1 / 4 : ℝ)).le.trans
            (mul_le_mul ((one_div_le_one_div_of_le hn_pos hn_le_N).trans hj_lo)
              (by linarith [hp_hi j]) (by norm_num) (unitInterval.nonneg q))
        exact (by ring : (b : ℝ) / (4 * (N₀ : ℝ)) = (b : ℝ) * (1 / (4 * (N₀ : ℝ)))).le.trans
          ((mul_le_mul_of_nonneg_left hprod hb_pos.le).trans_eq (by ring))
      have hvar_ge64 : 64 ≤ (b : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
        have h1 : 64 ≤ (b : ℝ) / (4 * (N₀ : ℝ)) :=
          (le_div_iff₀ (by positivity)).mpr
            (by linarith only [hb_ge2304N, Nat.cast_nonneg (α := ℝ) N₀])
        linarith only [h1, hvar_ge]
      let u : ℝ := (b : ℝ) / (n : ℝ) - z j - ((n : ℝ) - 1) * (κ * L)
      let v : ℝ := (b : ℝ) / (n : ℝ) - z j + κ * L
      have huv : u ≤ v := by
        have : 0 ≤ (n : ℝ) * (κ * L) := mul_nonneg hn_pos.le (mul_nonneg hκ0.le hL_nonneg)
        dsimp only [u, v]; linarith only [this]
      let f : (Fin b → BatchStepSpace) → ℕ :=
        fun w ↦ (Finset.univ.filter (fun l : Fin b ↦ sampleBin hn_pos_nat p (w l).1 = j)).card
      have hmp := (hasLaw_batchBinCount hn_pos_nat b (Measure.dirac (1 : ℝ)) hp j).measurePreserving
        (measurable_binCountNat hn_pos_nat p j)
      let S_bad : Set ℕ := {k : ℕ | u < (k : ℝ) ∧ (k : ℝ) < v}
      have hsub_ae : (goodBatch hn_pos_nat b z p (κ * L))ᶜ
          ≤ᵐ[batchMeasure b (Measure.dirac (1 : ℝ))] f ⁻¹' S_bad := by
        filter_upwards [ae_batchMeasure_weight_eq_one b] with w hw hnot
        by_contra hS
        simp only [Set.mem_preimage, S_bad, Set.mem_ofPred_eq, not_and, not_lt] at hS
        apply hnot; refine mem_goodBatch_of_le_gap hn_pos_nat ?_
        by_cases hu_lt : u < (f w : ℝ)
        · have hgap := gap_batchSortedUpdate_dirac_one_ge_of_count hn_pos_nat hz.2 p w hw j
          have hv_le : v ≤ (f w : ℝ) := hS hu_lt
          dsimp only [v, f] at hv_le; linarith only [hgap, hv_le]
        · refine gap_batchSortedUpdate_dirac_one_ge_of_count_neg hn2 hz.2 p w hw j ?_
          have hle_u : (f w : ℝ) ≤ u := not_lt.mp hu_lt
          dsimp only [u, f] at hle_u; linarith only [hle_u]
      have hsqrt_var : Real.sqrt (b : ℝ) / (2 * Real.sqrt (N₀ : ℝ)) ≤
          Real.sqrt ((b : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
        have h1 : Real.sqrt ((b : ℝ) / (4 * (N₀ : ℝ))) =
            Real.sqrt (b : ℝ) / (2 * Real.sqrt (N₀ : ℝ)) := by
          rw [Real.sqrt_div hb_pos.le, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact h1 ▸ Real.sqrt_le_sqrt hvar_ge
      have hdiv_sqrt : 6 / Real.sqrt ((b : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤
          12 * Real.sqrt (N₀ : ℝ) / Real.sqrt (b : ℝ) := by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6)
          (div_pos (Real.sqrt_pos.mpr hb_pos) (by positivity)) hsqrt_var
        rwa [div_div_eq_mul_div,
          show (6 : ℝ) * (2 * Real.sqrt (N₀ : ℝ)) = 12 * Real.sqrt (N₀ : ℝ) by ring] at h1
      have hbad_le : ((v - u) + 1) * (12 * Real.sqrt (N₀ : ℝ) / Real.sqrt (b : ℝ)) ≤ 1 / 2 := by
        rw [show v - u = (n : ℝ) * (κ * L) by dsimp only [u, v]; ring]
        have hsqrt_le_N : Real.sqrt (N₀ : ℝ) ≤ (N₀ : ℝ) + 1 :=
          (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
        have h1 : (n : ℝ) * Real.sqrt (N₀ : ℝ) ≤ ((N₀ : ℝ) + 1) ^ 2 := by
          nlinarith only [hn_le_N, hsqrt_le_N]
        have hterm1 :
            (n : ℝ) * (κ * L) * (12 * Real.sqrt (N₀ : ℝ) / Real.sqrt (b : ℝ)) ≤ 1 / 4 := by
          have h2 : 12 * ((n : ℝ) * (κ * L)) * Real.sqrt (N₀ : ℝ) ≤ Real.sqrt (b : ℝ) / 4 :=
            (by ring : 12 * ((n : ℝ) * (κ * L)) * Real.sqrt (N₀ : ℝ) =
              12 * ((n : ℝ) * Real.sqrt (N₀ : ℝ)) * (κ * L)).le.trans
              ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
                (mul_nonneg hκ0.le hL_nonneg)).trans (by linarith only [hκL_bound]))
          rw [mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr hb_pos)]; linarith only [h2]
        have hterm2 : 12 * Real.sqrt (N₀ : ℝ) / Real.sqrt (b : ℝ) ≤ 1 / 4 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hb_pos)]
          have hsq : (48 * Real.sqrt (N₀ : ℝ)) ^ 2 ≤ (Real.sqrt (b : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N₀), Real.sq_sqrt hb_pos.le]
            linarith only [hb_ge2304N]
          linarith only [le_of_sq_le_sq hsq (Real.sqrt_nonneg _)]
        linarith only [hterm1, hterm2]
      have hcompl_le : (batchMeasure b (Measure.dirac (1 : ℝ))).real
          (goodBatch hn_pos_nat b z p (κ * L))ᶜ ≤ 1 / 2 := by
        refine (measureReal_mono_ae hsub_ae).trans ?_
        rw [hmp.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
        exact (binomial_real_mem_Ioo_le hvar_ge64 huv).trans
          ((mul_le_mul_of_nonneg_left hdiv_sqrt (by linarith only [huv])).trans hbad_le)
      rw [probReal_compl_eq_one_sub (measurableSet_goodBatch hn_pos_nat b z p (κ * L))] at hcompl_le
      linarith only [hcompl_le]

private def IsUnitLoadState (n m : ℕ) (z : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∃ a : ℕ, z i = (a : ℝ) - (m : ℝ) / (n : ℝ)

private lemma isUnitLoadState_batchSortedLoad {n b : ℕ} (hn : 0 < n)
    (policy : ℕ → AllocTraj → Fin n → ℝ) {ω : AllocTraj} (hw : ∀ s : ℕ, (ω s).2 = 1) (k : ℕ) :
    IsUnitLoadState n (k * b) (batchSortedLoad hn b policy k ω) := by
  induction k with
  | zero => intro i; exact ⟨0, by simp [batchSortedLoad_zero]⟩
  | succ k ih =>
    intro i
    rw [batchSortedLoad_succ, batchSortedUpdate_apply, sortDesc_apply]
    let raw := batchRawUpdate (batchSortedLoad hn b policy k ω)
      (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
      (fun l : Fin b ↦ (batchDraw b k ω l).2) b
    let j := sortDescPerm raw i
    rcases ih j with ⟨a, ha⟩
    let cnt := (Finset.univ.filter (fun l : Fin b ↦
      sampleBin hn (policy k ω) (batchDraw b k ω l).1 = j)).card
    refine ⟨a + cnt, ?_⟩
    have hraw := rawUpdate_dirac_one_apply hn (batchSortedLoad hn b policy k ω) (policy k ω)
      (batchDraw b k ω) (fun l ↦ hw (k * b + l.val)) j
    change raw j = ((a + cnt : ℕ) : ℝ) - (((k + 1) * b : ℕ) : ℝ) / (n : ℝ)
    rw [show raw j = batchSortedLoad hn b policy k ω j + (cnt : ℝ) - (b : ℝ) / (n : ℝ) from hraw,
      ha]
    push_cast; ring

private lemma eq_zero_of_isUnitLoadState_of_lt {n m : ℕ} (hn : 0 < n) {z : Fin n → ℝ}
    (hz : IsSortedNormalized z) (hu : IsUnitLoadState n m z) (hlt : z ⟨0, hn⟩ < 1 / (n : ℝ)) :
    z = 0 := by
  rcases hu ⟨0, hn⟩ with ⟨a, ha⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hz0_nn : 0 ≤ z ⟨0, hn⟩ := by
    have h := nonneg_gap hn z; rwa [gap_eq_apply_zero_of_isSortedNormalized hn hz] at h
  have hmul_nn : 0 ≤ (n : ℝ) * z ⟨0, hn⟩ := mul_nonneg hn_pos.le hz0_nn
  have hmul_lt : (n : ℝ) * z ⟨0, hn⟩ < 1 := by
    have h1 := mul_lt_mul_of_pos_left hlt hn_pos; rwa [mul_one_div_cancel hn_pos.ne'] at h1
  have hint_eq : (n : ℝ) * z ⟨0, hn⟩ = ((n * a : ℤ) - (m : ℤ) : ℝ) := by
    rw [ha]; push_cast; field_simp [hn_pos.ne']
  have hz_int0 : (n * a : ℤ) - (m : ℤ) = 0 := by
    have hge : (0 : ℤ) ≤ (n * a : ℤ) - (m : ℤ) := by exact_mod_cast (hint_eq ▸ hmul_nn)
    have hlt' : (n * a : ℤ) - (m : ℤ) < (1 : ℤ) := by exact_mod_cast (hint_eq ▸ hmul_lt)
    omega
  have hz0_eq : z ⟨0, hn⟩ = 0 := by
    have h1 : (n : ℝ) * z ⟨0, hn⟩ = 0 := by rw [hint_eq]; exact_mod_cast hz_int0
    exact (mul_eq_zero.mp h1).resolve_left hn_pos.ne'
  have hz_le0 : ∀ i : Fin n, z i ≤ 0 := fun i ↦
    (hz.1 (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val))).trans_eq hz0_eq
  ext i
  by_contra hne
  have hsum_neg : (∑ j : Fin n, z j) < 0 :=
    (Finset.sum_lt_sum (fun j _ ↦ hz_le0 j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hz_le0 i) hne⟩).trans_eq Finset.sum_const_zero
  linarith [hz.2]

private lemma count_zero_eq_of_gap_lt_inv {n b : ℕ} (hn2 : 2 ≤ n)
    {p : Fin n → ℝ} (w : Fin b → BatchStepSpace) (hw : ∀ l : Fin b, (w l).2 = 1)
    (hlt : gap (batchSortedUpdate 0 (fun l : Fin b ↦ sampleBin (by omega) p (w l).1)
      (fun l : Fin b ↦ (w l).2) b) < 1 / (n : ℝ)) :
    b = n * (b / n) ∧
      (Finset.univ.filter (fun l : Fin b ↦ sampleBin (by omega) p (w l).1 = ⟨0, by omega⟩)).card =
        b / n := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let f : Fin b → Fin n := fun l ↦ sampleBin hn p (w l).1
  let c : Fin n → ℕ := fun i ↦ (Finset.univ.filter (fun l : Fin b ↦ f l = i)).card
  have hc_le : ∀ i : Fin n, n * c i ≤ b := fun i ↦ by
    have hgap := gap_batchSortedUpdate_dirac_one_ge_of_count hn (z := 0) (by simp) p w hw i
    simp only [Pi.zero_apply, zero_add] at hgap
    have h1 := mul_lt_mul_of_pos_left (hgap.trans_lt hlt) hn_pos
    rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne', mul_one_div_cancel hn_pos.ne'] at h1
    have h2 : n * c i < b + 1 := by
      exact_mod_cast (by linarith : (n : ℝ) * (c i : ℝ) < (b : ℝ) + 1)
    omega
  have hsum_c : (∑ i : Fin n, c i) = b := by
    rw [show (∑ i : Fin n, c i) = ∑ i : Fin n, ∑ l : Fin b, if f l = i then 1 else 0 from
      Finset.sum_congr rfl fun i _ ↦ Finset.card_filter _ _, Finset.sum_comm]
    have h2 : ∀ l : Fin b, (∑ i : Fin n, if f l = i then 1 else 0) = 1 := fun l ↦ by
      rw [Finset.sum_eq_single (f l) (fun i _ hi ↦ by simp [hi.symm]) (by simp)]; simp
    simp [h2]
  have hall_eq : ∀ i : Fin n, n * c i = b := fun i ↦ by
    have hsum_diff : (∑ j : Fin n, (b - n * c j)) = 0 := by
      have h1 : (∑ j : Fin n, (b - n * c j)) + ∑ j : Fin n, n * c j = ∑ _j : Fin n, b := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hc_le j)
      rw [← Finset.mul_sum, hsum_c, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at h1
      omega
    have hi0 := Finset.sum_eq_zero_iff.mp hsum_diff i (Finset.mem_univ i)
    have hle := hc_le i; omega
  have hc0 := hall_eq ⟨0, hn⟩
  have hdiv : b / n = c ⟨0, hn⟩ := by rw [← hc0, Nat.mul_div_right _ hn]
  exact ⟨by rw [hdiv, hc0], hdiv.symm⟩

private lemma singleBatch_lower_small_n_small_b {n b m_past : ℕ} (hn2 : 2 ≤ n) (hb : 1 ≤ b)
    {z p : Fin n → ℝ} (hz : IsSortedNormalized z) (hu : IsUnitLoadState n m_past z)
    (hp : IsProbVec p) {θ : ℝ} (hθ : θ ≤ 1 / (n : ℝ)) :
    (1 / 2 : ℝ) ≤ (batchMeasure b (Measure.dirac (1 : ℝ))).real (goodBatch (by omega) b z p θ) := by
  have hn : 0 < n := by omega
  by_cases hz_top : 1 / (n : ℝ) ≤ z ⟨0, hn⟩
  · rw [goodBatch_eq_univ_of_le hn (hθ.trans hz_top), probReal_univ]; norm_num
  · have hz0 : z = 0 := eq_zero_of_isUnitLoadState_of_lt hn hz hu (not_le.mp hz_top)
    subst hz0
    have hlt_of : ∀ w : Fin b → BatchStepSpace, w ∉ goodBatch hn b 0 p θ →
        gap (batchSortedUpdate 0 (fun l ↦ sampleBin hn p (w l).1) (fun l ↦ (w l).2) b) <
          1 / (n : ℝ) := fun w hnot ↦ by
      by_contra! hge; exact hnot (mem_goodBatch_of_le_gap hn (hθ.trans hge))
    by_cases hdvd : b = n * (b / n)
    · have hq_pos : 1 ≤ b / n := Nat.div_pos (Nat.le_of_dvd hb ⟨b / n, hdvd⟩) hn
      let f : (Fin b → BatchStepSpace) → ℕ := fun w ↦
        (Finset.univ.filter (fun l : Fin b ↦ sampleBin hn p (w l).1 = ⟨0, hn⟩)).card
      have hmp := (hasLaw_batchBinCount hn b (Measure.dirac (1 : ℝ)) hp ⟨0, hn⟩).measurePreserving
        (measurable_binCountNat hn p ⟨0, hn⟩)
      have hsub_ae :
          (goodBatch hn b 0 p θ)ᶜ ≤ᵐ[batchMeasure b (Measure.dirac (1 : ℝ))] f ⁻¹' {b / n} := by
        filter_upwards [ae_batchMeasure_weight_eq_one b] with w hw hnot
        exact (count_zero_eq_of_gap_lt_inv hn2 w hw (hlt_of w hnot)).2
      have hbin_le : (batchMeasure b (Measure.dirac (1 : ℝ))).real (f ⁻¹' {b / n}) ≤ 1 / 2 := by
        rw [hmp.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
        have hle := binomial_real_singleton_le_one_half n (b / n) hn2 hq_pos
          ⟨p ⟨0, hn⟩, hp.nonneg _, hp.le_one _⟩
        rwa [← hdvd] at hle
      have hcompl_le :
          (batchMeasure b (Measure.dirac (1 : ℝ))).real (goodBatch hn b 0 p θ)ᶜ ≤ 1 / 2 :=
        (measureReal_mono_ae hsub_ae).trans hbin_le
      rw [probReal_compl_eq_one_sub (measurableSet_goodBatch hn b 0 p θ)] at hcompl_le
      linarith
    · have hsub_ae : (goodBatch hn b 0 p θ)ᶜ ≤ᵐ[batchMeasure b (Measure.dirac (1 : ℝ))] ∅ := by
        filter_upwards [ae_batchMeasure_weight_eq_one b] with w hw hnot
        exact hdvd (count_zero_eq_of_gap_lt_inv hn2 w hw (hlt_of w hnot)).1
      have hcompl_le : (batchMeasure b (Measure.dirac (1 : ℝ))).real (goodBatch hn b 0 p θ)ᶜ ≤ 0 :=
        (measureReal_mono_ae hsub_ae).trans_eq (by simp)
      rw [probReal_compl_eq_one_sub (measurableSet_goodBatch hn b 0 p θ)] at hcompl_le
      linarith

/-! ### 4. Theorem 5.2: Conditional and Unconditional Adaptive Lower Bounds -/

/-- **Theorem 5.2, conditional form (`\label{thm:lower}`, lines 1163–1174)**:
for every `c_b > 0`, there exists `κ > 0` such that for all `n ≥ 1`, all `b ≥ 1` satisfying
`b ≥ c_b * n * log n`, any adaptive batch allocation policy `policy`, and every batch index `k`,
under unit ball weights (`Measure.dirac 1`),
`P[max (Gap(k * b)) (Gap((k + 1) * b)) ≥ κ * √((b / n) * log n) | ℱ^{k * b}] ≥ 1 / 2` a.e. -/
theorem thm_lower_condExp {c_b : ℝ} (hc_b : 0 < c_b) :
    ∃ κ > 0, ∀ {n b : ℕ} (hn : 1 ≤ n), 1 ≤ b →
      c_b * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) →
      ∀ {policy : ℕ → AllocTraj → Fin n → ℝ}, IsAdaptiveBatchPolicy b policy →
      ∀ k : ℕ,
        ∀ᵐ ω ∂allocMeasure (Measure.dirac (1 : ℝ)),
          (1 / 2 : ℝ) ≤
            (allocMeasure (Measure.dirac (1 : ℝ)))[
              {ω' : AllocTraj |
                κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
                  max (stepGap hn b policy (k * b) ω')
                    (stepGap hn b policy ((k + 1) * b) ω')}.indicator (fun _ ↦ (1 : ℝ)) |
              allocFiltration (k * b)] ω := by
  obtain ⟨N₀, hN₀_ge, κ_A, hκA_pos, hstepA⟩ := singleBatch_lower_large_n hc_b
  obtain ⟨B₀, _, κ_B2, hκB2_pos, hstepB2⟩ :=
    singleBatch_lower_small_n_large_b (N₀ := N₀) (by omega)
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
  let κ_B1 : ℝ := 1 / ((N₀ : ℝ) * (Real.sqrt ((B₀ : ℝ) * Real.log (N₀ : ℝ)) + 1))
  have hκB1_pos : 0 < κ_B1 := by positivity
  let κ : ℝ := min κ_A (min κ_B1 κ_B2)
  have hκ_pos : 0 < κ := lt_min hκA_pos (lt_min hκB1_pos hκB2_pos)
  refine ⟨κ, hκ_pos, fun {n b} hn hb hbn {policy} hpol k ↦ ?_⟩
  let θ : ℝ := κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))
  let E : Set (AllocTraj × (Fin b → BatchStepSpace)) :=
    {p : AllocTraj × (Fin b → BatchStepSpace) |
      θ ≤ max (batchSortedLoad hn b policy k p.1 ⟨0, hn⟩)
        (gap (batchSortedUpdate (batchSortedLoad hn b policy k p.1)
          (fun l : Fin b ↦ sampleBin hn (policy k p.1) (p.2 l).1)
          (fun l : Fin b ↦ (p.2 l).2) b))}
  have hE_meas : MeasurableSet[(allocFiltration (k * b)).prod inferInstance] E := by
    let mF := (allocFiltration (k * b)).prod
      (inferInstance : MeasurableSpace (Fin b → BatchStepSpace))
    have hfst : Measurable[mF, allocFiltration (k * b)]
        (Prod.fst : AllocTraj × (Fin b → BatchStepSpace) → AllocTraj) :=
      @measurable_fst _ _ (allocFiltration (k * b)) _
    have h1 : Measurable[mF] (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦
        batchSortedLoad hn b policy k p.1 ⟨0, hn⟩) := by
      have hcomp : (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦
          batchSortedLoad hn b policy k p.1 ⟨0, hn⟩) =
          (fun y : Fin n → ℝ ↦ y ⟨0, hn⟩) ∘
            (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦ batchSortedLoad hn b policy k p.1) :=
        rfl
      rw [hcomp]
      exact measurable_comp_of (measurable_pi_apply (⟨0, hn⟩ : Fin n))
        (measurable_comp_fil (measurable_batchSortedLoad hn b hpol.1 k) hfst)
    exact measurableSet_le measurable_const (h1.max (measurable_batchNextGap hn hpol k))
  have hE_eq : {ω' : AllocTraj | (ω', batchDraw b k ω') ∈ E} =
      {ω' : AllocTraj |
        θ ≤ max (stepGap hn b policy (k * b) ω') (stepGap hn b policy ((k + 1) * b) ω')} := by
    ext ω'
    change (θ ≤ max (batchSortedLoad hn b policy k ω' ⟨0, hn⟩)
        (gap (batchSortedUpdate (batchSortedLoad hn b policy k ω')
          (fun l : Fin b ↦ sampleBin hn (policy k ω') (batchDraw b k ω' l).1)
          (fun l : Fin b ↦ (batchDraw b k ω' l).2) b))) ↔
      θ ≤ max (stepGap hn b policy (k * b) ω') (stepGap hn b policy ((k + 1) * b) ω')
    rw [stepGap_mul_right hn hb policy k ω', stepGap_def,
      stepSortedLoad_mul_right hn hb policy (k + 1) ω', batchSortedLoad_succ]
  have hbound : ∀ᵐ ω ∂allocMeasure (Measure.dirac (1 : ℝ)),
      (1 / 2 : ℝ) ≤ (batchMeasure b (Measure.dirac (1 : ℝ))).real {z | (ω, z) ∈ E} := by
    have hslice_eq : ∀ ω, {z | (ω, z) ∈ E} =
        goodBatch hn b (batchSortedLoad hn b policy k ω) (policy k ω) θ := fun _ ↦ rfl
    simp_rw [hslice_eq]
    by_cases hn1 : n = 1
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hz0 : 0 ≤ batchSortedLoad hn b policy k ω ⟨0, hn⟩ := by
        simpa [gap_eq_apply_zero_of_isSortedNormalized hn
          (isSortedNormalized_batchSortedLoad hn b policy k ω)] using
          nonneg_gap hn (batchSortedLoad hn b policy k ω)
      rw [goodBatch_eq_univ_of_le hn ((by simp [θ, hn1] : θ = 0).symm ▸ hz0), probReal_univ]
      norm_num
    · have hn2 : 2 ≤ n := by omega
      by_cases hnN : N₀ + 1 ≤ n
      · exact Filter.Eventually.of_forall fun ω ↦
          hstepA hnN hb hbn hκ_pos (min_le_left _ _)
            (isSortedNormalized_batchSortedLoad hn b policy k ω) (hpol.2 k ω)
      · have hn_le : n ≤ N₀ := by omega
        by_cases hbB : B₀ ≤ b
        · exact Filter.Eventually.of_forall fun ω ↦
            hstepB2 hn2 hn_le hbB hκ_pos ((min_le_right _ _).trans (min_le_right _ _))
              (isSortedNormalized_batchSortedLoad hn b policy k ω) (hpol.2 k ω)
        · have hb_le : b ≤ B₀ := by omega
          have hθ_le : θ ≤ 1 / (n : ℝ) := by
            have hL_le : Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
                Real.sqrt ((B₀ : ℝ) * Real.log (N₀ : ℝ)) :=
              Real.sqrt_le_sqrt (mul_le_mul ((div_le_self (Nat.cast_nonneg b)
                (by exact_mod_cast hn)).trans (by exact_mod_cast hb_le))
                (Real.log_le_log (by positivity) (by exact_mod_cast hn_le))
                (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg B₀))
            have hκ_le : κ ≤ κ_B1 := (min_le_right _ _).trans (min_le_left _ _)
            have hL_le1 : Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
                Real.sqrt ((B₀ : ℝ) * Real.log (N₀ : ℝ)) + 1 := by linarith only [hL_le]
            have h1 := mul_le_mul hκ_le hL_le1 (Real.sqrt_nonneg _) hκB1_pos.le
            have h2 : κ_B1 * (Real.sqrt ((B₀ : ℝ) * Real.log (N₀ : ℝ)) + 1) = 1 / (N₀ : ℝ) := by
              dsimp only [κ_B1]; field_simp
            exact h1.trans (h2.le.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hn)
              (by exact_mod_cast hn_le)))
          filter_upwards [ae_all_stepWeight_eq_one] with ω hw
          exact singleBatch_lower_small_n_small_b hn2 hb
            (isSortedNormalized_batchSortedLoad hn b policy k ω)
            (isUnitLoadState_batchSortedLoad hn policy hw k) (hpol.2 k ω) hθ_le
  rw [← hE_eq]
  exact le_condExp_indicator_batch_ae hE_meas hbound

/-- **Theorem 5.2 (`\label{thm:lower}`, lines 1163–1168)**:
for every `c_b > 0`, there exists `κ > 0` such that for all `n ≥ 1`, all `b ≥ 1` satisfying
`b ≥ c_b * n * log n`, any adaptive batch allocation policy `policy`, and every batch index `k`,
under unit ball weights (`Measure.dirac 1`),
`P[max (Gap(k * b)) (Gap((k + 1) * b)) ≥ κ * √((b / n) * log n)] ≥ 1 / 2`. -/
theorem thm_lower {c_b : ℝ} (hc_b : 0 < c_b) :
    ∃ κ > 0, ∀ {n b : ℕ} (hn : 1 ≤ n), 1 ≤ b →
      c_b * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) →
      ∀ {policy : ℕ → AllocTraj → Fin n → ℝ}, IsAdaptiveBatchPolicy b policy →
      ∀ k : ℕ,
        (1 / 2 : ℝ) ≤
          (allocMeasure (Measure.dirac (1 : ℝ))).real
            {ω : AllocTraj |
              κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
                max (stepGap hn b policy (k * b) ω)
                  (stepGap hn b policy ((k + 1) * b) ω)} := by
  obtain ⟨κ, hκ_pos, hcond⟩ := thm_lower_condExp hc_b
  refine ⟨κ, hκ_pos, fun {n b} hn hb hbn {policy} hpol k ↦ ?_⟩
  let S : Set AllocTraj := {ω : AllocTraj |
    κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
      max (stepGap hn b policy (k * b) ω) (stepGap hn b policy ((k + 1) * b) ω)}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (((measurable_stepGap hn b hpol.1 (k * b)).mono (allocFiltration.le _) le_rfl).max
      ((measurable_stepGap hn b hpol.1 ((k + 1) * b)).mono (allocFiltration.le _) le_rfl))
  have hint : (1 / 2 : ℝ) ≤ ∫ ω,
      (allocMeasure (Measure.dirac (1 : ℝ)))[S.indicator (fun _ ↦ (1 : ℝ)) |
        allocFiltration (k * b)] ω ∂allocMeasure (Measure.dirac (1 : ℝ)) := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono_ae (integrable_const (1 / 2 : ℝ)) integrable_condExp (hcond hn hb hbn hpol k)
  rwa [integral_condExp (allocFiltration.le (k * b)), integral_indicator hS_meas,
    setIntegral_const, smul_eq_mul, mul_one] at hint

/-- **Theorem 5.2 (`\label{thm:lower}`, lines 1163–1168)** stated for any `t : ℕ` divisible by
`b`: `P[max (Gap(t)) (Gap(t + b)) ≥ κ * √((b / n) * log n)] ≥ 1 / 2`. -/
theorem thm_lower_of_dvd {c_b : ℝ} (hc_b : 0 < c_b) :
    ∃ κ > 0, ∀ {n b : ℕ} (hn : 1 ≤ n), 1 ≤ b →
      c_b * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) →
      ∀ {policy : ℕ → AllocTraj → Fin n → ℝ}, IsAdaptiveBatchPolicy b policy →
      ∀ t : ℕ, b ∣ t →
        (1 / 2 : ℝ) ≤
          (allocMeasure (Measure.dirac (1 : ℝ))).real
            {ω : AllocTraj |
              κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
                max (stepGap hn b policy t ω) (stepGap hn b policy (t + b) ω)} := by
  obtain ⟨κ, hκ_pos, hthm⟩ := thm_lower hc_b
  refine ⟨κ, hκ_pos, fun {n b} hn hb hbn {policy} hpol t ht ↦ ?_⟩
  rcases ht with ⟨k, rfl⟩
  simpa only [mul_comm b k, show k * b + b = (k + 1) * b by ring] using hthm hn hb hbn hpol k

end Papers.arxiv_2302_04399
