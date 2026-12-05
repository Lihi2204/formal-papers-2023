module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daylen K. Thimm, "Most Iterations of
   Projections Converge", arXiv:2311.04663, https://arxiv.org/abs/2311.04663. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LowerPorosity
public import Papers.arxiv_2311_04663.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Greedy $L$-Partitions, Simplifications of Quasi-Normality, and Complement Decompositions

This module proves that the greedy $L$-partition minimizes block starting indices and maximizes
both unweighted and weight-family reciprocal sums among all admissible $L$-partitions of full
blocks, derives the simplified and greedy characterizations of quasi-normal sequences, establishes
the countable union/intersection decompositions of the complements of $\mathcal{N}$ and
$\mathcal{N}_f$, constructs the canonical prefix-preserving cyclic fill sequence, and proves
that the short-greedy sets $\mathcal{B}_{N, k}$ are lower porous.

## Main declarations

- `greedyIndex_isSome_of_isAdmissiblePartition`, `greedyPart_le_of_isAdmissiblePartition`:
  existence and index-by-index minimality of the greedy $L$-partition.
- `tsum_one_div_greedyPart_ge`, `tsum_one_div_greedyPart_gt_of_ne`: optimality (and strict
  optimality for distinct convergent partitions) of the greedy $L$-partition.
- `isQuasiNormal_iff_not_summable`, `isQuasiNormal_iff_greedy`, `isQuasiNormal_iff_greedy_ge`:
  the simplified and greedy characterizations of quasi-normal sequences.
- `IsQuasiPeriodic.isQuasiNormal`: every quasi-periodic sequence over a nonempty alphabet is
  quasi-normal.
- `tsum_weighted_greedyPart_ge`, `tsum_weighted_greedyPart_gt_of_ne`, `hasWeightedDiv_iff_greedy`:
  optimality of the greedy $L$-partition for weight families $f^L_r$.
- `compl_quasiNormalSet_eq`, `compl_quasiNormalSet_subset_top`,
  `compl_weightedQuasiNormalSet_eq`, `compl_weightedQuasiNormalSet_subset_top`:
  complement decompositions into $\mathcal{A}_{L, M}$ and $\mathcal{B}_{L, k}$.
- `fillWithZeroAndCycle`, `greedyPart_fillWithZeroAndCycle_prefix`:
  prefix-preserving buffer-and-cycle construction and its forced greedy block indices.
- `isLowerPorous_shortGreedySet`: lower porosity of $\mathcal{B}_{N, k}$ for $2 \le N$.

## Source correspondence

- `arXiv:2311.04663`, Section 2.1.
- `arXiv:2311.04663`, Section 2.2.
- `arXiv:2311.04663`, Section 3.2.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_04663

/-! ### Greedy $L$-Partition Minimality and Optimality -/

/-- If `x` admits an admissible $L$-partition `r'` of full blocks with `0 < L`, then the greedy
$L$-partition of `x` exists and satisfies `greedyPart L x k ≤ r' k` for every `k`. -/
theorem greedyIndex_isSome_and_le_of_isAdmissiblePartition {N L : ℕ} {x : SeqSpace N}
    {r' : ℕ → ℕ} (hL : 0 < L) (hr' : IsAdmissiblePartition L r')
    (hfull : ∀ k : ℕ, HasFullBlockAt L x (r' k)) (k : ℕ) :
    (greedyIndex L x k).isSome ∧ greedyPart L x k ≤ r' k := by
  induction k with
  | zero =>
    have h0 : (greedyIndex L x 0).isSome :=
      greedyIndex_zero_isSome_iff.mpr ⟨hL, ⟨r' 0, hfull 0⟩⟩
    exact ⟨h0, greedyPart_zero_min hL (hfull 0)⟩
  | succ k ih =>
    have hstep : greedyPart L x k + L ≤ r' (k + 1) :=
      (Nat.add_le_add_right ih.2 L).trans (hr' k)
    have hsucc : (greedyIndex L x (k + 1)).isSome :=
      greedyIndex_succ_isSome_iff.mpr ⟨ih.1, ⟨r' (k + 1), hstep, hfull (k + 1)⟩⟩
    exact ⟨hsucc, greedyPart_succ_min ih.1 hstep (hfull (k + 1))⟩

/-- Existence of the greedy $L$-partition whenever any admissible $L$-partition of full blocks
exists with `0 < L`. -/
theorem hasGreedyPartition_of_isAdmissiblePartition {N L : ℕ} {x : SeqSpace N}
    {r' : ℕ → ℕ} (hL : 0 < L) (hr' : IsAdmissiblePartition L r')
    (hfull : ∀ k : ℕ, HasFullBlockAt L x (r' k)) :
    HasGreedyPartition L x :=
  fun k ↦ (greedyIndex_isSome_and_le_of_isAdmissiblePartition hL hr' hfull k).1

/-- Index-by-index minimality `greedyPart L x k ≤ r' k` among all admissible $L$-partitions of full
blocks. -/
theorem greedyPart_le_of_isAdmissiblePartition {N L : ℕ} {x : SeqSpace N}
    {r' : ℕ → ℕ} (hL : 0 < L) (hr' : IsAdmissiblePartition L r')
    (hfull : ∀ k : ℕ, HasFullBlockAt L x (r' k)) (k : ℕ) :
    greedyPart L x k ≤ r' k :=
  (greedyIndex_isSome_and_le_of_isAdmissiblePartition hL hr' hfull k).2

private lemma one_div_nat_add_one_le_of_le {a b : ℕ} (hab : a ≤ b) :
    (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
  exact one_div_le_one_div_of_le ha hle

private lemma one_div_nat_add_one_lt_of_lt {a b : ℕ} (hab : a < b) :
    (1 : ℝ) / ((b : ℝ) + 1) < 1 / ((a : ℝ) + 1) := by
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hlt : (a : ℝ) + 1 < (b : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hab 1
  exact one_div_lt_one_div_of_lt ha hlt

/-- Optimality of the greedy $L$-partition: if the greedy reciprocal sum converges, then the
reciprocal sum of any admissible $L$-partition `r'` of full blocks converges and is at most the
greedy sum. -/
theorem tsum_one_div_greedyPart_ge {N L : ℕ} {x : SeqSpace N} {r' : ℕ → ℕ}
    (hL : 0 < L) (hr' : IsAdmissiblePartition L r')
    (hfull : ∀ k : ℕ, HasFullBlockAt L x (r' k))
    (hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((greedyPart L x k : ℝ) + 1))) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((r' k : ℝ) + 1)) ∧
      (∑' k : ℕ, (1 : ℝ) / ((r' k : ℝ) + 1)) ≤
        (∑' k : ℕ, (1 : ℝ) / ((greedyPart L x k : ℝ) + 1)) := by
  have hle : ∀ k : ℕ, (1 : ℝ) / ((r' k : ℝ) + 1) ≤ 1 / ((greedyPart L x k : ℝ) + 1) :=
    fun k ↦ one_div_nat_add_one_le_of_le (greedyPart_le_of_isAdmissiblePartition hL hr' hfull k)
  have hsum' : Summable (fun k : ℕ ↦ (1 : ℝ) / ((r' k : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum
  exact ⟨hsum', hsum'.tsum_le_tsum hle hsum⟩

/-- Contrapositive of `tsum_one_div_greedyPart_ge`: divergence for any admissible $L$-partition
`r'` of full blocks forces divergence for the greedy $L$-partition. -/
theorem not_summable_one_div_greedyPart {N L : ℕ} {x : SeqSpace N} {r' : ℕ → ℕ}
    (hL : 0 < L) (hr' : IsAdmissiblePartition L r')
    (hfull : ∀ k : ℕ, HasFullBlockAt L x (r' k))
    (hns : ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((r' k : ℝ) + 1))) :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((greedyPart L x k : ℝ) + 1)) :=
  fun hsum ↦ hns (tsum_one_div_greedyPart_ge hL hr' hfull hsum).1

/-- Strict optimality of the greedy $L$-partition: for any admissible $L$-partition `r'` of full
blocks distinct from `greedyPart L x`, if the greedy reciprocal sum converges, then the `r'`
sum is strictly smaller. -/
theorem tsum_one_div_greedyPart_gt_of_ne {N L : ℕ} {x : SeqSpace N} {r' : ℕ → ℕ}
    (hL : 0 < L) (hr' : IsAdmissiblePartition L r')
    (hfull : ∀ k : ℕ, HasFullBlockAt L x (r' k))
    (hne : greedyPart L x ≠ r')
    (hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((greedyPart L x k : ℝ) + 1))) :
    (∑' k : ℕ, (1 : ℝ) / ((r' k : ℝ) + 1)) <
      (∑' k : ℕ, (1 : ℝ) / ((greedyPart L x k : ℝ) + 1)) := by
  have hsum' := (tsum_one_div_greedyPart_ge hL hr' hfull hsum).1
  have hle : ∀ k : ℕ, (1 : ℝ) / ((r' k : ℝ) + 1) ≤ 1 / ((greedyPart L x k : ℝ) + 1) :=
    fun k ↦ one_div_nat_add_one_le_of_le (greedyPart_le_of_isAdmissiblePartition hL hr' hfull k)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, greedyPart L x k₀ ≠ r' k₀ := by
    by_contra! hall
    exact hne (funext hall)
  have hlt_k₀ : greedyPart L x k₀ < r' k₀ :=
    lt_of_le_of_ne (greedyPart_le_of_isAdmissiblePartition hL hr' hfull k₀) hk₀
  exact hsum'.tsum_lt_tsum hle (one_div_nat_add_one_lt_of_lt hlt_k₀) hsum

/-! ### Simplified and Greedy Characterizations of Quasi-Normality -/

private lemma exists_nat_sum_Ico_ge {u : ℕ → ℝ} (hu : ∀ k : ℕ, 0 ≤ u k)
    (hns : ¬ Summable u) (a : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ b : ℕ, a < b ∧ B ≤ ∑ k ∈ Finset.Ico a b, u k := by
  have htend : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, u k) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg hu |>.mp hns
  obtain ⟨b, hb⟩ :=
    eventually_atTop.mp (htend.eventually_ge_atTop ((∑ k ∈ Finset.range a, u k) + B))
  have hb_ge := hb b le_rfl
  have hab : a < b := by
    by_contra! hle
    have hsum_le : ∑ k ∈ Finset.range b, u k ≤ ∑ k ∈ Finset.range a, u k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) (fun _ _ _ ↦ hu _)
    linarith
  refine ⟨b, hab, ?_⟩
  rw [Finset.sum_Ico_eq_sub _ hab.le]
  linarith

private noncomputable def blockEndpoint {u : ℕ → ℝ} (hu : ∀ k : ℕ, 0 ≤ u k)
    (hns : ¬ Summable u) : ℕ → ℕ
  | 0 => 0
  | l + 1 => by
      classical
      exact Nat.find (exists_nat_sum_Ico_ge hu hns (blockEndpoint hu hns l) ((l : ℝ) + 1)
        (by positivity))

private lemma blockEndpoint_zero {u : ℕ → ℝ} (hu : ∀ k : ℕ, 0 ≤ u k) (hns : ¬ Summable u) :
    blockEndpoint hu hns 0 = 0 :=
  rfl

private lemma blockEndpoint_step {u : ℕ → ℝ} (hu : ∀ k : ℕ, 0 ≤ u k) (hns : ¬ Summable u)
    (l : ℕ) :
    blockEndpoint hu hns l < blockEndpoint hu hns (l + 1) ∧
      ((l : ℝ) + 1) ≤
        ∑ k ∈ Finset.Ico (blockEndpoint hu hns l) (blockEndpoint hu hns (l + 1)), u k := by
  classical
  simpa only [blockEndpoint] using
    Nat.find_spec (exists_nat_sum_Ico_ge hu hns (blockEndpoint hu hns l) ((l : ℝ) + 1)
      (by positivity))

private lemma blockEndpoint_strictMono {u : ℕ → ℝ} (hu : ∀ k : ℕ, 0 ≤ u k) (hns : ¬ Summable u) :
    StrictMono (blockEndpoint hu hns) :=
  strictMono_nat_of_lt_succ fun l ↦ (blockEndpoint_step hu hns l).1

private lemma id_le_blockEndpoint {u : ℕ → ℝ} (hu : ∀ k : ℕ, 0 ≤ u k) (hns : ¬ Summable u)
    (l : ℕ) : l ≤ blockEndpoint hu hns l :=
  (blockEndpoint_strictMono hu hns).id_le l

private noncomputable def growthGaugeOfBlocks (r idx : ℕ → ℕ) (t : ℕ) : ℝ :=
  (((Finset.range (t + 1)).filter (fun m : ℕ ↦ r (idx (m + 1)) ≤ t)).card : ℝ) + 1

private lemma growthGaugeOfBlocks_pos (r idx : ℕ → ℕ) (t : ℕ) :
    0 < growthGaugeOfBlocks r idx t := by
  unfold growthGaugeOfBlocks
  positivity

private lemma growthGaugeOfBlocks_eval {r idx : ℕ → ℕ} (hr : StrictMono r)
    (hidx : StrictMono idx) {l k : ℕ} (hlo : idx l ≤ k) (hhi : k < idx (l + 1)) :
    growthGaugeOfBlocks r idx (r k) = (l : ℝ) + 1 := by
  unfold growthGaugeOfBlocks
  have hfilt :
      (Finset.range (r k + 1)).filter (fun m : ℕ ↦ r (idx (m + 1)) ≤ r k) =
        Finset.range l := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hm
      by_contra! hlm
      have hsucc_ge : idx (l + 1) ≤ idx (m + 1) := hidx.monotone (Nat.add_le_add_right hlm 1)
      have hlt : r k < r (idx (m + 1)) := hr (lt_of_lt_of_le hhi hsucc_ge)
      omega
    · intro hml
      have hsucc_le : idx (m + 1) ≤ idx l := hidx.monotone (Nat.succ_le_of_lt hml)
      have hle_rk : r (idx (m + 1)) ≤ r k := hr.monotone (hsucc_le.trans hlo)
      have hm_lt : m < r k + 1 := by
        have hm_le : m ≤ idx (m + 1) := (hidx.id_le (m + 1)).trans' (Nat.le_succ m)
        have hidx_le : idx (m + 1) ≤ r (idx (m + 1)) := hr.id_le (idx (m + 1))
        omega
      exact ⟨hm_lt, hle_rk⟩
  rw [hfilt, Finset.card_range]

private lemma tendsto_growthGaugeOfBlocks {r idx : ℕ → ℕ} (hr : StrictMono r)
    (hidx : StrictMono idx) :
    Tendsto (growthGaugeOfBlocks r idx) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨l, hl⟩ := exists_nat_ge B
  refine ⟨r (idx l), fun t ht ↦ ?_⟩
  unfold growthGaugeOfBlocks
  have hsub :
      Finset.range l ⊆ (Finset.range (t + 1)).filter (fun m : ℕ ↦ r (idx (m + 1)) ≤ t) := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    have hsucc_le : idx (m + 1) ≤ idx l := hidx.monotone (Nat.succ_le_of_lt hm)
    have hr_le : r (idx (m + 1)) ≤ r (idx l) := hr.monotone hsucc_le
    have hm_lt : m < t + 1 := by
      have hm_le : m ≤ idx (m + 1) := (hidx.id_le (m + 1)).trans' (Nat.le_succ m)
      have hidx_le : idx (m + 1) ≤ r (idx (m + 1)) := hr.id_le (idx (m + 1))
      omega
    exact ⟨hm_lt, hr_le.trans ht⟩
  have hcard : l ≤ ((Finset.range (t + 1)).filter (fun m : ℕ ↦ r (idx (m + 1)) ≤ t)).card := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hcard_real : (l : ℝ) ≤
      (((Finset.range (t + 1)).filter (fun m : ℕ ↦ r (idx (m + 1)) ≤ t)).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- Simplified characterization of quasi-normal sequences: `x` is quasi-normal if and only if
there exist `L > 0` and an admissible $L$-partition `r` of full blocks such that
$\sum_{k=0}^\infty \frac{1}{r_k + 1} = \infty$. -/
theorem isQuasiNormal_iff_not_summable {N : ℕ} {x : SeqSpace N} :
    IsQuasiNormal x ↔
      ∃ (L : ℕ) (r : ℕ → ℕ),
        0 < L ∧ IsAdmissiblePartition L r ∧ (∀ k : ℕ, HasFullBlockAt L x (r k)) ∧
        ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((r k : ℝ) + 1)) := by
  constructor
  · rintro ⟨L, r, f, hL, hr, hfull, hf_pos, hf_tendsto, hns⟩
    refine ⟨L, r, hL, hr, hfull, fun hsum ↦ hns ?_⟩
    have hr_tendsto : Tendsto r atTop atTop := (hr.strictMono hL).tendsto_atTop
    have hfr_tendsto : Tendsto (fun k : ℕ ↦ f (r k)) atTop atTop :=
      hf_tendsto.comp hr_tendsto
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hfr_tendsto.eventually_ge_atTop 1)
    rw [← summable_nat_add_iff k₀] at hsum ⊢
    refine Summable.of_nonneg_of_le (fun m ↦ by
      have := hf_pos (r (m + k₀))
      positivity) (fun m ↦ ?_) hsum
    have hfr_ge : 1 ≤ f (r (m + k₀)) := hk₀ (m + k₀) (Nat.le_add_left k₀ m)
    have hr_pos : (0 : ℝ) < (r (m + k₀) : ℝ) + 1 := by positivity
    have hden_le : (r (m + k₀) : ℝ) + 1 ≤ ((r (m + k₀) : ℝ) + 1) * f (r (m + k₀)) :=
      le_mul_of_one_le_right hr_pos.le hfr_ge
    exact one_div_le_one_div_of_le hr_pos hden_le
  · rintro ⟨L, r, hL, hr, hfull, hns⟩
    let u : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((r k : ℝ) + 1)
    have hu : ∀ k : ℕ, 0 ≤ u k := fun _ ↦ by positivity
    let idx : ℕ → ℕ := blockEndpoint hu hns
    have hidx_mono : StrictMono idx := blockEndpoint_strictMono hu hns
    let f : ℕ → ℝ := growthGaugeOfBlocks r idx
    refine ⟨L, r, f, hL, hr, hfull, growthGaugeOfBlocks_pos r idx,
      tendsto_growthGaugeOfBlocks (hr.strictMono hL) hidx_mono, fun hsum ↦ ?_⟩
    let v : ℕ → ℝ := fun k ↦ (1 : ℝ) / (((r k : ℝ) + 1) * f (r k))
    have hv_nonneg : ∀ k : ℕ, 0 ≤ v k := by
      intro k
      have hfk_pos : 0 < f (r k) := growthGaugeOfBlocks_pos r idx (r k)
      simp only [v]
      positivity
    have hblock : ∀ l : ℕ, (1 : ℝ) ≤ ∑ k ∈ Finset.Ico (idx l) (idx (l + 1)), v k := by
      intro l
      have hstep := blockEndpoint_step hu hns l
      have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have heq :
          ∑ k ∈ Finset.Ico (idx l) (idx (l + 1)), v k =
            (∑ k ∈ Finset.Ico (idx l) (idx (l + 1)), u k) / ((l : ℝ) + 1) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hfk : f (r k) = (l : ℝ) + 1 :=
          growthGaugeOfBlocks_eval (hr.strictMono hL) hidx_mono hk.1 hk.2
        simp only [v, u, hfk, div_eq_mul_inv, mul_inv]
        ring
      rw [heq, le_div_iff₀ hl_pos, one_mul]
      exact hstep.2
    obtain ⟨M, hM⟩ := exists_nat_gt (∑' k : ℕ, v k)
    have hdecomp : ∀ n : ℕ,
        ∑ k ∈ Finset.range (idx n), v k =
          ∑ l ∈ Finset.range n, ∑ k ∈ Finset.Ico (idx l) (idx (l + 1)), v k := by
      intro n
      induction n with
      | zero => simp [idx, blockEndpoint_zero]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih,
          ← Finset.sum_range_add_sum_Ico _ (hidx_mono.monotone (Nat.le_succ m))]
    have hsum_range : (M : ℝ) ≤ ∑ k ∈ Finset.range (idx M), v k := by
      rw [hdecomp M]
      have hge : ∑ _l ∈ Finset.range M, (1 : ℝ) ≤
          ∑ l ∈ Finset.range M, ∑ k ∈ Finset.Ico (idx l) (idx (l + 1)), v k :=
        Finset.sum_le_sum fun l _ ↦ hblock l
      simpa using hge
    have hle_tsum : ∑ k ∈ Finset.range (idx M), v k ≤ ∑' k : ℕ, v k :=
      hsum.sum_le_tsum (Finset.range (idx M)) (fun _ _ ↦ hv_nonneg _)
    linarith

/-- Greedy characterization of quasi-normal sequences: `x` is quasi-normal if and only if
there exists `L > 0` such that the greedy $L$-partition of `x` exists and has divergent
reciprocal sum. -/
theorem isQuasiNormal_iff_greedy {N : ℕ} {x : SeqSpace N} :
    IsQuasiNormal x ↔
      ∃ L : ℕ, 0 < L ∧ HasGreedyPartition L x ∧
        ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((greedyPart L x k : ℝ) + 1)) := by
  rw [isQuasiNormal_iff_not_summable]
  constructor
  · rintro ⟨L, r, hL, hr, hfull, hns⟩
    exact ⟨L, hL, hasGreedyPartition_of_isAdmissiblePartition hL hr hfull,
      not_summable_one_div_greedyPart hL hr hfull hns⟩
  · rintro ⟨L, hL, hgreedy, hns⟩
    exact ⟨L, greedyPart L x, hL, greedyPart_isAdmissiblePartition hgreedy,
      fun k ↦ greedyPart_hasFullBlockAt (hgreedy k), hns⟩

/-- Greedy characterization restricted to `N ≤ L` when `1 ≤ N`. -/
theorem isQuasiNormal_iff_greedy_ge {N : ℕ} (hN : 1 ≤ N) {x : SeqSpace N} :
    IsQuasiNormal x ↔
      ∃ L : ℕ, N ≤ L ∧ HasGreedyPartition L x ∧
        ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((greedyPart L x k : ℝ) + 1)) := by
  rw [isQuasiNormal_iff_greedy]
  constructor
  · rintro ⟨L, _, hgreedy, hns⟩
    exact ⟨L, hasFullBlockAt_card_le (greedyPart_hasFullBlockAt (hgreedy 0)), hgreedy, hns⟩
  · rintro ⟨L, hL, hgreedy, hns⟩
    exact ⟨L, lt_of_lt_of_le hN hL, hgreedy, hns⟩

/-- Every quasi-periodic sequence is quasi-normal. -/
theorem IsQuasiPeriodic.isQuasiNormal {N : ℕ} {x : SeqSpace N}
    (hx : IsQuasiPeriodic x) : IsQuasiNormal x := by
  rw [isQuasiNormal_iff_not_summable]
  set m : ℕ := quasiPeriod x
  have hm0 : 0 < m := quasiPeriod_pos hx
  refine ⟨m, fun k : ℕ ↦ k * m, hm0, fun k ↦ ?_, fun k ↦ quasiPeriod_spec hx (k * m),
    fun hsum ↦ ?_⟩
  · dsimp only
    have : (k + 1) * m = k * m + m := Nat.succ_mul k m
    omega
  · have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
      have hscaled : Summable (fun k : ℕ ↦ (m : ℝ) * ((1 : ℝ) / ((k * m : ℕ) + 1))) :=
        hsum.mul_left (m : ℝ)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hscaled
      have hpos1 : (0 : ℝ) < ((k * m : ℕ) : ℝ) + 1 := by positivity
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos1, one_mul]
      push_cast
      nlinarith
    have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine hharm.congr fun k ↦ ?_
      push_cast
      ring
    exact Real.not_summable_one_div_natCast hnat

/-! ### Optimality of the Greedy $L$-Partition for Weight Families -/

/-- Optimality of the greedy $L$-partition for any weight family `f`: if the $f$-weighted
reciprocal sum for the greedy $L$-partition converges, then it also converges for any admissible
$L$-partition `r'` of full blocks and is at most the greedy sum. -/
theorem tsum_weighted_greedyPart_ge {N L : ℕ} {f : ℕ → (ℕ → ℕ) → ℕ → ℝ}
    (hf : IsWeightFamily N f) (hNL : N ≤ L) {x : SeqSpace N} {r' : ℕ → ℕ}
    (hL : 0 < L) (hr' : IsAdmissiblePartition L r')
    (hfull : ∀ k : ℕ, HasFullBlockAt L x (r' k))
    (hsum : Summable (fun k : ℕ ↦
      (1 : ℝ) / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k)))) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (((r' k : ℝ) + 1) * f L r' (r' k))) ∧
      (∑' k : ℕ, (1 : ℝ) / (((r' k : ℝ) + 1) * f L r' (r' k))) ≤
        (∑' k : ℕ,
          (1 : ℝ) / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k))) := by
  have hgreedy : HasGreedyPartition L x := hasGreedyPartition_of_isAdmissiblePartition hL hr' hfull
  have hadm_g : IsAdmissiblePartition L (greedyPart L x) := greedyPart_isAdmissiblePartition hgreedy
  obtain ⟨hf_pos, _, hf_mono⟩ := hf L hNL
  have hle : ∀ k : ℕ,
      (1 : ℝ) / (((r' k : ℝ) + 1) * f L r' (r' k)) ≤
        1 / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k)) := by
    intro k
    have hk_le : greedyPart L x k ≤ r' k := greedyPart_le_of_isAdmissiblePartition hL hr' hfull k
    have hfk_pos : 0 < f L (greedyPart L x) (greedyPart L x k) := hf_pos _ hadm_g _
    have hfk_le : f L (greedyPart L x) (greedyPart L x k) ≤ f L r' (r' k) :=
      hf_mono _ _ hadm_g hr' k hk_le
    have hg_pos : (0 : ℝ) < (greedyPart L x k : ℝ) + 1 := by positivity
    have hr'_ge : (greedyPart L x k : ℝ) + 1 ≤ (r' k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hk_le 1
    have hprod_pos :
        (0 : ℝ) < ((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k) :=
      mul_pos hg_pos hfk_pos
    have hprod_le :
        ((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k) ≤
          ((r' k : ℝ) + 1) * f L r' (r' k) :=
      mul_le_mul hr'_ge hfk_le hfk_pos.le (hg_pos.le.trans hr'_ge)
    exact one_div_le_one_div_of_le hprod_pos hprod_le
  have hsum' : Summable (fun k : ℕ ↦ (1 : ℝ) / (((r' k : ℝ) + 1) * f L r' (r' k))) :=
    Summable.of_nonneg_of_le (fun k ↦ by
      have : 0 < f L r' (r' k) := hf_pos r' hr' (r' k)
      positivity) hle hsum
  exact ⟨hsum', hsum'.tsum_le_tsum hle hsum⟩

/-- Strict optimality of the greedy $L$-partition for any weight family `f` when `greedyPart L x`
and `r'` are distinct and the greedy weighted sum converges. -/
theorem tsum_weighted_greedyPart_gt_of_ne {N L : ℕ} {f : ℕ → (ℕ → ℕ) → ℕ → ℝ}
    (hf : IsWeightFamily N f) (hNL : N ≤ L) {x : SeqSpace N} {r' : ℕ → ℕ}
    (hL : 0 < L) (hr' : IsAdmissiblePartition L r')
    (hfull : ∀ k : ℕ, HasFullBlockAt L x (r' k))
    (hne : greedyPart L x ≠ r')
    (hsum : Summable (fun k : ℕ ↦
      (1 : ℝ) / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k)))) :
    (∑' k : ℕ, (1 : ℝ) / (((r' k : ℝ) + 1) * f L r' (r' k))) <
      (∑' k : ℕ,
        (1 : ℝ) / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k))) := by
  have hgreedy : HasGreedyPartition L x := hasGreedyPartition_of_isAdmissiblePartition hL hr' hfull
  have hadm_g : IsAdmissiblePartition L (greedyPart L x) := greedyPart_isAdmissiblePartition hgreedy
  obtain ⟨hf_pos, _, hf_mono⟩ := hf L hNL
  have hsum' := (tsum_weighted_greedyPart_ge hf hNL hL hr' hfull hsum).1
  have hle : ∀ k : ℕ,
      (1 : ℝ) / (((r' k : ℝ) + 1) * f L r' (r' k)) ≤
        1 / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k)) := by
    intro k
    have hk_le : greedyPart L x k ≤ r' k := greedyPart_le_of_isAdmissiblePartition hL hr' hfull k
    have hfk_pos : 0 < f L (greedyPart L x) (greedyPart L x k) := hf_pos _ hadm_g _
    have hfk_le : f L (greedyPart L x) (greedyPart L x k) ≤ f L r' (r' k) :=
      hf_mono _ _ hadm_g hr' k hk_le
    have hg_pos : (0 : ℝ) < (greedyPart L x k : ℝ) + 1 := by positivity
    have hr'_ge : (greedyPart L x k : ℝ) + 1 ≤ (r' k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hk_le 1
    exact one_div_le_one_div_of_le (mul_pos hg_pos hfk_pos)
      (mul_le_mul hr'_ge hfk_le hfk_pos.le (hg_pos.le.trans hr'_ge))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, greedyPart L x k₀ ≠ r' k₀ := by
    by_contra! hall
    exact hne (funext hall)
  have hlt_k₀ : greedyPart L x k₀ < r' k₀ :=
    lt_of_le_of_ne (greedyPart_le_of_isAdmissiblePartition hL hr' hfull k₀) hk₀
  have hfk₀_pos : 0 < f L (greedyPart L x) (greedyPart L x k₀) := hf_pos _ hadm_g _
  have hfk₀_le : f L (greedyPart L x) (greedyPart L x k₀) ≤ f L r' (r' k₀) :=
    hf_mono _ _ hadm_g hr' k₀ hlt_k₀.le
  have hg₀_pos : (0 : ℝ) < (greedyPart L x k₀ : ℝ) + 1 := by positivity
  have hr'₀_gt : (greedyPart L x k₀ : ℝ) + 1 < (r' k₀ : ℝ) + 1 := by
    exact_mod_cast Nat.add_lt_add_right hlt_k₀ 1
  have hstrict :
      (1 : ℝ) / (((r' k₀ : ℝ) + 1) * f L r' (r' k₀)) <
        1 / (((greedyPart L x k₀ : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k₀)) :=
    one_div_lt_one_div_of_lt (mul_pos hg₀_pos hfk₀_pos)
      ((mul_lt_mul_of_pos_right hr'₀_gt hfk₀_pos).trans_le
        (mul_le_mul_of_nonneg_left hfk₀_le (hg₀_pos.trans hr'₀_gt).le))
  exact hsum'.tsum_lt_tsum hle hstrict hsum

/-- Greedy characterization of `HasWeightedDiv f L x` for `N ≤ L` and a weight family `f`. -/
theorem hasWeightedDiv_iff_greedy {N L : ℕ} {f : ℕ → (ℕ → ℕ) → ℕ → ℝ}
    (hf : IsWeightFamily N f) (hNL : N ≤ L) (hN : 1 ≤ N) {x : SeqSpace N} :
    HasWeightedDiv f L x ↔
      HasGreedyPartition L x ∧
        ¬ Summable (fun k : ℕ ↦
          (1 : ℝ) / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k))) := by
  have hL : 0 < L := lt_of_lt_of_le hN hNL
  constructor
  · rintro ⟨r', _, hr', hfull, hns⟩
    exact ⟨hasGreedyPartition_of_isAdmissiblePartition hL hr' hfull,
      fun hsum ↦ hns (tsum_weighted_greedyPart_ge hf hNL hL hr' hfull hsum).1⟩
  · rintro ⟨hgreedy, hns⟩
    exact ⟨greedyPart L x, hL, greedyPart_isAdmissiblePartition hgreedy,
      fun k ↦ greedyPart_hasFullBlockAt (hgreedy k), hns⟩

/-! ### Complement Decompositions of $\mathcal{N}$ and $\mathcal{N}_f$ -/

/-- Exact decomposition of `(quasiNormalSet N)ᶜ` into the sets $\mathcal{A}_{L, M}$ and
$\mathcal{B}_{L, k}$ for $L \ge N$. -/
theorem compl_quasiNormalSet_eq {N : ℕ} (hN : 1 ≤ N) :
    (quasiNormalSet N)ᶜ =
      ⋂ (L : ℕ) (_ : N ≤ L),
        ((⋃ M : ℕ, smallSumSet N L M) ∪ (⋃ k : ℕ, shortGreedySet N L k)) := by
  ext x
  simp only [mem_compl_iff, mem_quasiNormalSet_iff, isQuasiNormal_iff_greedy_ge hN, not_exists,
    not_and, mem_iInter, mem_union, mem_iUnion, mem_smallSumSet_iff, mem_shortGreedySet_iff]
  constructor
  · intro hx L hNL
    by_cases hgreedy : HasGreedyPartition L x
    · left
      have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((greedyPart L x k : ℝ) + 1)) := by
        by_contra hns
        exact hx L hNL hgreedy hns
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le hN hNL)
      obtain ⟨M, hM⟩ :=
        exists_nat_gt (Real.exp ((L : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((greedyPart L x k : ℝ) + 1))))
      have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (Real.exp_pos _) hM
      refine ⟨M, hgreedy, hsum, ?_⟩
      have hlog : (L : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((greedyPart L x k : ℝ) + 1)) < Real.log M :=
        (Real.lt_log_iff_exp_lt hM_pos).mpr hM
      rw [one_div_mul_eq_div, lt_div_iff₀' hL_pos]
      exact hlog
    · right
      exact not_hasGreedyPartition_iff_exists_atMost.mp hgreedy
  · intro hx L hNL hgreedy hns
    rcases hx L hNL with ⟨_, _, hsum, _⟩ | ⟨k, hk⟩
    · exact hns hsum
    · exact Option.isSome_iff_ne_none.mp (hgreedy k) hk

/-- Containment of `(quasiNormalSet N)ᶜ` in the union at level `L = N`. -/
theorem compl_quasiNormalSet_subset_top {N : ℕ} (hN : 1 ≤ N) :
    (quasiNormalSet N)ᶜ ⊆
      (⋃ M : ℕ, smallSumSet N N M) ∪ (⋃ k : ℕ, shortGreedySet N N k) := by
  intro x hx
  rw [compl_quasiNormalSet_eq hN] at hx
  simp only [mem_iInter] at hx
  exact hx N le_rfl

/-- Exact decomposition of `(weightedQuasiNormalSet N f)ᶜ` into the sets $\mathcal{A}_{L, M, f}$
and $\mathcal{B}_{L, k}$ for $L \ge N$. -/
theorem compl_weightedQuasiNormalSet_eq {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} (hf : IsWeightFamily N f) :
    (weightedQuasiNormalSet N f)ᶜ =
      ⋂ (L : ℕ) (_ : N ≤ L),
        ((⋃ M : ℕ, weightedSmallSumSet N f L M) ∪ (⋃ k : ℕ, shortGreedySet N L k)) := by
  ext x
  simp only [mem_compl_iff, mem_weightedQuasiNormalSet_iff, not_exists, not_and, mem_iInter,
    mem_union, mem_iUnion, mem_weightedSmallSumSet_iff, mem_shortGreedySet_iff]
  constructor
  · intro hx L hNL
    by_cases hgreedy : HasGreedyPartition L x
    · left
      have hsum :
          Summable (fun k : ℕ ↦
            (1 : ℝ) /
              (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k))) := by
        by_contra hns
        exact hx L hNL ((hasWeightedDiv_iff_greedy hf hNL hN).mpr ⟨hgreedy, hns⟩)
      obtain ⟨M, hM⟩ :=
        exists_nat_gt (∑' k : ℕ,
          (1 : ℝ) / (((greedyPart L x k : ℝ) + 1) * f L (greedyPart L x) (greedyPart L x k)))
      exact ⟨M, hgreedy, hsum, hM⟩
    · right
      exact not_hasGreedyPartition_iff_exists_atMost.mp hgreedy
  · intro hx L hNL hdiv
    obtain ⟨hgreedy, hns⟩ := (hasWeightedDiv_iff_greedy hf hNL hN).mp hdiv
    rcases hx L hNL with ⟨_, _, hsum, _⟩ | ⟨k, hk⟩
    · exact hns hsum
    · exact Option.isSome_iff_ne_none.mp (hgreedy k) hk

/-- Containment of `(weightedQuasiNormalSet N f)ᶜ` in the union at level `L = N`. -/
theorem compl_weightedQuasiNormalSet_subset_top {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} (hf : IsWeightFamily N f) :
    (weightedQuasiNormalSet N f)ᶜ ⊆
      (⋃ M : ℕ, weightedSmallSumSet N f N M) ∪ (⋃ k : ℕ, shortGreedySet N N k) := by
  intro x hx
  rw [compl_weightedQuasiNormalSet_eq hN hf] at hx
  simp only [mem_iInter] at hx
  exact hx N le_rfl

/-! ### Prefix-Preserving Buffer-and-Cycle Sequence and Porosity of $\mathcal{B}_{N, k}$ -/

/-- The sequence agreeing with `x` on indices `< j`, followed by `N` copies of symbol `0`,
and then repeating the full block `0, 1, ..., N - 1` periodically. -/
def fillWithZeroAndCycle {N : ℕ} (hN : 0 < N) (x : SeqSpace N) (j : ℕ) : SeqSpace N :=
  fun i ↦
    if i < j then x i
    else if i < j + N then ⟨0, hN⟩
    else ⟨(i - (j + N)) % N, Nat.mod_lt _ hN⟩

/-- On indices `< j`, `fillWithZeroAndCycle` agrees with `x`. -/
theorem fillWithZeroAndCycle_of_lt {N : ℕ} (hN : 0 < N) (x : SeqSpace N) (j i : ℕ) (hi : i < j) :
    fillWithZeroAndCycle hN x j i = x i := by
  simp [fillWithZeroAndCycle, hi]

/-- On the buffer `[j, j + N)`, `fillWithZeroAndCycle` takes the constant value `0`. -/
theorem fillWithZeroAndCycle_of_buffer {N : ℕ} (hN : 0 < N) (x : SeqSpace N) (j i : ℕ)
    (hij : j ≤ i) (hi : i < j + N) :
    fillWithZeroAndCycle hN x j i = ⟨0, hN⟩ := by
  have hnot : ¬ i < j := not_lt.mpr hij
  simp [fillWithZeroAndCycle, hnot, hi]

/-- On the `t`-th cyclic block `[j + N + t * N, j + N + (t + 1) * N)`,
`fillWithZeroAndCycle` enumerates `0, 1, ..., N - 1`. -/
theorem fillWithZeroAndCycle_of_cycle {N : ℕ} (hN : 0 < N) (x : SeqSpace N) (j t s : ℕ)
    (hs : s < N) :
    fillWithZeroAndCycle hN x j (j + N + t * N + s) = ⟨s, hs⟩ := by
  have h1 : ¬ (j + N + t * N + s < j) := by omega
  have h2 : ¬ (j + N + t * N + s < j + N) := by omega
  simp only [fillWithZeroAndCycle, h1, h2, ↓reduceIte, Fin.mk.injEq]
  have hsub : j + N + t * N + s - (j + N) = t * N + s := by omega
  rw [hsub, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]

/-- Distance bound `dist (fillWithZeroAndCycle hN x j) x ≤ (1 / 2) ^ j`. -/
theorem dist_fillWithZeroAndCycle_le {N : ℕ} (hN : 0 < N) (x : SeqSpace N) (j : ℕ) :
    dist (fillWithZeroAndCycle hN x j) x ≤ (1 / 2 : ℝ) ^ j := by
  refine PiNat.mem_cylinder_iff_dist_le.mp ?_
  rw [PiNat.mem_cylinder_iff]
  intro i hi
  exact fillWithZeroAndCycle_of_lt hN x j i hi

/-- When `2 ≤ N`, any sequence `z` agreeing with `fillWithZeroAndCycle hN x j` on indices
`< j + 2 * N - 1` cannot have a full block of length `N` starting in `[j, j + N)`. -/
theorem not_hasFullBlockAt_buffer_of_prefix_eq {N : ℕ} (hN : 2 ≤ N) {x z : SeqSpace N}
    {j r : ℕ} (hz : ∀ i < j + 2 * N - 1, z i = fillWithZeroAndCycle (by omega) x j i)
    (hr1 : j ≤ r) (hr2 : r < j + N) :
    ¬ HasFullBlockAt N z r := by
  intro hfull
  obtain ⟨s, hs, hval⟩ := hfull ⟨N - 1, by omega⟩
  have hrs_lt : r + s < j + 2 * N - 1 := by omega
  rw [hz (r + s) hrs_lt] at hval
  by_cases hbuf : r + s < j + N
  · rw [fillWithZeroAndCycle_of_buffer (by omega) x j (r + s) (by omega) hbuf] at hval
    have : (0 : ℕ) = N - 1 := congrArg Fin.val hval
    omega
  · have h1 : ¬ (r + s < j) := by omega
    simp only [fillWithZeroAndCycle, h1, hbuf, ↓reduceIte, Fin.mk.injEq] at hval
    have hsub_lt : r + s - (j + N) < N := by omega
    rw [Nat.mod_eq_of_lt hsub_lt] at hval
    omega

/-- When `z` agrees with `fillWithZeroAndCycle hN x j` on indices `< j + N + (t + 1) * N`,
`z` has a full block of length `N` starting at `j + N + t * N`. -/
theorem hasFullBlockAt_cycle_of_prefix_eq {N : ℕ} (hN : 0 < N) {x z : SeqSpace N}
    {j t : ℕ} (hz : ∀ i < j + N + (t + 1) * N, z i = fillWithZeroAndCycle hN x j i) :
    HasFullBlockAt N z (j + N + t * N) := by
  intro a
  refine ⟨a.val, a.isLt, ?_⟩
  have hlt : j + N + t * N + a.val < j + N + (t + 1) * N := by
    have : (t + 1) * N = t * N + N := Nat.succ_mul t N
    omega
  rw [hz _ hlt, fillWithZeroAndCycle_of_cycle hN x j t a.val a.isLt]

/-- Forced greedy block alignment on the cyclic tail: if `2 ≤ N`, `1 ≤ K`, and `z` agrees with
`fillWithZeroAndCycle hN x j` on all indices `< j + N + K * N`, then there exists an offset
`k₀ : ℕ` such that for every `t < K`, the `(k₀ + t)`-th greedy `N`-block of `z` exists and
starts at `j + N + t * N`. -/
theorem exists_greedyPart_offset_eq_cycle {N : ℕ} (hN : 2 ≤ N) {x z : SeqSpace N}
    {j K : ℕ} (hK : 1 ≤ K)
    (hz : ∀ i < j + N + K * N, z i = fillWithZeroAndCycle (by omega) x j i) :
    ∃ k₀ : ℕ, ∀ t < K,
      (greedyIndex N z (k₀ + t)).isSome ∧ greedyPart N z (k₀ + t) = j + N + t * N := by
  have hNpos : 0 < N := by omega
  have hprefix_buf : ∀ i < j + 2 * N - 1, z i = fillWithZeroAndCycle hNpos x j i := by
    intro i hi
    apply hz i
    have : 1 * N ≤ K * N := Nat.mul_le_mul_right N hK
    omega
  have hfull0 : HasFullBlockAt N z (j + N) := by
    have h0 := hasFullBlockAt_cycle_of_prefix_eq hNpos (t := 0) (fun i hi ↦ hz i (by
      have : 1 * N ≤ K * N := Nat.mul_le_mul_right N hK
      omega))
    simpa using h0
  let P : ℕ → Prop := fun k ↦ (greedyIndex N z k).isSome ∧ j ≤ greedyPart N z k
  have hexP : ∃ k : ℕ, P k := by
    by_cases hall : HasGreedyPartition N z
    · refine ⟨j, hall j, ?_⟩
      have hlin := (greedyPart_isAdmissiblePartition hall).le_add_mul j
      have : j * 1 ≤ j * N := Nat.mul_le_mul_left j (by omega)
      omega
    · obtain ⟨kmax, hkmax⟩ := not_hasGreedyPartition_iff_exists_atMost.mp hall
      by_contra! hno
      have h_all_lt : ∀ k : ℕ, (greedyIndex N z k).isSome ∧ greedyPart N z k < j := by
        intro k
        induction k with
        | zero =>
          have h0 : (greedyIndex N z 0).isSome :=
            greedyIndex_zero_isSome_iff.mpr ⟨hNpos, ⟨j + N, hfull0⟩⟩
          exact ⟨h0, not_le.mp fun hge ↦ hno 0 ⟨h0, hge⟩⟩
        | succ k ih =>
          have hstep : greedyPart N z k + N ≤ j + N := Nat.add_le_add_right ih.2.le N
          have hsucc : (greedyIndex N z (k + 1)).isSome :=
            greedyIndex_succ_isSome_iff.mpr ⟨ih.1, ⟨j + N, hstep, hfull0⟩⟩
          exact ⟨hsucc, not_le.mp fun hge ↦ hno (k + 1) ⟨hsucc, hge⟩⟩
      have hkmax_some := (h_all_lt kmax).1
      rw [greedyPartitionAtMost_iff_isNone.mp hkmax] at hkmax_some
      simp at hkmax_some
  classical
  let k₀ : ℕ := Nat.find hexP
  have hk₀_spec : P k₀ := Nat.find_spec hexP
  have hk₀_eq : greedyPart N z k₀ = j + N := by
    have hnot_buf : ¬ (greedyPart N z k₀ < j + N) := fun hlt ↦
      not_hasFullBlockAt_buffer_of_prefix_eq hN hprefix_buf hk₀_spec.2 hlt
        (greedyPart_hasFullBlockAt hk₀_spec.1)
    have hge : j + N ≤ greedyPart N z k₀ := not_lt.mp hnot_buf
    have hle : greedyPart N z k₀ ≤ j + N := by
      cases hk₀ : k₀ with
      | zero => exact greedyPart_zero_min hNpos hfull0
      | succ m =>
        have hm_lt_k₀ : m < k₀ := by omega
        have hm_not : ¬ P m := Nat.find_min hexP hm_lt_k₀
        have hm_some : (greedyIndex N z m).isSome :=
          greedyIndex_isSome_mono (by omega) hk₀_spec.1
        have hm_lt_j : greedyPart N z m < j := by
          by_contra! hge_j
          exact hm_not ⟨hm_some, hge_j⟩
        exact greedyPart_succ_min hm_some (by omega) hfull0
    exact le_antisymm hle hge
  refine ⟨k₀, fun t ht ↦ ?_⟩
  induction t with
  | zero =>
    simpa [k₀] using And.intro hk₀_spec.1 hk₀_eq
  | succ t ih =>
    obtain ⟨ht_some, ht_eq⟩ := ih (by omega)
    have hfull_succ : HasFullBlockAt N z (j + N + (t + 1) * N) := by
      refine hasFullBlockAt_cycle_of_prefix_eq hNpos fun i hi ↦ hz i ?_
      have : (t + 1 + 1) * N ≤ K * N := Nat.mul_le_mul_right N (by omega)
      omega
    have hstep : greedyPart N z (k₀ + t) + N ≤ j + N + (t + 1) * N := by
      rw [ht_eq]
      have : (t + 1) * N = t * N + N := Nat.succ_mul t N
      omega
    have hsucc_some : (greedyIndex N z (k₀ + (t + 1))).isSome := by
      rw [← Nat.add_assoc]
      exact greedyIndex_succ_isSome_iff.mpr ⟨ht_some, ⟨j + N + (t + 1) * N, hstep, hfull_succ⟩⟩
    have hle : greedyPart N z (k₀ + (t + 1)) ≤ j + N + (t + 1) * N := by
      rw [← Nat.add_assoc]
      exact greedyPart_succ_min ht_some hstep hfull_succ
    have hge : j + N + (t + 1) * N ≤ greedyPart N z (k₀ + (t + 1)) := by
      have hstep' : greedyPart N z (k₀ + t) + N ≤ greedyPart N z (k₀ + (t + 1)) := by
        rw [← Nat.add_assoc]
        exact greedyPart_step hsucc_some
      rw [ht_eq] at hstep'
      have : (t + 1) * N = t * N + N := Nat.succ_mul t N
      omega
    exact ⟨hsucc_some, le_antisymm hle hge⟩

/-- For `2 ≤ N` and every `k : ℕ`, the short-greedy set $\mathcal{B}_{N, k}$ is lower porous in
`SeqSpace N`. -/
theorem isLowerPorous_shortGreedySet {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    Metric.IsLowerPorous (shortGreedySet N N k) := by
  intro x hx
  have hNpos : 0 < N := by omega
  let α : ℝ := (1 / 2 : ℝ) ^ (N + (k + 1) * N + 1)
  have hα : 0 < α := by positivity
  refine ⟨1, zero_lt_one, α, hα, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  have hlog_neg : Real.logb 2 ε < 0 := Real.logb_neg (by norm_num) hε0 hε1
  have hneg_pos : 0 < -Real.logb 2 ε := by linarith
  let j : ℕ := Nat.floor (-Real.logb 2 ε) + 1
  have hj_gt : -Real.logb 2 ε < (j : ℝ) := by
    push_cast [j]
    exact Nat.lt_floor_add_one _
  have hj_le : (j : ℝ) ≤ -Real.logb 2 ε + 1 := by
    push_cast [j]
    linarith [Nat.floor_le hneg_pos.le]
  have hpow_lt_ε : (1 / 2 : ℝ) ^ j < ε := by
    have h1 : (2 : ℝ) ^ (-(j : ℝ)) < (2 : ℝ) ^ (Real.logb 2 ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_logb (by norm_num) (by norm_num) hε0,
      Real.rpow_neg (by norm_num), Real.rpow_natCast] at h1
    simpa only [one_div, inv_pow] using h1
  have hε_le_pow : ε ≤ (1 / 2 : ℝ) ^ (j - 1) := by
    have h1 : (2 : ℝ) ^ (Real.logb 2 ε) ≤ (2 : ℝ) ^ (-((j : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_logb (by norm_num) (by norm_num) hε0] at h1
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simp [j]
    rw [← hcast, Real.rpow_neg (by norm_num), Real.rpow_natCast] at h1
    simpa only [one_div, inv_pow] using h1
  let y : SeqSpace N := fillWithZeroAndCycle hNpos x j
  have hball_sub :
      Metric.ball y (α * ε) ⊆ Metric.ball y ((1 / 2 : ℝ) ^ (j + N + (k + 1) * N)) := by
    refine Metric.ball_subset_ball ?_
    have hmul_le : α * ε ≤ (1 / 2 : ℝ) ^ (N + (k + 1) * N + 1) * (1 / 2 : ℝ) ^ (j - 1) :=
      mul_le_mul_of_nonneg_left hε_le_pow hα.le
    rw [← pow_add] at hmul_le
    have hexp : N + (k + 1) * N + 1 + (j - 1) = j + N + (k + 1) * N := by omega
    rwa [hexp] at hmul_le
  have hy_not_mem : y ∈ (shortGreedySet N N k)ᶜ := by
    rw [mem_compl_iff, mem_shortGreedySet_iff, greedyPartitionAtMost_iff_isNone]
    obtain ⟨k₀, hk₀⟩ := exists_greedyPart_offset_eq_cycle hN (K := k + 1) (by omega)
      (fun _ _ ↦ rfl)
    have hk_some : (greedyIndex N y (k₀ + k)).isSome := (hk₀ k (Nat.lt_succ_self k)).1
    have hk_some' : (greedyIndex N y k).isSome :=
      greedyIndex_isSome_mono (Nat.le_add_left k k₀) hk_some
    exact Option.isSome_iff_ne_none.mp hk_some'
  have hdist_xy : dist x y < ε := by
    rw [dist_comm]
    exact (dist_fillWithZeroAndCycle_le hNpos x j).trans_lt hpow_lt_ε
  refine ⟨y, hy_not_mem, hdist_xy, Set.disjoint_left.mpr fun z hz hzB ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball y ((1 / 2 : ℝ) ^ (j + N + (k + 1) * N)) := hball_sub hz
  have hz_eq : ∀ i ≤ j + N + (k + 1) * N, z i = y i :=
    mem_ball_piNat_iff.mp hz_ball
  obtain ⟨k₀, hk₀⟩ := exists_greedyPart_offset_eq_cycle hN (K := k + 1) (by omega)
    (fun i hi ↦ hz_eq i hi.le)
  have hk_some : (greedyIndex N z (k₀ + k)).isSome := (hk₀ k (Nat.lt_succ_self k)).1
  have hk_some' : (greedyIndex N z k).isSome :=
    greedyIndex_isSome_mono (Nat.le_add_left k k₀) hk_some
  rw [mem_shortGreedySet_iff, greedyPartitionAtMost_iff_isNone] at hzB
  exact Option.isSome_iff_ne_none.mp hk_some' hzB

end Papers.arxiv_2311_04663

