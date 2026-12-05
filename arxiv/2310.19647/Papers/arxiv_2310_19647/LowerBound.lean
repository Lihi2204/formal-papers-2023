module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng, Aviad Rubinstein, "Fast swap
   regret minimization and applications to approximate correlated equilibria", arXiv:2310.19647,
   https://arxiv.org/abs/2310.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19647.HardSequence
public import Papers.arxiv_2310_19647.ExtensiveFormGames

import CslibFrontier.MachineLearning.OnlineLearning.LowerBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Swap-Regret Lower Bound Against Oblivious Adversaries (`arXiv:2310.19647`, §5)

This module proves **Theorem 2 (`thm:lower-oblivious`)** of Binghui Peng and Aviad Rubinstein,
*Fast swap regret minimization and applications to approximate correlated equilibria*
(`arXiv:2310.19647`), together with unconditional non-degenerate joint non-vacuity witnesses for
the paper's headline structures and theorems.

## Main results

* `Papers.arxiv_2310_19647.exists_oblivious_swapRegret_lower_bound`: **Theorem 2
  (`thm:lower-oblivious`)** — for every `δ ∈ (0, 1 / 8)`, there exists `c > 0` such that for all
  `n ≥ 2` and `T ≥ 2`, there exists an explicit finite oblivious `[0, 1]`-reward distribution over
  `Fin n` and `T` days against which every causal online learning algorithm incurs expected swap
  regret at least `c * min (T / log T) (√(n^(1 - 8 * δ) * T))`.
* `Papers.arxiv_2310_19647.nondegenerate_efg_witness`,
  `Papers.arxiv_2310_19647.nondegenerate_rps_witness`,
  `Papers.arxiv_2310_19647.nondegenerate_twoCoinAlg_witness`: unconditional non-degenerate
  witnesses jointly inhabiting the hypotheses of the paper's main theorems.
-/

namespace Papers.arxiv_2310_19647

public section

open Finset Function Real
open Cslib.Probability.PMF
open Cslib.MachineLearning.OnlineLearning
open Cslib.GameTheory.Extensive
open scoped ENNReal

/-! ### Action Merging, Block Restarting, and Weighted Slice Distributions -/

section Reductions

/-- Merge `Fin n` onto `Fin n'` (`0 < n' ≤ n`) by clamping `i ↦ min i (n' - 1)`. -/
private def mergeIdx {n n' : ℕ} (hn' : 0 < n') (i : Fin n) : Fin n' :=
  ⟨min i.1 (n' - 1), by omega⟩

private theorem mergeIdx_surj {n n' : ℕ} (hn' : 0 < n') (hle : n' ≤ n) (j : Fin n') :
    mergeIdx (n := n) hn' ⟨j.1, lt_of_lt_of_le j.2 hle⟩ = j := by
  refine Fin.ext ?_
  simp only [mergeIdx]
  omega

/-- Pull back a reward sequence on `Fin n'` to `Fin n` by assigning merged actions identical
rewards (`main.tex:1231`). -/
private def expandReward {n n' : ℕ} (hn' : 0 < n') (r : ℕ → Fin n' → ℝ) : ℕ → Fin n → ℝ :=
  fun t i ↦ r t (mergeIdx hn' i)

/-- Push forward a causal online algorithm on `Fin n` to `Fin n'` by summing probability mass over
merged fibers. -/
private def mergedAlg {n n' : ℕ} (hn' : 0 < n')
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) : (ℕ → Fin n' → ℝ) → ℕ → Fin n' → ℝ :=
  fun r t j ↦ ∑ i : Fin n, if mergeIdx hn' i = j then alg (expandReward hn' r) t i else 0

private theorem mergedAlg_isCausalOnlineAlg {n n' : ℕ} (hn' : 0 < n')
    {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ} (halg : IsCausalOnlineAlg 1 alg) :
    IsCausalOnlineAlg 1 (mergedAlg hn' alg) where
  nonneg {r t} hr j := sum_nonneg fun i _ ↦ by
    split_ifs
    · exact halg.nonneg (fun s hs a ↦ hr s hs (mergeIdx hn' a)) i
    · exact le_rfl
  sum_eq_one {r t} hr := by
    simp only [mergedAlg]
    rw [sum_comm]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n', if mergeIdx hn' i = j then alg (expandReward hn' r) t i else 0) =
          alg (expandReward hn' r) t i := fun i ↦ by
      simp
    simp_rw [hinner]
    exact halg.sum_eq_one fun s hs a ↦ hr s hs (mergeIdx hn' a)
  congr {r r' t} hr heq := by
    funext j
    simp only [mergedAlg]
    have hcon := halg.congr (r := expandReward hn' r) (r' := expandReward hn' r')
      (fun s hs a ↦ hr s hs (mergeIdx hn' a)) fun s hs ↦ by
        funext a; exact congrFun (heq s hs) (mergeIdx hn' a)
    simp_rw [hcon]

/-- Merging identical-reward actions only decreases swap regret (`main.tex:1231`). -/
private theorem swapRegret_mergedAlg_le {n n' : ℕ} (hn' : 0 < n') (hle : n' ≤ n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (r : ℕ → Fin n' → ℝ) (T : ℕ) :
    @swapRegret _ _ ⟨⟨0, hn'⟩⟩ (mergedAlg hn' alg r) r T ≤
      @swapRegret _ _ ⟨⟨0, lt_of_lt_of_le hn' hle⟩⟩
        (alg (expandReward hn' r)) (expandReward hn' r) T := by
  have : Nonempty (Fin n') := ⟨⟨0, hn'⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le hn' hle⟩⟩
  rw [swapRegret_le_iff]
  intro φ
  let lift : Fin n' → Fin n := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hle⟩
  let ψ : Fin n → Fin n := fun i ↦ lift (φ (mergeIdx hn' i))
  refine le_trans ?_ (swapRegretAt_le_swapRegret (alg (expandReward hn' r))
    (expandReward hn' r) T ψ)
  refine le_of_eq ?_
  rw [swapRegretAt_eq_sum_sub, swapRegretAt_eq_sum_sub]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [mergedAlg, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have hsing : (∑ j : Fin n', (if mergeIdx hn' i = j then
      alg (expandReward hn' r) t i else 0) * (r t (φ j) - r t j)) =
      alg (expandReward hn' r) t i * (r t (φ (mergeIdx hn' i)) - r t (mergeIdx hn' i)) := by
    rw [Finset.sum_eq_single (mergeIdx hn' i)]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact False.elim (hnot (mem_univ _))
  rw [hsing]
  simp only [expandReward, ψ, lift, mergeIdx_surj hn' hle]

/-- Restarting a causal algorithm every `T > 0` days (`main.tex:1217, 1223`). -/
private def restartAlg {ι : Type*} (T : ℕ) (alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ) :
    (ℕ → ι → ℝ) → ℕ → ι → ℝ :=
  fun r t ↦
    if 0 < T then alg (fun s ↦ r ((t / T) * T + s)) (t % T)
    else alg r t

private theorem restartAlg_isCausalOnlineAlg {ι : Type*} [Fintype ι] {T : ℕ} (hT : 0 < T)
    {alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (halg : IsCausalOnlineAlg 1 alg) :
    IsCausalOnlineAlg 1 (restartAlg T alg) where
  nonneg {r t} hr i := by
    simp only [restartAlg, ite_eq_left hT]
    refine halg.nonneg (fun s hs j ↦ hr ((t / T) * T + s) ?_ j) i
    have hdm := Nat.div_add_mod t T; rw [mul_comm] at hdm; omega
  sum_eq_one {r t} hr := by
    simp only [restartAlg, ite_eq_left hT]
    refine halg.sum_eq_one (fun s hs j ↦ hr ((t / T) * T + s) ?_ j)
    have hdm := Nat.div_add_mod t T; rw [mul_comm] at hdm; omega
  congr {r r' t} hr heq := by
    simp only [restartAlg, ite_eq_left hT]
    refine halg.congr (fun s hs j ↦ hr ((t / T) * T + s) ?_ j)
      fun s hs ↦ heq ((t / T) * T + s) ?_
    · have hdm := Nat.div_add_mod t T; rw [mul_comm] at hdm; omega
    · have hdm := Nat.div_add_mod t T; rw [mul_comm] at hdm; omega

/-- Pointwise subadditivity of `restartAlg` over `B` blocks of length `T`. -/
private theorem swapRegret_restartAlg_mul_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : ℕ} (hT : 0 < T) (alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ) (r : ℕ → ι → ℝ) (B : ℕ) :
    swapRegret (restartAlg T alg r) r (B * T) ≤
      ∑ b ∈ range B,
        swapRegret (alg (fun s ↦ r (b * T + s))) (fun s ↦ r (b * T + s)) T := by
  refine (swapRegret_mul_le (restartAlg T alg r) r B T).trans (le_of_eq ?_)
  refine sum_congr rfl fun b _ ↦ swapRegret_congr (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  simp only [restartAlg, ite_eq_left hT]
  have hdiv : (b * T + t) / T = b := by
    rw [mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt ht, add_zero]
  have hmod : (b * T + t) % T = t := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  rw [hdiv, hmod]

/-- Constant-reward tail invariance: if `r t` is constant across all actions for `t ≥ T₀`, then
`swapRegret p r T = swapRegret p r T₀` for all `T ≥ T₀`. -/
private theorem swapRegret_eq_of_tail_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (p r : ℕ → ι → ℝ) {T₀ T : ℕ} (hle : T₀ ≤ T)
    (hconst : ∀ t ≥ T₀, ∀ i j : ι, r t i = r t j) :
    swapRegret p r T = swapRegret p r T₀ := by
  have hAt : ∀ φ : ι → ι, swapRegretAt p r T φ = swapRegretAt p r T₀ φ := fun φ ↦ by
    rw [swapRegretAt_eq_sum_sub, swapRegretAt_eq_sum_sub]
    have hsplit : T = T₀ + (T - T₀) := (Nat.add_sub_of_le hle).symm
    rw [hsplit, sum_range_add]
    have htail : ∑ t ∈ range (T - T₀), ∑ i : ι, p (T₀ + t) i * (r (T₀ + t) (φ i) - r (T₀ + t) i) =
        0 :=
      sum_eq_zero fun t _ ↦ sum_eq_zero fun i _ ↦ by
        rw [hconst (T₀ + t) (Nat.le_add_right T₀ t) (φ i) i, sub_self, mul_zero]
    rw [htail, add_zero]
  apply le_antisymm <;> rw [swapRegret_le_iff] <;> intro φ
  · rw [hAt φ]; exact swapRegretAt_le_swapRegret p r T₀ φ
  · rw [← hAt φ]; exact swapRegretAt_le_swapRegret p r T φ

/-- Uniform block-slicing reduction (used in Case 2, `T ∈ [n^{1-2δ}, n)`): slicing a `(B * T)`-day
oblivious distribution into `B` equal blocks of length `T` divides the expected swap-regret lower
bound by at most `B`. -/
private theorem exists_uniform_slice_lower_bound {n T B : ℕ} (hn : 0 < n) (hT : 0 < T) (hB : 0 < B)
    {Ω : Type} [Fintype Ω] (μ : PMF Ω) (R : Ω → ℕ → Fin n → ℝ)
    (hR : ∀ ω t i, R ω t i ∈ Set.Icc (0 : ℝ) 1) {LB : ℝ}
    (hLB : ∀ alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ, IsCausalOnlineAlg 1 alg →
      LB ≤ ∑ ω : Ω, (μ ω).toReal * @swapRegret _ _ ⟨⟨0, hn⟩⟩ (alg (R ω)) (R ω) (B * T)) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (μ' : PMF Ω') (R' : Ω' → ℕ → Fin n → ℝ),
      (∀ ω t i, R' ω t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ, IsCausalOnlineAlg 1 alg →
        LB / (B : ℝ) ≤
          ∑ ω : Ω', (μ' ω).toReal * @swapRegret _ _ ⟨⟨0, hn⟩⟩ (alg (R' ω)) (R' ω) T := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  let μ' : PMF (Ω × Fin B) := μ.bind fun ω ↦ (uniformOfFintype (Fin B)).map fun b ↦ (ω, b)
  let R' : Ω × Fin B → ℕ → Fin n → ℝ := fun ωb s i ↦ R ωb.1 (ωb.2.1 * T + s) i
  refine ⟨Ω × Fin B, inferInstance, μ', R', fun ωb s i ↦ hR ωb.1 (ωb.2.1 * T + s) i, ?_⟩
  intro alg halg
  have hpmf : ∀ (ω : Ω) (b : Fin B), (μ' (ω, b)).toReal = (μ ω).toReal / (B : ℝ) := fun ω b ↦ by
    dsimp only [μ']
    rw [PMF.bind_apply, tsum_eq_single ω]
    · rw [PMF.map_apply, tsum_eq_single b]
      · rw [ite_eq_left rfl, ENNReal.toReal_mul, uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Fintype.card_fin, div_eq_mul_inv]
      · intro b' hb'; rw [ite_eq_right fun h ↦ hb' (Prod.mk.inj h).2.symm]
    · intro ω' hω'
      rw [PMF.map_apply, tsum_fintype, mul_eq_zero]
      right
      exact sum_eq_zero fun b' _ ↦ ite_eq_right fun h ↦ hω' (Prod.mk.inj h).1.symm
  rw [Fintype.sum_prod_type]
  have hrew : (∑ ω : Ω, ∑ b : Fin B, (μ' (ω, b)).toReal *
        swapRegret (alg (R' (ω, b))) (R' (ω, b)) T) =
      (1 / (B : ℝ)) * ∑ ω : Ω, (μ ω).toReal *
        ∑ b ∈ range B, swapRegret (alg (fun s ↦ R ω (b * T + s))) (fun s ↦ R ω (b * T + s)) T := by
    rw [mul_sum]
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun b ↦
      swapRegret (alg (fun s ↦ R ω (b * T + s))) (fun s ↦ R ω (b * T + s)) T) B,
      mul_sum, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [hpmf ω b]; dsimp only [R']; ring
  rw [hrew, div_eq_mul_inv, mul_comm LB, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (hLB (restartAlg T alg) (restartAlg_isCausalOnlineAlg hT halg)).trans ?_
  exact sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_left (swapRegret_restartAlg_mul_le hT alg (R ω) B) ENNReal.toReal_nonneg

/-- Weighted variable-length block-slicing reduction for Algorithm 3 (`main.tex:1219–1231`):
drawing `(ω, b)` with probability proportional to `hardSeqPMF ω * 1{b < ⌈T_ALG(ω) / T⌉}` yields
a single explicit finite `[0, 1]`-oblivious distribution that cancels `E[T_ALG]` directly without
invoking Yao's minimax principle. -/
private theorem exists_hardSeq_weighted_slice_lower_bound {K L H T : ℕ} (hK : 2 ≤ K) (hL : 1 ≤ L)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) (hH : 0 < H) (hHle : (H : ℝ) ≤ 1 / (400 * Δ ^ 2))
    (hT : 0 < T) (hET_ge : (T : ℝ) ≤ (H : ℝ) * (skipFactor K) ^ L) :
    let n' := 2 * K ^ L
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : PMF Ω) (R : Ω → ℕ → Fin n' → ℝ),
      (∀ ω t i, R ω t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ alg : (ℕ → Fin n' → ℝ) → ℕ → Fin n' → ℝ, IsCausalOnlineAlg 1 alg →
        (T : ℝ) / 4 * min (1 / (96 * (K : ℝ) * ((L : ℝ) + 1)))
            (Δ / (960 * ((L : ℝ) + 1))) ≤
          ∑ ω : Ω, (μ ω).toReal *
            @swapRegret _ _ ⟨⟨0, by positivity⟩⟩ (alg (R ω)) (R ω) T := by
  intro n'
  have hn' : 0 < n' := by positivity
  have : Nonempty (Fin n') := ⟨⟨0, hn'⟩⟩
  let Bmax : ℕ := (H * K ^ L + T - 1) / T
  let bCnt : SkipConfig K L → ℕ := fun skip ↦ (hardSeqLen H skip + T - 1) / T
  have hbCnt_pos : ∀ skip : SkipConfig K L, 0 < bCnt skip := fun skip ↦ by
    have hlen_pos : 0 < hardSeqLen H skip := Nat.mul_pos hH (totalVisitedLeaves_pos hK skip)
    dsimp only [bCnt]
    exact Nat.div_pos (by omega) hT
  have hbCnt_le_Bmax : ∀ skip : SkipConfig K L, bCnt skip ≤ Bmax := fun skip ↦
    Nat.div_le_div_right (by have := hardSeqLen_le H skip; omega)
  have hlen_le_mul : ∀ skip : SkipConfig K L, hardSeqLen H skip ≤ bCnt skip * T := fun skip ↦ by
    have hlen_pos : 0 < hardSeqLen H skip := Nat.mul_pos hH (totalVisitedLeaves_pos hK skip)
    dsimp only [bCnt]
    have hdm := Nat.div_add_mod (hardSeqLen H skip + T - 1) T
    have hmod := Nat.mod_lt (hardSeqLen H skip + T - 1) hT
    rw [mul_comm] at hdm; omega
  have hbCnt_le_real : ∀ skip : SkipConfig K L,
      (bCnt skip : ℝ) ≤ (hardSeqLen H skip : ℝ) / (T : ℝ) + 1 := fun skip ↦ by
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have h1 : bCnt skip * T ≤ hardSeqLen H skip + T - 1 := by
      dsimp only [bCnt]; rw [mul_comm]; exact Nat.mul_div_le _ T
    have h2 : (bCnt skip : ℝ) * (T : ℝ) ≤ (hardSeqLen H skip : ℝ) + (T : ℝ) := by
      have : bCnt skip * T ≤ hardSeqLen H skip + T := by omega
      exact_mod_cast this
    rw [← div_self hTpos.ne', ← add_div, le_div_iff₀ hTpos]
    exact h2
  set Ω₀ := SkipConfig K L × LeafCoinConfig K L H
  set Z : ℝ := ∑ ω : Ω₀, (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (bCnt ω.1 : ℝ)
  have hPMF_sum1 : ∑ ω : Ω₀, (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal = 1 :=
    sum_toReal (hardSeqPMF K L hK Δ hΔ0 hΔ1 H)
  have hZ_ge1 : (1 : ℝ) ≤ Z := by
    calc (1 : ℝ) = ∑ ω : Ω₀, (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * 1 := by
          simp [hPMF_sum1]
      _ ≤ Z := sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast hbCnt_pos ω.1) ENNReal.toReal_nonneg
  have hZ_pos : 0 < Z := by linarith
  have hET_eq : ∑ ω : Ω₀, (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (hardSeqLen H ω.1 : ℝ) =
      (H : ℝ) * (skipFactor K) ^ L := by
    rw [Fintype.sum_prod_type]
    have hcoins1 : ∑ coins : LeafCoinConfig K L H,
        (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal = 1 :=
      sum_toReal (leafCoinsPMF K L Δ hΔ0 hΔ1 H)
    rw [← expect_hardSeqLen_eq hK H]
    refine sum_congr rfl fun skip _ ↦ ?_
    simp_rw [hardSeqPMF_toReal]
    rw [← sum_mul, ← mul_sum, hcoins1, mul_one]
  have hZ_le : Z ≤ 2 * ((H : ℝ) * (skipFactor K) ^ L) / (T : ℝ) := by
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have h1 : Z ≤ ((H : ℝ) * (skipFactor K) ^ L) / (T : ℝ) + 1 := by
      calc Z ≤ ∑ ω : Ω₀, (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
              ((hardSeqLen H ω.1 : ℝ) / (T : ℝ) + 1) :=
            sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hbCnt_le_real ω.1) ENNReal.toReal_nonneg
        _ = (∑ ω : Ω₀, (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (hardSeqLen H ω.1 : ℝ)) /
              (T : ℝ) + ∑ ω : Ω₀, (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal := by
            simp_rw [mul_add, mul_one, sum_add_distrib, ← mul_div_assoc, ← sum_div]
        _ = ((H : ℝ) * (skipFactor K) ^ L) / (T : ℝ) + 1 := by rw [hET_eq, hPMF_sum1]
    have h2 : (1 : ℝ) ≤ ((H : ℝ) * (skipFactor K) ^ L) / (T : ℝ) := by
      rw [one_le_div hTpos]; exact hET_ge
    linarith [show 2 * ((H : ℝ) * (skipFactor K) ^ L) / (T : ℝ) =
      ((H : ℝ) * (skipFactor K) ^ L) / (T : ℝ) + ((H : ℝ) * (skipFactor K) ^ L) / (T : ℝ) by ring]
  let w : Ω₀ × Fin Bmax → ℝ := fun ωb ↦
    if ωb.2.1 < bCnt ωb.1.1 then (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ωb.1).toReal / Z else 0
  have hw_nn : ∀ ωb, 0 ≤ w ωb := fun ωb ↦ by
    dsimp only [w]; split_ifs
    · exact div_nonneg ENNReal.toReal_nonneg hZ_pos.le
    · exact le_rfl
  have hw_sum : ∑ ωb : Ω₀ × Fin Bmax, w ωb = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ω : Ω₀, ∑ b : Fin Bmax, w (ω, b) =
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (bCnt ω.1 : ℝ) / Z := fun ω ↦ by
      dsimp only [w]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      have hcard : (univ.filter fun b : Fin Bmax ↦ b.1 < bCnt ω.1).card = bCnt ω.1 := by
        conv_rhs => rw [← Finset.card_range (bCnt ω.1)]
        refine Finset.card_bij (fun b _ ↦ b.1) (fun b hb ↦ mem_range.mpr (mem_filter.mp hb).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
        have hmlt : m < bCnt ω.1 := mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hmlt (hbCnt_le_Bmax ω.1)⟩, mem_filter.mpr ⟨mem_univ _, hmlt⟩, rfl⟩
      rw [hcard]; ring
    simp_rw [hinner, ← sum_div]
    exact div_self hZ_pos.ne'
  let μ : PMF (Ω₀ × Fin Bmax) :=
    PMF.ofFintype (fun ωb ↦ ENNReal.ofReal (w ωb)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ωb _ ↦ hw_nn ωb), hw_sum, ENNReal.ofReal_one]
  let R : Ω₀ × Fin Bmax → ℕ → Fin n' → ℝ := fun ωb s i ↦
    hardSeqReward01 hK H ωb.1.1 ωb.1.2 (ωb.2.1 * T + s) i
  refine ⟨Ω₀ × Fin Bmax, inferInstance, μ, R,
    fun ωb s i ↦ hardSeqReward01_mem_Icc hK H ωb.1.1 ωb.1.2 _ i, ?_⟩
  intro alg halg
  have hμ_toReal : ∀ ωb, (μ ωb).toReal = w ωb := fun ωb ↦ by
    simp [μ, ENNReal.toReal_ofReal (hw_nn ωb)]
  simp_rw [hμ_toReal]
  rw [Fintype.sum_prod_type]
  have hstep1 : (1 / Z) * ∑ ω : Ω₀, (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
        swapRegret (restartAlg T alg (hardSeqReward01 hK H ω.1 ω.2))
          (hardSeqReward01 hK H ω.1 ω.2) (hardSeqLen H ω.1) ≤
      ∑ ω : Ω₀, ∑ b : Fin Bmax, w (ω, b) * swapRegret (alg (R (ω, b))) (R (ω, b)) T := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ ↦ ?_
    have htail : swapRegret (restartAlg T alg (hardSeqReward01 hK H ω.1 ω.2))
          (hardSeqReward01 hK H ω.1 ω.2) (hardSeqLen H ω.1) =
        swapRegret (restartAlg T alg (hardSeqReward01 hK H ω.1 ω.2))
          (hardSeqReward01 hK H ω.1 ω.2) (bCnt ω.1 * T) :=
      (swapRegret_eq_of_tail_const _ _ (hlen_le_mul ω.1) fun t ht i j ↦ by
        rw [hardSeqReward01_of_ge hK H ω.1 ω.2 (by omega),
          hardSeqReward01_of_ge hK H ω.1 ω.2 (by omega)]).symm
    have hsub := swapRegret_restartAlg_mul_le hT alg (hardSeqReward01 hK H ω.1 ω.2) (bCnt ω.1)
    have hsum_b : ∑ b : Fin Bmax, w (ω, b) * swapRegret (alg (R (ω, b))) (R (ω, b)) T =
        (1 / Z) * ((hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          ∑ b ∈ range (bCnt ω.1),
            swapRegret (alg (fun s ↦ hardSeqReward01 hK H ω.1 ω.2 (b * T + s)))
              (fun s ↦ hardSeqReward01 hK H ω.1 ω.2 (b * T + s)) T) := by
      have h1 : ∑ b : Fin Bmax, w (ω, b) * swapRegret (alg (R (ω, b))) (R (ω, b)) T =
          ∑ b ∈ univ.filter (fun b : Fin Bmax ↦ b.1 < bCnt ω.1),
            ((hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal / Z) *
              swapRegret (alg (R (ω, b))) (R (ω, b)) T := by
        rw [sum_filter]
        refine sum_congr rfl fun b _ ↦ by dsimp only [w]; split_ifs <;> simp
      rw [h1, ← mul_sum]
      have h2 : ∑ b ∈ univ.filter (fun b : Fin Bmax ↦ b.1 < bCnt ω.1),
            swapRegret (alg (R (ω, b))) (R (ω, b)) T =
          ∑ b ∈ range (bCnt ω.1),
            swapRegret (alg (fun s ↦ hardSeqReward01 hK H ω.1 ω.2 (b * T + s)))
              (fun s ↦ hardSeqReward01 hK H ω.1 ω.2 (b * T + s)) T := by
        refine Finset.sum_nbij (fun b : Fin Bmax ↦ b.1)
          (fun b hb ↦ mem_range.mpr (mem_filter.mp hb).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
        have hmlt : m < bCnt ω.1 := mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hmlt (hbCnt_le_Bmax ω.1)⟩, mem_filter.mpr ⟨mem_univ _, hmlt⟩, rfl⟩
      rw [h2]; ring
    rw [hsum_b, htail]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsub ENNReal.toReal_nonneg) (by positivity)
  have hcore := hardSeq01_expected_swapRegret_ge hK hL hΔ0 hΔ1 hH hHle
    (restartAlg_isCausalOnlineAlg hT halg)
  set ET : ℝ := (H : ℝ) * (skipFactor K) ^ L
  have hET_pos : 0 < ET := lt_of_lt_of_le (Nat.cast_pos.mpr hT) hET_ge
  have hstep2 : (T : ℝ) / 4 * min (1 / (96 * (K : ℝ) * ((L : ℝ) + 1)))
        (Δ / (960 * ((L : ℝ) + 1))) ≤
      (1 / Z) * ((1 / 2 : ℝ) * min (ET / (96 * (K : ℝ) * ((L : ℝ) + 1)))
        (ET * Δ / (960 * ((L : ℝ) + 1)))) := by
    have hmin_nn : 0 ≤ min (1 / (96 * (K : ℝ) * ((L : ℝ) + 1))) (Δ / (960 * ((L : ℝ) + 1))) :=
      le_min (by positivity) (by positivity)
    have hinv : (T : ℝ) / (2 * ET) ≤ 1 / Z := by
      rw [div_le_div_iff₀ (by positivity) hZ_pos, one_mul]
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have := (le_div_iff₀ hTpos).mp hZ_le
      linarith
    have hrw : (1 / 2 : ℝ) * min (ET / (96 * (K : ℝ) * ((L : ℝ) + 1)))
          (ET * Δ / (960 * ((L : ℝ) + 1))) =
        (ET / 2) * min (1 / (96 * (K : ℝ) * ((L : ℝ) + 1))) (Δ / (960 * ((L : ℝ) + 1))) := by
      rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by positivity)]
      congr 1 <;> ring
    rw [hrw, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hmin_nn
    calc (T : ℝ) / 4 = (T : ℝ) / (2 * ET) * (ET / 2) := by field_simp; ring
      _ ≤ (1 / Z) * (ET / 2) := mul_le_mul_of_nonneg_right hinv (by positivity)
  exact hstep2.trans ((mul_le_mul_of_nonneg_left hcore (by positivity)).trans hstep1)

/-- Base `Ω(√T)` swap-regret lower bound for all `n ≥ 2` and `T ≥ 1`, obtained directly from
`CslibFrontier`'s two-expert stochastic external-regret lower bound
`exists_two_experts_stochastic_regret_ge`. -/
private theorem exists_two_experts_swapRegret_lower_bound {n T : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : PMF Ω) (R : Ω → ℕ → Fin n → ℝ),
      (∀ ω t i, R ω t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ, IsCausalOnlineAlg 1 alg →
        (1 / (2 * exp 1)) * √(T : ℝ) ≤
          ∑ ω : Ω, (μ ω).toReal * @swapRegret _ _ ⟨⟨0, by omega⟩⟩ (alg (R ω)) (R ω) T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ℓ, hℓ01, hbound⟩ := Experts.exists_two_experts_stochastic_regret_ge
    (ι := Fin n) (by simpa using hn) T
  let R : (Fin T → Bool) → ℕ → Fin n → ℝ := fun w t i ↦ 1 - ℓ w t i
  refine ⟨Fin T → Bool, inferInstance, uniformOfFintype (Fin T → Bool), R, ?_, ?_⟩
  · intro w t i
    rcases hℓ01 w t i with h | h <;> simp [R, h]
  · intro alg halg
    have hloss := (hbound (fun ℓ' ↦ alg (fun t i ↦ 1 - ℓ' t i)) halg.toLossOnlineAlg).2
    have hpmf : ∀ w : Fin T → Bool,
        ((uniformOfFintype (Fin T → Bool)) w).toReal = (Fintype.card (Fin T → Bool) : ℝ)⁻¹ :=
      fun w ↦ by rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hE_eq : (univ.expect fun w : Fin T → Bool ↦
          (∑ t ∈ range T, ∑ i, alg (R w) t i * ℓ w t i) - Experts.minCumLoss (ℓ w) T) =
        ∑ w : Fin T → Bool, ((uniformOfFintype (Fin T → Bool)) w).toReal *
          ((∑ t ∈ range T, ∑ i, alg (R w) t i * ℓ w t i) - Experts.minCumLoss (ℓ w) T) := by
      simp_rw [hpmf]
      rw [← mul_sum, Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
    rw [hE_eq] at hloss
    refine hloss.trans (sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    have hp1 : ∀ t < T, ∑ i : Fin n, alg (R w) t i = 1 := fun t _ ↦
      halg.sum_eq_one fun s _ j ↦ by rcases hℓ01 w s j with h | h <;> simp [R, h]
    refine le_trans ?_ (externalRegret_le_swapRegret hp1)
    obtain ⟨iStar, hiStar⟩ := Experts.exists_sum_eq_minCumLoss (ℓ w) T
    refine le_trans ?_ (externalRegretAt_le_externalRegret (alg (R w)) (R w) T iStar)
    rw [← hiStar, externalRegretAt_eq_sub]
    have h1 : ∑ t ∈ range T, ∑ i : Fin n, alg (R w) t i * R w t i =
        (T : ℝ) - ∑ t ∈ range T, ∑ i : Fin n, alg (R w) t i * ℓ w t i := by
      have hday : ∀ t ∈ range T, ∑ i : Fin n, alg (R w) t i * R w t i =
          1 - ∑ i : Fin n, alg (R w) t i * ℓ w t i := fun t ht ↦ by
        simp only [R, mul_sub, mul_one, sum_sub_distrib, hp1 t (mem_range.mp ht)]
      rw [sum_congr rfl hday, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    have h2 : ∑ t ∈ range T, R w t iStar = (T : ℝ) - ∑ t ∈ range T, ℓ w t iStar := by
      simp only [R, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [h1, h2]
    linarith

end Reductions

/-! ### Elementary Real Bounds and Theorem 2 (`thm:lower-oblivious`) -/

section MainTheorem

/-- Elementary inequality `log x ≤ x ^ a / a` for `a > 0` and `x ≥ 1`. -/
private theorem log_le_rpow_div {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x) :
    log x ≤ x ^ a / a := by
  have hxpos : 0 < x := by linarith
  have h1 : a * log x = log (x ^ a) := by rw [log_rpow hxpos]
  have h2 : log (x ^ a) ≤ x ^ a - 1 := log_le_sub_one_of_pos (rpow_pos_of_pos hxpos a)
  rw [le_div_iff₀ ha]; linarith

/-- Case 1 (`T ≥ n`, `2 * K ≤ n`): explicit expected swap-regret lower bound
`≥ (δ / (614400 * K)) * n ^ (1 / 2 - 2 * δ) * √T`. -/
private theorem lower_bound_case1 {δ : ℝ} (hδ0 : 0 < δ) {K n T : ℕ}
    (hK2 : 2 ≤ K) (hKδ : (2 : ℝ) ^ (1 / δ) ≤ (K : ℝ)) (h2Kn : 2 * K ≤ n) (hnT : n ≤ T) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : PMF Ω) (R : Ω → ℕ → Fin n → ℝ),
      (∀ ω t i, R ω t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ, IsCausalOnlineAlg 1 alg →
        (δ / (614400 * (K : ℝ))) * ((n : ℝ) ^ (1 / 2 - 2 * δ) * √(T : ℝ)) ≤
          ∑ ω : Ω, (μ ω).toReal * @swapRegret _ _ ⟨⟨0, by omega⟩⟩ (alg (R ω)) (R ω) T := by
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let L : ℕ := Nat.log K (n / 2)
  have hL1 : 1 ≤ L := by
    have : 1 ≤ Nat.log K (n / 2) := Nat.le_log_of_pow_le (by omega) (by rw [pow_one]; omega)
    exact this
  have hKL_le : K ^ L ≤ n / 2 := Nat.pow_log_le_self K (by omega)
  have hKL_gt : n / 2 < K ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (n / 2)
  let n₁ : ℕ := 2 * K ^ L
  have hn₁_pos : 0 < n₁ := by positivity
  have hn₁_le : n₁ ≤ n := by omega
  have : Nonempty (Fin n₁) := ⟨⟨0, hn₁_pos⟩⟩
  have hn_le_2KKL : (n : ℝ) ≤ 2 * (K : ℝ) * (K : ℝ) ^ L := by
    have hnat : n ≤ 2 * K * K ^ L := by
      have h1 : n / 2 < K * K ^ L := by rwa [pow_succ'] at hKL_gt
      have h2 : n ≤ 2 * (K * K ^ L) := by omega
      calc n ≤ 2 * (K * K ^ L) := h2
        _ = 2 * K * K ^ L := by ring
    exact_mod_cast hnat
  let H : ℕ := T / n₁
  have hH_pos : 0 < H := Nat.div_pos (le_trans hn₁_le hnT) hn₁_pos
  have hHn₁_le : H * n₁ ≤ T := by rw [mul_comm]; exact Nat.mul_div_le T n₁
  have hHKL_le_T : H * K ^ L ≤ T := by
    have : H * K ^ L ≤ H * n₁ := Nat.mul_le_mul_left H (by omega)
    exact this.trans hHn₁_le
  have hT_le_4HKL : (T : ℝ) ≤ 4 * (H : ℝ) * (K : ℝ) ^ L := by
    have h1 : T < (H + 1) * n₁ := by
      have := Nat.lt_mul_div_succ T hn₁_pos; rwa [mul_comm]
    have h2 : (H + 1) * n₁ ≤ 4 * H * K ^ L := by
      have : H + 1 ≤ 2 * H := by omega
      calc (H + 1) * n₁ ≤ (2 * H) * (2 * K ^ L) := Nat.mul_le_mul_right _ this
        _ = 4 * H * K ^ L := by ring
    exact_mod_cast (le_of_lt (lt_of_lt_of_le h1 h2))
  set Δ : ℝ := √(1 / (400 * (H : ℝ)))
  have hΔ0 : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hΔ1 : Δ ≤ 1 / 20 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
    calc Δ = √(1 / (400 * (H : ℝ))) := rfl
      _ ≤ √(1 / 400) :=
        Real.sqrt_le_sqrt (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
      _ = 1 / 20 := by rw [show (1 / 400 : ℝ) =
        (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hHle : (H : ℝ) ≤ 1 / (400 * Δ ^ 2) := by
    have hsq : Δ ^ 2 = 1 / (400 * (H : ℝ)) := Real.sq_sqrt (by positivity)
    rw [hsq]; field_simp; exact le_rfl
  let Ω := SkipConfig K L × LeafCoinConfig K L H
  let μ := hardSeqPMF K L hK2 Δ hΔ0 hΔ1 H
  let R : Ω → ℕ → Fin n → ℝ := fun ω ↦ expandReward hn₁_pos (hardSeqReward01 hK2 H ω.1 ω.2)
  refine ⟨Ω, inferInstance, μ, R,
    fun ω t i ↦ hardSeqReward01_mem_Icc hK2 H ω.1 ω.2 t (mergeIdx hn₁_pos i), ?_⟩
  intro alg halg
  have hcore := hardSeq01_expected_swapRegret_ge hK2 hL1 hΔ0 hΔ1 hH_pos hHle
    (mergedAlg_isCausalOnlineAlg hn₁_pos halg)
  have hpoint : ∀ ω : Ω,
      swapRegret (mergedAlg hn₁_pos alg (hardSeqReward01 hK2 H ω.1 ω.2))
          (hardSeqReward01 hK2 H ω.1 ω.2) (hardSeqLen H ω.1) ≤
        swapRegret (alg (R ω)) (R ω) T := fun ω ↦ by
    have htail : swapRegret (mergedAlg hn₁_pos alg (hardSeqReward01 hK2 H ω.1 ω.2))
          (hardSeqReward01 hK2 H ω.1 ω.2) (hardSeqLen H ω.1) =
        swapRegret (mergedAlg hn₁_pos alg (hardSeqReward01 hK2 H ω.1 ω.2))
          (hardSeqReward01 hK2 H ω.1 ω.2) T :=
      (swapRegret_eq_of_tail_const _ _ ((hardSeqLen_le H ω.1).trans hHKL_le_T) fun t ht i j ↦ by
        rw [hardSeqReward01_of_ge hK2 H ω.1 ω.2 (by omega),
          hardSeqReward01_of_ge hK2 H ω.1 ω.2 (by omega)]).symm
    rw [htail]
    exact swapRegret_mergedAlg_le hn₁_pos hn₁_le alg (hardSeqReward01 hK2 H ω.1 ω.2) T
  have hstep1 := hcore.trans (sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_left (hpoint ω) ENNReal.toReal_nonneg)
  refine le_trans ?_ hstep1
  -- Pure real algebra: show both branches of `min` exceed `(δ / (614400 * K)) * n^(1/2 - 2δ) * √T`!
  set ET : ℝ := (H : ℝ) * (skipFactor K) ^ L
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le hn_pos hnT)
  have hKL_le_n : (K : ℝ) ^ L ≤ (n : ℝ) := by
    have : K ^ L ≤ n := by omega
    exact_mod_cast this
  have hKL_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ L := one_le_pow₀ (by exact_mod_cast (show 1 ≤ K by omega))
  have h2_le_Kδ : (2 : ℝ) ≤ (K : ℝ) ^ δ := by
    have h1 := rpow_le_rpow (by positivity) hKδ hδ0.le
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ0.ne', rpow_one] at h1
    exact h1
  have h2L_le_nδ : (2 : ℝ) ^ L ≤ (n : ℝ) ^ δ := by
    calc (2 : ℝ) ^ L ≤ ((K : ℝ) ^ δ) ^ L := pow_le_pow_left₀ (by norm_num) h2_le_Kδ L
      _ = ((K : ℝ) ^ L) ^ δ := by
          rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by positivity),
            ← rpow_mul (by positivity), mul_comm]
      _ ≤ (n : ℝ) ^ δ := rpow_le_rpow (by positivity) hKL_le_n hδ0.le
  have hET_ge : (T : ℝ) / (4 * (n : ℝ) ^ δ) ≤ ET := by
    have hsf := expect_hardSeqLen_ge (L := L) hK2 H
    rw [expect_hardSeqLen_eq hK2 H] at hsf
    have h1 : (T : ℝ) / 4 ≤ (K : ℝ) ^ L * (H : ℝ) := by linarith
    have h2 : (2 : ℝ)⁻¹ ^ L * ((K : ℝ) ^ L * (H : ℝ)) ≤ ET := by
      have : (2 : ℝ)⁻¹ ^ L * (K : ℝ) ^ L * (H : ℝ) = (2 : ℝ)⁻¹ ^ L * ((K : ℝ) ^ L * (H : ℝ)) := by
        ring
      linarith
    have h3 : (T : ℝ) / (4 * (n : ℝ) ^ δ) ≤ (2 : ℝ)⁻¹ ^ L * ((T : ℝ) / 4) := by
      calc (T : ℝ) / (4 * (n : ℝ) ^ δ)
          = (T : ℝ) / 4 * ((n : ℝ) ^ δ)⁻¹ := by ring
        _ ≤ (T : ℝ) / 4 * ((2 : ℝ) ^ L)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2L_le_nδ) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ L * ((T : ℝ) / 4) := by rw [inv_pow]; ring
    exact h3.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
  have hL1_le : ((L : ℝ) + 1) ≤ (4 / δ) * (n : ℝ) ^ δ := by
    have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have hlogK : (1 / 2 : ℝ) ≤ log (K : ℝ) :=
      hlog2.trans (log_le_log (by norm_num) (by exact_mod_cast hK2))
    have hLlog : (L : ℝ) * (1 / 2 : ℝ) ≤ log (n : ℝ) := by
      calc (L : ℝ) * (1 / 2 : ℝ) ≤ (L : ℝ) * log (K : ℝ) :=
            mul_le_mul_of_nonneg_left hlogK (Nat.cast_nonneg L)
        _ = log ((K : ℝ) ^ L) := (log_pow (K : ℝ) L).symm
        _ ≤ log (n : ℝ) := log_le_log (by positivity) hKL_le_n
    have hlog_bd := log_le_rpow_div hδ0 hn1
    have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hLle : (L : ℝ) ≤ 2 * (n : ℝ) ^ δ / δ := by
      have : 2 * (n : ℝ) ^ δ / δ = 2 * ((n : ℝ) ^ δ / δ) := by ring
      linarith
    have : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith
    calc (L : ℝ) + 1 ≤ 2 * (L : ℝ) := this
      _ ≤ 2 * (2 * (n : ℝ) ^ δ / δ) := by linarith
      _ = (4 / δ) * (n : ℝ) ^ δ := by ring
  have hET_pos : 0 < ET := lt_of_lt_of_le (by positivity) hET_ge
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hET_div_L : (δ / 16) * ((T : ℝ) / (n : ℝ) ^ (2 * δ)) ≤ ET / ((L : ℝ) + 1) := by
    have h1 : (T : ℝ) / (4 * (n : ℝ) ^ δ) / ((4 / δ) * (n : ℝ) ^ δ) ≤ ET / ((L : ℝ) + 1) :=
      div_le_div₀ (by positivity) hET_ge (by positivity) hL1_le
    refine le_trans (le_of_eq ?_) h1
    have h2δ : (n : ℝ) ^ (2 * δ) = (n : ℝ) ^ δ * (n : ℝ) ^ δ := by
      rw [← rpow_add hn_posR]; congr 1; ring
    rw [h2δ]; field_simp; ring
  have hmin_rw : (1 / 2 : ℝ) * min (ET / (96 * (K : ℝ) * ((L : ℝ) + 1)))
        (ET * Δ / (960 * ((L : ℝ) + 1))) =
      min ((1 / 2 : ℝ) * (ET / (96 * (K : ℝ) * ((L : ℝ) + 1))))
        ((1 / 2 : ℝ) * (ET * Δ / (960 * ((L : ℝ) + 1)))) :=
    mul_min_of_nonneg _ _ (by norm_num)
  rw [hmin_rw]
  refine le_min ?_ ?_
  · -- Branch 1: `ET / (96 * K * (L + 1))`
    have hsqrt_le : (n : ℝ) ^ (1 / 2 - 2 * δ) * √(T : ℝ) ≤ (T : ℝ) / (n : ℝ) ^ (2 * δ) := by
      have hnT_R : (n : ℝ) ≤ (T : ℝ) := by exact_mod_cast hnT
      have hpow : (n : ℝ) ^ (1 / 2 - 2 * δ) = √(n : ℝ) / (n : ℝ) ^ (2 * δ) := by
        rw [rpow_sub hn_posR, sqrt_eq_rpow]
      rw [hpow, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc √(n : ℝ) * √(T : ℝ) ≤ √(T : ℝ) * √(T : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnT_R) (Real.sqrt_nonneg _)
        _ = (T : ℝ) := Real.mul_self_sqrt hT_posR.le
    calc (δ / (614400 * (K : ℝ))) * ((n : ℝ) ^ (1 / 2 - 2 * δ) * √(T : ℝ))
        ≤ (δ / (3072 * (K : ℝ))) * ((T : ℝ) / (n : ℝ) ^ (2 * δ)) :=
          mul_le_mul (div_le_div_of_nonneg_left hδ0.le (by positivity) (by nlinarith))
            hsqrt_le (by positivity) (by positivity)
      _ = (1 / (192 * (K : ℝ))) * ((δ / 16) * ((T : ℝ) / (n : ℝ) ^ (2 * δ))) := by ring
      _ ≤ (1 / (192 * (K : ℝ))) * (ET / ((L : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hET_div_L (by positivity)
      _ = (1 / 2 : ℝ) * (ET / (96 * (K : ℝ) * ((L : ℝ) + 1))) := by field_simp; ring
  · -- Branch 2: `ET * Δ / (960 * (L + 1))`
    have hΔ_ge : √(n : ℝ) / (20 * (K : ℝ) * √(T : ℝ)) ≤ Δ := by
      have hH_le_KT : (H : ℝ) * (n : ℝ) ≤ (K : ℝ) * (T : ℝ) := by
        have h1 : (H : ℝ) * (n₁ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hHn₁_le
        have h2 : (n : ℝ) ≤ (K : ℝ) * (n₁ : ℝ) := by
          have : (K : ℝ) * (n₁ : ℝ) = 2 * (K : ℝ) * (K : ℝ) ^ L := by simp [n₁]; ring
          linarith
        calc (H : ℝ) * (n : ℝ) ≤ (H : ℝ) * ((K : ℝ) * (n₁ : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg H)
          _ = (K : ℝ) * ((H : ℝ) * (n₁ : ℝ)) := by ring
          _ ≤ (K : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have hsq_le : (n : ℝ) / (400 * (K : ℝ) ^ 2 * (T : ℝ)) ≤ 1 / (400 * (H : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hK_le_sq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
        calc (n : ℝ) * (400 * (H : ℝ)) = 400 * ((H : ℝ) * (n : ℝ)) := by ring
          _ ≤ 400 * ((K : ℝ) * (T : ℝ)) := by linarith
          _ ≤ 400 * ((K : ℝ) ^ 2 * (T : ℝ)) := by nlinarith [hT_posR]
          _ = 400 * (K : ℝ) ^ 2 * (T : ℝ) := by ring
      calc √(n : ℝ) / (20 * (K : ℝ) * √(T : ℝ))
          = √((n : ℝ) / (400 * (K : ℝ) ^ 2 * (T : ℝ))) := by
            rw [Real.sqrt_div hn_posR.le,
              show (400 : ℝ) * (K : ℝ) ^ 2 * (T : ℝ) = (20 * (K : ℝ)) ^ 2 * (T : ℝ) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ ≤ √(1 / (400 * (H : ℝ))) := Real.sqrt_le_sqrt hsq_le
    have hpow_eq : (n : ℝ) ^ (1 / 2 - 2 * δ) * √(T : ℝ) =
        ((T : ℝ) / (n : ℝ) ^ (2 * δ)) * (√(n : ℝ) / √(T : ℝ)) := by
      rw [rpow_sub hn_posR, ← Real.sqrt_eq_rpow]
      have hTs_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_posR).ne'
      field_simp [hTs_ne]
      exact Real.sq_sqrt hT_posR.le
    calc (δ / (614400 * (K : ℝ))) * ((n : ℝ) ^ (1 / 2 - 2 * δ) * √(T : ℝ))
        = (1 / 1920 : ℝ) * (((δ / 16) * ((T : ℝ) / (n : ℝ) ^ (2 * δ))) *
            (√(n : ℝ) / (20 * (K : ℝ) * √(T : ℝ)))) := by rw [hpow_eq]; ring
      _ ≤ (1 / 1920 : ℝ) * ((ET / ((L : ℝ) + 1)) * Δ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hET_div_L hΔ_ge (by positivity) (by positivity)) (by positivity)
      _ = (1 / 2 : ℝ) * (ET * Δ / (960 * ((L : ℝ) + 1))) := by field_simp; ring

/-- Case 2 (`n^{1 - 2δ} ≤ T < n`, `2 * K ≤ n`): uniform block-slicing of Case 1 on horizon
`B * T ≥ n` forces expected swap regret `≥ (δ / (1228800 * K)) * √(n^{1 - 8δ} * T)`. -/
private theorem lower_bound_case2 {δ : ℝ} (hδ0 : 0 < δ) {K n T : ℕ}
    (hK2 : 2 ≤ K) (hKδ : (2 : ℝ) ^ (1 / δ) ≤ (K : ℝ)) (h2Kn : 2 * K ≤ n) (hT_pos : 0 < T)
    (hTn : T < n) (hT_ge : (n : ℝ) ^ (1 - 2 * δ) ≤ (T : ℝ)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : PMF Ω) (R : Ω → ℕ → Fin n → ℝ),
      (∀ ω t i, R ω t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ, IsCausalOnlineAlg 1 alg →
        (δ / (1228800 * (K : ℝ))) * √((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ)) ≤
          ∑ ω : Ω, (μ ω).toReal * @swapRegret _ _ ⟨⟨0, by omega⟩⟩ (alg (R ω)) (R ω) T := by
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let B : ℕ := (n + T - 1) / T
  have hB_pos : 0 < B := Nat.div_pos (by omega) hT_pos
  have hn_le_BT : n ≤ B * T := by
    dsimp only [B]
    have hdm := Nat.div_add_mod (n + T - 1) T
    have hmod := Nat.mod_lt (n + T - 1) hT_pos
    rw [mul_comm] at hdm; omega
  have hB_le : (B : ℝ) ≤ 2 * (n : ℝ) / (T : ℝ) := by
    have hTposR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have h1 : B * T ≤ n + T := by
      have : B * T ≤ n + T - 1 := by dsimp only [B]; rw [mul_comm]; exact Nat.mul_div_le _ T
      omega
    have h2 : B * T ≤ 2 * n := by omega
    rw [le_div_iff₀ hTposR]
    exact_mod_cast h2
  obtain ⟨Ω₁, hFin₁, μ₁, R₁, hR₁, hLB₁⟩ := lower_bound_case1 hδ0 hK2 hKδ h2Kn hn_le_BT
  obtain ⟨Ω', hFin', μ', R', hR', hLB'⟩ := exists_uniform_slice_lower_bound hn_pos hT_pos hB_pos
    μ₁ R₁ hR₁ hLB₁
  refine ⟨Ω', hFin', μ', R', hR', fun alg halg ↦ le_trans ?_ (hLB' alg halg)⟩
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hsqrt_TB : (T : ℝ) / (2 * √(n : ℝ)) ≤ √((B * T : ℕ) : ℝ) / (B : ℝ) := by
    have h1 : (T : ℝ) ^ 2 / (4 * (n : ℝ)) ≤ (T : ℝ) / (B : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hB_posR]
      have := (le_div_iff₀ hT_posR).mp hB_le
      nlinarith
    have h2 : √((T : ℝ) ^ 2 / (4 * (n : ℝ))) ≤ √((T : ℝ) / (B : ℝ)) := Real.sqrt_le_sqrt h1
    have hL : √((T : ℝ) ^ 2 / (4 * (n : ℝ))) = (T : ℝ) / (2 * √(n : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hT_posR.le,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hR : √((T : ℝ) / (B : ℝ)) = √((B * T : ℕ) : ℝ) / (B : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul hB_posR.le, Real.sqrt_div hT_posR.le]
      have hBs_ne : √(B : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hB_posR).ne'
      field_simp [hBs_ne]
      exact (Real.sq_sqrt hB_posR.le).symm
    linarith
  have hstep1 : (1 / 2 : ℝ) * ((n : ℝ) ^ (-2 * δ) * (T : ℝ)) ≤
      (n : ℝ) ^ (1 / 2 - 2 * δ) * √((B * T : ℕ) : ℝ) / (B : ℝ) := by
    have hrew : (1 / 2 : ℝ) * ((n : ℝ) ^ (-2 * δ) * (T : ℝ)) =
        (n : ℝ) ^ (1 / 2 - 2 * δ) * ((T : ℝ) / (2 * √(n : ℝ))) := by
      rw [rpow_sub hn_posR, sqrt_eq_rpow]
      have hs_ne : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos hn_posR _).ne'
      have hneg : (n : ℝ) ^ (-2 * δ) = ((n : ℝ) ^ (2 * δ))⁻¹ := by
        rw [show (-2 * δ : ℝ) = -(2 * δ) by ring, rpow_neg hn_posR.le]
      rw [hneg]; field_simp [hs_ne]
    rw [hrew, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsqrt_TB (by positivity)
  have hstep2 : √((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ)) ≤ (n : ℝ) ^ (-2 * δ) * (T : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) ^ (-2 * δ) * (T : ℝ))]
    refine Real.sqrt_le_sqrt ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hpow_le : (n : ℝ) ^ (1 - 4 * δ) ≤ (n : ℝ) ^ (1 - 2 * δ) :=
      rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hmul : (n : ℝ) ^ (1 - 8 * δ) * (T : ℝ) =
        (n : ℝ) ^ (-4 * δ) * ((n : ℝ) ^ (1 - 4 * δ) * (T : ℝ)) := by
      rw [← mul_assoc, ← rpow_add hn_posR]; congr 2; ring
    have hsq : ((n : ℝ) ^ (-2 * δ) * (T : ℝ)) ^ 2 = (n : ℝ) ^ (-4 * δ) * ((T : ℝ) * (T : ℝ)) := by
      rw [mul_pow, ← rpow_natCast, ← rpow_mul hn_posR.le]
      congr 1; · congr 1; ring
      · ring
    rw [hmul, hsq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hpow_le.trans hT_ge) hT_posR.le) (by positivity)
  calc (δ / (1228800 * (K : ℝ))) * √((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ))
      ≤ (δ / (1228800 * (K : ℝ))) * ((n : ℝ) ^ (-2 * δ) * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (δ / (614400 * (K : ℝ))) * ((1 / 2 : ℝ) * ((n : ℝ) ^ (-2 * δ) * (T : ℝ))) := by ring
    _ ≤ (δ / (614400 * (K : ℝ))) * ((n : ℝ) ^ (1 / 2 - 2 * δ) * √((B * T : ℕ) : ℝ) / (B : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = (δ / (614400 * (K : ℝ))) * ((n : ℝ) ^ (1 / 2 - 2 * δ) * √((B * T : ℕ) : ℝ)) / (B : ℝ) := by
        ring

/-- Case 3 (`T < n^{1 - 2δ}`, `2 * K ≤ n`, `(4 * K)^{1 / δ} ≤ T`): action merging onto
`n' = 2 * K^{L'} ≈ T^{1 / (1 - 2δ)}` combined with weighted variable-length block slicing of
Algorithm 3 (`Δ = 1/20, H = 1`) forces expected swap regret `≥ (1 / (460800 * K)) * (T / log T)`.
-/
private theorem lower_bound_case3 {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) {K n T : ℕ}
    (hK2 : 2 ≤ K) (hKδ : (2 : ℝ) ^ (1 / δ) ≤ (K : ℝ)) (h2Kn : 2 * K ≤ n)
    (hT_ge_2K : 2 * K ≤ T) (hT_ge_pow : (4 * (K : ℝ)) ^ (1 / δ) ≤ (T : ℝ))
    (hT_lt : (T : ℝ) < (n : ℝ) ^ (1 - 2 * δ)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : PMF Ω) (R : Ω → ℕ → Fin n → ℝ),
      (∀ ω t i, R ω t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ, IsCausalOnlineAlg 1 alg →
        (1 / (460800 * (K : ℝ))) * ((T : ℝ) / log (T : ℝ)) ≤
          ∑ ω : Ω, (μ ω).toReal * @swapRegret _ _ ⟨⟨0, by omega⟩⟩ (alg (R ω)) (R ω) T := by
  have hn_pos : 0 < n := by omega
  have hT_pos : 0 < T := by omega
  have hT_gt1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hT_posR : (0 : ℝ) < (T : ℝ) := by linarith
  have h12δ : (0 : ℝ) < 1 - 2 * δ := by linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  set M : ℝ := (T : ℝ) ^ (1 / (1 - 2 * δ))
  have hM_lt_n : M < (n : ℝ) := by
    have h1 := rpow_lt_rpow hT_posR.le hT_lt (by positivity : (0 : ℝ) < 1 / (1 - 2 * δ))
    rw [← rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel h12δ.ne', rpow_one] at h1
    exact h1
  have hT_le_M : (T : ℝ) ≤ M := by
    calc (T : ℝ) = (T : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ M := rpow_le_rpow_of_exponent_le hT_gt1.le (by rw [le_div_iff₀ h12δ]; linarith)
  let mNat : ℕ := ⌊M / 2⌋₊
  have hK_le_mNat : K ≤ mNat := by
    refine Nat.le_floor ?_
    have : (2 * K : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge_2K
    linarith
  have h2mNat_le_n : 2 * mNat ≤ n := by
    have h1 : (mNat : ℝ) ≤ M / 2 := Nat.floor_le (by positivity)
    have h2 : (2 * mNat : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h2.le
  let L' : ℕ := Nat.log K mNat
  have hL'1 : 1 ≤ L' := Nat.le_log_of_pow_le (by omega) (by rw [pow_one]; exact hK_le_mNat)
  have hKL'_le_mNat : K ^ L' ≤ mNat := Nat.pow_log_le_self K (by omega)
  have hmNat_lt_KL'1 : mNat < K ^ (L' + 1) := Nat.lt_pow_succ_log_self (by omega) mNat
  let n' : ℕ := 2 * K ^ L'
  have hn'_pos : 0 < n' := by positivity
  have hn'_le_n : n' ≤ n := by omega
  have hKL'_le_M : (K : ℝ) ^ L' ≤ M := by
    have h1 : (K : ℝ) ^ L' ≤ (mNat : ℝ) := by exact_mod_cast hKL'_le_mNat
    have h2 : (mNat : ℝ) ≤ M / 2 := Nat.floor_le (by positivity)
    linarith [show 0 ≤ M by positivity]
  have hM_le_4KKL' : M / (4 * (K : ℝ)) ≤ (K : ℝ) ^ L' := by
    have h1 : M / 2 < (mNat : ℝ) + 1 := Nat.lt_floor_add_one (M / 2)
    have hm2 : (2 : ℝ) ≤ (mNat : ℝ) := by exact_mod_cast (show 2 ≤ mNat by omega)
    have h2 : M / 4 ≤ (mNat : ℝ) := by linarith
    have h3 : (mNat : ℝ) ≤ (K : ℝ) * (K : ℝ) ^ L' := by
      have : mNat ≤ K * K ^ L' := by rw [← pow_succ']; exact hmNat_lt_KL'1.le
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2_le_Kδ : (2 : ℝ) ≤ (K : ℝ) ^ δ := by
    have h1 := rpow_le_rpow (by positivity) hKδ hδ0.le
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ0.ne', rpow_one] at h1
    exact h1
  have h2L'_le : (2 : ℝ) ^ L' ≤ ((K : ℝ) ^ L') ^ δ := by
    calc (2 : ℝ) ^ L' ≤ ((K : ℝ) ^ δ) ^ L' := pow_le_pow_left₀ (by norm_num) h2_le_Kδ L'
      _ = ((K : ℝ) ^ L') ^ δ := by
          rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by positivity),
            ← rpow_mul (by positivity), mul_comm]
  have hET_ge_T : (T : ℝ) ≤ (1 : ℝ) * (skipFactor K) ^ L' := by
    have hsf := expect_hardSeqLen_ge (L := L') hK2 1
    rw [expect_hardSeqLen_eq hK2 1, Nat.cast_one] at hsf
    have hstep1 : ((K : ℝ) ^ L') ^ (1 - δ) ≤ (2 : ℝ)⁻¹ ^ L' * (K : ℝ) ^ L' * 1 := by
      rw [mul_one, inv_pow, rpow_sub (by positivity), rpow_one, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h2L'_le) (by positivity)
    have hstep2 : (T : ℝ) ≤ ((K : ℝ) ^ L') ^ (1 - δ) := by
      have hM_pow : M ^ (1 - δ) = (T : ℝ) * (T : ℝ) ^ (δ / (1 - 2 * δ)) := by
        simp only [M]
        rw [← rpow_mul hT_posR.le, ← rpow_one_add' hT_posR.le (by positivity)]
        congr 1; field_simp [h12δ.ne']; ring
      have h4K_le : (4 * (K : ℝ)) ^ (1 - δ) ≤ (T : ℝ) ^ (δ / (1 - 2 * δ)) := by
        have h1 : (4 * (K : ℝ)) ^ (1 - δ) ≤ (4 * (K : ℝ)) ^ ((1 - 2 * δ)⁻¹ * (1 - 2 * δ)) := by
          rw [inv_mul_cancel₀ h12δ.ne']
          exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 4 * K by omega))
            (by linarith)
        have h2 : (4 * (K : ℝ)) ≤ (T : ℝ) ^ δ := by
          have := rpow_le_rpow (by positivity) hT_ge_pow hδ0.le
          rwa [← rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', rpow_one] at this
        have h3 : (T : ℝ) ^ δ ≤ (T : ℝ) ^ (δ / (1 - 2 * δ)) :=
          rpow_le_rpow_of_exponent_le hT_gt1.le (by rw [le_div_iff₀ h12δ]; nlinarith)
        calc (4 * (K : ℝ)) ^ (1 - δ) ≤ (4 * (K : ℝ)) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤
                4 * K by omega)) (by linarith)
          _ = 4 * (K : ℝ) := rpow_one _
          _ ≤ (T : ℝ) ^ δ := h2
          _ ≤ (T : ℝ) ^ (δ / (1 - 2 * δ)) := h3
      calc (T : ℝ) = (T : ℝ) * ((4 * (K : ℝ)) ^ (1 - δ) / (4 * (K : ℝ)) ^ (1 - δ)) := by
            rw [div_self (by positivity), mul_one]
        _ ≤ (T : ℝ) * ((T : ℝ) ^ (δ / (1 - 2 * δ)) / (4 * (K : ℝ)) ^ (1 - δ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right h4K_le (by positivity)) hT_posR.le
        _ = (M / (4 * (K : ℝ))) ^ (1 - δ) := by
            rw [div_rpow (by positivity) (by positivity), hM_pow]; ring
        _ ≤ ((K : ℝ) ^ L') ^ (1 - δ) := rpow_le_rpow (by positivity) hM_le_4KKL' (by linarith)
    exact hstep2.trans (hstep1.trans hsf)
  obtain ⟨Ω, hFin, μ, R', hR', hLB'⟩ := exists_hardSeq_weighted_slice_lower_bound hK2 hL'1
    (Δ := 1 / 20) (by norm_num) (le_rfl) (by decide : 0 < 1) (by norm_num) hT_pos
    (by simpa using hET_ge_T)
  refine ⟨Ω, hFin, μ, fun ω ↦ expandReward hn'_pos (R' ω),
    fun ω t i ↦ hR' ω t (mergeIdx hn'_pos i), fun alg halg ↦ ?_⟩
  have : Nonempty (Fin n') := ⟨⟨0, hn'_pos⟩⟩
  have h1 := hLB' (mergedAlg hn'_pos alg) (mergedAlg_isCausalOnlineAlg hn'_pos halg)
  have h2 : ∑ ω : Ω, (μ ω).toReal * swapRegret (mergedAlg hn'_pos alg (R' ω)) (R' ω) T ≤
      ∑ ω : Ω, (μ ω).toReal *
        swapRegret (alg (expandReward hn'_pos (R' ω))) (expandReward hn'_pos (R' ω)) T :=
    sum_le_sum fun ω _ ↦
      mul_le_mul_of_nonneg_left (swapRegret_mergedAlg_le hn'_pos hn'_le_n alg (R' ω) T)
        ENNReal.toReal_nonneg
  refine le_trans ?_ (h1.trans h2)
  have hlogT_pos : 0 < log (T : ℝ) := log_pos hT_gt1
  have hL'_le_logT : ((L' : ℝ) + 1) ≤ 6 * log (T : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have hlogK : (1 / 2 : ℝ) ≤ log (K : ℝ) :=
      hlog2.trans (log_le_log (by norm_num) (by exact_mod_cast hK2))
    have hlogM : log M = (1 / (1 - 2 * δ)) * log (T : ℝ) := by
      simp only [M]; rw [log_rpow hT_posR]
    have hL'log : (L' : ℝ) * (1 / 2 : ℝ) ≤ (1 / (1 - 2 * δ)) * log (T : ℝ) := by
      calc (L' : ℝ) * (1 / 2 : ℝ) ≤ (L' : ℝ) * log (K : ℝ) :=
            mul_le_mul_of_nonneg_left hlogK (Nat.cast_nonneg L')
        _ = log ((K : ℝ) ^ L') := (log_pow (K : ℝ) L').symm
        _ ≤ log M := log_le_log (by positivity) hKL'_le_M
        _ = (1 / (1 - 2 * δ)) * log (T : ℝ) := hlogM
    have h43 : 1 / (1 - 2 * δ) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ h12δ (by norm_num)]; linarith
    have hL'1R : (1 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hL'1
    have hL'le : (L' : ℝ) ≤ (8 / 3 : ℝ) * log (T : ℝ) := by nlinarith
    linarith
  have hmin_ge : 1 / (19200 * (K : ℝ) * ((L' : ℝ) + 1)) ≤
      min (1 / (96 * (K : ℝ) * ((L' : ℝ) + 1))) ((1 / 20 : ℝ) / (960 * ((L' : ℝ) + 1))) := by
    refine le_min ?_ ?_
    · refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have : (0 : ℝ) < (K : ℝ) * ((L' : ℝ) + 1) := by positivity
      nlinarith
    · rw [div_div]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hK2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      have hL1p : (0 : ℝ) < (L' : ℝ) + 1 := by positivity
      nlinarith
  calc (1 / (460800 * (K : ℝ))) * ((T : ℝ) / log (T : ℝ))
      = ((T : ℝ) / 4) * (1 / (19200 * (K : ℝ) * (6 * log (T : ℝ)))) := by ring
    _ ≤ ((T : ℝ) / 4) * (1 / (19200 * (K : ℝ) * ((L' : ℝ) + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have hKpos : (0 : ℝ) < 19200 * (K : ℝ) := by positivity
        nlinarith
    _ ≤ ((T : ℝ) / 4) * min (1 / (96 * (K : ℝ) * ((L' : ℝ) + 1)))
          ((1 / 20 : ℝ) / (960 * ((L' : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hmin_ge (by positivity)

/-- **Theorem 2 (`thm:lower-oblivious`)** (`arXiv:2310.19647`, Section 5, `main.tex:880–887`,
`1202–1232`):
for every `δ ∈ (0, 1 / 8)`, there exists a constant `c > 0` such that for all `n ≥ 2` actions and
all horizons `T ≥ 2`, there is a finite oblivious distribution over `[0, 1]`-valued reward sequences
against which every causal online learning algorithm incurs expected swap regret at least
`c * min (T / log T) (√(n ^ (1 - 8 * δ) * T))`. -/
theorem exists_oblivious_swapRegret_lower_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n T : ℕ) (hn : 2 ≤ n), 2 ≤ T →
        ∃ (Ω : Type) (_ : Fintype Ω) (μ : PMF Ω) (R : Ω → ℕ → Fin n → ℝ),
          (∀ ω t i, R ω t i ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ, IsCausalOnlineAlg 1 alg →
            c * min ((T : ℝ) / log (T : ℝ)) (√((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ))) ≤
              ∑ ω : Ω, (μ ω).toReal *
                @swapRegret _ _ ⟨⟨0, by omega⟩⟩ (alg (R ω)) (R ω) T := by
  let K : ℕ := max 2 ⌈(2 : ℝ) ^ (1 / δ)⌉₊
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKδ : (2 : ℝ) ^ (1 / δ) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈(2 : ℝ) ^ (1 / δ)⌉₊)
  let T₀ : ℕ := max (2 * K) ⌈(4 * (K : ℝ)) ^ (1 / δ)⌉₊
  have hT₀_ge_2K : 2 * K ≤ T₀ := le_max_left _ _
  have hT₀_pos : 0 < T₀ := by omega
  let c : ℝ := min (1 / (4 * exp 1 * (T₀ : ℝ)))
    (min (δ / (1228800 * (K : ℝ))) (1 / (460800 * (K : ℝ))))
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c, hc_pos, fun n T hn2 hT2 ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hT_pos : 0 < T := by omega
  have hT_gt1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hlogT_ge : (1 / 2 : ℝ) ≤ log (T : ℝ) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ log 2).trans
      (log_le_log (by norm_num) (by exact_mod_cast hT2))
  have hmin_nn : 0 ≤ min ((T : ℝ) / log (T : ℝ)) (√((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ))) :=
    le_min (by positivity) (Real.sqrt_nonneg _)
  -- Case 0: small `n < 2 * K` or small `T < T₀`, handled via the `Ω(√T)` two-expert lower bound.
  by_cases hsmall : n < 2 * K ∨ T < T₀
  · obtain ⟨Ω, hFin, μ, R, hR, hLB⟩ := exists_two_experts_swapRegret_lower_bound (T := T) hn2
    refine ⟨Ω, hFin, μ, R, hR, fun alg halg ↦ le_trans ?_ (hLB alg halg)⟩
    have hc0 : c ≤ 1 / (4 * exp 1 * (T₀ : ℝ)) := min_le_left _ _
    rcases hsmall with hn_lt | hT_lt
    · have hn_le : (n : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (le_trans hn_lt.le hT₀_ge_2K)
      have hpow_le : (n : ℝ) ^ (1 - 8 * δ) ≤ (T₀ : ℝ) ^ 2 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hT₀1 : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀_pos
        calc (n : ℝ) ^ (1 - 8 * δ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le hn1 (by linarith)
          _ = (n : ℝ) := rpow_one _
          _ ≤ (T₀ : ℝ) := hn_le
          _ ≤ (T₀ : ℝ) ^ 2 := by nlinarith
      have hsqrt_le : √((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ)) ≤ (T₀ : ℝ) * √(T : ℝ) := by
        calc √((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ))
            ≤ √((T₀ : ℝ) ^ 2 * (T : ℝ)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg T))
          _ = (T₀ : ℝ) * √(T : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg T₀)]
      calc c * min ((T : ℝ) / log (T : ℝ)) (√((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ)))
          ≤ (1 / (4 * exp 1 * (T₀ : ℝ))) * √((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ)) :=
            mul_le_mul hc0 (min_le_right _ _) hmin_nn (by positivity)
        _ ≤ (1 / (4 * exp 1 * (T₀ : ℝ))) * ((T₀ : ℝ) * √(T : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = (1 / (4 * exp 1)) * √(T : ℝ) := by
            have hT₀ne : (T₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT₀_pos).ne'
            field_simp [hT₀ne]
        _ ≤ (1 / (2 * exp 1)) * √(T : ℝ) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [exp_pos 1]))
              (Real.sqrt_nonneg _)
    · have hT_le : (T : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT_lt.le
      have hsqrtT_le : √(T : ℝ) ≤ (T₀ : ℝ) := by
        have hT₀1 : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀_pos
        calc √(T : ℝ) ≤ √((T₀ : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (T₀ : ℝ) := Real.sqrt_sq (Nat.cast_nonneg T₀)
      have hTdiv_le : (T : ℝ) / log (T : ℝ) ≤ 2 * (T₀ : ℝ) * √(T : ℝ) := by
        have h1 : (T : ℝ) / log (T : ℝ) ≤ 2 * (T : ℝ) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have h2 : (T : ℝ) = √(T : ℝ) * √(T : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg T)).symm
        calc (T : ℝ) / log (T : ℝ) ≤ 2 * (√(T : ℝ) * √(T : ℝ)) := by rw [← h2]; exact h1
          _ ≤ 2 * ((T₀ : ℝ) * √(T : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsqrtT_le (Real.sqrt_nonneg _)) (by norm_num)
          _ = 2 * (T₀ : ℝ) * √(T : ℝ) := by ring
      calc c * min ((T : ℝ) / log (T : ℝ)) (√((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ)))
          ≤ (1 / (4 * exp 1 * (T₀ : ℝ))) * ((T : ℝ) / log (T : ℝ)) :=
            mul_le_mul hc0 (min_le_left _ _) hmin_nn (by positivity)
        _ ≤ (1 / (4 * exp 1 * (T₀ : ℝ))) * (2 * (T₀ : ℝ) * √(T : ℝ)) :=
            mul_le_mul_of_nonneg_left hTdiv_le (by positivity)
        _ = (1 / (2 * exp 1)) * √(T : ℝ) := by
            have hT₀ne : (T₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT₀_pos).ne'
            field_simp [hT₀ne]; ring
  · push Not at hsmall
    obtain ⟨h2Kn, hT₀T⟩ := hsmall
    by_cases hnT : n ≤ T
    · -- Case 1: `T ≥ n`
      obtain ⟨Ω, hFin, μ, R, hR, hLB⟩ := lower_bound_case1 hδ0 hK2 hKδ h2Kn hnT
      refine ⟨Ω, hFin, μ, R, hR, fun alg halg ↦ le_trans ?_ (hLB alg halg)⟩
      have hc1 : c ≤ δ / (614400 * (K : ℝ)) := by
        have h1 : c ≤ δ / (1228800 * (K : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
        refine h1.trans (div_le_div_of_nonneg_left hδ0.le (by positivity) ?_)
        have : (0 : ℝ) < (K : ℝ) := by positivity
        linarith
      have hpow_le : √((n : ℝ) ^ (1 - 8 * δ) * (T : ℝ)) ≤
          (n : ℝ) ^ (1 / 2 - 2 * δ) * √(T : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        rw [Real.sqrt_mul (by positivity), sqrt_eq_rpow, ← rpow_mul (Nat.cast_nonneg n)]
        refine mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_exponent_le hn1 (by linarith)) (Real.sqrt_nonneg _)
      exact (mul_le_mul hc1 (min_le_right _ _) hmin_nn (by positivity)).trans
        (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    · push Not at hnT
      by_cases hmid : (n : ℝ) ^ (1 - 2 * δ) ≤ (T : ℝ)
      · -- Case 2: `n^{1 - 2δ} ≤ T < n`
        obtain ⟨Ω, hFin, μ, R, hR, hLB⟩ := lower_bound_case2 hδ0 hK2 hKδ h2Kn hT_pos hnT hmid
        refine ⟨Ω, hFin, μ, R, hR, fun alg halg ↦ le_trans ?_ (hLB alg halg)⟩
        have hc2 : c ≤ δ / (1228800 * (K : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
        exact mul_le_mul hc2 (min_le_right _ _) hmin_nn (by positivity)
      · -- Case 3: `T < n^{1 - 2δ}`
        push Not at hmid
        have hT_ge_2K : 2 * K ≤ T := le_trans hT₀_ge_2K hT₀T
        have hT_ge_pow : (4 * (K : ℝ)) ^ (1 / δ) ≤ (T : ℝ) :=
          (Nat.le_ceil _).trans (by
            exact_mod_cast le_trans (le_max_right (2 * K) ⌈(4 * (K : ℝ)) ^ (1 / δ)⌉₊) hT₀T)
        obtain ⟨Ω, hFin, μ, R, hR, hLB⟩ :=
          lower_bound_case3 hδ0 hδ8 hK2 hKδ h2Kn hT_ge_2K hT_ge_pow hmid
        refine ⟨Ω, hFin, μ, R, hR, fun alg halg ↦ le_trans ?_ (hLB alg halg)⟩
        have hc3 : c ≤ 1 / (460800 * (K : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
        exact mul_le_mul hc3 (min_le_left _ _) hmin_nn (by positivity)

end MainTheorem

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete 2-player, 2-infoset, 3-action extensive-form game where each `(player, infoset)`
pair occurs at a unique tree node and terminal payoffs take distinct values in `[0, 1]`,
jointly witnessing `IsUnitBoundedEFG` and `PerfectRecall` for `lem:efg-mwu` and `cor:efg`. -/
private noncomputable def witnessEFG :
    ExtensiveTree (Fin 2) (fun _ ↦ Fin 2) (fun _ _ ↦ Fin 3) :=
  ExtensiveTree.decision 0 0 fun a ↦
    match a with
    | ⟨0, _⟩ => ExtensiveTree.decision 0 1 fun b ↦
        ExtensiveTree.leaf fun p ↦ if p = 0 then (b.1 : ℝ) / 2 else 1 - (b.1 : ℝ) / 2
    | ⟨1, _⟩ => ExtensiveTree.decision 1 0 fun b ↦
        ExtensiveTree.leaf fun p ↦ if p = 0 then 1 - (b.1 : ℝ) / 2 else (b.1 : ℝ) / 2
    | ⟨_ + 2, _⟩ => ExtensiveTree.decision 1 1 fun b ↦
        ExtensiveTree.leaf fun p ↦ if p = 0 then (b.1 : ℝ) / 4 else 1 - (b.1 : ℝ) / 4

/-- Unconditional non-degenerate witness for `IsUnitBoundedEFG` and `∀ i, T.PerfectRecall i`
with `m = 2`, `Φ = 2`, `n = 3` (all hypotheses of Corollary 5 `exists_efg_ptas_nfce` and
Lemma `lem:efg-mwu` `exists_efg_mwu_polytime_sampler`). -/
theorem nondegenerate_efg_witness :
    ∃ T : ExtensiveTree (Fin 2) (fun _ ↦ Fin 2) (fun _ _ ↦ Fin 3),
      IsUnitBoundedEFG T ∧ (∀ i, T.PerfectRecall i) ∧
      ∃ s₁ s₂ : ∀ i : Fin 2, PureStrategy (fun _ ↦ Fin 2) (fun _ _ ↦ Fin 3) i,
        T.evalPure s₁ 0 ≠ T.evalPure s₂ 0 := by
  refine ⟨witnessEFG, ?_, ?_, ?_⟩
  · intro z p
    dsimp only [witnessEFG] at z ⊢
    cases z with
    | decision a z1 =>
        fin_cases a
        · cases z1 with
          | decision b z2 =>
              cases z2 with
              | leaf => fin_cases b <;> fin_cases p <;> simp <;> norm_num
        · cases z1 with
          | decision b z2 =>
              cases z2 with
              | leaf => fin_cases b <;> fin_cases p <;> simp <;> norm_num
        · cases z1 with
          | decision b z2 =>
              cases z2 with
              | leaf => fin_cases b <;> fin_cases p <;> simp <;> norm_num
  · have huniq : ∀ (i h : Fin 2) (v : Node witnessEFG),
        v.IsDecisionOf i h →
          v.playerSeq i = match i, h with
            | ⟨0, _⟩, ⟨0, _⟩ => []
            | ⟨0, _⟩, ⟨1, _⟩ => [⟨0, 0⟩]
            | ⟨1, _⟩, ⟨0, _⟩ => []
            | ⟨1, _⟩, ⟨1, _⟩ => [] := by
      intro i h v hv
      cases v with
      | here => fin_cases i <;> fin_cases h <;> simp [witnessEFG] at hv ⊢
      | decision a v' =>
          fin_cases a
          · cases v' with
            | here => fin_cases i <;> fin_cases h <;> simp [witnessEFG] at hv ⊢
            | decision b v'' => cases v'' with | here => simp [witnessEFG] at hv
          · cases v' with
            | here => fin_cases i <;> fin_cases h <;> simp [witnessEFG] at hv ⊢
            | decision b v'' => cases v'' with | here => simp [witnessEFG] at hv
          · cases v' with
            | here => fin_cases i <;> fin_cases h <;> simp [witnessEFG] at hv ⊢
            | decision b v'' => cases v'' with | here => simp [witnessEFG] at hv
    intro i h v₁ v₂ hv₁ hv₂
    rw [huniq i h v₁ hv₁, huniq i h v₂ hv₂]
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, ?_⟩
    simp [witnessEFG, ExtensiveTree.evalPure_decision, ExtensiveTree.evalPure_leaf]
    norm_num

/-- Unconditional non-degenerate 2-player 3-action Rock-Paper-Scissors game (`IsUnitBounded`)
paired with causal MWU (`mwuProb 1`), jointly inhabiting `cor:uncouple`, `cor:query`,
`cor:communication`, `cor:computational-CE`, and `thm:lower-oblivious`. -/
theorem nondegenerate_rps_witness :
    ∃ (G : NormalFormGame (Fin 2) (fun _ ↦ Fin 3)),
      G.IsUnitBounded ∧
      IsCausalOnlineAlg 1 (mwuProb (ι := Fin 3) 1) ∧
      ∃ s₁ s₂ : ∀ _ : Fin 2, Fin 3, G.utility 0 s₁ ≠ G.utility 0 s₂ := by
  let G : NormalFormGame (Fin 2) (fun _ ↦ Fin 3) :=
    { utility := fun i s ↦
        let a := if i = 0 then (s 0).1 else (s 1).1
        let b := if i = 0 then (s 1).1 else (s 0).1
        if a = b then 1 / 2 else if (a + 1) % 3 = b then 0 else 1 }
  refine ⟨G, ?_, mwuProb_isCausalOnlineAlg 1 1, fun _ ↦ 0, fun i ↦ if i = 0 then 0 else 1, ?_⟩
  · rw [NormalFormGame.isUnitBounded_iff]
    intro i s; dsimp only [G]; split_ifs <;> norm_num
  · simp [G]

/-- Unconditional non-degenerate witness for `IsTwoCoinAlg` (`H = 3`, uniform `(1/3, 1/3, 1/3)`),
jointly inhabiting `lem:tech-opt`, `lem:tech-algo`, and `lem:tech`. -/
theorem nondegenerate_twoCoinAlg_witness :
    ∃ alg : (Fin 3 → Bool × Bool) → Fin 3 → Fin 3 → ℝ,
      IsTwoCoinAlg alg ∧ alg (fun _ ↦ (true, false)) 0 0 = 1 / 3 := by
  refine ⟨fun _ _ _ ↦ 1 / 3, {
    nonneg := fun _ _ _ ↦ by norm_num
    sum_eq_one := fun _ _ ↦ by rw [Fin.sum_univ_three]; norm_num
    causal := fun _ _ _ _ ↦ rfl
  }, rfl⟩

end Witnesses

end

end Papers.arxiv_2310_19647

