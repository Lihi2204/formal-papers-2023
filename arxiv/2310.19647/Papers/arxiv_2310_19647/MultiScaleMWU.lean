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

public import CslibFrontier.MachineLearning.OnlineLearning.SwapRegret
public import Papers.arxiv_2310_19647.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Scale MWU and Fast Uncoupled Dynamics for Correlated Equilibria

This module formalizes Section 3 (Multi-scale MWU, `algo:multi`, `thm:multi-scale`) and
Corollary 1 (`cor:uncouple`, uncoupled dynamics) of Binghui Peng and Aviad Rubinstein,
*Fast swap regret minimization and applications to approximate correlated equilibria*
(`arXiv:2310.19647`).

## Main definitions

* `Papers.arxiv_2310_19647.multiScaleThreadProb`,
  `Papers.arxiv_2310_19647.multiScaleMWUProb`: Algorithm 2 (`algo:multi`), maintaining `2^S`
  threads of MWU at geometric meta-day scales `H^0, H^1, …, H^{2^S - 1}` and playing uniformly
  across them.
* `Papers.arxiv_2310_19647.multiScaleS`, `Papers.arxiv_2310_19647.multiScaleH`,
  `Papers.arxiv_2310_19647.multiScaleT`: integer parameter choices for target swap regret `ε`.
* `Papers.arxiv_2310_19647.fastSwapRegretAlg`, `Papers.arxiv_2310_19647.fastSwapRegretT`:
  hybrid swap-regret algorithm combining Multi-scale MWU (`ε ≥ 1 / log n`) with `Cslib`'s
  Blum–Mansour algorithm (`ε < 1 / log n`) to obtain `(log n)^{O(1/ε)}` rounds for all `n ≥ 3`
  and `ε ∈ (0, 1]`.
* `Papers.arxiv_2310_19647.uncoupledPlay`: repeated-play uncoupled dynamics driven by local
  per-player online learning algorithms (`cor:uncouple`).

## Main results

* `Papers.arxiv_2310_19647.multiScaleMWU_swapRegret_induction`: the inductive bound
  `eq:multi-scale-goal` over `T_S = H^{2^S}` days.
* `Papers.arxiv_2310_19647.multiScaleMWU_swapRegret_le_eps`,
  `Papers.arxiv_2310_19647.exists_swapRegret_alg_polylog`: Theorem 1 (`thm:multi-scale`),
  achieving `ε`-average swap regret in `(log(n) / ε)^{O(1/ε)}` days against any reward sequence
  (and hence against any strong adaptive adversary).
* `Papers.arxiv_2310_19647.exists_uncoupledDynamic_approxCE`: Corollary 1 (`cor:uncouple`),
  uncoupled dynamics converging to an `ε`-approximate correlated equilibrium in
  `(log(n))^{O(1/ε)}` iterations.
-/

public section

namespace Papers.arxiv_2310_19647

open Finset Function Real
open Cslib.GameTheory
open Cslib.MachineLearning.OnlineLearning

/-! ### Helper Summation Identities -/

private theorem sum_range_mul_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m n : ℕ) :
    ∑ t ∈ range (m * n), f t = ∑ a ∈ range m, ∑ b ∈ range n, f (a * n + b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem two_pow_clog_two_le (m : ℕ) (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hm2 : 2 ≤ m := by omega
    have hpos : 1 ≤ Nat.clog 2 m := by
      by_contra h
      have hz : Nat.clog 2 m = 0 := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) m
      rw [hz] at hle
      omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hge
      have hle : Nat.clog 2 m ≤ Nat.clog 2 m - 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
      omega
    calc 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * m := by omega

/-! ### Section 3: Algorithm 2 (`algo:multi`, Multi-Scale MWU) -/

section MultiScaleDef

variable {ι : Type*}

/-- Aggregated reward over a meta-day of length `step` starting at `base + h * step`. -/
def blockAggReward (r : ℕ → ι → ℝ) (base step h : ℕ) (i : ι) : ℝ :=
  ∑ u ∈ range step, r (base + h * step + u) i

theorem blockAggReward_eq (r : ℕ → ι → ℝ) (base step h : ℕ) (i : ι) :
    blockAggReward r base step h i = ∑ u ∈ range step, r (base + h * step + u) i := by
  rfl

/-- `blockAggReward` depends only on rounds in `[base + h * step, base + (h + 1) * step)`. -/
theorem blockAggReward_congr {r r' : ℕ → ι → ℝ} {base step h : ℕ}
    (heq : ∀ u < step, r (base + h * step + u) = r' (base + h * step + u)) :
    blockAggReward r base step h = blockAggReward r' base step h := by
  funext i
  exact sum_congr rfl fun u hu ↦ congrFun (heq u (mem_range.mp hu)) i

/-- If every single-day reward lies in `[0, B]`, then each meta-day aggregated reward lies in
`[0, step * B]`. -/
theorem blockAggReward_mem_Icc {r : ℕ → ι → ℝ} {base step h : ℕ} {B : ℝ}
    (hr : ∀ u < step, ∀ i, r (base + h * step + u) i ∈ Set.Icc (0 : ℝ) B) (i : ι) :
    blockAggReward r base step h i ∈ Set.Icc (0 : ℝ) ((step : ℝ) * B) := by
  refine ⟨sum_nonneg fun u hu ↦ (hr u (mem_range.mp hu) i).1, ?_⟩
  calc ∑ u ∈ range step, r (base + h * step + u) i
      ≤ ∑ _u ∈ range step, B := sum_le_sum fun u hu ↦ (hr u (mem_range.mp hu) i).2
    _ = (step : ℝ) * B := by rw [sum_const, card_range, nsmul_eq_mul]

variable [Fintype ι]

/-- Thread `k` (`0 ≤ k < 2^S`) of Multi-scale MWU (`algo:multi`): restarts every `H^(k+1)` days,
groups `H^k` consecutive days into one meta-day, and runs tuned `H`-step MWU with reward bound
`H^k * B`. -/
noncomputable def multiScaleThreadProb (H : ℕ) (B : ℝ) (k : ℕ) (r : ℕ → ι → ℝ) (t : ℕ)
    (i : ι) : ℝ :=
  let blockLen := H ^ (k + 1)
  let metaLen := H ^ k
  let base := (t / blockLen) * blockLen
  let h := (t % blockLen) / metaLen
  mwuProb (mwuTunedRate (Fintype.card ι) H (((metaLen : ℕ) : ℝ) * B))
    (blockAggReward r base metaLen) h i

/-- **Algorithm 2 (`algo:multi`, Multi-scale MWU)**: plays the uniform mixture of the `2^S`
threads `multiScaleThreadProb H B k` (`k ∈ Fin (2^S)`). -/
noncomputable def multiScaleMWUProb (H S : ℕ) (B : ℝ) (r : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  ((2 : ℝ) ^ S)⁻¹ * ∑ k ∈ range (2 ^ S), multiScaleThreadProb H B k r t i

theorem multiScaleThreadProb_eq (H : ℕ) (B : ℝ) (k : ℕ) (r : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    multiScaleThreadProb H B k r t i =
      mwuProb (mwuTunedRate (Fintype.card ι) H (((H ^ k : ℕ) : ℝ) * B))
        (blockAggReward r ((t / H ^ (k + 1)) * H ^ (k + 1)) (H ^ k))
        ((t % H ^ (k + 1)) / H ^ k) i := by
  rfl

theorem multiScaleMWUProb_eq (H S : ℕ) (B : ℝ) (r : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    multiScaleMWUProb H S B r t i =
      ((2 : ℝ) ^ S)⁻¹ * ∑ k ∈ range (2 ^ S), multiScaleThreadProb H B k r t i := by
  rfl

theorem multiScaleThreadProb_nonneg (H : ℕ) (B : ℝ) (k : ℕ) (r : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    0 ≤ multiScaleThreadProb H B k r t i :=
  mwuProb_nonneg _ _ _ _

theorem sum_multiScaleThreadProb [Nonempty ι] (H : ℕ) (B : ℝ) (k : ℕ) (r : ℕ → ι → ℝ) (t : ℕ) :
    ∑ i, multiScaleThreadProb H B k r t i = 1 :=
  sum_mwuProb _ _ _

/-- Each thread is causal: round `t`'s strategy depends only on rewards at rounds `< t`. -/
theorem multiScaleThreadProb_congr (H : ℕ) (B : ℝ) (k : ℕ)
    {r r' : ℕ → ι → ℝ} {t : ℕ} (heq : ∀ s < t, r s = r' s) :
    multiScaleThreadProb H B k r t = multiScaleThreadProb H B k r' t := by
  funext i
  dsimp only [multiScaleThreadProb]
  have hcongr := mwuProb_congr (mwuTunedRate (Fintype.card ι) H (((H ^ k : ℕ) : ℝ) * B))
    (r := blockAggReward r (t / H ^ (k + 1) * H ^ (k + 1)) (H ^ k))
    (r' := blockAggReward r' (t / H ^ (k + 1) * H ^ (k + 1)) (H ^ k))
    (t := t % H ^ (k + 1) / H ^ k) fun h' hh' ↦ by
      refine blockAggReward_congr fun u hu ↦ heq _ ?_
      have hdiv : t / H ^ (k + 1) * H ^ (k + 1) + t % H ^ (k + 1) = t := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod t (H ^ (k + 1))
      have h1 : (h' + 1) * H ^ k ≤ (t % H ^ (k + 1) / H ^ k) * H ^ k :=
        Nat.mul_le_mul_right _ hh'
      have h2 : (t % H ^ (k + 1) / H ^ k) * H ^ k ≤ t % H ^ (k + 1) := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (t % H ^ (k + 1)) (H ^ k)
      have h3 : h' * H ^ k + u < (h' + 1) * H ^ k := by
        rw [Nat.succ_mul]
        omega
      omega
  exact congrFun hcongr i

theorem multiScaleMWUProb_nonneg (H S : ℕ) (B : ℝ) (r : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    0 ≤ multiScaleMWUProb H S B r t i := by
  unfold multiScaleMWUProb
  exact mul_nonneg (by positivity) (sum_nonneg fun k _ ↦ multiScaleThreadProb_nonneg H B k r t i)

theorem sum_multiScaleMWUProb [Nonempty ι] (H S : ℕ) (B : ℝ) (r : ℕ → ι → ℝ) (t : ℕ) :
    ∑ i, multiScaleMWUProb H S B r t i = 1 := by
  unfold multiScaleMWUProb
  rw [← mul_sum, sum_comm]
  simp only [sum_multiScaleThreadProb, sum_const, card_range, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]
  exact inv_mul_cancel₀ (by positivity)

theorem multiScaleMWUProb_congr (H S : ℕ) (B : ℝ)
    {r r' : ℕ → ι → ℝ} {t : ℕ} (heq : ∀ s < t, r s = r' s) :
    multiScaleMWUProb H S B r t = multiScaleMWUProb H S B r' t := by
  funext i
  unfold multiScaleMWUProb
  congr 1
  exact sum_congr rfl fun k _ ↦ congrFun (multiScaleThreadProb_congr H B k heq) i

/-- Multi-scale MWU is a causal online algorithm for every `H`, `S : ℕ`, and `B : ℝ`. -/
theorem multiScaleMWUProb_isCausalOnlineAlg [Nonempty ι] (H S : ℕ) (B : ℝ) :
    IsCausalOnlineAlg B (multiScaleMWUProb (ι := ι) H S B) where
  nonneg _ i := multiScaleMWUProb_nonneg H S B _ _ i
  sum_eq_one _ := sum_multiScaleMWUProb H S B _ _
  congr _ heq := multiScaleMWUProb_congr H S B heq

end MultiScaleDef

/-! ### Self-Similarity Identities and Inductive Swap-Regret Proof (`eq:multi-scale-goal`) -/

section MultiScaleProof

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum coordinate `max_{i ∈ ι} v(i)` of a vector `v : ι → ℝ` (coincides with `‖v‖_∞` for
nonnegative vectors). -/
noncomputable def vecMax (v : ι → ℝ) : ℝ :=
  univ.sup' univ_nonempty v

theorem apply_le_vecMax (v : ι → ℝ) (i : ι) : v i ≤ vecMax v :=
  le_sup' v (mem_univ i)

theorem vecMax_le_iff {v : ι → ℝ} {c : ℝ} : vecMax v ≤ c ↔ ∀ i, v i ≤ c := by
  simp only [vecMax, sup'_le_iff, mem_univ, forall_const]

omit [Nonempty ι] in
/-- Base case `S = 0`: thread `0` over `t < H` is plain tuned `H`-step MWU. -/
private theorem multiScaleThreadProb_zero_eq_mwu {H : ℕ} (B : ℝ) (r : ℕ → ι → ℝ) {t : ℕ}
    (ht : t < H) :
    multiScaleThreadProb H B 0 r t = mwuProb (mwuTunedRate (Fintype.card ι) H B) r t := by
  funext i
  simp only [multiScaleThreadProb, zero_add, pow_one, pow_zero, Nat.cast_one, one_mul,
    Nat.div_eq_of_lt ht, Nat.zero_mul, Nat.mod_eq_of_lt ht, Nat.div_one]
  have hagg : blockAggReward r 0 1 = r := by
    funext h j
    simp [blockAggReward]
  rw [hagg]

omit [Nonempty ι] in
/-- Self-similarity for lower threads `k < 2^s`: within interval `τ` of length `T_s = H^{2^s}`,
thread `k` coincides with thread `k` run on the shifted reward sequence `u ↦ r (τ * T_s + u)`. -/
private theorem multiScaleThreadProb_lower_shift {H s k : ℕ} (hH : 1 ≤ H) (hk : k < 2 ^ s)
    (B : ℝ) (r : ℕ → ι → ℝ) (τ : ℕ) (u : ℕ) :
    multiScaleThreadProb H B k r (τ * H ^ (2 ^ s) + u) =
      multiScaleThreadProb H B k (fun v ↦ r (τ * H ^ (2 ^ s) + v)) u := by
  funext i
  set Ts := H ^ (2 ^ s)
  set blk := H ^ (k + 1)
  have hblk_pos : 0 < blk := Nat.pow_pos (by omega)
  have hdiv_blk : blk ∣ Ts := Nat.pow_dvd_pow H (by omega)
  obtain ⟨q, hq⟩ := hdiv_blk
  have hmul : τ * Ts + u = blk * (τ * q) + u := by rw [hq]; ring
  have hdiv_eq : (τ * Ts + u) / blk = τ * q + u / blk := by
    rw [hmul, Nat.mul_add_div hblk_pos]
  have hmod_eq : (τ * Ts + u) % blk = u % blk := by
    rw [hmul, Nat.mul_add_mod]
  have hbase_eq : (τ * Ts + u) / blk * blk = τ * Ts + u / blk * blk := by
    rw [hdiv_eq, Nat.add_mul, hq]
    ring
  dsimp only [multiScaleThreadProb]
  change mwuProb (mwuTunedRate (Fintype.card ι) H (((H ^ k : ℕ) : ℝ) * B))
      (blockAggReward r ((τ * Ts + u) / blk * blk) (H ^ k)) ((τ * Ts + u) % blk / H ^ k) i =
    mwuProb (mwuTunedRate (Fintype.card ι) H (((H ^ k : ℕ) : ℝ) * B))
      (blockAggReward (fun v ↦ r (τ * Ts + v)) (u / blk * blk) (H ^ k)) (u % blk / H ^ k) i
  rw [hbase_eq, hmod_eq]
  have hagg : blockAggReward r (τ * Ts + u / blk * blk) (H ^ k) =
      blockAggReward (fun v ↦ r (τ * Ts + v)) (u / blk * blk) (H ^ k) := by
    funext h j
    simp only [blockAggReward, Nat.add_assoc]
  rw [hagg]

omit [Nonempty ι] in
/-- Self-similarity for upper threads `k = 2^s + k'`: within interval `τ` of length `T_s = H^{2^s}`,
thread `2^s + k'` is constant in `u < T_s` and coincides with thread `k'` at scale `T_s * B` run
on the block-aggregated sequence `R τ = ∑_{u < T_s} r (τ * T_s + u)`. -/
private theorem multiScaleThreadProb_upper_agg {H s k' : ℕ} (hH : 1 ≤ H)
    (B : ℝ) (r : ℕ → ι → ℝ) (τ : ℕ) {u : ℕ} (hu : u < H ^ (2 ^ s)) :
    multiScaleThreadProb H B (2 ^ s + k') r (τ * H ^ (2 ^ s) + u) =
      multiScaleThreadProb H (((H ^ (2 ^ s) : ℕ) : ℝ) * B) k'
        (blockAggReward r 0 (H ^ (2 ^ s))) τ := by
  funext i
  set Ts := H ^ (2 ^ s)
  have hTs_pos : 0 < Ts := Nat.pow_pos (by omega)
  have hmeta_eq : H ^ (2 ^ s + k') = Ts * H ^ k' := by rw [pow_add]
  have hblk_eq : H ^ (2 ^ s + k' + 1) = Ts * H ^ (k' + 1) := by
    rw [Nat.add_assoc, pow_add]
  have hdiv_blk : (τ * Ts + u) / (Ts * H ^ (k' + 1)) = τ / H ^ (k' + 1) := by
    have h1 : (τ * Ts + u) / Ts = τ := by
      rw [Nat.mul_comm, Nat.mul_add_div hTs_pos, Nat.div_eq_of_lt hu, add_zero]
    rw [← Nat.div_div_eq_div_mul, h1]
  have hmod_div : (τ * Ts + u) % (Ts * H ^ (k' + 1)) / (Ts * H ^ k') =
      τ % H ^ (k' + 1) / H ^ k' := by
    have hrem : (τ * Ts + u) % (Ts * H ^ (k' + 1)) = (τ % H ^ (k' + 1)) * Ts + u := by
      have hq : τ * Ts + u = (Ts * H ^ (k' + 1)) * (τ / H ^ (k' + 1)) +
          ((τ % H ^ (k' + 1)) * Ts + u) := by
        have hτ := Nat.div_add_mod τ (H ^ (k' + 1))
        calc τ * Ts + u
            = (H ^ (k' + 1) * (τ / H ^ (k' + 1)) + τ % H ^ (k' + 1)) * Ts + u := by rw [hτ]
          _ = (Ts * H ^ (k' + 1)) * (τ / H ^ (k' + 1)) + ((τ % H ^ (k' + 1)) * Ts + u) := by ring
      have hlt : (τ % H ^ (k' + 1)) * Ts + u < Ts * H ^ (k' + 1) := by
        have hlt1 : τ % H ^ (k' + 1) + 1 ≤ H ^ (k' + 1) :=
          Nat.mod_lt τ (Nat.pow_pos (by omega))
        calc (τ % H ^ (k' + 1)) * Ts + u
            < (τ % H ^ (k' + 1)) * Ts + Ts := Nat.add_lt_add_left hu _
          _ = (τ % H ^ (k' + 1) + 1) * Ts := by ring
          _ ≤ H ^ (k' + 1) * Ts := Nat.mul_le_mul_right Ts hlt1
          _ = Ts * H ^ (k' + 1) := Nat.mul_comm _ _
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hrem, ← Nat.div_div_eq_div_mul, Nat.mul_comm (τ % H ^ (k' + 1)) Ts,
      Nat.mul_add_div hTs_pos, Nat.div_eq_of_lt hu, add_zero]
  have hagg :
      blockAggReward r
        ((τ / H ^ (k' + 1)) * (Ts * H ^ (k' + 1))) (Ts * H ^ k') =
      blockAggReward (blockAggReward r 0 Ts)
        ((τ / H ^ (k' + 1)) * H ^ (k' + 1)) (H ^ k') := by
    funext h j
    simp only [blockAggReward, zero_add]
    rw [Nat.mul_comm Ts (H ^ k'), sum_range_mul_eq]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    congr 1
    ring
  have hscale : (((Ts * H ^ k' : ℕ) : ℝ)) * B = (((H ^ k' : ℕ) : ℝ)) * ((((Ts : ℕ) : ℝ)) * B) :=
    by rw [Nat.cast_mul]; ring
  dsimp only [multiScaleThreadProb]
  rw [hmeta_eq, hblk_eq, hdiv_blk, hmod_div, hagg, hscale]

/-- **Inductive Swap-Regret Bound (`eq:multi-scale-goal`)** (`arXiv:2310.19647`, §3, proof of
Theorem 1): for any `H ≥ 1`, `S : ℕ`, `B ≥ 0`, and `[0, B]`-bounded reward sequence `r`, the
total swap regret of Multi-scale MWU over `T_S = H^{2^S}` days is at most
`2^{-S} (∑_{t < T_S} max_i r_t(i) - max_i ∑_{t < T_S} r_t(i)) + 2 √(log n / H) * T_S * B`. -/
theorem multiScaleMWU_swapRegret_induction {H : ℕ} (hH : 1 ≤ H) (S : ℕ) :
    ∀ {B : ℝ} (_hB : 0 ≤ B) {r : ℕ → ι → ℝ},
      (∀ t < H ^ (2 ^ S), ∀ i, r t i ∈ Set.Icc (0 : ℝ) B) →
      swapRegret (multiScaleMWUProb H S B r) r (H ^ (2 ^ S)) ≤
        (2 : ℝ)⁻¹ ^ S *
          ((∑ t ∈ range (H ^ (2 ^ S)), vecMax (r t)) -
            vecMax (fun i ↦ ∑ t ∈ range (H ^ (2 ^ S)), r t i)) +
          2 * √(log (Fintype.card ι) / H) * ((H ^ (2 ^ S) : ℕ) : ℝ) * B := by
  induction S with
  | zero =>
    intro B hB r hr
    have hrH : ∀ t < H, ∀ i, r t i ∈ Set.Icc (0 : ℝ) B := fun t ht i ↦
      hr t (by simpa only [pow_zero, pow_one] using ht) i
    rw [swapRegret_le_iff]
    intro φ
    simp only [pow_zero, pow_one, one_mul]
    have hp_eq : ∀ t < H,
        multiScaleMWUProb H 0 B r t = mwuProb (mwuTunedRate (Fintype.card ι) H B) r t := by
      intro t ht
      funext i
      simp only [multiScaleMWUProb, pow_zero, inv_one, one_mul, range_one, sum_singleton]
      exact congrFun (multiScaleThreadProb_zero_eq_mwu B r ht) i
    have hupper : ∑ t ∈ range H, ∑ i, multiScaleMWUProb H 0 B r t i * r t (φ i) ≤
        ∑ t ∈ range H, vecMax (r t) := by
      refine sum_le_sum fun t _ ↦ ?_
      calc ∑ i, multiScaleMWUProb H 0 B r t i * r t (φ i)
          ≤ ∑ i, multiScaleMWUProb H 0 B r t i * vecMax (r t) := sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (apply_le_vecMax (r t) (φ i))
              (multiScaleMWUProb_nonneg H 0 B r t i)
        _ = vecMax (r t) := by rw [← sum_mul, sum_multiScaleMWUProb, one_mul]
    have hmwu := mwu_externalRegret_le_tuned (ι := ι) hB hH (r := r) hrH
    have hlower : vecMax (fun i ↦ ∑ t ∈ range H, r t i) -
        ∑ t ∈ range H, ∑ i, multiScaleMWUProb H 0 B r t i * r t i ≤
        2 * B * √((H : ℝ) * log (Fintype.card ι)) := by
      have hle : vecMax (fun i ↦ ∑ t ∈ range H, r t i) ≤
          (∑ t ∈ range H, ∑ i, multiScaleMWUProb H 0 B r t i * r t i) +
            2 * B * √((H : ℝ) * log (Fintype.card ι)) := by
        rw [vecMax_le_iff]
        intro iStar
        have hsum_eq : ∑ t ∈ range H, ∑ i, multiScaleMWUProb H 0 B r t i * r t i =
            ∑ t ∈ range H, ∑ i, mwuProb (mwuTunedRate (Fintype.card ι) H B) r t i * r t i :=
          sum_congr rfl fun t ht ↦ sum_congr rfl fun i _ ↦ by rw [hp_eq t (mem_range.mp ht)]
        have hi := (externalRegretAt_le_externalRegret _ r H iStar).trans hmwu
        rw [externalRegretAt_eq_sub, ← hsum_eq] at hi
        linarith
      linarith
    have hsqrt_eq : 2 * B * √((H : ℝ) * log (Fintype.card ι)) =
        2 * √(log (Fintype.card ι) / H) * (H : ℝ) * B := by
      have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
      have hLnonneg : 0 ≤ log (Fintype.card ι) :=
        log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
      rw [sqrt_mul hHpos.le, sqrt_div hLnonneg]
      have hsq : √(H : ℝ) ^ 2 = H := sq_sqrt hHpos.le
      have hsq_ne : √(H : ℝ) ≠ 0 := (sqrt_pos.mpr hHpos).ne'
      field_simp [hsq_ne]
      rw [hsq]
      ring
    rw [swapRegretAt_eq_sub]
    linarith
  | succ s ih =>
    intro B hB r hr
    set Ts := H ^ (2 ^ s) with hTs_def
    have hTs_sq : H ^ (2 ^ (s + 1)) = Ts * Ts := by
      rw [pow_succ, mul_two, pow_add]
    set R : ℕ → ι → ℝ := blockAggReward r 0 Ts
    have hR_mem : ∀ τ < Ts, ∀ i, R τ i ∈ Set.Icc (0 : ℝ) (((Ts : ℕ) : ℝ) * B) := fun τ hτ i ↦
      blockAggReward_mem_Icc (fun u hu j ↦ by
        simp only [zero_add]
        refine hr (τ * Ts + u) ?_ j
        rw [hTs_sq]
        have h1 : (τ + 1) * Ts ≤ Ts * Ts := Nat.mul_le_mul_right Ts hτ
        rw [Nat.succ_mul] at h1
        omega) i
    rw [swapRegret_le_iff]
    intro φ
    have hterm_split (t : ℕ) (i : ι) :
        multiScaleMWUProb H (s + 1) B r t i =
          (2 : ℝ)⁻¹ * multiScaleMWUProb H s B r t i +
          (2 : ℝ)⁻¹ * (((2 : ℝ) ^ s)⁻¹ *
            ∑ k' ∈ range (2 ^ s), multiScaleThreadProb H B (2 ^ s + k') r t i) := by
      simp only [multiScaleMWUProb]
      rw [pow_succ (2 : ℕ) s, mul_two (2 ^ s), sum_range_add, pow_succ (2 : ℝ) s]
      have h2 : ((2 : ℝ) ^ s * 2)⁻¹ = (2 : ℝ)⁻¹ * ((2 : ℝ) ^ s)⁻¹ := by
        rw [mul_inv, mul_comm]
      rw [h2]
      ring
    have hsplit_swap :
        swapRegretAt (multiScaleMWUProb H (s + 1) B r) r (Ts * Ts) φ =
          (2 : ℝ)⁻¹ *
            (∑ τ ∈ range Ts,
              swapRegretAt (multiScaleMWUProb H s B (fun v ↦ r (τ * Ts + v)))
                (fun v ↦ r (τ * Ts + v)) Ts φ) +
          (2 : ℝ)⁻¹ *
            swapRegretAt (multiScaleMWUProb H s (((Ts : ℕ) : ℝ) * B) R) R Ts φ := by
      rw [swapRegretAt_eq_sum_sub]
      have hrew : ∑ t ∈ range (Ts * Ts), ∑ i,
          multiScaleMWUProb H (s + 1) B r t i * (r t (φ i) - r t i) =
          (2 : ℝ)⁻¹ * (∑ t ∈ range (Ts * Ts), ∑ i,
            multiScaleMWUProb H s B r t i * (r t (φ i) - r t i)) +
          (2 : ℝ)⁻¹ * (∑ t ∈ range (Ts * Ts), ∑ i,
            (((2 : ℝ) ^ s)⁻¹ *
              ∑ k' ∈ range (2 ^ s), multiScaleThreadProb H B (2 ^ s + k') r t i) *
              (r t (φ i) - r t i)) := by
        simp_rw [hterm_split, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      rw [hrew]
      congr 1
      · congr 1
        rw [sum_range_mul_eq]
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [swapRegretAt_eq_sum_sub]
        refine sum_congr rfl fun u _ ↦ sum_congr rfl fun i _ ↦ ?_
        have hprob : multiScaleMWUProb H s B r (τ * Ts + u) i =
            multiScaleMWUProb H s B (fun v ↦ r (τ * Ts + v)) u i := by
          simp only [multiScaleMWUProb]
          congr 1
          exact sum_congr rfl fun k hk ↦
            congrFun (multiScaleThreadProb_lower_shift hH (mem_range.mp hk) B r τ u) i
        rw [hprob]
      · congr 1
        rw [sum_range_mul_eq, swapRegretAt_eq_sum_sub]
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        have hconst : ∀ u ∈ range Ts,
            ((2 : ℝ) ^ s)⁻¹ *
              ∑ k' ∈ range (2 ^ s), multiScaleThreadProb H B (2 ^ s + k') r (τ * Ts + u) i =
            multiScaleMWUProb H s (((Ts : ℕ) : ℝ) * B) R τ i := fun u hu ↦ by
          simp only [multiScaleMWUProb]
          congr 1
          exact sum_congr rfl fun k' _ ↦
            congrFun (multiScaleThreadProb_upper_agg hH B r τ (mem_range.mp hu)) i
        rw [sum_congr rfl fun u hu ↦ by rw [hconst u hu], ← mul_sum]
        congr 1
        rw [sum_sub_distrib]
        simp only [R, blockAggReward, zero_add]
    have hfirst :
        ∑ τ ∈ range Ts,
          swapRegretAt (multiScaleMWUProb H s B (fun v ↦ r (τ * Ts + v)))
            (fun v ↦ r (τ * Ts + v)) Ts φ ≤
        (2 : ℝ)⁻¹ ^ s *
          ((∑ t ∈ range (Ts * Ts), vecMax (r t)) - ∑ τ ∈ range Ts, vecMax (R τ)) +
          2 * √(log (Fintype.card ι) / H) * (Ts : ℝ) * (Ts : ℝ) * B := by
      have htau : ∀ τ ∈ range Ts,
          swapRegretAt (multiScaleMWUProb H s B (fun v ↦ r (τ * Ts + v)))
            (fun v ↦ r (τ * Ts + v)) Ts φ ≤
          (2 : ℝ)⁻¹ ^ s *
            ((∑ u ∈ range Ts, vecMax (r (τ * Ts + u))) - vecMax (R τ)) +
            2 * √(log (Fintype.card ι) / H) * (Ts : ℝ) * B := fun τ hτ ↦ by
        have hτlt := mem_range.mp hτ
        have hih := ih hB (r := fun v ↦ r (τ * Ts + v)) fun u hu j ↦ by
          refine hr (τ * Ts + u) ?_ j
          rw [hTs_sq]
          have h1 : (τ + 1) * Ts ≤ Ts * Ts := Nat.mul_le_mul_right Ts hτlt
          rw [Nat.succ_mul] at h1
          omega
        have hReq : (fun j ↦ ∑ u ∈ range Ts, r (τ * Ts + u) j) = R τ := by
          funext j
          simp [R, blockAggReward]
        rw [hReq] at hih
        exact (swapRegretAt_le_swapRegret _ _ Ts φ).trans hih
      refine (sum_le_sum htau).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
        ← sum_range_mul_eq (fun t ↦ vecMax (r t)) Ts Ts]
      ring
    have hsecond :
        swapRegretAt (multiScaleMWUProb H s (((Ts : ℕ) : ℝ) * B) R) R Ts φ ≤
          (2 : ℝ)⁻¹ ^ s *
            ((∑ τ ∈ range Ts, vecMax (R τ)) -
              vecMax (fun i ↦ ∑ t ∈ range (Ts * Ts), r t i)) +
          2 * √(log (Fintype.card ι) / H) * (Ts : ℝ) * (Ts : ℝ) * B := by
      have hih := ih (mul_nonneg (Nat.cast_nonneg Ts) hB) hR_mem
      have hRsum : (fun i ↦ ∑ τ ∈ range Ts, R τ i) =
          fun i ↦ ∑ t ∈ range (Ts * Ts), r t i := by
        funext i
        simp only [R, blockAggReward, zero_add]
        exact (sum_range_mul_eq (fun t ↦ r t i) Ts Ts).symm
      rw [hRsum] at hih
      refine ((swapRegretAt_le_swapRegret _ _ Ts φ).trans hih).trans_eq ?_
      ring
    rw [hTs_sq, hsplit_swap]
    have hcomb :
        (2 : ℝ)⁻¹ *
            (∑ τ ∈ range Ts,
              swapRegretAt (multiScaleMWUProb H s B (fun v ↦ r (τ * Ts + v)))
                (fun v ↦ r (τ * Ts + v)) Ts φ) +
          (2 : ℝ)⁻¹ *
            swapRegretAt (multiScaleMWUProb H s (((Ts : ℕ) : ℝ) * B) R) R Ts φ ≤
        (2 : ℝ)⁻¹ *
          ((2 : ℝ)⁻¹ ^ s *
            ((∑ t ∈ range (Ts * Ts), vecMax (r t)) - ∑ τ ∈ range Ts, vecMax (R τ)) +
            2 * √(log (Fintype.card ι) / H) * (Ts : ℝ) * (Ts : ℝ) * B) +
        (2 : ℝ)⁻¹ *
          ((2 : ℝ)⁻¹ ^ s *
            ((∑ τ ∈ range Ts, vecMax (R τ)) -
              vecMax (fun i ↦ ∑ t ∈ range (Ts * Ts), r t i)) +
            2 * √(log (Fintype.card ι) / H) * (Ts : ℝ) * (Ts : ℝ) * B) :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst (by norm_num))
        (mul_le_mul_of_nonneg_left hsecond (by norm_num))
    refine hcomb.trans_eq ?_
    rw [pow_succ', Nat.cast_mul]
    ring

end MultiScaleProof

/-! ### Theorem 1 (`thm:multi-scale`): Parameters and Polylogarithmic Horizon Bound -/

section Theorem1

/-- Depth parameter `S = ⌈log₂(⌈2 / ε⌉)⌉` ensuring `2^{-S} ≤ ε / 2`. -/
noncomputable def multiScaleS (ε : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (2 / ε))

/-- Block size `H = max 1 ⌈4 log(n) * 2^{2S}⌉` ensuring `2 √(log(n) / H) ≤ 2^{-S} ≤ ε / 2`. -/
noncomputable def multiScaleH (n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (4 * log n * ((2 : ℝ) ^ multiScaleS ε) ^ 2))

/-- Total horizon `T = H^{2^S}` of Multi-scale MWU. -/
noncomputable def multiScaleT (n : ℕ) (ε : ℝ) : ℕ :=
  (multiScaleH n ε) ^ (2 ^ multiScaleS ε)

theorem multiScaleH_pos (n : ℕ) (ε : ℝ) : 1 ≤ multiScaleH n ε :=
  le_max_left 1 _

theorem multiScaleT_pos (n : ℕ) (ε : ℝ) : 1 ≤ multiScaleT n ε :=
  Nat.one_le_pow _ _ (multiScaleH_pos n ε)

theorem inv_two_pow_multiScaleS_le {ε : ℝ} (hε : 0 < ε) :
    (2 : ℝ)⁻¹ ^ multiScaleS ε ≤ ε / 2 := by
  have h1 : (2 / ε : ℝ) ≤ (Nat.ceil (2 / ε) : ℕ) := Nat.le_ceil _
  have h2 : (Nat.ceil (2 / ε) : ℕ) ≤ 2 ^ multiScaleS ε :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have h3 : (2 / ε : ℝ) ≤ (2 : ℝ) ^ multiScaleS ε := h1.trans (by exact_mod_cast h2)
  rw [inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
  simpa only [inv_div] using h3

theorem two_mul_sqrt_log_div_multiScaleH_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    2 * √(log n / multiScaleH n ε) ≤ ε / 2 := by
  have hHpos : (0 : ℝ) < multiScaleH n ε := Nat.cast_pos.mpr (multiScaleH_pos n ε)
  have hHge : 4 * log n * ((2 : ℝ) ^ multiScaleS ε) ^ 2 ≤ multiScaleH n ε := by
    have hceil := Nat.le_ceil (4 * log n * ((2 : ℝ) ^ multiScaleS ε) ^ 2)
    have hmax : (Nat.ceil (4 * log n * ((2 : ℝ) ^ multiScaleS ε) ^ 2) : ℕ) ≤ multiScaleH n ε :=
      le_max_right 1 _
    exact hceil.trans (Nat.cast_le.mpr hmax)
  have hdiv : log n / multiScaleH n ε ≤ ((2 : ℝ)⁻¹ ^ multiScaleS ε / 2) ^ 2 := by
    rw [div_le_iff₀ hHpos]
    have hpow : ((2 : ℝ)⁻¹ ^ multiScaleS ε / 2) ^ 2 * (4 * ((2 : ℝ) ^ multiScaleS ε) ^ 2) = 1 := by
      have hne : (2 : ℝ) ^ multiScaleS ε ≠ 0 := by positivity
      rw [inv_pow]
      field_simp [hne]
      norm_num
    have hle : log n = log n * (((2 : ℝ)⁻¹ ^ multiScaleS ε / 2) ^ 2 *
        (4 * ((2 : ℝ) ^ multiScaleS ε) ^ 2)) := by rw [hpow, mul_one]
    calc log n
        = ((2 : ℝ)⁻¹ ^ multiScaleS ε / 2) ^ 2 *
            (4 * log n * ((2 : ℝ) ^ multiScaleS ε) ^ 2) := by linarith
      _ ≤ ((2 : ℝ)⁻¹ ^ multiScaleS ε / 2) ^ 2 * multiScaleH n ε :=
          mul_le_mul_of_nonneg_left hHge (sq_nonneg _)
  have hsqrt : √(log n / multiScaleH n ε) ≤ (2 : ℝ)⁻¹ ^ multiScaleS ε / 2 := by
    calc √(log n / multiScaleH n ε)
        ≤ √(((2 : ℝ)⁻¹ ^ multiScaleS ε / 2) ^ 2) := sqrt_le_sqrt hdiv
      _ = (2 : ℝ)⁻¹ ^ multiScaleS ε / 2 := sqrt_sq (by positivity)
  linarith [inv_two_pow_multiScaleS_le hε]

/-- **Theorem 1 (`thm:multi-scale`), explicit form**: for any finite nonempty action set `ι`
(`n = |ι|`), any `ε > 0`, and any `[0, B]`-bounded reward sequence `r` (including any strong
adaptive adversary), Multi-scale MWU achieves total swap regret at most `ε * T * B` (hence
time-averaged swap regret at most `ε * B`) over `T = multiScaleT n ε` days. -/
theorem multiScaleMWU_swapRegret_le_eps {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) {r : ℕ → ι → ℝ}
    (hr : ∀ t < multiScaleT (Fintype.card ι) ε, ∀ i, r t i ∈ Set.Icc (0 : ℝ) B) :
    swapRegret
        (multiScaleMWUProb (multiScaleH (Fintype.card ι) ε) (multiScaleS ε) B r)
        r (multiScaleT (Fintype.card ι) ε) ≤
      ε * (multiScaleT (Fintype.card ι) ε : ℝ) * B := by
  set n := Fintype.card ι
  set S := multiScaleS ε
  set H := multiScaleH n ε
  set T := multiScaleT n ε
  have hH : 1 ≤ H := multiScaleH_pos n ε
  have hbase := multiScaleMWU_swapRegret_induction (ι := ι) hH S hB hr
  have hsum_le : ∑ t ∈ range T, vecMax (r t) ≤ (T : ℝ) * B := by
    calc ∑ t ∈ range T, vecMax (r t)
        ≤ ∑ _t ∈ range T, B := sum_le_sum fun t ht ↦
          vecMax_le_iff.mpr fun i ↦ (hr t (mem_range.mp ht) i).2
      _ = (T : ℝ) * B := by rw [sum_const, card_range, nsmul_eq_mul]
  have hmax_nonneg : 0 ≤ vecMax (fun i ↦ ∑ t ∈ range T, r t i) := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    have hs : 0 ≤ ∑ t ∈ range T, r t i₀ := sum_nonneg fun t ht ↦ (hr t (mem_range.mp ht) i₀).1
    exact hs.trans (apply_le_vecMax (fun i ↦ ∑ t ∈ range T, r t i) i₀)
  have h1 : (2 : ℝ)⁻¹ ^ S *
      ((∑ t ∈ range T, vecMax (r t)) - vecMax (fun i ↦ ∑ t ∈ range T, r t i)) ≤
      (ε / 2) * (T : ℝ) * B := by
    have hdiff : (∑ t ∈ range T, vecMax (r t)) - vecMax (fun i ↦ ∑ t ∈ range T, r t i) ≤
        (T : ℝ) * B := by linarith
    have hmul1 : (2 : ℝ)⁻¹ ^ S *
        ((∑ t ∈ range T, vecMax (r t)) - vecMax (fun i ↦ ∑ t ∈ range T, r t i)) ≤
        (2 : ℝ)⁻¹ ^ S * ((T : ℝ) * B) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hmul2 : (2 : ℝ)⁻¹ ^ S * ((T : ℝ) * B) ≤ (ε / 2) * ((T : ℝ) * B) :=
      mul_le_mul_of_nonneg_right (inv_two_pow_multiScaleS_le hε) (by positivity)
    linarith
  have h2 : 2 * √(log n / H) * (T : ℝ) * B ≤ (ε / 2) * (T : ℝ) * B := by
    have hle := two_mul_sqrt_log_div_multiScaleH_le n hε
    have hTB : 0 ≤ (T : ℝ) * B := by positivity
    nlinarith
  have hTdef : H ^ (2 ^ S) = T := rfl
  rw [hTdef] at hbase
  linarith

/-- Upper bound `2^{multiScaleS ε} ≤ 6 / ε` for `ε ∈ (0, 1]`. -/
theorem two_pow_multiScaleS_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((2 : ℝ) ^ multiScaleS ε) ≤ 6 / ε := by
  set m := Nat.ceil (2 / ε)
  have hm1 : 1 ≤ m := by
    have h2 : (1 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hpow : 2 ^ Nat.clog 2 m ≤ 2 * m := two_pow_clog_two_le m hm1
  have hm_lt : (m : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1le : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have h6 : 2 * (2 / ε + 1 / ε) = 6 / ε := by ring
  calc ((2 : ℝ) ^ multiScaleS ε)
      = ((2 ^ Nat.clog 2 m : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (2 * m : ℕ) := by exact_mod_cast hpow
    _ = 2 * (m : ℝ) := by push_cast; ring
    _ ≤ 2 * (2 / ε + 1) := by linarith
    _ ≤ 2 * (2 / ε + 1 / ε) := by linarith
    _ = 6 / ε := h6

/-- Explicit polylogarithmic bound `multiScaleT n ε ≤ (160 * log n / ε^2) ^ (6 / ε)` for all
`n ≥ 2` and `ε ∈ (0, 1]`. -/
theorem multiScaleT_le_explicit {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (multiScaleT n ε : ℝ) ≤ (160 * log n / ε ^ 2) ^ (6 / ε) := by
  have hlog2 : (1 / 2 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (1 / 2 : ℝ) < log n :=
    hlog2.trans_le (log_le_log (by norm_num) (by exact_mod_cast hn))
  have h2S : ((2 : ℝ) ^ multiScaleS ε) ≤ 6 / ε := two_pow_multiScaleS_le hε0 hε1
  have hHle : (multiScaleH n ε : ℝ) ≤ 160 * log n / ε ^ 2 := by
    have h1le : (1 : ℝ) ≤ 160 * log n / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      nlinarith
    have hceil_le : (Nat.ceil (4 * log n * ((2 : ℝ) ^ multiScaleS ε) ^ 2) : ℝ) ≤
        160 * log n / ε ^ 2 := by
      have hlt := Nat.ceil_lt_add_one (a := 4 * log n * ((2 : ℝ) ^ multiScaleS ε) ^ 2)
        (by positivity)
      have hsq : ((2 : ℝ) ^ multiScaleS ε) ^ 2 ≤ (6 / ε) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2S 2
      have hterm : 4 * log n * ((2 : ℝ) ^ multiScaleS ε) ^ 2 ≤ 144 * log n / ε ^ 2 := by
        have h1 : 4 * log n * ((2 : ℝ) ^ multiScaleS ε) ^ 2 ≤ 4 * log n * (6 / ε) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have h2 : 4 * log n * (6 / ε) ^ 2 = 144 * log n / ε ^ 2 := by ring
        linarith
      have h16 : (1 : ℝ) ≤ 16 * log n / ε ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hε0)]
        nlinarith
      have hsum : 144 * log n / ε ^ 2 + 16 * log n / ε ^ 2 = 160 * log n / ε ^ 2 := by ring
      linarith
    have hmax : (multiScaleH n ε : ℝ) =
        max (1 : ℝ) (Nat.ceil (4 * log n * ((2 : ℝ) ^ multiScaleS ε) ^ 2) : ℝ) := by
      simp only [multiScaleH, Nat.cast_max, Nat.cast_one]
    rw [hmax]
    exact max_le h1le hceil_le
  have hbase_ge_one : (1 : ℝ) ≤ 160 * log n / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    nlinarith
  have h1 : (multiScaleT n ε : ℝ) = (multiScaleH n ε : ℝ) ^ ((2 ^ multiScaleS ε : ℕ) : ℝ) := by
    rw [multiScaleT, Nat.cast_pow, rpow_natCast]
  rw [h1]
  calc (multiScaleH n ε : ℝ) ^ ((2 ^ multiScaleS ε : ℕ) : ℝ)
      ≤ (160 * log n / ε ^ 2) ^ ((2 ^ multiScaleS ε : ℕ) : ℝ) :=
        rpow_le_rpow (Nat.cast_nonneg _) hHle (Nat.cast_nonneg _)
    _ ≤ (160 * log n / ε ^ 2) ^ (6 / ε) :=
        rpow_le_rpow_of_exponent_le hbase_ge_one
          (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2S)

/-- **Theorem 1 (`thm:multi-scale`, Swap regret minimization)** (`arXiv:2310.19647`, §1 & §3):
for every `n ≥ 2` and `ε ∈ (0, 1]`, there exists a causal online algorithm achieving at most
`ε`-time-averaged swap regret (total swap regret `≤ ε T`) against any `[0, 1]`-bounded reward
sequence (hence against any strong adaptive adversary) in `T ≤ (160 * log(n) / ε) ^ (160 / ε)`
days (`(log(n) / ε)^{O(1/ε)}`). -/
theorem exists_swapRegret_alg_polylog :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι], 2 ≤ Fintype.card ι →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∃ (T : ℕ) (alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ),
            1 ≤ T ∧
            (T : ℝ) ≤ (C * log (Fintype.card ι) / ε) ^ (C / ε) ∧
            IsCausalOnlineAlg 1 alg ∧
            ∀ r : ℕ → ι → ℝ, (∀ t < T, ∀ i, r t i ∈ Set.Icc (0 : ℝ) 1) →
              swapRegret (alg r) r T ≤ ε * T := by
  refine ⟨160, by norm_num, fun {ι} _ _ hn ε hε0 hε1 ↦ ?_⟩
  refine ⟨multiScaleT (Fintype.card ι) ε,
    multiScaleMWUProb (multiScaleH (Fintype.card ι) ε) (multiScaleS ε) 1,
    multiScaleT_pos _ _, ?_,
    multiScaleMWUProb_isCausalOnlineAlg _ _ _, fun r hr ↦ ?_⟩
  · have hlogn : (1 / 2 : ℝ) < log (Fintype.card ι) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < log 2).trans_le
        (log_le_log (by norm_num) (by exact_mod_cast hn))
    have hbase : (1 : ℝ) ≤ 160 * log (Fintype.card ι) / ε := by
      rw [le_div_iff₀ hε0]
      nlinarith
    have hsq : 160 * log (Fintype.card ι) / ε ^ 2 ≤ (160 * log (Fintype.card ι) / ε) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 160 * log (Fintype.card ι) := by nlinarith
      have h2 : 160 * log (Fintype.card ι) / ε ^ 2 * 1 ≤
          (160 * log (Fintype.card ι) / ε ^ 2) * (160 * log (Fintype.card ι)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (160 * log (Fintype.card ι) / ε ^ 2) * (160 * log (Fintype.card ι)) =
          (160 * log (Fintype.card ι) / ε) ^ 2 := by ring
      linarith
    calc (multiScaleT (Fintype.card ι) ε : ℝ)
        ≤ (160 * log (Fintype.card ι) / ε ^ 2) ^ (6 / ε) :=
          multiScaleT_le_explicit hn hε0 hε1
      _ ≤ ((160 * log (Fintype.card ι) / ε) ^ 2) ^ (6 / ε) :=
          rpow_le_rpow (by positivity) hsq (by positivity)
      _ = (160 * log (Fintype.card ι) / ε) ^ (12 / ε) := by
          rw [← rpow_natCast, ← rpow_mul (by positivity)]
          congr 1
          ring
      _ ≤ (160 * log (Fintype.card ι) / ε) ^ (160 / ε) :=
          rpow_le_rpow_of_exponent_le hbase (by rw [div_le_div_iff_of_pos_right hε0]; norm_num)
  · simpa only [mul_one] using multiScaleMWU_swapRegret_le_eps (ι := ι) hε0 zero_le_one hr

end Theorem1

/-! ### Hybrid `(log n)^{O(1/ε)}` Swap-Regret Algorithm & Corollary 1 (`cor:uncouple`) -/

section FastSwapAndUncoupled

/-- Blum–Mansour horizon `⌈4 n log(n) / ε^2⌉` achieving `ε`-average swap regret via
`CslibFrontier.MachineLearning.OnlineLearning.SwapRegret.blumMansour_swap_regret_le_sqrt`. -/
noncomputable def bmHorizon (n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (4 * (n : ℝ) * log n / ε ^ 2))

/-- Reward-form Blum–Mansour algorithm using `Cslib`'s `Experts.blumMansourProb` on losses
`ℓ t i = 1 - r t i`. -/
noncomputable def bmRewardProb {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ℕ)
    (r : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  Experts.blumMansourProb
    √((Fintype.card ι : ℝ) * log (Fintype.card ι) / T) (fun s j ↦ 1 - r s j) t i

theorem bmRewardProb_isCausalOnlineAlg {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (T : ℕ) :
    IsCausalOnlineAlg 1 (bmRewardProb (ι := ι) T) where
  nonneg _ i := Experts.blumMansourProb_nonneg _ _ _ i
  sum_eq_one _ := Experts.sum_blumMansourProb _ _ _
  congr _ heq := Experts.blumMansourProb_congr fun s hs ↦ by funext j; rw [heq s hs]

/-- Swap regret guarantee of `bmRewardProb`: for `n ≥ 2` and `ε ∈ (0, 1]`, over `T = bmHorizon n ε`
rounds, Blum–Mansour achieves total swap regret at most `ε * T`. -/
theorem bmRewardProb_swapRegret_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {r : ℕ → ι → ℝ} (hr : ∀ t < bmHorizon (Fintype.card ι) ε, ∀ i, r t i ∈ Set.Icc (0 : ℝ) 1) :
    swapRegret (bmRewardProb (bmHorizon (Fintype.card ι) ε) r) r (bmHorizon (Fintype.card ι) ε) ≤
      ε * (bmHorizon (Fintype.card ι) ε : ℝ) := by
  set n := Fintype.card ι
  set T := bmHorizon n ε
  have hLpos : 0 < (n : ℝ) * log n :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (log_pos (by exact_mod_cast hn))
  have hTge : 4 * (n : ℝ) * log n / ε ^ 2 ≤ T :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hT_nl : (n : ℝ) * log n ≤ T := by
    have h1 : (n : ℝ) * log n ≤ 4 * (n : ℝ) * log n / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have hsq : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact h1.trans hTge
  have hℓ : ∀ s < T, ∀ i, |1 - r s i| ≤ 1 := fun s hs i ↦ by
    rw [abs_le]
    have h := hr s hs i
    constructor <;> linarith [h.1, h.2]
  rw [swapRegret_le_iff]
  intro φ
  have hbm := Experts.blumMansour_swap_regret_le_sqrt (ι := ι) hn hT_nl hℓ φ
  have hrew : swapRegretAt (bmRewardProb T r) r T φ =
      (∑ t ∈ range T, ∑ i, bmRewardProb T r t i * (1 - r t i)) -
        (∑ t ∈ range T, ∑ i, bmRewardProb T r t i * (1 - r t (φ i))) := by
    rw [swapRegretAt_eq_sub, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew]
  have hbm' :
      ∑ t ∈ range T, ∑ i, bmRewardProb T r t i * (1 - r t i) ≤
        ∑ t ∈ range T, ∑ i, bmRewardProb T r t i * (1 - r t (φ i)) +
          2 * √((T : ℝ) * ((n : ℝ) * log n)) := hbm
  have hbound : 2 * √((T : ℝ) * ((n : ℝ) * log n)) ≤ ε * T := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), mul_pow]
    have hmul : 4 * (n : ℝ) * log n ≤ (T : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hTge
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  linarith

/-- Hybrid horizon `fastSwapRegretT n ε`: uses Multi-scale MWU when `1 / log n ≤ ε` and
Blum–Mansour when `ε < 1 / log n` (as noted in `arXiv:2310.19647` §4, line 699). -/
noncomputable def fastSwapRegretT (n : ℕ) (ε : ℝ) : ℕ :=
  if 1 / log n ≤ ε then multiScaleT n ε else bmHorizon n ε

/-- Hybrid causal swap-regret algorithm over `ι`. -/
noncomputable def fastSwapRegretAlg {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ℝ) :
    (ℕ → ι → ℝ) → ℕ → ι → ℝ :=
  if 1 / log (Fintype.card ι) ≤ ε then
    multiScaleMWUProb (multiScaleH (Fintype.card ι) ε) (multiScaleS ε) 1
  else
    bmRewardProb (bmHorizon (Fintype.card ι) ε)

theorem fastSwapRegretAlg_of_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ℝ}
    (h : 1 / log (Fintype.card ι) ≤ ε) :
    fastSwapRegretAlg (ι := ι) ε =
      multiScaleMWUProb (multiScaleH (Fintype.card ι) ε) (multiScaleS ε) 1 := by
  rw [fastSwapRegretAlg, ite_eq_left h]

theorem fastSwapRegretAlg_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ℝ}
    (h : ¬ 1 / log (Fintype.card ι) ≤ ε) :
    fastSwapRegretAlg (ι := ι) ε = bmRewardProb (bmHorizon (Fintype.card ι) ε) := by
  rw [fastSwapRegretAlg, ite_eq_right h]

theorem fastSwapRegretT_pos (n : ℕ) (ε : ℝ) : 1 ≤ fastSwapRegretT n ε := by
  unfold fastSwapRegretT
  split_ifs
  · exact multiScaleT_pos n ε
  · exact le_max_left 1 _

theorem fastSwapRegretAlg_isCausalOnlineAlg {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (ε : ℝ) :
    IsCausalOnlineAlg 1 (fastSwapRegretAlg (ι := ι) ε) := by
  unfold fastSwapRegretAlg
  split_ifs
  · exact multiScaleMWUProb_isCausalOnlineAlg _ _ _
  · exact bmRewardProb_isCausalOnlineAlg _

theorem fastSwapRegretAlg_swapRegret_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {r : ℕ → ι → ℝ}
    (hr : ∀ t < fastSwapRegretT (Fintype.card ι) ε, ∀ i, r t i ∈ Set.Icc (0 : ℝ) 1) :
    swapRegret (fastSwapRegretAlg ε r) r (fastSwapRegretT (Fintype.card ι) ε) ≤
      ε * (fastSwapRegretT (Fintype.card ι) ε : ℝ) := by
  unfold fastSwapRegretAlg fastSwapRegretT at *
  split_ifs with hreg
  · simp only [hreg, ↓reduceIte] at hr
    simpa only [mul_one] using multiScaleMWU_swapRegret_le_eps (ι := ι) hε0 zero_le_one hr
  · simp only [hreg, ↓reduceIte] at hr
    exact bmRewardProb_swapRegret_le hn hε0 hε1 hr

/-- For `x ≥ 3`, `1 / 16 ≤ log (log x)`. -/
theorem one_div_sixteen_le_log_log {x : ℝ} (hx : 3 ≤ x) : (1 / 16 : ℝ) ≤ log (log x) := by
  have h109 : (109 / 100 : ℝ) ≤ log x := by
    have hneg := Real.add_one_le_exp (-(9 / 100 : ℝ))
    rw [exp_neg, inv_eq_one_div] at hneg
    have hinv : exp (9 / 100 : ℝ) ≤ 100 / 91 := by
      have h1 : (91 / 100 : ℝ) ≤ 1 / exp (9 / 100 : ℝ) := by linarith
      rw [le_div_iff₀ (exp_pos _)] at h1
      linarith
    have hprod : exp (109 / 100 : ℝ) < 3 := by
      rw [show (109 / 100 : ℝ) = 1 + 9 / 100 by norm_num, exp_add]
      nlinarith [Real.exp_one_lt_d9, exp_pos (1 : ℝ), exp_pos (9 / 100 : ℝ)]
    have hlt := log_lt_log (exp_pos _) hprod
    rw [log_exp] at hlt
    exact hlt.le.trans (log_le_log (by norm_num) hx)
  have h16 : (1 / 16 : ℝ) ≤ log (109 / 100) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 109 / 100)
    linarith
  exact h16.trans (log_le_log (by norm_num) h109)

/-- Universal `(log n)^{O(1/ε)}` bound for `fastSwapRegretT n ε` across **all** `n ≥ 3` and
`ε ∈ (0, 1]`. -/
theorem fastSwapRegretT_le_log_pow :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 3 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        (fastSwapRegretT n ε : ℝ) ≤ (log n) ^ (C / ε) := by
  refine ⟨600, by norm_num, fun {n} hn {ε} hε0 hε1 ↦ ?_⟩
  have hloglog : (1 / 16 : ℝ) ≤ log (log n) :=
    one_div_sixteen_le_log_log (by exact_mod_cast hn)
  have hlogn_pos : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogn_gt1 : (1 : ℝ) < log n :=
    (Real.log_pos_iff hlogn_pos.le).mp (by linarith)
  unfold fastSwapRegretT
  split_ifs with hreg
  · -- Regime `ε ≥ 1 / log n`: Multi-scale MWU gives `(160 * log n / ε^2)^(6/ε) ≤ (log n)^(600/ε)`.
    have hinv_le : 1 / ε ≤ log n := by
      rw [div_le_iff₀ hε0]
      have h1 := (div_le_iff₀ hlogn_pos).mp hreg
      linarith
    have h160 : (160 : ℝ) ≤ (log n) ^ (96 : ℝ) := by
      rw [rpow_def_of_pos hlogn_pos]
      have h160_lt : (160 : ℝ) ≤ exp (6 : ℝ) := by
        have h2 := Real.exp_one_gt_d9
        have hpow : (2.7182818283 : ℝ) ^ 6 ≤ exp 6 := by
          rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) h2.le 6
        have h160_6 : (160 : ℝ) ≤ (2.7182818283 : ℝ) ^ 6 := by norm_num
        exact h160_6.trans hpow
      exact h160_lt.trans (exp_le_exp.mpr (by linarith))
    have hbase : 160 * log n / ε ^ 2 ≤ (log n) ^ (99 : ℝ) := by
      calc 160 * log n / ε ^ 2
          = 160 * log n * (1 / ε) ^ 2 := by ring
        _ ≤ (log n) ^ (96 : ℝ) * log n * (log n) ^ 2 := by
            have hsq : (1 / ε) ^ 2 ≤ (log n) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
            have hmul1 : 160 * log n ≤ (log n) ^ (96 : ℝ) * log n :=
              mul_le_mul_of_nonneg_right h160 hlogn_pos.le
            exact mul_le_mul hmul1 hsq (by positivity) (by positivity)
        _ = (log n) ^ (96 : ℝ) * (log n) ^ (1 : ℝ) * (log n) ^ ((2 : ℕ) : ℝ) := by
            rw [rpow_one, rpow_natCast]
        _ = (log n) ^ (99 : ℝ) := by
            rw [← rpow_add hlogn_pos, ← rpow_add hlogn_pos]
            norm_num
    calc (multiScaleT n ε : ℝ)
        ≤ (160 * log n / ε ^ 2) ^ (6 / ε) :=
          multiScaleT_le_explicit (by omega) hε0 hε1
      _ ≤ ((log n) ^ (99 : ℝ)) ^ (6 / ε) :=
          rpow_le_rpow (by positivity) hbase (by positivity)
      _ = (log n) ^ (594 / ε) := by
          rw [← rpow_mul hlogn_pos.le]
          congr 1
          ring
      _ ≤ (log n) ^ (600 / ε) :=
          rpow_le_rpow_of_exponent_le hlogn_gt1.le
            (by rw [div_le_div_iff_of_pos_right hε0]; norm_num)
  · -- Regime `ε < 1 / log n`: Blum–Mansour gives `O(n log n / ε^2) ≤ exp(10/ε) ≤ (log n)^(600/ε)`.
    push Not at hreg
    have hlog_lt : log n < 1 / ε := by
      have h1 := (lt_div_iff₀ hlogn_pos).mp hreg
      rw [lt_div_iff₀ hε0]
      linarith
    have hn_le : (n : ℝ) ≤ exp (1 / ε) := by
      rw [← exp_log (Nat.cast_pos.mpr (by omega : 0 < n))]
      exact exp_le_exp.mpr hlog_lt.le
    have hx_ge1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hbm_le : (bmHorizon n ε : ℝ) ≤ exp (10 / ε) := by
      have hceil_lt := Nat.ceil_lt_add_one (a := 4 * (n : ℝ) * log n / ε ^ 2) (by positivity)
      have hmax : (bmHorizon n ε : ℝ) = max (1 : ℝ) (Nat.ceil (4 * (n : ℝ) * log n / ε ^ 2) : ℝ) :=
        by simp only [bmHorizon, Nat.cast_max, Nat.cast_one]
      rw [hmax]
      refine max_le (one_le_exp (by positivity)) ?_
      have hpoly : 4 * (n : ℝ) * log n / ε ^ 2 + 1 ≤ 5 * exp (1 / ε) * (1 / ε) ^ 3 := by
        have h1 : 1 ≤ exp (1 / ε) * (1 / ε) ^ 3 := by
          have := one_le_exp (show (0 : ℝ) ≤ 1 / ε by positivity)
          have h3 : (1 : ℝ) ≤ (1 / ε) ^ 3 := one_le_pow₀ hx_ge1
          nlinarith
        have h2 : 4 * (n : ℝ) * log n / ε ^ 2 ≤ 4 * exp (1 / ε) * (1 / ε) ^ 3 := by
          have hrew : 4 * (n : ℝ) * log n / ε ^ 2 = 4 * ((n : ℝ) * log n) * (1 / ε) ^ 2 := by ring
          have hrew2 : 4 * exp (1 / ε) * (1 / ε) ^ 3 = 4 * (exp (1 / ε) * (1 / ε)) * (1 / ε) ^ 2 :=
            by ring
          rw [hrew, hrew2]
          have hprod : (n : ℝ) * log n ≤ exp (1 / ε) * (1 / ε) :=
            mul_le_mul hn_le hlog_lt.le hlogn_pos.le (exp_pos _).le
          nlinarith [sq_nonneg (1 / ε)]
        linarith
      have hcube : (1 / ε) ^ 3 ≤ exp (3 / ε) := by
        have h1 : 1 / ε ≤ exp (1 / ε) := (Real.add_one_le_exp (1 / ε)).trans' (by linarith)
        calc (1 / ε) ^ 3 ≤ (exp (1 / ε)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          _ = exp (3 / ε) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h5 : (5 : ℝ) ≤ exp (2 / ε) := by
        have h2 : (5 : ℝ) ≤ exp 2 := by
          have := Real.exp_one_gt_d9
          have hpow : (2.7182818283 : ℝ) ^ 2 ≤ exp 2 := by
            rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) this.le 2
          have h5_2 : (5 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
          exact h5_2.trans hpow
        exact h2.trans (exp_le_exp.mpr (by rw [le_div_iff₀ hε0]; linarith))
      calc (Nat.ceil (4 * (n : ℝ) * log n / ε ^ 2) : ℝ)
          ≤ 4 * (n : ℝ) * log n / ε ^ 2 + 1 := hceil_lt.le
        _ ≤ 5 * exp (1 / ε) * (1 / ε) ^ 3 := hpoly
        _ ≤ exp (2 / ε) * exp (1 / ε) * exp (3 / ε) := by
            have hmul1 : 5 * exp (1 / ε) ≤ exp (2 / ε) * exp (1 / ε) :=
              mul_le_mul_of_nonneg_right h5 (exp_pos _).le
            exact mul_le_mul hmul1 hcube (by positivity) (by positivity)
        _ = exp (6 / ε) := by rw [← exp_add, ← exp_add]; congr 1; ring
        _ ≤ exp (10 / ε) := exp_le_exp.mpr (by rw [div_le_div_iff_of_pos_right hε0]; norm_num)
    refine hbm_le.trans ?_
    rw [rpow_def_of_pos hlogn_pos]
    refine exp_le_exp.mpr ?_
    have h600 : (10 : ℝ) / ε ≤ (600 / ε) * (1 / 16) := by
      rw [show (600 / ε) * (1 / 16) = (600 / 16 : ℝ) / ε by ring,
        div_le_div_iff_of_pos_right hε0]
      norm_num
    have hmul : (600 / ε) * (1 / 16) ≤ log (log n) * (600 / ε) := by
      nlinarith [show (0 : ℝ) < 600 / ε by positivity]
    linarith

/-! ### Corollary 1 (`cor:uncouple`): Uncoupled Dynamics for Approximate Correlated Equilibria -/

/-- Repeated-play **uncoupled dynamics** (`cor:uncouple`, Footnote 3): each player `i` runs its
own causal online algorithm `alg i` fed exclusively with its own historical expected payoff
vectors `r_i(t)(a) = E_{s_{-i} ~ p_{-i, t}}[u_i(a; s_{-i})]`, never accessing other players'
utility functions. Defined recursively by `WellFounded.fix` on round `t`. -/
noncomputable def uncoupledPlay {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (G : NormalFormGame ι A)
    (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ) : ℕ → ∀ i, A i → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun t prev i ↦
    let rHist : ℕ → A i → ℝ := fun s ↦
      if hs : s < t then G.expectedUtility (prev s hs) i else 0
    alg i rHist t

/-- At round `t`, each player `i`'s strategy in `uncoupledPlay` equals `alg i` evaluated on player
`i`'s true historical expected utility sequence `s ↦ G.expectedUtility (uncoupledPlay G alg s) i`.
-/
theorem uncoupledPlay_spec {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {G : NormalFormGame ι A} (hG : G.IsUnitBounded)
    {alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ}
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) :
    ∀ t,
      (∀ i a, 0 ≤ uncoupledPlay G alg t i a) ∧
      (∀ i, ∑ a, uncoupledPlay G alg t i a = 1) ∧
      (∀ i, uncoupledPlay G alg t i =
        alg i (fun s ↦ G.expectedUtility (uncoupledPlay G alg s) i) t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hpre0 : ∀ s < t, ∀ j b, 0 ≤ uncoupledPlay G alg s j b := fun s hs ↦ (ih s hs).1
    have hpre1 : ∀ s < t, ∀ j, ∑ b, uncoupledPlay G alg s j b = 1 := fun s hs ↦ (ih s hs).2.1
    have hrMem : ∀ i, ∀ s < t, ∀ a,
        G.expectedUtility (uncoupledPlay G alg s) i a ∈ Set.Icc (0 : ℝ) 1 :=
      fun i s hs a ↦ G.expectedUtility_mem_Icc hG (hpre0 s hs) (hpre1 s hs) i a
    have heq : ∀ i, uncoupledPlay G alg t i =
        alg i (fun s ↦ G.expectedUtility (uncoupledPlay G alg s) i) t := fun i ↦ by
      have hfix : uncoupledPlay G alg t i =
          alg i (fun s ↦ if hs : s < t then
            G.expectedUtility (uncoupledPlay G alg s) i else 0) t := by
        dsimp only [uncoupledPlay]
        rw [WellFounded.fix_eq]
      rw [hfix]
      refine (halg i).congr (fun s hs a ↦ ?_) (fun s hs ↦ ?_)
      · simp only [hs, ↓reduceDIte]
        exact hrMem i s hs a
      · simp only [hs, ↓reduceDIte]
    refine ⟨fun i a ↦ ?_, fun i ↦ ?_, heq⟩
    · rw [heq i]
      exact (halg i).nonneg (hrMem i) a
    · rw [heq i]
      exact (halg i).sum_eq_one (hrMem i)

/-- **Uncoupledness property** (Footnote 3 of `arXiv:2310.19647`): player `i`'s update at round `t`
depends only on player `i`'s own utility `G.utility i` and the past strategy profiles
`p 0, …, p (t - 1)` — modifying any other player's payoff function does not alter player `i`'s
rule. -/
theorem uncoupledPlay_independent_of_other_payoffs {ι : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (G G' : NormalFormGame ι A) (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ)
    (i : ι) (hUi : G.utility i = G'.utility i) (t : ℕ)
    (hprev : ∀ s < t, uncoupledPlay G alg s = uncoupledPlay G' alg s) :
    uncoupledPlay G alg t i = uncoupledPlay G' alg t i := by
  have h1 : uncoupledPlay G alg t i =
      alg i (fun s ↦ if hs : s < t then G.expectedUtility (uncoupledPlay G alg s) i else 0) t := by
    dsimp only [uncoupledPlay]
    rw [WellFounded.fix_eq]
  have h2 : uncoupledPlay G' alg t i =
      alg i (fun s ↦ if hs : s < t then G'.expectedUtility (uncoupledPlay G' alg s) i else 0) t :=
    by
    dsimp only [uncoupledPlay]
    rw [WellFounded.fix_eq]
  rw [h1, h2]
  congr 1
  funext s a
  split_ifs with hs
  · rw [NormalFormGame.expectedUtility_eq_sum, NormalFormGame.expectedUtility_eq_sum, hprev s hs,
      hUi]
  · rfl

/-- **Corollary 1 (`cor:uncouple`, Uncoupled dynamics)** (`arXiv:2310.19647`, §1 & §4):
there exists a universal constant `C > 0` such that for any `m`-player normal-form game with
payoffs in `[0, 1]` and `n ≥ 3` actions per player, and any `ε ∈ (0, 1]`, there is an uncoupled
dynamic (`uncoupledPlay` driven by local causal per-player algorithms `alg i`) whose empirical
distribution after `T ≤ (log n)^{C / ε}` iterations is an `ε`-approximate correlated equilibrium.
-/
theorem exists_uncoupledDynamic_approxCE :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}, 3 ≤ n →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∃ (T : ℕ) (hT : 0 < T) (alg : ∀ _i : ι, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
            (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)),
            (T : ℝ) ≤ (log n) ^ (C / ε) ∧
            ∀ (G : NormalFormGame ι (fun _ ↦ Fin n)) (hG : G.IsUnitBounded),
              let hspec := uncoupledPlay_spec hG halg
              G.IsApproxCE ε
                (timeAverage (fun t ↦ productDist (hspec t).1 (hspec t).2.1) T hT) := by
  obtain ⟨C, hCpos, hCbound⟩ := fastSwapRegretT_le_log_pow
  refine ⟨C, hCpos, fun {ι} _ _ {n} hn ε hε0 hε1 ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set T := fastSwapRegretT n ε
  have hTpos : 0 < T := fastSwapRegretT_pos n ε
  refine ⟨T, hTpos, fun _ ↦ fastSwapRegretAlg ε,
    fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg ε, hCbound hn hε0 hε1, fun G hG ↦ ?_⟩
  dsimp only
  have hspec :=
    uncoupledPlay_spec hG (fun _ : ι ↦ fastSwapRegretAlg_isCausalOnlineAlg (ι := Fin n) ε)
  have hreg : ∀ i : ι,
      swapRegret (fun t ↦ uncoupledPlay G (fun _ ↦ fastSwapRegretAlg ε) t i)
        (fun t ↦ G.expectedUtility (uncoupledPlay G (fun _ ↦ fastSwapRegretAlg ε) t) i) T ≤
        ε * T := fun i ↦ by
    have hpeq : ∀ t < T,
        uncoupledPlay G (fun _ ↦ fastSwapRegretAlg ε) t i =
          fastSwapRegretAlg ε
            (fun s ↦ G.expectedUtility (uncoupledPlay G (fun _ ↦ fastSwapRegretAlg ε) s) i) t :=
      fun t _ ↦ (hspec t).2.2 i
    rw [swapRegret_congr hpeq fun _ _ ↦ rfl]
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hr : ∀ t < fastSwapRegretT (Fintype.card (Fin n)) ε, ∀ a,
        G.expectedUtility (uncoupledPlay G (fun _ ↦ fastSwapRegretAlg ε) t) i a ∈
          Set.Icc (0 : ℝ) 1 := fun t _ a ↦
      G.expectedUtility_mem_Icc hG (hspec t).1 (hspec t).2.1 i a
    have hmain := fastSwapRegretAlg_swapRegret_le (ι := Fin n) (by omega) hε0 hε1 hr
    simpa only [hcard] using hmain
  have hce := timeAverage_productDist_isApproxCE_of_swapRegret_le G
    (fun t ↦ (hspec t).1) (fun t ↦ (hspec t).2.1) hTpos hreg
  have hdiv : ε * (T : ℝ) / (T : ℝ) = ε :=
    mul_div_cancel_right₀ ε (Nat.cast_ne_zero.mpr hTpos.ne')
  simpa only [hdiv] using hce

end FastSwapAndUncoupled

end Papers.arxiv_2310_19647
