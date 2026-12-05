module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Schiefer, Justin Y. Chen, Piotr
   Indyk, Shyam Narayanan, Sandeep Silwal, Tal Wagner, "Learned Interpolation for Better
   Streaming Quantile Approximation with Worst-Case Guarantees", arXiv:2304.07652,
   https://arxiv.org/abs/2304.07652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Azuma
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2304_07652.KllSketch
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KLL Concentration Analysis and Repaired Theorem 2

This module formalizes the probabilistic analysis of the non-GK KLL sketch from Section 4 of
Schiefer, Chen, Indyk, Narayanan, Silwal, and Wagner, *"Learned Interpolation for Better Streaming
Quantile Approximation with Worst-Case Guarantees"* (`arXiv:2304.07652`, `main.tex:273-279,
405-411`):

* Sequential fair-coin process `kllCoinsPMF` over all compactions in an `L`-level KLL hierarchy,
  paired with the block reservoir sampler in `fullKllPMF`.
* General Azuma–Hoeffding martingale concentration (`kll_levels_azuma_le`,
  `kll_levels_azuma_le_of_var_le`) via `Cslib.Probability.PMF.seqProcess_abs_sub_ge_le`.
* Deterministic error bound for top fixed-capacity KLL levels (`kll_top_levels_det_le`).
* Repaired Theorem `thm:kll-analysis` for both geometric capacity schedules
  (`kll_analysis_geometric`, exponent `(2c)^{H - H'}`) and top-`s`-fixed capacity schedules
  (`kll_analysis_top_fixed`, exponent `2^{H - H'}`). Counterexamples to literal `main.tex:277`
  live in `KllCounterexamples.lean`.

## Main definitions

* `Papers.arxiv_2304_07652.Kll.totalCompactions`,
  `Papers.arxiv_2304_07652.Kll.decodeCoins`,
  `Papers.arxiv_2304_07652.Kll.kllCoinsPMF`,
  `Papers.arxiv_2304_07652.Kll.fullKllPMF`: finite coin-flip and sampler+KLL probability models.
* `Papers.arxiv_2304_07652.Kll.prefixKllErr`,
  `Papers.arxiv_2304_07652.Kll.totalPrefixErr`,
  `Papers.arxiv_2304_07652.Kll.prefixVariance`: levelwise prefix error and variance proxy.

## Main results

* `Papers.arxiv_2304_07652.Kll.kll_levels_azuma_le`: two-sided Azuma–Hoeffding bound for any
  prefix of KLL levels.
* `Papers.arxiv_2304_07652.Kll.kll_top_levels_det_le`: deterministic error bound for fixed-size
  top KLL levels (`main.tex:409`).
* `Papers.arxiv_2304_07652.Kll.kll_analysis_geometric`,
  `Papers.arxiv_2304_07652.Kll.kll_analysis_top_fixed`: repaired forms of `thm:kll-analysis`.
-/

public section

namespace Papers.arxiv_2304_07652

namespace Kll

open scoped BigOperators ENNReal

/-! ### Sequential Coin Layout and Martingale Filtration -/

/-- Cumulative number of compactions in levels `< k`. -/
@[expose] def prefixCompactions {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    prefixCompactions cap N k + if h : k < L then detCompactions cap N ⟨k, h⟩ else 0

/-- Total number of compactions across all `L` levels for input length `N`. -/
@[expose] def totalCompactions {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) : ℕ :=
  prefixCompactions cap N L

/-- Linear slot index of compaction `i` at level `l`. -/
@[expose] def coinSlot {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) (l : Fin L) (i : ℕ) : ℕ :=
  prefixCompactions cap N l.val + i

private theorem prefixCompactions_mono {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) :
    ∀ {a b : ℕ}, a ≤ b → prefixCompactions cap N a ≤ prefixCompactions cap N b := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact ih.trans (Nat.le_add_right _ _)

private theorem coinSlot_lt_prefixCompactions {L : ℕ} (cap : Fin L → ℕ) (N : ℕ)
    (l : Fin L) {i : ℕ} (hi : i < detCompactions cap N l) :
    coinSlot cap N l i < prefixCompactions cap N (l.val + 1) := by
  unfold coinSlot
  simp only [prefixCompactions, l.isLt, ↓reduceDIte, Fin.eta]
  omega

private theorem coinSlot_lt_totalCompactions {L : ℕ} (cap : Fin L → ℕ) (N : ℕ)
    (l : Fin L) {i : ℕ} (hi : i < detCompactions cap N l) :
    coinSlot cap N l i < totalCompactions cap N :=
  lt_of_lt_of_le (coinSlot_lt_prefixCompactions cap N l hi)
    (prefixCompactions_mono cap N l.isLt)

private theorem coinSlot_inj {L : ℕ} (cap : Fin L → ℕ) (N : ℕ)
    {l₁ l₂ : Fin L} {i₁ i₂ : ℕ}
    (h1 : i₁ < detCompactions cap N l₁) (h2 : i₂ < detCompactions cap N l₂)
    (heq : coinSlot cap N l₁ i₁ = coinSlot cap N l₂ i₂) :
    l₁ = l₂ ∧ i₁ = i₂ := by
  have hl : l₁ = l₂ := by
    rcases lt_trichotomy l₁.val l₂.val with hlt | heqv | hgt
    · have ha := coinSlot_lt_prefixCompactions cap N l₁ h1
      have hb : prefixCompactions cap N (l₁.val + 1) ≤ prefixCompactions cap N l₂.val :=
        prefixCompactions_mono cap N hlt
      unfold coinSlot at heq ha
      omega
    · exact Fin.ext heqv
    · have ha := coinSlot_lt_prefixCompactions cap N l₂ h2
      have hb : prefixCompactions cap N (l₂.val + 1) ≤ prefixCompactions cap N l₁.val :=
        prefixCompactions_mono cap N hgt
      unfold coinSlot at heq ha
      omega
  subst hl
  unfold coinSlot at heq
  exact ⟨rfl, by omega⟩

/-- Decode a prefix `h : Fin k → Bool` of coin flips into a per-level coin table, padding unread
future slots (`≥ k`) with `false`. -/
@[expose] def decodeCoinsPrefix {L : ℕ} (cap : Fin L → ℕ) (N k : ℕ) (h : Fin k → Bool) :
    Fin L → ℕ → Bool :=
  fun l i =>
    if _ : i < detCompactions cap N l then
      let s := coinSlot cap N l i
      if hs : s < k then h ⟨s, hs⟩ else false
    else false

/-- Decode a full vector of `totalCompactions cap N` fair coins into per-level coin tables. -/
@[expose] def decodeCoins {L : ℕ} (cap : Fin L → ℕ) (N : ℕ)
    (h : Fin (totalCompactions cap N) → Bool) : Fin L → ℕ → Bool :=
  decodeCoinsPrefix cap N (totalCompactions cap N) h

/-- Locate the unique `(l, i)` corresponding to linear compaction slot `t < prefixCompactions k`. -/
private def findSlotAux {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) :
    (k t : ℕ) → t < prefixCompactions cap N k →
      Σ' (l : Fin L), { i : ℕ // i < detCompactions cap N l ∧ coinSlot cap N l i = t }
  | 0, _, ht => absurd ht (Nat.not_lt_zero _)
  | k + 1, t, ht =>
    if hlt : t < prefixCompactions cap N k then
      findSlotAux cap N k t hlt
    else
      have hkL : k < L := by
        by_contra hnot
        simp only [prefixCompactions, hnot, ↓reduceDIte, add_zero] at ht
        exact hlt ht
      have ht' : t < prefixCompactions cap N k + detCompactions cap N ⟨k, hkL⟩ := by
        simpa only [prefixCompactions, hkL, ↓reduceDIte] using ht
      ⟨⟨k, hkL⟩, ⟨t - prefixCompactions cap N k, by omega, by unfold coinSlot; dsimp; omega⟩⟩

/-- Unique `(level, compactionIndex)` assigned to step `t < totalCompactions cap N`. -/
private def slotOf {L : ℕ} (cap : Fin L → ℕ) (N t : ℕ) (ht : t < totalCompactions cap N) :
    Σ' (l : Fin L), { i : ℕ // i < detCompactions cap N l ∧ coinSlot cap N l i = t } :=
  findSlotAux cap N L t ht

/-- Uniform distribution over `totalCompactions cap N` independent fair Boolean coins, built as
a `Cslib.Probability.PMF.seqProcess` so Azuma–Hoeffding applies directly. -/
@[expose] noncomputable def kllCoinsPMF {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) :
    PMF (Fin (totalCompactions cap N) → Bool) :=
  Cslib.Probability.PMF.seqProcess
    (fun _ _ => Cslib.Probability.PMF.uniformOfFintype Bool)
    (totalCompactions cap N)

/-- Weighted rank-error sum contributed by KLL levels `l < L'` (`0 ≤ l < L`) at base height `H₀`. -/
@[expose] noncomputable def prefixKllErr {L : ℕ} (cap : Fin L → ℕ) (H₀ : ℕ)
    (xs : List ℝ) (L' : ℕ) (coins : Fin L → ℕ → Bool) (q : ℝ) : ℝ :=
  ∑ l : Fin L,
    if l.val < L' then
      (2 : ℝ) ^ (H₀ + l.val) *
        singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins xs l.val) q
    else 0

/-- Deterministic variance proxy `∑_{l < L'} m_l * (2^{H₀ + l})²` for Azuma–Hoeffding. -/
@[expose] noncomputable def prefixVariance {L : ℕ} (cap : Fin L → ℕ) (H₀ N L' : ℕ) : ℝ :=
  ∑ l : Fin L,
    if l.val < L' then (detCompactions cap N l : ℝ) * ((2 : ℝ) ^ (H₀ + l.val)) ^ 2 else 0

theorem prefixVariance_nonneg {L : ℕ} (cap : Fin L → ℕ) (H₀ N L' : ℕ) :
    0 ≤ prefixVariance cap H₀ N L' := by
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs <;> positivity

private theorem sum_range_slots_eq {L : ℕ} (cap : Fin L → ℕ) (N : ℕ)
    (f : (l : Fin L) → ℕ → ℝ) :
    ∀ k : ℕ, k ≤ L →
      ∑ t ∈ Finset.range (prefixCompactions cap N k),
        (if ht : t < totalCompactions cap N then
          let s := slotOf cap N t ht
          f s.1 s.2.1
        else 0) =
      ∑ l : Fin L, if l.val < k then ∑ i ∈ Finset.range (detCompactions cap N l), f l i else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [prefixCompactions]
  | succ k ih =>
    intro hk
    have hkL : k < L := by omega
    have hpk : prefixCompactions cap N (k + 1) =
        prefixCompactions cap N k + detCompactions cap N ⟨k, hkL⟩ := by
      simp [prefixCompactions, hkL]
    rw [hpk, Finset.sum_range_add, ih (by omega)]
    have hblock :
        ∑ i ∈ Finset.range (detCompactions cap N ⟨k, hkL⟩),
          (if ht : prefixCompactions cap N k + i < totalCompactions cap N then
            let s := slotOf cap N (prefixCompactions cap N k + i) ht
            f s.1 s.2.1
          else 0) =
        ∑ i ∈ Finset.range (detCompactions cap N ⟨k, hkL⟩), f ⟨k, hkL⟩ i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < detCompactions cap N ⟨k, hkL⟩ := Finset.mem_range.1 hi
      have ht : prefixCompactions cap N k + i < totalCompactions cap N :=
        coinSlot_lt_totalCompactions cap N ⟨k, hkL⟩ hilt
      simp only [ht, ↓reduceDIte]
      have hinj := coinSlot_inj cap N (slotOf cap N _ ht).2.2.1 hilt
        (by rw [(slotOf cap N _ ht).2.2.2]; rfl)
      obtain ⟨hl, hi'⟩ := hinj
      exact congrArg₂ f hl hi'
    rw [hblock]
    have hsplit :
        (∑ l : Fin L,
          if l.val < k + 1 then ∑ i ∈ Finset.range (detCompactions cap N l), f l i else 0) =
        (∑ l : Fin L,
          if l.val < k then ∑ i ∈ Finset.range (detCompactions cap N l), f l i else 0) +
        (∑ i ∈ Finset.range (detCompactions cap N ⟨k, hkL⟩), f ⟨k, hkL⟩ i) := by
      have hterm : ∀ l : Fin L,
          (if l.val < k + 1 then ∑ i ∈ Finset.range (detCompactions cap N l), f l i else 0) =
          (if l.val < k then ∑ i ∈ Finset.range (detCompactions cap N l), f l i else 0) +
          (if l = ⟨k, hkL⟩ then ∑ i ∈ Finset.range (detCompactions cap N l), f l i else 0) := by
        intro l
        by_cases hlt : l.val < k
        · have hne : l ≠ ⟨k, hkL⟩ := fun h => by
            have hval : l.val = k := congrArg Fin.val h
            omega
          have hlt1 : l.val < k + 1 := by omega
          simp [hlt, hlt1, hne]
        · by_cases heq : l = ⟨k, hkL⟩
          · subst heq; simp
          · have hval : l.val ≠ k := fun h => heq (Fin.ext h)
            have hnot1 : ¬ l.val < k + 1 := by omega
            simp [hlt, hnot1, heq]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    rw [← hsplit]

/-- **General Azuma–Hoeffding bound for any prefix of KLL levels** (`L' ≤ L`):
under fair independent coin flips `kllCoinsPMF cap xs.length`, the weighted rank error summed
across levels `0, ..., L' - 1` deviates from `0` by at least `τ ≥ 0` with probability at most
`2 * exp (-τ² / (2 * prefixVariance cap H₀ xs.length L'))`. -/
theorem kll_levels_azuma_le {L : ℕ} (cap : Fin L → ℕ) (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l)
    (H₀ : ℕ) (xs : List ℝ) (L' : ℕ) (q : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((kllCoinsPMF cap xs.length).toOuterMeasure
      {h | τ ≤ |prefixKllErr cap H₀ xs L' (decodeCoins cap xs.length h) q|}).toReal ≤
      2 * Real.exp (-τ ^ 2 / (2 * prefixVariance cap H₀ xs.length L')) := by
  classical
  let N := xs.length
  let M := totalCompactions cap N
  let step : ∀ t : ℕ, (Fin t → Bool) → PMF Bool :=
    fun _ _ => Cslib.Probability.PMF.uniformOfFintype Bool
  -- Per-slot error term evaluated on a coin table.
  let slotErr : (t : ℕ) → (Fin L → ℕ → Bool) → ℝ := fun t coins =>
    if ht : t < M then
      let s := slotOf cap N t ht
      if s.1.val < L' then
        let chunk := ((levelStream cap coins xs s.1.val).drop (s.2.1 * cap s.1)).take (cap s.1)
        (2 : ℝ) ^ (H₀ + s.1.val) *
          (if Even (trueRank chunk q) then 0 else if coins s.1 s.2.1 then 1 else -1)
      else 0
    else 0
  -- Martingale `X k h = ∑_{t < k} slotErr t (decodeCoinsPrefix h)`.
  let X : ∀ k : ℕ, (Fin k → Bool) → ℝ := fun k h =>
    ∑ t ∈ Finset.range k, slotErr t (decodeCoinsPrefix cap N k h)
  -- Deterministic step width `c t`: `2 * 2^(H₀ + l)` for active slots `< L'`, else `0`.
  let c : ℕ → ℝ := fun t =>
    if ht : t < M then
      let s := slotOf cap N t ht
      if s.1.val < L' then 2 * (2 : ℝ) ^ (H₀ + s.1.val) else 0
    else 0
  -- Helper: `decodeCoinsPrefix` on `Fin.snoc h b` agrees with `decodeCoinsPrefix h` on all
  -- slots `< k`, and on all levels strictly below `(slotOf k).1`.
  have hsnoc_lt_slot : ∀ (k : ℕ) (h : Fin k → Bool) (b : Bool) (l : Fin L) (i : ℕ),
      i < detCompactions cap N l → coinSlot cap N l i < k →
        decodeCoinsPrefix cap N (k + 1) (Fin.snoc h b) l i =
          decodeCoinsPrefix cap N k h l i := by
    intro k h b l i hi hlt
    have hlt1 : coinSlot cap N l i < k + 1 := Nat.lt_succ_of_lt hlt
    unfold decodeCoinsPrefix
    simp only [hi, hlt, hlt1, ↓reduceDIte]
    have hcast : (⟨coinSlot cap N l i, hlt1⟩ : Fin (k + 1)) =
        (⟨coinSlot cap N l i, hlt⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc]
  have hsnoc_prev_lvl : ∀ (k : ℕ) (hk : k < M) (h : Fin k → Bool) (b : Bool)
      (j : Fin L), j.val < (slotOf cap N k hk).1.val →
        decodeCoinsPrefix cap N (k + 1) (Fin.snoc h b) j = decodeCoinsPrefix cap N k h j := by
    intro k hk h b j hj
    funext i
    by_cases hi : i < detCompactions cap N j
    · have hslot_lt : coinSlot cap N j i < k := by
        have h1 := coinSlot_lt_prefixCompactions cap N j hi
        have h2 : prefixCompactions cap N (j.val + 1) ≤
            prefixCompactions cap N (slotOf cap N k hk).1.val :=
          prefixCompactions_mono cap N hj
        have h3 : prefixCompactions cap N (slotOf cap N k hk).1.val ≤ k := by
          have heq := (slotOf cap N k hk).2.2.2
          unfold coinSlot at heq
          omega
        omega
      exact hsnoc_lt_slot k h b j i hi hslot_lt
    · unfold decodeCoinsPrefix
      simp only [hi, ↓reduceDIte]
  have hsnoc_prev_t : ∀ (k : ℕ) (hk : k < M) (h : Fin k → Bool) (b : Bool)
      (t : ℕ), t < k →
        slotErr t (decodeCoinsPrefix cap N (k + 1) (Fin.snoc h b)) =
          slotErr t (decodeCoinsPrefix cap N k h) := by
    intro k hk h b t htk
    have htM : t < M := lt_trans htk hk
    dsimp only [slotErr]
    simp only [htM, ↓reduceDIte]
    set s := slotOf cap N t htM
    by_cases hL' : s.1.val < L'
    · simp only [hL', ↓reduceIte]
      have hls : levelStream cap (decodeCoinsPrefix cap N (k + 1) (Fin.snoc h b)) xs s.1.val =
          levelStream cap (decodeCoinsPrefix cap N k h) xs s.1.val := by
        refine levelStream_congr_coins cap xs s.1.val fun j hj => ?_
        have hle_lvl : s.1.val ≤ (slotOf cap N k hk).1.val := by
          by_contra hgt
          push Not at hgt
          have h1 := coinSlot_lt_prefixCompactions cap N (slotOf cap N k hk).1
            (slotOf cap N k hk).2.2.1
          have h2 : prefixCompactions cap N ((slotOf cap N k hk).1.val + 1) ≤
              prefixCompactions cap N s.1.val :=
            prefixCompactions_mono cap N hgt
          have h3 := (slotOf cap N k hk).2.2.2
          have h4 := s.2.2.2
          unfold coinSlot at h1 h3 h4
          omega
        exact hsnoc_prev_lvl k hk h b j (lt_of_lt_of_le hj hle_lvl)
      have hcoin : decodeCoinsPrefix cap N (k + 1) (Fin.snoc h b) s.1 s.2.1 =
          decodeCoinsPrefix cap N k h s.1 s.2.1 :=
        hsnoc_lt_slot k h b s.1 s.2.1 s.2.2.1 (by rw [s.2.2.2]; exact htk)
      rw [hls, hcoin]
    · simp only [hL', ↓reduceIte]
  -- Martingale one-step increment formula: `X (k + 1) (Fin.snoc h b) = X k h + ...`.
  have hstep_eq : ∀ (k : ℕ) (hk : k < M) (h : Fin k → Bool) (b : Bool),
      let s := slotOf cap N k hk
      let chunk :=
        ((levelStream cap (decodeCoinsPrefix cap N k h) xs s.1.val).drop
          (s.2.1 * cap s.1)).take (cap s.1)
      X (k + 1) (Fin.snoc h b) = X k h +
        if s.1.val < L' then
          (2 : ℝ) ^ (H₀ + s.1.val) * (if Even (trueRank chunk q) then 0 else if b then 1 else -1)
        else 0 := by
    intro k hk h b
    dsimp only [X]
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      exact hsnoc_prev_t k hk h b t (Finset.mem_range.1 ht)
    · dsimp only [slotErr]
      simp only [hk, ↓reduceDIte]
      set s := slotOf cap N k hk
      by_cases hL' : s.1.val < L'
      · simp only [hL', ↓reduceIte]
        have hls : levelStream cap (decodeCoinsPrefix cap N (k + 1) (Fin.snoc h b)) xs s.1.val =
            levelStream cap (decodeCoinsPrefix cap N k h) xs s.1.val :=
          levelStream_congr_coins cap xs s.1.val fun j hj => hsnoc_prev_lvl k hk h b j hj
        have hcoin : decodeCoinsPrefix cap N (k + 1) (Fin.snoc h b) s.1 s.2.1 = b := by
          unfold decodeCoinsPrefix
          simp only [s.2.2.1, ↓reduceDIte]
          have hlt1 : coinSlot cap N s.1 s.2.1 < k + 1 := by rw [s.2.2.2]; omega
          simp only [hlt1, ↓reduceDIte]
          have hlast : (⟨coinSlot cap N s.1 s.2.1, hlt1⟩ : Fin (k + 1)) = Fin.last k :=
            Fin.ext s.2.2.2
          rw [hlast, Fin.snoc_last]
        rw [hls, hcoin]
      · simp only [hL', ↓reduceIte]
  -- Martingale mean and bounded-range conditions.
  have hmean : ∀ k, k < M → ∀ h ∈ (Cslib.Probability.PMF.seqProcess step k).support,
      ∑' b : Bool, ((step k h) b).toReal * X (k + 1) (Fin.snoc h b) = X k h := by
    intro k hk h _
    rw [tsum_fintype]
    have hunif : ∀ b : Bool, ((step k h) b).toReal = (1 : ℝ) / 2 := by
      intro b
      simp [step, Cslib.Probability.PMF.uniformOfFintype_apply]
    simp_rw [hunif, Fintype.sum_bool, hstep_eq k hk h true, hstep_eq k hk h false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> ring
  have hrange : ∀ k, k < M → ∀ h ∈ (Cslib.Probability.PMF.seqProcess step k).support,
      ∃ a b : ℝ, b - a ≤ c k ∧
        ∀ x ∈ (step k h).support, X (k + 1) (Fin.snoc h x) ∈ Set.Icc a b := by
    intro k hk h _
    set s := slotOf cap N k hk
    by_cases hL' : s.1.val < L'
    · let w : ℝ := (2 : ℝ) ^ (H₀ + s.1.val)
      refine ⟨X k h - w, X k h + w, ?_, fun x _ => ?_⟩
      · have hck : c k = 2 * w := by simp [c, hk, hL', s, w]
        rw [hck]; linarith
      · rw [hstep_eq k hk h x]
        have hL'' : (slotOf cap N k hk).1.val < L' := hL'
        simp only [hL'', ↓reduceIte]
        have hw : 0 ≤ w := by positivity
        split_ifs <;> constructor <;> linarith
    · refine ⟨X k h, X k h, ?_, fun x _ => ?_⟩
      · have hck : c k = 0 := by simp [c, hk, hL', s]
        rw [hck]; linarith
      · rw [hstep_eq k hk h x]
        have hL'' : ¬ (slotOf cap N k hk).1.val < L' := hL'
        simp only [hL'', ↓reduceIte, add_zero]
        exact ⟨le_rfl, le_rfl⟩
  -- Apply Azuma–Hoeffding!
  have hazuma := Cslib.Probability.PMF.seqProcess_abs_sub_ge_le step X c M hmean hrange hτ
  have hX0 : X 0 Fin.elim0 = 0 := by simp [X]
  -- Match `X M h` to `prefixKllErr cap H₀ xs L' (decodeCoins cap N h) q`.
  have hXM : ∀ h : Fin M → Bool,
      X M h = prefixKllErr cap H₀ xs L' (decodeCoins cap N h) q := by
    intro h
    let coins := decodeCoins cap N h
    have hsum := sum_range_slots_eq cap N (fun l i =>
      if l.val < L' then
        let chunk := ((levelStream cap coins xs l.val).drop (i * cap l)).take (cap l)
        (2 : ℝ) ^ (H₀ + l.val) *
          (if Even (trueRank chunk q) then 0 else if coins l i then 1 else -1)
      else 0) L le_rfl
    have hXM_eq : X M h =
        ∑ t ∈ Finset.range (prefixCompactions cap N L),
          if ht : t < totalCompactions cap N then
            let s := slotOf cap N t ht
            if s.1.val < L' then
              let chunk :=
                ((levelStream cap coins xs s.1.val).drop (s.2.1 * cap s.1)).take (cap s.1)
              (2 : ℝ) ^ (H₀ + s.1.val) *
                (if Even (trueRank chunk q) then 0 else if coins s.1 s.2.1 then 1 else -1)
            else 0
          else 0 := rfl
    rw [hXM_eq, hsum]
    unfold prefixKllErr
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [l.isLt, ↓reduceIte]
    split_ifs with hL'
    · rw [← Finset.mul_sum, singleLevelErr_eq_sum_chunks (cap l) (hcap l).1 (hcap l).2]
      have hlen : (levelStream cap coins xs l.val).length / cap l = detCompactions cap N l := by
        rw [levelStream_length cap hcap coins xs l.val]
        rfl
      rw [hlen]
    · simp
  -- Match `∑ t ∈ range M, c t ^ 2` to `4 * prefixVariance cap H₀ N L'`.
  have hvar : ∑ t ∈ Finset.range M, c t ^ 2 = 4 * prefixVariance cap H₀ N L' := by
    have hsum := sum_range_slots_eq cap N (fun l _ =>
      if l.val < L' then (2 * (2 : ℝ) ^ (H₀ + l.val)) ^ 2 else 0) L le_rfl
    have hsq : ∑ t ∈ Finset.range M, c t ^ 2 =
        ∑ t ∈ Finset.range (prefixCompactions cap N L),
          if ht : t < totalCompactions cap N then
            let s := slotOf cap N t ht
            if s.1.val < L' then (2 * (2 : ℝ) ^ (H₀ + s.1.val)) ^ 2 else 0
          else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htM : t < M := Finset.mem_range.1 ht
      dsimp only [c]
      simp only [htM, ↓reduceDIte]
      split_ifs <;> ring
    rw [hsq, hsum]
    unfold prefixVariance
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [l.isLt, ↓reduceIte]
    split_ifs
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · simp
  have hset : {h : Fin M → Bool |
      τ ≤ |prefixKllErr cap H₀ xs L' (decodeCoins cap N h) q|} =
      {h : Fin M → Bool | τ ≤ |X M h - X 0 Fin.elim0|} := by
    ext h
    simp [hXM h, hX0]
  rw [hset]
  refine hazuma.trans_eq ?_
  rw [hvar]
  congr 1
  have hdiv : -2 * τ ^ 2 / (4 * prefixVariance cap H₀ N L') =
      -τ ^ 2 / (2 * prefixVariance cap H₀ N L') := by
    by_cases hV : prefixVariance cap H₀ N L' = 0
    · simp [hV]
    · field_simp [hV]; ring
  rw [hdiv]

/-- Variant of `kll_levels_azuma_le` accepting any upper bound `V_bound` on `prefixVariance`
(handling the zero-variance case cleanly when `τ > 0`). -/
theorem kll_levels_azuma_le_of_var_le {L : ℕ} (cap : Fin L → ℕ)
    (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l) (H₀ : ℕ) (xs : List ℝ) (L' : ℕ) (q : ℝ)
    {V_bound τ : ℝ} (hV : prefixVariance cap H₀ xs.length L' ≤ V_bound) (hτ : 0 < τ) :
    ((kllCoinsPMF cap xs.length).toOuterMeasure
      {h | τ ≤ |prefixKllErr cap H₀ xs L' (decodeCoins cap xs.length h) q|}).toReal ≤
      2 * Real.exp (-τ ^ 2 / (2 * V_bound)) := by
  rcases eq_or_lt_of_le (prefixVariance_nonneg cap H₀ xs.length L') with hV0 | hVpos
  · -- Zero variance means `detCompactions = 0` for every level `< L'`, so error is identically `0`.
    have hzero : ∀ l : Fin L, l.val < L' → detCompactions cap xs.length l = 0 := by
      intro l hl
      have hterm_nonneg : ∀ j : Fin L,
          0 ≤ (if j.val < L' then
            (detCompactions cap xs.length j : ℝ) * ((2 : ℝ) ^ (H₀ + j.val)) ^ 2 else 0) := by
        intro j; split_ifs <;> positivity
      have hle0 : (if l.val < L' then
          (detCompactions cap xs.length l : ℝ) * ((2 : ℝ) ^ (H₀ + l.val)) ^ 2 else 0) ≤ 0 := by
        have h1 := Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ l)
        have h2 : prefixVariance cap H₀ xs.length L' = 0 := hV0.symm
        unfold prefixVariance at h2
        linarith
      simp only [hl, ↓reduceIte] at hle0
      have hpow : (0 : ℝ) < ((2 : ℝ) ^ (H₀ + l.val)) ^ 2 := by positivity
      have hcast : (detCompactions cap xs.length l : ℝ) ≤ 0 :=
        nonpos_of_mul_nonpos_left hle0 hpow
      have hnat : detCompactions cap xs.length l = 0 := by
        have : (detCompactions cap xs.length l : ℝ) = 0 := le_antisymm hcast (Nat.cast_nonneg _)
        exact_mod_cast this
      exact hnat
    have herr0 : ∀ h, prefixKllErr cap H₀ xs L' (decodeCoins cap xs.length h) q = 0 := by
      intro h
      unfold prefixKllErr
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with hl
      · rw [singleLevelErr_eq_sum_chunks (cap l) (hcap l).1 (hcap l).2]
        have hlen : (levelStream cap (decodeCoins cap xs.length h) xs l.val).length / cap l =
            0 := by
          rw [levelStream_length cap hcap _ xs l.val]
          exact hzero l hl
        simp [hlen]
      · rfl
    have hempty : {h : Fin (totalCompactions cap xs.length) → Bool |
        τ ≤ |prefixKllErr cap H₀ xs L' (decodeCoins cap xs.length h) q|} = ∅ := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, herr0 h, abs_zero, not_le]
      exact hτ
    rw [hempty]
    simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
    positivity
  · refine (kll_levels_azuma_le cap hcap H₀ xs L' q hτ.le).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hdiv : τ ^ 2 / (2 * V_bound) ≤ τ ^ 2 / (2 * prefixVariance cap H₀ xs.length L') :=
      div_le_div_of_nonneg_left (sq_nonneg τ) (by linarith) (by linarith)
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv

/-! ### Deterministic Error Bound for Fixed-Size Top KLL Levels (`main.tex:409`) -/

/-- Exact single-level deterministic bound:
`|singleLevelErr cap c ⟨[], 0⟩ xs q| ≤ xs.length / cap`. -/
theorem singleLevelErr_abs_le (cap : ℕ) (hcap : 2 ≤ cap) (heven : 2 ∣ cap)
    (c : ℕ → Bool) (xs : List ℝ) (q : ℝ) :
    |singleLevelErr cap c ⟨[], 0⟩ xs q| ≤ (xs.length / cap : ℕ) := by
  rw [singleLevelErr_eq_sum_chunks cap hcap heven c xs q]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i ∈ Finset.range (xs.length / cap),
      |(let chunk := (xs.drop (i * cap)).take cap
        if Even (trueRank chunk q) then (0 : ℝ) else if c i then 1 else -1)| ≤ 1 := by
    intro i _
    dsimp only
    split_ifs <;> norm_num
  exact (Finset.sum_le_sum h1).trans (by simp)

/-- **Deterministic top-levels error bound** (`main.tex:409`):
if levels `l ∈ [L', L)` all have capacity `≥ k` (`k > 0`) and `xs.length * 2^{H₀} ≤ n`, then the
weighted error summed over levels `L' ≤ l < L` is deterministically at most `(L - L') * n / k`. -/
theorem kll_top_levels_det_le {L : ℕ} (cap : Fin L → ℕ) (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l)
    (H₀ L' : ℕ) (xs : List ℝ) (coins : Fin L → ℕ → Bool) (q : ℝ)
    {n k : ℝ} (hk : 0 < k) (hn : (xs.length : ℝ) * (2 : ℝ) ^ H₀ ≤ n)
    (hcap_ge : ∀ l : Fin L, L' ≤ l.val → k ≤ (cap l : ℝ)) :
    |∑ l : Fin L, if L' ≤ l.val then
        (2 : ℝ) ^ (H₀ + l.val) *
          singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins xs l.val) q
      else 0| ≤ ((L - L' : ℕ) : ℝ) * (n / k) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ l : Fin L,
      |if L' ≤ l.val then
        (2 : ℝ) ^ (H₀ + l.val) *
          singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins xs l.val) q
      else 0| ≤ if L' ≤ l.val then n / k else 0 := by
    intro l
    split_ifs with hge
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (H₀ + l.val))]
      have herr := singleLevelErr_abs_le (cap l) (hcap l).1 (hcap l).2 (coins l)
        (levelStream cap coins xs l.val) q
      rw [levelStream_length cap hcap coins xs l.val] at herr
      have hdet : (detCompactions cap xs.length l : ℝ) * (cap l : ℝ) *
          (2 : ℝ) ^ (H₀ + l.val) ≤ n := by
        have hnat : detCompactions cap xs.length l * cap l * 2 ^ l.val ≤ xs.length :=
          detCompactions_mul_cap_mul_pow_le cap hcap xs.length l
        have hr : (detCompactions cap xs.length l : ℝ) * (cap l : ℝ) *
            (2 : ℝ) ^ l.val ≤ (xs.length : ℝ) := by
          exact_mod_cast hnat
        calc
          (detCompactions cap xs.length l : ℝ) * (cap l : ℝ) * (2 : ℝ) ^ (H₀ + l.val)
              = ((detCompactions cap xs.length l : ℝ) * (cap l : ℝ) * (2 : ℝ) ^ l.val) *
                  (2 : ℝ) ^ H₀ := by rw [pow_add]; ring
          _ ≤ (xs.length : ℝ) * (2 : ℝ) ^ H₀ :=
            mul_le_mul_of_nonneg_right hr (by positivity)
          _ ≤ n := hn
      have hcap_pos : (0 : ℝ) < (cap l : ℝ) := lt_of_lt_of_le hk (hcap_ge l hge)
      have hmul : (2 : ℝ) ^ (H₀ + l.val) * (detCompactions cap xs.length l : ℝ) ≤ n / k := by
        rw [le_div_iff₀ hk]
        calc
          (2 : ℝ) ^ (H₀ + l.val) * (detCompactions cap xs.length l : ℝ) * k
              ≤ (2 : ℝ) ^ (H₀ + l.val) * (detCompactions cap xs.length l : ℝ) * (cap l : ℝ) := by
                exact mul_le_mul_of_nonneg_left (hcap_ge l hge) (by positivity)
          _ = (detCompactions cap xs.length l : ℝ) * (cap l : ℝ) * (2 : ℝ) ^ (H₀ + l.val) := by
                ring
          _ ≤ n := hdet
      calc
        (2 : ℝ) ^ (H₀ + l.val) *
            |singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins xs l.val) q|
            ≤ (2 : ℝ) ^ (H₀ + l.val) * (detCompactions cap xs.length l : ℝ) :=
              mul_le_mul_of_nonneg_left herr (by positivity)
        _ ≤ n / k := hmul
    · simp
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun l : Fin L => L' ≤ l.val).card = L - L' := by
    have hbij : (Finset.univ.filter fun l : Fin L => L' ≤ l.val).card =
        ((Finset.range L).filter fun j => L' ≤ j).card := by
      refine Finset.card_bij (fun l _ => l.val) (fun l hl => ?_)
        (fun a _ b _ h => Fin.ext h) (fun j hj => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hl ⊢
        exact ⟨l.isLt, hl⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩
    rw [hbij]
    have heq : (Finset.range L).filter (fun j => L' ≤ j) = Finset.Ico L' L := by
      ext j; simp [and_comm]
    rw [heq, Nat.card_Ico]
  rw [hcard]

/-! ### Combined Sampler + KLL Distribution and Repaired Theorem `thm:kll-analysis` -/

/-- Joint outcome space of the block reservoir sampler (bottom `H''` capacity-2 levels) and the
`L` explicit KLL compactors (heights `H'', ..., H'' + L - 1`). -/
abbrev FullKllOutcome (n H'' : ℕ) {L : ℕ} (cap : Fin L → ℕ) : Type :=
  SamplerOutcome n H'' × (Fin (totalCompactions cap (n / 2 ^ H'')) → Bool)

/-- Joint probability distribution of the sampler and the `L` explicit KLL levels. -/
@[expose] noncomputable def fullKllPMF (n H'' : ℕ) {L : ℕ} (cap : Fin L → ℕ) :
    PMF (FullKllOutcome n H'' cap) :=
  (samplerPMF n H'').bind fun ω =>
    (kllCoinsPMF cap (n / 2 ^ H'')).map fun h => (ω, h)

/-- Combined error of the sampler (`h < H''`) and the first `L'` explicit KLL levels
(`H'' ≤ h < H'' + L'`). -/
@[expose] noncomputable def totalPrefixErr {L : ℕ} (cap : Fin L → ℕ) (H'' : ℕ)
    (X : List ℝ) (L' : ℕ) (ω : SamplerOutcome X.length H'')
    (h : Fin (totalCompactions cap (X.length / 2 ^ H'')) → Bool) (q : ℝ) : ℝ :=
  (samplerRank X H'' ω q - realRank X q) +
    prefixKllErr cap H'' (samplerOutput X H'' ω) L'
      (decodeCoins cap (X.length / 2 ^ H'') h) q

/-- Evaluating `prefixKllErr` when only a single level `l₀ < L'` has nonzero error. -/
theorem prefixKllErr_eq_single {L : ℕ} (cap : Fin L → ℕ) (H₀ : ℕ) (xs : List ℝ) (L' : ℕ)
    (coins : Fin L → ℕ → Bool) (q : ℝ) (l₀ : Fin L) (hl₀ : l₀.val < L')
    (hzero : ∀ l : Fin L, l ≠ l₀ → l.val < L' →
      singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins xs l.val) q = 0) :
    prefixKllErr cap H₀ xs L' coins q =
      (2 : ℝ) ^ (H₀ + l₀.val) *
        singleLevelErr (cap l₀) (coins l₀) ⟨[], 0⟩ (levelStream cap coins xs l₀.val) q := by
  unfold prefixKllErr
  rw [Finset.sum_eq_single l₀]
  · simp [hl₀]
  · intro l _ hne
    by_cases hl : l.val < L'
    · simp [hl, hzero l hne hl]
    · simp [hl]
  · intro h; exact absurd (Finset.mem_univ l₀) h

/-- Splitting the full-hierarchy weighted KLL error sum at cutoff `L'` into `prefixKllErr`
plus the top `L - L'` levels. -/
theorem sum_singleLevelErr_eq_prefix_add_top {L : ℕ} (cap : Fin L → ℕ) (H₀ : ℕ) (xs : List ℝ)
    (L' : ℕ) (coins : Fin L → ℕ → Bool) (q : ℝ) :
    (∑ l : Fin L, (2 : ℝ) ^ (H₀ + l.val) *
      singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins xs l.val) q) =
      prefixKllErr cap H₀ xs L' coins q +
      ∑ l : Fin L, if L' ≤ l.val then
        (2 : ℝ) ^ (H₀ + l.val) *
          singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins xs l.val) q
      else 0 := by
  unfold prefixKllErr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l.val < L'
  · simp [hl, not_le.2 hl]
  · simp [hl, not_lt.1 hl]

theorem totalPrefixErr_eq_add {L : ℕ} (cap : Fin L → ℕ) (H'' : ℕ)
    (X : List ℝ) (L' : ℕ) (ω : SamplerOutcome X.length H'')
    (h : Fin (totalCompactions cap (X.length / 2 ^ H'')) → Bool) (q : ℝ) :
    totalPrefixErr cap H'' X L' ω h q =
      (samplerRank X H'' ω q - realRank X q) +
        prefixKllErr cap H'' (samplerOutput X H'' ω) L'
          (decodeCoins cap (X.length / 2 ^ H'') h) q := rfl

/-- When both the sampler height `H''` and prefix length `L'` are `0`, `totalPrefixErr` is `0`. -/
theorem totalPrefixErr_eq_zero_of_zero {L : ℕ} (cap : Fin L → ℕ) {H'' L' : ℕ}
    (hH'' : H'' = 0) (hL' : L' = 0) (X : List ℝ) (ω : SamplerOutcome X.length H'')
    (h : Fin (totalCompactions cap (X.length / 2 ^ H'')) → Bool) (q : ℝ) :
    totalPrefixErr cap H'' X L' ω h q = 0 := by
  subst hH''; subst hL'
  unfold totalPrefixErr prefixKllErr
  rw [(sampler_zero_exact X ω q).2.2, sub_self, zero_add]
  simp

/-- Exact-sampler (`H'' = 0`) Azuma tail bound on `fullKllPMF`: since the block-size-1 sampler
introduces zero error, `totalPrefixErr` reduces directly to `prefixKllErr`. -/
theorem fullKll_zero_tail_le (X : List ℝ) {H'' : ℕ} (hH'' : H'' = 0) {L : ℕ}
    (cap : Fin L → ℕ) (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l) (L' : ℕ) (q : ℝ)
    {τ V_bound : ℝ} (hτ : 0 < τ)
    (hV : prefixVariance cap H'' (X.length / 2 ^ H'') L' ≤ V_bound) :
    ((fullKllPMF X.length H'' cap).toOuterMeasure
      {ωh | τ < |totalPrefixErr cap H'' X L' ωh.1 ωh.2 q|}).toReal ≤
      2 * Real.exp (-τ ^ 2 / (2 * V_bound)) := by
  subst hH''
  have hstep : ∀ ω ∈ (samplerPMF X.length 0).support, ω ∈ (Set.univ : Set _) →
      (((kllCoinsPMF cap (X.length / 2 ^ 0)).map fun h => (ω, h)).toOuterMeasure
        {ωh | τ < |totalPrefixErr cap 0 X L' ωh.1 ωh.2 q|}).toReal ≤
        2 * Real.exp (-τ ^ 2 / (2 * V_bound)) := by
    intro ω _ _
    rw [PMF.toOuterMeasure_map_apply]
    have hsr := (sampler_zero_exact X ω q).2.2
    have hsub : (fun h => (ω, h)) ⁻¹'
        {ωh | τ < |totalPrefixErr cap 0 X L' ωh.1 ωh.2 q|} ⊆
        {h | τ ≤ |prefixKllErr cap 0 (samplerOutput X 0 ω) L'
          (decodeCoins cap (X.length / 2 ^ 0) h) q|} := by
      intro h hh
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, totalPrefixErr, hsr, sub_self,
        zero_add] at hh ⊢
      exact hh.le
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
    have hlen : (samplerOutput X 0 ω).length = X.length / 2 ^ 0 := samplerOutput_length X 0 ω
    have haz := kll_levels_azuma_le_of_var_le cap hcap 0 (samplerOutput X 0 ω) L' q
      (τ := τ) (V_bound := V_bound) (by rw [hlen]; exact hV) hτ
    convert haz using 2
    rw [hlen]
  have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (samplerPMF X.length 0) (fun ω => (kllCoinsPMF cap (X.length / 2 ^ 0)).map fun h => (ω, h))
    Set.univ _ (by positivity) hstep
  have h0 : ((samplerPMF X.length 0).toOuterMeasure (Set.univᶜ)).toReal = 0 := by simp
  rw [h0, zero_add] at hb
  exact hb

/-- Combined sampler + KLL prefix tail bound via `PMF.bind` failure composition. -/
theorem fullKll_prefix_tail_le (X : List ℝ) (H'' : ℕ) {L : ℕ} (cap : Fin L → ℕ)
    (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l) (L' : ℕ) (q : ℝ)
    {τ₁ τ₂ V_bound : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 < τ₂)
    (hV : prefixVariance cap H'' (X.length / 2 ^ H'') L' ≤ V_bound) :
    ((fullKllPMF X.length H'' cap).toOuterMeasure
      {p | τ₁ + τ₂ ≤ |totalPrefixErr cap H'' X L' p.1 p.2 q|}).toReal ≤
      2 * Real.exp (-2 * τ₁ ^ 2 / ((X.length : ℝ) * (2 : ℝ) ^ H'')) +
      2 * Real.exp (-τ₂ ^ 2 / (2 * V_bound)) := by
  let pre : Set (SamplerOutcome X.length H'') :=
    {ω | |samplerRank X H'' ω q - realRank X q| < τ₁}
  let fail : Set (FullKllOutcome X.length H'' cap) :=
    {p | τ₁ + τ₂ ≤ |totalPrefixErr cap H'' X L' p.1 p.2 q|}
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (samplerPMF X.length H'')
    (fun ω => (kllCoinsPMF cap (X.length / 2 ^ H'')).map fun h => (ω, h))
    pre fail (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-τ₂ ^ 2 / (2 * V_bound)))
    (fun ω _ hpre => ?_)
  · have hcompl : preᶜ = {ω | τ₁ ≤ |samplerRank X H'' ω q - realRank X q|} := by
      ext ω; simp [pre]
    rw [hcompl] at hbind
    exact hbind.trans (add_le_add (sampler_hoeffding_le X H'' q hτ₁) le_rfl)
  · rw [PMF.toOuterMeasure_map_apply]
    have hsub : (fun h => (ω, h)) ⁻¹' fail ⊆
        {h | τ₂ ≤ |prefixKllErr cap H'' (samplerOutput X H'' ω) L'
          (decodeCoins cap (X.length / 2 ^ H'') h) q|} := by
      intro h hh
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, fail, totalPrefixErr] at hh ⊢
      have htri := abs_add_le (samplerRank X H'' ω q - realRank X q)
        (prefixKllErr cap H'' (samplerOutput X H'' ω) L'
          (decodeCoins cap (X.length / 2 ^ H'') h) q)
      have hlt : |samplerRank X H'' ω q - realRank X q| < τ₁ := hpre
      linarith
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
    have hlen : (samplerOutput X H'' ω).length = X.length / 2 ^ H'' :=
      samplerOutput_length X H'' ω
    have haz := kll_levels_azuma_le_of_var_le cap hcap H'' (samplerOutput X H'' ω) L' q
      (V_bound := V_bound) (by rw [hlen]; exact hV) hτ₂
    -- Cast `hlen` cleanly.
    convert haz using 2
    rw [hlen]

/-- Geometric tail helper: `∑_{l < L'} 1 / (2c)^(L' - l) ≤ 1 / (2c - 1)` for `c > 1/2`. -/
private theorem sum_inv_geom_le {L : ℕ} (L' : ℕ) (hL' : L' ≤ L) {r : ℝ} (hr : 1 < r) :
    ∑ l : Fin L, (if l.val < L' then (1 / r) ^ (L' - l.val) else 0) ≤ 1 / (r - 1) := by
  have h1 : ∑ l : Fin L, (if l.val < L' then (1 / r) ^ (L' - l.val) else 0) =
      ∑ j ∈ Finset.range L', (1 / r) ^ (j + 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun l _ => L' - 1 - l.val) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_range.2 (by omega)
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    · intro j hj
      have hjlt : j < L' := Finset.mem_range.1 hj
      refine ⟨⟨L' - 1 - j, by omega⟩, by simp; omega, by dsimp; omega⟩
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      congr 1; omega
  rw [h1]
  have hpull : ∑ j ∈ Finset.range L', (1 / r) ^ (j + 1) =
      (1 / r) * ∑ j ∈ Finset.range L', (1 / r) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
  rw [hpull]
  have hrpos : 0 < r := by linarith
  have hne : (1 / r : ℝ) ≠ 1 := by
    intro heq
    have : (1 : ℝ) = r := by field_simp [hrpos.ne'] at heq; linarith
    linarith
  rw [geom_sum_eq hne]
  have hsub_pos : 0 < 1 - 1 / r := by
    rw [sub_pos, div_lt_one hrpos]; exact hr
  have hnum_le : 1 - (1 / r) ^ L' ≤ 1 := by
    have : 0 ≤ (1 / r) ^ L' := by positivity
    linarith
  have hgeo_le : ((1 / r) ^ L' - 1) / (1 / r - 1) ≤ 1 / (1 - 1 / r) := by
    have heq : ((1 / r) ^ L' - 1) / (1 / r - 1) = (1 - (1 / r) ^ L') / (1 - 1 / r) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [heq]
    exact div_le_div_of_nonneg_right hnum_le hsub_pos.le
  calc
    (1 / r) * (((1 / r) ^ L' - 1) / (1 / r - 1))
        ≤ (1 / r) * (1 / (1 - 1 / r)) := mul_le_mul_of_nonneg_left hgeo_le (by positivity)
    _ = 1 / (r - 1) := by
      have hrm1 : r - 1 ≠ 0 := by linarith
      field_simp [hrpos.ne', hsub_pos.ne', hrm1]

/-- Variance upper bound for geometric capacities `cap l ≥ k * c^(H - (H'' + l))`
(`c ∈ (1/2, 1)`). -/
theorem prefixVariance_geometric_le {L : ℕ} (cap : Fin L → ℕ)
    (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l) {H H' H'' : ℕ}
    (hH'' : H'' ≤ H') (hH' : H' ≤ H) (hL : H' - H'' ≤ L)
    {n k c : ℝ} (hk : 0 < k) (hc1 : (1 : ℝ) / 2 < c) (hn : 0 ≤ n)
    {N : ℕ} (hN_le : (N : ℝ) * (2 : ℝ) ^ H'' ≤ n)
    (hcap_ge : ∀ l : Fin L, l.val < H' - H'' → k * c ^ (H - (H'' + l.val)) ≤ (cap l : ℝ)) :
    prefixVariance cap H'' N (H' - H'') ≤
      (n / k) * (2 : ℝ) ^ H / ((2 * c - 1) * (2 * c) ^ (H - H')) := by
  have hcpos : 0 < c := by linarith
  have h2c : 1 < 2 * c := by linarith
  have h2c_pos : 0 < 2 * c := by linarith
  have hterm : ∀ l : Fin L,
      (if l.val < H' - H'' then
        (detCompactions cap N l : ℝ) * ((2 : ℝ) ^ (H'' + l.val)) ^ 2 else 0) ≤
      ((n / k) * (2 : ℝ) ^ H / (2 * c) ^ (H - H')) *
        (if l.val < H' - H'' then (1 / (2 * c)) ^ ((H' - H'') - l.val) else 0) := by
    intro l
    split_ifs with hl
    · have hdet_nat : detCompactions cap N l * cap l * 2 ^ l.val ≤ N :=
        detCompactions_mul_cap_mul_pow_le cap hcap N l
      have hdet : (detCompactions cap N l : ℝ) * (cap l : ℝ) * (2 : ℝ) ^ (H'' + l.val) ≤ n := by
        have hr : (detCompactions cap N l : ℝ) * (cap l : ℝ) * (2 : ℝ) ^ l.val ≤ (N : ℝ) := by
          exact_mod_cast hdet_nat
        calc
          (detCompactions cap N l : ℝ) * (cap l : ℝ) * (2 : ℝ) ^ (H'' + l.val)
              = ((detCompactions cap N l : ℝ) * (cap l : ℝ) * (2 : ℝ) ^ l.val) *
                  (2 : ℝ) ^ H'' := by rw [pow_add]; ring
          _ ≤ (N : ℝ) * (2 : ℝ) ^ H'' := mul_le_mul_of_nonneg_right hr (by positivity)
          _ ≤ n := hN_le
      have hcap_l : k * c ^ (H - (H'' + l.val)) ≤ (cap l : ℝ) := hcap_ge l hl
      have hcap_pos : (0 : ℝ) < (cap l : ℝ) :=
        lt_of_lt_of_le (by positivity) hcap_l
      have h1 : (detCompactions cap N l : ℝ) * (2 : ℝ) ^ (H'' + l.val) ≤
          n / (k * c ^ (H - (H'' + l.val))) := by
        rw [le_div_iff₀ (by positivity)]
        calc
          (detCompactions cap N l : ℝ) * (2 : ℝ) ^ (H'' + l.val) *
              (k * c ^ (H - (H'' + l.val)))
              ≤ (detCompactions cap N l : ℝ) * (2 : ℝ) ^ (H'' + l.val) * (cap l : ℝ) :=
                mul_le_mul_of_nonneg_left hcap_l (by positivity)
          _ = (detCompactions cap N l : ℝ) * (cap l : ℝ) * (2 : ℝ) ^ (H'' + l.val) := by ring
          _ ≤ n := hdet
      have hexp_sum : (H'' + l.val) + (H - (H'' + l.val)) = H := by omega
      have hdiff_split : H - (H'' + l.val) = (H - H') + ((H' - H'') - l.val) := by omega
      have hpow_eq : (2 : ℝ) ^ (H'' + l.val) / c ^ (H - (H'' + l.val)) =
          (2 : ℝ) ^ H / (2 * c) ^ (H - H') * (1 / (2 * c)) ^ ((H' - H'') - l.val) := by
        have h2H : (2 : ℝ) ^ H = (2 : ℝ) ^ (H'' + l.val) * (2 : ℝ) ^ (H - (H'' + l.val)) := by
          rw [← pow_add, hexp_sum]
        rw [h2H, hdiff_split, pow_add, pow_add, mul_pow, one_div, inv_pow, mul_pow]
        field_simp [hcpos.ne']
        rw [← pow_add]
      calc
        (detCompactions cap N l : ℝ) * ((2 : ℝ) ^ (H'' + l.val)) ^ 2
            = ((detCompactions cap N l : ℝ) * (2 : ℝ) ^ (H'' + l.val)) *
                (2 : ℝ) ^ (H'' + l.val) := by ring
        _ ≤ (n / (k * c ^ (H - (H'' + l.val)))) * (2 : ℝ) ^ (H'' + l.val) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (n / k) * ((2 : ℝ) ^ (H'' + l.val) / c ^ (H - (H'' + l.val))) := by ring
        _ = (n / k) * (2 : ℝ) ^ H / (2 * c) ^ (H - H') *
              (1 / (2 * c)) ^ ((H' - H'') - l.val) := by rw [hpow_eq]; ring
    · simp
  unfold prefixVariance
  calc
    ∑ l : Fin L, (if l.val < H' - H'' then
        (detCompactions cap N l : ℝ) * ((2 : ℝ) ^ (H'' + l.val)) ^ 2 else 0)
        ≤ ∑ l : Fin L, ((n / k) * (2 : ℝ) ^ H / (2 * c) ^ (H - H')) *
            (if l.val < H' - H'' then (1 / (2 * c)) ^ ((H' - H'') - l.val) else 0) :=
          Finset.sum_le_sum fun l _ => hterm l
    _ = ((n / k) * (2 : ℝ) ^ H / (2 * c) ^ (H - H')) *
          ∑ l : Fin L, (if l.val < H' - H'' then (1 / (2 * c)) ^ ((H' - H'') - l.val) else 0) := by
          rw [← Finset.mul_sum]
    _ ≤ ((n / k) * (2 : ℝ) ^ H / (2 * c) ^ (H - H')) * (1 / (2 * c - 1)) := by
          refine mul_le_mul_of_nonneg_left (sum_inv_geom_le (H' - H'') hL h2c) (by positivity)
    _ = (n / k) * (2 : ℝ) ^ H / ((2 * c - 1) * (2 * c) ^ (H - H')) := by
          have hcm1 : 2 * c - 1 ≠ 0 := by linarith
          field_simp [hk.ne', h2c_pos.ne', hcm1]

/-- Variance upper bound for top-`s`-fixed + geometric-below-`H'` capacities
`cap l ≥ k * c^(H' - (H'' + l))` for `l < H' - H''`. -/
theorem prefixVariance_top_fixed_le {L : ℕ} (cap : Fin L → ℕ)
    (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l) {H H' H'' : ℕ}
    (hH'' : H'' ≤ H') (hH' : H' ≤ H) (hL : H' - H'' ≤ L)
    {n k c : ℝ} (hk : 0 < k) (hc1 : (1 : ℝ) / 2 < c) (hn : 0 ≤ n)
    {N : ℕ} (hN_le : (N : ℝ) * (2 : ℝ) ^ H'' ≤ n)
    (hcap_ge : ∀ l : Fin L, l.val < H' - H'' → k * c ^ (H' - (H'' + l.val)) ≤ (cap l : ℝ)) :
    prefixVariance cap H'' N (H' - H'') ≤
      (n / k) * (2 : ℝ) ^ H / ((2 * c - 1) * (2 : ℝ) ^ (H - H')) := by
  have hgeom := prefixVariance_geometric_le cap hcap hH'' le_rfl hL hk hc1 hn hN_le hcap_ge
  simp only [Nat.sub_self, pow_zero, mul_one] at hgeom
  refine hgeom.trans_eq ?_
  have h2H : (2 : ℝ) ^ H = (2 : ℝ) ^ H' * (2 : ℝ) ^ (H - H') := by
    rw [← pow_add, Nat.add_sub_of_le hH']
  rw [h2H]
  have h2ne : (2 : ℝ) ^ (H - H') ≠ 0 := by positivity
  have hcm1 : 2 * c - 1 ≠ 0 := by linarith
  field_simp [h2ne, hcm1]

/-- **Repaired Theorem `thm:kll-analysis` (geometric schedule, Theorem 3 in [KLL16])**
(`main.tex:273-279`):
Under geometric capacities `k_h ≥ k c^{H - h}` (`c ∈ (1/2, 1)`) and standard KLL height bound
`c₀ k 2^H ≤ n` (`c₀ > 0`), the combined rank error of the sampler (`h < H''`) and non-sampling
levels up to `H'` (`H'' ≤ h < H'`) satisfies
`Pr[|∑_{h < H'} err_h| ≥ 2 ε n]`
`≤ 2 exp(-2 c₀ ε² k 2^{H - H''}) + 2 exp(-(c₀(2c - 1)/2) ε² k² (2c)^{H - H'})`.
In particular, when `c₀ ≥ c / 64` (e.g., `c₀ = 1/2` or `c₀ = c / 4`), the first term is at most
`2 exp(-c ε² k 2^{H - H''} / 32)`. -/
theorem kll_analysis_geometric (X : List ℝ) {H H' H'' L : ℕ}
    (hH'' : H'' ≤ H') (hH' : H' ≤ H) (hL : H' - H'' ≤ L)
    (cap : Fin L → ℕ) (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l)
    {k c c₀ ε : ℝ} (hk : 0 < k) (hc1 : (1 : ℝ) / 2 < c)
    (hc₀ : 0 < c₀) (hε : 0 < ε) (hn_pos : 0 < X.length)
    (hheight : c₀ * k * (2 : ℝ) ^ H ≤ (X.length : ℝ))
    (hcap_ge : ∀ l : Fin L, l.val < H' - H'' → k * c ^ (H - (H'' + l.val)) ≤ (cap l : ℝ))
    (q : ℝ) :
    ((fullKllPMF X.length H'' cap).toOuterMeasure
      {p | 2 * ε * (X.length : ℝ) ≤ |totalPrefixErr cap H'' X (H' - H'') p.1 p.2 q|}).toReal ≤
      2 * Real.exp (-2 * c₀ * ε ^ 2 * k * (2 : ℝ) ^ (H - H'')) +
      2 * Real.exp (-(c₀ * (2 * c - 1) / 2) * ε ^ 2 * k ^ 2 * (2 * c) ^ (H - H')) := by
  have hn : (0 : ℝ) < (X.length : ℝ) := by exact_mod_cast hn_pos
  have hN_le : ((X.length / 2 ^ H'' : ℕ) : ℝ) * (2 : ℝ) ^ H'' ≤ (X.length : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self X.length (2 ^ H'')
  have hvar1 := prefixVariance_geometric_le cap hcap hH'' hH' hL hk hc1 hn.le hN_le hcap_ge
  let Vb : ℝ := (X.length : ℝ) ^ 2 / (c₀ * k ^ 2 * (2 * c - 1) * (2 * c) ^ (H - H'))
  have h2cm1 : 0 < 2 * c - 1 := by linarith
  have h2c : 0 < 2 * c := by linarith
  have hvar_le : prefixVariance cap H'' (X.length / 2 ^ H'') (H' - H'') ≤ Vb := by
    refine hvar1.trans ?_
    have h2H : (2 : ℝ) ^ H ≤ (X.length : ℝ) / (c₀ * k) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hden_pos : 0 < (2 * c - 1) * (2 * c) ^ (H - H') := by positivity
    calc
      ((X.length : ℝ) / k) * (2 : ℝ) ^ H / ((2 * c - 1) * (2 * c) ^ (H - H'))
          ≤ ((X.length : ℝ) / k) * ((X.length : ℝ) / (c₀ * k)) /
              ((2 * c - 1) * (2 * c) ^ (H - H')) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2H (by positivity)) hden_pos.le
      _ = Vb := by
            dsimp only [Vb]
            field_simp [hk.ne', hc₀.ne', h2cm1.ne', h2c.ne']
  have htail := fullKll_prefix_tail_le X H'' cap hcap (H' - H'') q
    (τ₁ := ε * (X.length : ℝ)) (τ₂ := ε * (X.length : ℝ)) (V_bound := Vb)
    (by positivity) (by positivity) hvar_le
  have htwo : ε * (X.length : ℝ) + ε * (X.length : ℝ) = 2 * ε * (X.length : ℝ) := by ring
  rw [htwo] at htail
  refine htail.trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hpow : (2 : ℝ) ^ H = (2 : ℝ) ^ (H - H'') * (2 : ℝ) ^ H'' := by
      rw [← pow_add, Nat.sub_add_cancel (hH''.trans hH')]
    have hratio : c₀ * k * (2 : ℝ) ^ (H - H'') ≤ (X.length : ℝ) / (2 : ℝ) ^ H'' := by
      rw [le_div_iff₀ (by positivity)]
      calc
        c₀ * k * (2 : ℝ) ^ (H - H'') * (2 : ℝ) ^ H'' = c₀ * k * (2 : ℝ) ^ H := by rw [hpow]; ring
        _ ≤ (X.length : ℝ) := hheight
    have hlhs : -2 * (ε * (X.length : ℝ)) ^ 2 / ((X.length : ℝ) * (2 : ℝ) ^ H'') =
        -2 * ε ^ 2 * ((X.length : ℝ) / (2 : ℝ) ^ H'') := by
      field_simp [hn.ne']
    rw [hlhs]
    have hmul : 2 * ε ^ 2 * (c₀ * k * (2 : ℝ) ^ (H - H'')) ≤
        2 * ε ^ 2 * ((X.length : ℝ) / (2 : ℝ) ^ H'') :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    linarith
  · refine le_of_eq ?_
    congr 1
    dsimp only [Vb]
    field_simp [hn.ne', hk.ne', hc₀.ne', h2cm1.ne', h2c.ne']

/-- **Repaired Theorem `thm:kll-analysis` (top-`s`-fixed + geometric-below-`H'` schedule)**
(`main.tex:273-279, 405-411`):
When the top `s = H - H'` levels have fixed capacity `k` and levels `H'' ≤ h < H'` satisfy
`k_h ≥ k c^{H' - h}`, the second exponent upgrades from `(2c)^{H - H'}` to `2^{H - H'}`:
`Pr[|∑_{h < H'} err_h| ≥ 2 ε n]`
`≤ 2 exp(-2 c₀ ε² k 2^{H - H''}) + 2 exp(-(c₀(2c - 1)/2) ε² k² 2^{H - H'})`. -/
theorem kll_analysis_top_fixed (X : List ℝ) {H H' H'' L : ℕ}
    (hH'' : H'' ≤ H') (hH' : H' ≤ H) (hL : H' - H'' ≤ L)
    (cap : Fin L → ℕ) (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l)
    {k c c₀ ε : ℝ} (hk : 0 < k) (hc1 : (1 : ℝ) / 2 < c)
    (hc₀ : 0 < c₀) (hε : 0 < ε) (hn_pos : 0 < X.length)
    (hheight : c₀ * k * (2 : ℝ) ^ H ≤ (X.length : ℝ))
    (hcap_ge : ∀ l : Fin L, l.val < H' - H'' → k * c ^ (H' - (H'' + l.val)) ≤ (cap l : ℝ))
    (q : ℝ) :
    ((fullKllPMF X.length H'' cap).toOuterMeasure
      {p | 2 * ε * (X.length : ℝ) ≤ |totalPrefixErr cap H'' X (H' - H'') p.1 p.2 q|}).toReal ≤
      2 * Real.exp (-2 * c₀ * ε ^ 2 * k * (2 : ℝ) ^ (H - H'')) +
      2 * Real.exp (-(c₀ * (2 * c - 1) / 2) * ε ^ 2 * k ^ 2 * (2 : ℝ) ^ (H - H')) := by
  have hn : (0 : ℝ) < (X.length : ℝ) := by exact_mod_cast hn_pos
  have hN_le : ((X.length / 2 ^ H'' : ℕ) : ℝ) * (2 : ℝ) ^ H'' ≤ (X.length : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self X.length (2 ^ H'')
  have hvar1 := prefixVariance_top_fixed_le cap hcap hH'' hH' hL hk hc1 hn.le hN_le hcap_ge
  let Vb : ℝ := (X.length : ℝ) ^ 2 / (c₀ * k ^ 2 * (2 * c - 1) * (2 : ℝ) ^ (H - H'))
  have h2cm1 : 0 < 2 * c - 1 := by linarith
  have hvar_le : prefixVariance cap H'' (X.length / 2 ^ H'') (H' - H'') ≤ Vb := by
    refine hvar1.trans ?_
    have h2H : (2 : ℝ) ^ H ≤ (X.length : ℝ) / (c₀ * k) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hden_pos : 0 < (2 * c - 1) * (2 : ℝ) ^ (H - H') := by positivity
    calc
      ((X.length : ℝ) / k) * (2 : ℝ) ^ H / ((2 * c - 1) * (2 : ℝ) ^ (H - H'))
          ≤ ((X.length : ℝ) / k) * ((X.length : ℝ) / (c₀ * k)) /
              ((2 * c - 1) * (2 : ℝ) ^ (H - H')) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2H (by positivity)) hden_pos.le
      _ = Vb := by
            dsimp only [Vb]
            field_simp [hk.ne', hc₀.ne', h2cm1.ne']
  have htail := fullKll_prefix_tail_le X H'' cap hcap (H' - H'') q
    (τ₁ := ε * (X.length : ℝ)) (τ₂ := ε * (X.length : ℝ)) (V_bound := Vb)
    (by positivity) (by positivity) hvar_le
  have htwo : ε * (X.length : ℝ) + ε * (X.length : ℝ) = 2 * ε * (X.length : ℝ) := by ring
  rw [htwo] at htail
  refine htail.trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hpow : (2 : ℝ) ^ H = (2 : ℝ) ^ (H - H'') * (2 : ℝ) ^ H'' := by
      rw [← pow_add, Nat.sub_add_cancel (hH''.trans hH')]
    have hratio : c₀ * k * (2 : ℝ) ^ (H - H'') ≤ (X.length : ℝ) / (2 : ℝ) ^ H'' := by
      rw [le_div_iff₀ (by positivity)]
      calc
        c₀ * k * (2 : ℝ) ^ (H - H'') * (2 : ℝ) ^ H'' = c₀ * k * (2 : ℝ) ^ H := by rw [hpow]; ring
        _ ≤ (X.length : ℝ) := hheight
    have hlhs : -2 * (ε * (X.length : ℝ)) ^ 2 / ((X.length : ℝ) * (2 : ℝ) ^ H'') =
        -2 * ε ^ 2 * ((X.length : ℝ) / (2 : ℝ) ^ H'') := by
      field_simp [hn.ne']
    rw [hlhs]
    have hmul : 2 * ε ^ 2 * (c₀ * k * (2 : ℝ) ^ (H - H'')) ≤
        2 * ε ^ 2 * ((X.length : ℝ) / (2 : ℝ) ^ H'') :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    linarith
  · refine le_of_eq ?_
    congr 1
    dsimp only [Vb]
    field_simp [hn.ne', hk.ne', hc₀.ne', h2cm1.ne']

/-! ### Uniform Marginal of `kllCoinsPMF` on a Single Level -/

/-- Exact evaluation of `kllCoinsPMF` as `uniformOfFintype (Fin M → Bool)`. -/
private theorem kllCoinsPMF_eq_uniform {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) :
    kllCoinsPMF cap N =
      Cslib.Probability.PMF.uniformOfFintype (Fin (totalCompactions cap N) → Bool) := by
  ext h
  unfold kllCoinsPMF
  rw [Cslib.Probability.PMF.seqProcess_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const,
    Finset.card_univ, ENNReal.inv_pow]

/-- Exact marginal of `kllCoinsPMF` on the `detCompactions cap N l` coins at level `l` is
`uniformOfFintype (Fin (detCompactions cap N l) → Bool)`. -/
theorem kllCoinsPMF_level_marginal {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) (l : Fin L) :
    (kllCoinsPMF cap N).map (fun h (i : Fin (detCompactions cap N l)) =>
      decodeCoins cap N h l i.val) =
      Cslib.Probability.PMF.uniformOfFintype (Fin (detCompactions cap N l) → Bool) := by
  let e : Fin (detCompactions cap N l) ↪ Fin (totalCompactions cap N) :=
    ⟨fun i => ⟨coinSlot cap N l i.val, coinSlot_lt_totalCompactions cap N l i.isLt⟩,
      fun i j hij => Fin.ext (coinSlot_inj cap N i.isLt j.isLt (congrArg Fin.val hij)).2⟩
  have hfun : (fun h (i : Fin (detCompactions cap N l)) => decodeCoins cap N h l i.val) =
      (fun h i => h (e i)) := by
    funext h i
    simp only [decodeCoins, decodeCoinsPrefix, i.isLt, ↓reduceDIte,
      coinSlot_lt_totalCompactions cap N l i.isLt, e]
    rfl
  rw [kllCoinsPMF_eq_uniform, hfun]
  exact Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding e


end Kll

end Papers.arxiv_2304_07652
