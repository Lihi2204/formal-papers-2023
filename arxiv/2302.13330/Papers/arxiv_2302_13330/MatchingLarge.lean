module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.MatchingCleanup

import Papers.arxiv_2302_13330.PathCleanup

/-!
# Large-Parameter Perfect Matching Thresholds (Section 4.2)

Finiteness of $\tau_{\mathtt{PM}}(k)$ for all $k \ge 1$ and large-$k$ asymptotic bounds
$1 / 2 \le \tau_{\mathtt{PM}}(k) \le (1 / 2)(1 + O(\sqrt{\log k / k}))$ under standard Lean
axioms for *Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas
Singh (`arXiv:2302.13330`).

## Main declarations

* `semiRandomTau_nearPerfectMatchingProp_ne_top`, `evenSemiRandomTau_perfectMatchingProp_ne_top`:
  finiteness of the near-perfect and even-order perfect matching thresholds for all $k \ge 1$.
* `semiRandomTau_nearPerfectMatchingProp_large_choices_bounds`,
  `evenSemiRandomTau_perfectMatchingProp_large_choices_bounds`,
  `isBigO_semiRandomTau_nearPerfectMatchingProp_large_choices`,
  `isBigO_evenSemiRandomTau_perfectMatchingProp_large_choices`,
  `tendsto_semiRandomTau_nearPerfectMatchingProp_large_choices`,
  `tendsto_evenSemiRandomTau_perfectMatchingProp_large_choices`: Theorem 4.2 two-sided bounds
  with explicit constant $85$ for $k \ge 1024$, $O(\sqrt{\log k / k})$ rate, and limit $1 / 2$.

## Source correspondence

Source file: `main.tex`:
* Section 4.2 (`\label{sec:pm_large}`, lines 499--528):
  `semiRandomTau_nearPerfectMatchingProp_large_choices_bounds`,
  `evenSemiRandomTau_perfectMatchingProp_large_choices_bounds`,
  `isBigO_evenSemiRandomTau_perfectMatchingProp_large_choices`,
  `tendsto_evenSemiRandomTau_perfectMatchingProp_large_choices`.

## Formalization Notes

* See `Papers.arxiv_2302_13330.Properties` regarding even-order parity for `perfectMatchingProp`
  (`evenSemiRandomTau perfectMatchingProp`) versus `nearPerfectMatchingProp` on all orders.
-/

public section

namespace Papers.arxiv_2302_13330

open Asymptotics Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph NNReal Sym2 Topology

/-! ### Section 4.2: Large-$k$ Perfect-Matching Threshold -/

section LargeChoicesMatching

private noncomputable def greedyMatchChoice (n k : ℕ) [NeZero n] [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) : Fin k × Fin n :=
  let U := unsatVertices (canonicalPairMatching (semiRandomGraphOfHist hist))
  match (List.finRange k).find? fun i ↦ decide (sq i ∈ U) with
  | some i₀ =>
      match U.find? fun v ↦ decide (v ≠ sq i₀) with
      | some v₀ => (i₀, v₀)
      | none => (i₀, 0)
  | none => (0, 0)

private noncomputable def greedyMatchStrategy (n k : ℕ) [NeZero n] [NeZero k] :
    SemiRandomStrategy n k := SemiRandomStrategy.ofDet (greedyMatchChoice n k)

private lemma greedyMatch_step_extend {n k s : ℕ} [NeZero n] [NeZero k]
    (hist : Fin s → Fin n × Fin n) (sq : Fin k → Fin n)
    (hU2 : 2 ≤ (unsatVertices (canonicalPairMatching (semiRandomGraphOfHist hist))).length)
    (hhit : ∃ j : Fin k,
      sq j ∈ unsatVertices (canonicalPairMatching (semiRandomGraphOfHist hist))) :
    let ch := greedyMatchChoice n k s hist sq
    maxMatchSize (semiRandomGraphOfHist hist) + 1 ≤
      maxMatchSize (semiRandomGraphOfHist
        (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq ch.1, ch.2))) := by
  dsimp only
  let G := semiRandomGraphOfHist hist
  let pairs := canonicalPairMatching G; let U := unsatVertices pairs
  have hp := isPairMatching_canonicalPairMatching G
  have hlen_p : pairs.length = maxMatchSize G := length_canonicalPairMatching G
  obtain ⟨j, hj⟩ := hhit
  let p₁ : Fin k → Bool := fun i ↦ decide (sq i ∈ U)
  obtain ⟨i₀, hi₀⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := p₁)).mpr ⟨j, List.mem_finRange j, by simpa [p₁] using hj⟩)
  have hi₀_mem : sq i₀ ∈ U := by simpa [p₁] using List.find?_some hi₀
  have hcardU : 2 ≤ U.toFinset.card := by
    rwa [List.toFinset_card_of_nodup (nodup_unsatVertices pairs)]
  obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne (Nat.one_lt_two.trans_le hcardU) (sq i₀)
  let p₂ : Fin n → Bool := fun v ↦ decide (v ≠ sq i₀)
  obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := p₂)).mpr ⟨w, List.mem_toFinset.mp hw, by simp [p₂, hwu]⟩)
  have hv₀_mem : v₀ ∈ U := List.mem_of_find?_eq_some hv₀
  have hv₀_ne : v₀ ≠ sq i₀ := by simpa [p₂] using List.find?_some hv₀
  have hch : greedyMatchChoice n k s hist sq = (i₀, v₀) := by
    dsimp only [greedyMatchChoice]
    have hi₀' : (List.finRange k).find? (fun i ↦ decide (sq i ∈ U)) = some i₀ := hi₀
    have hv₀' : U.find? (fun v ↦ decide (v ≠ sq i₀)) = some v₀ := hv₀
    rw [hi₀']; dsimp only; rw [hv₀']
  rw [hch]
  let hist' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq i₀, v₀)
  have hlink : (semiRandomGraphOfHist hist').IsLink s (sq i₀) v₀ := by
    rw [isLink_semiRandomGraphOfHist hist']
    refine ⟨by omega, ?_⟩
    have hlast : (⟨s, by omega⟩ : Fin (s + 1)) = Fin.last s := rfl
    dsimp only [hist']; rw [hlast, Fin.snoc_last]
  have hp' := isPairMatching_append_singleton hp
    (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist (sq i₀, v₀)).le
    ((mem_unsatVertices_iff pairs _).mp hi₀_mem) ((mem_unsatVertices_iff pairs _).mp hv₀_mem)
    hv₀_ne.symm ⟨s, hlink⟩
  have := le_maxMatchSize_of_isPairMatching hp'
  rw [List.length_append, List.length_singleton, hlen_p] at this; exact this

private lemma card_squares_hit_ge {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (U : Finset (Fin n))
    (hU : (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) ≤ (U.card : ℝ)) :
    (1 - 1 / (k : ℝ)) * ((n : ℝ) ^ k) ≤
      ((Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ j : Fin k, sq j ∈ U).card : ℝ) := by
  let Miss : Finset (Fin k → Fin n) := Fintype.piFinset fun _ : Fin k ↦ Uᶜ
  have hcompl : (Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ j : Fin k, sq j ∈ U) = Missᶜ := by
    ext sq; simp [Miss, Fintype.mem_piFinset]
  have hMiss_card : Miss.card = (n - U.card) ^ k := by
    rw [Fintype.card_piFinset_const, Finset.card_compl, Fintype.card_fin]
  have hle_n : U.card ≤ n := U.card_le_univ.trans_eq (Fintype.card_fin n)
  have hMiss_le : Miss.card ≤ n ^ k := hMiss_card ▸ Nat.pow_le_pow_left (Nat.sub_le n U.card) k
  rw [hcompl, Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_sub hMiss_le, hMiss_card, Nat.cast_pow, Nat.cast_pow]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hratio_nn : 0 ≤ 1 - (U.card : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hle_n
  have hsub_eq : ((n - U.card : ℕ) : ℝ) = (n : ℝ) * (1 - (U.card : ℝ) / (n : ℝ)) := by
    rw [Nat.cast_sub hle_n]; field_simp [hn_pos.ne']
  have hexp_step : (1 - (U.card : ℝ) / (n : ℝ)) ^ k ≤ (k : ℝ)⁻¹ := by
    have h1 : 1 - (U.card : ℝ) / (n : ℝ) ≤ Real.exp (-((U.card : ℝ) / (n : ℝ))) := by
      linarith [Real.add_one_le_exp (-((U.card : ℝ) / (n : ℝ)))]
    calc
      (1 - (U.card : ℝ) / (n : ℝ)) ^ k
        ≤ Real.exp (-((U.card : ℝ) / (n : ℝ))) ^ k := pow_le_pow_left₀ hratio_nn h1 k
      _ = Real.exp (-((k : ℝ) * (U.card : ℝ) / (n : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (Real.log ((k : ℝ)⁻¹)) := by
          rw [Real.log_inv]; refine Real.exp_le_exp.mpr ?_
          have hmul : (n : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * (U.card : ℝ) := by
            linarith [(div_le_iff₀ hk_pos).mp hU]
          rw [neg_le_neg_iff, le_div_iff₀ hn_pos]; linarith
      _ = (k : ℝ)⁻¹ := Real.exp_log (inv_pos.mpr hk_pos)
  have hpow_le : ((n - U.card : ℕ) : ℝ) ^ k ≤ (1 / (k : ℝ)) * (n : ℝ) ^ k := by
    rw [hsub_eq, mul_pow, mul_comm ((n : ℝ) ^ k), one_div]
    exact mul_le_mul_of_nonneg_right hexp_step (pow_nonneg hn_pos.le k)
  linarith

private lemma greedyMatch_oneChoice_prob_ge {n : ℕ} [NeZero n] (hn : 32 ≤ n) :
    1 - Real.exp (-((16 * (n / 2) : ℕ) : ℝ) / 64) ≤
      (greedyMatchStrategy n 1).probGraph
        (hasMatchingSizeGe (n / 2 - ⌊(1 / 8 : ℝ) * ((n / 2 : ℕ) : ℝ)⌋₊)) (16 * (n / 2)) := by
  classical
  let M : ℕ := n / 2 - ⌊(1 / 8 : ℝ) * ((n / 2 : ℕ) : ℝ)⌋₊
  have hwin := prob_window_lt_le_exp (greedyMatchStrategy n 1) 0 (16 * (n / 2))
    (fun s _ hist sq ↦ greedyMatchChoice n 1 (0 + s) hist sq)
    (fun _ _ _ _ ↦ SemiRandomStrategy.ofDet_choose _ _ _ _)
    (fun _ ↦ True) (fun hist ↦ hasMatchingSizeGe M (semiRandomGraphOfHist hist))
    (fun _ _ hist ↦ maxMatchSize (semiRandomGraphOfHist hist)) M
    (p := 1 / 8) (ε := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
    (fun hM1 ↦ by
      have : M - 1 ≤ n / 2 := by dsimp only [M]; omega
      have hr : ((M - 1 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_mul]; push_cast; linarith)
    (fun _ _ hist _ _ ↦ maxMatchSize_mono (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist _).le)
    (fun s _ hist _ hlt ↦ ?_)
    (fun hist _ hge ↦ (hasMatchingSizeGe_iff_le_maxMatchSize _).mpr hge)
  · have hprob_eq : ∀ {a b : ℕ} (h : a = b),
        ((greedyMatchStrategy n 1).historyPMF a).toMeasure.real
          {hist | hasMatchingSizeGe M (semiRandomGraphOfHist hist)} =
        ((greedyMatchStrategy n 1).historyPMF b).toMeasure.real
          {hist | hasMatchingSizeGe M (semiRandomGraphOfHist hist)} :=
      fun h ↦ by subst h; rfl
    rw [SemiRandomStrategy.probGraph_def, ← hprob_eq (Nat.zero_add _)]
    have h0 : ((greedyMatchStrategy n 1).historyPMF 0).toMeasure.real {hist₀ | True} = 1 := by simp
    rw [h0] at hwin
    have hexp_eq : -((16 * (n / 2) : ℕ) : ℝ) * (1 / 16 : ℝ) ^ 2 / (2 * (1 / 8 : ℝ)) =
        -((16 * (n / 2) : ℕ) : ℝ) / 64 := by ring
    rw [hexp_eq] at hwin; dsimp only [M] at hwin; exact hwin
  · let G := semiRandomGraphOfHist hist
    let pairs := canonicalPairMatching G; let U := unsatVertices pairs
    have hp := isPairMatching_canonicalPairMatching G
    have hlen_p : pairs.length = maxMatchSize G := length_canonicalPairMatching G
    have hU_len : U.length = n - 2 * maxMatchSize G := hlen_p ▸ length_unsatVertices hp.nodup
    have hU_ge : (n : ℝ) / 8 ≤ (U.length : ℝ) := by
      have hfl : (1 / 8 : ℝ) * ((n / 2 : ℕ) : ℝ) - 1 <
          (⌊(1 / 8 : ℝ) * ((n / 2 : ℕ) : ℝ)⌋₊ : ℝ) :=
        sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
      have h2m : 2 * maxMatchSize G ≤ n := by have := maxMatchSize_le_div_two G; omega
      have hdef : ⌊(1 / 8 : ℝ) * ((n / 2 : ℕ) : ℝ)⌋₊ + 1 ≤ n / 2 - maxMatchSize G := by
        dsimp only [M] at hlt; change maxMatchSize G < _ at hlt; omega
      have hU_r : ((n : ℝ) - 2 * ((n / 2 : ℕ) : ℝ)) +
          2 * ((⌊(1 / 8 : ℝ) * ((n / 2 : ℕ) : ℝ)⌋₊ : ℝ) + 1) ≤ (U.length : ℝ) := by
        rw [hU_len]
        have h2le : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have hnat : (n - 2 * (n / 2)) + 2 * (⌊(1 / 8 : ℝ) * ((n / 2 : ℕ) : ℝ)⌋₊ + 1) ≤
            n - 2 * maxMatchSize G := by omega
        have hcast : ((n - 2 * (n / 2) + 2 * (⌊(1 / 8 : ℝ) * ((n / 2 : ℕ) : ℝ)⌋₊ + 1) : ℕ) : ℝ) ≤
            ((n - 2 * maxMatchSize G : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        rw [Nat.cast_add, Nat.cast_sub h2le, Nat.cast_mul, Nat.cast_ofNat] at hcast
        push_cast at hcast ⊢; exact hcast
      have hn_half : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
      linarith
    have hU2 : 2 ≤ U.length := by
      have : (4 : ℝ) ≤ (U.length : ℝ) := by
        have : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have : 4 ≤ U.length := by exact_mod_cast this
      omega
    let Hit : Finset (Fin 1 → Fin n) := Finset.univ.filter fun sq ↦ sq 0 ∈ U.toFinset
    have hHit_card : Hit.card = U.length := by
      have hbij : Hit.card = U.toFinset.card :=
        Finset.card_bij (fun sq _ ↦ sq 0) (fun sq hsq ↦ (Finset.mem_filter.mp hsq).2)
          (fun sq₁ _ sq₂ _ h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
          (fun u hu ↦ ⟨fun _ ↦ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
      rw [hbij, List.toFinset_card_of_nodup (nodup_unsatVertices pairs)]
    have hsub : Hit ⊆ Finset.univ.filter fun sq : Fin 1 → Fin n ↦
        maxMatchSize G + 1 ≤ maxMatchSize (semiRandomGraphOfHist
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (sq (greedyMatchChoice n 1 (0 + s) hist sq).1,
              (greedyMatchChoice n 1 (0 + s) hist sq).2))) := fun sq hsq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsq ⊢
      exact greedyMatch_step_extend hist sq hU2
        ⟨0, List.mem_toFinset.mp (Finset.mem_filter.mp hsq).2⟩
    have hcast : (U.length : ℝ) ≤ ((Finset.univ.filter fun sq : Fin 1 → Fin n ↦
        maxMatchSize G + 1 ≤ maxMatchSize (semiRandomGraphOfHist
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (sq (greedyMatchChoice n 1 (0 + s) hist sq).1,
              (greedyMatchChoice n 1 (0 + s) hist sq).2)))).card : ℝ) := by
      rw [← hHit_card]; exact_mod_cast Finset.card_le_card hsub
    rw [pow_one]; linarith

/-- For every `k ≥ 1`, `semiRandomTau nearPerfectMatchingProp k` is finite (at most `20`). -/
theorem semiRandomTau_nearPerfectMatchingProp_ne_top {k : ℕ} (hk : 1 ≤ k) :
    semiRandomTau nearPerfectMatchingProp k ≠ ⊤ := by
  have h1 : semiRandomTau nearPerfectMatchingProp 1 ≤
      ENNReal.ofReal (8 + 30 * Real.sqrt (1 / 8 : ℝ)) := by
    refine semiRandomTau_nearPerfectMatchingProp_le_of_hasMatchingSizeGe le_rfl (c := 8)
      (ε := 1 / 8) (by norm_num) (by norm_num) le_rfl (t₁ := fun n ↦ 16 * (n / 2)) ?_ ?_
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      rw [ENNReal.div_le_iff_le_mul (Or.inl hn_ne) (Or.inl (ENNReal.natCast_ne_top n)),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact_mod_cast (by omega : 16 * (n / 2) ≤ 8 * n)
    · intro q hq
      have hdom : Tendsto (fun n : ℕ ↦ Real.exp (-((16 * (n / 2) : ℕ) : ℝ) / 64))
          Filter.atTop (nhds 0) := by
        have hlin : Tendsto (fun n : ℕ ↦ ((16 * (n / 2) : ℕ) : ℝ) / 64)
            Filter.atTop Filter.atTop := by
          refine tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * (⌈4 * b⌉₊ + 1), fun n hn ↦ ?_⟩
          have h1 : 4 * b ≤ ((n / 2 : ℕ) : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 * b⌉₊ ≤ n / 2))
          rw [Nat.cast_mul]; push_cast; linarith
        exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun n ↦ by
          dsimp only [Function.comp_apply]; congr 1; ring
      filter_upwards [eventually_ge_atTop 32,
        hdom.eventually (Iio_mem_nhds (show 0 < 1 - q by linarith [hq.2]))] with n hn hexp _
      exact ⟨greedyMatchStrategy n 1, by linarith [greedyMatch_oneChoice_prob_ge (n := n) hn]⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((semiRandomTau_anti_choices nearPerfectMatchingProp hk).trans h1)

/-- For every `k ≥ 1`, `evenSemiRandomTau perfectMatchingProp k` is finite. -/
theorem evenSemiRandomTau_perfectMatchingProp_ne_top {k : ℕ} (hk : 1 ≤ k) :
    evenSemiRandomTau perfectMatchingProp k ≠ ⊤ := by
  rw [← evenSemiRandomTau_nearPerfectMatchingProp_eq]
  exact ne_top_of_le_ne_top (semiRandomTau_nearPerfectMatchingProp_ne_top hk)
    (evenSemiRandomTau_le_semiRandomTau nearPerfectMatchingProp k)

private lemma greedyMatch_phase1_prob_ge {n k : ℕ} [NeZero n] (hk : 1024 ≤ k) (hn : 4 * k ≤ n) :
    let _ : NeZero k := ⟨by omega⟩
    let ε : ℝ := 2 * Real.log (k : ℝ) / (k : ℝ)
    let p : ℝ := 1 - 1 / (k : ℝ)
    let ε_ch : ℝ := 1 / (2 * (k : ℝ))
    1 - Real.exp (-((n / 2 : ℕ) : ℝ) * ε_ch ^ 2 / (2 * p)) ≤
      (greedyMatchStrategy n k).probGraph
        (hasMatchingSizeGe (n / 2 - ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊)) (n / 2) := by
  classical
  let _ : NeZero k := ⟨by omega⟩; dsimp only
  let ε : ℝ := 2 * Real.log (k : ℝ) / (k : ℝ); let M : ℕ := n / 2 - ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊
  let p : ℝ := 1 - 1 / (k : ℝ); let ε_ch : ℝ := 1 / (2 * (k : ℝ))
  have hk_real : (1024 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (k : ℝ) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h16 : (2 : ℝ) ≤ Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
    exact h16.trans (Real.log_le_log (by norm_num) (by linarith))
  have hp0 : 0 < p := by
    dsimp only [p]; linarith [one_div_le_one_div_of_le (show (0 : ℝ) < 1024 by norm_num) hk_real]
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith [one_div_nonneg.mpr hk_pos.le]
  have hM_bound : 1 ≤ M → ((M - 1 : ℕ) : ℝ) ≤ (p - ε_ch) * ((n / 2 : ℕ) : ℝ) := fun hM1 ↦ by
    have hfl_gt : ε * ((n / 2 : ℕ) : ℝ) - 1 < (⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊ : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
    have hsub_le : ((M - 1 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) - (⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊ : ℝ) - 1 := by
      have hle_fl : ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊ ≤ n / 2 := by dsimp only [M] at hM1; omega
      rw [Nat.cast_sub hM1, Nat.cast_sub hle_fl, Nat.cast_one]
    have hpe : 1 - ε ≤ p - ε_ch := by
      dsimp only [p, ε_ch, ε]
      have : 3 / (2 * (k : ℝ)) ≤ 2 * Real.log (k : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith
      have hsub : 1 - 1 / (k : ℝ) - 1 / (2 * (k : ℝ)) = 1 - 3 / (2 * (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      linarith
    linarith [mul_le_mul_of_nonneg_right hpe (Nat.cast_nonneg (n / 2))]
  have hwin := prob_window_lt_le_exp (greedyMatchStrategy n k) 0 (n / 2)
    (fun s _ hist sq ↦ greedyMatchChoice n k (0 + s) hist sq)
    (fun _ _ _ _ ↦ SemiRandomStrategy.ofDet_choose _ _ _ _)
    (fun _ ↦ True) (fun hist ↦ hasMatchingSizeGe M (semiRandomGraphOfHist hist))
    (fun _ _ hist ↦ maxMatchSize (semiRandomGraphOfHist hist)) M hp0 hp1 (by positivity) hM_bound
    (fun _ _ hist _ _ ↦ maxMatchSize_mono (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist _).le)
    (fun s _ hist _ hlt ↦ ?_)
    (fun hist _ hge ↦ (hasMatchingSizeGe_iff_le_maxMatchSize _).mpr hge)
  · have hprob_eq : ∀ {a b : ℕ} (h : a = b),
        ((greedyMatchStrategy n k).historyPMF a).toMeasure.real
          {hist | hasMatchingSizeGe M (semiRandomGraphOfHist hist)} =
        ((greedyMatchStrategy n k).historyPMF b).toMeasure.real
          {hist | hasMatchingSizeGe M (semiRandomGraphOfHist hist)} :=
      fun h ↦ by subst h; rfl
    rw [SemiRandomStrategy.probGraph_def, ← hprob_eq (Nat.zero_add _)]
    have h0 : ((greedyMatchStrategy n k).historyPMF 0).toMeasure.real {hist₀ | True} = 1 := by simp
    rw [h0] at hwin; dsimp only [M, ε, p, ε_ch] at hwin ⊢; exact hwin
  · let G := semiRandomGraphOfHist hist
    let pairs := canonicalPairMatching G; let U := unsatVertices pairs
    have hp := isPairMatching_canonicalPairMatching G
    have hlen_p : pairs.length = maxMatchSize G := length_canonicalPairMatching G
    have hU_len : U.length = n - 2 * maxMatchSize G := hlen_p ▸ length_unsatVertices hp.nodup
    have hU_ge : (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) ≤ (U.toFinset.card : ℝ) := by
      rw [List.toFinset_card_of_nodup (nodup_unsatVertices pairs), hU_len]
      have hfl_ge : ε * ((n / 2 : ℕ) : ℝ) - 1 < (⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊ : ℝ) :=
        sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
      have h2m : 2 * maxMatchSize G ≤ n := by have := maxMatchSize_le_div_two G; omega
      have hdef_gt : ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊ + 1 ≤ n / 2 - maxMatchSize G := by
        dsimp only [M] at hlt; change maxMatchSize G < _ at hlt; omega
      have hU_r : 2 * ((⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊ : ℝ) + 1) ≤
          ((n - 2 * maxMatchSize G : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊ + 1) ≤ n - 2 * maxMatchSize G)
      have hn_div : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
        have hr : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
        linarith
      have hmul_ε : ε * ((n : ℝ) - 1) ≤ 2 * (ε * ((n / 2 : ℕ) : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_left hn_div (show 0 ≤ ε by dsimp only [ε]; positivity)]
      have hεn : (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) + ε ≤ ε * (n : ℝ) := by
        dsimp only [ε]; have hn4 : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hsub : 2 * Real.log (k : ℝ) / (k : ℝ) * (n : ℝ) -
            (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) - 2 * Real.log (k : ℝ) / (k : ℝ) =
            ((n : ℝ) - 2) * Real.log (k : ℝ) / (k : ℝ) := by ring
        have hnn : 0 ≤ ((n : ℝ) - 2) * Real.log (k : ℝ) / (k : ℝ) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) hk_pos.le
        linarith
      linarith
    have hU2 : 2 ≤ U.length := by
      have hn4 : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpos : (1 : ℝ) < (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) := by
        rw [lt_div_iff₀ hk_pos]; nlinarith
      have hlt1 : (1 : ℝ) < (U.length : ℝ) := by
        rw [← List.toFinset_card_of_nodup (nodup_unsatVertices pairs)]; linarith
      have : 1 < U.length := by exact_mod_cast hlt1
      omega
    have hsub : (Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ j : Fin k, sq j ∈ U.toFinset) ⊆
        Finset.univ.filter fun sq : Fin k → Fin n ↦
          maxMatchSize G + 1 ≤ maxMatchSize (semiRandomGraphOfHist
            (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
              (sq (greedyMatchChoice n k (0 + s) hist sq).1,
                (greedyMatchChoice n k (0 + s) hist sq).2))) := fun sq hsq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsq ⊢
      obtain ⟨j, hj⟩ := hsq
      exact greedyMatch_step_extend hist sq hU2 ⟨j, List.mem_toFinset.mp hj⟩
    exact (card_squares_hit_ge (by omega) U.toFinset hU_ge).trans
      (Nat.cast_le.mpr (Finset.card_le_card hsub))

private lemma two_log_div_le_one_eighth {k : ℕ} (hk : 1024 ≤ k) :
    2 * Real.log (k : ℝ) / (k : ℝ) ≤ 1 / 8 := by
  have hk_r : (1024 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hrt32 : (32 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [show (32 : ℝ) = Real.sqrt (32 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have hsq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hk_pos.le, Real.log_pow]
      push_cast; rfl
    rw [hsq]; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk_pos)]
  rw [div_le_iff₀ hk_pos]
  have : 32 * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    conv_rhs => rw [← Real.sq_sqrt hk_pos.le]
    nlinarith
  linarith

/-- Quantitative two-sided bounds on the near-perfect matching threshold for large `k`
(`1024 ≤ k`, Section 4.2 Theorem 4.2):
`1 / 2 ≤ semiRandomTau nearPerfectMatchingProp k ≤ (1 / 2) * (1 + 85 * √(log k / k))`. -/
theorem semiRandomTau_nearPerfectMatchingProp_large_choices_bounds {k : ℕ} (hk : 1024 ≤ k) :
    ENNReal.ofReal (1 / 2) ≤ semiRandomTau nearPerfectMatchingProp k ∧
      semiRandomTau nearPerfectMatchingProp k ≤
        ENNReal.ofReal ((1 / 2) * (1 + 85 * Real.sqrt (Real.log k / k))) := by
  refine ⟨le_semiRandomTau_nearPerfectMatchingProp k, ?_⟩
  let _ : NeZero k := ⟨by omega⟩
  let ε : ℝ := 2 * Real.log (k : ℝ) / (k : ℝ)
  have hk_r : (1024 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 / 8 := two_log_div_le_one_eighth hk
  have hclean : semiRandomTau nearPerfectMatchingProp k ≤
      ENNReal.ofReal (1 / 2 + 30 * Real.sqrt ε) := by
    refine semiRandomTau_nearPerfectMatchingProp_le_of_hasMatchingSizeGe (by omega)
      (c := 1 / 2) (ε := ε) (by norm_num) hε0 hε_le (t₁ := fun n ↦ n / 2) ?_ ?_
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      rw [ENNReal.div_le_iff_le_mul (Or.inl hn_ne) (Or.inl (ENNReal.natCast_ne_top n)),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
      linarith
    · intro q hq
      let p : ℝ := 1 - 1 / (k : ℝ); let ε_ch : ℝ := 1 / (2 * (k : ℝ))
      have hp0 : 0 < p := by
        dsimp only [p]; linarith [one_div_le_one_div_of_le (show (0 : ℝ) < 1024 by norm_num) hk_r]
      have hrate : 0 < ε_ch ^ 2 / (2 * p) := by positivity
      have hdom : Tendsto (fun n : ℕ ↦ Real.exp (-((n / 2 : ℕ) : ℝ) * ε_ch ^ 2 / (2 * p)))
          Filter.atTop (nhds 0) := by
        have hlin : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) * (ε_ch ^ 2 / (2 * p)))
            Filter.atTop Filter.atTop := by
          refine (Tendsto.atTop_mul_const hrate ?_)
          refine tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * (⌈b⌉₊ + 1), fun n hn ↦
            (Nat.le_ceil b).trans (by exact_mod_cast (by omega : ⌈b⌉₊ ≤ n / 2))⟩
        have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
        refine hcomp.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 1; ring
      filter_upwards [eventually_ge_atTop (4 * k),
        hdom.eventually (Iio_mem_nhds (show 0 < 1 - q by linarith [hq.2]))] with n hn hexp _
      exact ⟨greedyMatchStrategy n k, by linarith [greedyMatch_phase1_prob_ge (n := n) hk hn]⟩
  refine hclean.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsqrt : Real.sqrt ε = Real.sqrt 2 * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) := by
    dsimp only [ε]; rw [mul_div_assoc, Real.sqrt_mul (by norm_num)]
  have h60 : 60 * Real.sqrt 2 ≤ 85 := by
    have hsq : (60 * Real.sqrt 2) ^ 2 ≤ 85 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  rw [hsqrt]; nlinarith [Real.sqrt_nonneg (Real.log (k : ℝ) / (k : ℝ))]

/-- Quantitative two-sided bounds on the even-order perfect matching threshold for large `k`
(`1024 ≤ k`, Section 4.2 Theorem 4.2):
`1 / 2 ≤ evenSemiRandomTau perfectMatchingProp k ≤ (1 / 2) * (1 + 85 * √(log k / k))`. -/
theorem evenSemiRandomTau_perfectMatchingProp_large_choices_bounds {k : ℕ} (hk : 1024 ≤ k) :
    ENNReal.ofReal (1 / 2) ≤ evenSemiRandomTau perfectMatchingProp k ∧
      evenSemiRandomTau perfectMatchingProp k ≤
        ENNReal.ofReal ((1 / 2) * (1 + 85 * Real.sqrt (Real.log k / k))) := by
  refine ⟨le_evenSemiRandomTau_perfectMatchingProp k, ?_⟩
  rw [← evenSemiRandomTau_nearPerfectMatchingProp_eq]
  exact (evenSemiRandomTau_le_semiRandomTau nearPerfectMatchingProp k).trans
    (semiRandomTau_nearPerfectMatchingProp_large_choices_bounds hk).2

private lemma toReal_nearPerfectMatchingProp_large_bounds {k : ℕ} (hk : 1024 ≤ k) :
    (1 / 2 : ℝ) ≤ (semiRandomTau nearPerfectMatchingProp k).toReal ∧
      (semiRandomTau nearPerfectMatchingProp k).toReal ≤
        (1 / 2) * (1 + 85 * Real.sqrt (Real.log k / k)) := by
  obtain ⟨hlow, hhigh⟩ := semiRandomTau_nearPerfectMatchingProp_large_choices_bounds hk
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono (semiRandomTau_nearPerfectMatchingProp_ne_top (by omega)) hlow
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh
    rwa [ENNReal.toReal_ofReal (by positivity)] at h

private lemma toReal_perfectMatchingProp_large_bounds {k : ℕ} (hk : 1024 ≤ k) :
    (1 / 2 : ℝ) ≤ (evenSemiRandomTau perfectMatchingProp k).toReal ∧
      (evenSemiRandomTau perfectMatchingProp k).toReal ≤
        (1 / 2) * (1 + 85 * Real.sqrt (Real.log k / k)) := by
  obtain ⟨hlow, hhigh⟩ := evenSemiRandomTau_perfectMatchingProp_large_choices_bounds hk
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono (evenSemiRandomTau_perfectMatchingProp_ne_top (by omega)) hlow
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh
    rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Big-$O$ error bound as `k → ∞` (Section 4.2 Theorem 4.2, near-perfect matching):
`(semiRandomTau nearPerfectMatchingProp k).toReal - 1 / 2 =O[atTop] √(log k / k)`. -/
theorem isBigO_semiRandomTau_nearPerfectMatchingProp_large_choices :
    (fun k : ℕ ↦ (semiRandomTau nearPerfectMatchingProp k).toReal - 1 / 2) =O[Filter.atTop]
      (fun k : ℕ ↦ Real.sqrt (Real.log k / k)) := by
  refine IsBigO.of_bound (85 / 2) ?_
  filter_upwards [eventually_ge_atTop 1024] with k hk
  obtain ⟨hlow, hhigh⟩ := toReal_nearPerfectMatchingProp_large_bounds hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith

/-- Big-$O$ error bound as `k → ∞` (Section 4.2 Theorem 4.2, even-order perfect matching):
`(evenSemiRandomTau perfectMatchingProp k).toReal - 1 / 2 =O[atTop] √(log k / k)`. -/
theorem isBigO_evenSemiRandomTau_perfectMatchingProp_large_choices :
    (fun k : ℕ ↦ (evenSemiRandomTau perfectMatchingProp k).toReal - 1 / 2) =O[Filter.atTop]
      (fun k : ℕ ↦ Real.sqrt (Real.log k / k)) := by
  refine IsBigO.of_bound (85 / 2) ?_
  filter_upwards [eventually_ge_atTop 1024] with k hk
  obtain ⟨hlow, hhigh⟩ := toReal_perfectMatchingProp_large_bounds hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith

private lemma tendsto_sqrt_log_div_atTop :
    Tendsto (fun k : ℕ ↦ Real.sqrt (Real.log (k : ℝ) / (k : ℝ))) Filter.atTop (nhds 0) := by
  have hlog : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0)).comp
      tendsto_natCast_atTop_atTop
  have hres := Real.continuous_sqrt.continuousAt.tendsto.comp hlog
  dsimp only [Function.comp_def] at hres
  rwa [Real.sqrt_zero] at hres

/-- Limit `(semiRandomTau nearPerfectMatchingProp k).toReal → 1 / 2` as `k → ∞`. -/
theorem tendsto_semiRandomTau_nearPerfectMatchingProp_large_choices :
    Tendsto (fun k : ℕ ↦ (semiRandomTau nearPerfectMatchingProp k).toReal)
      Filter.atTop (nhds (1 / 2)) := by
  have hupper : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 + 85 * Real.sqrt (Real.log k / k)))
      Filter.atTop (nhds (1 / 2)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_sqrt_log_div_atTop.const_mul 85)
    simpa only [mul_zero, add_zero, mul_one] using h1.const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1024] with k hk
    exact (toReal_nearPerfectMatchingProp_large_bounds hk).1
  · filter_upwards [eventually_ge_atTop 1024] with k hk
    exact (toReal_nearPerfectMatchingProp_large_bounds hk).2

/-- Limit `(evenSemiRandomTau perfectMatchingProp k).toReal → 1 / 2` as `k → ∞`. -/
theorem tendsto_evenSemiRandomTau_perfectMatchingProp_large_choices :
    Tendsto (fun k : ℕ ↦ (evenSemiRandomTau perfectMatchingProp k).toReal)
      Filter.atTop (nhds (1 / 2)) := by
  have hupper : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 + 85 * Real.sqrt (Real.log k / k)))
      Filter.atTop (nhds (1 / 2)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_sqrt_log_div_atTop.const_mul 85)
    simpa only [mul_zero, add_zero, mul_one] using h1.const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1024] with k hk
    exact (toReal_perfectMatchingProp_large_bounds hk).1
  · filter_upwards [eventually_ge_atTop 1024] with k hk
    exact (toReal_perfectMatchingProp_large_bounds hk).2

end LargeChoicesMatching

end Papers.arxiv_2302_13330
