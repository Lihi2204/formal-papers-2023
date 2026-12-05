module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Simon Krogmann, Martin Schirneck, "Compact Distance Oracles with Large
   Sensitivity and Low Stretch", arXiv:2304.14184, https://arxiv.org/abs/2304.14184. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14184.LargeDiameter
public import Papers.arxiv_2304_14184.SmallDiameter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses

Constructs an explicit family of non-degenerate positively weighted fan graphs `(fanGraph n,
fanWeight n)` on `Fin n` (neither empty `⊥` nor complete `⊤` for `n ≥ 5`, with non-uniform edge
weights `{3, 4, 9}`, hop diameter `2`, and `≥ n` edges) and verifies joint non-vacuity of all main
definitions and all seven numbered results of `arXiv:2304.14184`.

## Main definitions

* `Papers.arxiv_2304_14184.fanGraph`, `fanWeight`: non-degenerate fan graph on `Fin n` with
  non-uniform positive weights `{3, 4, 9}`.

## Main results

* `Papers.arxiv_2304_14184.fanWeight_isPosWeight`, `fanWeight_hasPolyWeights`,
  `fanGraph_hasHopDiameter`, `fanGraph_edgeCard_ge`: structural properties of `(fanGraph n,
  fanWeight n)`.
* `Papers.arxiv_2304_14184.const_one_isSublogRatio`: `f(n) = 1` satisfies `IsSublogRatio`.
* `Papers.arxiv_2304_14184.witness_lemma_spanner_proxy`, `witness_lemma_derand_pivots`,
  `witness_lemma_spanner_for_pivots`, `witness_theorem_small_diameter`,
  `witness_corollary_polylog_diameter`, `witness_theorem_large_diameter`: unconditional
  non-degenerate joint-hypothesis witnesses for all seven numbered claims of the paper.
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2304_14184

/-! ### Non-degenerate weighted fan graph family `(fanGraph n, fanWeight n)` -/

/-- Fan graph on `Fin n`: hub vertex `0` joined to every `i ≠ 0`, plus rim path edges `{i, i + 1}`
for `1 ≤ i < n - 1`. Neither `⊥` nor `⊤` for `n ≥ 5`. -/
@[expose] def fanGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rcases h with h | h | h | h <;> tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Non-uniform symmetric positive edge weights on `fanGraph n`: spoke edges have weight `3` or `4`
(by parity of `u + v`), and rim edges have weight `9`. -/
@[expose] def fanWeight (n : ℕ) (u v : Fin n) : ℝ≥0 :=
  if u.val = 0 ∨ v.val = 0 then
    if (u.val + v.val) % 2 = 1 then 3 else 4
  else 9

/-- `fanGraph n` is non-degenerate (`≠ ⊥` and `≠ ⊤`) for all `n ≥ 5`. -/
theorem fanGraph_nondegenerate {n : ℕ} (hn : 5 ≤ n) :
    fanGraph n ≠ ⊥ ∧ fanGraph n ≠ ⊤ := by
  constructor
  · intro h
    have hadj : (fanGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      ⟨by simp [Fin.ext_iff], Or.inl rfl⟩
    rw [h] at hadj
    exact hadj
  · intro h
    have hadj : (fanGraph n).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ := by
      rw [h]; simp [Fin.ext_iff]
    rcases hadj with ⟨_, h | h | h | h⟩ <;> simp at h

/-- `fanWeight n` is a symmetric positive edge-weight function on `fanGraph n`. -/
theorem fanWeight_isPosWeight (n : ℕ) : IsPosWeight (fanGraph n) (fanWeight n) where
  symm := fun u v ↦ by
    unfold fanWeight
    have hor : (u.val = 0 ∨ v.val = 0) ↔ (v.val = 0 ∨ u.val = 0) := or_comm
    have hadd : u.val + v.val = v.val + u.val := Nat.add_comm _ _
    simp only [hor, hadd]
  pos := fun u v _ ↦ by
    unfold fanWeight
    split_ifs <;> norm_num

private theorem three_le_fanWeight (n : ℕ) (u v : Fin n) :
    (3 : ℝ≥0) ≤ fanWeight n u v := by
  unfold fanWeight
  split_ifs <;> norm_num

private theorem fanWeight_spoke_le (n : ℕ) (u v : Fin n) (h : u.val = 0 ∨ v.val = 0) :
    fanWeight n u v ≤ 4 := by
  unfold fanWeight
  split_ifs <;> norm_num

private theorem three_mul_length_le_walkWeight {n : ℕ} {u v : Fin n}
    (p : (fanGraph n).Walk u v) : (3 : ℝ≥0) * p.length ≤ walkWeight (fanWeight n) p := by
  induction p with
  | nil => simp
  | @cons a b c _ p' ih =>
    rw [SimpleGraph.Walk.length_cons, walkWeight_cons, Nat.cast_add, Nat.cast_one]
    calc (3 : ℝ≥0) * (p'.length + 1) = 3 + 3 * p'.length := by ring
      _ ≤ fanWeight n a b + walkWeight (fanWeight n) p' :=
          add_le_add (three_le_fanWeight n a b) ih

/-- `fanWeight n` uses at most `3 ≤ 1 * (n + 1) ^ 1` distinct weight values, so it satisfies
`HasPolyWeights` with constants `C = 1, c = 1` for all `n ≥ 2`. -/
theorem fanWeight_hasPolyWeights {n : ℕ} (hn : 2 ≤ n) :
    HasPolyWeights (fanGraph n) (fanWeight n) 1 1 := by
  rw [hasPolyWeights_iff]
  refine ⟨{3, 4, 9}, ?_, ?_⟩
  · have h3 : ({(3 : ℝ≥0), 4, 9} : Finset ℝ≥0).card ≤ 3 := by
      calc ({(3 : ℝ≥0), 4, 9} : Finset ℝ≥0).card
          ≤ ({(4 : ℝ≥0), 9} : Finset ℝ≥0).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({(9 : ℝ≥0)} : Finset ℝ≥0).card + 1) + 1 := by
            have := Finset.card_insert_le (4 : ℝ≥0) ({9} : Finset ℝ≥0)
            omega
        _ = 3 := by simp
    simp only [Fintype.card_fin, one_mul, pow_one]
    omega
  · intro u v _
    unfold fanWeight
    split_ifs <;> simp

/-- Every shortest path in `(fanGraph n, fanWeight n)` has at most `2` edges (`n ≥ 1`). -/
theorem fanGraph_hasHopDiameter {n : ℕ} (hn : 1 ≤ n) :
    HasHopDiameter (fanGraph n) (fanWeight n) 2 := by
  rw [hasHopDiameter_iff]
  intro u v p hp
  have hw_le8 : wdist (fanGraph n) (fanWeight n) u v ≤ (8 : ℝ≥0) := by
    let z : Fin n := ⟨0, by omega⟩
    by_cases huz : u = z
    · by_cases hvz : v = z
      · subst huz; subst hvz; simp
      · have hadj : (fanGraph n).Adj u v :=
          ⟨by rw [huz]; exact Ne.symm hvz, Or.inl (by simp [huz, z])⟩
        calc wdist (fanGraph n) (fanWeight n) u v
            ≤ (fanWeight n u v : ℝ≥0∞) := wdist_le_weight_of_adj _ hadj
          _ ≤ ((4 : ℝ≥0) : ℝ≥0∞) :=
              ENNReal.coe_le_coe.mpr (fanWeight_spoke_le n u v (Or.inl (by simp [huz, z])))
          _ ≤ ((8 : ℝ≥0) : ℝ≥0∞) := by norm_num
    · by_cases hvz : v = z
      · have hadj : (fanGraph n).Adj u v :=
          ⟨by rw [hvz]; exact huz, Or.inr (Or.inl (by simp [hvz, z]))⟩
        calc wdist (fanGraph n) (fanWeight n) u v
            ≤ (fanWeight n u v : ℝ≥0∞) := wdist_le_weight_of_adj _ hadj
          _ ≤ ((4 : ℝ≥0) : ℝ≥0∞) :=
              ENNReal.coe_le_coe.mpr (fanWeight_spoke_le n u v (Or.inr (by simp [hvz, z])))
          _ ≤ ((8 : ℝ≥0) : ℝ≥0∞) := by norm_num
      · have h1 : (fanGraph n).Adj u z := ⟨huz, Or.inr (Or.inl rfl)⟩
        have h2 : (fanGraph n).Adj z v := ⟨Ne.symm hvz, Or.inl rfl⟩
        calc wdist (fanGraph n) (fanWeight n) u v
            ≤ wdist (fanGraph n) (fanWeight n) u z + wdist (fanGraph n) (fanWeight n) z v :=
              wdist_triangle _ _ _ _ _
          _ ≤ (fanWeight n u z : ℝ≥0∞) + (fanWeight n z v : ℝ≥0∞) :=
              add_le_add (wdist_le_weight_of_adj _ h1) (wdist_le_weight_of_adj _ h2)
          _ ≤ ((4 : ℝ≥0) : ℝ≥0∞) + ((4 : ℝ≥0) : ℝ≥0∞) :=
              add_le_add (ENNReal.coe_le_coe.mpr (fanWeight_spoke_le n u z (Or.inr rfl)))
                (ENNReal.coe_le_coe.mpr (fanWeight_spoke_le n z v (Or.inl rfl)))
          _ = ((8 : ℝ≥0) : ℝ≥0∞) := by norm_num
  have hwp : walkWeight (fanWeight n) p ≤ 8 := by
    have h1 := (isShortestPath_iff.mp hp).symm ▸ hw_le8
    exact ENNReal.coe_le_coe.mp h1
  have h3l : (3 : ℝ≥0) * p.length ≤ 8 := (three_mul_length_le_walkWeight p).trans hwp
  have h3l_nat : 3 * p.length ≤ 8 := by exact_mod_cast h3l
  omega

/-- `fanGraph n` has at least `n` edges whenever `n ≥ 3` (all `n - 1` spokes plus rim edge
`{1, 2}`), satisfying the standing assumption `m = Ω(n)` with `c_m = 1`. -/
theorem fanGraph_edgeCard_ge {n : ℕ} (hn : 3 ≤ n) : n ≤ edgeCard (fanGraph n) := by
  classical
  rw [edgeCard_eq]
  let z : Fin n := ⟨0, by omega⟩
  let u1 : Fin n := ⟨1, by omega⟩
  let u2 : Fin n := ⟨2, by omega⟩
  let spokes : Finset (Sym2 (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).filter fun i ↦ i ≠ z).image fun i ↦ s(z, i)
  have hspokes_sub : spokes ⊆ (fanGraph n).edgeFinset := by
    intro e he
    simp only [spokes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨hi.symm, Or.inl rfl⟩
  have hspokes_card : spokes.card = n - 1 := by
    rw [Finset.card_image_of_injOn]
    · have : ((Finset.univ : Finset (Fin n)).filter fun i ↦ i ≠ z) = Finset.univ.erase z := by
        ext x; simp [Finset.mem_erase]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
    · intro a ha b _ hab
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨_, rfl⟩ | ⟨_, haz⟩
      · rfl
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact absurd haz ha
  have hrim_mem : s(u1, u2) ∈ (fanGraph n).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨by simp [u1, u2, Fin.ext_iff], Or.inr (Or.inr (Or.inl rfl))⟩
  have hrim_not : s(u1, u2) ∉ spokes := by
    simp only [spokes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro i _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [z, u1, u2, Fin.ext_iff] at h0
  have hsub : insert s(u1, u2) spokes ⊆ (fanGraph n).edgeFinset :=
    Finset.insert_subset hrim_mem hspokes_sub
  have hcard : (insert s(u1, u2) spokes).card = n := by
    rw [Finset.card_insert_of_notMem hrim_not, hspokes_card]; omega
  exact hcard.symm.trans_le (Finset.card_le_card hsub)

/-- Constant sensitivity `f(n) = 1` satisfies `IsSublogRatio` (`1 = o(log n / log log n)`). -/
theorem const_one_isSublogRatio : IsSublogRatio (fun _ ↦ 1) := by
  rw [isSublogRatio_iff]
  have hlog_div : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) / Real.sqrt x) Filter.atTop (nhds 0) := by
      have hsqrt : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop.mpr fun b ↦
          Filter.eventually_atTop.mpr ⟨max 0 b ^ 2, fun x hx ↦ by
            have h1 := Real.sqrt_le_sqrt hx
            rw [Real.sqrt_sq (le_max_left 0 b)] at h1
            exact le_trans (le_max_right 0 b) h1⟩
      simpa using tendsto_const_nhds.div_atTop hsqrt
    refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun x hx ↦
        div_nonneg (Real.log_nonneg hx) (by linarith)⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩) hupper
    have hxpos : 0 < x := by linarith
    have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hlog : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
        rw [Real.log_sqrt (le_of_lt hxpos)]; ring
      have h2 := Real.log_le_sub_one_of_pos hspos
      linarith
    rw [div_le_div_iff₀ hxpos hspos]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hxpos)
    nlinarith only [hlog, hsq, hspos]
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x)
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using hlog_div.comp Real.tendsto_log_atTop
  simpa [Function.comp_def] using h1.comp tendsto_natCast_atTop_atTop

/-! ### Unconditional non-degenerate witnesses for all 7 numbered results -/

/-- Joint non-degenerate witness for **Lemma 1** (`lemma_spanner_proxy`) on `fanGraph 6` with
non-empty failure set `F = {s(0, 1)}` and `k = 2`. -/
theorem witness_lemma_spanner_proxy :
    let G := fanGraph 6
    let w := fanWeight 6
    let F : Finset (Sym2 (Fin 6)) := {s(⟨0, by omega⟩, ⟨1, by omega⟩)}
    let Gi := deleteEdgeSet G F
    F.Nonempty ∧
    IsCompatibleSpannerOracle Gi w ((2 * 2 - 1 : ℕ) : ℝ≥0∞)
      (cappedSpanner Gi w 2) (cappedQuery Gi w 2) ∧
    rdist G w ⟨1, by omega⟩ ⟨4, by omega⟩ F ≤
      cappedQuery Gi w 2 ⟨1, by omega⟩ ⟨4, by omega⟩ ∧
    cappedQuery Gi w 2 ⟨1, by omega⟩ ⟨4, by omega⟩ ≤
      ((2 * 2 - 1 : ℕ) : ℝ≥0∞) * wdist Gi w ⟨1, by omega⟩ ⟨4, by omega⟩ := by
  dsimp only
  let G := fanGraph 6
  let w := fanWeight 6
  let F : Finset (Sym2 (Fin 6)) := {s(⟨0, by omega⟩, ⟨1, by omega⟩)}
  let Gi := deleteEdgeSet G F
  have hcomp := capped_compatible ((fanWeight_isPosWeight 6).mono (deleteEdgeSet_le G F))
    (k := 2) (by norm_num)
  have hdisj : ∀ e ∈ F, e ∉ (cappedSpanner Gi w 2).edgeSet := by
    intro e he hmem
    have hle := (isWeightedSpanner_iff.mp hcomp.isWeightedSpanner).1
    have hmem_gi := SimpleGraph.edgeSet_mono hle hmem
    induction e using Sym2.ind with
    | _ a b => exact (deleteEdgeSet_adj.mp hmem_gi).2 he
  have hlem1 := lemma_spanner_proxy (deleteEdgeSet_le G F) hcomp
    ⟨1, by omega⟩ ⟨4, by omega⟩ F hdisj
  exact ⟨Finset.singleton_nonempty _, hcomp, hlem1.1, hlem1.2⟩

/-- Joint non-degenerate witness for **Lemma 2** (`lemma_derand_pivots`) on `fanGraph 6` with
Karthik–Parter's deterministic `(6, 1)`-RPC. -/
theorem witness_lemma_derand_pivots :
    let G := fanGraph 6
    let w := fanWeight 6
    let _ : Fintype (DetRPCIdx (edgeCard G) 6 1) := Fintype.ofFinite _
    let B := detPivotSet G w (detRPCSubgraph G 6 1 (by norm_num) (by norm_num)) 6 1
    ((B.card : ℝ) ≤
      24 * ((1 : ℝ) * (6 : ℝ) / (6 : ℝ)) *
        (1 + Real.log ((Fintype.card (DetRPCIdx (edgeCard G) 6 1) : ℝ) * (6 : ℝ) ^ 2 + 1))) ∧
    (∀ (s t : Fin 6) (F : Finset (Sym2 (Fin 6))), F.card ≤ 1 → rdist G w s t F < ⊤ →
      (∀ p : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F p → 6 ≤ 2 * p.length) →
      ∃ p : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F p ∧ ∃ x ∈ B, x ∈ p.support) := by
  dsimp only
  let _ : Fintype (DetRPCIdx (edgeCard (fanGraph 6)) 6 1) := Fintype.ofFinite _
  have h2 := lemma_derand_pivots (fanWeight_isPosWeight 6)
    (detRPC_isRPC (fanGraph 6) (fanWeight 6) (L := 6) (f := 1) (by norm_num) (by norm_num))
    (by simp) (by norm_num) (by norm_num)
  refine ⟨?_, h2.2.1⟩
  simpa only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat] using h2.1

/-- Joint non-degenerate witness for **Lemma 4** (`lemma_spanner_for_pivots`) on `fanGraph 6` with
`k = 2`, `f = 1`, `L = 6`, and non-empty failure set `F = {s(0, 1)}`. -/
theorem witness_lemma_spanner_for_pivots :
    let G := fanGraph 6
    let w := fanWeight 6
    let F : Finset (Sym2 (Fin 6)) := {s(⟨0, by omega⟩, ⟨1, by omega⟩)}
    have hF : F.card ≤ 1 := by simp [F]
    let B := largeDiamPivots G w 1 6 (by norm_num) (by norm_num)
    let sAux : AuxVert B ⟨1, by omega⟩ ⟨4, by omega⟩ := ⟨⟨1, by omega⟩, Or.inr (Or.inl rfl)⟩
    let tAux : AuxVert B ⟨1, by omega⟩ ⟨4, by omega⟩ := ⟨⟨4, by omega⟩, Or.inr (Or.inr rfl)⟩
    F.Nonempty ∧
    rdist G w ⟨1, by omega⟩ ⟨4, by omega⟩ F ≤
      wdist (auxGraph G w 2 1 6 (by norm_num) (by norm_num) ⟨1, by omega⟩ ⟨4, by omega⟩ F hF)
        (auxWeight G w 2 1 6 (by norm_num) (by norm_num) ⟨1, by omega⟩ ⟨4, by omega⟩ F hF)
        sAux tAux := by
  dsimp only
  have hF : ({s(⟨0, by omega⟩, ⟨1, by omega⟩)} : Finset (Sym2 (Fin 6))).card ≤ 1 := by simp
  have h4 := lemma_spanner_for_pivots (fanWeight_isPosWeight 6) (k := 2) (f := 1) (L := 6)
    (by norm_num) (by norm_num) (by norm_num) ⟨1, by omega⟩ ⟨4, by omega⟩
    {s(⟨0, by omega⟩, ⟨1, by omega⟩)} hF
  exact ⟨Finset.singleton_nonempty _, h4.1⟩

/-- Joint non-degenerate witness for **Theorem 1** (`theorem_small_diameter`): there exists
`N₀ ≥ 16` such that the concrete non-degenerate fan graph `(fanGraph N₀, fanWeight N₀)` satisfies
every hypothesis and conclusion of both Part 1 (randomized) and Part 2 (deterministic) at `k = 2`,
`D = 2`, `f(n) = 1`. -/
theorem witness_theorem_small_diameter :
    ∃ N₀ : ℕ, ∃ _hN0 : 16 ≤ N₀, fanGraph N₀ ≠ ⊥ ∧ fanGraph N₀ ≠ ⊤ ∧
      HasPolyWeights (fanGraph N₀) (fanWeight N₀) 1 1 ∧
      HasHopDiameter (fanGraph N₀) (fanWeight N₀) 2 ∧
      IsFDSO (fanGraph N₀) (fanWeight N₀) 1 ((2 * 2 - 1 : ℕ) : ℝ≥0∞)
        (detSmallDiamQuery (fanGraph N₀) (fanWeight N₀) 2 1 2
          (by simp; omega) (by norm_num) (by norm_num)) := by
  obtain ⟨N₀, hN0, hmain⟩ := theorem_small_diameter.{0} (f := fun _ ↦ 1) (fun _ ↦ le_rfl)
    const_one_isSublogRatio (c_m := 1) (c := 1) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hcm : (1 : ℝ) * (Fintype.card (Fin N₀) : ℝ) ≤ (edgeCard (fanGraph N₀) : ℝ) := by
    simp only [Fintype.card_fin, one_mul]
    exact_mod_cast fanGraph_edgeCard_ge (by omega)
  have hres := hmain (fanGraph N₀) (fanWeight N₀) 2 2 (by simp) hcm
    (fanWeight_isPosWeight N₀) (by norm_num) (by norm_num) (fanGraph_hasHopDiameter (by omega))
  have hdet := hres.2 (by simp; omega) (by norm_num)
  have hnd := fanGraph_nondegenerate (n := N₀) (by omega)
  exact ⟨N₀, hN0, hnd.1, hnd.2, fanWeight_hasPolyWeights (by omega),
    fanGraph_hasHopDiameter (by omega), hdet.1⟩

/-- Joint non-degenerate witness for **Corollary 1** (`corollary_polylog_diameter`) on
`(fanGraph N₀, fanWeight N₀)` with `k = 2`, `D = 2`, `f(n) = 1`. -/
theorem witness_corollary_polylog_diameter :
    ∃ N₀ : ℕ, ∃ _hN0 : 16 ≤ N₀, fanGraph N₀ ≠ ⊥ ∧ fanGraph N₀ ≠ ⊤ ∧
      HasHopDiameter (fanGraph N₀) (fanWeight N₀) 2 ∧
      IsFDSO (fanGraph N₀) (fanWeight N₀) 1 ((2 * 2 - 1 : ℕ) : ℝ≥0∞)
        (detSmallDiamQuery (fanGraph N₀) (fanWeight N₀) 2 1 2
          (by simp; omega) (by norm_num) (by norm_num)) := by
  obtain ⟨N₀, hN0, hmain⟩ := corollary_polylog_diameter.{0} (f := fun _ ↦ 1) (fun _ ↦ le_rfl)
    const_one_isSublogRatio (c_m := 1) (C_D := 2) (d := 1) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hcm : (1 : ℝ) * (Fintype.card (Fin N₀) : ℝ) ≤ (edgeCard (fanGraph N₀) : ℝ) := by
    simp only [Fintype.card_fin, one_mul]
    exact_mod_cast fanGraph_edgeCard_ge (by omega)
  have hD_le : (2 : ℝ) ≤ 2 * (Real.log (Fintype.card (Fin N₀))) ^ 1 := by
    simp only [Fintype.card_fin, pow_one]
    have := log_ge_two_of_sixteen_le hN0
    linarith
  have hres := hmain (fanGraph N₀) (fanWeight N₀) 2 2 (by simp; omega) (by simp) hcm
    (fanWeight_isPosWeight N₀) (by norm_num) (fanGraph_hasHopDiameter (by omega)) hD_le
  have hnd := fanGraph_nondegenerate (n := N₀) (by omega)
  exact ⟨N₀, hN0, hnd.1, hnd.2, fanGraph_hasHopDiameter (by omega), hres.1⟩

/-- Joint non-degenerate witness for **Lemma 3** (`lemma_query_time_large_diameter`) and
**Theorem 2** (`theorem_large_diameter`) on `(fanGraph N₀, fanWeight N₀)` with `k = 2`,
`f(n) = 1`, `α = 1 / 2`, `ε = 1 / 2`. -/
theorem witness_theorem_large_diameter :
    ∃ N₀ : ℕ, ∃ _hN0 : 16 ≤ N₀, fanGraph N₀ ≠ ⊥ ∧ fanGraph N₀ ≠ ⊤ ∧
      HasPolyWeights (fanGraph N₀) (fanWeight N₀) 1 1 ∧
      let L := largeDiamL (Fintype.card (Fin N₀)) 1 (1 / 2)
      have hL2 : 2 ≤ L := (two_le_largeDiamL (by simp; omega) (1 / 2)).1
      IsFDSO (fanGraph N₀) (fanWeight N₀) 1 ((2 * 2 - 1 : ℕ) : ℝ≥0∞)
        (largeDiamQuery (fanGraph N₀) (fanWeight N₀) 2 1 L (by norm_num) hL2) := by
  obtain ⟨N₀, hN0, hmain⟩ := theorem_large_diameter.{0} (f := fun _ ↦ 1) (fun _ ↦ le_rfl)
    const_one_isSublogRatio (c_m := 1) (α := 1 / 2) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcm : (1 : ℝ) * (Fintype.card (Fin N₀) : ℝ) ≤ (edgeCard (fanGraph N₀) : ℝ) := by
    simp only [Fintype.card_fin, one_mul]
    exact_mod_cast fanGraph_edgeCard_ge (by omega)
  have hres := hmain (fanGraph N₀) (fanWeight N₀) 2 (by simp) hcm
    (fanWeight_isPosWeight N₀) (by norm_num)
  have hnd := fanGraph_nondegenerate (n := N₀) (by omega)
  exact ⟨N₀, hN0, hnd.1, hnd.2, fanWeight_hasPolyWeights (by omega), hres.1⟩

end Papers.arxiv_2304_14184
