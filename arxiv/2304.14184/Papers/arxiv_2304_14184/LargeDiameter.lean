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

public import Papers.arxiv_2304_14184.Asymptotics
public import Papers.arxiv_2304_14184.PivotSpanner

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Diameter Distance Sensitivity Oracles (Lemma 3 & Theorem 2)

Formalization of Sections 4.2–4.3 (`main.tex:833-910`), Appendix proofs (`main.tex:1102-1143`),
**Lemma 3** (`lem:query_time_large_diameter`, `main.tex:892-896`), and **Theorem 2**
(`thm:large_diameter`, `main.tex:419-428`).

## Main definitions

* `Papers.arxiv_2304_14184.largeDiamQueryTimed`, `largeDiamQuery`: step-counted query and
  distance estimate for the deterministic large-diameter $f$-DSO.
* `Papers.arxiv_2304_14184.largeDiamSpace`, `largeDiamPreprocCost`: exact space and
  preprocessing operation counts for the large-diameter $f$-DSO.
* `Papers.arxiv_2304_14184.largeDiamL`: hop threshold
  $L = \min(n, \max(2, \lceil n^{\alpha / (f + 1)} \rceil))$.

## Main results

* `Papers.arxiv_2304_14184.largeDiamQuery_isFDSO`: deterministic $(2k - 1)$-stretch correctness.
* `Papers.arxiv_2304_14184.largeDiamQueryTimed_steps_le`: non-asymptotic query-time bound.
* `Papers.arxiv_2304_14184.lemma_query_time_large_diameter`: **Lemma 3**
  (`lem:query_time_large_diameter`, `main.tex:892-896`).
* `Papers.arxiv_2304_14184.theorem_large_diameter`: **Theorem 2** (`thm:large_diameter`,
  `main.tex:419-428`).
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2304_14184

universe u

section LargeDiameterCore

variable {V : Type u} [Fintype V]

/-! ### Large-diameter $f$-DSO query, space, preprocessing, and correctness -/

/-- Executable step-counted query for the large-diameter $f$-DSO (`main.tex:871-890`):
1. Generates `𝒢_F` via `detRPCQueryIndices` (`detRPCQueryGenCost` steps),
2. Computes `d̂₁ = min_{j} D_{idxs j}(s, t)` via `cappedQueryTimed`,
3. Merges the `q` pivot spanners `T_{idxs j}` and queries `D_{idxs j}(s, x)` / `D_{idxs j}(x, t)`
   for all `x ∈ B` to assemble `H^F`,
4. Runs Dijkstra on `H^F` (`(mergedEdges + |B| + 2) * (clog 2 (|B| + 4) + 1)` ops) for
   `d̂₂ = d_{H^F}(s, t)` and returns `min d̂₁ d̂₂`. -/
noncomputable def largeDiamQueryTimed (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) (s t : V) (F : Finset (Sym2 V)) (hF : F.card ≤ f) :
    ℝ≥0∞ × ℕ :=
  let B := largeDiamPivots G w f L hf hL
  let q := detRPCAlphabet (edgeCard G) L f
  let idxs := detRPCQueryIndices G L f hf hL F hF
  let d1 : ℝ≥0∞ :=
    ⨅ j : Fin q, cappedQuery (detRPCSubgraph G L f hf hL (idxs j)) w k s t
  let d2 : ℝ≥0∞ :=
    wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
      ⟨s, Or.inr (Or.inl rfl)⟩ ⟨t, Or.inr (Or.inr rfl)⟩
  let genSteps := detRPCQueryGenCost G L f hf hL F
  let d1Steps := ∑ j : Fin q, (cappedQueryTimed (detRPCSubgraph G L f hf hL (idxs j)) w k s t).2
  let epSteps := ∑ j : Fin q, ∑ x ∈ B,
    ((cappedQueryTimed (detRPCSubgraph G L f hf hL (idxs j)) w k s x).2 +
      (cappedQueryTimed (detRPCSubgraph G L f hf hL (idxs j)) w k x t).2)
  let mergedEdges := (∑ j : Fin q, edgeCard (pivotSpanner G w k f L hf hL (idxs j))) +
    2 * q * B.card
  let dijkSteps := (mergedEdges + (B.card + 2)) * (Nat.clog 2 (B.card + 4) + 1)
  (min d1 d2, genSteps + d1Steps + epSteps + dijkSteps)

/-- Distance estimate returned by `largeDiamQueryTimed` (totalized to `⊤` if `|F| > f`). -/
noncomputable def largeDiamQuery (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) (s t : V) (F : Finset (Sym2 V)) : ℝ≥0∞ :=
  if hF : F.card ≤ f then (largeDiamQueryTimed G w k f L hf hL s t F hF).1 else ⊤

/-- Total space of the large-diameter $f$-DSO (`main.tex:864-865`): for each deterministic RPC
subgraph, stores `cappedSpace` and the edges of `pivotSpanner`, plus the pivot set `B`. -/
noncomputable def largeDiamSpace (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) : ℕ := by
  classical
  let _ : Fintype (DetRPCIdx (edgeCard G) L f) := Fintype.ofFinite _
  exact (largeDiamPivots G w f L hf hL).card +
    ∑ idx : DetRPCIdx (edgeCard G) L f,
      (cappedSpace (detRPCSubgraph G L f hf hL idx) w k +
        edgeCard (pivotSpanner G w k f L hf hL idx))

/-- Total preprocessing operation count of the large-diameter $f$-DSO (`main.tex:850-857`):
deterministic RPC encoding + subgraph distance oracles + Lemma 2 pivots & distance table +
building the dense pivot graphs `H_idx` and their spanners `T_idx`. -/
noncomputable def largeDiamPreprocCost (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) : ℕ := by
  classical
  let _ : Fintype (DetRPCIdx (edgeCard G) L f) := Fintype.ofFinite _
  let B := largeDiamPivots G w f L hf hL
  let encCost :=
    ∑ e : EdgeType G,
      (lchEncodeTimed (one_le_detRPCFieldExp (edgeCard G) L f)
        (detRPCMsgLen (edgeCard G) L f) (detRPCMsgLen_le_pow hf hL)
        (detRPCEdgeMsg G L f e)).2
  let doCost := ∑ idx : DetRPCIdx (edgeCard G) L f,
    (edgeCard G + Fintype.card V + cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k)
  let pivCost := pivotPreprocCost G w (detRPCSubgraph G L f hf hL) L f
  let spCost := ∑ idx : DetRPCIdx (edgeCard G) L f,
    if B.card = 0 then 0
    else B.card ^ 2 + cappedPreprocCost (pivotDenseGraph G w f L hf hL idx)
      (pivotDenseWeight G w f L hf hL idx) (kCap B.card k)
  exact encCost + doCost + pivCost + spCost

/-- Deterministic `(2k - 1)`-stretch correctness of `largeDiamQuery` (`main.tex:1108-1124`). -/
theorem largeDiamQuery_isFDSO {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L) :
    IsFDSO G w f ((2 * k - 1 : ℕ) : ℝ≥0∞) (largeDiamQuery G w k f L hf hL) := by
  rw [isFDSO_iff]
  intro s t F hF
  unfold largeDiamQuery
  split_ifs
  unfold largeDiamQueryTimed
  dsimp only
  have hsound := detRPC_queryIndices_sound G w hf hL F hF
  have hlem4 := lemma_spanner_for_pivots hw hk hf hL s t F hF
  dsimp only at hlem4
  constructor
  · refine le_min ?_ hlem4.1
    refine le_iInf fun j ↦ ?_
    have hSub := detRPCSubgraph_le G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)
    have hdo := isDistanceOracle_iff.mp (capped_compatible (hw.mono hSub) hk).isDistanceOracle s t
    exact (rdist_le_wdist_of_disjoint hSub (hsound.1 j) s t).trans hdo.1
  · by_cases hshort : ∃ p : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F p ∧ p.length ≤ L
    · obtain ⟨j, hj_dist⟩ := hsound.2 s t hshort
      have hSub := detRPCSubgraph_le G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)
      have hdo := isDistanceOracle_iff.mp (capped_compatible (hw.mono hSub) hk).isDistanceOracle s t
      refine (min_le_left _ _).trans ?_
      calc (⨅ j' : Fin (detRPCAlphabet (edgeCard G) L f),
              cappedQuery (detRPCSubgraph G L f hf hL
                (detRPCQueryIndices G L f hf hL F hF j')) w k s t)
          ≤ cappedQuery (detRPCSubgraph G L f hf hL
              (detRPCQueryIndices G L f hf hL F hF j)) w k s t := iInf_le _ j
        _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) *
              wdist (detRPCSubgraph G L f hf hL
                (detRPCQueryIndices G L f hf hL F hF j)) w s t := hdo.2
        _ = ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w s t F := by rw [hj_dist]
    · push Not at hshort
      exact (min_le_right _ _).trans (hlem4.2 hshort)

/-- **Non-asymptotic query-time bound for Lemma 3** (`main.tex:1125-1140`):
for any `16 ≤ n`, `1 ≤ k`, `1 ≤ f`, `(f : ℝ) ≤ Real.log n`, and `2 ≤ L ≤ n`,
`((largeDiamQueryTimed G w k f L hf hL s t F hF).2 : ℝ)` is bounded by
`10 ^ 10 * (Real.log n) ^ 11 * (n ^ (1 + 1 / k) / L ^ (1 / k))`. -/
theorem largeDiamQueryTimed_steps_le {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f L : ℕ} (hn : 16 ≤ Fintype.card V) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hf_log : (f : ℝ) ≤ Real.log (Fintype.card V)) (hL2 : 2 ≤ L) (hLn : L ≤ Fintype.card V)
    (s t : V) {F : Finset (Sym2 V)} (hF : F.card ≤ f) :
    let n := Fintype.card V
    ((largeDiamQueryTimed G w k f L hf hL2 s t F hF).2 : ℝ) ≤
      (10 : ℝ) ^ 10 * (Real.log (n : ℝ)) ^ 11 *
        ((n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
  classical
  set n := Fintype.card V
  set m := edgeCard G
  set B := largeDiamPivots G w f L hf hL2
  set q := detRPCAlphabet m L f
  have hm : m < n ^ 2 := edgeCard_lt_sq G (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_two_of_sixteen_le hn
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := one_le_log_log_of_sixteen_le hn
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hlogL_ge : (1 / 2 : ℝ) ≤ Real.log (L : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact le_trans hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hL2))
  -- 1. Bound `q ≤ 52 * f * L * log n`
  have hq_le : (q : ℝ) ≤ 52 * (f : ℝ) * (L : ℝ) * Real.log (n : ℝ) := by
    have hbase := detRPCAlphabet_le (by omega : 2 ≤ n) hm hf hL2
    have hdiv : Real.log (n : ℝ) / Real.log (L : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hlogL_ge, hlogn_ge2]
    have hratio_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log (L : ℝ) := by
      rw [one_le_div (by linarith)]
      exact Real.log_le_log hL_pos (by exact_mod_cast hLn)
    have h4L : 4 * (L : ℝ) + 6 ≤
        10 * (f : ℝ) * (L : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ)) := by
      have hL2r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      have h1 : 4 * (L : ℝ) + 6 ≤ 10 * (L : ℝ) := by linarith
      have h2 : (10 * (L : ℝ)) * 1 ≤
          (10 * (L : ℝ)) * ((f : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ))) :=
        mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hf1 hratio_ge1) (by positivity)
      linarith
    have h26 : (q : ℝ) ≤ 26 * (f : ℝ) * (L : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 26 * (f : ℝ) * (L : ℝ))
    linarith
  -- 2. Bound `1 + log (|DetRPCIdx| * n^2 + 1) ≤ 12 * f * log n`
  have hlogG_le : 1 + Real.log ((Nat.card (DetRPCIdx m L f) : ℝ) * (n : ℝ) ^ 2 + 1) ≤
      12 * (f : ℝ) * Real.log (n : ℝ) := by
    have hq1_le_n4 : (q : ℝ) + 1 ≤ (n : ℝ) ^ 4 := by
      have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) := by
        have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          rw [Real.log_sqrt (le_of_lt hn_pos)]; ring
        have hle : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)) (by linarith)
        have h2 : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
        calc (Real.log (n : ℝ)) ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by linarith) h2 2
          _ = 4 * (Real.sqrt (n : ℝ) ^ 2) := by ring
          _ = 4 * (n : ℝ) := by rw [Real.sq_sqrt (le_of_lt hn_pos)]
      have hLn_r : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLn
      have h53 : 53 * (f : ℝ) * (L : ℝ) * Real.log (n : ℝ) ≤ 212 * (n : ℝ) ^ 2 := by
        have h1 : (f : ℝ) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
          nlinarith only [hf_log, hlogn_ge2]
        have h2 : 53 * ((f : ℝ) * Real.log (n : ℝ)) * (L : ℝ) ≤
            53 * (4 * (n : ℝ)) * (n : ℝ) := by
          have ha : 53 * ((f : ℝ) * Real.log (n : ℝ)) ≤ 53 * (4 * (n : ℝ)) := by linarith
          exact mul_le_mul ha hLn_r (by positivity) (by positivity)
        linarith
      have h1_le : (1 : ℝ) ≤ (f : ℝ) * (L : ℝ) * Real.log (n : ℝ) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hf1 (by exact_mod_cast (by omega : 1 ≤ L)))
          (by linarith)
      have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h212_le : 212 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        have h256 : (212 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn16_r]
        have := mul_le_mul_of_nonneg_right h256 (sq_nonneg (n : ℝ))
        linarith
      linarith
    have hcard_le : (Nat.card (DetRPCIdx m L f) : ℝ) ≤ (n : ℝ) ^ (4 * (f + 1)) := by
      have hreal : (Nat.card (DetRPCIdx m L f) : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f := by
        exact_mod_cast card_detRPCIdx_le m L f
      calc (Nat.card (DetRPCIdx m L f) : ℝ)
          ≤ ((q : ℝ) + 1) ^ (f + 1) := by
            rw [pow_succ']
            exact hreal.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        _ ≤ ((n : ℝ) ^ 4) ^ (f + 1) := pow_le_pow_left₀ (by positivity) hq1_le_n4 (f + 1)
        _ = (n : ℝ) ^ (4 * (f + 1)) := by rw [← pow_mul]
    have harg_le : (Nat.card (DetRPCIdx m L f) : ℝ) * (n : ℝ) ^ 2 + 1 ≤
        (n : ℝ) ^ (4 * f + 7) := by
      have h1 : (Nat.card (DetRPCIdx m L f) : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (4 * f + 6) := by
        calc (Nat.card (DetRPCIdx m L f) : ℝ) * (n : ℝ) ^ 2
            ≤ (n : ℝ) ^ (4 * (f + 1)) * (n : ℝ) ^ 2 := by gcongr
          _ = (n : ℝ) ^ (4 * f + 6) := by rw [← pow_add, show 4 * (f + 1) + 2 = 4 * f + 6 by omega]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (4 * f + 6) := one_le_pow₀ (by linarith)
      have hpow : (n : ℝ) ^ (4 * f + 7) = (n : ℝ) * (n : ℝ) ^ (4 * f + 6) := by
        rw [show 4 * f + 7 = (4 * f + 6) + 1 by omega, pow_succ']
      nlinarith only [h1, hn2, hge1, hpow]
    have hlog_arg : Real.log ((Nat.card (DetRPCIdx m L f) : ℝ) * (n : ℝ) ^ 2 + 1) ≤
        ((4 * f + 7 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      have hpos : 0 < (Nat.card (DetRPCIdx m L f) : ℝ) * (n : ℝ) ^ 2 + 1 := by positivity
      have := Real.log_le_log hpos harg_le
      rwa [Real.log_pow] at this
    push_cast at hlog_arg
    nlinarith only [hlog_arg, hf1, hlogn_ge2]
  -- 3. Bound `|B| ≤ 288 * f^2 * (n / L) * log n`
  have hB_le : (B.card : ℝ) ≤ 288 * (f : ℝ) ^ 2 * ((n : ℝ) / (L : ℝ)) * Real.log (n : ℝ) := by
    have hcardB := card_largeDiamPivots_le hw (by omega : 1 ≤ n) hf hL2
    have hmul := mul_le_mul_of_nonneg_left hlogG_le
      (by positivity : 0 ≤ 24 * ((f : ℝ) * (n : ℝ) / (L : ℝ)))
    have hre : 24 * ((f : ℝ) * (n : ℝ) / (L : ℝ)) * (12 * (f : ℝ) * Real.log (n : ℝ)) =
        288 * (f : ℝ) ^ 2 * ((n : ℝ) / (L : ℝ)) * Real.log (n : ℝ) := by ring
    exact hcardB.trans (hmul.trans_eq hre)
  have hB_le_n : B.card ≤ n := (Finset.card_le_univ B).trans_eq Finset.card_univ
  -- Reference target `T := n ^ (1 + 1/k) / L ^ (1/k)`
  set T : ℝ := (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  have hT_ge_n : (n : ℝ) ≤ T := by
    have hLn_r : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLn
    have hpow : (L : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow (le_of_lt hL_pos) hLn_r (by positivity)
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      (one_le_div (Real.rpow_pos_of_pos hL_pos _)).mpr hpow
    have hT_eq : T = (n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
      unfold T
      rw [Real.rpow_add hn_pos, Real.rpow_one, mul_div_assoc]
    rw [hT_eq]
    exact le_mul_of_one_le_right (le_of_lt hn_pos) hge1
  have hT_pos : 0 < T := lt_of_lt_of_le hn_pos hT_ge_n
  -- 4. Bound `q * |B| ^ (1 + 1/k) ≤ 52 * 288^2 * (log n)^8 * T`
  have hqB_rpow : (q : ℝ) * ((B.card : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ≤
      (52 * 288 ^ 2) * (Real.log (n : ℝ)) ^ 8 * T := by
    have h1k_le2 : 1 + (1 : ℝ) / (k : ℝ) ≤ 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
      linarith
    have hB_rpow_eq : (B.card : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) =
        (B.card : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
      by_cases hB0 : B.card = 0
      · rw [hB0, Nat.cast_zero, zero_mul, Real.zero_rpow (by positivity)]
      · have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB0
        rw [Real.rpow_add hBpos, Real.rpow_one]
    rw [hB_rpow_eq]
    have hfac_ge1 : (1 : ℝ) ≤ 288 * (f : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have hf2 : (1 : ℝ) ≤ (f : ℝ) ^ 2 := one_le_pow₀ hf1
      nlinarith only [hf2, hlogn_ge2]
    have hB_pow : (B.card : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) ≤
        (288 * (f : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2 *
          ((n : ℝ) / (L : ℝ)) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
      have hrew : 288 * (f : ℝ) ^ 2 * ((n : ℝ) / (L : ℝ)) * Real.log (n : ℝ) =
          (288 * (f : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) / (L : ℝ)) := by ring
      calc (B.card : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))
          ≤ ((288 * (f : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) / (L : ℝ))) ^
              (1 + (1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (hrew ▸ hB_le) (by positivity)
        _ = (288 * (f : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (1 + (1 : ℝ) / (k : ℝ)) *
              ((n : ℝ) / (L : ℝ)) ^ (1 + (1 : ℝ) / (k : ℝ)) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (288 * (f : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (2 : ℝ) *
              ((n : ℝ) / (L : ℝ)) ^ (1 + (1 : ℝ) / (k : ℝ)) := by gcongr
        _ = (288 * (f : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2 *
              ((n : ℝ) / (L : ℝ)) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
            rw [Real.rpow_two]
    have hL_cancel : (L : ℝ) * ((n : ℝ) / (L : ℝ)) ^ (1 + (1 : ℝ) / (k : ℝ)) = T := by
      rw [Real.div_rpow (le_of_lt hn_pos) (le_of_lt hL_pos),
        Real.rpow_add hL_pos, Real.rpow_one]
      unfold T
      field_simp [ne_of_gt hL_pos, ne_of_gt (Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / (k : ℝ)))]
    have hf5 : (f : ℝ) ^ 5 ≤ (Real.log (n : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hf_log 5
    calc (q : ℝ) * (B.card : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))
        ≤ (52 * (f : ℝ) * (L : ℝ) * Real.log (n : ℝ)) *
            ((288 * (f : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2 *
              ((n : ℝ) / (L : ℝ)) ^ (1 + (1 : ℝ) / (k : ℝ))) :=
          mul_le_mul hq_le hB_pow (by positivity) (by positivity)
      _ = (52 * 288 ^ 2) * (f : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 3 *
            ((L : ℝ) * ((n : ℝ) / (L : ℝ)) ^ (1 + (1 : ℝ) / (k : ℝ))) := by ring
      _ = (52 * 288 ^ 2) * (f : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 3 * T := by rw [hL_cancel]
      _ ≤ (52 * 288 ^ 2) * (Real.log (n : ℝ)) ^ 5 * (Real.log (n : ℝ)) ^ 3 * T := by gcongr
      _ = (52 * 288 ^ 2) * (Real.log (n : ℝ)) ^ 8 * T := by ring
  -- 5. Bound all four additive pieces of `largeDiamQueryTimed.2`
  have hclog_B1 : ((max 1 (Nat.clog 2 (B.card + 1)) : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hle : max 1 (Nat.clog 2 (B.card + 1)) ≤ Nat.clog 2 (n + 2) + 1 := by
      have : Nat.clog 2 (B.card + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
      omega
    exact le_trans (by exact_mod_cast hle) (clog_add_two_le_four_log hn)
  have hclog_B4 : ((Nat.clog 2 (B.card + 4) + 1 : ℕ) : ℝ) ≤ 5 * Real.log (n : ℝ) := by
    have h1 : (Nat.clog 2 (B.card + 4) : ℝ) ≤ 2 * Real.log ((B.card + 4 : ℕ) : ℝ) + 1 :=
      clog_le_two_log_add_one (by omega)
    have h2n : ((B.card + 4 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : B.card + 4 ≤ 2 * n := by omega
      exact_mod_cast this
    have hlog2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
        _ = 1 := Real.log_exp 1
    have h3 : Real.log ((B.card + 4 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity) h2n
      rwa [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at this
    push_cast; linarith
  have hlogB_le : 1 + Real.log ((max 1 B.card : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hle : ((max 1 B.card : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast max_le (by omega) hB_le_n
    have h1 := Real.log_le_log (by exact_mod_cast (le_max_left 1 B.card)) hle
    linarith
  have hqB_lin : (q : ℝ) * (B.card : ℝ) ≤ (52 * 288) * (Real.log (n : ℝ)) ^ 5 * T := by
    have h1 := mul_le_mul hq_le hB_le (Nat.cast_nonneg _) (by positivity)
    have hre : (52 * (f : ℝ) * (L : ℝ) * Real.log (n : ℝ)) *
        (288 * (f : ℝ) ^ 2 * ((n : ℝ) / (L : ℝ)) * Real.log (n : ℝ)) =
        (52 * 288) * (f : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) := by
      field_simp [ne_of_gt hL_pos]
    rw [hre] at h1
    have hf3 : (f : ℝ) ^ 3 ≤ (Real.log (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hf_log 3
    calc (q : ℝ) * (B.card : ℝ)
        ≤ (52 * 288) * (f : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) := h1
      _ ≤ (52 * 288) * (Real.log (n : ℝ)) ^ 3 * (Real.log (n : ℝ)) ^ 2 * T := by gcongr
      _ = (52 * 288) * (Real.log (n : ℝ)) ^ 5 * T := by ring
  have hlog_pow_mono : ∀ a b : ℕ, a ≤ b →
      (Real.log (n : ℝ)) ^ a ≤ (Real.log (n : ℝ)) ^ b := fun a b hab ↦
    pow_le_pow_right₀ (by linarith) hab
  have hgen_r : (detRPCQueryGenCost G L f hf hL2 F : ℝ) ≤
      1000 * (Real.log (n : ℝ)) ^ 4 * T := by
    have hgen := detRPCQueryGenCost_le G L f hf hL2 hF
    have hcl := clog_clog_le_seven_log_log hn hm
    have hgen' : (detRPCQueryGenCost G L f hf hL2 F : ℝ) ≤
        (f : ℝ) * (2 * (Nat.clog 2 (Nat.clog 2 (m + 1) + 1) : ℝ) + 5) * (q : ℝ) := by
      exact_mod_cast hgen
    have h19 : (f : ℝ) * (2 * (Nat.clog 2 (Nat.clog 2 (m + 1) + 1) : ℝ) + 5) ≤
        19 * (f : ℝ) * Real.log (n : ℝ) := by
      nlinarith only [hcl, hll_le, hll_ge1, hlogn_ge2, hf1]
    have hq_n : (q : ℝ) ≤ 52 * (Real.log (n : ℝ)) ^ 2 * T := by
      have hLn_r : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLn
      calc (q : ℝ) ≤ 52 * (f : ℝ) * (L : ℝ) * Real.log (n : ℝ) := hq_le
        _ ≤ 52 * Real.log (n : ℝ) * T * Real.log (n : ℝ) := by
            have hLT : (L : ℝ) ≤ T := hLn_r.trans hT_ge_n
            gcongr
        _ = 52 * (Real.log (n : ℝ)) ^ 2 * T := by ring
    calc (detRPCQueryGenCost G L f hf hL2 F : ℝ)
        ≤ (19 * (f : ℝ) * Real.log (n : ℝ)) * (52 * (Real.log (n : ℝ)) ^ 2 * T) :=
          hgen'.trans (mul_le_mul h19 hq_n (Nat.cast_nonneg _) (by positivity))
      _ ≤ (19 * Real.log (n : ℝ) * Real.log (n : ℝ)) * (52 * (Real.log (n : ℝ)) ^ 2 * T) := by
          gcongr
      _ ≤ 1000 * (Real.log (n : ℝ)) ^ 4 * T := by
          have : 0 ≤ (Real.log (n : ℝ)) ^ 4 * T := by positivity
          nlinarith only [this]
  have hd1_r : ((∑ j : Fin q,
      (cappedQueryTimed (detRPCSubgraph G L f hf hL2
        (detRPCQueryIndices G L f hf hL2 F hF j)) w k s t).2 : ℕ) : ℝ) ≤
      2000 * (Real.log (n : ℝ)) ^ 3 * T := by
    have hsum : (∑ j : Fin q, (cappedQueryTimed (detRPCSubgraph G L f hf hL2
          (detRPCQueryIndices G L f hf hL2 F hF j)) w k s t).2) ≤
        q * (4 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1)) := by
      calc _ ≤ ∑ _j : Fin q, (4 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1)) :=
            Finset.sum_le_sum fun _ _ ↦ cappedQueryTimed_steps_le _ w k s t
        _ = q * (4 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1)) := by simp [Finset.sum_const]
    have hsum_r : ((∑ j : Fin q, (cappedQueryTimed (detRPCSubgraph G L f hf hL2
          (detRPCQueryIndices G L f hf hL2 F hF j)) w k s t).2 : ℕ) : ℝ) ≤
        (q : ℝ) * (4 * ((Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) : ℝ) + 1)) := by
      exact_mod_cast hsum
    have h32 : 4 * ((Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) : ℝ) + 1) ≤
        32 * Real.log (n : ℝ) := by
      have := clog_max_clog_le_seven_log_log hn
      linarith
    have hq_n : (q : ℝ) ≤ 52 * (Real.log (n : ℝ)) ^ 2 * T := by
      have hLn_r : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLn
      calc (q : ℝ) ≤ 52 * (f : ℝ) * (L : ℝ) * Real.log (n : ℝ) := hq_le
        _ ≤ 52 * Real.log (n : ℝ) * T * Real.log (n : ℝ) := by
            have hLT : (L : ℝ) ≤ T := hLn_r.trans hT_ge_n
            gcongr
        _ = 52 * (Real.log (n : ℝ)) ^ 2 * T := by ring
    calc ((∑ j : Fin q, (cappedQueryTimed (detRPCSubgraph G L f hf hL2
            (detRPCQueryIndices G L f hf hL2 F hF j)) w k s t).2 : ℕ) : ℝ)
        ≤ (52 * (Real.log (n : ℝ)) ^ 2 * T) * (32 * Real.log (n : ℝ)) :=
          hsum_r.trans (mul_le_mul hq_n h32 (by positivity) (by positivity))
      _ ≤ 2000 * (Real.log (n : ℝ)) ^ 3 * T := by
          have : 0 ≤ (Real.log (n : ℝ)) ^ 3 * T := by positivity
          nlinarith only [this]
  have hep_r : ((∑ j : Fin q, ∑ x ∈ B,
      ((cappedQueryTimed (detRPCSubgraph G L f hf hL2
          (detRPCQueryIndices G L f hf hL2 F hF j)) w k s x).2 +
        (cappedQueryTimed (detRPCSubgraph G L f hf hL2
          (detRPCQueryIndices G L f hf hL2 F hF j)) w k x t).2) : ℕ) : ℝ) ≤
      (10 ^ 6 : ℝ) * (Real.log (n : ℝ)) ^ 6 * T := by
    have hsum : (∑ j : Fin q, ∑ x ∈ B,
        ((cappedQueryTimed (detRPCSubgraph G L f hf hL2
            (detRPCQueryIndices G L f hf hL2 F hF j)) w k s x).2 +
          (cappedQueryTimed (detRPCSubgraph G L f hf hL2
            (detRPCQueryIndices G L f hf hL2 F hF j)) w k x t).2)) ≤
        q * B.card * (8 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1)) := by
      calc _ ≤ ∑ _j : Fin q, ∑ _x ∈ B,
              (8 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1)) := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
            have h1 := cappedQueryTimed_steps_le
              (detRPCSubgraph G L f hf hL2 (detRPCQueryIndices G L f hf hL2 F hF j)) w k s x
            have h2 := cappedQueryTimed_steps_le
              (detRPCSubgraph G L f hf hL2 (detRPCQueryIndices G L f hf hL2 F hF j)) w k x t
            change _ ≤ 4 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1) at h1 h2
            omega
        _ = q * B.card * (8 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1)) := by
            simp [Finset.sum_const, mul_assoc]
    have hsum_r : ((∑ j : Fin q, ∑ x ∈ B,
        ((cappedQueryTimed (detRPCSubgraph G L f hf hL2
            (detRPCQueryIndices G L f hf hL2 F hF j)) w k s x).2 +
          (cappedQueryTimed (detRPCSubgraph G L f hf hL2
            (detRPCQueryIndices G L f hf hL2 F hF j)) w k x t).2) : ℕ) : ℝ) ≤
        ((q : ℝ) * (B.card : ℝ)) *
          (8 * ((Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) : ℝ) + 1)) := by
      exact_mod_cast hsum
    have h64 : 8 * ((Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) : ℝ) + 1) ≤
        64 * Real.log (n : ℝ) := by
      have := clog_max_clog_le_seven_log_log hn
      linarith
    calc _ ≤ ((52 * 288) * (Real.log (n : ℝ)) ^ 5 * T) * (64 * Real.log (n : ℝ)) :=
          hsum_r.trans (mul_le_mul hqB_lin h64 (by positivity) (by positivity))
      _ ≤ (10 ^ 6 : ℝ) * (Real.log (n : ℝ)) ^ 6 * T := by
          have : 0 ≤ (Real.log (n : ℝ)) ^ 6 * T := by positivity
          nlinarith only [this]
  have hdijk_r : ((((∑ j : Fin q, edgeCard (pivotSpanner G w k f L hf hL2
        (detRPCQueryIndices G L f hf hL2 F hF j))) + 2 * q * B.card + (B.card + 2)) *
      (Nat.clog 2 (B.card + 4) + 1) : ℕ) : ℝ) ≤
      (9 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ)) ^ 11 * T := by
    have hsp_sum : ((∑ j : Fin q, edgeCard (pivotSpanner G w k f L hf hL2
        (detRPCQueryIndices G L f hf hL2 F hF j)) : ℕ) : ℝ) ≤
        (64 * 52 * 288 ^ 2) * (Real.log (n : ℝ)) ^ 10 * T := by
      rw [Nat.cast_sum]
      calc ∑ j : Fin q, (edgeCard (pivotSpanner G w k f L hf hL2
              (detRPCQueryIndices G L f hf hL2 F hF j)) : ℝ)
          ≤ ∑ _j : Fin q, (8 * ((max 1 (Nat.clog 2 (B.card + 1)) : ℕ) : ℝ) *
              (B.card : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log ((max 1 B.card : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ pivotSpanner_edgeCard_le_log G w hk hf hL2 _
        _ = (q : ℝ) * ((B.card : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ))) *
              (8 * ((max 1 (Nat.clog 2 (B.card + 1)) : ℕ) : ℝ) *
                (1 + Real.log ((max 1 B.card : ℕ) : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ((52 * 288 ^ 2) * (Real.log (n : ℝ)) ^ 8 * T) *
              (8 * (4 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ))) := by
            refine mul_le_mul hqB_rpow ?_ (by positivity) (by positivity)
            have := mul_le_mul hclog_B1 hlogB_le
              (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((max 1 B.card : ℕ) : ℝ) by
                exact_mod_cast (le_max_left 1 B.card))]) (by positivity)
            linarith
        _ = (64 * 52 * 288 ^ 2) * (Real.log (n : ℝ)) ^ 10 * T := by ring
    have hB2_le : ((B.card + 2 : ℕ) : ℝ) ≤ 2 * T := by
      have h1 : ((B.card + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : B.card + 2 ≤ 2 * n := by omega
        exact_mod_cast this
      linarith
    have hmerge_le : (((∑ j : Fin q, edgeCard (pivotSpanner G w k f L hf hL2
        (detRPCQueryIndices G L f hf hL2 F hF j))) + 2 * q * B.card + (B.card + 2) : ℕ) : ℝ) ≤
        (10 ^ 9 : ℝ) * (Real.log (n : ℝ)) ^ 10 * T := by
      have h5_10 := hlog_pow_mono 5 10 (by omega)
      have h0_10 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 10 := one_le_pow₀ (by linarith)
      have hqB_10 : 2 * ((q : ℝ) * (B.card : ℝ)) ≤
          (2 * 52 * 288) * (Real.log (n : ℝ)) ^ 10 * T := by
        have := mul_le_mul_of_nonneg_right h5_10 (le_of_lt hT_pos)
        nlinarith only [hqB_lin, this]
      have hB2_10 : ((B.card + 2 : ℕ) : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 10 * T := by
        nlinarith only [hB2_le, h0_10, hT_pos]
      have hcast : (((∑ j : Fin q, edgeCard (pivotSpanner G w k f L hf hL2
          (detRPCQueryIndices G L f hf hL2 F hF j))) + 2 * q * B.card + (B.card + 2) : ℕ) : ℝ) =
          ((∑ j : Fin q, edgeCard (pivotSpanner G w k f L hf hL2
            (detRPCQueryIndices G L f hf hL2 F hF j)) : ℕ) : ℝ) +
          2 * ((q : ℝ) * (B.card : ℝ)) + ((B.card + 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      have hT10 : 0 ≤ (Real.log (n : ℝ)) ^ 10 * T := by positivity
      nlinarith only [hsp_sum, hqB_10, hB2_10, hT10]
    rw [Nat.cast_mul]
    calc _ ≤ ((10 ^ 9 : ℝ) * (Real.log (n : ℝ)) ^ 10 * T) * (5 * Real.log (n : ℝ)) :=
          mul_le_mul hmerge_le hclog_B4 (Nat.cast_nonneg _) (by positivity)
      _ ≤ (9 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ)) ^ 11 * T := by
          have : 0 ≤ (Real.log (n : ℝ)) ^ 11 * T := by positivity
          nlinarith only [this]
  unfold largeDiamQueryTimed
  dsimp only
  have hcast_tot :
      ((detRPCQueryGenCost G L f hf hL2 F +
        (∑ j : Fin q, (cappedQueryTimed (detRPCSubgraph G L f hf hL2
          (detRPCQueryIndices G L f hf hL2 F hF j)) w k s t).2) +
        (∑ j : Fin q, ∑ x ∈ B,
          ((cappedQueryTimed (detRPCSubgraph G L f hf hL2
              (detRPCQueryIndices G L f hf hL2 F hF j)) w k s x).2 +
            (cappedQueryTimed (detRPCSubgraph G L f hf hL2
              (detRPCQueryIndices G L f hf hL2 F hF j)) w k x t).2)) +
        (((∑ j : Fin q, edgeCard (pivotSpanner G w k f L hf hL2
            (detRPCQueryIndices G L f hf hL2 F hF j))) + 2 * q * B.card + (B.card + 2)) *
          (Nat.clog 2 (B.card + 4) + 1)) : ℕ) : ℝ) =
      (detRPCQueryGenCost G L f hf hL2 F : ℝ) +
      ((∑ j : Fin q, (cappedQueryTimed (detRPCSubgraph G L f hf hL2
        (detRPCQueryIndices G L f hf hL2 F hF j)) w k s t).2 : ℕ) : ℝ) +
      ((∑ j : Fin q, ∑ x ∈ B,
        ((cappedQueryTimed (detRPCSubgraph G L f hf hL2
            (detRPCQueryIndices G L f hf hL2 F hF j)) w k s x).2 +
          (cappedQueryTimed (detRPCSubgraph G L f hf hL2
            (detRPCQueryIndices G L f hf hL2 F hF j)) w k x t).2) : ℕ) : ℝ) +
      ((((∑ j : Fin q, edgeCard (pivotSpanner G w k f L hf hL2
          (detRPCQueryIndices G L f hf hL2 F hF j))) + 2 * q * B.card + (B.card + 2)) *
        (Nat.clog 2 (B.card + 4) + 1) : ℕ) : ℝ) := by
    simp only [Nat.cast_add]
  rw [hcast_tot]
  have h4 := hlog_pow_mono 4 11 (by omega)
  have h3 := hlog_pow_mono 3 11 (by omega)
  have h6 := hlog_pow_mono 6 11 (by omega)
  have hT11 : 0 ≤ (Real.log (n : ℝ)) ^ 11 * T := by positivity
  have h1' : (detRPCQueryGenCost G L f hf hL2 F : ℝ) ≤ 1000 * (Real.log (n : ℝ)) ^ 11 * T := by
    nlinarith only [hgen_r, h4, hT_pos]
  have h2' : ((∑ j : Fin q, (cappedQueryTimed (detRPCSubgraph G L f hf hL2
      (detRPCQueryIndices G L f hf hL2 F hF j)) w k s t).2 : ℕ) : ℝ) ≤
      2000 * (Real.log (n : ℝ)) ^ 11 * T := by
    nlinarith only [hd1_r, h3, hT_pos]
  have h3' : ((∑ j : Fin q, ∑ x ∈ B,
      ((cappedQueryTimed (detRPCSubgraph G L f hf hL2
          (detRPCQueryIndices G L f hf hL2 F hF j)) w k s x).2 +
        (cappedQueryTimed (detRPCSubgraph G L f hf hL2
          (detRPCQueryIndices G L f hf hL2 F hF j)) w k x t).2) : ℕ) : ℝ) ≤
      (10 ^ 6 : ℝ) * (Real.log (n : ℝ)) ^ 11 * T := by
    nlinarith only [hep_r, h6, hT_pos]
  nlinarith only [h1', h2', h3', hdijk_r, hT11]

/-! ### Non-asymptotic space & preprocessing bounds -/

private theorem largeDiamSpace_le (G : SimpleGraph V) (w : V → V → ℝ≥0)
    {k f L : ℕ} (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L) :
    (largeDiamSpace G w k f L hf hL : ℝ) ≤
      (detRPCAlphabet (edgeCard G) L f : ℝ) * ((detRPCAlphabet (edgeCard G) L f : ℝ) + 1) ^ f *
        (25 * (k : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (Fintype.card V))) := by
  classical
  set n := Fintype.card V
  set m := edgeCard G
  set q := detRPCAlphabet m L f
  set B := largeDiamPivots G w f L hf hL
  let _ : Fintype (DetRPCIdx m L f) := Fintype.ofFinite _
  have hcard : (Fintype.card (DetRPCIdx m L f) : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f := by
    have hnat : Fintype.card (DetRPCIdx m L f) ≤ q * (q + 1) ^ f := by
      rw [← Nat.card_eq_fintype_card]; exact card_detRPCIdx_le m L f
    exact_mod_cast hnat
  have hB_le_n : B.card ≤ n := (Finset.card_le_univ B).trans_eq Finset.card_univ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 1 ≤ q := by
      unfold q; rw [detRPCAlphabet_eq_pow]; exact Nat.one_le_two_pow
    exact_mod_cast this
  have hG1 : (1 : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f :=
    one_le_mul_of_one_le_of_one_le hq1 (one_le_pow₀ (by linarith))
  have hsp_each : ∀ idx : DetRPCIdx m L f,
      (edgeCard (pivotSpanner G w k f L hf hL idx) : ℝ) ≤
        8 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) := by
    intro idx
    have h1 := pivotSpanner_edgeCard_le_k G w hk hf hL idx
    dsimp only at h1
    have hBn : (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB_le_n
    have hmax : ((max 1 B.card : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast max_le (by omega) hB_le_n
    have hlog_le : 1 + Real.log ((max 1 B.card : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
      have := Real.log_le_log (by exact_mod_cast (le_max_left 1 B.card)) hmax
      linarith
    have hpow_le : (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hBn (by positivity)
    have hlogB_nn : 0 ≤ 1 + Real.log ((max 1 B.card : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((max 1 B.card : ℕ) : ℝ) := by exact_mod_cast (le_max_left 1 B.card)
      linarith [Real.log_nonneg this]
    refine h1.trans ?_
    gcongr
  have hB_abs : (B.card : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f *
      ((k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ))) := by
    have hBn : (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB_le_n
    have hfac : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk1 hpow1) hlog1
    have h1 : (n : ℝ) ≤
        (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) := by
      have := le_mul_of_one_le_right (le_trans zero_le_one hn1) hfac
      linarith
    exact hBn.trans (h1.trans (le_mul_of_one_le_left (by positivity) hG1))
  unfold largeDiamSpace
  dsimp only
  rw [Nat.cast_add, Nat.cast_sum]
  have hsum : (∑ idx : DetRPCIdx m L f,
      ((cappedSpace (detRPCSubgraph G L f hf hL idx) w k +
        edgeCard (pivotSpanner G w k f L hf hL idx) : ℕ) : ℝ)) ≤
      (q : ℝ) * ((q : ℝ) + 1) ^ f *
        (24 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ))) := by
    calc _ ≤ ∑ _idx : DetRPCIdx m L f,
            (24 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log (n : ℝ))) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          rw [Nat.cast_add]
          have h1 := cappedSpace_le (detRPCSubgraph G L f hf hL idx) w hk (by omega)
          have h2 := hsp_each idx
          linarith
      _ = (Fintype.card (DetRPCIdx m L f) : ℝ) *
            (24 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log (n : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  linarith

private theorem largeDiamPreprocCost_le (G : SimpleGraph V) (w : V → V → ℝ≥0)
    {k f L : ℕ} (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L) :
    (largeDiamPreprocCost G w k f L hf hL : ℝ) ≤
      (detRPCAlphabet (edgeCard G) L f : ℝ) * ((detRPCAlphabet (edgeCard G) L f : ℝ) + 1) ^ f *
        (96 * (k : ℝ) * (Fintype.card V : ℝ) * ((edgeCard G + Fintype.card V : ℕ) : ℝ) *
          (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (Fintype.card V)) * ((Nat.clog 2 (Fintype.card V + 2) + 1 : ℕ) : ℝ)) := by
  classical
  set n := Fintype.card V
  set m := edgeCard G
  set q := detRPCAlphabet m L f
  set B := largeDiamPivots G w f L hf hL
  let _ : Fintype (DetRPCIdx m L f) := Fintype.ofFinite _
  have hcard : (Fintype.card (DetRPCIdx m L f) : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f := by
    have hnat : Fintype.card (DetRPCIdx m L f) ≤ q * (q + 1) ^ f := by
      rw [← Nat.card_eq_fintype_card]; exact card_detRPCIdx_le m L f
    exact_mod_cast hnat
  have hB_le_n : B.card ≤ n := (Finset.card_le_univ B).trans_eq Finset.card_univ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
  have hcl1 : (1 : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ Nat.clog 2 (n + 2) + 1)
  set U : ℝ := (k : ℝ) * (n : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
    (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)
  have hU_nn : 0 ≤ U := by positivity
  -- 1. Encoding cost `≤ 5 * |𝒢| * U`
  have hcl_p : Nat.clog 2 (detRPCMsgLen m L f) ≤ Nat.clog 2 (n + 2) + 1 := by
    have hm_lt : m < n ^ 2 := edgeCard_lt_sq G (by omega)
    have h1 : detRPCMsgLen m L f ≤ Nat.clog 2 (m + 1) + 1 := detRPCMsgLen_le_clog m L f
    have h3 : Nat.clog 2 (m + 1) ≤ 2 * Nat.clog 2 (n + 2) := by
      have ha : m + 1 ≤ (n + 2) ^ 2 := by nlinarith
      have hb : (n + 2) ^ 2 ≤ (2 ^ Nat.clog 2 (n + 2)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)) 2
      have hc : (2 ^ Nat.clog 2 (n + 2)) ^ 2 = 2 ^ (2 * Nat.clog 2 (n + 2)) := by
        rw [← pow_mul, mul_comm]
      exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (ha.trans (hb.trans_eq hc))
    have h4 : detRPCMsgLen m L f ≤ 2 ^ (Nat.clog 2 (n + 2) + 1) := by
      have hpow : 2 ^ (Nat.clog 2 (n + 2) + 1) = 2 * 2 ^ Nat.clog 2 (n + 2) := by ring
      have hlt : Nat.clog 2 (n + 2) < 2 ^ Nat.clog 2 (n + 2) := Nat.lt_two_pow_self
      omega
    exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h4
  have henc_r : ((∑ e : EdgeType G,
      (lchEncodeTimed (one_le_detRPCFieldExp m L f) (detRPCMsgLen m L f)
        (detRPCMsgLen_le_pow hf hL) (detRPCEdgeMsg G L f e)).2 : ℕ) : ℝ) ≤
      (q : ℝ) * ((q : ℝ) + 1) ^ f * (5 * U) := by
    have hcard_e : Fintype.card (EdgeType G) = m := by
      unfold m
      rw [edgeCard_eq, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ SimpleGraph.mem_edgeFinset.symm)
    have hnat : (∑ e : EdgeType G, (lchEncodeTimed (one_le_detRPCFieldExp m L f)
        (detRPCMsgLen m L f) (detRPCMsgLen_le_pow hf hL) (detRPCEdgeMsg G L f e)).2) ≤
        q * (5 * m * (Nat.clog 2 (n + 2) + 1)) := by
      calc _ ≤ ∑ _e : EdgeType G, ((2 * Nat.clog 2 (detRPCMsgLen m L f) + 3) * q) :=
            Finset.sum_le_sum fun e _ ↦
              (lchEncodeTimed_steps_le (one_le_detRPCFieldExp m L f) _ _ _).trans_eq
                (by unfold q; rw [detRPCAlphabet_eq_pow])
        _ = m * ((2 * Nat.clog 2 (detRPCMsgLen m L f) + 3) * q) := by
            simp [Finset.sum_const, hcard_e]
        _ ≤ m * (5 * (Nat.clog 2 (n + 2) + 1) * q) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul_right q (by omega))
        _ = q * (5 * m * (Nat.clog 2 (n + 2) + 1)) := by ring
    have h1 : ((∑ e : EdgeType G,
        (lchEncodeTimed (one_le_detRPCFieldExp m L f) (detRPCMsgLen m L f)
          (detRPCMsgLen_le_pow hf hL) (detRPCEdgeMsg G L f e)).2 : ℕ) : ℝ) ≤
        (q : ℝ) * (5 * (m : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
    have hq_le : (q : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f :=
      le_mul_of_one_le_right (Nat.cast_nonneg q)
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]))
    have h5m : 5 * (m : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 5 * U := by
      have hm_le : (m : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m n
      have hfac : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (n : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hk1 hn1) hpow1) hlog1
      have hmul := mul_le_mul hm_le hfac zero_le_one (Nat.cast_nonneg _)
      have hmul2 := mul_le_mul_of_nonneg_right hmul
        (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (n + 2) + 1))
      unfold U; linarith
    exact h1.trans (mul_le_mul hq_le h5m (by positivity) (by positivity))
  -- 2. Distance-oracle preprocessing `≤ 18 * |𝒢| * U`
  have hdo_r : ((∑ idx : DetRPCIdx m L f,
      (m + n + cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k) : ℕ) : ℝ) ≤
      (q : ℝ) * ((q : ℝ) + 1) ^ f * (18 * U) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _idx : DetRPCIdx m L f, (18 * U) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          have hm_sub : edgeCard (detRPCSubgraph G L f hf hL idx) ≤ m := by
            unfold m; rw [edgeCard_eq, edgeCard_eq]
            exact Finset.card_le_card fun e he ↦
              Set.mem_toFinset.mpr (SimpleGraph.edgeSet_mono (detRPCSubgraph_le G L f hf hL idx)
                (Set.mem_toFinset.mp he))
          have hcp := cappedPreprocCost_le (detRPCSubgraph G L f hf hL idx) w hk (by omega)
          have hcp' : (cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k : ℝ) ≤ 17 * U := by
            refine hcp.trans ?_
            have hle : ((edgeCard (detRPCSubgraph G L f hf hL idx) + n : ℕ) : ℝ) ≤
                ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm_sub n
            have h1 : 17 * (k : ℝ) * ((edgeCard (detRPCSubgraph G L f hf hL idx) + n : ℕ) : ℝ) *
                (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) *
                  ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤
                17 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                  (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by gcongr
            have h2 := le_mul_of_one_le_right (by positivity :
              0 ≤ 17 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) hn1
            unfold U; linarith
          have hmn_le : ((m + n : ℕ) : ℝ) ≤ U := by
            have hfac : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk1 hn1) hpow1)
                hlog1) hcl1
            have := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (m + n)) hfac
            unfold U; linarith
          have hcast : ((m + n + cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k : ℕ) : ℝ) =
              ((m + n : ℕ) : ℝ) +
                (cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k : ℝ) := by
            push_cast; ring
          rw [hcast]; linarith
      _ = (Fintype.card (DetRPCIdx m L f) : ℝ) * (18 * U) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  -- 3. Pivot preprocessing `≤ 3 * |𝒢| * U`
  have hpiv_r : (pivotPreprocCost G w (detRPCSubgraph G L f hf hL) L f : ℝ) ≤
      (q : ℝ) * ((q : ℝ) + 1) ^ f * (3 * U) := by
    have hp := pivotPreprocCost_le G w (detRPCSubgraph G L f hf hL) L f
    have hp_r : (pivotPreprocCost G w (detRPCSubgraph G L f hf hL) L f : ℝ) ≤
        (Fintype.card (DetRPCIdx m L f) : ℝ) *
          (3 * (n : ℝ) * ((m + n : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by
      have hre : 3 * Fintype.card (DetRPCIdx m L f) * n * (m + n) * (Nat.clog 2 (n + 2) + 1) =
          Fintype.card (DetRPCIdx m L f) * (3 * n * (m + n) * (Nat.clog 2 (n + 2) + 1)) := by ring
      rw [hre] at hp; exact_mod_cast hp
    have h3 : 3 * (n : ℝ) * ((m + n : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 3 * U := by
      have hfac : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk1 hpow1) hlog1
      have := le_mul_of_one_le_right
        (by positivity : 0 ≤ 3 * (n : ℝ) * ((m + n : ℕ) : ℝ) *
          ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) hfac
      unfold U; linarith
    exact hp_r.trans (mul_le_mul hcard h3 (by positivity) (by positivity))
  -- 4. Pivot-spanner preprocessing `≤ 70 * |𝒢| * U`
  have hsp_r : ((∑ idx : DetRPCIdx m L f,
      (if B.card = 0 then 0
       else B.card ^ 2 + cappedPreprocCost (pivotDenseGraph G w f L hf hL idx)
         (pivotDenseWeight G w f L hf hL idx) (kCap B.card k)) : ℕ) : ℝ) ≤
      (q : ℝ) * ((q : ℝ) + 1) ^ f * (70 * U) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _idx : DetRPCIdx m L f, (70 * U) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          split_ifs with hB0
          · simp only [Nat.cast_zero]; positivity
          · rw [Nat.cast_add]
            have hB1 : 1 ≤ B.card := Nat.pos_of_ne_zero hB0
            have hB2_le : ((B.card ^ 2 : ℕ) : ℝ) ≤ U := by
              have h1 : B.card ^ 2 ≤ n * (m + n) := by
                calc B.card ^ 2 = B.card * B.card := sq _
                  _ ≤ n * n := Nat.mul_le_mul hB_le_n hB_le_n
                  _ ≤ n * (m + n) := Nat.mul_le_mul_left n (Nat.le_add_left n m)
              have h1r : ((B.card ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) * ((m + n : ℕ) : ℝ) := by
                exact_mod_cast h1
              have hfac : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                  (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) :=
                one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
                  (one_le_mul_of_one_le_of_one_le hk1 hpow1) hlog1) hcl1
              have := le_mul_of_one_le_right
                (by positivity : 0 ≤ (n : ℝ) * ((m + n : ℕ) : ℝ)) hfac
              unfold U; linarith
            have hcard_eq : Fintype.card B = B.card := Fintype.card_coe B
            have hcp := cappedPreprocCost_le (pivotDenseGraph G w f L hf hL idx)
              (pivotDenseWeight G w f L hf hL idx) (one_le_kCap (n := B.card) hk)
              (hcard_eq.symm ▸ hB1)
            rw [hcard_eq] at hcp
            have hed_le : edgeCard (pivotDenseGraph G w f L hf hL idx) + B.card ≤
                2 * n * (m + n) := by
              have hlt : edgeCard (pivotDenseGraph G w f L hf hL idx) < B.card ^ 2 := by
                have := edgeCard_lt_sq (pivotDenseGraph G w f L hf hL idx)
                  (hcard_eq.symm ▸ hB1)
                rwa [hcard_eq] at this
              have h1 : B.card ^ 2 ≤ n * n := by rw [sq]; exact Nat.mul_le_mul hB_le_n hB_le_n
              have h2 : n * n ≤ n * (m + n) := Nat.mul_le_mul_left n (Nat.le_add_left n m)
              have h3 : B.card ≤ n * (m + n) :=
                hB_le_n.trans (Nat.le_mul_of_pos_right n (by omega))
              calc edgeCard (pivotDenseGraph G w f L hf hL idx) + B.card
                  ≤ B.card ^ 2 + B.card := by omega
                _ ≤ n * (m + n) + n * (m + n) := Nat.add_le_add (h1.trans h2) h3
                _ = 2 * n * (m + n) := by ring
            have hk_le : (kCap B.card k : ℝ) ≤ (k : ℝ) := by exact_mod_cast kCap_le_k B.card k
            have hr_le : (B.card : ℝ) ^ ((1 : ℝ) / (kCap B.card k : ℝ)) ≤
                2 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
              (rpow_inv_kCap_le hB1 hk).trans
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hB_le_n)
                    (by positivity)) (by norm_num))
            have hlog_le : 1 + Real.log (B.card : ℝ) ≤ 1 + Real.log (n : ℝ) := by
              have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
              have hBn : (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB_le_n
              have := Real.log_le_log hBpos hBn
              linarith
            have hcl_le : ((Nat.clog 2 (B.card + 2) + 1 : ℕ) : ℝ) ≤
                ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
            have hed_r : ((edgeCard (pivotDenseGraph G w f L hf hL idx) + B.card : ℕ) : ℝ) ≤
                2 * (n : ℝ) * ((m + n : ℕ) : ℝ) := by exact_mod_cast hed_le
            have hlogB_nn : 0 ≤ 1 + Real.log (B.card : ℝ) := by
              have : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB1
              linarith [Real.log_nonneg this]
            have hcp_B : (cappedPreprocCost (pivotDenseGraph G w f L hf hL idx)
                (pivotDenseWeight G w f L hf hL idx) (kCap B.card k) : ℝ) ≤ 69 * U := by
              calc (cappedPreprocCost (pivotDenseGraph G w f L hf hL idx)
                      (pivotDenseWeight G w f L hf hL idx) (kCap B.card k) : ℝ)
                  ≤ 17 * (k : ℝ) * (2 * (n : ℝ) * ((m + n : ℕ) : ℝ)) *
                      (2 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) * (1 + Real.log (n : ℝ)) *
                      ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := hcp.trans (by gcongr)
                _ = 68 * U := by unfold U; ring
                _ ≤ 69 * U := by linarith
            linarith
      _ = (Fintype.card (DetRPCIdx m L f) : ℝ) * (70 * U) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  unfold largeDiamPreprocCost
  dsimp only
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
  have h96 : (q : ℝ) * ((q : ℝ) + 1) ^ f * (5 * U) + (q : ℝ) * ((q : ℝ) + 1) ^ f * (18 * U) +
      (q : ℝ) * ((q : ℝ) + 1) ^ f * (3 * U) + (q : ℝ) * ((q : ℝ) + 1) ^ f * (70 * U) =
      (q : ℝ) * ((q : ℝ) + 1) ^ f * (96 * (k : ℝ) * (n : ℝ) * ((m + n : ℕ) : ℝ) *
        (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) *
        ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by unfold U; ring
  linarith only [henc_r, hdo_r, hpiv_r, hsp_r, h96]

end LargeDiameterCore

/-! ### Hop threshold `largeDiamL`, Lemma 3 (`lem:query_time_large_diameter`), and Theorem 2 -/

/-- Hop threshold $L = \min(n, \max(2, \lceil n^{\alpha / (f + 1)} \rceil))$ for Theorem 2
(`main.tex:860`). -/
noncomputable def largeDiamL (n f : ℕ) (α : ℝ) : ℕ :=
  min n (max 2 ⌈(n : ℝ) ^ (α / ((f : ℝ) + 1))⌉₊)

/-- `2 ≤ largeDiamL n f α` and `largeDiamL n f α ≤ n` whenever `2 ≤ n`. -/
theorem two_le_largeDiamL {n f : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    2 ≤ largeDiamL n f α ∧ largeDiamL n f α ≤ n :=
  ⟨le_min hn (le_max_left 2 _), min_le_left _ _⟩

/-- **Lemma 3** (`lem:query_time_large_diameter`, `main.tex:892-896`, proof `main.tex:1107-1140`):
For $f(n) = o(\log n / \log \log n)$ and every $0 < \alpha < 1$, for all sufficiently large $n$ and
every positively weighted $n$-vertex graph $(G, w)$ and positive integer $k$, the large-diameter
$f(n)$-DSO with $L = \mathrm{largeDiamL}\; n\; (f\; n)\; \alpha$ has stretch $2k - 1$ and worst-case
query time $\widetilde{O}(n^{1 + 1/k} / L^{1/k}) =
\widetilde{O}(n^{1 + 1/k - \frac{\alpha}{k(f+1)}})$
(explicitly bounded by $10^{10} (\log n)^{11}$ times each expression). -/
theorem lemma_query_time_large_diameter {f : ℕ → ℕ} (hf_pos : ∀ n, 1 ≤ f n) (hf_o : IsSublogRatio f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N₀ : ℕ, ∃ hN₀ : 16 ≤ N₀, ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) (w : W → W → ℝ≥0)
      (k : ℕ) (hn : N₀ ≤ Fintype.card W),
      IsPosWeight G w → 1 ≤ k →
      let n := Fintype.card W
      let L := largeDiamL n (f n) α
      have hL2 : 2 ≤ L := (two_le_largeDiamL (by omega) α).1
      IsFDSO G w (f n) ((2 * k - 1 : ℕ) : ℝ≥0∞) (largeDiamQuery G w k (f n) L (hf_pos n) hL2) ∧
      ∀ (s t : W) (F : Finset (Sym2 W)) (hF : F.card ≤ f n),
        ((largeDiamQueryTimed G w k (f n) L (hf_pos n) hL2 s t F hF).2 : ℝ) ≤
          (10 : ℝ) ^ 10 * (Real.log (n : ℝ)) ^ 11 *
            ((n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ∧
        ((largeDiamQueryTimed G w k (f n) L (hf_pos n) hL2 s t F hF).2 : ℝ) ≤
          (10 : ℝ) ^ 10 * (Real.log (n : ℝ)) ^ 11 *
            (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) - α / ((k : ℝ) * ((f n : ℝ) + 1))) := by
  have hev_f : ∀ᶠ n : ℕ in Filter.atTop,
      (f n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < 1 :=
    (tendsto_order.mp (isSublogRatio_iff.mp hf_o)).2 1 (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_f
  refine ⟨max 16 N₁, le_max_left _ _, fun {W} _ G w k hn hw hk ↦ ?_⟩
  set n := Fintype.card W
  set fn := f n
  set L := largeDiamL n fn α
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
  have hfn1 : 1 ≤ fn := hf_pos n
  have hL2 : 2 ≤ L := (two_le_largeDiamL (by omega) α).1
  have hLn : L ≤ n := (two_le_largeDiamL (by omega) α).2
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_two_of_sixteen_le hn16
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := one_le_log_log_of_sixteen_le hn16
  have hf_log : (fn : ℝ) ≤ Real.log (n : ℝ) := by
    have hlt := hN₁ n hn1
    rw [div_lt_iff₀ (by linarith)] at hlt
    have := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) fn) hll_ge1
    linarith
  have hL_ge_rpow : (n : ℝ) ^ (α / ((fn : ℝ) + 1)) ≤ (L : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hexp_le : α / ((fn : ℝ) + 1) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ (fn : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ fn + 1)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hrpow_le_sqrt : (n : ℝ) ^ (α / ((fn : ℝ) + 1)) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_le
    have hsqrt_le : Real.sqrt (n : ℝ) + 1 ≤ (n : ℝ) := by
      have h4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn16)
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      nlinarith only [h4, hsq]
    have hceil_le_n : ⌈(n : ℝ) ^ (α / ((fn : ℝ) + 1))⌉₊ ≤ n :=
      Nat.ceil_le.mpr (le_trans hrpow_le_sqrt (by linarith))
    have hL_eq : L = max 2 ⌈(n : ℝ) ^ (α / ((fn : ℝ) + 1))⌉₊ :=
      min_eq_right (max_le (by omega) hceil_le_n)
    rw [hL_eq]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
  dsimp only
  refine ⟨largeDiamQuery_isFDSO hw hk hfn1 hL2, fun s t F hF ↦ ?_⟩
  have hq := largeDiamQueryTimed_steps_le hw hn16 hk hfn1 hf_log hL2 hLn s t hF
  dsimp only at hq
  refine ⟨hq, hq.trans ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_rpow_ge : (n : ℝ) ^ (α / ((k : ℝ) * ((fn : ℝ) + 1))) ≤
      (L : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hL_ge_rpow (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_mul (le_of_lt hn_pos)] at h1
    have hexp : α / ((fn : ℝ) + 1) * (1 / (k : ℝ)) = α / ((k : ℝ) * ((fn : ℝ) + 1)) := by
      field_simp
    rwa [hexp] at h1
  have hdiv_le : (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
      (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) - α / ((k : ℝ) * ((fn : ℝ) + 1))) := by
    rw [Real.rpow_sub hn_pos]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn_pos _) hL_rpow_ge
  gcongr

/-- **Theorem 2** (`thm:large_diameter`, `main.tex:419-428`):
Let $G = (V, E)$ be an undirected graph with positive edge weights (in particular polynomial edge
weights) and $m = \Omega(n)$ edges (`c_m * n ≤ edgeCard G`, `main.tex:438`).
For all positive integers $k$, sensitivity $f(n) = o(\log n / \log \log n)$ (`IsSublogRatio f`),
every $0 < \alpha < 1$, and every $\varepsilon > 0$ (capturing $n^{o(1)}$), for all sufficiently
large $n = |V|$, the deterministic large-diameter $f(n)$-DSO (`largeDiam*` with
$L = \mathrm{largeDiamL}\; n\; (f\; n)\; \alpha$) achieves:
* stretch $2k - 1$,
* space $\le k n^{1 + \alpha + 1/k + \varepsilon}$,
* preprocessing time $\le k m n^{1 + \alpha + 1/k + \varepsilon}$, and
* query time $\le 10^{10} (\log n)^{11} n^{1 + 1/k - \frac{\alpha}{k(f(n) + 1)}}$
  ($\widetilde{O}(n^{1 + 1/k - \frac{\alpha}{k(f+1)}})$). -/
theorem theorem_large_diameter {f : ℕ → ℕ} (hf_pos : ∀ n, 1 ≤ f n) (hf_o : IsSublogRatio f)
    {c_m α ε : ℝ} (hcm : 0 < c_m) (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ hN₀ : 16 ≤ N₀, ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) (w : W → W → ℝ≥0)
      (k : ℕ) (hn : N₀ ≤ Fintype.card W),
      c_m * (Fintype.card W : ℝ) ≤ (edgeCard G : ℝ) →
      IsPosWeight G w → 1 ≤ k →
      let n := Fintype.card W
      let L := largeDiamL n (f n) α
      have hL2 : 2 ≤ L := (two_le_largeDiamL (by omega) α).1
      IsFDSO G w (f n) ((2 * k - 1 : ℕ) : ℝ≥0∞) (largeDiamQuery G w k (f n) L (hf_pos n) hL2) ∧
      (largeDiamSpace G w k (f n) L (hf_pos n) hL2 : ℝ) ≤
        (k : ℝ) * (n : ℝ) ^ (1 + α + (1 : ℝ) / (k : ℝ) + ε) ∧
      (largeDiamPreprocCost G w k (f n) L (hf_pos n) hL2 : ℝ) ≤
        (k : ℝ) * (edgeCard G : ℝ) * (n : ℝ) ^ (1 + α + (1 : ℝ) / (k : ℝ) + ε) ∧
      ∀ (s t : W) (F : Finset (Sym2 W)) (hF : F.card ≤ f n),
        ((largeDiamQueryTimed G w k (f n) L (hf_pos n) hL2 s t F hF).2 : ℝ) ≤
          (10 : ℝ) ^ 10 * (Real.log (n : ℝ)) ^ 11 *
            (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) - α / ((k : ℝ) * ((f n : ℝ) + 1))) := by
  set C_m : ℝ := 1 + 1 / c_m
  have hCm_ge1 : 1 ≤ C_m := by
    have : 0 < 1 / c_m := by positivity
    linarith
  set A_all : ℝ := max (800 * C_m) (60 / α)
  have hA_ge1 : 1 ≤ A_all := by
    have : 1 ≤ 800 * C_m := by linarith
    exact this.trans (le_max_left _ _)
  obtain ⟨N₁, hN1_16, hlem3⟩ := lemma_query_time_large_diameter.{u} hf_pos hf_o hα0 hα1
  obtain ⟨N₂, hN2_16, hsub⟩ := eventually_subpoly_of_isSublogRatio hf_o hA_ge1
    (B := 1) (C := 2) (by norm_num) (by norm_num) (p := 2) hε
  obtain ⟨N₃, _, hsub2⟩ := eventually_subpoly_of_isSublogRatio hf_o (A := 2)
    (B := 1) (C := 1) (by norm_num) (by norm_num) (by norm_num) (p := 0) hα0
  refine ⟨max N₁ (max N₂ N₃), le_trans hN1_16 (le_max_left _ _),
    fun {W} _ G w k hn hcm_m hw hk ↦ ?_⟩
  set n := Fintype.card W
  set m := edgeCard G
  set fn := f n
  set L := largeDiamL n fn α
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn16 : 16 ≤ n := le_trans hN1_16 hn1
  have hfn1 : 1 ≤ fn := hf_pos n
  have hL2 : 2 ≤ L := (two_le_largeDiamL (by omega) α).1
  have hLn : L ≤ n := (two_le_largeDiamL (by omega) α).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_two_of_sixteen_le hn16
  have hfn_r : (1 : ℝ) ≤ (fn : ℝ) := by exact_mod_cast hfn1
  have h3 := hlem3 G w k hn1 hw hk
  dsimp only at h3
  have h2_le_rpow : (2 : ℝ) ≤ (n : ℝ) ^ (α / ((fn : ℝ) + 1)) := by
    have h2pow : (2 : ℝ) ^ ((fn : ℝ) + 1) ≤ (n : ℝ) ^ α := by
      simpa using hsub2 n hn3
    have h1 := Real.rpow_le_rpow (by positivity) h2pow
      (by positivity : (0 : ℝ) ≤ 1 / ((fn : ℝ) + 1))
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (le_of_lt hn_pos)] at h1
    have hl : ((fn : ℝ) + 1) * (1 / ((fn : ℝ) + 1)) = 1 := by field_simp
    have hr : α * (1 / ((fn : ℝ) + 1)) = α / ((fn : ℝ) + 1) := by ring
    rw [hl, Real.rpow_one, hr] at h1
    exact h1
  have hL_le_2rpow : (L : ℝ) ≤ 2 * (n : ℝ) ^ (α / ((fn : ℝ) + 1)) := by
    have h1 : L ≤ max 2 ⌈(n : ℝ) ^ (α / ((fn : ℝ) + 1))⌉₊ := min_le_right _ _
    have hceil_ge2 : 2 ≤ ⌈(n : ℝ) ^ (α / ((fn : ℝ) + 1))⌉₊ := Nat.le_ceil _ |> fun h ↦ by
      exact_mod_cast (h2_le_rpow.trans h)
    have h2 : L ≤ ⌈(n : ℝ) ^ (α / ((fn : ℝ) + 1))⌉₊ := h1.trans_eq (max_eq_right hceil_ge2)
    have h3' : (⌈(n : ℝ) ^ (α / ((fn : ℝ) + 1))⌉₊ : ℝ) ≤
        (n : ℝ) ^ (α / ((fn : ℝ) + 1)) + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h2r : (L : ℝ) ≤ (⌈(n : ℝ) ^ (α / ((fn : ℝ) + 1))⌉₊ : ℝ) := by exact_mod_cast h2
    linarith
  have hL_ge_rpow : (n : ℝ) ^ (α / ((fn : ℝ) + 1)) ≤ (L : ℝ) := by
    have hexp_le : α / ((fn : ℝ) + 1) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ (fn : ℝ) + 1 := by linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hrpow_le_sqrt : (n : ℝ) ^ (α / ((fn : ℝ) + 1)) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_le
    have hsqrt_le : Real.sqrt (n : ℝ) + 1 ≤ (n : ℝ) := by
      have h4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn16)
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      nlinarith only [h4, hsq]
    have hceil_le_n : ⌈(n : ℝ) ^ (α / ((fn : ℝ) + 1))⌉₊ ≤ n :=
      Nat.ceil_le.mpr (le_trans hrpow_le_sqrt (by linarith))
    have hL_eq : L = max 2 ⌈(n : ℝ) ^ (α / ((fn : ℝ) + 1))⌉₊ :=
      min_eq_right (max_le (by omega) hceil_le_n)
    rw [hL_eq]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
  set q := detRPCAlphabet m L fn
  set X : ℝ := A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2
  have hsub_n : X ^ ((fn : ℝ) + 2) ≤ (n : ℝ) ^ ε := by
    simpa [X, one_mul] using hsub n hn2
  have hq1_le : (q : ℝ) + 1 ≤ X * (n : ℝ) ^ (α / ((fn : ℝ) + 1)) := by
    have hm : m < n ^ 2 := edgeCard_lt_sq G (by omega)
    have hbase := detRPCAlphabet_le (by omega : 2 ≤ n) hm hfn1 hL2
    have hlogL_ge : (α / ((fn : ℝ) + 1)) * Real.log (n : ℝ) ≤ Real.log (L : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hL_ge_rpow
      rwa [Real.log_rpow hn_pos] at h1
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
    have hratio_le : Real.log (n : ℝ) / Real.log (L : ℝ) ≤ ((fn : ℝ) + 1) / α := by
      rw [div_le_div_iff₀ hlogL_pos hα0]
      have h1 := mul_le_mul_of_nonneg_left hlogL_ge (by positivity : 0 ≤ (fn : ℝ) + 1)
      have h2 : ((fn : ℝ) + 1) * (α / ((fn : ℝ) + 1) * Real.log (n : ℝ)) =
          α * Real.log (n : ℝ) := by field_simp
      linarith
    have hratio_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log (L : ℝ) := by
      rw [one_le_div hlogL_pos]; exact Real.log_le_log hL_pos (by exact_mod_cast hLn)
    have hL2r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    have hq_27 : (q : ℝ) + 1 ≤
        27 * (fn : ℝ) * (L : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ)) := by
      have h1 : 4 * (L : ℝ) + 7 ≤ 11 * (L : ℝ) := by linarith
      have h2 : 11 * (L : ℝ) ≤
          11 * (fn : ℝ) * (L : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hfn_r hratio_ge1)
          (by positivity : 0 ≤ 11 * (L : ℝ))
        linarith
      linarith
    have hq_54 : (q : ℝ) + 1 ≤
        (54 / α) * ((fn : ℝ) + 1) ^ 2 * (n : ℝ) ^ (α / ((fn : ℝ) + 1)) := by
      calc (q : ℝ) + 1
          ≤ 27 * (fn : ℝ) * (2 * (n : ℝ) ^ (α / ((fn : ℝ) + 1))) * (((fn : ℝ) + 1) / α) := by
            refine hq_27.trans ?_
            gcongr
        _ ≤ 27 * ((fn : ℝ) + 1) * (2 * (n : ℝ) ^ (α / ((fn : ℝ) + 1))) *
              (((fn : ℝ) + 1) / α) := by gcongr; linarith
        _ = (54 / α) * ((fn : ℝ) + 1) ^ 2 * (n : ℝ) ^ (α / ((fn : ℝ) + 1)) := by ring
    have h54_le : 54 / α ≤ A_all :=
      le_trans (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hα0)) (le_max_right _ _)
    have hl1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge2]
    have hX_ge : (54 / α) * ((fn : ℝ) + 1) ^ 2 ≤ X := by
      have ha := mul_le_mul_of_nonneg_right h54_le (sq_nonneg ((fn : ℝ) + 1))
      have hb := le_mul_of_one_le_right (by positivity : 0 ≤ A_all * ((fn : ℝ) + 1) ^ 2) hl1
      unfold X; linarith
    exact hq_54.trans (mul_le_mul_of_nonneg_right hX_ge (by positivity))
  have hG_bound : (q : ℝ) * ((q : ℝ) + 1) ^ fn ≤ (n : ℝ) ^ α * X ^ (fn + 1) := by
    have hrpow_pow : ((n : ℝ) ^ (α / ((fn : ℝ) + 1))) ^ (fn + 1) = (n : ℝ) ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      congr 1; push_cast; field_simp
    calc (q : ℝ) * ((q : ℝ) + 1) ^ fn
        ≤ ((q : ℝ) + 1) ^ (fn + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (X * (n : ℝ) ^ (α / ((fn : ℝ) + 1))) ^ (fn + 1) :=
          pow_le_pow_left₀ (by positivity) hq1_le (fn + 1)
      _ = X ^ (fn + 1) * ((n : ℝ) ^ (α / ((fn : ℝ) + 1))) ^ (fn + 1) := mul_pow _ _ _
      _ = (n : ℝ) ^ α * X ^ (fn + 1) := by rw [hrpow_pow, mul_comm]
  have habsorb : ∀ Y : ℝ, 0 ≤ Y → Y ≤ X →
      (q : ℝ) * ((q : ℝ) + 1) ^ fn * Y ≤ (n : ℝ) ^ α * (n : ℝ) ^ ε := by
    intro Y hY0 hYX
    have h1 := mul_le_mul hG_bound hYX hY0 (by positivity)
    have hpow : X ^ (fn + 1) * X = X ^ ((fn : ℝ) + 2) := by
      rw [← pow_succ, ← Real.rpow_natCast]; congr 1; push_cast; ring
    calc (q : ℝ) * ((q : ℝ) + 1) ^ fn * Y
        ≤ (n : ℝ) ^ α * X ^ (fn + 1) * X := h1
      _ = (n : ℝ) ^ α * X ^ ((fn : ℝ) + 2) := by rw [mul_assoc, hpow]
      _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hsub_n (by positivity)
  have hpow_split : (n : ℝ) ^ (1 + α + (1 : ℝ) / (k : ℝ) + ε) =
      (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * ((n : ℝ) ^ α * (n : ℝ) ^ ε) := by
    rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_one]; ring
  have h1log : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hclog_n2 : ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) :=
    clog_add_two_le_four_log hn16
  have hmn_le_Cm : ((m + n : ℕ) : ℝ) ≤ C_m * (m : ℝ) := by
    push_cast
    have hn_le_m : (n : ℝ) ≤ (1 / c_m) * (m : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hcm]; linarith
    linarith
  dsimp only
  refine ⟨h3.1, ?_, ?_, fun s t F hF ↦ (h3.2 s t F hF).2⟩
  · -- Space `≤ k * n ^ (1 + α + 1/k + ε)`
    have hsp := largeDiamSpace_le G w (by omega) hk hfn1 hL2
    have h25 : 25 * (1 + Real.log (n : ℝ)) ≤ X := by
      have hA50 : 50 ≤ A_all := le_trans (by linarith) (le_max_left _ _)
      have hf1_sq : (1 : ℝ) ≤ ((fn : ℝ) + 1) ^ 2 := by nlinarith only [hfn_r]
      have hl_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge2]
      have ha : 50 * Real.log (n : ℝ) ≤ A_all * (Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul hA50 hl_sq (by linarith) (by positivity)
      have hb := le_mul_of_one_le_right
        (by positivity : 0 ≤ A_all * (Real.log (n : ℝ)) ^ 2) hf1_sq
      unfold X; linarith only [h1log, ha, hb]
    have hfac := habsorb (25 * (1 + Real.log (n : ℝ))) (by positivity) h25
    rw [hpow_split]
    have hre : (q : ℝ) * ((q : ℝ) + 1) ^ fn *
        (25 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ))) =
        ((q : ℝ) * ((q : ℝ) + 1) ^ fn * (25 * (1 + Real.log (n : ℝ)))) *
          ((k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by ring
    rw [hre] at hsp
    have hmul := mul_le_mul_of_nonneg_right hfac
      (by positivity : 0 ≤ (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
    linarith only [hsp, hmul]
  · -- Preprocessing `≤ k * m * n ^ (1 + α + 1/k + ε)`
    have hpr := largeDiamPreprocCost_le G w (by omega) hk hfn1 hL2
    have h96 : 96 * C_m * (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤ X := by
      have hA768 : 768 * C_m ≤ A_all := le_trans (by linarith) (le_max_left _ _)
      have hl : (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤
          8 * (Real.log (n : ℝ)) ^ 2 := by
        have := mul_le_mul h1log hclog_n2 (Nat.cast_nonneg _) (by positivity)
        linarith
      have h1 : 96 * C_m * ((1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) ≤
          768 * C_m * (Real.log (n : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 96 * C_m)
        linarith
      have hf1_sq : (1 : ℝ) ≤ ((fn : ℝ) + 1) ^ 2 := by nlinarith only [hfn_r]
      have ha := mul_le_mul hA768 hf1_sq zero_le_one (by positivity)
      have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg (Real.log (n : ℝ)))
      unfold X; linarith only [h1, hb]
    have hfac := habsorb
      (96 * C_m * (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ))
      (by positivity) h96
    rw [hpow_split]
    have hpr' : (largeDiamPreprocCost G w k fn L hfn1 hL2 : ℝ) ≤
        ((q : ℝ) * ((q : ℝ) + 1) ^ fn *
          (96 * C_m * (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ))) *
          ((k : ℝ) * (m : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
      refine hpr.trans ?_
      have hstep : (q : ℝ) * ((q : ℝ) + 1) ^ fn *
          (96 * (k : ℝ) * (n : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) ≤
          (q : ℝ) * ((q : ℝ) + 1) ^ fn *
            (96 * (k : ℝ) * (n : ℝ) * (C_m * (m : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by gcongr
      linarith only [hstep]
    have hmul := mul_le_mul_of_nonneg_right hfac
      (by positivity : 0 ≤ (k : ℝ) * (m : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
    linarith only [hpr', hmul]

end Papers.arxiv_2304_14184
