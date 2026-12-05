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

public import Papers.arxiv_2304_14184.DeterministicRPC
public import Papers.arxiv_2304_14184.Pivots

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pivot Spanners and Auxiliary Graph `H^F` (Lemma 4)

Formalization of the dense pivot graphs $H_{(j, S)}$, their capped $(2k-1)$-spanners $T_{(j, S)}$,
the query-time auxiliary graph $H^F$ on $B \cup \{s, t\}$ (`main.tex:843-890`), and **Lemma 4**
(`lem:spanner_for_pivots`, `main.tex:903-909`, proof `main.tex:1144-1195`).

## Main definitions

* `Papers.arxiv_2304_14184.largeDiamPivots`: deterministic pivot set $B$ for the deterministic
  $(L, f)$-RPC.
* `Papers.arxiv_2304_14184.pivotDenseGraph`, `pivotDenseWeight`, `pivotSpanner`: dense weighted
  pivot graphs $H_{(j, S)}$ and their capped $(2k-1)$-spanners $T_{(j, S)}$.
* `Papers.arxiv_2304_14184.AuxVert`, `auxGraph`, `auxWeight`: simple weighted auxiliary graph
  $H^F$ on $B \cup \{s, t\}$ (keeping minimum edge weight across $\mathcal{G}_F$,
  `main.tex:880-884`).

## Main results

* `Papers.arxiv_2304_14184.card_largeDiamPivots_le`: upper bound on $|B|$ via Lemma 2.
* `Papers.arxiv_2304_14184.pivotSpanner_edgeCard_le_k`, `pivotSpanner_edgeCard_le_log`:
  simultaneous $O(k |B|^{1+1/k} \log |B|)$ and $O(|B|^{1+1/k} \log^2 |B|)$ edge-count bounds for
  each pivot spanner $T_{(j, S)}$.
* `Papers.arxiv_2304_14184.lemma_spanner_for_pivots`: **Lemma 4** (`lem:spanner_for_pivots`,
  `main.tex:903-909`).
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2304_14184

universe u

section PivotSpannerCore

variable {V : Type u} [Fintype V]

/-! ### Dense pivot graphs `H_idx` and their capped `(2k - 1)`-spanners `T_idx` -/

/-- The deterministic pivot set `B` computed by Lemma 2 for Karthik–Parter's deterministic
`(L, f)`-RPC (`main.tex:843`). -/
noncomputable def largeDiamPivots (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) : Finset V :=
  let _ : Fintype (DetRPCIdx (edgeCard G) L f) := Fintype.ofFinite _
  detPivotSet G w (detRPCSubgraph G L f hf hL) L f

/-- Upper bound on the deterministic pivot set size `|largeDiamPivots|` from Lemma 2. -/
theorem card_largeDiamPivots_le {G : SimpleGraph V} {w : V → V → ℝ≥0} (hw : IsPosWeight G w)
    {f L : ℕ} (hn : 1 ≤ Fintype.card V) (hf : 1 ≤ f) (hL : 2 ≤ L) :
    ((largeDiamPivots G w f L hf hL).card : ℝ) ≤
      24 * ((f : ℝ) * (Fintype.card V : ℝ) / (L : ℝ)) *
        (1 + Real.log ((Nat.card (DetRPCIdx (edgeCard G) L f) : ℝ) *
          (Fintype.card V : ℝ) ^ 2 + 1)) := by
  let _ : Fintype (DetRPCIdx (edgeCard G) L f) := Fintype.ofFinite _
  have hcard : Fintype.card (DetRPCIdx (edgeCard G) L f) =
      Nat.card (DetRPCIdx (edgeCard G) L f) := (Nat.card_eq_fintype_card).symm
  unfold largeDiamPivots
  dsimp only
  rw [← hcard]
  exact card_detPivotSet_le hw (detRPCSubgraph_le G L f hf hL) hn hf (by omega)

/-- Dense weighted pivot graph `H_idx` on `largeDiamPivots` (`main.tex:844-846`): distinct pivots
at finite distance in `detRPCSubgraph G L f hf hL idx`. -/
noncomputable def pivotDenseGraph (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) (idx : DetRPCIdx (edgeCard G) L f) :
    SimpleGraph (largeDiamPivots G w f L hf hL) where
  Adj x y := x ≠ y ∧
    wdist (detRPCSubgraph G L f hf hL idx) w x.1 y.1 < ⊤ ∧
    wdist (detRPCSubgraph G L f hf hL idx) w y.1 x.1 < ⊤
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

/-- Symmetric edge weight `d_{G_idx}(x, y)` on `pivotDenseGraph` (`main.tex:845`). -/
noncomputable def pivotDenseWeight (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) (idx : DetRPCIdx (edgeCard G) L f)
    (x y : largeDiamPivots G w f L hf hL) : ℝ≥0 :=
  min (wdist (detRPCSubgraph G L f hf hL idx) w x.1 y.1).toNNReal
    (wdist (detRPCSubgraph G L f hf hL idx) w y.1 x.1).toNNReal

private theorem pivotDenseWeight_symm (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) (idx : DetRPCIdx (edgeCard G) L f)
    (x y : largeDiamPivots G w f L hf hL) :
    pivotDenseWeight G w f L hf hL idx x y = pivotDenseWeight G w f L hf hL idx y x :=
  min_comm _ _

private theorem pivotDenseWeight_coe_eq {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {f L : ℕ} (hf : 1 ≤ f) (hL : 2 ≤ L)
    (idx : DetRPCIdx (edgeCard G) L f) {x y : largeDiamPivots G w f L hf hL}
    (hfin : wdist (detRPCSubgraph G L f hf hL idx) w x.1 y.1 < ⊤) :
    (pivotDenseWeight G w f L hf hL idx x y : ℝ≥0∞) =
      wdist (detRPCSubgraph G L f hf hL idx) w x.1 y.1 := by
  unfold pivotDenseWeight
  rw [wdist_comm hw.symm y.1 x.1, min_self, ENNReal.coe_toNNReal (ne_of_lt hfin)]

private theorem pivotDenseWeight_isPosWeight {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {f L : ℕ} (hf : 1 ≤ f) (hL : 2 ≤ L)
    (idx : DetRPCIdx (edgeCard G) L f) :
    IsPosWeight (pivotDenseGraph G w f L hf hL idx) (pivotDenseWeight G w f L hf hL idx) where
  symm := pivotDenseWeight_symm G w f L hf hL idx
  pos := fun x y ⟨hne, hfin, _⟩ ↦ by
    have hcoe := pivotDenseWeight_coe_eq hw hf hL idx hfin
    have hreach := (wdist_lt_top_iff_reachable _ w x.1 y.1).mp hfin
    obtain ⟨p, _, hp⟩ := exists_isShortestPath (hw.mono (detRPCSubgraph_le G L f hf hL idx)) hreach
    have hne_val : x.1 ≠ y.1 := fun heq ↦ hne (Subtype.ext heq)
    have hlen : 0 < p.length := by
      cases hp0 : p.length with
      | zero => exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero hp0) hne_val
      | succ _ => omega
    have hpos_w : 0 < walkWeight w p :=
      walkWeight_pos_of_length_pos (hw.mono (detRPCSubgraph_le G L f hf hL idx)) hlen
    have hcoe_eq : (pivotDenseWeight G w f L hf hL idx x y : ℝ≥0∞) = (walkWeight w p : ℝ≥0∞) :=
      hcoe.trans (isShortestPath_iff.mp hp).symm
    exact ENNReal.coe_inj.mp hcoe_eq ▸ hpos_w

/-- Capped `(2k - 1)`-spanner `T_idx` of `pivotDenseGraph idx` (`main.tex:847-848`), using
effective stretch `k' = kCap |B| k` so both `|E(T_idx)| ≤ O(k |B|^{1+1/k} log |B|)` and
`|E(T_idx)| ≤ O(|B|^{1+1/k} log^2 |B|)` hold for all `k ≥ 1`. -/
noncomputable def pivotSpanner (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) (idx : DetRPCIdx (edgeCard G) L f) :
    SimpleGraph (largeDiamPivots G w f L hf hL) :=
  let B := largeDiamPivots G w f L hf hL
  cappedSpanner (pivotDenseGraph G w f L hf hL idx) (pivotDenseWeight G w f L hf hL idx)
    (kCap B.card k)

private theorem pivotSpanner_isWeightedSpanner {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L)
    (idx : DetRPCIdx (edgeCard G) L f) :
    IsWeightedSpanner (pivotDenseGraph G w f L hf hL idx) (pivotDenseWeight G w f L hf hL idx)
      ((2 * k - 1 : ℕ) : ℝ≥0∞) (pivotSpanner G w k f L hf hL idx) := by
  set B := largeDiamPivots G w f L hf hL
  have hk' : 1 ≤ kCap B.card k := one_le_kCap hk
  have hcomp := capped_compatible (pivotDenseWeight_isPosWeight hw hf hL idx) hk'
  have hsp := isWeightedSpanner_iff.mp hcomp.isWeightedSpanner
  rw [isWeightedSpanner_iff]
  refine ⟨hsp.1, fun x y ↦ ⟨(hsp.2 x y).1, ?_⟩⟩
  have hmono : ((2 * kCap B.card k - 1 : ℕ) : ℝ≥0∞) ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) := by
    have := kCap_le_k B.card k
    exact_mod_cast (by omega : 2 * kCap B.card k - 1 ≤ 2 * k - 1)
  exact (hsp.2 x y).2.trans (mul_le_mul_left hmono _)

/-- Edge-count bound `|E(T_idx)| ≤ 8 k |B|^{1 + 1/k} (1 + log max(1, |B|))` for the pivot
spanner `T_idx` (used for the space bound in Theorem 2). -/
theorem pivotSpanner_edgeCard_le_k (G : SimpleGraph V) (w : V → V → ℝ≥0)
    {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L) (idx : DetRPCIdx (edgeCard G) L f) :
    let B := largeDiamPivots G w f L hf hL
    (edgeCard (pivotSpanner G w k f L hf hL idx) : ℝ) ≤
      8 * (k : ℝ) * (B.card : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (1 + Real.log ((max 1 B.card : ℕ) : ℝ)) := by
  set B := largeDiamPivots G w f L hf hL
  dsimp only
  by_cases hB0 : B.card = 0
  · have hemp : IsEmpty B := Fintype.card_eq_zero_iff.mp (by rw [Fintype.card_coe]; exact hB0)
    have h0 : edgeCard (pivotSpanner G w k f L hf hL idx) = 0 := by
      classical
      rw [edgeCard_eq]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦ ?_)
      induction e using Sym2.ind with
      | _ x _ => exact hemp.false x
    rw [h0, hB0]; simp
  · have hB1 : 1 ≤ B.card := Nat.pos_of_ne_zero hB0
    have hcard_eq : Fintype.card B = B.card := Fintype.card_coe B
    have hcap := cappedSpanner_edgeCard_le (pivotDenseGraph G w f L hf hL idx)
      (pivotDenseWeight G w f L hf hL idx) (one_le_kCap (n := B.card) hk)
      (hcard_eq.symm ▸ hB1)
    rw [hcard_eq] at hcap
    have hk_le : (kCap B.card k : ℝ) ≤ (k : ℝ) := by exact_mod_cast kCap_le_k B.card k
    have hr_le : (B.card : ℝ) ^ ((1 : ℝ) / (kCap B.card k : ℝ)) ≤
        2 * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := rpow_inv_kCap_le hB1 hk
    have hmax : (max 1 B.card : ℕ) = B.card := max_eq_right hB1
    rw [hmax]
    have hlog_nn : 0 ≤ 1 + Real.log (B.card : ℝ) := by
      have : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB1
      linarith [Real.log_nonneg this]
    calc (edgeCard (pivotSpanner G w k f L hf hL idx) : ℝ)
        ≤ 4 * (kCap B.card k : ℝ) * (B.card : ℝ) *
            (B.card : ℝ) ^ ((1 : ℝ) / (kCap B.card k : ℝ)) * (1 + Real.log (B.card : ℝ)) := hcap
      _ ≤ 4 * (k : ℝ) * (B.card : ℝ) *
            (2 * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ))) * (1 + Real.log (B.card : ℝ)) := by gcongr
      _ = 8 * (k : ℝ) * (B.card : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (1 + Real.log (B.card : ℝ)) := by ring

/-- Edge-count bound `|E(T_idx)| ≤ 8 max(1, ⌈log₂(|B|+1)⌉) |B|^{1 + 1/k} (1 + log max(1, |B|))`
with no linear factor of `k` (used for the `k`-free query-time bound in Lemma 3 and Theorem 2). -/
theorem pivotSpanner_edgeCard_le_log (G : SimpleGraph V) (w : V → V → ℝ≥0)
    {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L) (idx : DetRPCIdx (edgeCard G) L f) :
    let B := largeDiamPivots G w f L hf hL
    (edgeCard (pivotSpanner G w k f L hf hL idx) : ℝ) ≤
      8 * ((max 1 (Nat.clog 2 (B.card + 1)) : ℕ) : ℝ) *
        (B.card : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (1 + Real.log ((max 1 B.card : ℕ) : ℝ)) := by
  set B := largeDiamPivots G w f L hf hL
  dsimp only
  by_cases hB0 : B.card = 0
  · have hemp : IsEmpty B := Fintype.card_eq_zero_iff.mp (by rw [Fintype.card_coe]; exact hB0)
    have h0 : edgeCard (pivotSpanner G w k f L hf hL idx) = 0 := by
      classical
      rw [edgeCard_eq]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦ ?_)
      induction e using Sym2.ind with
      | _ x _ => exact hemp.false x
    rw [h0, hB0]; simp
  · have hB1 : 1 ≤ B.card := Nat.pos_of_ne_zero hB0
    have hcard_eq : Fintype.card B = B.card := Fintype.card_coe B
    have hcap := cappedSpanner_edgeCard_le (pivotDenseGraph G w f L hf hL idx)
      (pivotDenseWeight G w f L hf hL idx) (one_le_kCap (n := B.card) hk)
      (hcard_eq.symm ▸ hB1)
    rw [hcard_eq] at hcap
    have hk_le : (kCap B.card k : ℝ) ≤ ((max 1 (Nat.clog 2 (B.card + 1)) : ℕ) : ℝ) := by
      exact_mod_cast kCap_le_clog B.card k
    have hr_le : (B.card : ℝ) ^ ((1 : ℝ) / (kCap B.card k : ℝ)) ≤
        2 * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := rpow_inv_kCap_le hB1 hk
    have hmax : (max 1 B.card : ℕ) = B.card := max_eq_right hB1
    rw [hmax]
    have hlog_nn : 0 ≤ 1 + Real.log (B.card : ℝ) := by
      have : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB1
      linarith [Real.log_nonneg this]
    calc (edgeCard (pivotSpanner G w k f L hf hL idx) : ℝ)
        ≤ 4 * (kCap B.card k : ℝ) * (B.card : ℝ) *
            (B.card : ℝ) ^ ((1 : ℝ) / (kCap B.card k : ℝ)) * (1 + Real.log (B.card : ℝ)) := hcap
      _ ≤ 4 * ((max 1 (Nat.clog 2 (B.card + 1)) : ℕ) : ℝ) * (B.card : ℝ) *
            (2 * (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ))) * (1 + Real.log (B.card : ℝ)) := by gcongr
      _ = 8 * ((max 1 (Nat.clog 2 (B.card + 1)) : ℕ) : ℝ) * (B.card : ℝ) *
            (B.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (B.card : ℝ)) := by ring

/-! ### Auxiliary weighted graph `H^F` on `B ∪ {s, t}` (`main.tex:880-890`) -/

/-- Vertex set `V(H^F) = B ∪ {s, t}` of the auxiliary graph `H^F` (`main.tex:885`). -/
abbrev AuxVert (B : Finset V) (s t : V) : Type u :=
  {v : V // v ∈ B ∨ v = s ∨ v = t}

private noncomputable def auxEdgeCands (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) (s t : V) (F : Finset (Sym2 V)) (hF : F.card ≤ f)
    (a b : AuxVert (largeDiamPivots G w f L hf hL) s t) : Finset ℝ≥0 := by
  classical
  let B := largeDiamPivots G w f L hf hL
  let q := detRPCAlphabet (edgeCard G) L f
  let idxs := detRPCQueryIndices G L f hf hL F hF
  let spCands : Finset ℝ≥0 :=
    if h : a.1 ∈ B ∧ b.1 ∈ B then
      ((Finset.univ : Finset (Fin q)).filter fun j ↦
        (pivotSpanner G w k f L hf hL (idxs j)).Adj ⟨a.1, h.1⟩ ⟨b.1, h.2⟩).image fun j ↦
        pivotDenseWeight G w f L hf hL (idxs j) ⟨a.1, h.1⟩ ⟨b.1, h.2⟩
    else ∅
  let sCands1 : Finset ℝ≥0 :=
    if a.1 = s ∧ b.1 ∈ B then
      ((Finset.univ : Finset (Fin q)).filter fun j ↦
        cappedQuery (detRPCSubgraph G L f hf hL (idxs j)) w k s b.1 < ⊤).image fun j ↦
        (cappedQuery (detRPCSubgraph G L f hf hL (idxs j)) w k s b.1).toNNReal
    else ∅
  let sCands2 : Finset ℝ≥0 :=
    if b.1 = s ∧ a.1 ∈ B then
      ((Finset.univ : Finset (Fin q)).filter fun j ↦
        cappedQuery (detRPCSubgraph G L f hf hL (idxs j)) w k s a.1 < ⊤).image fun j ↦
        (cappedQuery (detRPCSubgraph G L f hf hL (idxs j)) w k s a.1).toNNReal
    else ∅
  let tCands1 : Finset ℝ≥0 :=
    if a.1 = t ∧ b.1 ∈ B then
      ((Finset.univ : Finset (Fin q)).filter fun j ↦
        cappedQuery (detRPCSubgraph G L f hf hL (idxs j)) w k b.1 t < ⊤).image fun j ↦
        (cappedQuery (detRPCSubgraph G L f hf hL (idxs j)) w k b.1 t).toNNReal
    else ∅
  let tCands2 : Finset ℝ≥0 :=
    if b.1 = t ∧ a.1 ∈ B then
      ((Finset.univ : Finset (Fin q)).filter fun j ↦
        cappedQuery (detRPCSubgraph G L f hf hL (idxs j)) w k a.1 t < ⊤).image fun j ↦
        (cappedQuery (detRPCSubgraph G L f hf hL (idxs j)) w k a.1 t).toNNReal
    else ∅
  exact spCands ∪ ((sCands1 ∪ sCands2) ∪ (tCands1 ∪ tCands2))

private theorem auxEdgeCands_symm (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) (s t : V) (F : Finset (Sym2 V)) (hF : F.card ≤ f)
    (a b : AuxVert (largeDiamPivots G w f L hf hL) s t) :
    auxEdgeCands G w k f L hf hL s t F hF a b = auxEdgeCands G w k f L hf hL s t F hF b a := by
  classical
  unfold auxEdgeCands
  dsimp only
  congr 1
  · split_ifs with h1 h2 h3
    · ext r
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hadj, rfl⟩
        exact ⟨j, hadj.symm, pivotDenseWeight_symm G w f L hf hL _ _ _⟩
      · rintro ⟨j, hadj, rfl⟩
        exact ⟨j, hadj.symm, pivotDenseWeight_symm G w f L hf hL _ _ _⟩
    · exact absurd ⟨h1.2, h1.1⟩ h2
    · exact absurd ⟨h3.2, h3.1⟩ h1
    · rfl
  · congr 1
    · exact Finset.union_comm _ _
    · exact Finset.union_comm _ _

/-- Simple weighted auxiliary graph `H^F` on `B ∪ {s, t}` (`main.tex:880-890`): joins distinct
vertices whenever at least one spanner edge from `T_{(j, S)}` (`(j, S) ∈ 𝒢_F`) or endpoint–pivot
oracle edge (`D_{(j, S)}(s, x)` or `D_{(j, S)}(x, t)`) is finite. -/
noncomputable def auxGraph (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) (s t : V) (F : Finset (Sym2 V)) (hF : F.card ≤ f) :
    SimpleGraph (AuxVert (largeDiamPivots G w f L hf hL) s t) where
  Adj a b := a ≠ b ∧ (auxEdgeCands G w k f L hf hL s t F hF a b).Nonempty
  symm := ⟨fun a b ⟨hne, hne_c⟩ ↦
    ⟨hne.symm, auxEdgeCands_symm G w k f L hf hL s t F hF a b ▸ hne_c⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Edge weight on `H^F`: minimum weight among all parallel spanner and oracle edges joining
`a` and `b` (`main.tex:880-884`). -/
noncomputable def auxWeight (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f L : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L) (s t : V) (F : Finset (Sym2 V)) (hF : F.card ≤ f)
    (a b : AuxVert (largeDiamPivots G w f L hf hL) s t) : ℝ≥0 := by
  classical
  exact if h : (auxEdgeCands G w k f L hf hL s t F hF a b).Nonempty then
    (auxEdgeCands G w k f L hf hL s t F hF a b).min' h
  else 0

private theorem auxWeight_le_of_mem {G : SimpleGraph V} {w : V → V → ℝ≥0}
    {k f L : ℕ} (hf : 1 ≤ f) (hL : 2 ≤ L) {s t : V} {F : Finset (Sym2 V)} (hF : F.card ≤ f)
    {a b : AuxVert (largeDiamPivots G w f L hf hL) s t} {r : ℝ≥0}
    (hr : r ∈ auxEdgeCands G w k f L hf hL s t F hF a b) :
    auxWeight G w k f L hf hL s t F hF a b ≤ r := by
  classical
  unfold auxWeight
  split_ifs with hne
  · exact Finset.min'_le _ r hr
  · exact absurd ⟨r, hr⟩ hne

private theorem rdist_le_auxWeight_of_adj {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L)
    {s t : V} {F : Finset (Sym2 V)} (hF : F.card ≤ f)
    {a b : AuxVert (largeDiamPivots G w f L hf hL) s t}
    (hadj : (auxGraph G w k f L hf hL s t F hF).Adj a b) :
    rdist G w a.1 b.1 F ≤ (auxWeight G w k f L hf hL s t F hF a b : ℝ≥0∞) := by
  classical
  have hsound := detRPC_queryIndices_sound G w hf hL F hF
  have hne : (auxEdgeCands G w k f L hf hL s t F hF a b).Nonempty := hadj.2
  have hmem : auxWeight G w k f L hf hL s t F hF a b ∈
      auxEdgeCands G w k f L hf hL s t F hF a b := by
    unfold auxWeight
    split_ifs
    exact Finset.min'_mem _ hne
  unfold auxEdgeCands at hmem
  dsimp only at hmem
  rcases Finset.mem_union.mp hmem with hsp | hrest
  · split_ifs at hsp with hab
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hsp
      obtain ⟨j, hadj_sp, hw_eq⟩ := hsp
      have hsp_le := (isWeightedSpanner_iff.mp
        (pivotSpanner_isWeightedSpanner hw hk hf hL (detRPCQueryIndices G L f hf hL F hF j))).1
      have hdense := hsp_le hadj_sp
      rw [← hw_eq, pivotDenseWeight_coe_eq hw hf hL _ hdense.2.1]
      exact rdist_le_wdist_of_disjoint (detRPCSubgraph_le G L f hf hL _) (hsound.1 j) a.1 b.1
    · simp at hsp
  · rcases Finset.mem_union.mp hrest with hs | ht
    · rcases Finset.mem_union.mp hs with hs1 | hs2
      · split_ifs at hs1 with hcond
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs1
          obtain ⟨j, hfin, hw_eq⟩ := hs1
          rw [← hw_eq, ENNReal.coe_toNNReal (ne_of_lt hfin), hcond.1]
          have hSub := detRPCSubgraph_le G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)
          have hdo := isDistanceOracle_iff.mp (capped_compatible (hw.mono hSub) hk).isDistanceOracle
          exact (rdist_le_wdist_of_disjoint hSub (hsound.1 j) s b.1).trans (hdo s b.1).1
        · simp at hs1
      · split_ifs at hs2 with hcond
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs2
          obtain ⟨j, hfin, hw_eq⟩ := hs2
          rw [← hw_eq, ENNReal.coe_toNNReal (ne_of_lt hfin), hcond.1, rdist_eq_wdist,
            wdist_comm hw.symm a.1 s, ← rdist_eq_wdist]
          have hSub := detRPCSubgraph_le G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)
          have hdo := isDistanceOracle_iff.mp (capped_compatible (hw.mono hSub) hk).isDistanceOracle
          exact (rdist_le_wdist_of_disjoint hSub (hsound.1 j) s a.1).trans (hdo s a.1).1
        · simp at hs2
    · rcases Finset.mem_union.mp ht with ht1 | ht2
      · split_ifs at ht1 with hcond
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht1
          obtain ⟨j, hfin, hw_eq⟩ := ht1
          rw [← hw_eq, ENNReal.coe_toNNReal (ne_of_lt hfin), hcond.1, rdist_eq_wdist,
            wdist_comm hw.symm t b.1, ← rdist_eq_wdist]
          have hSub := detRPCSubgraph_le G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)
          have hdo := isDistanceOracle_iff.mp (capped_compatible (hw.mono hSub) hk).isDistanceOracle
          exact (rdist_le_wdist_of_disjoint hSub (hsound.1 j) b.1 t).trans (hdo b.1 t).1
        · simp at ht1
      · split_ifs at ht2 with hcond
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht2
          obtain ⟨j, hfin, hw_eq⟩ := ht2
          rw [← hw_eq, ENNReal.coe_toNNReal (ne_of_lt hfin), hcond.1]
          have hSub := detRPCSubgraph_le G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)
          have hdo := isDistanceOracle_iff.mp (capped_compatible (hw.mono hSub) hk).isDistanceOracle
          exact (rdist_le_wdist_of_disjoint hSub (hsound.1 j) a.1 t).trans (hdo a.1 t).1
        · simp at ht2

/-- Every walk in `H^F` has weight at least the replacement distance between its endpoints. -/
private theorem rdist_le_walkWeight_auxGraph {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L)
    {s t : V} {F : Finset (Sym2 V)} (hF : F.card ≤ f)
    {a b : AuxVert (largeDiamPivots G w f L hf hL) s t}
    (p : (auxGraph G w k f L hf hL s t F hF).Walk a b) :
    rdist G w a.1 b.1 F ≤ (walkWeight (auxWeight G w k f L hf hL s t F hF) p : ℝ≥0∞) := by
  induction p with
  | nil => rw [rdist_eq_wdist, wdist_self]; exact zero_le
  | @cons u v z hadj p' ih =>
    rw [walkWeight_cons, ENNReal.coe_add]
    calc rdist G w u.1 z.1 F
        ≤ rdist G w u.1 v.1 F + rdist G w v.1 z.1 F := by
          rw [rdist_eq_wdist, rdist_eq_wdist, rdist_eq_wdist]
          exact wdist_triangle _ w u.1 v.1 z.1
      _ ≤ (auxWeight G w k f L hf hL s t F hF u v : ℝ≥0∞) +
            (walkWeight (auxWeight G w k f L hf hL s t F hF) p' : ℝ≥0∞) :=
          add_le_add (rdist_le_auxWeight_of_adj hw hk hf hL hF hadj) ih

private theorem auxWeight_isPosWeight {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L)
    (s t : V) (F : Finset (Sym2 V)) (hF : F.card ≤ f) :
    IsPosWeight (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF) where
  symm := fun a b ↦ by
    classical
    unfold auxWeight
    have heq := auxEdgeCands_symm G w k f L hf hL s t F hF a b
    split_ifs with h1 h2 h3
    · exact le_antisymm (Finset.min'_le _ _ (heq.symm ▸ Finset.min'_mem _ h2))
        (Finset.min'_le _ _ (heq ▸ Finset.min'_mem _ h1))
    · exact absurd (heq ▸ h1) h2
    · exact absurd (heq.symm ▸ h3) h1
    · rfl
  pos := fun a b hadj ↦ by
    have hle := rdist_le_auxWeight_of_adj hw hk hf hL hF hadj
    have hne : a.1 ≠ b.1 := fun h ↦ hadj.1 (Subtype.ext h)
    have hfin : rdist G w a.1 b.1 F < ⊤ := lt_of_le_of_lt hle ENNReal.coe_lt_top
    rw [rdist_eq_wdist] at hfin hle
    have hreach := (wdist_lt_top_iff_reachable _ w a.1 b.1).mp hfin
    obtain ⟨p, _, hp⟩ := exists_isShortestPath (hw.mono (deleteEdgeSet_le G F)) hreach
    have hlen : 0 < p.length := by
      cases hp0 : p.length with
      | zero => exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero hp0) hne
      | succ _ => omega
    have hpos : (0 : ℝ≥0∞) < (walkWeight w p : ℝ≥0∞) :=
      ENNReal.coe_pos.mpr (walkWeight_pos_of_length_pos (hw.mono (deleteEdgeSet_le G F)) hlen)
    rw [isShortestPath_iff.mp hp] at hpos
    exact ENNReal.coe_pos.mp (lt_of_lt_of_le hpos hle)

/-- Upper bound for pivot-to-pivot pairs in `H^F` via any spanner `T_{idxs j}`. -/
private theorem wdist_auxGraph_pivot_le {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L)
    {s t : V} {F : Finset (Sym2 V)} (hF : F.card ≤ f)
    (j : Fin (detRPCAlphabet (edgeCard G) L f))
    (x y : largeDiamPivots G w f L hf hL) :
    wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
      ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩ ≤
      ((2 * k - 1 : ℕ) : ℝ≥0∞) *
        wdist (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)) w x.1 y.1 := by
  classical
  set idx := detRPCQueryIndices G L f hf hL F hF j
  have hlift : ∀ {u v : largeDiamPivots G w f L hf hL}
      (p : (pivotSpanner G w k f L hf hL idx).Walk u v),
      wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
        ⟨u.1, Or.inl u.2⟩ ⟨v.1, Or.inl v.2⟩ ≤
        (walkWeight (pivotDenseWeight G w f L hf hL idx) p : ℝ≥0∞) := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c hadj p' ih =>
      have hab_ne : (⟨a.1, Or.inl a.2⟩ : AuxVert _ s t) ≠ ⟨b.1, Or.inl b.2⟩ := fun heq ↦
        hadj.ne (Subtype.ext (congrArg (Subtype.val : AuxVert _ s t → V) heq))
      have hmem : pivotDenseWeight G w f L hf hL idx a b ∈
          auxEdgeCands G w k f L hf hL s t F hF ⟨a.1, Or.inl a.2⟩ ⟨b.1, Or.inl b.2⟩ := by
        unfold auxEdgeCands
        dsimp only
        refine Finset.mem_union_left _ ?_
        have hcond : a.1 ∈ largeDiamPivots G w f L hf hL ∧ b.1 ∈ largeDiamPivots G w f L hf hL :=
          ⟨a.2, b.2⟩
        split_ifs
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, hadj, rfl⟩
      have hadj_aux : (auxGraph G w k f L hf hL s t F hF).Adj
          ⟨a.1, Or.inl a.2⟩ ⟨b.1, Or.inl b.2⟩ := ⟨hab_ne, ⟨_, hmem⟩⟩
      have hw_le : auxWeight G w k f L hf hL s t F hF ⟨a.1, Or.inl a.2⟩ ⟨b.1, Or.inl b.2⟩ ≤
          pivotDenseWeight G w f L hf hL idx a b := auxWeight_le_of_mem hf hL hF hmem
      rw [walkWeight_cons, ENNReal.coe_add]
      calc wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
              ⟨a.1, Or.inl a.2⟩ ⟨c.1, Or.inl c.2⟩
          ≤ wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
              ⟨a.1, Or.inl a.2⟩ ⟨b.1, Or.inl b.2⟩ +
            wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
              ⟨b.1, Or.inl b.2⟩ ⟨c.1, Or.inl c.2⟩ := wdist_triangle _ _ _ _ _
        _ ≤ (auxWeight G w k f L hf hL s t F hF ⟨a.1, Or.inl a.2⟩ ⟨b.1, Or.inl b.2⟩ : ℝ≥0∞) +
              (walkWeight (pivotDenseWeight G w f L hf hL idx) p' : ℝ≥0∞) :=
            add_le_add (wdist_le_weight_of_adj _ hadj_aux) ih
        _ ≤ (pivotDenseWeight G w f L hf hL idx a b : ℝ≥0∞) +
              (walkWeight (pivotDenseWeight G w f L hf hL idx) p' : ℝ≥0∞) :=
            add_le_add (ENNReal.coe_le_coe.mpr hw_le) le_rfl
  have hsp_all := isWeightedSpanner_iff.mp (pivotSpanner_isWeightedSpanner hw hk hf hL idx)
  have haux_le_sp : wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
      ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩ ≤
      wdist (pivotSpanner G w k f L hf hL idx) (pivotDenseWeight G w f L hf hL idx) x y := by
    by_cases hfin :
        wdist (pivotSpanner G w k f L hf hL idx) (pivotDenseWeight G w f L hf hL idx) x y < ⊤
    · have hreach := (wdist_lt_top_iff_reachable _ _ x y).mp hfin
      obtain ⟨p, _, hp⟩ := exists_isShortestPath
        ((pivotDenseWeight_isPosWeight hw hf hL idx).mono hsp_all.1) hreach
      exact (hlift p).trans_eq (isShortestPath_iff.mp hp)
    · rw [not_lt, top_le_iff] at hfin
      rw [hfin]; exact le_top
  have hsp_str := hsp_all.2 x y
  have hdense_le : wdist (pivotDenseGraph G w f L hf hL idx)
      (pivotDenseWeight G w f L hf hL idx) x y ≤
      wdist (detRPCSubgraph G L f hf hL idx) w x.1 y.1 := by
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hfin : wdist (detRPCSubgraph G L f hf hL idx) w x.1 y.1 < ⊤
      · have hfin' : wdist (detRPCSubgraph G L f hf hL idx) w y.1 x.1 < ⊤ := by
          rwa [wdist_comm hw.symm]
        have hadj : (pivotDenseGraph G w f L hf hL idx).Adj x y := ⟨hxy, hfin, hfin'⟩
        exact (wdist_le_weight_of_adj _ hadj).trans_eq (pivotDenseWeight_coe_eq hw hf hL idx hfin)
      · rw [not_lt, top_le_iff] at hfin
        rw [hfin]; exact le_top
  calc wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
          ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩
      ≤ wdist (pivotSpanner G w k f L hf hL idx) (pivotDenseWeight G w f L hf hL idx) x y :=
        haux_le_sp
    _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) *
          wdist (pivotDenseGraph G w f L hf hL idx) (pivotDenseWeight G w f L hf hL idx) x y :=
        hsp_str.2
    _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * wdist (detRPCSubgraph G L f hf hL idx) w x.1 y.1 :=
        mul_le_mul_right hdense_le _

/-- Upper bound for `s`-to-pivot edges in `H^F`. -/
private theorem wdist_auxGraph_s_pivot_le {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L)
    {s t : V} {F : Finset (Sym2 V)} (hF : F.card ≤ f)
    (j : Fin (detRPCAlphabet (edgeCard G) L f))
    (x : largeDiamPivots G w f L hf hL) :
    wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
      ⟨s, Or.inr (Or.inl rfl)⟩ ⟨x.1, Or.inl x.2⟩ ≤
      ((2 * k - 1 : ℕ) : ℝ≥0∞) *
        wdist (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)) w s x.1 := by
  classical
  set idx := detRPCQueryIndices G L f hf hL F hF j
  by_cases hsx : s = x.1
  · have heq : (⟨s, Or.inr (Or.inl rfl)⟩ : AuxVert _ s t) = ⟨x.1, Or.inl x.2⟩ := Subtype.ext hsx
    rw [heq, wdist_self]; exact zero_le
  · have hSub := detRPCSubgraph_le G L f hf hL idx
    have hdo := isDistanceOracle_iff.mp (capped_compatible (hw.mono hSub) hk).isDistanceOracle s x.1
    by_cases hfin : cappedQuery (detRPCSubgraph G L f hf hL idx) w k s x.1 < ⊤
    · have hne : (⟨s, Or.inr (Or.inl rfl)⟩ : AuxVert _ s t) ≠ ⟨x.1, Or.inl x.2⟩ := fun h ↦
        hsx (congrArg Subtype.val h)
      have hmem : (cappedQuery (detRPCSubgraph G L f hf hL idx) w k s x.1).toNNReal ∈
          auxEdgeCands G w k f L hf hL s t F hF ⟨s, Or.inr (Or.inl rfl)⟩ ⟨x.1, Or.inl x.2⟩ := by
        unfold auxEdgeCands
        dsimp only
        refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        have hcond : s = s ∧ x.1 ∈ largeDiamPivots G w f L hf hL := ⟨rfl, x.2⟩
        split_ifs
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, hfin, rfl⟩
      have hadj : (auxGraph G w k f L hf hL s t F hF).Adj
          ⟨s, Or.inr (Or.inl rfl)⟩ ⟨x.1, Or.inl x.2⟩ := ⟨hne, ⟨_, hmem⟩⟩
      calc wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
              ⟨s, Or.inr (Or.inl rfl)⟩ ⟨x.1, Or.inl x.2⟩
          ≤ (auxWeight G w k f L hf hL s t F hF
              ⟨s, Or.inr (Or.inl rfl)⟩ ⟨x.1, Or.inl x.2⟩ : ℝ≥0∞) :=
            wdist_le_weight_of_adj _ hadj
        _ ≤ ((cappedQuery (detRPCSubgraph G L f hf hL idx) w k s x.1).toNNReal : ℝ≥0∞) :=
            ENNReal.coe_le_coe.mpr (auxWeight_le_of_mem hf hL hF hmem)
        _ = cappedQuery (detRPCSubgraph G L f hf hL idx) w k s x.1 :=
            ENNReal.coe_toNNReal (ne_of_lt hfin)
        _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * wdist (detRPCSubgraph G L f hf hL idx) w s x.1 := hdo.2
    · rw [not_lt, top_le_iff] at hfin
      have htop : ((2 * k - 1 : ℕ) : ℝ≥0∞) * wdist (detRPCSubgraph G L f hf hL idx) w s x.1 = ⊤ :=
        top_le_iff.mp (hfin ▸ hdo.2)
      rw [htop]; exact le_top

/-- Upper bound for pivot-to-`t` edges in `H^F`. -/
private theorem wdist_auxGraph_pivot_t_le {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L)
    {s t : V} {F : Finset (Sym2 V)} (hF : F.card ≤ f)
    (j : Fin (detRPCAlphabet (edgeCard G) L f))
    (x : largeDiamPivots G w f L hf hL) :
    wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
      ⟨x.1, Or.inl x.2⟩ ⟨t, Or.inr (Or.inr rfl)⟩ ≤
      ((2 * k - 1 : ℕ) : ℝ≥0∞) *
        wdist (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)) w x.1 t := by
  classical
  set idx := detRPCQueryIndices G L f hf hL F hF j
  by_cases hxt : x.1 = t
  · have heq : (⟨x.1, Or.inl x.2⟩ : AuxVert _ s t) = ⟨t, Or.inr (Or.inr rfl)⟩ := Subtype.ext hxt
    rw [heq, wdist_self]; exact zero_le
  · have hSub := detRPCSubgraph_le G L f hf hL idx
    have hdo := isDistanceOracle_iff.mp (capped_compatible (hw.mono hSub) hk).isDistanceOracle x.1 t
    by_cases hfin : cappedQuery (detRPCSubgraph G L f hf hL idx) w k x.1 t < ⊤
    · have hne : (⟨x.1, Or.inl x.2⟩ : AuxVert _ s t) ≠ ⟨t, Or.inr (Or.inr rfl)⟩ := fun h ↦
        hxt (congrArg Subtype.val h)
      have hmem : (cappedQuery (detRPCSubgraph G L f hf hL idx) w k x.1 t).toNNReal ∈
          auxEdgeCands G w k f L hf hL s t F hF ⟨x.1, Or.inl x.2⟩ ⟨t, Or.inr (Or.inr rfl)⟩ := by
        unfold auxEdgeCands
        dsimp only
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        have hcond : t = t ∧ x.1 ∈ largeDiamPivots G w f L hf hL := ⟨rfl, x.2⟩
        split_ifs
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, hfin, rfl⟩
      have hadj : (auxGraph G w k f L hf hL s t F hF).Adj
          ⟨x.1, Or.inl x.2⟩ ⟨t, Or.inr (Or.inr rfl)⟩ := ⟨hne, ⟨_, hmem⟩⟩
      calc wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
              ⟨x.1, Or.inl x.2⟩ ⟨t, Or.inr (Or.inr rfl)⟩
          ≤ (auxWeight G w k f L hf hL s t F hF
              ⟨x.1, Or.inl x.2⟩ ⟨t, Or.inr (Or.inr rfl)⟩ : ℝ≥0∞) :=
            wdist_le_weight_of_adj _ hadj
        _ ≤ ((cappedQuery (detRPCSubgraph G L f hf hL idx) w k x.1 t).toNNReal : ℝ≥0∞) :=
            ENNReal.coe_le_coe.mpr (auxWeight_le_of_mem hf hL hF hmem)
        _ = cappedQuery (detRPCSubgraph G L f hf hL idx) w k x.1 t :=
            ENNReal.coe_toNNReal (ne_of_lt hfin)
        _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * wdist (detRPCSubgraph G L f hf hL idx) w x.1 t := hdo.2
    · rw [not_lt, top_le_iff] at hfin
      have htop : ((2 * k - 1 : ℕ) : ℝ≥0∞) * wdist (detRPCSubgraph G L f hf hL idx) w x.1 t = ⊤ :=
        top_le_iff.mp (hfin ▸ hdo.2)
      rw [htop]; exact le_top

/-! ### Extended-pivot short-gap decomposition and Lemma 4 (`lem:spanner_for_pivots`) -/

/-- A chain of internal pivots connecting `x` to `y` with every consecutive pair admitting a
`≤ L`-hop replacement path and exact replacement-distance additivity. -/
private def IsPivotChain (G : SimpleGraph V) (w : V → V → ℝ≥0) (F : Finset (Sym2 V)) (L : ℕ)
    (B : Finset V) : V → List V → V → Prop
  | x, [], y =>
      ∃ p : (deleteEdgeSet G F).Walk x y, IsReplacementPath G w F p ∧ p.length ≤ L
  | x, z :: zs, y =>
      z ∈ B ∧
      (∃ p : (deleteEdgeSet G F).Walk x z, IsReplacementPath G w F p ∧ p.length ≤ L) ∧
      IsPivotChain G w F L B z zs y ∧
      rdist G w x z F + rdist G w z y F = rdist G w x y F

omit [Fintype V] in
private theorem isPivotChain_append {G : SimpleGraph V} {w : V → V → ℝ≥0} {F : Finset (Sym2 V)}
    {L : ℕ} {B : Finset V} {x z y : V} {l₁ l₂ : List V} (hz : z ∈ B)
    (h1 : IsPivotChain G w F L B x l₁ z) (h2 : IsPivotChain G w F L B z l₂ y)
    (hadd : rdist G w x z F + rdist G w z y F = rdist G w x y F) :
    IsPivotChain G w F L B x (l₁ ++ z :: l₂) y := by
  induction l₁ generalizing x with
  | nil =>
    exact ⟨hz, h1, h2, hadd⟩
  | cons a as ih =>
    obtain ⟨haB, hxa, has, hadd_xz⟩ := h1
    have hadd_ay : rdist G w a z F + rdist G w z y F = rdist G w a y F := by
      apply le_antisymm
      · have hle : rdist G w x a F + (rdist G w a z F + rdist G w z y F) = rdist G w x y F := by
          rw [← add_assoc, hadd_xz, hadd]
        have htri : rdist G w x y F ≤ rdist G w x a F + rdist G w a y F := by
          rw [rdist_eq_wdist, rdist_eq_wdist, rdist_eq_wdist]; exact wdist_triangle _ w x a y
        have hfin : rdist G w x a F ≠ ⊤ := by
          obtain ⟨p, hp, _⟩ := hxa
          rw [rdist_eq_wdist, ← isShortestPath_iff.mp (isReplacementPath_iff.mp hp)]
          exact ENNReal.coe_ne_top
        exact (ENNReal.add_le_add_iff_left hfin).mp (hle.trans_le htri)
      · rw [rdist_eq_wdist, rdist_eq_wdist, rdist_eq_wdist]; exact wdist_triangle _ w a z y
    have hadd_xy : rdist G w x a F + rdist G w a y F = rdist G w x y F := by
      rw [← hadd_ay, ← add_assoc, hadd_xz, hadd]
    exact ⟨haB, hxa, ih has hadd_ay, hadd_xy⟩

private noncomputable def pairDistRank (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (F : Finset (Sym2 V)) (x y : V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter fun ab ↦
    rdist G w ab.1 ab.2 F < rdist G w x y F).card

private theorem pairDistRank_lt_of_rdist_lt (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (F : Finset (Sym2 V)) {a b x y : V} (hlt : rdist G w a b F < rdist G w x y F) :
    pairDistRank G w F a b < pairDistRank G w F x y := by
  classical
  unfold pairDistRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
    simp
  · intro ab hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hab).2 hlt⟩

/-- Existence of a short-gap pivot chain between any connected pair `(x, y)` in `G - F`
(`main.tex:1148-1170`), proved by strong induction on `pairDistRank G w F x y`. -/
private theorem exists_pivot_chain {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {f L : ℕ} (hf : 1 ≤ f) (hL : 2 ≤ L)
    {F : Finset (Sym2 V)} (hF : F.card ≤ f) (x y : V) (hfin : rdist G w x y F < ⊤) :
    ∃ l : List V, IsPivotChain G w F L (largeDiamPivots G w f L hf hL) x l y := by
  classical
  suffices ∀ r : ℕ, ∀ a b : V, pairDistRank G w F a b = r → rdist G w a b F < ⊤ →
      ∃ l : List V, IsPivotChain G w F L (largeDiamPivots G w f L hf hL) a l b from
    this (pairDistRank G w F x y) x y rfl hfin
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro a b hr hfin_ab
    by_cases hshort : ∃ p : (deleteEdgeSet G F).Walk a b, IsReplacementPath G w F p ∧ p.length ≤ L
    · exact ⟨[], hshort⟩
    · push Not at hshort
      have hreach : (deleteEdgeSet G F).Reachable a b := by
        rw [rdist_eq_wdist] at hfin_ab
        exact (wdist_lt_top_iff_reachable _ w a b).mp hfin_ab
      obtain ⟨p, _, hp_short⟩ := exists_isShortestPath (hw.mono (deleteEdgeSet_le G F)) hreach
      have hp : IsReplacementPath G w F p := isReplacementPath_iff.mpr hp_short
      have hplen : L + 1 ≤ p.length := Nat.succ_le_of_lt (hshort p hp)
      set u := p.getVert 1
      set v := p.getVert (p.length - 1)
      have h1_le : 1 ≤ p.length - 1 := by omega
      have hv_le : p.length - 1 ≤ p.length := by omega
      have hsub_uv : IsReplacementPath G w F (subwalk p 1 (p.length - 1) h1_le hv_le) :=
        isReplacementPath_iff.mpr (isShortestPath_subwalk hp_short h1_le hv_le)
      have hpref_len : (walkTake p 1 (by omega)).length = 1 := length_walkTake p 1 (by omega)
      have hsuff_len : (walkDrop p (p.length - 1) hv_le).length = 1 := by
        rw [length_walkDrop]; omega
      have hpref_pos : 0 < walkWeight w (walkTake p 1 (by omega)) :=
        walkWeight_pos_of_length_pos (hw.mono (deleteEdgeSet_le G F)) (by omega)
      have hsuff_pos : 0 < walkWeight w (walkDrop p (p.length - 1) hv_le) :=
        walkWeight_pos_of_length_pos (hw.mono (deleteEdgeSet_le G F)) (by omega)
      have hsplit_w : walkWeight w (walkTake p 1 (by omega)) +
          walkWeight w (subwalk p 1 (p.length - 1) h1_le hv_le) +
          walkWeight w (walkDrop p (p.length - 1) hv_le) = walkWeight w p := by
        rw [walkWeight_walkTake_add_subwalk w p h1_le hv_le, ← walkWeight_append,
          walkTake_append_walkDrop]
      have huv_fin : rdist G w u v F < ⊤ := by
        rw [rdist_eq_wdist, ← isShortestPath_iff.mp (isReplacementPath_iff.mp hsub_uv)]
        exact ENNReal.coe_lt_top
      have huv_long : ∀ q : (deleteEdgeSet G F).Walk u v, IsReplacementPath G w F q →
          L ≤ 2 * q.length := by
        intro q hq
        by_contra hlt_half
        push Not at hlt_half
        let qfull : (deleteEdgeSet G F).Walk a b :=
          ((walkTake p 1 (by omega)).append q).append (walkDrop p (p.length - 1) hv_le)
        have hq_w : walkWeight w q = walkWeight w (subwalk p 1 (p.length - 1) h1_le hv_le) :=
          ENNReal.coe_inj.mp ((isShortestPath_iff.mp (isReplacementPath_iff.mp hq)).trans
            (isShortestPath_iff.mp (isReplacementPath_iff.mp hsub_uv)).symm)
        have hqfull_rep : IsReplacementPath G w F qfull := by
          rw [isReplacementPath_iff, isShortestPath_iff]
          have hw_eq : walkWeight w qfull = walkWeight w p := by
            simp only [qfull, walkWeight_append, hq_w, hsplit_w]
          rw [hw_eq]
          exact isShortestPath_iff.mp hp_short
        have hqfull_len : qfull.length ≤ L := by
          have hl : qfull.length = 1 + q.length + 1 := by
            simp only [qfull, SimpleGraph.Walk.length_append, hpref_len, hsuff_len]
          omega
        exact (not_le_of_gt (hshort qfull hqfull_rep)) hqfull_len
      let _ : Fintype (DetRPCIdx (edgeCard G) L f) := Fintype.ofFinite _
      have hrpc := detRPC_isRPC G w hf hL
      obtain ⟨q, hq_rep, z, hz_B, hz_sup⟩ := detPivotSet_hits hw hrpc hF huv_fin huv_long
      let q₁ := q.takeUntil z hz_sup
      let q₂ := q.dropUntil z hz_sup
      have hq_cat : q₁.append q₂ = q := SimpleGraph.Walk.take_spec q hz_sup
      have hq_w : walkWeight w q = walkWeight w (subwalk p 1 (p.length - 1) h1_le hv_le) :=
        ENNReal.coe_inj.mp ((isShortestPath_iff.mp (isReplacementPath_iff.mp hq_rep)).trans
          (isShortestPath_iff.mp (isReplacementPath_iff.mp hsub_uv)).symm)
      let paz : (deleteEdgeSet G F).Walk a z := (walkTake p 1 (by omega)).append q₁
      let pzb : (deleteEdgeSet G F).Walk z b := q₂.append (walkDrop p (p.length - 1) hv_le)
      have hpab_short : IsShortestPath (deleteEdgeSet G F) w (paz.append pzb) := by
        rw [isShortestPath_iff]
        have hw_eq : walkWeight w (paz.append pzb) = walkWeight w p := by
          simp only [paz, pzb, walkWeight_append]
          have hq12 : walkWeight w q₁ + walkWeight w q₂ = walkWeight w q := by
            rw [← walkWeight_append, hq_cat]
          calc walkWeight w (walkTake p 1 (by omega)) + walkWeight w q₁ +
                  (walkWeight w q₂ + walkWeight w (walkDrop p (p.length - 1) hv_le))
              = walkWeight w (walkTake p 1 (by omega)) + (walkWeight w q₁ + walkWeight w q₂) +
                  walkWeight w (walkDrop p (p.length - 1) hv_le) := by ac_rfl
            _ = walkWeight w p := by rw [hq12, hq_w, hsplit_w]
        rw [hw_eq]
        exact isShortestPath_iff.mp hp_short
      have ⟨hpaz_short, hpzb_short⟩ := isShortestPath_of_append hpab_short
      have hadd_azb : rdist G w a z F + rdist G w z b F = rdist G w a b F := by
        rw [rdist_eq_wdist, rdist_eq_wdist, rdist_eq_wdist,
          ← isShortestPath_iff.mp hpaz_short, ← isShortestPath_iff.mp hpzb_short,
          ← isShortestPath_iff.mp hpab_short, ← ENNReal.coe_add, ← walkWeight_append]
      have haz_pos : (0 : ℝ≥0∞) < rdist G w a z F := by
        rw [rdist_eq_wdist, ← isShortestPath_iff.mp hpaz_short]
        exact ENNReal.coe_pos.mpr (lt_of_lt_of_le hpref_pos (by simp [paz, walkWeight_append]))
      have hzb_pos : (0 : ℝ≥0∞) < rdist G w z b F := by
        rw [rdist_eq_wdist, ← isShortestPath_iff.mp hpzb_short]
        exact ENNReal.coe_pos.mpr (lt_of_lt_of_le hsuff_pos (by simp [pzb, walkWeight_append]))
      have haz_lt : rdist G w a z F < rdist G w a b F := by
        rw [← hadd_azb]
        have hfin_az : rdist G w a z F ≠ ⊤ := by
          rw [rdist_eq_wdist, ← isShortestPath_iff.mp hpaz_short]; exact ENNReal.coe_ne_top
        exact ENNReal.lt_add_right hfin_az (ne_of_gt hzb_pos)
      have hzb_lt : rdist G w z b F < rdist G w a b F := by
        rw [← hadd_azb, add_comm]
        have hfin_zb : rdist G w z b F ≠ ⊤ := by
          rw [rdist_eq_wdist, ← isShortestPath_iff.mp hpzb_short]; exact ENNReal.coe_ne_top
        exact ENNReal.lt_add_right hfin_zb (ne_of_gt haz_pos)
      obtain ⟨l₁, hl₁⟩ := ih (pairDistRank G w F a z)
        (hr ▸ pairDistRank_lt_of_rdist_lt G w F haz_lt) a z rfl (lt_trans haz_lt hfin_ab)
      obtain ⟨l₂, hl₂⟩ := ih (pairDistRank G w F z b)
        (hr ▸ pairDistRank_lt_of_rdist_lt G w F hzb_lt) z b rfl (lt_trans hzb_lt hfin_ab)
      exact ⟨l₁ ++ z :: l₂, isPivotChain_append hz_B hl₁ hl₂ hadd_azb⟩

/-- **Lemma 4** (`lem:spanner_for_pivots`, `main.tex:903-909`, proof `main.tex:1144-1195`):
For any positively weighted graph `(G, w)`, `1 ≤ k`, `1 ≤ f`, `2 ≤ L`, vertices `s, t ∈ V`,
and failure set `F` with `|F| ≤ f`:
1. `d(s, t, F) ≤ d_{H^F}(s, t)`, and
2. if every `s`-`t`-replacement path in `G - F` has more than `L` edges, then
   `d_{H^F}(s, t) ≤ (2k - 1) · d(s, t, F)`. -/
theorem lemma_spanner_for_pivots {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f L : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hL : 2 ≤ L)
    (s t : V) (F : Finset (Sym2 V)) (hF : F.card ≤ f) :
    let sAux : AuxVert (largeDiamPivots G w f L hf hL) s t := ⟨s, Or.inr (Or.inl rfl)⟩
    let tAux : AuxVert (largeDiamPivots G w f L hf hL) s t := ⟨t, Or.inr (Or.inr rfl)⟩
    rdist G w s t F ≤
      wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF) sAux tAux ∧
    ((∀ p : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F p → L < p.length) →
      wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF) sAux tAux ≤
        ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w s t F) := by
  dsimp only
  set B := largeDiamPivots G w f L hf hL
  set sAux : AuxVert B s t := ⟨s, Or.inr (Or.inl rfl)⟩
  set tAux : AuxVert B s t := ⟨t, Or.inr (Or.inr rfl)⟩
  have hsound := detRPC_queryIndices_sound G w hf hL F hF
  constructor
  · by_cases hfin_aux :
        wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
          sAux tAux < ⊤
    · have hreach := (wdist_lt_top_iff_reachable _ _ sAux tAux).mp hfin_aux
      obtain ⟨p, _, hp⟩ := exists_isShortestPath
        (auxWeight_isPosWeight hw hk hf hL s t F hF) hreach
      exact (rdist_le_walkWeight_auxGraph hw hk hf hL hF p).trans_eq (isShortestPath_iff.mp hp)
    · rw [not_lt, top_le_iff] at hfin_aux
      rw [hfin_aux]; exact le_top
  · intro hlong
    by_cases htop : rdist G w s t F = ⊤
    · rw [htop]
      have hne : ((2 * k - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * k - 1 ≠ 0)
      rw [ENNReal.mul_top hne]; exact le_top
    · have hfin : rdist G w s t F < ⊤ := lt_top_iff_ne_top.mpr htop
      obtain ⟨l, hl⟩ := exists_pivot_chain hw hf hL hF s t hfin
      cases l with
      | nil =>
        obtain ⟨p, hp, hlen⟩ := hl
        exact absurd hlen (not_le_of_gt (hlong p hp))
      | cons x₁ xs =>
        obtain ⟨hx₁B, h_sx1, h_tail, hadd_s⟩ := hl
        have hsx1 : wdist (auxGraph G w k f L hf hL s t F hF)
            (auxWeight G w k f L hf hL s t F hF) sAux ⟨x₁, Or.inl hx₁B⟩ ≤
            ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w s x₁ F := by
          obtain ⟨j, hj_dist⟩ := hsound.2 s x₁ h_sx1
          rw [← hj_dist]
          exact wdist_auxGraph_s_pivot_le hw hk hf hL hF j ⟨x₁, hx₁B⟩
        have htail_bound : ∀ (ys : List V) (x : V) (hx : x ∈ B),
            IsPivotChain G w F L B x ys t →
            wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
              ⟨x, Or.inl hx⟩ tAux ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w x t F := by
          intro ys
          induction ys with
          | nil =>
            intro x hx hxt
            obtain ⟨j, hj_dist⟩ := hsound.2 x t hxt
            rw [← hj_dist]
            exact wdist_auxGraph_pivot_t_le hw hk hf hL hF j ⟨x, hx⟩
          | cons y ys' ih =>
            intro x hx ⟨hyB, hxy, hrest, hadd_xy⟩
            obtain ⟨j, hj_dist⟩ := hsound.2 x y hxy
            have hstep :=
              wdist_auxGraph_pivot_le hw hk hf hL (s := s) (t := t) hF j ⟨x, hx⟩ ⟨y, hyB⟩
            rw [hj_dist] at hstep
            have hih := ih y hyB hrest
            calc wdist (auxGraph G w k f L hf hL s t F hF)
                    (auxWeight G w k f L hf hL s t F hF) ⟨x, Or.inl hx⟩ tAux
                ≤ wdist (auxGraph G w k f L hf hL s t F hF)
                    (auxWeight G w k f L hf hL s t F hF) ⟨x, Or.inl hx⟩ ⟨y, Or.inl hyB⟩ +
                  wdist (auxGraph G w k f L hf hL s t F hF)
                    (auxWeight G w k f L hf hL s t F hF) ⟨y, Or.inl hyB⟩ tAux :=
                  wdist_triangle _ _ _ _ _
              _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w x y F +
                    ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w y t F := add_le_add hstep hih
              _ = ((2 * k - 1 : ℕ) : ℝ≥0∞) * (rdist G w x y F + rdist G w y t F) :=
                  (mul_add _ _ _).symm
              _ = ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w x t F := by rw [hadd_xy]
        have htail := htail_bound xs x₁ hx₁B h_tail
        calc wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
                sAux tAux
            ≤ wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
                sAux ⟨x₁, Or.inl hx₁B⟩ +
              wdist (auxGraph G w k f L hf hL s t F hF) (auxWeight G w k f L hf hL s t F hF)
                ⟨x₁, Or.inl hx₁B⟩ tAux := wdist_triangle _ _ _ _ _
          _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w s x₁ F +
                ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w x₁ t F := add_le_add hsx1 htail
          _ = ((2 * k - 1 : ℕ) : ℝ≥0∞) * (rdist G w s x₁ F + rdist G w x₁ t F) :=
              (mul_add _ _ _).symm
          _ = ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w s t F := by rw [hadd_s]

end PivotSpannerCore

end Papers.arxiv_2304_14184
