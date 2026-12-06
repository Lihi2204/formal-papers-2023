module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.PerfMatchZWValid

/-!
# Appendix C (Part 1d): Full Vertex Incidence Lists of `zwCoreGraph`

This module completes the `incEdgeIdxs (zwCoreEdges Cs) u` permutation characterizations for all
remaining vertex families: negation vertices (`incZWEdges_neg`), `Z_3`-gadget vertices
(`incZWEdges_z3`), `diag(1, 2)` chain vertices (`incZWEdges_diag`), `Z_1`-merge vertices
(`incZWEdges_merge`), and the closing vertices `vpre` / `vpre + 1` (`incZWEdges_vpre`,
`incZWEdges_vpre_succ`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL

/-! ### 1. Band-Bounds and Port Helpers for `zwEdgeEval` -/

private lemma zwTwoLeFlatLits_of_nonFirst {Cs : CNF ℕ}
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    2 ≤ (zwFlatLits Cs).length := by
  set lits := zwFlatLits Cs
  have he_nf : (zwNonFirstOccs lits)[k.1]'k.2 ∈ zwNonFirstOccs lits := List.getElem_mem k.2
  have he_lt : (zwNonFirstOccs lits)[k.1]'k.2 < lits.length :=
    (mem_zwNonFirstOccs.mp he_nf).1
  have he0 := mem_zwPrevOccs.mp (zwPredOcc_spec he_nf).1
  omega

private lemma zwZ1Ports_getElem_mem {Cs : CNF ℕ} {p : ℕ}
    (hp : p < (zwFlatLits Cs).length) :
    (zwZ1Ports Cs)[p]'(by rw [zwZ1Ports_length]; exact hp) ∈ zwZ1Ports Cs :=
  List.getElem_mem (by rw [zwZ1Ports_length]; exact hp)

lemma zwEdgeEval_e1_bounds {Cs : CNF ℕ} (e : Fin (zwFlatLits Cs).length) :
    (zwEdgeEval Cs (.e1 e)).1 < zwBaseNeg Cs ∧
      zwBaseNeg Cs ≤ (zwEdgeEval Cs (.e1 e)).2 ∧ (zwEdgeEval Cs (.e1 e)).2 < zwBaseMerge Cs := by
  have hm := zwBase_mono Cs; rw [zwEdgeEval_e1]
  refine ⟨zwClauseOf_lt Cs e.2, ?_, ?_⟩ <;> split_ifs with hpol
  · rcases zwVarPort_cases Cs e.2 with ⟨_, _, hb, ht⟩ | ⟨_, _, _, _, _, hb, ht⟩ |
        ⟨_, _, hb, ht⟩ <;> omega
  · omega
  · rcases zwVarPort_cases Cs e.2 with ⟨_, _, hb, ht⟩ | ⟨_, _, _, _, _, hb, ht⟩ |
        ⟨_, _, hb, ht⟩ <;> omega
  · have hidx := zwFilterIdx_lt_raw (mem_zwNegOccs.mpr ⟨e.2, Bool.eq_false_iff.mpr hpol⟩)
    rw [zwBaseZ3_def] at hm; omega

lemma zwEdgeEval_e2_bounds {Cs : CNF ℕ}
    (idx : Fin (zwNegOccs (zwFlatLits Cs)).length) :
    zwBaseNeg Cs ≤ (zwEdgeEval Cs (.e2 idx)).1 ∧ (zwEdgeEval Cs (.e2 idx)).1 < zwBaseZ3 Cs ∧
      zwBaseZ3 Cs ≤ (zwEdgeEval Cs (.e2 idx)).2 ∧ (zwEdgeEval Cs (.e2 idx)).2 < zwBaseMerge Cs := by
  have hm := zwBase_mono Cs
  have he_lt := (mem_zwNegOccs.mp
    (List.getD_eq_getElem _ 0 idx.2 ▸ List.getElem_mem idx.2)).1
  rw [zwEdgeEval_e2, zwBaseZ3_def]
  refine ⟨by omega, by have := idx.2; omega, ?_, ?_⟩ <;>
    · rcases zwVarPort_cases Cs he_lt with ⟨_, _, hb, ht⟩ | ⟨_, _, _, _, _, hb, ht⟩ |
          ⟨_, _, hb, ht⟩ <;> · rw [zwBaseZ3_def] at *; omega

lemma zwEdgeEval_e3_bounds {Cs : CNF ℕ}
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 8) :
    zwBaseZ3 Cs ≤ (zwEdgeEval Cs (.e3 k r)).1 ∧ (zwEdgeEval Cs (.e3 k r)).1 < zwBaseDiag Cs ∧
      zwBaseZ3 Cs ≤ (zwEdgeEval Cs (.e3 k r)).2 ∧ (zwEdgeEval Cs (.e3 k r)).2 < zwBaseDiag Cs := by
  have h1 := zwZ3V_lt_zwBaseDiag Cs k.2 (by omega : 7 < 8); rw [zwZ3V_def] at h1
  rcases r with ⟨r, hr⟩; interval_cases r <;> simp only [zwEdgeEval_e3, zwZ3V_def] <;> omega

lemma zwEdgeEval_e4_bounds {Cs : CNF ℕ}
    (d : Fin (zwNumZ2 (zwFlatLits Cs))) (s : Fin ((zwFlatLits Cs).length + 1)) (r : Fin 6) :
    zwBaseDiag Cs ≤ (zwEdgeEval Cs (.e4 d s r)).1 ∧
      (zwEdgeEval Cs (.e4 d s r)).1 < zwBaseMerge Cs ∧
      zwBaseDiag Cs ≤ (zwEdgeEval Cs (.e4 d s r)).2 ∧
      (zwEdgeEval Cs (.e4 d s r)).2 < zwBaseMerge Cs := by
  have hlt := zwDiagV_lt_zwBaseMerge Cs d.2 (Nat.lt_succ_iff.mp s.2) (by omega : 5 < 6)
  rw [zwDiagV_def] at hlt
  rcases r with ⟨r, hr⟩; interval_cases r <;> simp only [zwEdgeEval_e4, zwDiagV_def] <;> omega

lemma zwEdgeEval_e5_bounds {Cs : CNF ℕ}
    (d : Fin (zwNumZ2 (zwFlatLits Cs))) (s : Fin (zwFlatLits Cs).length) :
    zwBaseDiag Cs ≤ (zwEdgeEval Cs (.e5 d s)).1 ∧
      (zwEdgeEval Cs (.e5 d s)).1 < zwBaseMerge Cs ∧
      zwBaseDiag Cs ≤ (zwEdgeEval Cs (.e5 d s)).2 ∧
      (zwEdgeEval Cs (.e5 d s)).2 < zwBaseMerge Cs := by
  have hlt := zwDiagV_lt_zwBaseMerge Cs d.2 s.2 (by omega : 5 < 6)
  rw [zwDiagV_def] at hlt
  rw [zwEdgeEval_e5, zwDiagV_def, zwDiagV_def]; omega

lemma zwEdgeEval_e6_bounds {Cs : CNF ℕ}
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 4) :
    zwBaseZ3 Cs ≤ (zwEdgeEval Cs (.e6 k r)).1 ∧ (zwEdgeEval Cs (.e6 k r)).1 < zwBaseDiag Cs ∧
      zwBaseDiag Cs ≤ (zwEdgeEval Cs (.e6 k r)).2 ∧
      (zwEdgeEval Cs (.e6 k r)).2 < zwBaseMerge Cs := by
  have hn : (zwOneOccs (zwFlatLits Cs)).length + 2 * k.1 + 1 < zwNumZ2 (zwFlatLits Cs) := by
    rw [zwNumZ2_def]; have := k.2; omega
  have hz := zwZ3V_lt_zwBaseDiag Cs k.2 (by omega : 7 < 8)
  have hd0 := zwDiagV_lt_zwBaseMerge Cs
    (by omega : (zwOneOccs (zwFlatLits Cs)).length + 2 * k.1 < zwNumZ2 (zwFlatLits Cs))
    le_rfl (by omega : 1 < 6)
  have hd1 := zwDiagV_lt_zwBaseMerge Cs hn le_rfl (by omega : 1 < 6)
  simp only [zwZ3V_def, zwDiagV_def] at hz hd0 hd1
  rcases r with ⟨r, hr⟩; interval_cases r <;>
    simp only [zwEdgeEval_e6, zwZ3V_def, zwDiagV_def] <;> omega

lemma zwEdgeEval_e7_bounds {Cs : CNF ℕ}
    (f : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length) (r : Fin 2) :
    zwBaseZ3 Cs ≤ (zwEdgeEval Cs (.e7 f r)).1 ∧ (zwEdgeEval Cs (.e7 f r)).1 < zwBaseDiag Cs ∧
      zwBaseDiag Cs ≤ (zwEdgeEval Cs (.e7 f r)).2 ∧
      (zwEdgeEval Cs (.e7 f r)).2 < zwBaseMerge Cs := by
  let lits := zwFlatLits Cs
  have he_mem : (zwTwoPlusOccs lits).getD f.1 0 ∈ zwTwoPlusOccs lits :=
    List.getD_eq_getElem _ 0 f.2 ▸ List.getElem_mem f.2
  obtain ⟨he_lt, h2p⟩ := mem_zwTwoPlusOccs.mp he_mem
  have he_nf : (zwTwoPlusOccs lits).getD f.1 0 ∈ zwNonFirstOccs lits := by
    refine mem_zwNonFirstOccs.mpr ⟨he_lt, ?_⟩
    cases h : (zwPrevOccs lits _).isEmpty
    · rfl
    · rw [List.isEmpty_iff.mp h] at h2p; simp at h2p
  have hprev_nf := (zwPredOcc_spec he_nf).2.2.2.1 he_mem
  have hdF : (zwOneOccs (zwFlatLits Cs)).length +
      2 * (zwNonFirstOccs (zwFlatLits Cs)).length + f.1 < zwNumZ2 (zwFlatLits Cs) := by
    rw [zwNumZ2_def]; have := f.2; omega
  have hz1 := zwZ3V_lt_zwBaseDiag Cs (zwFilterIdx_lt_raw he_nf) (by omega : 7 < 8)
  have hz0 := zwZ3V_lt_zwBaseDiag Cs (zwFilterIdx_lt_raw hprev_nf) (by omega : 7 < 8)
  have hd := zwDiagV_lt_zwBaseMerge Cs hdF le_rfl (by omega : 1 < 6)
  simp only [zwZ3V_def, zwDiagV_def] at hz1 hz0 hd ⊢
  dsimp only [lits] at hz1 hz0 hd ⊢
  rcases r with ⟨r, hr⟩; interval_cases r <;>
    simp only [zwEdgeEval_e7, zwZ3V_def, zwDiagV_def] <;> omega

lemma zwEdgeEval_e8_bounds {Cs : CNF ℕ}
    (j : Fin ((zwFlatLits Cs).length - 1)) (r : Fin 4) :
    zwBaseMerge Cs ≤ (zwEdgeEval Cs (.e8 j r)).1 ∧ (zwEdgeEval Cs (.e8 j r)).1 < zwVpre Cs ∧
      zwBaseMerge Cs ≤ (zwEdgeEval Cs (.e8 j r)).2 ∧ (zwEdgeEval Cs (.e8 j r)).2 < zwVpre Cs := by
  have hlt := zwMergeV_lt_zwVpre Cs j.2 (by omega : 3 < 4); rw [zwMergeV_def] at hlt
  rcases r with ⟨r, hr⟩; interval_cases r <;> simp only [zwEdgeEval_e8, zwMergeV_def] <;> omega

lemma zwEdgeEval_e9_bounds {Cs : CNF ℕ}
    (j : Fin ((zwFlatLits Cs).length - 1)) (r : Fin 2) :
    zwBaseZ3 Cs ≤ (zwEdgeEval Cs (.e9 j r)).1 ∧ (zwEdgeEval Cs (.e9 j r)).1 < zwVpre Cs ∧
      zwBaseMerge Cs ≤ (zwEdgeEval Cs (.e9 j r)).2 ∧ (zwEdgeEval Cs (.e9 j r)).2 < zwVpre Cs := by
  have hm := zwBase_mono Cs
  have hL : 0 < (zwFlatLits Cs).length := by have := j.2; omega
  have hlt := zwMergeV_lt_zwVpre Cs j.2 (by omega : 3 < 4)
  rcases r with ⟨r, hr⟩; interval_cases r <;> simp only [zwEdgeEval_e9]
  · by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte]
      have hlen : 0 < (zwZ1Ports Cs).length := by rw [zwZ1Ports_length]; exact hL
      have hb := zwZ1Ports_bounds Cs (List.getD_eq_getElem _ 0 hlen ▸ List.getElem_mem hlen)
      simp only [zwMergeV_def] at hlt ⊢; omega
    · simp only [hj0, ↓reduceIte]
      have h1 := zwMergeV_lt_zwVpre Cs (by omega : j.1 - 1 < (zwFlatLits Cs).length - 1)
        (by omega : 3 < 4)
      simp only [zwMergeV_def] at h1 hlt ⊢; omega
  · have hlen : j.1 + 1 < (zwZ1Ports Cs).length := by rw [zwZ1Ports_length]; have := j.2; omega
    have hb := zwZ1Ports_bounds Cs (List.getD_eq_getElem _ 0 hlen ▸ List.getElem_mem hlen)
    simp only [zwMergeV_def] at hlt ⊢; omega

lemma zwEdgeEval_e10_bounds {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    (r : Fin (if zwVpre Cs % 2 == 0 then 2 else 1)) :
    zwBaseZ3 Cs ≤ (zwEdgeEval Cs (.e10 r)).1 ∧
      (1 < (zwFlatLits Cs).length → r.1 = 0 →
        zwBaseMerge Cs ≤ (zwEdgeEval Cs (.e10 r)).1) ∧
      zwVpre Cs ≤ (zwEdgeEval Cs (.e10 r)).2 := by
  have hm := zwBase_mono Cs
  have hr2 : r.1 = 0 ∨ r.1 = 1 := by have := r.2; split_ifs at this <;> omega
  rcases hr2 with hr0 | hr1
  · have h0 : 0 < if zwVpre Cs % 2 == 0 then 2 else 1 := by split_ifs <;> omega
    have hr : r = ⟨0, h0⟩ := Fin.ext hr0
    rw [hr, zwEdgeEval_e10]
    have hfin : zwBaseZ3 Cs ≤ zwFinalZVert Cs := by
      rw [zwFinalZVert_def]; split_ifs
      · exact (zwZ1Ports_bounds Cs (List.getD_eq_getElem _ 0
          (by rw [zwZ1Ports_length]; exact hL) ▸ List.getElem_mem _)).1
      · rw [zwMergeV_def]; omega
    refine ⟨hfin, fun h1 _ ↦ ?_, le_rfl⟩
    rw [zwFinalZVert_def]
    simp only [show ¬((zwFlatLits Cs).length ≤ 1) by omega, ↓reduceIte]
    rw [zwMergeV_def]; omega
  · have h1 : 1 < if zwVpre Cs % 2 == 0 then 2 else 1 := by
      have := r.2; split_ifs at this with hm <;> [simp [hm]; omega]
    have hr : r = ⟨1, h1⟩ := Fin.ext hr1
    rw [hr]; simp only [zwEdgeEval_e10]
    refine ⟨by omega, fun _ h0 ↦ by simp at h0, by omega⟩

lemma zwE10_eq_zero {Cs : CNF ℕ} {r : Fin (if zwVpre Cs % 2 == 0 then 2 else 1)}
    (hr : r.1 = 0) : r = ⟨0, by split_ifs <;> omega⟩ := Fin.ext hr

lemma zwE10_eq_one {Cs : CNF ℕ} {r : Fin (if zwVpre Cs % 2 == 0 then 2 else 1)}
    (hr : r.1 = 1) :
    r = ⟨1, by have := r.2; split_ifs at this with hm <;> [simp [hm]; omega]⟩ :=
  Fin.ext hr

/-- Wire entering `zwVarPort Cs e` (directly `.e1 e` if positive, `.e2 idx` if negated). -/
@[expose]
def zwPosOrNegEdge (Cs : CNF ℕ) (e : Fin (zwFlatLits Cs).length) : ZWEdgeIdx Cs :=
  let lits := zwFlatLits Cs
  if h : (lits.getD e.1 (0, false)).2 then .e1 e
  else
    have he_neg : e.1 ∈ zwNegOccs lits :=
      mem_zwNegOccs.mpr ⟨e.2, Bool.eq_false_iff.mpr h⟩
    .e2 ⟨zwFilterIdx (zwNegOccs lits) e.1, zwFilterIdx_lt_raw he_neg⟩

lemma zwPosOrNegEdge_def (Cs : CNF ℕ) (e : Fin (zwFlatLits Cs).length) :
    zwPosOrNegEdge Cs e =
      let lits := zwFlatLits Cs
      if h : (lits.getD e.1 (0, false)).2 then .e1 e
      else
        have he_neg : e.1 ∈ zwNegOccs lits :=
          mem_zwNegOccs.mpr ⟨e.2, Bool.eq_false_iff.mpr h⟩
        .e2 ⟨zwFilterIdx (zwNegOccs lits) e.1, zwFilterIdx_lt_raw he_neg⟩ := rfl

lemma zwPosOrNegEdge_snd (Cs : CNF ℕ) (e : Fin (zwFlatLits Cs).length) :
    (zwEdgeEval Cs (zwPosOrNegEdge Cs e)).2 = zwVarPort Cs e.1 := by
  dsimp only [zwPosOrNegEdge]
  by_cases h : ((zwFlatLits Cs).getD e.1 (0, false)).2 = true
  · simp only [eq_true h, ↓reduceDIte, zwEdgeEval_e1, ↓reduceIte]
  · have he_neg : e.1 ∈ zwNegOccs (zwFlatLits Cs) :=
      mem_zwNegOccs.mpr ⟨e.2, Bool.eq_false_iff.mpr h⟩
    have hget : (zwNegOccs (zwFlatLits Cs))[zwFilterIdx (zwNegOccs (zwFlatLits Cs)) e.1]'(
        zwFilterIdx_lt_raw he_neg) = e.1 :=
      (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) he_neg).2
    simp only [eq_false h, ↓reduceDIte, zwEdgeEval_e2]
    rw [List.getD_eq_getElem _ 0 (zwFilterIdx_lt_raw he_neg), hget]

/-- Edge attaching `zwZ1Ports[p]` into `eMergeConn` (`L > 1`) or `eClose` (`L = 1`). -/
@[expose]
def zwZ1PortEdge (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (p : Fin (zwFlatLits Cs).length) : ZWEdgeIdx Cs :=
  if hL1 : (zwFlatLits Cs).length = 1 then
    .e10 ⟨0, by split_ifs <;> omega⟩
  else if hp0 : p.1 = 0 then
    .e9 ⟨0, by omega⟩ ⟨0, by omega⟩
  else
    .e9 ⟨p.1 - 1, by have := p.2; omega⟩ ⟨1, by omega⟩

lemma zwZ1PortEdge_def (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (p : Fin (zwFlatLits Cs).length) :
    zwZ1PortEdge Cs hL p =
      if hL1 : (zwFlatLits Cs).length = 1 then
        .e10 ⟨0, by split_ifs <;> omega⟩
      else if hp0 : p.1 = 0 then
        .e9 ⟨0, by omega⟩ ⟨0, by omega⟩
      else
        .e9 ⟨p.1 - 1, by have := p.2; omega⟩ ⟨1, by omega⟩ := rfl

lemma zwZ1PortEdge_fst (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (p : Fin (zwFlatLits Cs).length) :
    (zwEdgeEval Cs (zwZ1PortEdge Cs hL p)).1 =
      (zwZ1Ports Cs)[p.1]'(by rw [zwZ1Ports_length]; exact p.2) := by
  dsimp only [zwZ1PortEdge]
  by_cases hL1 : (zwFlatLits Cs).length = 1
  · simp only [hL1, ↓reduceDIte, zwEdgeEval_e10, zwFinalZVert_def, le_refl 1, ↓reduceIte]
    have hp0 : p.1 = 0 := by omega
    rw [List.getD_eq_getElem _ _ (by rw [zwZ1Ports_length]; exact hL)]
    congr 1; exact hp0.symm
  · simp only [hL1, ↓reduceDIte]
    by_cases hp0 : p.1 = 0
    · simp only [hp0, ↓reduceDIte, zwEdgeEval_e9, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by rw [zwZ1Ports_length]; exact hL)]
    · simp only [hp0, ↓reduceDIte, zwEdgeEval_e9]
      have hsub : p.1 - 1 + 1 = p.1 := by omega
      rw [hsub, List.getD_eq_getElem _ _ (by rw [zwZ1Ports_length]; exact p.2)]

/-- Edge entering vertex `(k, 0)` of `Z_3`-gadget `k` (first occurrence or fusion `diag12` end). -/
@[expose]
def zwZ3In0Edge (Cs : CNF ℕ) (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) : ZWEdgeIdx Cs :=
  let lits := zwFlatLits Cs
  let nonFirst := zwNonFirstOccs lits
  let e := nonFirst[k.1]'k.2
  if h2p : e ∈ zwTwoPlusOccs lits then
    .e7 ⟨zwFilterIdx (zwTwoPlusOccs lits) e, zwFilterIdx_lt_raw h2p⟩ ⟨1, by omega⟩
  else
    have he_nf : e ∈ nonFirst := List.getElem_mem k.2
    let e₀ := (zwPrevOccs lits e).reverse.getD 0 0
    have he₀_lt : e₀ < lits.length :=
      (mem_zwPrevOccs.mp (zwPredOcc_spec he_nf).1).1.trans (mem_zwNonFirstOccs.mp he_nf).1
    zwPosOrNegEdge Cs ⟨e₀, he₀_lt⟩

lemma zwZ3In0Edge_def (Cs : CNF ℕ) (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    zwZ3In0Edge Cs k =
      let lits := zwFlatLits Cs
      let nonFirst := zwNonFirstOccs lits
      let e := nonFirst[k.1]'k.2
      if h2p : e ∈ zwTwoPlusOccs lits then
        .e7 ⟨zwFilterIdx (zwTwoPlusOccs lits) e, zwFilterIdx_lt_raw h2p⟩ ⟨1, by omega⟩
      else
        have he_nf : e ∈ nonFirst := List.getElem_mem k.2
        let e₀ := (zwPrevOccs lits e).reverse.getD 0 0
        have he₀_lt : e₀ < lits.length :=
          (mem_zwPrevOccs.mp (zwPredOcc_spec he_nf).1).1.trans (mem_zwNonFirstOccs.mp he_nf).1
        zwPosOrNegEdge Cs ⟨e₀, he₀_lt⟩ := rfl

/-- Edge leaving vertex `(k, 1)` of `Z_3`-gadget `k` (`Z_1` port or fusion `diag12` start). -/
@[expose]
def zwZ3Out1Edge (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) : ZWEdgeIdx Cs :=
  let lits := zwFlatLits Cs
  let nonFirst := zwNonFirstOccs lits
  let e := nonFirst[k.1]'k.2
  if hlm : e ∈ zwLastMultiOccs lits then
    have hidx_lm := zwFilterIdx_lt_raw hlm
    have hp_lt : (zwOneOccs lits).length + zwFilterIdx (zwLastMultiOccs lits) e < lits.length := by
      have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2
      omega
    zwZ1PortEdge Cs hL ⟨(zwOneOccs lits).length + zwFilterIdx (zwLastMultiOccs lits) e, hp_lt⟩
  else
    have he_nf : e ∈ nonFirst := List.getElem_mem k.2
    have hnext_ne : (zwNextOccs lits e).isEmpty = false := by
      by_contra h
      have hemp : (zwNextOccs lits e).isEmpty = true := by
        cases hne : (zwNextOccs lits e).isEmpty <;> simp_all
      obtain ⟨he_lt, hprev⟩ := mem_zwNonFirstOccs.mp he_nf
      exact hlm (mem_zwLastMultiOccs.mpr ⟨he_lt, hprev, hemp⟩)
    let e₁ := (zwNextOccs lits e).getD 0 0
    have he₁_2p : e₁ ∈ zwTwoPlusOccs lits :=
      (zwSuccOcc_spec (mem_zwNonFirstOccs.mp he_nf).1 hnext_ne).2.2.2.2
        (mem_zwNonFirstOccs.mp he_nf).2
    .e7 ⟨zwFilterIdx (zwTwoPlusOccs lits) e₁, zwFilterIdx_lt_raw he₁_2p⟩ ⟨0, by omega⟩

lemma zwZ3Out1Edge_def (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    zwZ3Out1Edge Cs hL k =
      let lits := zwFlatLits Cs
      let nonFirst := zwNonFirstOccs lits
      let e := nonFirst[k.1]'k.2
      if hlm : e ∈ zwLastMultiOccs lits then
        have hidx_lm := zwFilterIdx_lt_raw hlm
        have hp_lt : (zwOneOccs lits).length + zwFilterIdx (zwLastMultiOccs lits) e < lits.length :=
          by have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2; omega
        zwZ1PortEdge Cs hL ⟨(zwOneOccs lits).length + zwFilterIdx (zwLastMultiOccs lits) e, hp_lt⟩
      else
        have he_nf : e ∈ nonFirst := List.getElem_mem k.2
        have hnext_ne : (zwNextOccs lits e).isEmpty = false := by
          by_contra h
          have hemp : (zwNextOccs lits e).isEmpty = true := by
            cases hne : (zwNextOccs lits e).isEmpty <;> simp_all
          obtain ⟨he_lt, hprev⟩ := mem_zwNonFirstOccs.mp he_nf
          exact hlm (mem_zwLastMultiOccs.mpr ⟨he_lt, hprev, hemp⟩)
        let e₁ := (zwNextOccs lits e).getD 0 0
        have he₁_2p : e₁ ∈ zwTwoPlusOccs lits :=
          (zwSuccOcc_spec (mem_zwNonFirstOccs.mp he_nf).1 hnext_ne).2.2.2.2
            (mem_zwNonFirstOccs.mp he_nf).2
        .e7 ⟨zwFilterIdx (zwTwoPlusOccs lits) e₁, zwFilterIdx_lt_raw he₁_2p⟩ ⟨0, by omega⟩ := rfl

/-- Edge attached to `zwDiagV Cs d 0 0`. -/
@[expose]
def zwDiagStartEdge (Cs : CNF ℕ) (d : Fin (zwNumZ2 (zwFlatLits Cs))) : ZWEdgeIdx Cs :=
  let lits := zwFlatLits Cs
  let oneOccs := zwOneOccs lits
  let nonFirst := zwNonFirstOccs lits
  let nOne := oneOccs.length
  let c := nonFirst.length
  if hd1 : d.1 < nOne then
    zwPosOrNegEdge Cs ⟨oneOccs[d.1]'hd1, (mem_zwOneOccs.mp (List.getElem_mem hd1)).1⟩
  else if hd2 : d.1 < nOne + 2 * c then
    .e6 ⟨(d.1 - nOne) / 2, Nat.div_lt_of_lt_mul (by
        dsimp only [nOne, oneOccs, c, nonFirst, lits] at hd1 hd2 ⊢; omega)⟩
      ⟨if (d.1 - nOne) % 2 = 0 then 0 else 2, by split_ifs <;> omega⟩
  else
    have hdf : d.1 - (nOne + 2 * c) < (zwTwoPlusOccs lits).length := by
      have hnum := zwNumZ2_def (zwFlatLits Cs); have _ := d.2
      dsimp only [nOne, c, oneOccs, nonFirst, lits] at *; omega
    .e7 ⟨d.1 - (nOne + 2 * c), hdf⟩ ⟨0, by omega⟩

lemma zwDiagStartEdge_def (Cs : CNF ℕ) (d : Fin (zwNumZ2 (zwFlatLits Cs))) :
    zwDiagStartEdge Cs d =
      let lits := zwFlatLits Cs
      let oneOccs := zwOneOccs lits
      let nonFirst := zwNonFirstOccs lits
      let nOne := oneOccs.length
      let c := nonFirst.length
      if hd1 : d.1 < nOne then
        zwPosOrNegEdge Cs ⟨oneOccs[d.1]'hd1, (mem_zwOneOccs.mp (List.getElem_mem hd1)).1⟩
      else if hd2 : d.1 < nOne + 2 * c then
        .e6 ⟨(d.1 - nOne) / 2, Nat.div_lt_of_lt_mul (by
            dsimp only [nOne, oneOccs, c, nonFirst, lits] at hd1 hd2 ⊢; omega)⟩
          ⟨if (d.1 - nOne) % 2 = 0 then 0 else 2, by split_ifs <;> omega⟩
      else
        have hdf : d.1 - (nOne + 2 * c) < (zwTwoPlusOccs lits).length := by
          have hnum := zwNumZ2_def (zwFlatLits Cs); have _ := d.2
          dsimp only [nOne, c, oneOccs, nonFirst, lits] at *; omega
        .e7 ⟨d.1 - (nOne + 2 * c), hdf⟩ ⟨0, by omega⟩ := rfl

/-- Edge attached to `zwDiagV Cs d L 1`. -/
@[expose]
def zwDiagEndEdge (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (d : Fin (zwNumZ2 (zwFlatLits Cs))) : ZWEdgeIdx Cs :=
  let lits := zwFlatLits Cs
  let oneOccs := zwOneOccs lits
  let nonFirst := zwNonFirstOccs lits
  let nOne := oneOccs.length
  let c := nonFirst.length
  if hd1 : d.1 < nOne then
    have hp_lt : d.1 < lits.length := by
      have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2
      dsimp only [nOne, oneOccs] at hd1; omega
    zwZ1PortEdge Cs hL ⟨d.1, hp_lt⟩
  else if hd2 : d.1 < nOne + 2 * c then
    .e6 ⟨(d.1 - nOne) / 2, Nat.div_lt_of_lt_mul (by
        dsimp only [nOne, oneOccs, c, nonFirst, lits] at hd1 hd2 ⊢; omega)⟩
      ⟨if (d.1 - nOne) % 2 = 0 then 1 else 3, by split_ifs <;> omega⟩
  else
    have hdf : d.1 - (nOne + 2 * c) < (zwTwoPlusOccs lits).length := by
      have hnum := zwNumZ2_def (zwFlatLits Cs); have _ := d.2
      dsimp only [nOne, c, oneOccs, nonFirst, lits] at *; omega
    .e7 ⟨d.1 - (nOne + 2 * c), hdf⟩ ⟨1, by omega⟩

lemma zwDiagEndEdge_def (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (d : Fin (zwNumZ2 (zwFlatLits Cs))) :
    zwDiagEndEdge Cs hL d =
      let lits := zwFlatLits Cs
      let oneOccs := zwOneOccs lits
      let nonFirst := zwNonFirstOccs lits
      let nOne := oneOccs.length
      let c := nonFirst.length
      if hd1 : d.1 < nOne then
        have hp_lt : d.1 < lits.length := by
          have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2
          dsimp only [nOne, oneOccs] at hd1; omega
        zwZ1PortEdge Cs hL ⟨d.1, hp_lt⟩
      else if hd2 : d.1 < nOne + 2 * c then
        .e6 ⟨(d.1 - nOne) / 2, Nat.div_lt_of_lt_mul (by
            dsimp only [nOne, oneOccs, c, nonFirst, lits] at hd1 hd2 ⊢; omega)⟩
          ⟨if (d.1 - nOne) % 2 = 0 then 1 else 3, by split_ifs <;> omega⟩
      else
        have hdf : d.1 - (nOne + 2 * c) < (zwTwoPlusOccs lits).length := by
          have hnum := zwNumZ2_def (zwFlatLits Cs); have _ := d.2
          dsimp only [nOne, c, oneOccs, nonFirst, lits] at *; omega
        .e7 ⟨d.1 - (nOne + 2 * c), hdf⟩ ⟨1, by omega⟩ := rfl

/-- Edge attached to `zwMergeV Cs j 3`. -/
@[expose]
def zwMergeOutEdge (Cs : CNF ℕ) (j : Fin ((zwFlatLits Cs).length - 1)) : ZWEdgeIdx Cs :=
  if hj : j.1 + 1 < (zwFlatLits Cs).length - 1 then
    .e9 ⟨j.1 + 1, hj⟩ ⟨0, by omega⟩
  else
    .e10 ⟨0, by split_ifs <;> omega⟩

lemma zwMergeOutEdge_def (Cs : CNF ℕ) (j : Fin ((zwFlatLits Cs).length - 1)) :
    zwMergeOutEdge Cs j =
      if hj : j.1 + 1 < (zwFlatLits Cs).length - 1 then
        .e9 ⟨j.1 + 1, hj⟩ ⟨0, by omega⟩
      else
        .e10 ⟨0, by split_ifs <;> omega⟩ := rfl

lemma zwPosOrNegEdge_ne {Cs : CNF ℕ} {e : Fin (zwFlatLits Cs).length} {x : ZWEdgeIdx Cs}
    (h1 : ∀ e', x ≠ .e1 e') (h2 : ∀ idx, x ≠ .e2 idx) : x ≠ zwPosOrNegEdge Cs e := by
  dsimp only [zwPosOrNegEdge]; split_ifs <;> [exact h1 _; exact h2 _]

lemma zwZ1PortEdge_ne {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {p : Fin (zwFlatLits Cs).length} {x : ZWEdgeIdx Cs}
    (h9 : ∀ j r, x ≠ .e9 j r) (h10 : ∀ r, x ≠ .e10 r) : x ≠ zwZ1PortEdge Cs hL p := by
  dsimp only [zwZ1PortEdge]; split_ifs <;> first | exact h10 _ | exact h9 _ _

private lemma zwZ3In0Edge_ne {Cs : CNF ℕ} {k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length}
    {x : ZWEdgeIdx Cs} (h1 : ∀ e', x ≠ .e1 e') (h2 : ∀ idx, x ≠ .e2 idx)
    (h7 : ∀ f r, x ≠ .e7 f r) : x ≠ zwZ3In0Edge Cs k := by
  dsimp only [zwZ3In0Edge]; split_ifs <;> [exact h7 _ _; exact zwPosOrNegEdge_ne h1 h2]

private lemma zwZ3Out1Edge_ne {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length} {x : ZWEdgeIdx Cs}
    (h7 : ∀ f r, x ≠ .e7 f r) (h9 : ∀ j r, x ≠ .e9 j r) (h10 : ∀ r, x ≠ .e10 r) :
    x ≠ zwZ3Out1Edge Cs hL k := by
  dsimp only [zwZ3Out1Edge]; split_ifs <;> [exact zwZ1PortEdge_ne h9 h10; exact h7 _ _]

lemma zwDiagStartEdge_ne {Cs : CNF ℕ} {d : Fin (zwNumZ2 (zwFlatLits Cs))}
    {x : ZWEdgeIdx Cs} (h1 : ∀ e', x ≠ .e1 e') (h2 : ∀ idx, x ≠ .e2 idx)
    (h6 : ∀ k r, x ≠ .e6 k r) (h7 : ∀ f r, x ≠ .e7 f r) : x ≠ zwDiagStartEdge Cs d := by
  dsimp only [zwDiagStartEdge]; split_ifs <;>
    first | exact zwPosOrNegEdge_ne h1 h2 | exact h6 _ _ | exact h7 _ _

lemma zwDiagEndEdge_ne {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {d : Fin (zwNumZ2 (zwFlatLits Cs))} {x : ZWEdgeIdx Cs}
    (h6 : ∀ k r, x ≠ .e6 k r) (h7 : ∀ f r, x ≠ .e7 f r)
    (h9 : ∀ j r, x ≠ .e9 j r) (h10 : ∀ r, x ≠ .e10 r) : x ≠ zwDiagEndEdge Cs hL d := by
  dsimp only [zwDiagEndEdge]; split_ifs <;>
    first | exact zwZ1PortEdge_ne h9 h10 | exact h6 _ _ | exact h7 _ _

lemma zwPosOrNegEdge_eq_e1_iff {Cs : CNF ℕ} {e e' : Fin (zwFlatLits Cs).length} :
    zwPosOrNegEdge Cs e = .e1 e' ↔ ((zwFlatLits Cs).getD e.1 (0, false)).2 = true ∧ e = e' := by
  dsimp only [zwPosOrNegEdge]; split_ifs with h
  · simp only [ZWEdgeIdx.e1.injEq, h, true_and]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, false_and]

lemma zwPosOrNegEdge_eq_e2_iff {Cs : CNF ℕ} {e : Fin (zwFlatLits Cs).length}
    {idx : Fin (zwNegOccs (zwFlatLits Cs)).length} :
    zwPosOrNegEdge Cs e = .e2 idx ↔ ((zwFlatLits Cs).getD e.1 (0, false)).2 = false ∧
      e.1 = (zwNegOccs (zwFlatLits Cs))[idx.1]'idx.2 := by
  dsimp only [zwPosOrNegEdge]; split_ifs with h
  · simp only [h, Bool.true_eq_false, false_and]
  · have hmem : e.1 ∈ zwNegOccs (zwFlatLits Cs) := mem_zwNegOccs.mpr ⟨e.2, Bool.eq_false_iff.mpr h⟩
    simp only [Bool.eq_false_iff.mpr h, true_and, ZWEdgeIdx.e2.injEq, Fin.ext_iff]
    exact ⟨(zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) hmem idx).mp,
      (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) hmem idx).mpr⟩

lemma zwZ1PortEdge_eq_e9_iff {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {p : Fin (zwFlatLits Cs).length} {j : Fin ((zwFlatLits Cs).length - 1)} {r' : Fin 2} :
    zwZ1PortEdge Cs hL p = .e9 j r' ↔ (zwFlatLits Cs).length ≠ 1 ∧
      ((p.1 = 0 ∧ j.1 = 0 ∧ r'.1 = 0) ∨ (p.1 ≠ 0 ∧ j.1 + 1 = p.1 ∧ r'.1 = 1)) := by
  dsimp only [zwZ1PortEdge]; split_ifs with hL1 hp0
  · simp [hL1]
  · simp only [ZWEdgeIdx.e9.injEq, Fin.ext_iff, hL1, hp0, true_and, not_false_eq_true, ne_eq,
      not_true_eq_false, false_and, or_false]; tauto
  · simp only [ZWEdgeIdx.e9.injEq, Fin.ext_iff, hL1, hp0, ne_eq, not_false_eq_true, true_and,
      false_and, false_or]
    exact ⟨fun ⟨hj, hr⟩ ↦ ⟨by have := p.2; omega, hr.symm⟩, fun ⟨hj, hr⟩ ↦ ⟨by omega, hr.symm⟩⟩

lemma zwZ1PortEdge_eq_e10_iff {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {p : Fin (zwFlatLits Cs).length} {r' : Fin (if zwVpre Cs % 2 == 0 then 2 else 1)} :
    zwZ1PortEdge Cs hL p = .e10 r' ↔ (zwFlatLits Cs).length = 1 ∧ r'.1 = 0 := by
  dsimp only [zwZ1PortEdge]
  by_cases hL1 : (zwFlatLits Cs).length = 1
  · conv_lhs => simp only [hL1, ↓reduceDIte]
    simp only [ZWEdgeIdx.e10.injEq, Fin.ext_iff, hL1, true_and]; exact eq_comm
  · conv_lhs => simp only [hL1, ↓reduceDIte]
    by_cases hp0 : p.1 = 0
    · simp only [hp0]; exact ⟨nofun, fun h ↦ absurd h.1 hL1⟩
    · simp only [hp0]; exact ⟨nofun, fun h ↦ absurd h.1 hL1⟩

private lemma zwZ3In0Edge_eq_e1_iff {Cs : CNF ℕ}
    {k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length} {e : Fin (zwFlatLits Cs).length} :
    zwZ3In0Edge Cs k = .e1 e ↔
      (zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2 ∉ zwTwoPlusOccs (zwFlatLits Cs) ∧
      ((zwFlatLits Cs).getD e.1 (0, false)).2 = true ∧
      e.1 = (zwPrevOccs (zwFlatLits Cs)
        ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2)).reverse.getD 0 0 := by
  dsimp only [zwZ3In0Edge]; split_ifs with h
  · exact ⟨nofun, fun h' ↦ absurd h h'.1⟩
  · simp only [zwPosOrNegEdge_eq_e1_iff, Fin.ext_iff, h, not_false_eq_true, true_and]
    exact ⟨fun ⟨hp, he⟩ ↦ ⟨by rw [← he]; exact hp, he.symm⟩,
      fun ⟨hp, he⟩ ↦ ⟨by rw [← he]; exact hp, he.symm⟩⟩

private lemma zwZ3In0Edge_eq_e2_iff {Cs : CNF ℕ}
    {k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length}
    {idx : Fin (zwNegOccs (zwFlatLits Cs)).length} :
    zwZ3In0Edge Cs k = .e2 idx ↔
      (zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2 ∉ zwTwoPlusOccs (zwFlatLits Cs) ∧
      ((zwFlatLits Cs).getD ((zwNegOccs (zwFlatLits Cs))[idx.1]'idx.2) (0, false)).2 = false ∧
      (zwNegOccs (zwFlatLits Cs))[idx.1]'idx.2 = (zwPrevOccs (zwFlatLits Cs)
        ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2)).reverse.getD 0 0 := by
  dsimp only [zwZ3In0Edge]; split_ifs with h
  · exact ⟨nofun, fun h' ↦ absurd h h'.1⟩
  · simp only [zwPosOrNegEdge_eq_e2_iff, h, not_false_eq_true, true_and]
    exact ⟨fun ⟨hp, he⟩ ↦ ⟨by rw [← he]; exact hp, he.symm⟩,
      fun ⟨hp, he⟩ ↦ ⟨by rw [← he]; exact hp, he.symm⟩⟩

private lemma zwZ3Out1Edge_eq_e9_iff {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length} {j : Fin ((zwFlatLits Cs).length - 1)}
    {r' : Fin 2} :
    zwZ3Out1Edge Cs hL k = .e9 j r' ↔
      (zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2 ∈ zwLastMultiOccs (zwFlatLits Cs) ∧
      (zwFlatLits Cs).length ≠ 1 ∧
      (((zwOneOccs (zwFlatLits Cs)).length + zwFilterIdx (zwLastMultiOccs (zwFlatLits Cs))
          ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2) = 0 ∧ j.1 = 0 ∧ r'.1 = 0) ∨
       ((zwOneOccs (zwFlatLits Cs)).length + zwFilterIdx (zwLastMultiOccs (zwFlatLits Cs))
          ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2) ≠ 0 ∧ j.1 + 1 =
            (zwOneOccs (zwFlatLits Cs)).length + zwFilterIdx (zwLastMultiOccs (zwFlatLits Cs))
              ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2) ∧ r'.1 = 1)) := by
  dsimp only [zwZ3Out1Edge]; split_ifs with h
  · simp only [zwZ1PortEdge_eq_e9_iff, h, true_and]
  · exact ⟨nofun, fun h' ↦ absurd h'.1 h⟩

private lemma zwZ3Out1Edge_eq_e10_iff {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length}
    {r' : Fin (if zwVpre Cs % 2 == 0 then 2 else 1)} :
    zwZ3Out1Edge Cs hL k = .e10 r' ↔
      (zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2 ∈ zwLastMultiOccs (zwFlatLits Cs) ∧
      (zwFlatLits Cs).length = 1 ∧ r'.1 = 0 := by
  dsimp only [zwZ3Out1Edge]
  by_cases h : (zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2 ∈ zwLastMultiOccs (zwFlatLits Cs)
  · conv_lhs => simp only [h, ↓reduceDIte]
    simp only [zwZ1PortEdge_eq_e10_iff, h, true_and]
  · conv_lhs => simp only [h, ↓reduceDIte]
    exact ⟨nofun, fun h' ↦ absurd h'.1 h⟩

/-! ### 2. Negation Vertices (`incZWEdges_neg`) -/

/-- Negation-vertex incidence characterization. -/
theorem incZWEdges_neg {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (idx : Fin (zwNegOccs (zwFlatLits Cs)).length) :
    let lits := zwFlatLits Cs
    let negOccs := zwNegOccs lits
    (incEdgeIdxs (zwCoreEdges Cs) (zwBaseNeg Cs + idx.1)).Perm
      (([ZWEdgeIdx.e1 ⟨negOccs[idx.1]'idx.2, (mem_zwNegOccs.mp (List.getElem_mem idx.2)).1⟩,
        ZWEdgeIdx.e2 idx]).map (zwEdgeFinEquiv Cs).symm) := by
  let lits := zwFlatLits Cs
  let negOccs := zwNegOccs lits
  have hL := zwFlatLits_pos_of_ne_nil hCs hne
  have hm := zwBase_mono Cs
  refine incZWEdges_of_nodup_iff (List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩) ?_
  intro x
  have hu_ge : zwBaseNeg Cs ≤ zwBaseNeg Cs + idx.1 := Nat.le_add_right _ _
  have hu_lt : zwBaseNeg Cs + idx.1 < zwBaseZ3 Cs := by
    rw [zwBaseZ3_def]; have := idx.2; omega
  cases x with
  | e1 e =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    have h1 := (zwEdgeEval_e1_bounds e).1
    rw [zwEdgeEval_e1] at h1 ⊢
    constructor
    · rintro (heq | heq)
      · omega
      · split_ifs at heq with hpol
        · rcases zwVarPort_cases Cs e.2 with ⟨_, _, hb, _⟩ | ⟨_, _, _, _, _, hb, _⟩ |
              ⟨_, _, hb, _⟩ <;> omega
        · have he_neg : e.1 ∈ negOccs := mem_zwNegOccs.mpr ⟨e.2, Bool.eq_false_iff.mpr hpol⟩
          have hidx : zwFilterIdx negOccs e.1 = idx.1 := by dsimp only [negOccs, lits] at *; omega
          exact Or.inl (congrArg ZWEdgeIdx.e1 (Fin.ext
            ((zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_neg idx).mp hidx)))
    · rintro (hx | hx)
      · have heq_e : e.1 = negOccs[idx.1]'idx.2 :=
          congrArg (fun z : ZWEdgeIdx Cs ↦ match z with | .e1 e' => e'.1 | _ => 0) hx
        have hmem : e.1 ∈ negOccs := heq_e ▸ List.getElem_mem idx.2
        have hpol : ((zwFlatLits Cs).getD e.1 (0, false)).2 = false := (mem_zwNegOccs.mp hmem).2
        have hidx := (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) hmem idx).mpr heq_e
        right
        dsimp only [negOccs, lits] at hidx ⊢
        simp only [hpol, Bool.false_eq_true, ↓reduceIte]; exact congrArg (zwBaseNeg Cs + ·) hidx
      · cases hx
  | e2 idx' =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    have h2 := zwEdgeEval_e2_bounds idx'; rw [zwEdgeEval_e2] at h2 ⊢
    constructor
    · rintro (heq | heq)
      · exact Or.inr (congrArg ZWEdgeIdx.e2 (Fin.ext (by omega) : idx' = idx))
      · omega
    · rintro (hx | hx)
      · cases hx
      · left; cases hx; rfl
  | e3 k' r' =>
    have hb := zwEdgeEval_e3_bounds k' r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega, by simp⟩
  | e4 d s r' =>
    have hb := zwEdgeEval_e4_bounds d s r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega, by simp⟩
  | e5 d s =>
    have hb := zwEdgeEval_e5_bounds d s
    exact ⟨fun h ↦ by rcases h with h | h <;> omega, by simp⟩
  | e6 k' r' =>
    have hb := zwEdgeEval_e6_bounds k' r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega, by simp⟩
  | e7 f r' =>
    have hb := zwEdgeEval_e7_bounds f r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega, by simp⟩
  | e8 j r' =>
    have hb := zwEdgeEval_e8_bounds j r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega, by simp⟩
  | e9 j r' =>
    have hb := zwEdgeEval_e9_bounds j r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega, by simp⟩
  | e10 r' =>
    have hb := zwEdgeEval_e10_bounds hL r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega, by simp⟩

/-! ### 3. `Z_3`-Gadget Vertices (`incZWEdges_z3`) -/

private lemma zwVarPort_eq_zwZ3V_iff {Cs : CNF ℕ}
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 8)
    {e' : ℕ} (he' : e' < (zwFlatLits Cs).length) :
    zwVarPort Cs e' = zwZ3V Cs k.1 r.1 ↔
      (r.1 = 0 ∧ (zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2 ∉ zwTwoPlusOccs (zwFlatLits Cs) ∧
        e' = (zwPrevOccs (zwFlatLits Cs)
          ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2)).reverse.getD 0 0) ∨
      (r.1 = 2 ∧ e' = (zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2) := by
  let lits := zwFlatLits Cs
  let nonFirst := zwNonFirstOccs lits
  let e := nonFirst[k.1]'k.2
  have he_nf : e ∈ nonFirst := List.getElem_mem k.2
  have hm := zwBase_mono Cs
  constructor
  · intro heq
    rcases zwVarPort_cases Cs he' with ⟨_, hp, _, _⟩ |
        ⟨_, hnext, he₁_nf, he₁_n2p, hp, _, _⟩ | ⟨he'_nf, hp, _, _⟩
    · rw [hp] at heq; have hlt := zwZ3V_lt_zwBaseDiag Cs k.2 r.2; rw [zwDiagV_def] at *; omega
    · rw [hp] at heq; rw [zwZ3V_def, zwZ3V_def] at heq
      have hidx : zwFilterIdx nonFirst ((zwNextOccs lits e').getD 0 0) = k.1 := by
        dsimp only [nonFirst, lits] at *; omega
      have he₁_eq : (zwNextOccs lits e').getD 0 0 = e :=
        (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he₁_nf k).mp hidx
      have hprev := (zwSuccOcc_spec he' hnext).2.2.1; rw [he₁_eq] at he₁_n2p hprev
      exact Or.inl ⟨by omega, he₁_n2p, hprev.symm⟩
    · rw [hp] at heq; rw [zwZ3V_def, zwZ3V_def] at heq
      have hidx : zwFilterIdx nonFirst e' = k.1 := by dsimp only [nonFirst, lits] at *; omega
      exact Or.inr ⟨by omega,
        (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he'_nf k).mp hidx⟩
  · rintro (⟨hr0, hn2p, rfl⟩ | ⟨hr2, rfl⟩)
    · obtain ⟨_, _, hsucc, _, honly⟩ := zwPredOcc_spec he_nf
      obtain ⟨_, hp_emp⟩ := honly hn2p
      have hidx : zwFilterIdx nonFirst e = k.1 :=
        (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_nf k).mpr rfl
      have hne_next := (zwPredOcc_spec he_nf).2.1
      rw [zwVarPort_def]
      dsimp only [lits, nonFirst, e] at hp_emp hne_next hsucc hidx ⊢
      rw [hp_emp, hne_next]; simp only [↓reduceIte, Bool.false_eq_true, hsucc, hidx, hr0]
    · have hpf : (zwPrevOccs lits e).isEmpty = false := (mem_zwNonFirstOccs.mp he_nf).2
      have hidx : zwFilterIdx nonFirst e = k.1 :=
        (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_nf k).mpr rfl
      rw [zwVarPort_def]
      dsimp only [lits, nonFirst, e] at hpf hidx ⊢
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, hidx, hr2]

private lemma zwZ1Ports_getElem_eq_zwZ3V_iff {Cs : CNF ℕ}
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 8)
    {p : ℕ} (hp : p < (zwFlatLits Cs).length) :
    (zwZ1Ports Cs)[p]'(by rw [zwZ1Ports_length]; exact hp) = zwZ3V Cs k.1 r.1 ↔
      (r.1 = 1 ∧ (zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2 ∈ zwLastMultiOccs (zwFlatLits Cs) ∧
        p = (zwOneOccs (zwFlatLits Cs)).length +
          zwFilterIdx (zwLastMultiOccs (zwFlatLits Cs))
            ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2)) ∨
      (r.1 = 3 ∧ p = (zwOneOccs (zwFlatLits Cs)).length +
        (zwLastMultiOccs (zwFlatLits Cs)).length + k.1) := by
  let lits := zwFlatLits Cs
  let oneOccs := zwOneOccs lits
  let nonFirst := zwNonFirstOccs lits
  let lastMulti := zwLastMultiOccs lits
  let e := nonFirst[k.1]'k.2
  have he_nf : e ∈ nonFirst := List.getElem_mem k.2
  have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2
  let l1 := (List.range oneOccs.length).map fun idx ↦ zwDiagV Cs idx lits.length 1
  let l2 := (List.range lastMulti.length).map fun idx ↦
    zwZ3V Cs (zwFilterIdx nonFirst (lastMulti.getD idx 0)) 1
  let l3 := (List.range nonFirst.length).map fun k' ↦ zwZ3V Cs k' 3
  have hz_eq : zwZ1Ports Cs = (l1 ++ l2) ++ l3 := rfl
  have hl1 : l1.length = oneOccs.length := by simp [l1]
  have hl2 : l2.length = lastMulti.length := by simp [l2]
  by_cases hp1 : p < oneOccs.length
  · have hget : (zwZ1Ports Cs)[p]'(by rw [zwZ1Ports_length]; exact hp) =
        zwDiagV Cs p lits.length 1 := by
      simp only [hz_eq]
      rw [List.getElem_append_left (by simp [hl1, hl2]; omega),
          List.getElem_append_left (by simp [hl1, hp1])]; simp [l1]
    rw [hget]; have hlt := zwZ3V_lt_zwBaseDiag Cs k.2 r.2; have hm := zwBase_mono Cs
    rw [zwDiagV_def]; dsimp only [oneOccs, lits] at *
    exact ⟨fun h ↦ by omega, by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> omega⟩
  · by_cases hp2 : p < oneOccs.length + lastMulti.length
    · have hget : (zwZ1Ports Cs)[p]'(by rw [zwZ1Ports_length]; exact hp) =
          zwZ3V Cs (zwFilterIdx nonFirst (lastMulti.getD (p - oneOccs.length) 0)) 1 := by
        simp only [hz_eq]
        rw [List.getElem_append_left (by simp [hl1, hl2]; omega),
            List.getElem_append_right (by simp [hl1]; omega)]
        simp [l2, hl1, (by omega : p - oneOccs.length < lastMulti.length)]
      rw [hget]
      have hidx_lm : p - oneOccs.length < lastMulti.length := by omega
      have hlm_mem := List.getElem_mem hidx_lm
      have hlm_nf : lastMulti[p - oneOccs.length]'hidx_lm ∈ nonFirst :=
        mem_zwNonFirstOccs.mpr
          ⟨(mem_zwLastMultiOccs.mp hlm_mem).1, (mem_zwLastMultiOccs.mp hlm_mem).2.1⟩
      rw [List.getD_eq_getElem _ 0 hidx_lm]
      constructor
      · intro h; simp only [zwZ3V_def] at h
        have hkf : zwFilterIdx nonFirst (lastMulti[p - oneOccs.length]'hidx_lm) = k.1 := by omega
        have heq_e : lastMulti[p - oneOccs.length]'hidx_lm = nonFirst[k.1]'k.2 :=
          (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) hlm_nf k).mp hkf
        have hfi : zwFilterIdx lastMulti (lastMulti[p - oneOccs.length]'hidx_lm) =
            p - oneOccs.length :=
          (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) hlm_mem
            ⟨p - oneOccs.length, hidx_lm⟩).mpr rfl
        refine Or.inl ⟨by omega, heq_e ▸ hlm_mem, ?_⟩
        rw [heq_e] at hfi; dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega
      · rintro (⟨hr1, hlm, hpe⟩ | ⟨_, hpe⟩)
        · have hpe' : p - oneOccs.length = zwFilterIdx lastMulti (nonFirst[k.1]'k.2) := by
            dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega
          have hfi : nonFirst[k.1]'k.2 = lastMulti[p - oneOccs.length]'hidx_lm :=
            (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) hlm
              ⟨p - oneOccs.length, hidx_lm⟩).mp hpe'.symm
          have hkf : zwFilterIdx nonFirst (lastMulti[p - oneOccs.length]'hidx_lm) = k.1 := by
            dsimp only [oneOccs, lastMulti, nonFirst, lits] at hfi ⊢; rw [← hfi]
            exact (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_nf k).mpr rfl
          rw [hkf, hr1]
        · dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega
    · have hp3 : p - (oneOccs.length + lastMulti.length) < nonFirst.length := by
        dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega
      have hget : (zwZ1Ports Cs)[p]'(by rw [zwZ1Ports_length]; exact hp) =
          zwZ3V Cs (p - (oneOccs.length + lastMulti.length)) 3 := by
        simp only [hz_eq]; rw [List.getElem_append_right (by simp [hl1, hl2]; omega)]
        simp [l3, hl1, hl2]
      rw [hget]
      constructor
      · intro h; simp only [zwZ3V_def] at h
        exact Or.inr ⟨by omega, by dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega⟩
      · rintro (⟨_, hlm, hpe⟩ | ⟨hr3, hpe⟩)
        · have := zwFilterIdx_lt_raw hlm
          dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega
        · dsimp only [oneOccs, lastMulti, nonFirst, lits] at *
          rw [hr3, zwZ3V_def, zwZ3V_def]; omega

/-- Canonical incident-edge list for vertex `r` of the `k`-th `Z_3` gadget. -/
@[expose]
def zwZ3IncidentList (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 8) : List (ZWEdgeIdx Cs) :=
  let lits := zwFlatLits Cs
  let oneOccs := zwOneOccs lits
  let nonFirst := zwNonFirstOccs lits
  let lastMulti := zwLastMultiOccs lits
  match r.1 with
  | 0 => [zwZ3In0Edge Cs k, .e3 k ⟨0, by omega⟩]
  | 1 => [zwZ3Out1Edge Cs hL k, .e3 k ⟨1, by omega⟩]
  | 2 =>
      [zwPosOrNegEdge Cs ⟨nonFirst[k.1]'k.2, (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).1⟩,
       .e3 k ⟨2, by omega⟩, .e6 k ⟨0, by omega⟩]
  | 3 =>
      have hp_lt : oneOccs.length + lastMulti.length + k.1 < lits.length := by
        have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2
        have := k.2; dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega
      [zwZ1PortEdge Cs hL ⟨oneOccs.length + lastMulti.length + k.1, hp_lt⟩,
       .e3 k ⟨3, by omega⟩, .e6 k ⟨2, by omega⟩]
  | 4 => [.e3 k ⟨1, by omega⟩, .e3 k ⟨4, by omega⟩, .e3 k ⟨5, by omega⟩]
  | 5 => [.e3 k ⟨0, by omega⟩, .e3 k ⟨6, by omega⟩, .e3 k ⟨7, by omega⟩]
  | 6 => [.e3 k ⟨3, by omega⟩, .e3 k ⟨4, by omega⟩, .e3 k ⟨6, by omega⟩, .e6 k ⟨1, by omega⟩]
  | _ => [.e3 k ⟨2, by omega⟩, .e3 k ⟨5, by omega⟩, .e3 k ⟨7, by omega⟩, .e6 k ⟨3, by omega⟩]

lemma zwZ3IncidentList_def (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 8) :
    zwZ3IncidentList Cs hL k r =
      let lits := zwFlatLits Cs
      let oneOccs := zwOneOccs lits
      let nonFirst := zwNonFirstOccs lits
      let lastMulti := zwLastMultiOccs lits
      match r.1 with
      | 0 => [zwZ3In0Edge Cs k, .e3 k ⟨0, by omega⟩]
      | 1 => [zwZ3Out1Edge Cs hL k, .e3 k ⟨1, by omega⟩]
      | 2 =>
          [zwPosOrNegEdge Cs ⟨nonFirst[k.1]'k.2,
            (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).1⟩,
           .e3 k ⟨2, by omega⟩, .e6 k ⟨0, by omega⟩]
      | 3 =>
          have hp_lt : oneOccs.length + lastMulti.length + k.1 < lits.length := by
            have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2
            have := k.2; dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega
          [zwZ1PortEdge Cs hL ⟨oneOccs.length + lastMulti.length + k.1, hp_lt⟩,
           .e3 k ⟨3, by omega⟩, .e6 k ⟨2, by omega⟩]
      | 4 => [.e3 k ⟨1, by omega⟩, .e3 k ⟨4, by omega⟩, .e3 k ⟨5, by omega⟩]
      | 5 => [.e3 k ⟨0, by omega⟩, .e3 k ⟨6, by omega⟩, .e3 k ⟨7, by omega⟩]
      | 6 => [.e3 k ⟨3, by omega⟩, .e3 k ⟨4, by omega⟩, .e3 k ⟨6, by omega⟩, .e6 k ⟨1, by omega⟩]
      | _ =>
          [.e3 k ⟨2, by omega⟩, .e3 k ⟨5, by omega⟩, .e3 k ⟨7, by omega⟩, .e6 k ⟨3, by omega⟩] :=
  rfl

private lemma zwZ3V_inj {Cs : CNF ℕ} {k₁ r₁ k₂ r₂ : ℕ} (hr₁ : r₁ < 8) (hr₂ : r₂ < 8)
    (h : zwZ3V Cs k₁ r₁ = zwZ3V Cs k₂ r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  rw [zwZ3V_def, zwZ3V_def] at h; omega

private lemma zwZ3IncidentList_nodup (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 8) :
    (zwZ3IncidentList Cs hL k r).Nodup := by
  rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwZ3IncidentList]
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton]; dsimp only [zwZ3In0Edge, zwPosOrNegEdge]; split_ifs <;> simp
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton]; dsimp only [zwZ3Out1Edge, zwZ1PortEdge]; split_ifs <;> simp
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩⟩
    dsimp only [zwPosOrNegEdge]; split_ifs <;> simp
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩⟩
    dsimp only [zwZ1PortEdge]; split_ifs <;> simp
  all_goals simp [List.nodup_cons]

private lemma mem_zwZ3IncidentList_other {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    {k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length} {r : Fin 8} {x : ZWEdgeIdx Cs}
    (h3 : ∀ k' r', x ≠ .e3 k' r') (h6 : ∀ k' r', x ≠ .e6 k' r') :
    x ∈ zwZ3IncidentList Cs hL k r ↔
      (r.1 = 0 ∧ x = zwZ3In0Edge Cs k) ∨
      (r.1 = 1 ∧ x = zwZ3Out1Edge Cs hL k) ∨
      (r.1 = 2 ∧ x = zwPosOrNegEdge Cs ⟨(zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2,
        (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).1⟩) ∨
      (r.1 = 3 ∧ ∃ hp : (zwOneOccs (zwFlatLits Cs)).length +
          (zwLastMultiOccs (zwFlatLits Cs)).length + k.1 < (zwFlatLits Cs).length,
        x = zwZ1PortEdge Cs hL ⟨(zwOneOccs (zwFlatLits Cs)).length +
          (zwLastMultiOccs (zwFlatLits Cs)).length + k.1, hp⟩) := by
  rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwZ3IncidentList] <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
  · simp [h3]
  · simp [h3]
  · simp [h3, h6]
  · simp only [h3, h6, Nat.reduceEqDiff, false_and, true_and, false_or, or_false]
    have hp : (zwOneOccs (zwFlatLits Cs)).length +
        (zwLastMultiOccs (zwFlatLits Cs)).length + k.1 < (zwFlatLits Cs).length := by
      have hsum := (zw_nOne_add_nMulti_add_c_eq (zwFlatLits Cs)).2
      have := k.2; omega
    exact ⟨fun h ↦ ⟨hp, h⟩, fun ⟨_, h⟩ ↦ h⟩
  all_goals
    refine ⟨fun h ↦ False.elim ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega⟩
    first
      | (rcases h with h | h | h <;> exact absurd h (h3 _ _))
      | (rcases h with h | h | h | h <;> first | exact absurd h (h3 _ _) | exact absurd h (h6 _ _))

private lemma not_mem_zwZ3IncidentList {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length} {r : Fin 8} {x : ZWEdgeIdx Cs}
    (h1 : ∀ e', x ≠ .e1 e') (h2 : ∀ idx, x ≠ .e2 idx) (h3 : ∀ k' r', x ≠ .e3 k' r')
    (h6 : ∀ k' r', x ≠ .e6 k' r') (h7 : ∀ f r', x ≠ .e7 f r')
    (h9 : ∀ j r', x ≠ .e9 j r') (h10 : ∀ r', x ≠ .e10 r') :
    x ∉ zwZ3IncidentList Cs hL k r := by
  rw [mem_zwZ3IncidentList_other hL h3 h6]
  rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩) <;> first
    | exact absurd h (zwZ3In0Edge_ne h1 h2 h7)
    | exact absurd h (zwZ3Out1Edge_ne h7 h9 h10)
    | exact absurd h (zwPosOrNegEdge_ne h1 h2)
    | exact absurd h (zwZ1PortEdge_ne h9 h10)

/-- `Z_3`-gadget vertex incidence characterization. -/
theorem incZWEdges_z3 {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 8) :
    (incEdgeIdxs (zwCoreEdges Cs) (zwZ3V Cs k.1 r.1)).Perm
      ((zwZ3IncidentList Cs (zwFlatLits_pos_of_ne_nil hCs hne) k r).map
        (zwEdgeFinEquiv Cs).symm) := by
  let lits := zwFlatLits Cs
  let oneOccs := zwOneOccs lits
  let nonFirst := zwNonFirstOccs lits
  let twoPlus := zwTwoPlusOccs lits
  let lastMulti := zwLastMultiOccs lits
  let eK := nonFirst[k.1]'k.2
  have heK_nf : eK ∈ nonFirst := List.getElem_mem k.2
  have heK_lt : eK < lits.length := (mem_zwNonFirstOccs.mp heK_nf).1
  have hL := zwFlatLits_pos_of_ne_nil hCs hne
  have hL2 : 2 ≤ lits.length := zwTwoLeFlatLits_of_nonFirst k
  have hm := zwBase_mono Cs
  have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2
  have hpos_act : 1 ≤ oneOccs.length + lastMulti.length := by
    rw [(zw_nOne_add_nMulti_add_c_eq lits).1]
    exact Finset.card_pos.mpr ⟨(lits[0]'hL).1, List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨lits[0]'hL, List.getElem_mem hL, rfl⟩)⟩
  have hu_ge : zwBaseZ3 Cs ≤ zwZ3V Cs k.1 r.1 := by rw [zwZ3V_def]; omega
  have hu_lt : zwZ3V Cs k.1 r.1 < zwBaseDiag Cs := zwZ3V_lt_zwBaseDiag Cs k.2 r.2
  refine incZWEdges_of_nodup_iff (zwZ3IncidentList_nodup Cs hL k r) ?_
  intro x
  cases x with
  | e1 e =>
    have hb := zwEdgeEval_e1_bounds e
    rw [mem_zwZ3IncidentList_other hL (by simp) (by simp)]
    rw [zwEdgeEval_e1] at hb ⊢
    by_cases hpol : (lits.getD e.1 (0, false)).2
    · have hpol' : ((zwFlatLits Cs).getD e.1 (0, false)).2 = true := hpol
      simp only [hpol', ↓reduceIte] at hb ⊢
      have hiff := zwVarPort_eq_zwZ3V_iff k r e.2
      constructor
      · rintro (heq | heq)
        · omega
        · rcases hiff.mp heq with ⟨hr0, hn2p, he_eq⟩ | ⟨hr2, he_eq⟩
          · refine Or.inl ⟨hr0, ?_⟩; rw [eq_comm, zwZ3In0Edge_eq_e1_iff]
            exact ⟨hn2p, hpol', he_eq⟩
          · refine Or.inr (Or.inr (Or.inl ⟨hr2, ?_⟩)); rw [eq_comm, zwPosOrNegEdge_eq_e1_iff]
            have hpol_k : ((zwFlatLits Cs).getD eK (0, false)).2 = true := by
              dsimp only [eK, nonFirst, lits]; rw [← he_eq]; exact hpol'
            exact ⟨hpol_k, Fin.ext he_eq.symm⟩
      · rintro (⟨hr0, h0⟩ | ⟨_, h1'⟩ | ⟨hr2, h2'⟩ | ⟨_, _, h3'⟩)
        · right; rw [eq_comm, zwZ3In0Edge_eq_e1_iff] at h0
          exact hiff.mpr (Or.inl ⟨hr0, h0.1, h0.2.2⟩)
        · exact absurd h1' (zwZ3Out1Edge_ne (by simp) (by simp) (by simp))
        · right; rw [eq_comm, zwPosOrNegEdge_eq_e1_iff] at h2'
          exact hiff.mpr (Or.inr ⟨hr2, (congrArg Fin.val h2'.2).symm⟩)
        · exact absurd h3' (zwZ1PortEdge_ne (by simp) (by simp))
    · have hpol' : ((zwFlatLits Cs).getD e.1 (0, false)).2 = false := Bool.eq_false_iff.mpr hpol
      have hidx := zwFilterIdx_lt_raw (mem_zwNegOccs.mpr ⟨e.2, hpol'⟩)
      simp only [hpol', Bool.false_eq_true, ↓reduceIte] at hb ⊢
      have hlt : zwBaseNeg Cs + zwFilterIdx (zwNegOccs (zwFlatLits Cs)) e.1 < zwBaseZ3 Cs := by
        rw [zwBaseZ3_def]; omega
      constructor
      · rintro (heq | heq) <;> omega
      · rintro (⟨_, h0⟩ | ⟨_, h1'⟩ | ⟨_, h2'⟩ | ⟨_, _, h3'⟩)
        · rw [eq_comm, zwZ3In0Edge_eq_e1_iff] at h0; exact absurd h0.2.1 hpol
        · exact absurd h1' (zwZ3Out1Edge_ne (by simp) (by simp) (by simp))
        · rw [eq_comm, zwPosOrNegEdge_eq_e1_iff] at h2'
          dsimp only at h2'; exact absurd (h2'.2 ▸ h2'.1) hpol
        · exact absurd h3' (zwZ1PortEdge_ne (by simp) (by simp))
  | e2 idx =>
    have hb := zwEdgeEval_e2_bounds idx
    rw [mem_zwZ3IncidentList_other hL (by simp) (by simp)]
    have hmem : (zwNegOccs lits).getD idx.1 0 ∈ zwNegOccs lits :=
      List.getD_eq_getElem _ 0 idx.2 ▸ List.getElem_mem idx.2
    obtain ⟨he_lt, he_pol⟩ := mem_zwNegOccs.mp hmem
    have he_eq_neg : (zwNegOccs lits)[idx.1]'idx.2 = (zwNegOccs lits).getD idx.1 0 :=
      (List.getD_eq_getElem _ 0 idx.2).symm
    have hiff := zwVarPort_eq_zwZ3V_iff k r he_lt
    rw [zwEdgeEval_e2] at hb ⊢
    constructor
    · rintro (heq | heq)
      · omega
      · rcases hiff.mp heq with ⟨hr0, hn2p, he_eq⟩ | ⟨hr2, he_eq⟩
        · refine Or.inl ⟨hr0, ?_⟩; rw [eq_comm, zwZ3In0Edge_eq_e2_iff]
          exact ⟨hn2p, by dsimp only [lits] at he_eq_neg he_pol; rw [he_eq_neg]; exact he_pol,
            by dsimp only [lits] at he_eq_neg; rw [he_eq_neg, he_eq]⟩
        · refine Or.inr (Or.inr (Or.inl ⟨hr2, ?_⟩)); rw [eq_comm, zwPosOrNegEdge_eq_e2_iff]
          exact ⟨by dsimp only [eK, nonFirst, lits] at he_pol ⊢; rw [← he_eq]; exact he_pol,
            by dsimp only [eK, nonFirst, lits] at he_eq_neg ⊢; rw [he_eq_neg, ← he_eq]⟩
    · rintro (⟨hr0, h0⟩ | ⟨_, h1'⟩ | ⟨hr2, h2'⟩ | ⟨_, _, h3'⟩)
      · right; rw [eq_comm, zwZ3In0Edge_eq_e2_iff] at h0
        have heq : (zwNegOccs lits).getD idx.1 0 =
            (zwPrevOccs lits eK).reverse.getD 0 0 := by
          dsimp only [lits, nonFirst, eK]; rw [← he_eq_neg]; exact h0.2.2
        exact hiff.mpr (Or.inl ⟨hr0, h0.1, heq⟩)
      · exact absurd h1' (zwZ3Out1Edge_ne (by simp) (by simp) (by simp))
      · right; rw [eq_comm, zwPosOrNegEdge_eq_e2_iff] at h2'; dsimp only at h2'
        have heq : (zwNegOccs lits).getD idx.1 0 = eK := by
          dsimp only [lits, nonFirst, eK]; rw [← he_eq_neg]; exact h2'.2.symm
        exact hiff.mpr (Or.inr ⟨hr2, heq⟩)
      · exact absurd h3' (zwZ1PortEdge_ne (by simp) (by simp))
  | e3 k' r' =>
    constructor
    · intro h
      have hk : k' = k := by
        rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e3] at h <;>
          rcases h with h | h <;> exact Fin.ext (zwZ3V_inj (by omega) r.2 h).1
      subst hk; rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e3] at h <;>
        rcases h with h | h <;>
        · rw [(Fin.ext (zwZ3V_inj (by omega) r.2 h).2.symm : r = ⟨_, by omega⟩)]
          simp [zwZ3IncidentList]
    · intro hx
      rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwZ3IncidentList] at hx <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      · rcases hx with h | h
        · exact absurd h (zwZ3In0Edge_ne (by simp) (by simp) (by simp))
        · cases h; simp [zwEdgeEval_e3]
      · rcases hx with h | h
        · exact absurd h (zwZ3Out1Edge_ne (by simp) (by simp) (by simp))
        · cases h; simp [zwEdgeEval_e3]
      · rcases hx with h | h | h
        · exact absurd h (zwPosOrNegEdge_ne (by simp) (by simp))
        · cases h; simp [zwEdgeEval_e3]
        · cases h
      · rcases hx with h | h | h
        · exact absurd h (zwZ1PortEdge_ne (by simp) (by simp))
        · cases h; simp [zwEdgeEval_e3]
        · cases h
      · rcases hx with h | h | h <;> · cases h; simp [zwEdgeEval_e3]
      · rcases hx with h | h | h <;> · cases h; simp [zwEdgeEval_e3]
      all_goals rcases hx with h | h | h | h <;> cases h <;> simp [zwEdgeEval_e3]
  | e6 k' r' =>
    have hb := zwEdgeEval_e6_bounds k' r'
    constructor
    · rintro (h | h)
      · have hk : k' = k := by
          rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e6] at h <;>
            exact Fin.ext (zwZ3V_inj (by omega) r.2 h).1
        subst hk; rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e6] at h <;>
          · rw [(Fin.ext (zwZ3V_inj (by omega) r.2 h).2.symm : r = ⟨_, by omega⟩)]
            simp [zwZ3IncidentList]
      · omega
    · intro hx; left
      rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwZ3IncidentList] at hx <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      · rcases hx with h | h
        · exact absurd h (zwZ3In0Edge_ne (by simp) (by simp) (by simp))
        · cases h
      · rcases hx with h | h
        · exact absurd h (zwZ3Out1Edge_ne (by simp) (by simp) (by simp))
        · cases h
      · rcases hx with h | h | h
        · exact absurd h (zwPosOrNegEdge_ne (by simp) (by simp))
        · cases h
        · cases h; simp [zwEdgeEval_e6]
      · rcases hx with h | h | h
        · exact absurd h (zwZ1PortEdge_ne (by simp) (by simp))
        · cases h
        · cases h; simp [zwEdgeEval_e6]
      · rcases hx with h | h | h <;> cases h
      · rcases hx with h | h | h <;> cases h
      all_goals rcases hx with h | h | h | h <;> cases h; simp [zwEdgeEval_e6]
  | e7 f r' =>
    have hb := zwEdgeEval_e7_bounds f r'
    rw [mem_zwZ3IncidentList_other hL (by simp) (by simp)]
    let e := twoPlus[f.1]'f.2
    have he_eq : twoPlus.getD f.1 0 = e := List.getD_eq_getElem _ 0 f.2
    have he_2p : e ∈ twoPlus := List.getElem_mem f.2
    obtain ⟨he_lt, h2p_len⟩ := mem_zwTwoPlusOccs.mp he_2p
    have he_nf : e ∈ nonFirst := by
      refine mem_zwNonFirstOccs.mpr ⟨he_lt, ?_⟩
      cases h : (zwPrevOccs lits e).isEmpty
      · rfl
      · rw [List.isEmpty_iff.mp h] at h2p_len; simp at h2p_len
    obtain ⟨_, hnext_ne, hsucc_eq, hprev_nf_fn, _⟩ := zwPredOcc_spec he_nf
    have hprev_nf := hprev_nf_fn he_2p
    constructor
    · rintro (h | h)
      · rcases r' with ⟨r', hr'⟩; interval_cases r'
        · simp only [zwEdgeEval_e7] at h; rw [he_eq] at h
          obtain ⟨hk_eq, hr_eq⟩ := zwZ3V_inj (by omega) r.2 h
          have heprev_eq : (zwPrevOccs lits e).reverse.getD 0 0 = eK :=
            (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) hprev_nf k).mp hk_eq
          have hlm : eK ∉ lastMulti := fun hmem ↦ by
            have hemp := (mem_zwLastMultiOccs.mp hmem).2.2
            rw [heprev_eq, hemp] at hnext_ne; cases hnext_ne
          have hsucc_k : (zwNextOccs lits eK).getD 0 0 = e := by rw [← heprev_eq]; exact hsucc_eq
          have hf_eq : f.1 = zwFilterIdx twoPlus ((zwNextOccs lits eK).getD 0 0) := by
            rw [hsucc_k]
            exact ((zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_2p f).mpr rfl).symm
          refine Or.inr (Or.inl ⟨hr_eq.symm, ?_⟩)
          dsimp only [zwZ3Out1Edge, lastMulti, nonFirst, eK, lits] at hlm ⊢
          simp only [eq_false hlm, ↓reduceDIte]
          dsimp only [twoPlus] at hf_eq
          exact congrArg (fun idx ↦ ZWEdgeIdx.e7 idx ⟨0, by omega⟩) (Fin.ext hf_eq)
        · simp only [zwEdgeEval_e7] at h; rw [he_eq] at h
          obtain ⟨hk_eq, hr_eq⟩ := zwZ3V_inj (by omega) r.2 h
          have he_eq_k : e = eK :=
            (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_nf k).mp hk_eq
          have heK_2p : eK ∈ twoPlus := he_eq_k ▸ he_2p
          have hf_eq : f.1 = zwFilterIdx twoPlus eK := by
            rw [← he_eq_k]
            exact ((zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_2p f).mpr rfl).symm
          refine Or.inl ⟨hr_eq.symm, ?_⟩
          dsimp only [zwZ3In0Edge, twoPlus, nonFirst, eK, lits] at heK_2p hf_eq ⊢
          simp only [eq_true heK_2p, ↓reduceDIte]
          exact congrArg (fun idx ↦ ZWEdgeIdx.e7 idx ⟨1, by omega⟩) (Fin.ext hf_eq)
      · omega
    · rintro (⟨hr0, h0⟩ | ⟨hr1, h1'⟩ | ⟨_, h2'⟩ | ⟨_, _, h3'⟩) <;> left
      · by_cases heK_2p : eK ∈ twoPlus
        · dsimp only [zwZ3In0Edge, twoPlus, nonFirst, eK, lits] at heK_2p h0
          simp only [eq_true heK_2p, ↓reduceDIte] at h0
          have hf_eq : f.1 = zwFilterIdx twoPlus eK := by cases h0; rfl
          have hr' : r' = ⟨1, by omega⟩ := by cases h0; rfl
          have he_eq_k : e = eK := ((zw_sorted_filter_lt_iff
            (zw_pairwise_filter_range _ _) heK_2p f).mp hf_eq.symm).symm
          have hk_eq : zwFilterIdx nonFirst e = k.1 := by
            rw [he_eq_k]
            exact (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) heK_nf k).mpr rfl
          rw [hr', hr0]; simp only [zwEdgeEval_e7]; rw [he_eq, hk_eq]
        · dsimp only [zwZ3In0Edge, twoPlus, nonFirst, eK, lits] at heK_2p h0
          simp only [eq_false heK_2p, ↓reduceDIte] at h0
          exact absurd h0 (zwPosOrNegEdge_ne (by simp) (by simp))
      · by_cases hlm : eK ∈ lastMulti
        · dsimp only [zwZ3Out1Edge, lastMulti, nonFirst, eK, lits] at hlm h1'
          simp only [eq_true hlm, ↓reduceDIte] at h1'
          exact absurd h1' (zwZ1PortEdge_ne (by simp) (by simp))
        · dsimp only [zwZ3Out1Edge, lastMulti, nonFirst, eK, lits] at hlm h1'
          simp only [eq_false hlm, ↓reduceDIte] at h1'
          have hnext_k : (zwNextOccs lits eK).isEmpty = false := by
            by_contra h
            have hemp : (zwNextOccs lits eK).isEmpty = true := by
              cases hc : (zwNextOccs lits eK).isEmpty <;> simp_all
            exact hlm (mem_zwLastMultiOccs.mpr ⟨heK_lt, (mem_zwNonFirstOccs.mp heK_nf).2, hemp⟩)
          have hspec := zwSuccOcc_spec heK_lt hnext_k
          have hf_eq : f.1 = zwFilterIdx twoPlus ((zwNextOccs lits eK).getD 0 0) := by
            cases h1'; rfl
          have hr' : r' = ⟨0, by omega⟩ := by cases h1'; rfl
          have he1_2p : (zwNextOccs lits eK).getD 0 0 ∈ twoPlus :=
            hspec.2.2.2.2 (mem_zwNonFirstOccs.mp heK_nf).2
          have he_eq_succ : e = (zwNextOccs lits eK).getD 0 0 := ((zw_sorted_filter_lt_iff
            (zw_pairwise_filter_range _ _) he1_2p f).mp hf_eq.symm).symm
          have hprev_k : (zwPrevOccs lits e).reverse.getD 0 0 = eK := by
            rw [he_eq_succ]; exact hspec.2.2.1
          have hk_eq : zwFilterIdx nonFirst ((zwPrevOccs lits e).reverse.getD 0 0) = k.1 := by
            rw [hprev_k]
            exact (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) heK_nf k).mpr rfl
          rw [hr', hr1]; simp only [zwEdgeEval_e7]; rw [he_eq, hk_eq]
      · exact absurd h2' (zwPosOrNegEdge_ne (by simp) (by simp))
      · exact absurd h3' (zwZ1PortEdge_ne (by simp) (by simp))
  | e9 j r' =>
    have hb := zwEdgeEval_e9_bounds j r'
    rw [mem_zwZ3IncidentList_other hL (by simp) (by simp)]
    constructor
    · rintro (h | h)
      · rcases r' with ⟨r', hr'⟩; interval_cases r'
        · simp only [zwEdgeEval_e9] at h
          by_cases hj0 : j.1 = 0
          · simp only [eq_true hj0, ↓reduceIte,
              List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hL)] at h
            rcases (zwZ1Ports_getElem_eq_zwZ3V_iff k r hL).mp h with ⟨hr1, hlm, hp0⟩ | ⟨_, hp0⟩
            · refine Or.inr (Or.inl ⟨hr1, ?_⟩); rw [eq_comm, zwZ3Out1Edge_eq_e9_iff]
              exact ⟨hlm, by dsimp only [lits] at hL2; omega,
                Or.inl ⟨by dsimp only [oneOccs, lastMulti, nonFirst, eK, lits] at *; exact hp0.symm,
                  hj0, rfl⟩⟩
            · dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega
          · simp only [eq_false hj0, ↓reduceIte] at h
            have hge : zwBaseMerge Cs ≤ zwMergeV Cs (j.1 - 1) 3 := by rw [zwMergeV_def]; omega
            omega
        · simp only [zwEdgeEval_e9] at h
          have hj1 : j.1 + 1 < lits.length := by
            have := j.2; dsimp only [lits]; omega
          rw [List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hj1)] at h
          rcases (zwZ1Ports_getElem_eq_zwZ3V_iff k r hj1).mp h with ⟨hr1, hlm, hp⟩ | ⟨hr3, hp⟩
          · refine Or.inr (Or.inl ⟨hr1, ?_⟩); rw [eq_comm, zwZ3Out1Edge_eq_e9_iff]
            exact ⟨hlm, by dsimp only [lits] at hL2; omega,
              Or.inr ⟨by dsimp only [oneOccs, lastMulti, nonFirst, eK, lits] at *; omega,
                by dsimp only [oneOccs, lastMulti, nonFirst, eK, lits] at *; exact hp, rfl⟩⟩
          · refine Or.inr (Or.inr (Or.inr ⟨hr3,
              by have := k.2; dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega, ?_⟩))
            rw [eq_comm, zwZ1PortEdge_eq_e9_iff]
            exact ⟨by dsimp only [lits] at hL2; omega,
              Or.inr ⟨by dsimp only [lits] at *; omega,
                by dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; exact hp, rfl⟩⟩
      · omega
    · rintro (⟨_, h0⟩ | ⟨hr1, h1'⟩ | ⟨_, h2'⟩ | ⟨hr3, hp_lt, h3'⟩) <;> left
      · exact absurd h0 (zwZ3In0Edge_ne (by simp) (by simp) (by simp))
      · rw [eq_comm, zwZ3Out1Edge_eq_e9_iff] at h1'
        rcases h1' with ⟨hlm, _, ⟨hp0, hj0, hr'⟩ | ⟨_, hj1, hr'⟩⟩
        · rw [(Fin.ext hr' : r' = ⟨0, by omega⟩)]
          simp only [zwEdgeEval_e9, eq_true hj0, ↓reduceIte,
            List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hL)]
          exact (zwZ1Ports_getElem_eq_zwZ3V_iff k r hL).mpr
            (Or.inl ⟨hr1, hlm, by dsimp only [oneOccs, lastMulti, nonFirst, eK, lits] at *; omega⟩)
        · have hlt : j.1 + 1 < lits.length := by
            have := j.2; dsimp only [lits]; omega
          rw [(Fin.ext hr' : r' = ⟨1, by omega⟩)]
          simp only [zwEdgeEval_e9, List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hlt)]
          exact (zwZ1Ports_getElem_eq_zwZ3V_iff k r hlt).mpr
            (Or.inl ⟨hr1, hlm, by dsimp only [oneOccs, lastMulti, nonFirst, eK, lits] at *; omega⟩)
      · exact absurd h2' (zwPosOrNegEdge_ne (by simp) (by simp))
      · rw [eq_comm, zwZ1PortEdge_eq_e9_iff] at h3'
        rcases h3' with ⟨_, ⟨hp0, _, _⟩ | ⟨_, hj1, hr'⟩⟩
        · dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega
        · have hlt : j.1 + 1 < lits.length := by
            have := j.2; dsimp only [lits]; omega
          rw [(Fin.ext hr' : r' = ⟨1, by omega⟩)]
          simp only [zwEdgeEval_e9, List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hlt)]
          exact (zwZ1Ports_getElem_eq_zwZ3V_iff k r hlt).mpr
            (Or.inr ⟨hr3, by dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega⟩)
  | e10 r' =>
    have hb := zwEdgeEval_e10_bounds hL r'
    rw [mem_zwZ3IncidentList_other hL (by simp) (by simp)]
    have hr2 : r'.1 = 0 ∨ r'.1 = 1 := by have := r'.2; split_ifs at this <;> omega
    constructor
    · rintro (heq | heq)
      · rcases hr2 with hr0 | hr1
        · have hge := hb.2.1 hL2 hr0; omega
        · rw [zwE10_eq_one hr1] at heq; simp only [zwEdgeEval_e10] at heq; omega
      · omega
    · rintro (⟨_, h0⟩ | ⟨_, h1'⟩ | ⟨_, h2'⟩ | ⟨_, _, h3'⟩)
      · exact absurd h0 (zwZ3In0Edge_ne (by simp) (by simp) (by simp))
      · rw [eq_comm, zwZ3Out1Edge_eq_e10_iff] at h1'; dsimp only [lits] at hL2; omega
      · exact absurd h2' (zwPosOrNegEdge_ne (by simp) (by simp))
      · rw [eq_comm, zwZ1PortEdge_eq_e10_iff] at h3'; dsimp only [lits] at hL2; omega
  | e4 d s r' =>
    have hb := zwEdgeEval_e4_bounds d s r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwZ3IncidentList (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp))⟩
  | e5 d s =>
    have hb := zwEdgeEval_e5_bounds d s
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwZ3IncidentList (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp))⟩
  | e8 j r' =>
    have hb := zwEdgeEval_e8_bounds j r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwZ3IncidentList (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp))⟩


end Papers.arxiv_2304_02524

end
