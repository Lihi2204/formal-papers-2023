module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro
   Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno, "Optimal LZ-End Parsing is Hard",
   arXiv:2302.02586, https://arxiv.org/abs/2302.02586. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02586.ReductionDefs
import Mathlib.Data.List.GetD

/-!
# Upper Bound `z_end(W_G) ≤ 13n + 22m + τ_G`

Given any vertex cover `U` of a normalized simple graph `NG`, this module constructs an explicit
LZ-End parsing `coverParsing NG U` of `reductionWord NG` of size
`13 * NG.numVerts + 22 * NG.edges.length + U.card`, proving
`optLZEndSize (reductionWord NG) ≤ 13 * NG.numVerts + 22 * NG.edges.length + normVertexCoverNum NG`.

## Main definitions

* `Papers.arxiv_2302_02586.coverParsing`: explicit LZ-End parsing of `W_G` induced by a vertex
  cover `U`.

## Main results

* `Papers.arxiv_2302_02586.isLZEndParsing_coverParsing`: `coverParsing NG U` is a valid LZ-End
  parsing of `reductionWord NG`.
* `Papers.arxiv_2302_02586.length_coverParsing`:
  `(coverParsing NG U).length = 13 * NG.numVerts + 22 * NG.edges.length + U.card`.
* `Papers.arxiv_2302_02586.optLZEndSize_reductionWord_le`:
  `optLZEndSize (reductionWord NG) ≤ 13 * NG.numVerts + 22 * NG.edges.length + τ_G`.
-/

public section

namespace Papers.arxiv_2302_02586

/-! ### Phrase-End Ledger Helpers -/

/-- `HasPhraseEnd qs s` holds if `s` is a suffix of some phrase-end prefix
`(qs.take (m + 1)).flatten` with `m < qs.length`. -/
private def HasPhraseEnd {α : Type*} (qs : List (List α)) (s : List α) : Prop :=
  ∃ m < qs.length, s <:+ (qs.take (m + 1)).flatten

private theorem HasPhraseEnd.append_right {α : Type*} {qs rest : List (List α)} {s : List α}
    (h : HasPhraseEnd qs s) : HasPhraseEnd (qs ++ rest) s := by
  obtain ⟨m, hm, hsuf⟩ := h
  refine ⟨m, by rw [List.length_append]; omega, ?_⟩
  rwa [List.take_append_of_le_length (by omega)]

private theorem HasPhraseEnd.append_self_end {α : Type*} {qs : List (List α)} {s : List α}
    (hqs : qs ≠ []) (hsuf : s <:+ qs.flatten) : HasPhraseEnd qs s := by
  have hpos : 0 < qs.length := List.length_pos_iff.mpr hqs
  refine ⟨qs.length - 1, by omega, ?_⟩
  have h1 : qs.length - 1 + 1 = qs.length := by omega
  rwa [h1, List.take_length]

private theorem HasPhraseEnd.of_append_suffix {α : Type*} {qs ps : List (List α)} {s : List α}
    (hps : ps ≠ []) (hsuf : s <:+ (qs ++ ps).flatten) : HasPhraseEnd (qs ++ ps) s :=
  HasPhraseEnd.append_self_end (by simp [hps]) hsuf

private theorem HasPhraseEnd.trans_suffix {α : Type*} {qs : List (List α)} {s₁ s₂ : List α}
    (h : HasPhraseEnd qs s₂) (hs : s₁ <:+ s₂) : HasPhraseEnd qs s₁ := by
  obtain ⟨m, hm, hsuf⟩ := h
  exact ⟨m, hm, hs.trans hsuf⟩

private theorem isLZEndParsing_append_singleton_of_leftmost {α : Type*} {w : List α}
    {qs : List (List α)} {c : α} (hqs : IsLZEndParsing w qs) (hc : c ∉ w) :
    IsLZEndParsing (w ++ [c]) (qs ++ [[c]]) :=
  IsLZEndParsing.concat hqs (by simp) (Or.inl ⟨c, rfl, hc⟩)

private theorem isLZEndParsing_append_singleton_of_end {α : Type*} {w : List α}
    {qs : List (List α)} {q : List α} (hqs : IsLZEndParsing w qs) (hq : q ≠ [])
    (hend : HasPhraseEnd qs q) :
    IsLZEndParsing (w ++ q) (qs ++ [q]) := by
  obtain ⟨m, hm, hsuf⟩ := hend
  exact IsLZEndParsing.concat hqs hq (Or.inr ⟨⟨m, hm⟩, hsuf⟩)

private theorem isLZEndParsing_append_of_each_end {α : Type*} {w : List α}
    {qs ps : List (List α)} (hqs : IsLZEndParsing w qs)
    (hne : ∀ p ∈ ps, p ≠ []) (hend : ∀ p ∈ ps, HasPhraseEnd qs p) :
    IsLZEndParsing (w ++ ps.flatten) (qs ++ ps) := by
  induction ps generalizing w qs with
  | nil => simpa using hqs
  | cons p rest ih =>
    have hp_ne : p ≠ [] := hne p (List.mem_cons_self ..)
    have hp_end : HasPhraseEnd qs p := hend p (List.mem_cons_self ..)
    have h1 : IsLZEndParsing (w ++ p) (qs ++ [p]) :=
      isLZEndParsing_append_singleton_of_end hqs hp_ne hp_end
    have h2 := ih h1 (fun q hq => hne q (List.mem_cons_of_mem _ hq))
      (fun q hq => (hend q (List.mem_cons_of_mem _ hq)).append_right)
    simpa [List.append_assoc] using h2

/-! ### Explicit Cover-Induced Parsing `coverParsing NG U` -/

/-- Phrases for header `H_i` of `P_i` (`10` phrases). -/
private def phrasesPHeader (B i : ℕ) : List (List ℕ) :=
  [ [symVertex i], [symVertex i], [symVertex i], [symHash B i 0 0],
    [symVertex i, symVertex i], [symDollar], [symHash B i 0 1],
    [symVertex i, symDollar], [symDollar], [symHash B i 0 2] ]

/-- Phrases for `X_i` (`3 * |Γ(i)|` phrases). -/
private def phrasesPX (edges : List (ℕ × ℕ)) (i : ℕ) : List (List ℕ) :=
  let B := edges.length + 1
  (incEdgeIndices edges i).flatMap fun j =>
    [[symVertex i, symDollar], [symEdge j], [symHash B i j 3]]

/-- Phrases for `Y_i` (`3 * |Γ(i)| + outDegreeCount edges i` phrases). -/
private def phrasesPY (edges : List (ℕ × ℕ)) (i : ℕ) : List (List ℕ) :=
  let B := edges.length + 1
  (incEdgeIndices edges i).flatMap fun j =>
    if (edges.getD j (0, 0)).1 = i then
      [[symEdge j], [symEdge j], [symVertex i], [symHash B i j 4]]
    else
      [[symEdge j, symEdge j], [symVertex i], [symHash B i j 4]]

/-- Phrases for `P_i`. -/
private def phrasesPFor (edges : List (ℕ × ℕ)) (i : ℕ) : List (List ℕ) :=
  phrasesPHeader (edges.length + 1) i ++ phrasesPX edges i ++ phrasesPY edges i

/-- Phrases for `∏_{i < n} P_i`. -/
private def phrasesP (n : ℕ) (edges : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range n).flatMap fun i => phrasesPFor edges i

/-- Phrases for `∏_{j < m} Q_j` (`3m` phrases). -/
private def phrasesQ (edges : List (ℕ × ℕ)) : List (List ℕ) :=
  let B := edges.length + 1
  (List.range edges.length).flatMap fun j =>
    [[symEdge j, symEdge j], [symEdge j], [symHash B 0 j 5]]

/-- Phrases for `R_i`: Parsing B (`2 d_i + 4`) if `i ∈ U`, Parsing A (`2 d_i + 3`) if `i ∉ U`. -/
private def phrasesRFor (edges : List (ℕ × ℕ)) (U : Finset ℕ) (i : ℕ) : List (List ℕ) :=
  let B := edges.length + 1
  if i ∈ U then
    [[symVertex i, symVertex i], [symVertex i, symVertex i, symDollar]] ++
      ((incEdgeIndices edges i).flatMap fun j =>
        [[symEdge j, symEdge j, symEdge j], [symVertex i, symVertex i, symDollar]]) ++
      [[symDollar], [symHash B i 0 6]]
  else
    [[symVertex i, symVertex i, symVertex i]] ++
      ((incEdgeIndices edges i).flatMap fun j =>
        [[symVertex i, symDollar, symEdge j], [symEdge j, symEdge j, symVertex i]]) ++
      [[symVertex i, symDollar, symDollar], [symHash B i 0 6]]

/-- Phrases for `∏_{i < n} R_i`. -/
private def phrasesR (n : ℕ) (edges : List (ℕ × ℕ)) (U : Finset ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun i => phrasesRFor edges U i

/-- Phrases for `∏_{j < m} S_j` (`2m` phrases). -/
private def phrasesS (edges : List (ℕ × ℕ)) : List (List ℕ) :=
  let B := edges.length + 1
  (List.range edges.length).flatMap fun j =>
    [[symDollar, symEdge j, symEdge j, symEdge j], [symHash B 0 j 7]]

/-- Complete explicit LZ-End parsing of `reductionWord NG` induced by a vertex cover `U`. -/
def coverParsing (NG : NormGraph) (U : Finset ℕ) : List (List ℕ) :=
  phrasesP NG.numVerts NG.edges ++ phrasesQ NG.edges ++
    phrasesR NG.numVerts NG.edges U ++ phrasesS NG.edges

/-! ### Flattening Identities -/

private theorem flatten_phrasesPFor (edges : List (ℕ × ℕ)) (i : ℕ) :
    (phrasesPFor edges i).flatten = (chunksPFor edges i).flatMap fun c => c.1 ++ [c.2] := by
  have hX : (phrasesPX edges i).flatten =
      ((incEdgeIndices edges i).map fun j =>
        ([symVertex i, symDollar, symEdge j], symHash (edges.length + 1) i j 3)).flatMap
          fun c => c.1 ++ [c.2] := by
    unfold phrasesPX
    induction incEdgeIndices edges i with
    | nil => rfl
    | cons j rest ih => simp [ih]
  have hY : (phrasesPY edges i).flatten =
      ((incEdgeIndices edges i).map fun j =>
        ([symEdge j, symEdge j, symVertex i], symHash (edges.length + 1) i j 4)).flatMap
          fun c => c.1 ++ [c.2] := by
    unfold phrasesPY
    induction incEdgeIndices edges i with
    | nil => rfl
    | cons j rest ih =>
      simp only [List.flatMap_cons, List.flatten_append, List.map_cons, ih]
      split_ifs <;> rfl
  rw [phrasesPFor, flatMap_chunksPFor, List.flatten_append, List.flatten_append, hX, hY]
  rfl

private theorem flatten_phrasesP (n : ℕ) (edges : List (ℕ × ℕ)) :
    (phrasesP n edges).flatten = (chunksP n edges).flatMap fun c => c.1 ++ [c.2] := by
  rw [phrasesP, flatMap_chunksP]
  induction List.range n with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.flatten_append, flatten_phrasesPFor, ih]

private theorem flatten_phrasesQ (edges : List (ℕ × ℕ)) :
    (phrasesQ edges).flatten = (chunksQ edges).flatMap fun c => c.1 ++ [c.2] := by
  rw [phrasesQ, flatMap_chunksQ]
  induction List.range edges.length with
  | nil => rfl
  | cons j rest ih => simp [ih]

private theorem flatten_phrasesRFor (edges : List (ℕ × ℕ)) (U : Finset ℕ) (i : ℕ) :
    (phrasesRFor edges U i).flatten = blockRBody edges i ++ [symHash (edges.length + 1) i 0 6] := by
  unfold phrasesRFor
  split_ifs
  · rw [← flatten_blockRBody_cover edges i]
    simp [List.flatten_append, List.append_assoc]
  · rw [← flatten_blockRBody_noncover edges i]
    simp [List.flatten_append, List.append_assoc]

private theorem flatten_phrasesR (n : ℕ) (edges : List (ℕ × ℕ)) (U : Finset ℕ) :
    (phrasesR n edges U).flatten = (chunksR n edges).flatMap fun c => c.1 ++ [c.2] := by
  rw [phrasesR, flatMap_chunksR]
  induction List.range n with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.flatten_append, flatten_phrasesRFor, ih]

private theorem flatten_phrasesS (edges : List (ℕ × ℕ)) :
    (phrasesS edges).flatten = (chunksS edges).flatMap fun c => c.1 ++ [c.2] := by
  rw [phrasesS, flatMap_chunksS]
  induction List.range edges.length with
  | nil => rfl
  | cons j rest ih => simp [ih]

private theorem flatten_coverParsing (NG : NormGraph) (U : Finset ℕ) :
    (coverParsing NG U).flatten = reductionWord NG := by
  rw [coverParsing, reductionWord_eq_append_parts, List.flatten_append, List.flatten_append,
    List.flatten_append, flatten_phrasesP, flatten_phrasesQ, flatten_phrasesR, flatten_phrasesS]

/-! ### Exact Length of `coverParsing NG U` -/

/-- Exact phrase count of `coverParsing NG U`: `13n + 22m + |U|`. -/
theorem length_coverParsing (NG : NormGraph) {U : Finset ℕ} (hU : ∀ v ∈ U, v < NG.numVerts) :
    (coverParsing NG U).length = 13 * NG.numVerts + 22 * NG.edges.length + U.card := by
  have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hsum_mul : ∀ (l : List ℕ) (c : ℕ) (f : ℕ → ℕ),
      (l.map fun x => c * f x).sum = c * (l.map f).sum := by
    intro l c f
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [Nat.mul_add]
  have hlenPFor : ∀ i, (phrasesPFor NG.edges i).length =
      10 + 6 * (incEdgeIndices NG.edges i).length + outDegreeCount NG.edges i := by
    intro i
    have hX : (phrasesPX NG.edges i).length = 3 * (incEdgeIndices NG.edges i).length := by
      unfold phrasesPX
      rw [List.length_flatMap]
      simp [List.map_const', Nat.mul_comm]
    have hY : (phrasesPY NG.edges i).length =
        3 * (incEdgeIndices NG.edges i).length + outDegreeCount NG.edges i := by
      unfold phrasesPY
      exact length_flatMap_incEdgeIndices_ite NG.edges i _ _ (fun _ => rfl) (fun _ => rfl)
    simp only [phrasesPFor, phrasesPHeader, List.length_append, List.length_cons, List.length_nil,
      hX, hY]
    omega
  have hlenP : (phrasesP NG.numVerts NG.edges).length =
      10 * NG.numVerts + 13 * NG.edges.length := by
    unfold phrasesP
    rw [List.length_flatMap]
    have hcongr : ((List.range NG.numVerts).map fun i => (phrasesPFor NG.edges i).length) =
        ((List.range NG.numVerts).map fun i =>
          (10 + 6 * (incEdgeIndices NG.edges i).length) + outDegreeCount NG.edges i) :=
      List.map_congr_left fun i _ => hlenPFor i
    rw [hcongr, hsum_add, hsum_add, hsum_mul, sum_length_incEdgeIndices NG, sum_outDegreeCount NG]
    simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    omega
  have hlenQ : (phrasesQ NG.edges).length = 3 * NG.edges.length := by
    unfold phrasesQ
    rw [List.length_flatMap]
    simp [List.map_const', Nat.mul_comm]
  have hlenR : (phrasesR NG.numVerts NG.edges U).length =
      3 * NG.numVerts + 4 * NG.edges.length + U.card := by
    unfold phrasesR
    rw [List.length_flatMap]
    have hRFor : ∀ i, (phrasesRFor NG.edges U i).length =
        (3 + 2 * (incEdgeIndices NG.edges i).length) + (decide (i ∈ U)).toNat := by
      intro i
      unfold phrasesRFor
      split_ifs with hi
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
          List.map_const', List.sum_replicate, smul_eq_mul, decide_eq_true hi, Bool.toNat_true]
        omega
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
          List.map_const', List.sum_replicate, smul_eq_mul, decide_eq_false hi, Bool.toNat_false]
        omega
    have hcongr : ((List.range NG.numVerts).map fun i => (phrasesRFor NG.edges U i).length) =
        ((List.range NG.numVerts).map fun i =>
          (3 + 2 * (incEdgeIndices NG.edges i).length) + (decide (i ∈ U)).toNat) :=
      List.map_congr_left fun i _ => hRFor i
    have hUsum : ((List.range NG.numVerts).map fun i => (decide (i ∈ U)).toNat).sum = U.card := by
      have hcount : ((List.range NG.numVerts).map fun i => (decide (i ∈ U)).toNat).sum =
          (List.range NG.numVerts).countP (fun i => decide (i ∈ U)) := by
        induction List.range NG.numVerts with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
          cases decide (a ∈ U) <;> simp [Nat.add_comm]
      rw [hcount, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      congr 1
      ext v
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hv => ⟨hU v hv, hv⟩⟩
    rw [hcongr, hsum_add, hsum_add, hsum_mul, sum_length_incEdgeIndices NG, hUsum]
    simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    omega
  have hlenS : (phrasesS NG.edges).length = 2 * NG.edges.length := by
    unfold phrasesS
    rw [List.length_flatMap]
    simp [List.map_const', Nat.mul_comm]
  simp only [coverParsing, List.length_append, hlenP, hlenQ, hlenR, hlenS]
  omega

/-! ### Validity of `coverParsing NG U` -/

/-- Helper: a symbol `symHash B i j tag` cannot appear in any chunk body or in any chunk with a
different `(i', j', tag')`. -/
private theorem hash_not_mem_flatMap_chunks {n : ℕ} {edges : List (ℕ × ℕ)}
    {cs : List (List ℕ × ℕ)} {h : ℕ}
    (hsub : ∀ c ∈ cs, c ∈ reductionChunks n edges)
    (hh_mod : h % 4 = 3)
    (hh_ne : ∀ c ∈ cs, c.2 ≠ h) :
    h ∉ cs.flatMap fun c => c.1 ++ [c.2] := by
  intro hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨c, hc_mem, h_in_c⟩ := hmem
  rw [List.mem_append, List.mem_singleton] at h_in_c
  rcases h_in_c with h_in_body | rfl
  · exact (chunks_body_no_hash n edges c (hsub c hc_mem)).2 h h_in_body hh_mod
  · exact hh_ne c hc_mem rfl

/-- Helper: `symHash B i j tag` is absent from any prefix of `reductionChunks` strictly preceding
its chunk. -/
private theorem hash_not_mem_prefix_chunks {n : ℕ} {edges : List (ℕ × ℕ)}
    {pre : List (List ℕ × ℕ)} {body : List ℕ} {h : ℕ}
    (heq : ∃ post, reductionChunks n edges = pre ++ (body, h) :: post) :
    h ∉ (pre.flatMap fun c => c.1 ++ [c.2]) ++ body := by
  obtain ⟨post, heq⟩ := heq
  have hsub_pre : ∀ c ∈ pre, c ∈ reductionChunks n edges := fun c hc => by
    rw [heq]; exact List.mem_append_left _ hc
  have hbh_in : (body, h) ∈ reductionChunks n edges := by
    rw [heq]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hh_mod : h % 4 = 3 := (chunks_body_no_hash n edges (body, h) hbh_in).1
  have hnd := nodup_reductionChunks_hashes n edges
  rw [heq, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hh_ne : ∀ c ∈ pre, c.2 ≠ h := fun c hc heqc =>
    hnd.2.2 c.2 (List.mem_map_of_mem hc) h (List.mem_cons_self ..) heqc
  rw [List.mem_append]
  rintro (hpre | hbody)
  · exact hash_not_mem_flatMap_chunks hsub_pre hh_mod hh_ne hpre
  · exact (chunks_body_no_hash n edges (body, h) hbh_in).2 h hbody hh_mod

/-- Validity and phrase-end ledger for `phrasesP n edges` up to prefix `k ≤ n`. -/
private theorem isLZEndParsing_phrasesP_prefix (NG : NormGraph) :
    ∀ k ≤ NG.numVerts,
      let qs := (List.range k).flatMap fun i => phrasesPFor NG.edges i
      IsLZEndParsing (((List.range k).flatMap fun i => chunksPFor NG.edges i).flatMap
          fun c => c.1 ++ [c.2]) qs ∧
      (0 < k → HasPhraseEnd qs [symDollar]) ∧
      (∀ i < k,
        HasPhraseEnd qs [symVertex i] ∧
        HasPhraseEnd qs [symVertex i, symVertex i] ∧
        HasPhraseEnd qs [symVertex i, symVertex i, symVertex i] ∧
        HasPhraseEnd qs [symVertex i, symDollar] ∧
        HasPhraseEnd qs [symVertex i, symVertex i, symDollar] ∧
        HasPhraseEnd qs [symVertex i, symDollar, symDollar] ∧
        (∀ j ∈ incEdgeIndices NG.edges i,
          HasPhraseEnd qs [symEdge j] ∧
          HasPhraseEnd qs [symVertex i, symDollar, symEdge j] ∧
          HasPhraseEnd qs [symEdge j, symEdge j] ∧
          HasPhraseEnd qs [symEdge j, symEdge j, symVertex i])) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨isLZEndParsing_nil, fun h => by omega, fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨hP_prev, hDollar_prev, hLed_prev⟩ := ih (by omega)
    set qs₀ := (List.range k).flatMap fun i => phrasesPFor NG.edges i
    set cs₀ := (List.range k).flatMap fun i => chunksPFor NG.edges i
    set w₀ := cs₀.flatMap fun c => c.1 ++ [c.2]
    set B := NG.edges.length + 1
    have hBpos : 0 < B := Nat.succ_pos _
    have hqs₀_flat : qs₀.flatten = w₀ := hP_prev.1
    have hnot_vk_w₀ : symVertex k ∉ w₀ := by
      intro hmem
      simp only [w₀, cs₀, List.mem_flatMap, List.mem_range] at hmem
      obtain ⟨c, ⟨i, hi, hc⟩, h_in⟩ := hmem
      exact symVertex_not_mem_chunksPFor_of_ne (by omega) hc h_in
    -- Build header step by step
    have h0_hash : symHash B k 0 0 ∉ w₀ ++ [symVertex k, symVertex k, symVertex k] :=
      hash_not_mem_prefix_chunks (reductionChunks_split_P_H0 (edges := NG.edges) hk)
    set qH0 := qs₀ ++ [[symVertex k], [symVertex k], [symVertex k], [symHash B k 0 0]]
    have hP_H0 : IsLZEndParsing
        (w₀ ++ [symVertex k, symVertex k, symVertex k, symHash B k 0 0]) qH0 := by
      have h1 := isLZEndParsing_append_singleton_of_leftmost hP_prev hnot_vk_w₀
      have hev1 : HasPhraseEnd (qs₀ ++ [[symVertex k]]) [symVertex k] :=
        HasPhraseEnd.of_append_suffix (by simp) ⟨qs₀.flatten, by simp [List.flatten_append]⟩
      have h2 := isLZEndParsing_append_singleton_of_end h1 (by simp) hev1
      have h3 := isLZEndParsing_append_singleton_of_end h2 (by simp) hev1.append_right
      have h4 := isLZEndParsing_append_singleton_of_leftmost h3
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h0_hash)
      simpa [qH0, List.append_assoc] using h4
    have hev_k1 : HasPhraseEnd qH0 [symVertex k] := by
      have h : HasPhraseEnd (qs₀ ++ [[symVertex k]]) [symVertex k] :=
        HasPhraseEnd.of_append_suffix (by simp) ⟨qs₀.flatten, by simp [List.flatten_append]⟩
      simpa [qH0, List.append_assoc] using
        h.append_right (rest := [[symVertex k], [symVertex k], [symHash B k 0 0]])
    have hev_k2 : HasPhraseEnd qH0 [symVertex k, symVertex k] := by
      have h : HasPhraseEnd (qs₀ ++ [[symVertex k], [symVertex k], [symVertex k]])
          [symVertex k, symVertex k] :=
        HasPhraseEnd.of_append_suffix (by simp)
          ⟨qs₀.flatten ++ [symVertex k], by simp [List.flatten_append, List.append_assoc]⟩
      simpa [qH0, List.append_assoc] using
        h.append_right (rest := [[symHash B k 0 0]])
    have hev_k3 : HasPhraseEnd qH0 [symVertex k, symVertex k, symVertex k] := by
      have h : HasPhraseEnd (qs₀ ++ [[symVertex k], [symVertex k], [symVertex k]])
          [symVertex k, symVertex k, symVertex k] :=
        HasPhraseEnd.of_append_suffix (by simp) ⟨qs₀.flatten, by simp [List.flatten_append]⟩
      simpa [qH0, List.append_assoc] using
        h.append_right (rest := [[symHash B k 0 0]])
    -- Header chunk 1: [v_k, v_k, $, #1]
    set qH1 := qH0 ++ [[symVertex k, symVertex k], [symDollar], [symHash B k 0 1]]
    have h1_hash : symHash B k 0 1 ∉
        (w₀ ++ [symVertex k, symVertex k, symVertex k, symHash B k 0 0]) ++
          [symVertex k, symVertex k, symDollar] := by
      have h := hash_not_mem_prefix_chunks (reductionChunks_split_P_H1 (edges := NG.edges) hk)
      simpa [w₀, cs₀, B, List.flatMap_append, List.append_assoc] using h
    have hP_H1 : IsLZEndParsing
        (w₀ ++ [symVertex k, symVertex k, symVertex k, symHash B k 0 0,
          symVertex k, symVertex k, symDollar, symHash B k 0 1]) qH1 := by
      have h1 := isLZEndParsing_append_singleton_of_end hP_H0 (by simp) hev_k2
      have h2 : IsLZEndParsing
          ((w₀ ++ [symVertex k, symVertex k, symVertex k, symHash B k 0 0]) ++
            [symVertex k, symVertex k] ++ [symDollar])
          ((qH0 ++ [[symVertex k, symVertex k]]) ++ [[symDollar]]) := by
        cases k with
        | zero =>
          refine isLZEndParsing_append_singleton_of_leftmost h1 ?_
          intro hmem
          simp [w₀, cs₀] at hmem
        | succ k' =>
          have hd' : HasPhraseEnd (qH0 ++ [[symVertex (k' + 1), symVertex (k' + 1)]]) [symDollar] :=
            (hDollar_prev (Nat.succ_pos k')).append_right.append_right
          exact isLZEndParsing_append_singleton_of_end h1 (by simp) hd'
      have h3 := isLZEndParsing_append_singleton_of_leftmost h2
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1_hash)
      simpa [qH1, List.append_assoc] using h3
    have hev_dollar : HasPhraseEnd qH1 [symDollar] := by
      have h : HasPhraseEnd (qH0 ++ [[symVertex k, symVertex k], [symDollar]]) [symDollar] :=
        HasPhraseEnd.of_append_suffix (by simp)
          ⟨qH0.flatten ++ [symVertex k, symVertex k],
            by simp [List.flatten_append, List.append_assoc]⟩
      simpa [qH1, List.append_assoc] using h.append_right (rest := [[symHash B k 0 1]])
    have hev_vk_d : HasPhraseEnd qH1 [symVertex k, symDollar] := by
      have h : HasPhraseEnd (qH0 ++ [[symVertex k, symVertex k], [symDollar]])
          [symVertex k, symDollar] :=
        HasPhraseEnd.of_append_suffix (by simp)
          ⟨qH0.flatten ++ [symVertex k], by simp [List.flatten_append, List.append_assoc]⟩
      simpa [qH1, List.append_assoc] using h.append_right (rest := [[symHash B k 0 1]])
    have hev_vk2_d : HasPhraseEnd qH1 [symVertex k, symVertex k, symDollar] := by
      have h : HasPhraseEnd (qH0 ++ [[symVertex k, symVertex k], [symDollar]])
          [symVertex k, symVertex k, symDollar] :=
        HasPhraseEnd.of_append_suffix (by simp) ⟨qH0.flatten, by simp [List.flatten_append]⟩
      simpa [qH1, List.append_assoc] using h.append_right (rest := [[symHash B k 0 1]])
    -- Header chunk 2: [v_k, $, $, #2]
    set qH2 := qH1 ++ [[symVertex k, symDollar], [symDollar], [symHash B k 0 2]]
    have h2_hash : symHash B k 0 2 ∉
        (w₀ ++ [symVertex k, symVertex k, symVertex k, symHash B k 0 0,
          symVertex k, symVertex k, symDollar, symHash B k 0 1]) ++
          [symVertex k, symDollar, symDollar] := by
      have h := hash_not_mem_prefix_chunks (reductionChunks_split_P_H2 (edges := NG.edges) hk)
      simpa [w₀, cs₀, B, List.flatMap_append, List.append_assoc] using h
    have hP_H2 : IsLZEndParsing
        (w₀ ++ [symVertex k, symVertex k, symVertex k, symHash B k 0 0,
          symVertex k, symVertex k, symDollar, symHash B k 0 1,
          symVertex k, symDollar, symDollar, symHash B k 0 2]) qH2 := by
      have h1 := isLZEndParsing_append_singleton_of_end hP_H1 (by simp) hev_vk_d
      have h2 := isLZEndParsing_append_singleton_of_end h1 (by simp) hev_dollar.append_right
      have h3 := isLZEndParsing_append_singleton_of_leftmost h2
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2_hash)
      simpa [qH2, List.append_assoc] using h3
    have hev_vk_dd : HasPhraseEnd qH2 [symVertex k, symDollar, symDollar] := by
      have h : HasPhraseEnd (qH1 ++ [[symVertex k, symDollar], [symDollar]])
          [symVertex k, symDollar, symDollar] :=
        HasPhraseEnd.of_append_suffix (by simp) ⟨qH1.flatten, by simp [List.flatten_append]⟩
      simpa [qH2, List.append_assoc] using h.append_right (rest := [[symHash B k 0 2]])
    have hqH2_eq : qH2 = qs₀ ++ phrasesPHeader B k := by
      simp [qH2, qH1, qH0, phrasesPHeader, List.append_assoc]
    -- X_k loop: fold over `incEdgeIndices NG.edges k`
    set incK := incEdgeIndices NG.edges k
    have hX_ind : ∀ m ≤ incK.length,
        let qsX := qH2 ++ ((incK.take m).flatMap fun j =>
          [[symVertex k, symDollar], [symEdge j], [symHash B k j 3]])
        let wX := (cs₀ ++ [([symVertex k, symVertex k, symVertex k], symHash B k 0 0),
            ([symVertex k, symVertex k, symDollar], symHash B k 0 1),
            ([symVertex k, symDollar, symDollar], symHash B k 0 2)] ++
            ((incK.take m).map fun j =>
              ([symVertex k, symDollar, symEdge j], symHash B k j 3))).flatMap
              fun c => c.1 ++ [c.2]
        IsLZEndParsing wX qsX ∧
        ∀ j ∈ incK.take m,
          HasPhraseEnd qsX [symEdge j] ∧ HasPhraseEnd qsX [symVertex k, symDollar, symEdge j] := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨?_, fun j hj => by simp at hj⟩
        simpa [w₀, List.flatMap_append, List.append_assoc] using hP_H2
      | succ m ihX =>
        obtain ⟨hPX_prev, hLedX_prev⟩ := ihX (by omega)
        set j := incK[m]'(by omega)
        have hj_mem : j ∈ incK := List.getElem_mem (by omega)
        have htake_succ : incK.take (m + 1) = incK.take m ++ [j] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
        set preX := cs₀ ++ [([symVertex k, symVertex k, symVertex k], symHash B k 0 0),
            ([symVertex k, symVertex k, symDollar], symHash B k 0 1),
            ([symVertex k, symDollar, symDollar], symHash B k 0 2)] ++
            ((incK.take m).map fun j' => ([symVertex k, symDollar, symEdge j'], symHash B k j' 3))
        set qsX_prev := qH2 ++ ((incK.take m).flatMap fun j' =>
          [[symVertex k, symDollar], [symEdge j'], [symHash B k j' 3]])
        have hstep1 : IsLZEndParsing
            ((preX.flatMap fun c => c.1 ++ [c.2]) ++ [symVertex k, symDollar])
            (qsX_prev ++ [[symVertex k, symDollar]]) := by
          have hv : HasPhraseEnd qsX_prev [symVertex k, symDollar] :=
            (hev_vk_d.append_right (rest := [[symVertex k, symDollar], [symDollar],
              [symHash B k 0 2]])).append_right
          exact isLZEndParsing_append_singleton_of_end hPX_prev (by simp) hv
        have hstep2 : IsLZEndParsing
            (((preX.flatMap fun c => c.1 ++ [c.2]) ++ [symVertex k, symDollar]) ++ [symEdge j])
            ((qsX_prev ++ [[symVertex k, symDollar]]) ++ [[symEdge j]]) := by
          obtain ⟨hj_lt, hj_inc⟩ := mem_incEdgeIndices_iff.mp hj_mem
          have hj_ord := NG.edges_lt (NG.edges[j]'hj_lt) (List.getElem_mem hj_lt)
          by_cases hfirst : (NG.edges[j]'hj_lt).1 = k
          · refine isLZEndParsing_append_singleton_of_leftmost hstep1 ?_
            intro hmem
            rw [List.mem_append] at hmem
            rcases hmem with hpre_mem | hpair_mem
            · rw [List.mem_flatMap] at hpre_mem
              obtain ⟨c, hc_mem, he_in⟩ := hpre_mem
              simp only [preX, cs₀, List.mem_append, List.mem_flatMap, List.mem_range,
                List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc_mem
              rcases hc_mem with (⟨i, hi, hc⟩ | (rfl | rfl | rfl)) | ⟨j', hj', rfl⟩
              · have hj_in_i := symEdge_mem_chunksPFor_imp hc he_in
                obtain ⟨_, hinc'⟩ := mem_incEdgeIndices_iff.mp hj_in_i
                omega
              · simp at he_in
              · simp at he_in
              · simp at he_in
              · have hjj : j = j' := by simpa using he_in
                subst hjj
                obtain ⟨u, hu_len, hu_eq⟩ := List.mem_iff_getElem.mp hj'
                have hu_lt : u < m := by rw [List.length_take] at hu_len; omega
                rw [List.getElem_take] at hu_eq
                have hnd : incK.Nodup := nodup_incEdgeIndices NG.edges k
                have hum : u = m := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
                  (a₁ := ⟨u, by omega⟩) (a₂ := ⟨m, by omega⟩) hu_eq)
                omega
            · simp at hpair_mem
          · have hsecond : (NG.edges[j]'hj_lt).2 = k := by
              rcases hj_inc with h1 | h2
              · exact absurd h1 hfirst
              · exact h2
            set a := (NG.edges[j]'hj_lt).1
            have ha_lt : a < k := by omega
            have hj_in_a : j ∈ incEdgeIndices NG.edges a :=
              mem_incEdgeIndices_iff.mpr ⟨hj_lt, Or.inl rfl⟩
            have he_end0 : HasPhraseEnd qs₀ [symEdge j] :=
              ((hLed_prev a ha_lt).2.2.2.2.2.2 j hj_in_a).1
            have he_end : HasPhraseEnd (qsX_prev ++ [[symVertex k, symDollar]]) [symEdge j] := by
              have h1 : HasPhraseEnd qH2 [symEdge j] := by
                rw [hqH2_eq]; exact he_end0.append_right
              exact h1.append_right.append_right
            exact isLZEndParsing_append_singleton_of_end hstep1 (by simp) he_end
        have hhash_x : symHash B k j 3 ∉
            (preX.flatMap fun c => c.1 ++ [c.2]) ++ [symVertex k, symDollar, symEdge j] :=
          hash_not_mem_prefix_chunks
            (reductionChunks_split_P_X (edges := NG.edges) hk (by omega : m < incK.length))
        have hstep3 := isLZEndParsing_append_singleton_of_leftmost hstep2
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hhash_x)
        refine ⟨?_, ?_⟩
        · simpa [htake_succ, preX, qsX_prev, List.flatMap_append, List.map_append,
            List.append_assoc] using hstep3
        · intro j' hj'
          rw [htake_succ, List.mem_append, List.mem_singleton] at hj'
          rcases hj' with hprev | rfl
          · obtain ⟨he1, he2⟩ := hLedX_prev j' hprev
            refine ⟨?_, ?_⟩
            · simpa [htake_succ, qsX_prev, List.flatMap_append, List.append_assoc] using
                he1.append_right
                  (rest := [[symVertex k, symDollar], [symEdge j], [symHash B k j 3]])
            · simpa [htake_succ, qsX_prev, List.flatMap_append, List.append_assoc] using
                he2.append_right
                  (rest := [[symVertex k, symDollar], [symEdge j], [symHash B k j 3]])
          · have h1 : HasPhraseEnd (qsX_prev ++ [[symVertex k, symDollar], [symEdge j]])
                [symEdge j] :=
              HasPhraseEnd.of_append_suffix (by simp)
                ⟨qsX_prev.flatten ++ [symVertex k, symDollar],
                  by simp [List.flatten_append, List.append_assoc]⟩
            have h2 : HasPhraseEnd (qsX_prev ++ [[symVertex k, symDollar], [symEdge j]])
                [symVertex k, symDollar, symEdge j] :=
              HasPhraseEnd.of_append_suffix (by simp)
                ⟨qsX_prev.flatten, by simp [List.flatten_append]⟩
            refine ⟨?_, ?_⟩
            · simpa [htake_succ, qsX_prev, List.flatMap_append, List.append_assoc] using
                h1.append_right (rest := [[symHash B k j 3]])
            · simpa [htake_succ, qsX_prev, List.flatMap_append, List.append_assoc] using
                h2.append_right (rest := [[symHash B k j 3]])
    obtain ⟨hPX_full, hLedX_full⟩ := hX_ind incK.length (le_refl _)
    rw [List.take_length] at hPX_full hLedX_full
    set qsX := qH2 ++ phrasesPX NG.edges k
    have hqsX_eq : qH2 ++ (incK.flatMap fun j =>
        [[symVertex k, symDollar], [symEdge j], [symHash B k j 3]]) = qsX := rfl
    rw [hqsX_eq] at hPX_full hLedX_full
    -- Y_k loop: fold over `incK`
    set csX := cs₀ ++ [([symVertex k, symVertex k, symVertex k], symHash B k 0 0),
        ([symVertex k, symVertex k, symDollar], symHash B k 0 1),
        ([symVertex k, symDollar, symDollar], symHash B k 0 2)] ++
        (incK.map fun j => ([symVertex k, symDollar, symEdge j], symHash B k j 3))
    have hY_ind : ∀ m ≤ incK.length,
        let qsY := qsX ++ ((incK.take m).flatMap fun j =>
          if (NG.edges.getD j (0, 0)).1 = k then
            [[symEdge j], [symEdge j], [symVertex k], [symHash B k j 4]]
          else
            [[symEdge j, symEdge j], [symVertex k], [symHash B k j 4]])
        let wY := (csX ++ ((incK.take m).map fun j =>
            ([symEdge j, symEdge j, symVertex k], symHash B k j 4))).flatMap
              fun c => c.1 ++ [c.2]
        IsLZEndParsing wY qsY ∧
        ∀ j ∈ incK.take m,
          HasPhraseEnd qsY [symEdge j, symEdge j] ∧
          HasPhraseEnd qsY [symEdge j, symEdge j, symVertex k] := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨?_, fun j hj => by simp at hj⟩
        simpa [csX] using hPX_full
      | succ m ihY =>
        obtain ⟨hPY_prev, hLedY_prev⟩ := ihY (by omega)
        set j := incK[m]'(by omega)
        have hj_mem : j ∈ incK := List.getElem_mem (by omega)
        have htake_succ : incK.take (m + 1) = incK.take m ++ [j] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
        set preY := csX ++ ((incK.take m).map fun j' =>
          ([symEdge j', symEdge j', symVertex k], symHash B k j' 4))
        set qsY_prev := qsX ++ ((incK.take m).flatMap fun j' =>
          if (NG.edges.getD j' (0, 0)).1 = k then
            [[symEdge j'], [symEdge j'], [symVertex k], [symHash B k j' 4]]
          else
            [[symEdge j', symEdge j'], [symVertex k], [symHash B k j' 4]])
        have hhash_y : symHash B k j 4 ∉
            (preY.flatMap fun c => c.1 ++ [c.2]) ++ [symEdge j, symEdge j, symVertex k] :=
          hash_not_mem_prefix_chunks
            (reductionChunks_split_P_Y (edges := NG.edges) hk (by omega : m < incK.length))
        have hvk_end : HasPhraseEnd qsY_prev [symVertex k] := by
          have h1 : HasPhraseEnd qH2 [symVertex k] := by
            have h0 := hev_k1.append_right (rest := [[symVertex k, symVertex k], [symDollar],
              [symHash B k 0 1], [symVertex k, symDollar], [symDollar], [symHash B k 0 2]])
            simpa [qH2, qH1, List.append_assoc] using h0
          exact h1.append_right.append_right
        have hej_end : HasPhraseEnd qsY_prev [symEdge j] := (hLedX_full j hj_mem).1.append_right
        by_cases hfirst : (NG.edges.getD j (0, 0)).1 = k
        · have h1 := isLZEndParsing_append_singleton_of_end hPY_prev (by simp) hej_end
          have h2 := isLZEndParsing_append_singleton_of_end h1 (by simp) hej_end.append_right
          have h3 := isLZEndParsing_append_singleton_of_end h2 (by simp)
            hvk_end.append_right.append_right
          have h4 := isLZEndParsing_append_singleton_of_leftmost h3
            (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hhash_y)
          have hqY_next : qsX ++ ((incK.take (m + 1)).flatMap fun j' =>
              if (NG.edges.getD j' (0, 0)).1 = k then
                [[symEdge j'], [symEdge j'], [symVertex k], [symHash B k j' 4]]
              else
                [[symEdge j', symEdge j'], [symVertex k], [symHash B k j' 4]]) =
              qsY_prev ++ [[symEdge j], [symEdge j], [symVertex k], [symHash B k j 4]] := by
            simp only [htake_succ, qsY_prev, List.flatMap_append, List.flatMap_singleton,
              hfirst, ↓reduceIte, List.append_assoc]
          have hwY_next : (csX ++ ((incK.take (m + 1)).map fun j' =>
              ([symEdge j', symEdge j', symVertex k], symHash B k j' 4))).flatMap
              (fun c => c.1 ++ [c.2]) =
              (preY.flatMap fun c => c.1 ++ [c.2]) ++
                [symEdge j, symEdge j, symVertex k, symHash B k j 4] := by
            simp only [htake_succ, preY, List.map_append, List.map_singleton, List.flatMap_append,
              List.flatMap_singleton, List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨?_, ?_⟩
          · rw [hqY_next, hwY_next]
            simpa [List.append_assoc] using h4
          · intro j' hj'
            rw [hqY_next]
            rw [htake_succ, List.mem_append, List.mem_singleton] at hj'
            rcases hj' with hprev | rfl
            · obtain ⟨h1', h2'⟩ := hLedY_prev j' hprev
              exact ⟨h1'.append_right, h2'.append_right⟩
            · have he2 : HasPhraseEnd (qsY_prev ++ [[symEdge j], [symEdge j]])
                  [symEdge j, symEdge j] :=
                HasPhraseEnd.of_append_suffix (by simp)
                  ⟨qsY_prev.flatten, by simp [List.flatten_append]⟩
              have he3 : HasPhraseEnd (qsY_prev ++ [[symEdge j], [symEdge j], [symVertex k]])
                  [symEdge j, symEdge j, symVertex k] :=
                HasPhraseEnd.of_append_suffix (by simp)
                  ⟨qsY_prev.flatten, by simp [List.flatten_append]⟩
              refine ⟨?_, ?_⟩
              · simpa [List.append_assoc] using
                  he2.append_right (rest := [[symVertex k], [symHash B k j 4]])
              · simpa [List.append_assoc] using
                  he3.append_right (rest := [[symHash B k j 4]])
        · obtain ⟨hj_lt, hj_inc⟩ := mem_incEdgeIndices_iff.mp hj_mem
          rw [List.getD_eq_getElem _ _ hj_lt] at hfirst
          have hj_ord := NG.edges_lt (NG.edges[j]'hj_lt) (List.getElem_mem hj_lt)
          have hsecond : (NG.edges[j]'hj_lt).2 = k := by
            rcases hj_inc with h1 | h2
            · exact absurd h1 hfirst
            · exact h2
          set a := (NG.edges[j]'hj_lt).1
          have ha_lt : a < k := by omega
          have hj_in_a : j ∈ incEdgeIndices NG.edges a :=
            mem_incEdgeIndices_iff.mpr ⟨hj_lt, Or.inl rfl⟩
          have he2_end : HasPhraseEnd qsY_prev [symEdge j, symEdge j] := by
            have h0 : HasPhraseEnd qs₀ [symEdge j, symEdge j] :=
              ((hLed_prev a ha_lt).2.2.2.2.2.2 j hj_in_a).2.2.1
            have h1 : HasPhraseEnd qH2 [symEdge j, symEdge j] := by
              rw [hqH2_eq]; exact h0.append_right
            exact h1.append_right.append_right
          have h1 := isLZEndParsing_append_singleton_of_end hPY_prev (by simp) he2_end
          have h2 := isLZEndParsing_append_singleton_of_end h1 (by simp) hvk_end.append_right
          have h3 := isLZEndParsing_append_singleton_of_leftmost h2
            (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hhash_y)
          have hfirst' : (NG.edges.getD j (0, 0)).1 ≠ k := by
            rwa [List.getD_eq_getElem _ _ hj_lt]
          have hqY_next : qsX ++ ((incK.take (m + 1)).flatMap fun j' =>
              if (NG.edges.getD j' (0, 0)).1 = k then
                [[symEdge j'], [symEdge j'], [symVertex k], [symHash B k j' 4]]
              else
                [[symEdge j', symEdge j'], [symVertex k], [symHash B k j' 4]]) =
              qsY_prev ++ [[symEdge j, symEdge j], [symVertex k], [symHash B k j 4]] := by
            simp only [htake_succ, qsY_prev, List.flatMap_append, List.flatMap_singleton,
              hfirst', ↓reduceIte, List.append_assoc]
          have hwY_next : (csX ++ ((incK.take (m + 1)).map fun j' =>
              ([symEdge j', symEdge j', symVertex k], symHash B k j' 4))).flatMap
              (fun c => c.1 ++ [c.2]) =
              (preY.flatMap fun c => c.1 ++ [c.2]) ++
                [symEdge j, symEdge j, symVertex k, symHash B k j 4] := by
            simp only [htake_succ, preY, List.map_append, List.map_singleton, List.flatMap_append,
              List.flatMap_singleton, List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨?_, ?_⟩
          · rw [hqY_next, hwY_next]
            simpa [List.append_assoc] using h3
          · intro j' hj'
            rw [hqY_next]
            rw [htake_succ, List.mem_append, List.mem_singleton] at hj'
            rcases hj' with hprev | rfl
            · obtain ⟨h1', h2'⟩ := hLedY_prev j' hprev
              exact ⟨h1'.append_right, h2'.append_right⟩
            · have he2 : HasPhraseEnd (qsY_prev ++ [[symEdge j, symEdge j]])
                  [symEdge j, symEdge j] :=
                HasPhraseEnd.of_append_suffix (by simp)
                  ⟨qsY_prev.flatten, by simp [List.flatten_append]⟩
              have he3 : HasPhraseEnd (qsY_prev ++ [[symEdge j, symEdge j], [symVertex k]])
                  [symEdge j, symEdge j, symVertex k] :=
                HasPhraseEnd.of_append_suffix (by simp)
                  ⟨qsY_prev.flatten, by simp [List.flatten_append]⟩
              refine ⟨?_, ?_⟩
              · simpa [List.append_assoc] using
                  he2.append_right (rest := [[symVertex k], [symHash B k j 4]])
              · simpa [List.append_assoc] using
                  he3.append_right (rest := [[symHash B k j 4]])
    obtain ⟨hPY_full, hLedY_full⟩ := hY_ind incK.length (le_refl _)
    rw [List.take_length] at hPY_full hLedY_full
    have hqs_eq : (List.range (k + 1)).flatMap (fun i => phrasesPFor NG.edges i) =
        qsX ++ phrasesPY NG.edges k := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      change qs₀ ++ phrasesPFor NG.edges k = qsX ++ phrasesPY NG.edges k
      rw [phrasesPFor]
      simp only [qsX, hqH2_eq, List.append_assoc, B]
    have hcs_eq : (List.range (k + 1)).flatMap (fun i => chunksPFor NG.edges i) =
        csX ++ (incK.map fun j => ([symEdge j, symEdge j, symVertex k], symHash B k j 4)) :=
      chunksP_succ_flatMap k NG.edges
    rw [hqs_eq, hcs_eq]
    refine ⟨hPY_full, ?_, ?_⟩
    · intro _
      have h1 : HasPhraseEnd qH2 [symDollar] :=
        hev_dollar.append_right (rest := [[symVertex k, symDollar], [symDollar], [symHash B k 0 2]])
      exact h1.append_right.append_right
    · intro i hi
      by_cases hik : i < k
      · obtain ⟨h1, h2, h3, h4, h5, h6, hinc⟩ := hLed_prev i hik
        have hlift : ∀ {s : List ℕ}, HasPhraseEnd qs₀ s →
            HasPhraseEnd (qsX ++ phrasesPY NG.edges k) s :=
          fun {s} h => by
            have h' : HasPhraseEnd qH2 s := by rw [hqH2_eq]; exact h.append_right
            exact h'.append_right.append_right
        exact ⟨hlift h1, hlift h2, hlift h3, hlift h4, hlift h5, hlift h6, fun j hj =>
          ⟨hlift (hinc j hj).1, hlift (hinc j hj).2.1, hlift (hinc j hj).2.2.1,
            hlift (hinc j hj).2.2.2⟩⟩
      · have heq : i = k := by omega
        subst heq
        have hliftH0 : ∀ {s : List ℕ}, HasPhraseEnd qH0 s →
            HasPhraseEnd (qsX ++ phrasesPY NG.edges i) s :=
          fun {s} h => by
            have h1 : HasPhraseEnd qH1 s := h.append_right
            have h2 : HasPhraseEnd qH2 s := h1.append_right
            exact h2.append_right.append_right
        have hliftH1 : ∀ {s : List ℕ}, HasPhraseEnd qH1 s →
            HasPhraseEnd (qsX ++ phrasesPY NG.edges i) s :=
          fun {s} h => (h.append_right (rest := [[symVertex i, symDollar], [symDollar],
            [symHash B i 0 2]])).append_right.append_right
        exact ⟨hliftH0 hev_k1, hliftH0 hev_k2, hliftH0 hev_k3, hliftH1 hev_vk_d, hliftH1 hev_vk2_d,
          hev_vk_dd.append_right.append_right, fun j hj =>
          ⟨(hLedX_full j hj).1.append_right, (hLedX_full j hj).2.append_right,
            (hLedY_full j hj).1, (hLedY_full j hj).2⟩⟩

/-- `coverParsing NG U` is a valid LZ-End parsing of `reductionWord NG` for any vertex cover `U`. -/
theorem isLZEndParsing_coverParsing (NG : NormGraph) {U : Finset ℕ}
    (hU : IsNormVertexCover NG U) :
    IsLZEndParsing (reductionWord NG) (coverParsing NG U) := by
  obtain ⟨hP, hDollarP, hLedP⟩ := isLZEndParsing_phrasesP_prefix NG NG.numVerts (le_refl _)
  set qsP := phrasesP NG.numVerts NG.edges
  set csP := chunksP NG.numVerts NG.edges
  set B := NG.edges.length + 1
  -- Phase 2: Q-part
  have hQ_ind : ∀ m ≤ NG.edges.length,
      let qsPQ := qsP ++ ((List.range m).flatMap fun j =>
        [[symEdge j, symEdge j], [symEdge j], [symHash B 0 j 5]])
      let csPQ := csP ++ ((List.range m).map fun j =>
        ([symEdge j, symEdge j, symEdge j], symHash B 0 j 5))
      IsLZEndParsing (csPQ.flatMap fun c => c.1 ++ [c.2]) qsPQ ∧
      ∀ j < m, HasPhraseEnd qsPQ [symEdge j, symEdge j, symEdge j] := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨?_, fun j hj => by omega⟩
      simp only [List.range_zero, List.map_nil, List.flatMap_nil, List.append_nil]
      exact hP
    | succ m ihQ =>
      obtain ⟨hPQ_prev, hLedQ_prev⟩ := ihQ (by omega)
      set csPQ_prev := csP ++ ((List.range m).map fun j =>
        ([symEdge j, symEdge j, symEdge j], symHash B 0 j 5))
      set qsPQ_prev := qsP ++ ((List.range m).flatMap fun j =>
        [[symEdge j, symEdge j], [symEdge j], [symHash B 0 j 5]])
      have hm_lt : m < NG.edges.length := by omega
      have hord := NG.edges_lt (NG.edges[m]'hm_lt) (List.getElem_mem hm_lt)
      set a := (NG.edges[m]'hm_lt).1
      have ha_lt : a < NG.numVerts := Nat.lt_trans hord.1 hord.2
      have hm_in_a : m ∈ incEdgeIndices NG.edges a :=
        mem_incEdgeIndices_iff.mpr ⟨hm_lt, Or.inl rfl⟩
      have he1 : HasPhraseEnd qsPQ_prev [symEdge m] :=
        ((hLedP a ha_lt).2.2.2.2.2.2 m hm_in_a).1.append_right
      have he2 : HasPhraseEnd qsPQ_prev [symEdge m, symEdge m] :=
        ((hLedP a ha_lt).2.2.2.2.2.2 m hm_in_a).2.2.1.append_right
      have h1 := isLZEndParsing_append_singleton_of_end hPQ_prev (by simp) he2
      have h2 := isLZEndParsing_append_singleton_of_end h1 (by simp) he1.append_right
      have hhash : symHash B 0 m 5 ∉
          (csPQ_prev.flatMap fun c => c.1 ++ [c.2]) ++ [symEdge m, symEdge m, symEdge m] :=
        hash_not_mem_prefix_chunks (reductionChunks_split_Q (n := NG.numVerts) hm_lt)
      have h3 := isLZEndParsing_append_singleton_of_leftmost h2
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hhash)
      refine ⟨?_, ?_⟩
      · simpa [csPQ_prev, qsPQ_prev, List.range_succ, List.flatMap_append, List.map_append,
          List.append_assoc] using h3
      · intro j hj
        by_cases hjm : j < m
        · simpa [qsPQ_prev, List.range_succ, List.flatMap_append, List.append_assoc] using
            (hLedQ_prev j hjm).append_right
              (rest := [[symEdge m, symEdge m], [symEdge m], [symHash B 0 m 5]])
        · have heq : j = m := by omega
          subst heq
          have he3 : HasPhraseEnd (qsPQ_prev ++ [[symEdge j, symEdge j], [symEdge j]])
              [symEdge j, symEdge j, symEdge j] :=
            HasPhraseEnd.of_append_suffix (by simp)
              ⟨qsPQ_prev.flatten, by simp [List.flatten_append]⟩
          simpa [qsPQ_prev, List.range_succ, List.flatMap_append, List.append_assoc] using
            he3.append_right (rest := [[symHash B 0 j 5]])
  obtain ⟨hPQ, hLedQ⟩ := hQ_ind NG.edges.length (le_refl _)
  set qsPQ := qsP ++ phrasesQ NG.edges
  set csPQ := csP ++ chunksQ NG.edges
  -- Phase 3: R-part
  have hR_ind : ∀ k ≤ NG.numVerts,
      let qsPQR := qsPQ ++ ((List.range k).flatMap fun i => phrasesRFor NG.edges U i)
      let csPQR := csPQ ++ ((List.range k).map fun i => (blockRBody NG.edges i, symHash B i 0 6))
      IsLZEndParsing (csPQR.flatMap fun c => c.1 ++ [c.2]) qsPQR ∧
      ∀ i < k, i ∈ U → ∀ j ∈ incEdgeIndices NG.edges i,
        HasPhraseEnd qsPQR [symDollar, symEdge j, symEdge j, symEdge j] := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, fun i hi => by omega⟩
      simp only [List.range_zero, List.map_nil, List.flatMap_nil, List.append_nil]
      exact hPQ
    | succ k ihR =>
      obtain ⟨hPQR_prev, hLedR_prev⟩ := ihR (by omega)
      set csPQR_prev := csPQ ++
        ((List.range k).map fun i => (blockRBody NG.edges i, symHash B i 0 6))
      set qsPQR_prev := qsPQ ++ ((List.range k).flatMap fun i => phrasesRFor NG.edges U i)
      have hk_lt : k < NG.numVerts := by omega
      have hliftP : ∀ {s}, HasPhraseEnd qsP s → HasPhraseEnd qsPQR_prev s := fun {s} h =>
        (h.append_right (rest := phrasesQ NG.edges)).append_right
      have hliftQ : ∀ {s}, HasPhraseEnd qsPQ s → HasPhraseEnd qsPQR_prev s := fun {s} h =>
        h.append_right
      have hhash_r : symHash B k 0 6 ∉
          (csPQR_prev.flatMap fun c => c.1 ++ [c.2]) ++ blockRBody NG.edges k :=
        hash_not_mem_prefix_chunks (reductionChunks_split_R (edges := NG.edges) hk_lt)
      have hbody_flat : (phrasesRFor NG.edges U k).flatten =
          blockRBody NG.edges k ++ [symHash B k 0 6] := flatten_phrasesRFor NG.edges U k
      by_cases hkU : k ∈ U
      · set bodyPs := [[symVertex k, symVertex k], [symVertex k, symVertex k, symDollar]] ++
            ((incEdgeIndices NG.edges k).flatMap fun j =>
              [[symEdge j, symEdge j, symEdge j], [symVertex k, symVertex k, symDollar]]) ++
            [[symDollar]]
        have hrf : phrasesRFor NG.edges U k = bodyPs ++ [[symHash B k 0 6]] := by
          simp only [phrasesRFor, hkU, ↓reduceIte, bodyPs, List.append_assoc, List.cons_append,
            List.nil_append]
          rfl
        have hbody_eq : bodyPs.flatten = blockRBody NG.edges k := by
          have h1 := hbody_flat
          rw [hrf, List.flatten_append, List.flatten_singleton] at h1
          exact List.append_cancel_right h1
        have hbody_valid : IsLZEndParsing
            ((csPQR_prev.flatMap fun c => c.1 ++ [c.2]) ++ bodyPs.flatten)
            (qsPQR_prev ++ bodyPs) := by
          refine isLZEndParsing_append_of_each_end hPQR_prev ?_ ?_
          · intro p hp
            simp only [bodyPs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_flatMap] at hp
            rcases hp with ((rfl | rfl) | ⟨j, _, rfl | rfl⟩) | rfl <;> simp
          · intro p hp
            simp only [bodyPs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_flatMap] at hp
            rcases hp with ((rfl | rfl) | ⟨j, hj, rfl | rfl⟩) | rfl
            · exact hliftP (hLedP k hk_lt).2.1
            · exact hliftP (hLedP k hk_lt).2.2.2.2.1
            · exact hliftQ (hLedQ j (mem_incEdgeIndices_iff.mp hj).1)
            · exact hliftP (hLedP k hk_lt).2.2.2.2.1
            · exact hliftP (hDollarP (by omega))
        have hfull := isLZEndParsing_append_singleton_of_leftmost hbody_valid
          (by rwa [hbody_eq])
        refine ⟨?_, ?_⟩
        · simpa [csPQR_prev, qsPQR_prev, hrf, hbody_eq, List.range_succ, List.flatMap_append,
            List.map_append, List.append_assoc] using hfull
        · intro i hi hiU j hj
          by_cases hik : i < k
          · simpa [qsPQR_prev, List.range_succ, List.flatMap_append, List.append_assoc] using
              (hLedR_prev i hik hiU j hj).append_right (rest := phrasesRFor NG.edges U k)
          · have heq : i = k := by omega
            subst heq
            obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hj
            set preB := [[symVertex i, symVertex i], [symVertex i, symVertex i, symDollar]] ++
              (l₁.flatMap fun j' =>
                [[symEdge j', symEdge j', symEdge j'], [symVertex i, symVertex i, symDollar]]) ++
              [[symEdge j, symEdge j, symEdge j]]
            set postB := [[symVertex i, symVertex i, symDollar]] ++
              (l₂.flatMap fun j' =>
                [[symEdge j', symEdge j', symEdge j'], [symVertex i, symVertex i, symDollar]]) ++
              [[symDollar], [symHash B i 0 6]]
            have hsplitR : phrasesRFor NG.edges U i = preB ++ postB := by
              simp only [phrasesRFor, hkU, ↓reduceIte, hl, List.flatMap_append, List.flatMap_cons,
                preB, postB, List.append_assoc, List.cons_append, List.nil_append]
              rfl
            have hdol_suf : [symDollar] <:+
                ([[symVertex i, symVertex i], [symVertex i, symVertex i, symDollar]] ++
                  (l₁.flatMap fun j' =>
                    [[symEdge j', symEdge j', symEdge j'],
                      [symVertex i, symVertex i, symDollar]])).flatten := by
              cases hrev : l₁.reverse with
              | nil =>
                have hl1 : l₁ = [] := List.reverse_eq_nil_iff.mp hrev
                rw [hl1]
                exact ⟨[symVertex i, symVertex i, symVertex i, symVertex i], by simp⟩
              | cons j_last rest_rev =>
                have hl1 : l₁ = rest_rev.reverse ++ [j_last] := by
                  have := congrArg List.reverse hrev
                  simpa using this
                rw [hl1]
                refine ⟨([symVertex i, symVertex i, symVertex i, symVertex i, symDollar] ++
                  (rest_rev.reverse.flatMap fun j' =>
                    [[symEdge j', symEdge j', symEdge j'],
                      [symVertex i, symVertex i, symDollar]]).flatten) ++
                  [symEdge j_last, symEdge j_last, symEdge j_last, symVertex i, symVertex i], ?_⟩
                simp [List.flatten_append, List.append_assoc]
            obtain ⟨u_pre, hu_pre⟩ := hdol_suf
            have hpreB_suf : [symDollar, symEdge j, symEdge j, symEdge j] <:+
                (qsPQR_prev ++ preB).flatten := by
              refine ⟨qsPQR_prev.flatten ++ u_pre, ?_⟩
              have hu' : ([[symVertex i, symVertex i], [symVertex i, symVertex i, symDollar]] ++
                  (l₁.flatMap fun j' =>
                    [[symEdge j', symEdge j', symEdge j'],
                      [symVertex i, symVertex i, symDollar]])).flatten =
                  u_pre ++ [symDollar] := hu_pre.symm
              calc (qsPQR_prev.flatten ++ u_pre) ++ [symDollar, symEdge j, symEdge j, symEdge j]
                  = qsPQR_prev.flatten ++ (u_pre ++ [symDollar]) ++
                      [symEdge j, symEdge j, symEdge j] := by simp [List.append_assoc]
                _ = qsPQR_prev.flatten ++
                      ([[symVertex i, symVertex i], [symVertex i, symVertex i, symDollar]] ++
                        (l₁.flatMap fun j' =>
                          [[symEdge j', symEdge j', symEdge j'],
                            [symVertex i, symVertex i, symDollar]])).flatten ++
                      [symEdge j, symEdge j, symEdge j] := by rw [hu']
                _ = (qsPQR_prev ++ preB).flatten := by
                      simp [preB, List.flatten_append, List.append_assoc]
            have hend : HasPhraseEnd (qsPQR_prev ++ preB)
                [symDollar, symEdge j, symEdge j, symEdge j] :=
              HasPhraseEnd.of_append_suffix (by simp [preB]) hpreB_suf
            simpa [qsPQR_prev, List.range_succ, List.flatMap_append, hsplitR,
              List.append_assoc] using hend.append_right (rest := postB)
      · set bodyPs := [[symVertex k, symVertex k, symVertex k]] ++
            ((incEdgeIndices NG.edges k).flatMap fun j =>
              [[symVertex k, symDollar, symEdge j], [symEdge j, symEdge j, symVertex k]]) ++
            [[symVertex k, symDollar, symDollar]]
        have hrf : phrasesRFor NG.edges U k = bodyPs ++ [[symHash B k 0 6]] := by
          simp only [phrasesRFor, hkU, ↓reduceIte, bodyPs, List.append_assoc, List.cons_append,
            List.nil_append]
          rfl
        have hbody_eq : bodyPs.flatten = blockRBody NG.edges k := by
          have h1 := hbody_flat
          rw [hrf, List.flatten_append, List.flatten_singleton] at h1
          exact List.append_cancel_right h1
        have hbody_valid : IsLZEndParsing
            ((csPQR_prev.flatMap fun c => c.1 ++ [c.2]) ++ bodyPs.flatten)
            (qsPQR_prev ++ bodyPs) := by
          refine isLZEndParsing_append_of_each_end hPQR_prev ?_ ?_
          · intro p hp
            simp only [bodyPs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_flatMap] at hp
            rcases hp with (rfl | ⟨j, _, rfl | rfl⟩) | rfl <;> simp
          · intro p hp
            simp only [bodyPs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_flatMap] at hp
            rcases hp with (rfl | ⟨j, hj, rfl | rfl⟩) | rfl
            · exact hliftP (hLedP k hk_lt).2.2.1
            · exact hliftP ((hLedP k hk_lt).2.2.2.2.2.2 j hj).2.1
            · exact hliftP ((hLedP k hk_lt).2.2.2.2.2.2 j hj).2.2.2
            · exact hliftP (hLedP k hk_lt).2.2.2.2.2.1
        have hfull := isLZEndParsing_append_singleton_of_leftmost hbody_valid
          (by rwa [hbody_eq])
        refine ⟨?_, ?_⟩
        · simpa [csPQR_prev, qsPQR_prev, hrf, hbody_eq, List.range_succ, List.flatMap_append,
            List.map_append, List.append_assoc] using hfull
        · intro i hi hiU j hj
          have hik : i < k := by
            by_contra hge
            have : i = k := by omega
            subst this
            exact hkU hiU
          simpa [qsPQR_prev, List.range_succ, List.flatMap_append, List.append_assoc] using
            (hLedR_prev i hik hiU j hj).append_right (rest := phrasesRFor NG.edges U k)
  obtain ⟨hPQR, hLedR⟩ := hR_ind NG.numVerts (le_refl _)
  set qsPQR := qsPQ ++ phrasesR NG.numVerts NG.edges U
  set csPQR := csPQ ++ chunksR NG.numVerts NG.edges
  -- Phase 4: S-part
  have hS_ind : ∀ m ≤ NG.edges.length,
      let qsPQRS := qsPQR ++ ((List.range m).flatMap fun j =>
        [[symDollar, symEdge j, symEdge j, symEdge j], [symHash B 0 j 7]])
      let csPQRS := csPQR ++ ((List.range m).map fun j =>
        ([symDollar, symEdge j, symEdge j, symEdge j], symHash B 0 j 7))
      IsLZEndParsing (csPQRS.flatMap fun c => c.1 ++ [c.2]) qsPQRS := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_zero, List.map_nil, List.flatMap_nil, List.append_nil]
      exact hPQR
    | succ m ihS =>
      have hPrev := ihS (by omega)
      set csPrev := csPQR ++ ((List.range m).map fun j =>
        ([symDollar, symEdge j, symEdge j, symEdge j], symHash B 0 j 7))
      set qsPrev := qsPQR ++ ((List.range m).flatMap fun j =>
        [[symDollar, symEdge j, symEdge j, symEdge j], [symHash B 0 j 7]])
      have hm_lt : m < NG.edges.length := by omega
      have hord := NG.edges_lt (NG.edges[m]'hm_lt) (List.getElem_mem hm_lt)
      have hcov := hU.2 (NG.edges[m]'hm_lt) (List.getElem_mem hm_lt)
      have hse_end : HasPhraseEnd qsPrev [symDollar, symEdge m, symEdge m, symEdge m] := by
        rcases hcov with ha | hb
        · exact (hLedR (NG.edges[m]'hm_lt).1 (Nat.lt_trans hord.1 hord.2) ha m
            (mem_incEdgeIndices_iff.mpr ⟨hm_lt, Or.inl rfl⟩)).append_right
        · exact (hLedR (NG.edges[m]'hm_lt).2 hord.2 hb m
            (mem_incEdgeIndices_iff.mpr ⟨hm_lt, Or.inr rfl⟩)).append_right
      have h1 := isLZEndParsing_append_singleton_of_end hPrev (by simp) hse_end
      have hhash : symHash B 0 m 7 ∉
          (csPrev.flatMap fun c => c.1 ++ [c.2]) ++
            [symDollar, symEdge m, symEdge m, symEdge m] :=
        hash_not_mem_prefix_chunks (reductionChunks_split_S (n := NG.numVerts) hm_lt)
      have h2 := isLZEndParsing_append_singleton_of_leftmost h1
        (by simpa only [List.append_assoc] using hhash)
      simpa [csPrev, qsPrev, List.range_succ, List.flatMap_append, List.map_append,
        List.append_assoc] using h2
  have hFinal := hS_ind NG.edges.length (le_refl _)
  dsimp only at hFinal
  have hw_eq : (csPQR ++ ((List.range NG.edges.length).map fun j =>
      ([symDollar, symEdge j, symEdge j, symEdge j], symHash B 0 j 7))).flatMap
      (fun c => c.1 ++ [c.2]) = reductionWord NG := rfl
  have hq_eq : qsPQR ++ ((List.range NG.edges.length).flatMap fun j =>
      [[symDollar, symEdge j, symEdge j, symEdge j], [symHash B 0 j 7]]) =
      coverParsing NG U := by
    simp [qsPQR, qsPQ, qsP, B, coverParsing, phrasesS]
  rwa [hw_eq, hq_eq] at hFinal

/-- **Upper bound (`arXiv:2302.02586` Section 3)**:
`z_end(W_G) ≤ 13n + 22m + τ_G`. -/
theorem optLZEndSize_reductionWord_le (NG : NormGraph) :
    optLZEndSize (reductionWord NG) ≤
      13 * NG.numVerts + 22 * NG.edges.length + normVertexCoverNum NG := by
  obtain ⟨U, hU, hcard⟩ := exists_isNormVertexCover_normVertexCoverNum NG
  rw [← hcard, ← length_coverParsing NG hU.1]
  exact optLZEndSize_le_of_isLZEndParsing (isLZEndParsing_coverParsing NG hU)

end Papers.arxiv_2302_02586
