module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessParser
public import PaperLib.Computability.Complexity.PairSubsetSum

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Retract Between Rational Network Inputs and Subset Sum

Constructs the polynomial-time retract pair `(embedRatToSubsetSum, retractSubsetSumToRat)`
between `(RatNetworkInput, encodeRatNetworkInput)` and
`(SubsetSumPairInstance, encodeSubsetSumPair)` for Section 4.2 (`thm:rep_prop_hard`) of Brandenberg
and Stursberg, *Extremal solutions for Network Flow with Differential Constraints -- A
Generalization of Spanning Trees* (`arXiv:2308.07396v1`), building on the arithmetic, bit-validity,
and parser infrastructure in `HardnessRetractArith`, `HardnessValidBits`, and `HardnessParser`.

## Main declarations

- `Papers.arxiv_2308_07396.embedRatToSubsetSum`,
  `Papers.arxiv_2308_07396.computableInPolyTime_embedRatToSubsetSum`: polynomial-time embedding of
  `RatNetworkInput` into `SubsetSumPairInstance`.
- `Papers.arxiv_2308_07396.encodeRatNetworkInput_of_parseRatNetworkBits`,
  `Papers.arxiv_2308_07396.isValidRatNetworkBits_encodeRatNetworkInput`,
  `Papers.arxiv_2308_07396.parseRatNetworkBits_encodeRatNetworkInput`: round-trip encoding and
  canonical parsing lemmas for `encodeRatNetworkInput`.
- `Papers.arxiv_2308_07396.retractSubsetSumToRat`,
  `Papers.arxiv_2308_07396.retractSubsetSumToRat_embed`,
  `Papers.arxiv_2308_07396.computableInPolyTime_retractSubsetSumToRat`: polynomial-time
  left-inverse retraction from `SubsetSumPairInstance` to `RatNetworkInput`.

## Source correspondence

Computational encoding and retraction infrastructure supporting Section 4.2 (`thm:rep_prop_hard`) of
`Paper-Flows.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07396

open Computability

/-! ### 1. Polynomial-Time Combinator Helpers -/

section PolyHelpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma peq_u {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pcmp {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ cmpBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_cmpBits

private lemma peqB {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ eqBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eqBits

private lemma ptok {fL : α → List Bool} {fk : α → ℕ}
    (hL : ComputableInPolyTime ea id fL) (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ nthBinTokenBits (fL x) (fk x)) :=
  (hL.prodMk hk).comp computableInPolyTime_nthBinTokenBits

end PolyHelpers

/-! ### 2. Embedding `RatNetworkInput` into `SubsetSumPairInstance` -/

section Embed

/-- Embedding of `RatNetworkInput` into `SubsetSumPairInstance`, encoding each bit of
`encodeRatNetworkInput G` as a singleton `{0, 1}` weight with target `0`. -/
def embedRatToSubsetSum (G : RatNetworkInput) : SubsetSumPairInstance :=
  ((encodeRatNetworkInput G).map Bool.toNat, 0)

lemma embedRatToSubsetSum_def (G : RatNetworkInput) :
    embedRatToSubsetSum G = ((encodeRatNetworkInput G).map Bool.toNat, 0) := rfl

private lemma encodeBinaryNatList_map_bool_toNat (L : List Bool) :
    encodeBinaryNatList (L.map Bool.toNat) =
      L.flatMap fun b ↦ if b then [true, true, false, false] else [false, false] := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, encodeBinaryNatList_cons, ih, List.flatMap_cons, List.append_assoc]
    cases b
    · simp
    · simp [encodeBinaryNat_def, Nat.one_bits]

private lemma range_flatMap_getD (L : List Bool) (g : Bool → List Bool) :
    (List.range L.length).flatMap (fun i ↦ g (L.getD i false)) = L.flatMap g := by
  have hL : (List.range L.length).map (fun i ↦ L.getD i false) = L := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  conv_rhs => rw [← hL, List.flatMap_map]

/-- `embedRatToSubsetSum` is computable in polynomial time from `encodeRatNetworkInput` to
`encodeSubsetSumPair`. -/
theorem computableInPolyTime_embedRatToSubsetSum :
    ComputableInPolyTime encodeRatNetworkInput encodeSubsetSumPair embedRatToSubsetSum := by
  let encL : List Bool → List Bool := fun L ↦
    (List.range L.length).flatMap fun i ↦
      if L.getD i false then [true, true, false, false] else [false, false]
  have hencL : ComputableInPolyTime (id : List Bool → List Bool) id encL :=
    (computableInPolyTime_length id).build_flatMap_bool
      (ComputableInPolyTime.ite (pgetD pfst psnd)
        (pconst [true, true, false, false]) (pconst [false, false]))
  have hmap : ComputableInPolyTime (id : List Bool → List Bool)
      (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool)) (fun L ↦ (encL L).map Sum.inl) :=
    hencL.comp (computableInPolyTime_map Sum.inl)
  refine hmap.reencode fun G ↦ ?_
  dsimp only [Function.comp_apply, encL]
  rw [range_flatMap_getD _ (fun b ↦ if b then [true, true, false, false] else [false, false]),
    embedRatToSubsetSum_def, encodeSubsetSumPair_apply, encodeBinaryNatList_map_bool_toNat,
    encodeBinaryNat_zero, List.map_nil, List.append_nil]

end Embed

/-! ### 3. Round-Trip Parsing and Polynomial-Time Retraction -/

section RoundTripAndRetract

lemma encodeRatNetworkInput_of_parseRatNetworkBits {L : List Bool} {G : RatNetworkInput}
    (hp : parseRatNetworkBits L = some G) : encodeRatNetworkInput G = L := by
  obtain ⟨h, hG_numV, hG_numE, hG_edge, hG_vert⟩ := parseRatNetworkBits_spec hp
  have hV := h
  rw [isValidRatNetworkBits_def] at hV
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hV
  obtain ⟨⟨⟨⟨⟨⟨hcanon_tok, hreenc⟩, _⟩, hcnt⟩, _⟩, hEdgeAll⟩, hVertAll⟩ := hV
  set nTok := binTokenCount L
  set ds := (List.range nTok).map fun k ↦ evalBits (nthBinTokenBits L k)
  have hcanon : ∀ k < nTok,
      nthBinTokenBits L k = encodeBinaryNat (evalBits (nthBinTokenBits L k)) :=
    fun k hk ↦ by
    have hk' := hcanon_tok k hk
    rw [listEqBits_eq_decide, decide_eq_true_eq, stripBits_eq_encodeBinaryNat] at hk'
    exact hk'.symm
  have hL_enc : encodeBinaryNatList ds = L := by
    have hre : binReencodeBits L = L := by
      simpa [listEqBits_eq_decide] using hreenc
    rw [← hre, binReencodeBits_def, encodeBinaryNatList_def, List.flatMap_map]
    refine List.flatMap_congr fun k hk ↦ ?_
    rw [← hcanon k (List.mem_range.mp hk)]
  have hds_len : ds.length = nTok := by simp [ds]
  have hn : G.numV = evalBitsBounded L.length (nthBinTokenBits L 0) ∧
      G.numE = evalBitsBounded L.length (nthBinTokenBits L 1) := by
    rw [hG_numV, hG_numE]
    exact evalBits_tok_eq_of_canon hcnt rfl rfl rfl
  have hlen_eq : (ratNetworkTokens G).length = ds.length := by
    rw [ratNetworkTokens_length, hds_len, hcnt, ← hn.1, ← hn.2]
  have htok_eq : ratNetworkTokens G = ds := by
    refine List.ext_getElem hlen_eq fun k hk _ ↦ ?_
    have hget : (ratNetworkTokens G).getD k 0 = ds.getD k 0 := by
      have hk_bd : k < 2 + 13 * G.numE + 8 * G.numV := by rwa [← ratNetworkTokens_length G]
      have hds_k : ds.getD k 0 = evalBits (nthBinTokenBits L k) := by
        have hkd : k < ds.length := hlen_eq ▸ hk
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkd, Option.getD_some]
        simp [ds]
      rw [hds_k]
      rcases lt_or_ge k (2 + 13 * G.numE) with hkE | hkV
      · rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
        · obtain rfl : k = 0 := by omega
          rw [ratNetworkTokens_get_numV G, hG_numV]
        · rw [ratNetworkTokens_get_numE G, hG_numE]
        · set e := (k - 2) / 13
          set j := (k - 2) % 13
          have he : e < G.numE := by omega
          have hj : j < 13 := Nat.mod_lt _ (by decide)
          have hk_eq : k = 2 + 13 * e + j := by omega
          rw [hk_eq, ratNetworkTokens_get_edge_slice G ⟨e, he⟩ j hj]
          have hEdge := hEdgeAll e (hn.2 ▸ he)
          have hb_rat : isValidRatBits (nthBinTokenBits L (2 + 13 * e + 2))
              (nthBinTokenBits L (2 + 13 * e + 3))
              (nthBinTokenBits L (2 + 13 * e + 4)) = true := by
            have hp0 := hEdge.1.1.1
            rw [isValidPosRatBits_def] at hp0
            rw [isValidRatBits_def]
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              cmpBits_eq_decide, eqBits_eq_decide, coprimeBits_eq_decide] at hp0 ⊢
            simp only [decide_eq_true_eq] at hp0 ⊢
            simp only [evalBits_nil, evalBits_cons, mul_zero, add_zero, Bool.toNat_true] at hp0 ⊢
            exact ⟨⟨⟨by omega, hp0.1.2⟩, Or.inr hp0.1.1.2⟩, hp0.2⟩
          have hEdge_tok : edgeTokens G ⟨e, he⟩ =
              (List.range 13).map (fun r ↦ evalBits (nthBinTokenBits L (2 + 13 * e + r))) := by
            have hge := hG_edge ⟨e, he⟩
            rw [edgeTokens_def, hge.1, hge.2.1, hge.2.2.1, hge.2.2.2.1, hge.2.2.2.2,
              ratTokens_decodeRatBits hb_rat,
              withBotRatTokens_decodeWithBotRatBits hEdge.1.1.2,
              withTopRatTokens_decodeWithTopRatBits hEdge.1.2]
            rfl
          rw [hEdge_tok, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa using hj)]
          simp
      · set v := (k - (2 + 13 * G.numE)) / 8
        set j := (k - (2 + 13 * G.numE)) % 8
        have hv : v < G.numV := by omega
        have hj : j < 8 := Nat.mod_lt _ (by decide)
        have hk_eq : k = 2 + 13 * G.numE + 8 * v + j := by omega
        rw [hk_eq, ratNetworkTokens_get_vertex_slice G ⟨v, hv⟩ j hj]
        have hVert := hVertAll v (hn.1 ▸ hv)
        have hVert_tok : vertexTokens G ⟨v, hv⟩ =
            (List.range 8).map
              (fun r ↦ evalBits (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + r))) := by
          have hgv := hG_vert ⟨v, hv⟩
          rw [vertexTokens_def, hgv.1, hgv.2, hn.2,
            withBotRatTokens_decodeWithBotRatBits hVert.1.1,
            withTopRatTokens_decodeWithTopRatBits hVert.1.2]
          rfl
        rw [hVert_tok, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using hj)]
        simp
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (hlen_eq ▸ hk)] using hget
  rw [encodeRatNetworkInput_def, htok_eq, hL_enc]

lemma isValidRatNetworkBits_encodeRatNetworkInput (G : RatNetworkInput) :
    isValidRatNetworkBits (encodeRatNetworkInput G) = true := by
  set L := encodeRatNetworkInput G
  have hL : L = encodeBinaryNatList (ratNetworkTokens G) := encodeRatNetworkInput_def G
  have hcnt : binTokenCount L = 2 + 13 * G.numE + 8 * G.numV := by
    rw [hL, binTokenCount_encodeBinaryNatList, ratNetworkTokens_length]
  have htok (k : ℕ) : nthBinTokenBits L k = encodeBinaryNat ((ratNetworkTokens G).getD k 0) := by
    rw [hL, nthBinTokenBits_encodeBinaryNatList]
  have hev (k : ℕ) : evalBits (nthBinTokenBits L k) = (ratNetworkTokens G).getD k 0 := by
    rw [htok k, evalBits_encodeBinaryNat]
  have hbd := numV_and_numE_le_length_encodeRatNetworkInput G
  have hnV : evalBitsBounded L.length (nthBinTokenBits L 0) = G.numV := by
    rw [evalBitsBounded_eq, hev 0, ratNetworkTokens_get_numV]
    exact min_eq_left (hbd.1.trans (Nat.le_succ _))
  have hnE : evalBitsBounded L.length (nthBinTokenBits L 1) = G.numE := by
    rw [evalBitsBounded_eq, hev 1, ratNetworkTokens_get_numE]
    exact min_eq_left (hbd.2.trans (Nat.le_succ _))
  have hwc : isWeaklyConnectedBits L = true :=
    (isWeaklyConnectedBits_iff hnV hnE G.numV_pos G.src G.dst
      (fun e ↦ by
        rw [hev, show 2 + 13 * e.1 = 2 + 13 * e.1 + 0 from rfl,
          ratNetworkTokens_get_edge_slice G e 0 (by decide)]
        simp [edgeTokens_def])
      (fun e ↦ by
        rw [hev, ratNetworkTokens_get_edge_slice G e 1 (by decide)]
        simp [edgeTokens_def])
      G.noLoop).mpr G.weaklyConnected
  rw [isValidRatNetworkBits_def]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.or_eq_true, decide_eq_true_eq, cmpBits_eq_decide, eqBits_eq_decide, listEqBits_eq_decide,
    evalBits_encodeBinaryNat]
  refine ⟨⟨⟨⟨⟨⟨fun k _ ↦ ?_, ?_⟩, hnV ▸ G.numV_pos⟩, by rw [hcnt, hnV, hnE]⟩,
    ⟨⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ ↦ ?_⟩, hwc⟩⟩, fun e he ↦ ?_⟩, fun v hv ↦ ?_⟩
  · rw [stripBits_eq_encodeBinaryNat, hev k, htok k]
  · rw [binReencodeBits_def, hcnt, ← ratNetworkTokens_length G]
    have hmap : (List.range (ratNetworkTokens G).length).map
        (fun k ↦ (ratNetworkTokens G).getD k 0) = ratNetworkTokens G := by
      refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      simp only [List.length_map, List.length_range] at hk
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    conv_rhs => rw [hL, ← hmap, encodeBinaryNatList_def, List.flatMap_map]
    refine List.flatMap_congr fun k _ ↦ ?_
    rw [htok k]
  · rw [hnE] at he
    let ef : Fin G.numE := ⟨e, he⟩
    have hs : evalBits (nthBinTokenBits L (2 + 13 * e)) = (G.src ef).1 := by
      rw [hev, show 2 + 13 * e = 2 + 13 * ef.1 + 0 from rfl,
        ratNetworkTokens_get_edge_slice G ef 0 (by decide)]
      simp [edgeTokens_def]
    have hd : evalBits (nthBinTokenBits L (2 + 13 * e + 1)) = (G.dst ef).1 := by
      rw [hev, ratNetworkTokens_get_edge_slice G ef 1 (by decide)]; simp [edgeTokens_def]
    simp only [hnV, hs, hd, decide_eq_false_iff_not]
    exact ⟨⟨by omega, by omega⟩, fun heq ↦ G.noLoop ef (Fin.ext heq)⟩
  · rw [hnE] at he₁ he₂
    by_cases h12 : e₁ = e₂
    · exact Or.inl h12
    · right
      let ef₁ : Fin G.numE := ⟨e₁, he₁⟩
      let ef₂ : Fin G.numE := ⟨e₂, he₂⟩
      have hs1 : evalBits (nthBinTokenBits L (2 + 13 * e₁)) = (G.src ef₁).1 := by
        rw [hev, show 2 + 13 * e₁ = 2 + 13 * ef₁.1 + 0 from rfl,
          ratNetworkTokens_get_edge_slice G ef₁ 0 (by decide)]
        simp [edgeTokens_def]
      have hd1 : evalBits (nthBinTokenBits L (2 + 13 * e₁ + 1)) = (G.dst ef₁).1 := by
        rw [hev, ratNetworkTokens_get_edge_slice G ef₁ 1 (by decide)]; simp [edgeTokens_def]
      have hs2 : evalBits (nthBinTokenBits L (2 + 13 * e₂)) = (G.src ef₂).1 := by
        rw [hev, show 2 + 13 * e₂ = 2 + 13 * ef₂.1 + 0 from rfl,
          ratNetworkTokens_get_edge_slice G ef₂ 0 (by decide)]
        simp [edgeTokens_def]
      have hd2 : evalBits (nthBinTokenBits L (2 + 13 * e₂ + 1)) = (G.dst ef₂).1 := by
        rw [hev, ratNetworkTokens_get_edge_slice G ef₂ 1 (by decide)]; simp [edgeTokens_def]
      rw [hs1, hd1, hs2, hd2, Bool.eq_false_iff]
      intro hpair
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpair
      apply h12
      exact congrArg Fin.val (G.antiSymm ef₁ ef₂ (by
        rcases hpair with ⟨hss, hdd⟩ | ⟨hsd, hds⟩
        · exact Or.inl ⟨Fin.ext hss, Fin.ext hdd⟩
        · exact Or.inr ⟨Fin.ext hsd, Fin.ext hds⟩))
  · rw [hnE] at he
    let ef : Fin G.numE := ⟨e, he⟩
    have htokE (j : ℕ) (hj : j < 13) : nthBinTokenBits L (2 + 13 * e + j) =
        encodeBinaryNat ((edgeTokens G ef).getD j 0) := by
      rw [htok, ratNetworkTokens_get_edge_slice G ef j hj]
    have htokE_fL (j k : ℕ) (hjk : j = 5 + k) (hk : k < 4) :
        nthBinTokenBits L (2 + 13 * e + j) =
          encodeBinaryNat ((withBotRatTokens (G.fLower ef)).getD k 0) := by
      subst hjk
      have hlen : ([(G.src ef).1, (G.dst ef).1] ++ ratTokens (G.b ef)).length = 5 := by
        simp [ratTokens_length]
      rw [htokE (5 + k) (by omega), edgeTokens_def, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [withBotRatTokens_length]; exact hk),
        List.getD_eq_getElem?_getD]
    have htokE_fU (j k : ℕ) (hjk : j = 9 + k) (hk : k < 4) :
        nthBinTokenBits L (2 + 13 * e + j) =
          encodeBinaryNat ((withTopRatTokens (G.fUpper ef)).getD k 0) := by
      subst hjk
      have hlen : ([(G.src ef).1, (G.dst ef).1] ++ ratTokens (G.b ef) ++
          withBotRatTokens (G.fLower ef)).length = 9 := by
        simp [ratTokens_length, withBotRatTokens_length]
      rw [htokE (9 + k) (by omega), edgeTokens_def, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD]
    have hb_ok : isValidPosRatBits (nthBinTokenBits L (2 + 13 * e + 2))
        (nthBinTokenBits L (2 + 13 * e + 3)) (nthBinTokenBits L (2 + 13 * e + 4)) = true := by
      rw [htokE 2 (by decide), htokE 3 (by decide), htokE 4 (by decide)]
      simpa [edgeTokens_def, ratTokens_def] using ratTokens_isValidPosRatBits (G.hb ef)
    have hfL_ok : isValidExtRatBits (nthBinTokenBits L (2 + 13 * e + 5))
        (nthBinTokenBits L (2 + 13 * e + 6)) (nthBinTokenBits L (2 + 13 * e + 7))
        (nthBinTokenBits L (2 + 13 * e + 8)) = true := by
      rw [htokE_fL 5 0 rfl (by decide), htokE_fL 6 1 rfl (by decide),
        htokE_fL 7 2 rfl (by decide), htokE_fL 8 3 rfl (by decide)]
      exact isValidExtRatBits_withBot (G.fLower ef)
    have hfU_ok : isValidExtRatBits (nthBinTokenBits L (2 + 13 * e + 9))
        (nthBinTokenBits L (2 + 13 * e + 10)) (nthBinTokenBits L (2 + 13 * e + 11))
        (nthBinTokenBits L (2 + 13 * e + 12)) = true := by
      rw [htokE_fU 9 0 rfl (by decide), htokE_fU 10 1 rfl (by decide),
        htokE_fU 11 2 rfl (by decide), htokE_fU 12 3 rfl (by decide)]
      exact isValidExtRatBits_withTop (G.fUpper ef)
    have hf_le : checkRatBoundLeBits (nthBinTokenBits L (2 + 13 * e + 5))
        (nthBinTokenBits L (2 + 13 * e + 6)) (nthBinTokenBits L (2 + 13 * e + 7))
        (nthBinTokenBits L (2 + 13 * e + 8)) (nthBinTokenBits L (2 + 13 * e + 9))
        (nthBinTokenBits L (2 + 13 * e + 10)) (nthBinTokenBits L (2 + 13 * e + 11))
        (nthBinTokenBits L (2 + 13 * e + 12)) = true := by
      rw [htokE_fL 5 0 rfl (by decide), htokE_fL 6 1 rfl (by decide),
        htokE_fL 7 2 rfl (by decide), htokE_fL 8 3 rfl (by decide),
        htokE_fU 9 0 rfl (by decide), htokE_fU 10 1 rfl (by decide),
        htokE_fU 11 2 rfl (by decide), htokE_fU 12 3 rfl (by decide)]
      exact checkRatBoundLeBits_of_ratBoundLe (G.hf ef)
    exact ⟨⟨⟨hb_ok, hfL_ok⟩, hfU_ok⟩, hf_le⟩
  · rw [hnV] at hv
    let vf : Fin G.numV := ⟨v, hv⟩
    have htokV (j : ℕ) (hj : j < 8) : nthBinTokenBits L (2 + 13 * G.numE + 8 * v + j) =
        encodeBinaryNat ((vertexTokens G vf).getD j 0) := by
      rw [htok, ratNetworkTokens_get_vertex_slice G vf j hj]
    have htokV_pL (k : ℕ) (hk : k < 4) :
        nthBinTokenBits L (2 + 13 * G.numE + 8 * v + k) =
          encodeBinaryNat ((withBotRatTokens (G.pLower vf)).getD k 0) := by
      rw [htokV k (by omega), vertexTokens_def, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [withBotRatTokens_length]; exact hk),
        List.getD_eq_getElem?_getD]
    have htokV_pU (j k : ℕ) (hjk : j = 4 + k) (hk : k < 4) :
        nthBinTokenBits L (2 + 13 * G.numE + 8 * v + j) =
          encodeBinaryNat ((withTopRatTokens (G.pUpper vf)).getD k 0) := by
      subst hjk
      have hlen : (withBotRatTokens (G.pLower vf)).length = 4 := withBotRatTokens_length _
      rw [htokV (4 + k) (by omega), vertexTokens_def, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD]
    rw [hnE]
    have hpL_ok : isValidExtRatBits (nthBinTokenBits L (2 + 13 * G.numE + 8 * v))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 1))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 2))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 3)) = true := by
      rw [show 2 + 13 * G.numE + 8 * v = 2 + 13 * G.numE + 8 * v + 0 from rfl,
        htokV_pL 0 (by decide), htokV_pL 1 (by decide),
        htokV_pL 2 (by decide), htokV_pL 3 (by decide)]
      exact isValidExtRatBits_withBot (G.pLower vf)
    have hpU_ok : isValidExtRatBits (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 4))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 5))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 6))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 7)) = true := by
      rw [htokV_pU 4 0 rfl (by decide), htokV_pU 5 1 rfl (by decide),
        htokV_pU 6 2 rfl (by decide), htokV_pU 7 3 rfl (by decide)]
      exact isValidExtRatBits_withTop (G.pUpper vf)
    have hp_le : checkRatBoundLeBits (nthBinTokenBits L (2 + 13 * G.numE + 8 * v))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 1))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 2))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 3))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 4))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 5))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 6))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v + 7)) = true := by
      rw [show 2 + 13 * G.numE + 8 * v = 2 + 13 * G.numE + 8 * v + 0 from rfl,
        htokV_pL 0 (by decide), htokV_pL 1 (by decide),
        htokV_pL 2 (by decide), htokV_pL 3 (by decide),
        htokV_pU 4 0 rfl (by decide), htokV_pU 5 1 rfl (by decide),
        htokV_pU 6 2 rfl (by decide), htokV_pU 7 3 rfl (by decide)]
      exact checkRatBoundLeBits_of_ratBoundLe (G.hp vf)
    exact ⟨⟨hpL_ok, hpU_ok⟩, hp_le⟩

lemma parseRatNetworkBits_encodeRatNetworkInput (G : RatNetworkInput) :
    parseRatNetworkBits (encodeRatNetworkInput G) = some G := by
  obtain ⟨G', hG'⟩ := Option.isSome_iff_exists.mp
    ((parseRatNetworkBits_isSome_iff _).mpr (isValidRatNetworkBits_encodeRatNetworkInput G))
  have henc := encodeRatNetworkInput_of_parseRatNetworkBits hG'
  rw [hG', encodeRatNetworkInput_injective henc]

/-- Polynomial-time retraction from `SubsetSumPairInstance` back to `RatNetworkInput`, decoding
valid zero-target `{0, 1}` encodings of `RatNetworkInput` and defaulting to `k2RatNetwork`. -/
def retractSubsetSumToRat (I : SubsetSumPairInstance) : RatNetworkInput :=
  if I.2 = 0 ∧ ∀ a ∈ I.1, a ≤ 1 then
    (parseRatNetworkBits (I.1.map fun a ↦ decide (a = 1))).getD k2RatNetwork
  else
    k2RatNetwork

lemma retractSubsetSumToRat_def (I : SubsetSumPairInstance) :
    retractSubsetSumToRat I =
      if I.2 = 0 ∧ ∀ a ∈ I.1, a ≤ 1 then
        (parseRatNetworkBits (I.1.map fun a ↦ decide (a = 1))).getD k2RatNetwork
      else k2RatNetwork := rfl

/-- Left-inverse property `retractSubsetSumToRat (embedRatToSubsetSum G) = G`. -/
theorem retractSubsetSumToRat_embed (G : RatNetworkInput) :
    retractSubsetSumToRat (embedRatToSubsetSum G) = G := by
  rw [retractSubsetSumToRat_def, embedRatToSubsetSum_def]
  have hcond : (0 : ℕ) = 0 ∧ ∀ a ∈ (encodeRatNetworkInput G).map Bool.toNat, a ≤ 1 := by
    refine ⟨rfl, fun a ha ↦ ?_⟩
    rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
    cases b <;> decide
  have hmap : ((encodeRatNetworkInput G).map Bool.toNat).map (fun a ↦ decide (a = 1)) =
      encodeRatNetworkInput G := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (encodeRatNetworkInput G)]
    refine List.map_congr_left fun b _ ↦ ?_
    cases b <;> rfl
  rw [ite_eq_left_iff.mpr fun hnc ↦ absurd hcond hnc, hmap,
    parseRatNetworkBits_encodeRatNetworkInput G]
  rfl

/-- `retractSubsetSumToRat` is computable in polynomial time from `encodeSubsetSumPair` to
`encodeRatNetworkInput`. -/
theorem computableInPolyTime_retractSubsetSumToRat :
    ComputableInPolyTime encodeSubsetSumPair encodeRatNetworkInput retractSubsetSumToRat := by
  let encW := (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))
  have hwR : ComputableInPolyTime encW (id : List Bool → List Bool)
      (List.filterMap Sum.getRight?) := computableInPolyTime_filterMap Sum.getRight?
  have hwL : ComputableInPolyTime encW (id : List Bool → List Bool)
      (List.filterMap Sum.getLeft?) := computableInPolyTime_filterMap Sum.getLeft?
  have hn : ComputableInPolyTime encW unaryUnit
      (fun W ↦ binTokenCount (W.filterMap Sum.getLeft?)) :=
    hwL.comp computableInPolyTime_binTokenCount
  have hTok : ComputableInPolyTime (encodeProdList encW unaryUnit) (id : List Bool → List Bool)
      (fun q ↦ nthBinTokenBits (q.1.filterMap Sum.getLeft?) q.2) :=
    ptok (pfst.comp hwL) psnd
  have hL : ComputableInPolyTime encW (id : List Bool → List Bool)
      (fun W ↦ (List.range (binTokenCount (W.filterMap Sum.getLeft?))).map fun k ↦
        eqBits (nthBinTokenBits (W.filterMap Sum.getLeft?) k) [true]) :=
    hn.build_bool_list (peqB hTok (pconst [true]))
  have hT0 : ComputableInPolyTime encW encodeBool
      (fun W ↦ decide ((W.filterMap Sum.getRight?).length = 0)) :=
    peq_u (hwR.comp (computableInPolyTime_length id)) (pconst 0)
  have h01 : ComputableInPolyTime encW encodeBool
      (fun W ↦ (List.range (binTokenCount (W.filterMap Sum.getLeft?))).all fun k ↦
        cmpBits (nthBinTokenBits (W.filterMap Sum.getLeft?) k) [true]) :=
    hn.forall_lt (pcmp hTok (pconst [true]))
  have hval : ComputableInPolyTime encW encodeBool
      (fun W ↦ isValidRatNetworkBits
        ((List.range (binTokenCount (W.filterMap Sum.getLeft?))).map fun k ↦
          eqBits (nthBinTokenBits (W.filterMap Sum.getLeft?) k) [true])) :=
    hL.comp computableInPolyTime_isValidRatNetworkBits
  have hg := ComputableInPolyTime.ite ((hT0.and h01).and hval) hL
    (pconst (encodeRatNetworkInput k2RatNetwork))
  refine hg.reencode fun ⟨xs, T⟩ ↦ ?_
  have hwR_eq : (encodeSubsetSumPair (xs, T)).filterMap Sum.getRight? = encodeBinaryNat T := by
    simp [encodeSubsetSumPair_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hwL_eq : (encodeSubsetSumPair (xs, T)).filterMap Sum.getLeft? = encodeBinaryNatList xs := by
    simp [encodeSubsetSumPair_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hT_eq : decide ((encodeBinaryNat T).length = 0) = decide (T = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.length_eq_zero_iff]
    exact ⟨fun h ↦ encodeBinaryNat_injective (h.trans encodeBinaryNat_zero.symm),
      fun h ↦ by simp [h]⟩
  have h01_eq : (List.range (binTokenCount (encodeBinaryNatList xs))).all
      (fun k ↦ cmpBits (nthBinTokenBits (encodeBinaryNatList xs) k) [true]) =
      decide (∀ a ∈ xs, a ≤ 1) := by
    rw [binTokenCount_encodeBinaryNatList, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hall a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      have h := hall k (List.mem_range.mpr hk)
      rw [nthBinTokenBits_encodeBinaryNatList, cmpBits_eq_decide, evalBits_encodeBinaryNat] at h
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using h
    · intro hall k hk
      have hkx : k < xs.length := List.mem_range.mp hk
      rw [nthBinTokenBits_encodeBinaryNatList, cmpBits_eq_decide, evalBits_encodeBinaryNat]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkx] using
        hall xs[k] (List.getElem_mem hkx)
  have hL_eq : (List.range (binTokenCount (encodeBinaryNatList xs))).map
      (fun k ↦ eqBits (nthBinTokenBits (encodeBinaryNatList xs) k) [true]) =
      xs.map (fun a ↦ decide (a = 1)) := by
    rw [binTokenCount_encodeBinaryNatList]
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range, nthBinTokenBits_encodeBinaryNatList,
      eqBits_eq_decide, evalBits_encodeBinaryNat, evalBits_cons, evalBits_nil, mul_zero, add_zero,
      Bool.toNat_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [hwR_eq, hwL_eq, hT_eq, h01_eq, hL_eq, retractSubsetSumToRat_def]
  by_cases hcond : T = 0 ∧ ∀ a ∈ xs, a ≤ 1
  · have hc_t : (decide (T = 0) && decide (∀ a ∈ xs, a ≤ 1)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hcond.1, decide_eq_true hcond.2⟩
    rw [ite_eq_left_iff.mpr fun hnc ↦ absurd hcond hnc]
    by_cases hv : isValidRatNetworkBits (xs.map fun a ↦ decide (a = 1)) = true
    · rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨hc_t, hv⟩)]
      obtain ⟨G', hG'⟩ := Option.isSome_iff_exists.mp
        ((parseRatNetworkBits_isSome_iff _).mpr hv)
      rw [hG', Option.getD_some, encodeRatNetworkInput_of_parseRatNetworkBits hG']
    · have hvf : isValidRatNetworkBits (xs.map fun a ↦ decide (a = 1)) = false :=
        Bool.eq_false_iff.mpr hv
      rw [ite_eq_right (by rw [hc_t, hvf]; decide),
        (parseRatNetworkBits_eq_none_iff _).mpr hvf, Option.getD_none]
  · have hc_f : (decide (T = 0) && decide (∀ a ∈ xs, a ≤ 1)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hcond (by
        have := Bool.and_eq_true_iff.mp ht
        exact ⟨decide_eq_true_eq.mp this.1, decide_eq_true_eq.mp this.2⟩)
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond, ite_eq_right (by simp [hc_f])]

end RoundTripAndRetract

end Papers.arxiv_2308_07396
