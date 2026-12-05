module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09042.EdgeColoredGraphPoly

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Binary Degree Matching for `FinFactorInput`

Extracts the underlying `FinEdgeColoredGraph` and binary target-degree list from
`encodeFinFactorInput` in polynomial time, implements iterative binary re-encoding of vertex
degrees together with delimited token extraction from `encodeBinaryNatList`, and verifies
`degreeMatchBin` (`d(F, u) = f(u)` for all `u : Fin n`) in polynomial time for Problem 1
(`rc-fac`) of `arXiv:2311.09042`.

## Main declarations

- `Papers.arxiv_2311_09042.computableInPolyTime_encodeFinFactorInput_fst`,
  `Papers.arxiv_2311_09042.computableInPolyTime_encodeFinFactorInput_sndBits`: polynomial-time
  projection of the graph component and binary degree list from `encodeFinFactorInput`.
- `Papers.arxiv_2311_09042.degreeMatchBin`,
  `Papers.arxiv_2311_09042.degreeMatchBin_def`,
  `Papers.arxiv_2311_09042.computableInPolyTime_degreeMatchBin`,
  `Papers.arxiv_2311_09042.degreeMatchBin_iff`: polynomial-time Boolean verifier and exact
  equivalence with vertex-wise degree matching `d(F, u) = P.2 u`.

## Source correspondence

- Section 3 (`main.tex:734-740`, Problem 1 `rc-fac`): verifying in polynomial time that a guessed
  subgraph `F` meets the binary-encoded degree prescription `f : V(G) → ℕ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open Computability

/-! ### Section 1: Projections from `encodeFinFactorInput` -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Extracting the graph component `P.1` from `encodeFinFactorInput P` is in FP. -/
theorem computableInPolyTime_encodeFinFactorInput_fst :
    ComputableInPolyTime encodeFinFactorInput encodeFinEdgeColoredGraph
      (fun P : FinFactorInput ↦ P.1) := by
  have hre : ComputableInPolyTime encodeFinFactorInput
      (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool)) encodeFinFactorInput :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  let f : Bool ⊕ Bool → Option Bool := fun | Sum.inl b => some b | Sum.inr _ => none
  have heq : ∀ P : FinFactorInput,
      encodeFinEdgeColoredGraph P.1 = (encodeFinFactorInput P).filterMap f := fun P ↦ by
    rw [encodeFinFactorInput_def, encodeProdList_def, List.filterMap_append, List.filterMap_map]
    simp [f]
  exact (hre.comp (computableInPolyTime_filterMap f)).of_encode_eq heq

/-- Extracting the binary degree list `encodeBinaryNatList ((List.finRange P.1.1).map P.2)` from
`encodeFinFactorInput P` is in FP. -/
theorem computableInPolyTime_encodeFinFactorInput_sndBits :
    ComputableInPolyTime encodeFinFactorInput (id : List Bool → List Bool)
      (fun P : FinFactorInput ↦ encodeBinaryNatList ((List.finRange P.1.1).map P.2)) := by
  have hre : ComputableInPolyTime encodeFinFactorInput
      (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool)) encodeFinFactorInput :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  let f : Bool ⊕ Bool → Option Bool := fun | Sum.inl _ => none | Sum.inr b => some b
  have heq : ∀ P : FinFactorInput,
      encodeBinaryNatList ((List.finRange P.1.1).map P.2) =
        (encodeFinFactorInput P).filterMap f := fun P ↦ by
    rw [encodeFinFactorInput_def, encodeProdList_def, List.filterMap_append, List.filterMap_map]
    simp [f]
  exact (hre.comp (computableInPolyTime_filterMap f)).of_eq fun P ↦ (heq P).symm

/-! ### Section 2: Binary Token Encoding and `encodeBinaryNatList` Indexing -/

private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter fun j ↦ decide (j < k)).length = k := by
  have hsp : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
    have h1 := Nat.add_sub_cancel' hkn
    conv_lhs => rw [← h1, List.range_add]
  rw [hsp, List.filter_append, List.length_append]
  have ha : ((List.range k).filter fun j ↦ decide (j < k)).length = k := by
    rw [List.filter_eq_self.mpr fun j hj ↦ decide_eq_true (List.mem_range.mp hj),
      List.length_range]
  have hb : (((List.range (n - k)).map (k + ·)).filter fun j ↦ decide (j < k)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j hj; rcases List.mem_map.mp hj with ⟨q, _, rfl⟩; simp
  omega

/-- Token-builder machine state encoding emitted binary `bits` followed by `[false, false]`
delimiter and `rem` pending unary-to-binary tail markers `[false, true]`. -/
def binTokState (bits : List Bool) (rem : ℕ) : List Bool :=
  bits.flatMap (fun b ↦ [true, b]) ++ [false, false] ++
    (List.replicate rem ()).flatMap (fun _ ↦ [false, true])

private lemma binTokState_props (bits : List Bool) (rem : ℕ) :
    (binTokState bits rem).length = 2 * (bits.length + 1 + rem) ∧
    ((List.range ((binTokState bits rem).length / 2)).filter fun j ↦
      (binTokState bits rem).getD (2 * j) false).length = bits.length ∧
    ((List.range ((binTokState bits rem).length / 2)).filter fun j ↦
      !(binTokState bits rem).getD (2 * j) false &&
        (binTokState bits rem).getD (2 * j + 1) false).length = rem ∧
    (List.range (2 * bits.length + 2)).map (fun i ↦ (binTokState bits rem).getD i false) =
      bits.flatMap (fun b ↦ [true, b]) ++ [false, false] := by
  have hfm1 : ∀ L : List Bool, (L.flatMap fun b ↦ [true, b]).length = 2 * L.length := fun L ↦ by
    induction L with | nil => rfl | cons _ _ ih => simp; omega
  have hfm2 : ∀ k : ℕ, ((List.replicate k ()).flatMap fun _ ↦ [false, true]).length = 2 * k := by
    intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ]; omega
  have hlen : (binTokState bits rem).length = 2 * (bits.length + 1 + rem) := by
    rw [binTokState, List.length_append, List.length_append, hfm1, List.length_cons,
      List.length_cons, List.length_nil, hfm2]; omega
  have hget : ∀ j < bits.length + 1 + rem,
      ((j < bits.length → (binTokState bits rem).getD (2 * j) false = true) ∧
       (j = bits.length → (binTokState bits rem).getD (2 * j) false = false ∧
         (binTokState bits rem).getD (2 * j + 1) false = false) ∧
       (bits.length < j → (binTokState bits rem).getD (2 * j) false = false ∧
         (binTokState bits rem).getD (2 * j + 1) false = true)) := by
    intro j hj
    have haux : ∀ (L : List Bool) (r : List Bool) (q : ℕ),
        (q < L.length → (L.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true) ∧
        (L.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * L.length + q) false = r.getD q false := by
      intro L r; induction L with
      | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
      | cons b bs ih =>
        intro q; refine ⟨fun hq ↦ ?_, ?_⟩
        · cases q with | zero => rfl | succ q' =>
            simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega] using
              (ih q').1 (by simpa using hq)
        · simpa [show 2 * (bs.length + 1) + q = 2 * bs.length + q + 2 by omega] using (ih q).2
    have htail : ∀ (k q : ℕ), q < k →
        ((List.replicate k ()).flatMap fun _ ↦ [false, true]).getD (2 * q) false = false ∧
        ((List.replicate k ()).flatMap fun _ ↦ [false, true]).getD (2 * q + 1) false = true := by
      intro k; induction k with
      | zero => intro q hq; cases hq
      | succ k ih =>
        intro q hq; cases q with
        | zero => simp [List.replicate_succ]
        | succ q' =>
          simp only [List.replicate_succ, List.flatMap_cons, List.cons_append]
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = 2 * q' + 3 by omega] using ih q' (Nat.lt_of_succ_lt_succ hq)
    rw [binTokState, List.append_assoc]
    let tail := [false, false] ++ (List.replicate rem ()).flatMap fun _ ↦ [false, true]
    refine ⟨(haux bits tail j).1, fun hjeq ↦ ?_, fun hjgt ↦ ?_⟩
    · subst hjeq
      have h0 := (haux bits tail 0).2; have h1 := (haux bits tail 1).2
      simp only [Nat.add_zero] at h0
      exact ⟨by simpa [tail] using h0, by simpa [tail] using h1⟩
    · obtain ⟨q, rfl, hq⟩ : ∃ q, j = bits.length + 1 + q ∧ q < rem :=
        ⟨j - (bits.length + 1), by omega, by omega⟩
      have h0' : (bits.flatMap (fun b ↦ [true, b]) ++ tail).getD (2 * (bits.length + 1 + q)) false =
          tail.getD (2 * q + 2) false := by
        rw [show 2 * (bits.length + 1 + q) = 2 * bits.length + (2 * q + 2) by omega]
        exact (haux bits tail (2 * q + 2)).2
      have h1' :
          (bits.flatMap (fun b ↦ [true, b]) ++ tail).getD (2 * (bits.length + 1 + q) + 1) false =
          tail.getD (2 * q + 3) false := by
        rw [show 2 * (bits.length + 1 + q) + 1 = 2 * bits.length + (2 * q + 3) by omega]
        exact (haux bits tail (2 * q + 3)).2
      dsimp only [tail] at h0' h1'
      rw [h0', h1']
      have h2t : ([false, false] ++
          (List.replicate rem ()).flatMap fun _ ↦ [false, true]).getD (2 * q + 2) false =
          ((List.replicate rem ()).flatMap fun _ ↦ [false, true]).getD (2 * q) false := by
        simp [List.getD_eq_getElem?_getD]
      have h3t : ([false, false] ++
          (List.replicate rem ()).flatMap fun _ ↦ [false, true]).getD (2 * q + 3) false =
          ((List.replicate rem ()).flatMap fun _ ↦ [false, true]).getD (2 * q + 1) false := by
        simp [List.getD_eq_getElem?_getD, show 2 * q + 3 = 2 * q + 1 + 2 by omega]
      rw [h2t, h3t]
      exact htail rem q hq
  have h1 : ((List.range ((binTokState bits rem).length / 2)).filter fun j ↦
      (binTokState bits rem).getD (2 * j) false).length = bits.length := by
    rw [hlen, Nat.mul_div_right _ (by decide)]
    rw [List.filter_congr (q := fun j ↦ decide (j < bits.length)) fun j hj ↦ ?_]
    · exact count_range_lt_eq (bits.length + 1 + rem) bits.length (by omega)
    · have hj' := List.mem_range.mp hj
      rcases lt_trichotomy j bits.length with hlt | heq | hgt
      · rw [(hget j hj').1 hlt, decide_eq_true hlt]
      · rw [(hget j hj').2.1 heq |>.1, decide_eq_false (by omega)]
      · rw [(hget j hj').2.2 hgt |>.1, decide_eq_false (by omega)]
  have h2 : ((List.range ((binTokState bits rem).length / 2)).filter fun j ↦
      !(binTokState bits rem).getD (2 * j) false &&
        (binTokState bits rem).getD (2 * j + 1) false).length = rem := by
    rw [hlen, Nat.mul_div_right _ (by decide)]
    rw [List.range_add, List.filter_append, List.length_append]
    have ha : ((List.range (bits.length + 1)).filter fun j ↦
        !(binTokState bits rem).getD (2 * j) false &&
          (binTokState bits rem).getD (2 * j + 1) false).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro j hj
      have hj' := List.mem_range.mp hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hlt | rfl
      · rw [(hget j (by omega)).1 hlt]; simp
      · rw [(hget _ (by omega)).2.1 rfl |>.1, (hget _ (by omega)).2.1 rfl |>.2]; simp
    have hb : (((List.range rem).map (bits.length + 1 + ·)).filter fun j ↦
        !(binTokState bits rem).getD (2 * j) false &&
          (binTokState bits rem).getD (2 * j + 1) false).length = rem := by
      rw [List.filter_map, List.length_map, List.filter_eq_self.mpr ?_, List.length_range]
      intro q hq; have hq' := List.mem_range.mp hq
      dsimp only [Function.comp_def]
      have hg := (hget (bits.length + 1 + q) (by omega)).2.2 (by omega)
      rw [hg.1, hg.2]; simp
    omega
  have h3 : (List.range (2 * bits.length + 2)).map (fun i ↦ (binTokState bits rem).getD i false) =
      bits.flatMap (fun b ↦ [true, b]) ++ [false, false] := by
    have hpref_len : (bits.flatMap (fun b ↦ [true, b]) ++ [false, false]).length =
        2 * bits.length + 2 := by rw [List.length_append, hfm1]; simp
    refine List.ext_getElem (by simp [hpref_len]) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    rw [List.getElem_map, List.getElem_range, binTokState, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]; rfl
  exact ⟨hlen, h1, h2, h3⟩

/-- Single transition step of the unary-to-binary degree encoder on `binTokState`. -/
def binTokStep (S : List Bool) : List Bool :=
  let half := S.length / 2
  let k := ((List.range half).filter fun j ↦ S.getD (2 * j) false).length
  let rem := ((List.range half).filter fun j ↦
    !(S.getD (2 * j) false) && S.getD (2 * j + 1) false).length
  if rem = 0 then S
  else
    ((List.range (2 * k)).map fun i ↦ S.getD i false) ++
      [true, decide (rem % 2 = 1)] ++ [false, false] ++
      (List.range (2 * (rem / 2))).map fun i ↦ decide (i % 2 = 1)

private lemma encodeBinaryNat_eq_cons_div (d : ℕ) (hd : 0 < d) :
    encodeBinaryNat d = decide (d % 2 = 1) :: encodeBinaryNat (d / 2) := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have hk : k ≠ 0 := by omega
    rw [encodeBinaryNat_def, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega,
      Nat.bit0_bits k hk, encodeBinaryNat_def]; rfl
  · rw [encodeBinaryNat_def, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega,
      Nat.bit1_bits k, encodeBinaryNat_def]; rfl

private lemma binTokStep_spec (bits : List Bool) (rem : ℕ) :
    binTokStep (binTokState bits rem) =
      if rem = 0 then binTokState bits 0
      else binTokState (bits ++ [decide (rem % 2 = 1)]) (rem / 2) := by
  have hp := binTokState_props bits rem
  dsimp only [binTokStep]
  rw [hp.2.1, hp.2.2.1]
  split_ifs with h0
  · subst h0; rfl
  · have hrep : (List.range (2 * (rem / 2))).map (fun i ↦ decide (i % 2 = 1)) =
        (List.replicate (rem / 2) ()).flatMap fun _ ↦ [false, true] := by
      set m := rem / 2
      clear h0 hp
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, List.range_succ, List.range_succ,
          List.map_append, List.map_append, List.map_cons, List.map_nil, ih,
          List.replicate_add, List.flatMap_append]
        simp [show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega]
    have hmap2k :
        (List.range (2 * bits.length)).map (fun i ↦ (binTokState bits rem).getD i false) =
          bits.flatMap (fun b ↦ [true, b]) := by
      have hfm : (bits.flatMap fun b ↦ [true, b]).length = 2 * bits.length := by
        induction bits with | nil => rfl | cons _ _ ihb => simp; omega
      refine List.ext_getElem (by simp [hfm]) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, binTokState, List.append_assoc,
        List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega)]; rfl
    rw [hmap2k, hrep, binTokState, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]

private lemma binTokIter_eq (d t : ℕ) :
    ∃ bits : List Bool, bits.length ≤ t ∧
      iterUnary (fun q ↦ binTokStep q.2) (fun p ↦ binTokState [] p) d t =
        binTokState bits (d / 2 ^ t) ∧
      bits ++ encodeBinaryNat (d / 2 ^ t) = encodeBinaryNat d := by
  induction t with
  | zero =>
    refine ⟨[], le_rfl, ?_, by simp⟩
    rw [iterUnary_zero, Nat.pow_zero, Nat.div_one]
  | succ t ih =>
    obtain ⟨bits, hlen, hst, heq⟩ := ih
    rw [iterUnary_succ, hst, binTokStep_spec]
    by_cases hrem : d / 2 ^ t = 0
    · have hrem' : d / 2 ^ (t + 1) = 0 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, hrem]
      rw [ite_eq_left hrem, hrem']
      rw [hrem] at heq
      exact ⟨bits, hlen.trans (Nat.le_succ t), rfl, heq⟩
    · have hpos : 0 < d / 2 ^ t := Nat.pos_of_ne_zero hrem
      have hdiv : (d / 2 ^ t) / 2 = d / 2 ^ (t + 1) := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      rw [ite_eq_right hrem, hdiv]
      refine ⟨bits ++ [decide ((d / 2 ^ t) % 2 = 1)], by simp; omega, rfl, ?_⟩
      rw [List.append_assoc, List.singleton_append, ← hdiv,
        ← encodeBinaryNat_eq_cons_div _ hpos, heq]

private lemma extractBinTok_eq (d n : ℕ) (hd : d ≤ n) :
    let S := iterUnary (fun q ↦ binTokStep q.2) (fun p ↦ binTokState [] p) d n
    let k := ((List.range (S.length / 2)).filter fun j ↦ S.getD (2 * j) false).length
    (List.range (2 * k + 2)).map (fun i ↦ S.getD i false) =
      (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false] := by
  obtain ⟨bits, _, hst, heq⟩ := binTokIter_eq d n
  have hzero : d / 2 ^ n = 0 := Nat.div_eq_of_lt (hd.trans_lt (Nat.lt_two_pow_self))
  rw [hzero, encodeBinaryNat_zero, List.append_nil] at heq
  rw [hzero] at hst
  have hp := binTokState_props bits 0
  dsimp only
  rw [hst, hp.2.1, hp.2.2.2, heq]

private lemma poly_binTokOfDeg :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦
        let S := iterUnary (fun q ↦ binTokStep q.2) (fun q ↦ binTokState [] q) p.2 p.1
        let k := ((List.range (S.length / 2)).filter fun j ↦ S.getD (2 * j) false).length
        (List.range (2 * k + 2)).map fun i ↦ S.getD i false) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let enc1 := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ binTokState [] p.2) := by
    have hpair := (psnd (ea := unaryUnit) (eb := unaryUnit)).build_flatMap_bool
      (pconst (eb := (id : List Bool → List Bool)) [false, true])
    refine (papp (pconst [false, false]) hpair).of_eq fun p ↦ ?_
    simp only [binTokState, List.flatMap_nil, List.nil_append]
    congr 1
    induction p.2 with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih, List.replicate_add, List.flatMap_append]
      rfl
  have hS1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun r : ((ℕ × ℕ) × ℕ) × List Bool ↦ r.2) := psnd
  have hhalf1 : ComputableInPolyTime enc1 unaryUnit
      (fun r : ((ℕ × ℕ) × ℕ) × List Bool ↦ r.2.length / 2) :=
    pdiv (hS1.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 2)
  have hk1 : ComputableInPolyTime enc1 unaryUnit
      (fun r : ((ℕ × ℕ) × ℕ) × List Bool ↦
        ((List.range (r.2.length / 2)).filter fun j ↦ r.2.getD (2 * j) false).length) :=
    hhalf1.count_lt (pgetD (pfst.comp hS1) (pmul (pconst 2) psnd))
  have hrem1 : ComputableInPolyTime enc1 unaryUnit
      (fun r : ((ℕ × ℕ) × ℕ) × List Bool ↦
        ((List.range (r.2.length / 2)).filter fun j ↦
          !(r.2.getD (2 * j) false) && r.2.getD (2 * j + 1) false).length) :=
    hhalf1.count_lt
      ((pgetD (pfst.comp hS1) (pmul (pconst 2) psnd)).not.and
        (pgetD (pfst.comp hS1) (padd (pmul (pconst 2) psnd) (pconst 1))))
  have hpref1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun r : ((ℕ × ℕ) × ℕ) × List Bool ↦
        (List.range (2 * ((List.range (r.2.length / 2)).filter fun j ↦
          r.2.getD (2 * j) false).length)).map fun i ↦ r.2.getD i false) :=
    (pmul (pconst 2) hk1).build_bool_list (pgetD (pfst.comp hS1) psnd)
  have hremTail1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun r : ((ℕ × ℕ) × ℕ) × List Bool ↦
        (List.range (2 * (((List.range (r.2.length / 2)).filter fun j ↦
            !(r.2.getD (2 * j) false) && r.2.getD (2 * j + 1) false).length / 2))).map
          fun i ↦ decide (i % 2 = 1)) :=
    (pmul (pconst 2) (pdiv hrem1 (pconst 2))).build_bool_list
      (peq (pmod psnd (pconst 2)) (pconst 1))
  have hmidBit : ComputableInPolyTime enc1 encodeBool
      (fun r : ((ℕ × ℕ) × ℕ) × List Bool ↦
        decide (((List.range (r.2.length / 2)).filter fun j ↦
          !(r.2.getD (2 * j) false) && r.2.getD (2 * j + 1) false).length % 2 = 1)) :=
    peq (pmod hrem1 (pconst 2)) (pconst 1)
  have hnew1 := papp (papp hpref1
    (pcons (pconst true) (pcons hmidBit (pconst [false, false])))) hremTail1
  have hstep : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun r : ((ℕ × ℕ) × ℕ) × List Bool ↦ binTokStep r.2) := by
    refine (ComputableInPolyTime.ite (peq hrem1 (pconst 0)) hS1 hnew1).of_eq fun r ↦ ?_
    dsimp only [binTokStep]
    simp only [decide_eq_true_eq]
    split_ifs <;> simp [List.append_assoc]
  have hiter_eq : ∀ (x : ℕ × ℕ) (t : ℕ),
      iterUnary (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ binTokStep q.2)
        (fun q : ℕ × ℕ ↦ binTokState [] q.2) x t =
      iterUnary (fun q : (ℕ × ℕ) × List Bool ↦ binTokStep q.2)
        (fun p : ℕ ↦ binTokState [] p) x.2 t := by
    intro x t; induction t with
    | zero => rw [iterUnary_zero, iterUnary_zero]
    | succ t iht => simp only [iterUnary_succ] at iht ⊢; rw [iht]
  have hS_poly : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦
        iterUnary (fun q ↦ binTokStep q.2) (fun q ↦ binTokState [] q.2) p p.1) := by
    refine pfst.iterate_unary hinit hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
      fun ⟨n, d⟩ j hj ↦ ?_
    obtain ⟨bits, hbits, hst, _⟩ := binTokIter_eq d j
    rw [hiter_eq (n, d) j, hst, (binTokState_props bits (d / 2 ^ j)).1]
    have hdiv_le : d / 2 ^ j ≤ d := Nat.div_le_self d _
    have hlen : n + d ≤ (encodeProdList unaryUnit unaryUnit (n, d)).length := by simp
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hS_poly' : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦
        iterUnary (fun q ↦ binTokStep q.2) (fun p ↦ binTokState [] p) p.2 p.1) :=
    hS_poly.of_eq fun p ↦ hiter_eq p p.1
  have hhalf := pdiv (hS_poly'.comp (computableInPolyTime_length (id : List Bool → List Bool)))
    (pconst 2)
  have hk := hhalf.count_lt (pgetD (pfst.comp hS_poly') (pmul (pconst 2) psnd))
  exact (padd (pmul (pconst 2) hk) (pconst 2)).build_bool_list (pgetD (pfst.comp hS_poly') psnd)

/-- Start bit offset of the `u`-th delimited binary token inside `encodeBinaryNatList`-style list
`encL`. -/
def binTokStart (encL : List Bool) (u : ℕ) : ℕ :=
  2 * ((List.range (encL.length / 2)).filter fun p ↦
    decide (((List.range p).filter fun q ↦ !(encL.getD (2 * q) false)).length < u)).length

private lemma encodeBinaryNatList_len_even (L : List ℕ) :
    (encodeBinaryNatList L).length % 2 = 0 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction L with
  | nil => simp
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega

private lemma binaryNatList_cons_even_count (d : ℕ) (ds : List ℕ) :
    let m := (encodeBinaryNat d).length
    (∀ p < m, (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * m) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * m + 1) false = false ∧
    (∀ q, (encodeBinaryNatList (d :: ds)).getD (2 * (m + 1 + q)) false =
      (encodeBinaryNatList ds).getD (2 * q) false) ∧
    (∀ q, (encodeBinaryNatList (d :: ds)).getD (2 * (m + 1 + q) + 1) false =
      (encodeBinaryNatList ds).getD (2 * q + 1) false) ∧
    (∀ p ≤ m, ((List.range p).filter fun q ↦
      !((encodeBinaryNatList (d :: ds)).getD (2 * q) false)).length = 0) ∧
    (∀ q, ((List.range (m + 1 + q)).filter fun r ↦
      !((encodeBinaryNatList (d :: ds)).getD (2 * r) false)).length =
      ((List.range q).filter fun r ↦
        !((encodeBinaryNatList ds).getD (2 * r) false)).length + 1) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with | zero => rfl | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  set m := (encodeBinaryNat d).length
  have h1 : ∀ p < m, (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true := fun p hp ↦ by
    rw [encodeBinaryNatList_cons, List.append_assoc]; exact (haux _ _ p).1 hp
  have h2 : (encodeBinaryNatList (d :: ds)).getD (2 * m) false = false := by
    rw [encodeBinaryNatList_cons, List.append_assoc]
    simpa using (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have h3 : (encodeBinaryNatList (d :: ds)).getD (2 * m + 1) false = false := by
    rw [encodeBinaryNatList_cons, List.append_assoc]
    simpa using (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 1).2
  have h4 : ∀ q, (encodeBinaryNatList (d :: ds)).getD (2 * (m + 1 + q)) false =
      (encodeBinaryNatList ds).getD (2 * q) false := fun q ↦ by
    rw [encodeBinaryNatList_cons, List.append_assoc]
    have ht := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 2)).2
    simpa [show 2 * (m + 1 + q) = 2 * m + (2 * q + 2) by omega] using ht
  have h5 : ∀ q, (encodeBinaryNatList (d :: ds)).getD (2 * (m + 1 + q) + 1) false =
      (encodeBinaryNatList ds).getD (2 * q + 1) false := fun q ↦ by
    rw [encodeBinaryNatList_cons, List.append_assoc]
    have ht := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 3)).2
    simpa [show 2 * (m + 1 + q) + 1 = 2 * m + (2 * q + 3) by omega] using ht
  have h6 : ∀ p ≤ m, ((List.range p).filter fun q ↦
      !((encodeBinaryNatList (d :: ds)).getD (2 * q) false)).length = 0 := fun p hp ↦ by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq; rw [h1 q ((List.mem_range.mp hq).trans_le hp)]; simp
  have h7 : ∀ q, ((List.range (m + 1 + q)).filter fun r ↦
      !((encodeBinaryNatList (d :: ds)).getD (2 * r) false)).length =
      ((List.range q).filter fun r ↦
        !((encodeBinaryNatList ds).getD (2 * r) false)).length + 1 := by
    intro q
    have hsp : List.range (m + 1 + q) =
        List.range m ++ [m] ++ (List.range q).map (m + 1 + ·) := by
      induction q with
      | zero => rw [add_zero, List.range_succ]; simp
      | succ q ih =>
        rw [show m + 1 + (q + 1) = (m + 1 + q) + 1 by omega, List.range_succ, ih,
          List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rw [hsp, List.filter_append, List.filter_append, List.length_append, List.length_append,
      h6 m le_rfl, show ([m].filter fun r ↦
        !((encodeBinaryNatList (d :: ds)).getD (2 * r) false)).length = 1 by
          rw [List.filter_cons, h2]; simp]
    rw [List.filter_map, List.length_map]
    have hcongr : ((List.range q).filter ((fun r ↦
        !((encodeBinaryNatList (d :: ds)).getD (2 * r) false)) ∘ (m + 1 + ·))).length =
        ((List.range q).filter fun r ↦
          !((encodeBinaryNatList ds).getD (2 * r) false)).length := by
      congr 1; exact List.filter_congr fun r _ ↦ by
        dsimp only [Function.comp_def]; rw [h4 r]
    omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma getD_encodeBinaryNatList_slice (L : List ℕ) (u : ℕ) (hu : u < L.length) :
    let encL := encodeBinaryNatList L
    let d := L[u]'hu
    let tok := (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false]
    (List.range tok.length).map (fun i ↦ encL.getD (binTokStart encL u + i) false) = tok := by
  induction L generalizing u with
  | nil => cases hu
  | cons d ds ih =>
    have hc := binaryNatList_cons_even_count d ds
    set m := (encodeBinaryNat d).length
    have hfm : (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) =
        (List.range (2 * m)).map fun i ↦ (encodeBinaryNatList (d :: ds)).getD i false := by
      have hlen : ((encodeBinaryNat d).flatMap fun b ↦ [true, b]).length = 2 * m := by
        have h : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
          intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
        exact h _
      refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
      rw [hlen] at hi
      rw [List.getElem_map, List.getElem_range, encodeBinaryNatList_cons, List.append_assoc,
        List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega)]; rfl
    have hev := encodeBinaryNatList_len_even ds
    have hlenCons : (encodeBinaryNatList (d :: ds)).length / 2 =
        m + 1 + (encodeBinaryNatList ds).length / 2 := by
      have hfm2 : ((encodeBinaryNat d).flatMap fun b ↦ [true, b]).length = 2 * m := by
        have h : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
          intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
        exact h _
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm2]; simp; omega
    cases u with
    | zero =>
      have hstart : binTokStart (encodeBinaryNatList (d :: ds)) 0 = 0 := by
        simp [binTokStart]
      dsimp only
      rw [hstart]
      simp only [List.getElem_cons_zero, Nat.zero_add]
      have htok_len : ((encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false]).length =
          2 * m + 2 := by
        have h : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
          intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
        rw [List.length_append, h]; simp [m]
      rw [htok_len, show 2 * m + 2 = 2 * m + 1 + 1 by omega, List.range_succ, List.map_append,
        List.map_cons, List.map_nil, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, ← hfm, hc.2.1, hc.2.2.1, List.append_assoc]; rfl
    | succ u' =>
      have hu' : u' < ds.length := Nat.lt_of_succ_lt_succ hu
      have hstart : binTokStart (encodeBinaryNatList (d :: ds)) (u' + 1) =
          2 * (m + 1) + binTokStart (encodeBinaryNatList ds) u' := by
        rw [binTokStart, hlenCons, List.range_add, List.filter_append, List.length_append]
        have ha : ((List.range (m + 1)).filter fun p ↦ decide (((List.range p).filter fun q ↦
            !((encodeBinaryNatList (d :: ds)).getD (2 * q) false)).length < u' + 1)).length =
            m + 1 := by
          rw [List.filter_eq_self.mpr ?_, List.length_range]
          intro p hp
          rw [hc.2.2.2.2.2.1 p (Nat.lt_succ_iff.mp (List.mem_range.mp hp))]
          simp
        have hb : (((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).filter
            fun p ↦ decide (((List.range p).filter fun q ↦
              !((encodeBinaryNatList (d :: ds)).getD (2 * q) false)).length < u' + 1)).length =
            ((List.range ((encodeBinaryNatList ds).length / 2)).filter fun p ↦ decide
              (((List.range p).filter fun q ↦
                !((encodeBinaryNatList ds).getD (2 * q) false)).length < u')).length := by
          rw [List.filter_map, List.length_map]; congr 1
          exact List.filter_congr fun p _ ↦ by
            dsimp only [Function.comp_def]; rw [hc.2.2.2.2.2.2 p]; simp
        rw [ha, hb, binTokStart]; omega
      dsimp only
      rw [hstart]
      have hshift : ∀ i, (encodeBinaryNatList (d :: ds)).getD
          (2 * (m + 1) + binTokStart (encodeBinaryNatList ds) u' + i) false =
          (encodeBinaryNatList ds).getD (binTokStart (encodeBinaryNatList ds) u' + i) false := by
        intro i
        have hlen2 : ((encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false]).length =
            2 * (m + 1) := by
          have h : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
            intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
          rw [List.length_append, h]; simp [m]; omega
        rw [encodeBinaryNatList_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlen2]
        congr 2; omega
      have hsub := ih u' hu'
      dsimp only at hsub ⊢
      simpa only [List.getElem_cons_succ, hshift] using hsub

private lemma poly_binTokStart :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun q : List Bool × ℕ ↦ binTokStart q.1 q.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hL1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun r : (List Bool × ℕ) × ℕ ↦ r.1.1) := pfst.comp pfst
  have hL2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun s : ((List Bool × ℕ) × ℕ) × ℕ ↦ s.1.1.1) := pfst.comp hL1
  have hcnt : ComputableInPolyTime enc1 unaryUnit (fun r : (List Bool × ℕ) × ℕ ↦
      ((List.range r.2).filter fun q ↦ !(r.1.1.getD (2 * q) false)).length) :=
    psnd.count_lt (pgetD hL2 (pmul (pconst 2) psnd)).not
  have hhalf : ComputableInPolyTime enc unaryUnit (fun q : List Bool × ℕ ↦ q.1.length / 2) :=
    pdiv (pfst.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 2)
  exact pmul (pconst 2) (hhalf.count_lt (plt hcnt (pfst.comp psnd)))

/-! ### Section 3: Polytime Binary Degree Verifier `degreeMatchBin` -/

/-- Boolean polynomial-time verifier testing whether, for every vertex `u : Fin P.1.1`, the degree
`d` of `u` in the edge-bit matrix `w` matches the binary-encoded target `P.2 u`. -/
noncomputable def degreeMatchBin (p : FinFactorInput × List Bool) : Bool :=
  (List.range p.1.1.1).all fun u ↦
    let d := ((List.range p.1.1.1).filter fun v ↦ p.2.getD (u * p.1.1.1 + v) false).length
    let S := iterUnary (fun q ↦ binTokStep q.2) (fun q ↦ binTokState [] q) d p.1.1.1
    let k := ((List.range (S.length / 2)).filter fun j ↦ S.getD (2 * j) false).length
    let tok := (List.range (2 * k + 2)).map fun i ↦ S.getD i false
    let encL := encodeBinaryNatList ((List.finRange p.1.1.1).map p.1.2)
    let st := binTokStart encL u
    (List.range tok.length).all fun i ↦ tok.getD i false == encL.getD (st + i) false

lemma degreeMatchBin_def (p : FinFactorInput × List Bool) :
    degreeMatchBin p =
      (List.range p.1.1.1).all fun u ↦
        let d := ((List.range p.1.1.1).filter fun v ↦ p.2.getD (u * p.1.1.1 + v) false).length
        let S := iterUnary (fun q ↦ binTokStep q.2) (fun q ↦ binTokState [] q) d p.1.1.1
        let k := ((List.range (S.length / 2)).filter fun j ↦ S.getD (2 * j) false).length
        let tok := (List.range (2 * k + 2)).map fun i ↦ S.getD i false
        let encL := encodeBinaryNatList ((List.finRange p.1.1.1).map p.1.2)
        let st := binTokStart encL u
        (List.range tok.length).all fun i ↦ tok.getD i false == encL.getD (st + i) false := by rfl

/-- Computing `degreeMatchBin` from `encodeFinFactorInput` is in polynomial time. -/
theorem computableInPolyTime_degreeMatchBin :
    ComputableInPolyTime (encodeProdList encodeFinFactorInput (id : List Bool → List Bool))
      encodeBool degreeMatchBin := by
  let enc := encodeProdList encodeFinFactorInput (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hP1 : ComputableInPolyTime enc1 encodeFinFactorInput
      (fun q : (FinFactorInput × List Bool) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hn0 : ComputableInPolyTime enc unaryUnit
      (fun p : FinFactorInput × List Bool ↦ p.1.1.1) :=
    (pfst.comp computableInPolyTime_encodeFinFactorInput_fst).comp
      computableInPolyTime_graphNumVerts
  have hn1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (FinFactorInput × List Bool) × ℕ ↦ q.1.1.1.1) := pfst.comp hn0
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun s : ((FinFactorInput × List Bool) × ℕ) × ℕ ↦ s.1.1.1.1.1) := pfst.comp hn1
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun s : ((FinFactorInput × List Bool) × ℕ) × ℕ ↦ s.1.1.2) := pfst.comp (pfst.comp psnd)
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun s : ((FinFactorInput × List Bool) × ℕ) × ℕ ↦ s.1.2) := pfst.comp psnd
  have hd1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (FinFactorInput × List Bool) × ℕ ↦
        ((List.range q.1.1.1.1).filter fun v ↦ q.1.2.getD (q.2 * q.1.1.1.1 + v) false).length) :=
    hn1.count_lt (pgetD hw2 (padd (pmul hu2 hn2) psnd))
  have htok1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (FinFactorInput × List Bool) × ℕ ↦
        let d :=
          ((List.range q.1.1.1.1).filter fun v ↦ q.1.2.getD (q.2 * q.1.1.1.1 + v) false).length
        let S := iterUnary (fun r ↦ binTokStep r.2) (fun r ↦ binTokState [] r) d q.1.1.1.1
        let k := ((List.range (S.length / 2)).filter fun j ↦ S.getD (2 * j) false).length
        (List.range (2 * k + 2)).map fun i ↦ S.getD i false) :=
    (hn1.prodMk hd1).comp poly_binTokOfDeg
  have hencL1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (FinFactorInput × List Bool) × ℕ ↦
        encodeBinaryNatList ((List.finRange q.1.1.1.1).map q.1.1.2)) :=
    hP1.comp computableInPolyTime_encodeFinFactorInput_sndBits
  have hst1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (FinFactorInput × List Bool) × ℕ ↦
        binTokStart (encodeBinaryNatList ((List.finRange q.1.1.1.1).map q.1.1.2)) q.2) :=
    (hencL1.prodMk psnd).comp poly_binTokStart
  have htokLen1 := htok1.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have htok2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun s ↦ _) :=
    pfst.comp htok1
  have hencL2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun s ↦ _) :=
    pfst.comp hencL1
  have hst2 : ComputableInPolyTime enc2 unaryUnit (fun s ↦ _) :=
    pfst.comp hst1
  exact (hn0.forall_lt (htokLen1.forall_lt
    ((pgetD htok2 psnd).beq_bool (pgetD hencL2 (padd hst2 psnd))))).of_eq fun _ ↦ rfl

/-- Exact equivalence between `degreeMatchBin (P, w) = true` and vertex-wise degree matching
`((List.range P.1.1).filter fun v ↦ w.getD (u.1 * P.1.1 + v) false).length = P.2 u`. -/
theorem degreeMatchBin_iff (P : FinFactorInput) (w : List Bool) :
    degreeMatchBin (P, w) = true ↔
      ∀ u : Fin P.1.1,
        ((List.range P.1.1).filter fun v ↦ w.getD (u.1 * P.1.1 + v) false).length = P.2 u := by
  rcases P with ⟨X, f⟩
  rw [degreeMatchBin_def, List.all_eq_true]
  simp only [List.mem_range, List.all_eq_true, beq_iff_eq]
  constructor
  · intro hdegMatch u
    set d := ((List.range X.1).filter fun v ↦ w.getD (u.1 * X.1 + v) false).length
    have hd_le : d ≤ X.1 := (List.length_filter_le _ _).trans (by simp)
    have htok := extractBinTok_eq d X.1 hd_le
    have hm := hdegMatch u.1 u.2
    dsimp only at htok hm
    rw [htok] at hm
    have hslice := getD_encodeBinaryNatList_slice ((List.finRange X.1).map f) u.1 (by simp [u.2])
    have hget_f : ((List.finRange X.1).map f)[u.1]'(by simp [u.2]) = f u := by simp
    rw [hget_f] at hslice
    dsimp only at hslice
    set tokD := (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false]
    set tokF := (encodeBinaryNat (f u)).flatMap (fun b ↦ [true, b]) ++ [false, false]
    have hd_eq_slice : tokD = (List.range tokD.length).map (fun i ↦
        (encodeBinaryNatList ((List.finRange X.1).map f)).getD
          (binTokStart (encodeBinaryNatList ((List.finRange X.1).map f)) u.1 + i) false) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [List.getElem_map, List.getElem_range, ← hm i hi, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]; rfl
    have hfmLen : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
      intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
    have htok_lenD : tokD.length = 2 * (encodeBinaryNat d).length + 2 := by
      rw [List.length_append, hfmLen]; simp
    have htok_lenF : tokF.length = 2 * (encodeBinaryNat (f u)).length + 2 := by
      rw [List.length_append, hfmLen]; simp
    have htok_even : ∀ (bs : List Bool) (j : ℕ),
        let tok := bs.flatMap (fun x ↦ [true, x]) ++ [false, false]
        (j < bs.length → tok.getD (2 * j) false = true) ∧
        tok.getD (2 * bs.length) false = false := by
      intro bs j; induction bs generalizing j with
      | nil => exact ⟨fun h ↦ by simp at h, rfl⟩
      | cons x xs ih =>
        refine ⟨fun hj ↦ ?_, ?_⟩
        · cases j with
          | zero => rfl
          | succ j' => simpa [show 2 * (j' + 1) = 2 * j' + 2 by omega] using
              (ih j').1 (Nat.lt_of_succ_lt_succ hj)
        · simpa [show 2 * (xs.length + 1) = 2 * xs.length + 2 by omega] using (ih 0).2
    have hagree : ∀ i < min tokD.length tokF.length, tokD.getD i false = tokF.getD i false := by
      intro i hi
      have h1 := congrArg (fun L : List Bool ↦ L.getD i false) hd_eq_slice
      have h2 := congrArg (fun L : List Bool ↦ L.getD i false) hslice
      have hiD : i < tokD.length := lt_of_lt_of_le hi (min_le_left _ _)
      have hiF : i < tokF.length := lt_of_lt_of_le hi (min_le_right _ _)
      have hg1 : ((List.range tokD.length).map fun k ↦
          (encodeBinaryNatList ((List.finRange X.1).map f)).getD
            (binTokStart (encodeBinaryNatList ((List.finRange X.1).map f)) u.1 + k) false).getD
            i false =
          (encodeBinaryNatList ((List.finRange X.1).map f)).getD
            (binTokStart (encodeBinaryNatList ((List.finRange X.1).map f)) u.1 + i) false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp [hiD])]; simp
      have hg2 : ((List.range tokF.length).map fun k ↦
          (encodeBinaryNatList ((List.finRange X.1).map f)).getD
            (binTokStart (encodeBinaryNatList ((List.finRange X.1).map f)) u.1 + k) false).getD
            i false =
          (encodeBinaryNatList ((List.finRange X.1).map f)).getD
            (binTokStart (encodeBinaryNatList ((List.finRange X.1).map f)) u.1 + i) false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp [hiF])]; simp
      rw [hg1] at h1; rw [hg2] at h2; exact h1.trans h2
    have hlen_eq : (encodeBinaryNat d).length = (encodeBinaryNat (f u)).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hi : 2 * (encodeBinaryNat d).length < min tokD.length tokF.length := by omega
        have ha := hagree _ hi
        rw [(htok_even (encodeBinaryNat d) (encodeBinaryNat d).length).2,
          (htok_even (encodeBinaryNat (f u)) (encodeBinaryNat d).length).1 hlt] at ha
        cases ha
      · have hi : 2 * (encodeBinaryNat (f u)).length < min tokD.length tokF.length := by omega
        have ha := hagree _ hi
        rw [(htok_even (encodeBinaryNat d) (encodeBinaryNat (f u)).length).1 hlt,
          (htok_even (encodeBinaryNat (f u)) (encodeBinaryNat (f u)).length).2] at ha
        cases ha
    have htok_eq : tokD = tokF := by
      refine List.ext_getElem (by omega) fun i hi _ ↦ ?_
      have hi' : i < min tokD.length tokF.length := by omega
      have ha := hagree i hi'
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by omega : i < tokF.length)] using ha
    have hbin_eq : encodeBinaryNatList [d] = encodeBinaryNatList [f u] := by
      simpa [encodeBinaryNatList_cons, tokD, tokF] using htok_eq
    have hl_eq := encodeBinaryNatList_injective hbin_eq
    exact congrArg (fun L : List ℕ ↦ L.headD 0) hl_eq
  · intro hdeg u hu
    have hdeg_le : ((List.range X.1).filter fun v ↦ w.getD (u * X.1 + v) false).length ≤ X.1 :=
      (List.length_filter_le _ _).trans (by simp)
    have htok := extractBinTok_eq
      ((List.range X.1).filter fun v ↦ w.getD (u * X.1 + v) false).length X.1 hdeg_le
    have hslice := getD_encodeBinaryNatList_slice ((List.finRange X.1).map f) u (by simp [hu])
    have hget_f : ((List.finRange X.1).map f)[u]'(by simp [hu]) = f ⟨u, hu⟩ := by simp
    rw [hget_f, ← hdeg ⟨u, hu⟩] at hslice
    dsimp only at htok hslice ⊢
    rw [htok]
    intro i hi
    have hcon := congrArg (fun L : List Bool ↦ L.getD i false) hslice
    have hL : ((List.range (((encodeBinaryNat ((List.range X.1).filter fun v ↦
          w.getD (u * X.1 + v) false).length).flatMap (fun b ↦ [true, b]) ++
          [false, false]).length)).map fun i ↦
          (encodeBinaryNatList ((List.finRange X.1).map f)).getD
            (binTokStart (encodeBinaryNatList ((List.finRange X.1).map f)) u + i) false).getD
            i false =
        (encodeBinaryNatList ((List.finRange X.1).map f)).getD
          (binTokStart (encodeBinaryNatList ((List.finRange X.1).map f)) u + i) false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_range]; exact hi)]; simp
    rw [← hL, hcon, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

end Papers.arxiv_2311_09042
