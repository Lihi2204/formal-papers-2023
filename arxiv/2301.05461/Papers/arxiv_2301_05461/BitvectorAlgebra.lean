module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Endre Boros, Kazuhisa
   Makino, "Hypergraph Horn functions", arXiv:2301.05461, https://arxiv.org/abs/2301.05461.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2301_05461.Encodings
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Hypergraph Horn Functions: Polynomial-Time Bitvector Set Algebra

Unary prefix scanners, list slice primitives, bitvector set algebra operations on `List Bool`
matching `bitVec n`, `Finset` bridge lemmas, and polynomial-time computability witnesses
supporting the complexity formalization of *Hypergraph Horn Functions*
(`hypergraph_horn.tex`, Section 5), placed strictly inside
`Papers.arxiv_2301_05461`.

## Main declarations

- **Unary scanners and slices**: `firstFalseIdx`, `listTake`, `listDrop`, their `*_def` and
  semantic characterization lemmas, and `ComputableInPolyTime` theorems.
- **Bitvector set algebra**: `bvEmpty`, `bvUniv`, `bvSingle`, `bvSubset`, `bvEq`, `bvDisjoint`,
  `bvUnion`, `bvInter`, `bvSdiff`, `bvCompl`, `bvInsert`, `bvErase`, `bvCard`, together with
  `*_def`, length lemmas, `bitVec` bridge lemmas, and `ComputableInPolyTime` theorems.
- **Unary encoding computability**: `computableInPolyTime_encodeUnary`.

## Source correspondence

- `hypergraph_horn.tex` (Section 5: polynomial-time operations on
  bitvector representations of vertex subsets).
-/

public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Computability

/-! ### 0. Internal Polynomial-Time Combinators and Bitvector Helpers -/

section InternalHelpers

private abbrev idBV : List Bool → List Bool := id
private abbrev encBV2 := encodeProdList idBV idBV
private abbrev encBVNat := encodeProdList idBV unaryUnit

private lemma p_l {α β γ αΓ βΓ γΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → γ}
    (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea eb) ec (fun p ↦ f p.1) :=
  (computableInPolyTime_fst ea eb).comp hf

private lemma p_r {α β γ αΓ βΓ γΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {g : β → γ}
    (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTime (encodeProdList ea eb) ec (fun p ↦ g p.2) :=
  (computableInPolyTime_snd ea eb).comp hg

private lemma p_len {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea idBV f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length idBV)

private lemma p_app {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idBV f) (hg : ComputableInPolyTime ea idBV g) :
    ComputableInPolyTime ea idBV (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma p_cons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea idBV f) :
    ComputableInPolyTime ea idBV (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma p_getD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {i : α → ℕ}
    (hf : ComputableInPolyTime ea idBV f) (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (i x) false) :=
  (hf.prodMk hi).comp computableInPolyTime_list_getD

private lemma p_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma p_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma p_le {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma getD_bitVec_nat {n : ℕ} (S : Finset (Fin n)) {k : ℕ} (hk : k < n) :
    (bitVec n S).getD k false = decide ((⟨k, hk⟩ : Fin n) ∈ S) :=
  getD_bitVec_fin S ⟨k, hk⟩

private lemma range_map_eq_bitVec {n : ℕ} (f : ℕ → Bool) (S : Finset (Fin n))
    (h : ∀ k (_hk : k < n), f k = decide ((⟨k, _hk⟩ : Fin n) ∈ S)) :
    (List.range n).map f = bitVec n S := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  have hkn : k < n := by simpa using hk
  simp only [List.getElem_map, List.getElem_range, bitVec_def, List.getElem_finRange, Fin.cast_mk]
  exact h k hkn

private lemma all_range_eq_decide {n : ℕ} (P : ℕ → Bool) {Q : Prop} [Decidable Q]
    (h : (∀ k (_hk : k < n), P k = true) ↔ Q) : (List.range n).all P = decide Q := by
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  simpa only [List.mem_range] using h

private lemma p_bv2_all (op : Bool → Bool → Bool)
    (hop : ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ op p.1 p.2)) :
    ComputableInPolyTime encBV2 encodeBool
      (fun p ↦ (List.range p.1.length).all fun i ↦ op (p.1.getD i false) (p.2.getD i false)) := by
  let enc1 := encodeProdList encBV2 unaryUnit
  have hxs0 : ComputableInPolyTime encBV2 idBV (fun p : List Bool × List Bool ↦ p.1) :=
    computableInPolyTime_fst idBV idBV
  have hxs1 : ComputableInPolyTime enc1 idBV (fun q : (List Bool × List Bool) × ℕ ↦ q.1.1) :=
    p_l hxs0
  have hys1 : ComputableInPolyTime enc1 idBV (fun q : (List Bool × List Bool) × ℕ ↦ q.1.2) :=
    p_l (computableInPolyTime_snd idBV idBV)
  have hi1 : ComputableInPolyTime enc1 unaryUnit (fun q : (List Bool × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd encBV2 unaryUnit
  exact (p_len hxs0).forall_lt (((p_getD hxs1 hi1).prodMk (p_getD hys1 hi1)).comp hop)

private lemma p_bv2_map (bd : List Bool → List Bool → ℕ) (op : Bool → Bool → Bool)
    (hbd : ComputableInPolyTime encBV2 unaryUnit (fun p ↦ bd p.1 p.2))
    (hop : ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ op p.1 p.2)) :
    ComputableInPolyTime encBV2 idBV
      (fun p ↦ (List.range (bd p.1 p.2)).map fun i ↦ op (p.1.getD i false) (p.2.getD i false)) := by
  let enc1 := encodeProdList encBV2 unaryUnit
  have hxs1 : ComputableInPolyTime enc1 idBV (fun q : (List Bool × List Bool) × ℕ ↦ q.1.1) :=
    p_l (computableInPolyTime_fst idBV idBV)
  have hys1 : ComputableInPolyTime enc1 idBV (fun q : (List Bool × List Bool) × ℕ ↦ q.1.2) :=
    p_l (computableInPolyTime_snd idBV idBV)
  have hi1 : ComputableInPolyTime enc1 unaryUnit (fun q : (List Bool × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd encBV2 unaryUnit
  exact hbd.build_bool_list (((p_getD hxs1 hi1).prodMk (p_getD hys1 hi1)).comp hop)

private lemma p_len1 :
    ComputableInPolyTime encBV2 unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
  p_len (computableInPolyTime_fst idBV idBV)

private lemma p_len2 :
    ComputableInPolyTime encBV2 unaryUnit (fun p : List Bool × List Bool ↦ p.2.length) :=
  p_len (computableInPolyTime_snd idBV idBV)

private lemma p_bvReplicate (b : Bool) :
    ComputableInPolyTime unaryUnit idBV (fun n ↦ List.replicate n b) :=
  ((computableInPolyTime_id unaryUnit).prodMk
    (computableInPolyTime_const unaryUnit encodeBool b)).comp
    computableInPolyTime_list_replicate

private lemma p_bvSet (b : Bool) :
    ComputableInPolyTime encBVNat idBV (fun p ↦ p.1.set p.2 b) :=
  (((computableInPolyTime_fst idBV unaryUnit).prodMk
    (computableInPolyTime_snd idBV unaryUnit)).prodMk
    (computableInPolyTime_const encBVNat encodeBool b)).comp computableInPolyTime_list_set

end InternalHelpers

/-! ### 1. Unary Prefix Scanners and Slice Primitives on `List Bool` -/

section ScannersAndSlices

/-- Length of the initial `true` prefix of `L : List Bool`, recovering `n` from
`encodeUnary n ++ rest`. -/
@[expose] def firstFalseIdx (L : List Bool) : ℕ :=
  (iterUnary
    (fun p : (List Bool × ℕ) × List Bool ↦
      if p.1.1.getD p.1.2 false && decide (p.2.length = p.1.2) then true :: p.2 else p.2)
    (fun _ ↦ []) L L.length).length

lemma firstFalseIdx_def (L : List Bool) :
    firstFalseIdx L =
      (iterUnary
        (fun p : (List Bool × ℕ) × List Bool ↦
          if p.1.1.getD p.1.2 false && decide (p.2.length = p.1.2) then true :: p.2 else p.2)
        (fun _ ↦ []) L L.length).length := rfl

private lemma getD_encodeUnary_append_lt {n k : ℕ} (rest : List Bool) (hk : k < n) :
    (encodeUnary n ++ rest).getD k false = true := by
  rw [encodeUnary_def, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hk]), List.getElem?_eq_getElem (by simp [hk])]; simp

private lemma getD_encodeUnary_append_eq (n : ℕ) (rest : List Bool) :
    (encodeUnary n ++ rest).getD n false = false := by
  rw [encodeUnary_def, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]; simp

private lemma length_iterUnary_firstFalseIdx_le (L : List Bool) (k : ℕ) :
    (iterUnary
      (fun p : (List Bool × ℕ) × List Bool ↦
        if p.1.1.getD p.1.2 false && decide (p.2.length = p.1.2) then true :: p.2 else p.2)
      (fun _ ↦ []) L k).length ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterUnary_succ]; dsimp only; split_ifs
    · simp only [List.length_cons]; omega
    · omega

/-- Scanning `encodeUnary n ++ rest` recovers `n`. -/
@[simp, grind =]
theorem firstFalseIdx_encodeUnary_append (n : ℕ) (rest : List Bool) :
    firstFalseIdx (encodeUnary n ++ rest) = n := by
  let step : (List Bool × ℕ) × List Bool → List Bool := fun p ↦
    if p.1.1.getD p.1.2 false && decide (p.2.length = p.1.2) then true :: p.2 else p.2
  have hle : ∀ k ≤ n, (iterUnary step (fun _ ↦ []) (encodeUnary n ++ rest) k).length = k := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ]; dsimp only [step]
      rw [getD_encodeUnary_append_lt rest (by omega), ih (by omega)]
      simp only [decide_true, Bool.and_self, ↓reduceIte, List.length_cons]; rw [ih (by omega)]
  have hge : ∀ d, (iterUnary step (fun _ ↦ []) (encodeUnary n ++ rest) (n + d)).length = n := by
    intro d; induction d with
    | zero => exact hle n le_rfl
    | succ d ih =>
      rw [Nat.add_succ, iterUnary_succ]; dsimp only [step]
      by_cases hd0 : d = 0
      · subst hd0; rw [Nat.add_zero, getD_encodeUnary_append_eq]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih
      · have hne : n ≠ n + d := by omega
        rw [ih]; simp only [decide_eq_false hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
  have hlen : (encodeUnary n ++ rest).length = n + (1 + rest.length) := by
    simp [length_encodeUnary]; omega
  rw [firstFalseIdx_def, hlen]; exact hge (1 + rest.length)

/-- Computing `firstFalseIdx` on `List Bool` is in polynomial time. -/
theorem computableInPolyTime_firstFalseIdx :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit firstFalseIdx := by
  let encS := encodeProdList encBVNat idBV
  have hL : ComputableInPolyTime encS idBV (fun p : (List Bool × ℕ) × List Bool ↦ p.1.1) :=
    p_l (p_l (computableInPolyTime_id idBV))
  have hk : ComputableInPolyTime encS unaryUnit (fun p : (List Bool × ℕ) × List Bool ↦ p.1.2) :=
    p_l (p_r (computableInPolyTime_id unaryUnit))
  have hacc : ComputableInPolyTime encS idBV (fun p : (List Bool × ℕ) × List Bool ↦ p.2) :=
    computableInPolyTime_snd encBVNat idBV
  let step : (List Bool × ℕ) × List Bool → List Bool := fun p ↦
    if p.1.1.getD p.1.2 false && decide (p.2.length = p.1.2) then true :: p.2 else p.2
  have hstep : ComputableInPolyTime encS idBV step :=
    ((p_getD hL hk).and (p_eq (p_len hacc) hk)).ite
      (p_cons (computableInPolyTime_const encS encodeBool true) hacc) hacc
  have hiter := (computableInPolyTime_length idBV).iterate_unary
    (computableInPolyTime_const idBV idBV []) hstep Polynomial.X fun L j hj ↦ by
      simpa only [Polynomial.eval_X, id_eq] using (length_iterUnary_firstFalseIdx_le L j).trans hj
  exact (p_len hiter).of_eq fun _ ↦ rfl

/-- Prefix slice `(L, n) ↦ L.take n` constructed via bounded list building. -/
@[expose] def listTake (p : List Bool × ℕ) : List Bool :=
  (List.range (if p.2 ≤ p.1.length then p.2 else p.1.length)).map fun i ↦ p.1.getD i false

lemma listTake_def (p : List Bool × ℕ) :
    listTake p = (List.range (if p.2 ≤ p.1.length then p.2 else p.1.length)).map
      fun i ↦ p.1.getD i false := rfl

/-- `listTake p` equals `p.1.take p.2`. -/
@[simp, grind =] theorem listTake_eq_take (p : List Bool × ℕ) : listTake p = p.1.take p.2 := by
  refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
  · simp only [listTake_def, List.length_map, List.length_range,
    List.length_take]; split_ifs <;> omega
  · simp only [listTake_def, List.getElem_map, List.getElem_range, List.getElem_take]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_take] at hk2; omega), Option.getD_some]

/-- Computing `listTake` is in polynomial time. -/
theorem computableInPolyTime_listTake :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) listTake := by
  have hL0 := computableInPolyTime_fst idBV unaryUnit
  have hn0 := computableInPolyTime_snd idBV unaryUnit
  exact (((p_le hn0 (p_len hL0)).ite hn0 (p_len hL0)).build_bool_list
    (p_getD (p_l hL0) (computableInPolyTime_snd encBVNat unaryUnit))).of_eq fun p ↦ by
      simp only [listTake_def, decide_eq_true_eq]

/-- Suffix slice `(L, n) ↦ L.drop n` constructed via bounded list building. -/
@[expose] def listDrop (p : List Bool × ℕ) : List Bool :=
  (List.range (p.1.length - p.2)).map fun i ↦ p.1.getD (p.2 + i) false

lemma listDrop_def (p : List Bool × ℕ) :
    listDrop p = (List.range (p.1.length - p.2)).map fun i ↦ p.1.getD (p.2 + i) false := rfl

/-- `listDrop p` equals `p.1.drop p.2`. -/
@[simp, grind =] theorem listDrop_eq_drop (p : List Bool × ℕ) : listDrop p = p.1.drop p.2 := by
  refine List.ext_getElem (by simp [listDrop_def]) fun k hk1 hk2 ↦ ?_
  simp only [listDrop_def, List.getElem_map, List.getElem_range, List.getElem_drop]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp only [List.length_drop] at hk2; omega), Option.getD_some]

/-- Computing `listDrop` is in polynomial time. -/
theorem computableInPolyTime_listDrop :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) listDrop := by
  have hL0 := computableInPolyTime_fst idBV unaryUnit
  have hn0 := computableInPolyTime_snd idBV unaryUnit
  exact ((((p_len hL0).prodMk hn0).comp computableInPolyTime_sub_unary).build_bool_list
    (p_getD (p_l hL0)
      (p_add (p_l hn0) (computableInPolyTime_snd encBVNat unaryUnit)))).of_eq fun _ ↦ rfl

end ScannersAndSlices

/-! ### 2. Bitvector Set Algebra (`List Bool` matching `bitVec n`) -/

section BitvectorAlgebra

/-- Empty bitvector of length `n`, representing `bitVec n ∅`. -/
@[expose] def bvEmpty (n : ℕ) : List Bool := List.replicate n false
lemma bvEmpty_def (n : ℕ) : bvEmpty n = List.replicate n false := rfl
@[grind =] lemma length_bvEmpty (n : ℕ) : (bvEmpty n).length = n := by simp [bvEmpty_def]
@[simp, grind =] theorem bvEmpty_eq_bitVec (n : ℕ) : bvEmpty n = bitVec n ∅ :=
  List.ext_getElem (by simp [length_bvEmpty]) fun k hk _ ↦ by simp [bvEmpty_def, bitVec_def]
/-- Computing `bvEmpty` is in polynomial time. -/
theorem computableInPolyTime_bvEmpty :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) bvEmpty :=
  (p_bvReplicate false).of_eq fun _ ↦ rfl

/-- Universal bitvector of length `n`, representing `bitVec n Finset.univ`. -/
@[expose] def bvUniv (n : ℕ) : List Bool := List.replicate n true
lemma bvUniv_def (n : ℕ) : bvUniv n = List.replicate n true := rfl
@[grind =] lemma length_bvUniv (n : ℕ) : (bvUniv n).length = n := by simp [bvUniv_def]
@[simp, grind =] theorem bvUniv_eq_bitVec (n : ℕ) : bvUniv n = bitVec n Finset.univ :=
  List.ext_getElem (by simp [length_bvUniv]) fun k hk _ ↦ by simp [bvUniv_def, bitVec_def]
/-- Computing `bvUniv` is in polynomial time. -/
theorem computableInPolyTime_bvUniv :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) bvUniv :=
  (p_bvReplicate true).of_eq fun _ ↦ rfl

/-- Singleton bitvector `(n, v) ↦ bitVec n {v}`. -/
@[expose] def bvSingle (n v : ℕ) : List Bool := (List.range n).map fun i ↦ decide (i = v)
lemma bvSingle_def (n v : ℕ) : bvSingle n v = (List.range n).map fun i ↦ decide (i = v) := rfl
@[simp, grind =] lemma length_bvSingle (n v : ℕ) : (bvSingle n v).length = n := by
  simp [bvSingle_def]
/-- For `v : Fin n`, `bvSingle n v.1` equals `bitVec n {v}`. -/
@[simp, grind =] theorem bvSingle_eq_bitVec {n : ℕ} (v : Fin n) : bvSingle n v.1 = bitVec n {v} :=
  bvSingle_def n v.1 ▸ range_map_eq_bitVec _ _ fun _ _ ↦ by simp [Fin.ext_iff]
/-- Computing `bvSingle` is in polynomial time. -/
theorem computableInPolyTime_bvSingle :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ bvSingle p.1 p.2) :=
  ((computableInPolyTime_fst unaryUnit unaryUnit).build_bool_list
    (p_eq (computableInPolyTime_snd (encodeProdList unaryUnit unaryUnit) unaryUnit)
      (p_l (computableInPolyTime_snd unaryUnit unaryUnit)))).of_eq fun _ ↦ rfl

/-- Bitwise subset test `xs ⊆ ys` on bitvectors. -/
@[expose] def bvSubset (xs ys : List Bool) : Bool :=
  (List.range xs.length).all fun i ↦ !(xs.getD i false) || ys.getD i false
lemma bvSubset_def (xs ys : List Bool) : bvSubset xs ys =
    (List.range xs.length).all fun i ↦ !(xs.getD i false) || ys.getD i false := rfl
/-- `bvSubset (bitVec n S) (bitVec n T)` equals `decide (S ⊆ T)`. -/
@[simp, grind =] theorem bvSubset_bitVec {n : ℕ} (S T : Finset (Fin n)) :
    bvSubset (bitVec n S) (bitVec n T) = decide (S ⊆ T) := by
  rw [bvSubset_def, length_bitVec]
  refine all_range_eq_decide _ ⟨fun h v hv ↦ ?_, fun h k hk ↦ ?_⟩
  · have h0 := h v.1 v.2
    rw [getD_bitVec_nat S v.2, getD_bitVec_nat T v.2] at h0; simpa [hv] using h0
  · rw [getD_bitVec_nat S hk, getD_bitVec_nat T hk]
    by_cases hkS : (⟨k, hk⟩ : Fin n) ∈ S
    · simp [hkS, h hkS]
    · simp [hkS]
/-- Computing `bvSubset` is in polynomial time. -/
theorem computableInPolyTime_bvSubset :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ bvSubset p.1 p.2) :=
  (p_bv2_all (fun a b ↦ !a || b) ((computableInPolyTime_fst encodeBool encodeBool).not.or
    (computableInPolyTime_snd encodeBool encodeBool))).of_eq fun _ ↦ rfl

/-- Bitvector equality test `xs == ys`. -/
@[expose] def bvEq (xs ys : List Bool) : Bool :=
  decide (xs.length = ys.length) &&
    (List.range xs.length).all fun i ↦ xs.getD i false == ys.getD i false
lemma bvEq_def (xs ys : List Bool) : bvEq xs ys = (decide (xs.length = ys.length) &&
    (List.range xs.length).all fun i ↦ xs.getD i false == ys.getD i false) := rfl
/-- `bvEq xs ys` equals `decide (xs = ys)`. -/
@[simp, grind =] theorem bvEq_eq_decide (xs ys : List Bool) : bvEq xs ys = decide (xs = ys) := by
  rw [bvEq_def, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, hall⟩; refine List.ext_getElem hlen fun k hk _ ↦ ?_
    have h1 := hall k (List.mem_range.mpr hk)
    simp only [beq_iff_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlen ▸ hk)] at h1; exact h1
  · rintro rfl; exact ⟨rfl, fun _ _ ↦ by simp⟩
/-- `bvEq (bitVec n S) (bitVec n T)` equals `decide (S = T)`. -/
theorem bvEq_bitVec {n : ℕ} (S T : Finset (Fin n)) :
    bvEq (bitVec n S) (bitVec n T) = decide (S = T) := by simp [bitVec_inj]
/-- Computing `bvEq` is in polynomial time. -/
theorem computableInPolyTime_bvEq :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ bvEq p.1 p.2) :=
  ((p_eq p_len1 p_len2).and (p_bv2_all (fun a b ↦ a == b)
    ((computableInPolyTime_fst encodeBool encodeBool).beq_bool
      (computableInPolyTime_snd encodeBool encodeBool)))).of_eq fun _ ↦ rfl

/-- Bitwise disjointness test `Disjoint xs ys`. -/
@[expose] def bvDisjoint (xs ys : List Bool) : Bool :=
  (List.range xs.length).all fun i ↦ !(xs.getD i false && ys.getD i false)
lemma bvDisjoint_def (xs ys : List Bool) : bvDisjoint xs ys =
    (List.range xs.length).all fun i ↦ !(xs.getD i false && ys.getD i false) := rfl
/-- `bvDisjoint (bitVec n S) (bitVec n T)` equals `decide (Disjoint S T)`. -/
@[simp, grind =] theorem bvDisjoint_bitVec {n : ℕ} (S T : Finset (Fin n)) :
    bvDisjoint (bitVec n S) (bitVec n T) = decide (Disjoint S T) := by
  rw [bvDisjoint_def, length_bitVec]; refine all_range_eq_decide _ ?_; rw [Finset.disjoint_left]
  refine ⟨fun h v hvS hvT ↦ ?_, fun h k hk ↦ ?_⟩
  · have h0 := h v.1 v.2
    rw [getD_bitVec_nat S v.2, getD_bitVec_nat T v.2] at h0; simp [hvS, hvT] at h0
  · rw [getD_bitVec_nat S hk, getD_bitVec_nat T hk]
    by_cases hkS : (⟨k, hk⟩ : Fin n) ∈ S
    · simp [hkS, h hkS]
    · simp [hkS]
/-- Computing `bvDisjoint` is in polynomial time. -/
theorem computableInPolyTime_bvDisjoint :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ bvDisjoint p.1 p.2) :=
  (p_bv2_all (fun a b ↦ !(a && b)) ((computableInPolyTime_fst encodeBool encodeBool).and
    (computableInPolyTime_snd encodeBool encodeBool)).not).of_eq fun _ ↦ rfl

/-- Bitwise union `xs ∪ ys`. -/
@[expose] def bvUnion (xs ys : List Bool) : List Bool :=
  (List.range (if xs.length ≤ ys.length then ys.length else xs.length)).map
    fun i ↦ xs.getD i false || ys.getD i false
lemma bvUnion_def (xs ys : List Bool) : bvUnion xs ys =
    (List.range (if xs.length ≤ ys.length then ys.length else xs.length)).map
      fun i ↦ xs.getD i false || ys.getD i false := rfl
@[simp, grind =] lemma length_bvUnion (xs ys : List Bool) :
    (bvUnion xs ys).length = max xs.length ys.length := by simp [bvUnion_def]; split_ifs <;> omega
/-- `bvUnion (bitVec n S) (bitVec n T)` equals `bitVec n (S ∪ T)`. -/
@[simp, grind =] theorem bvUnion_bitVec {n : ℕ} (S T : Finset (Fin n)) :
    bvUnion (bitVec n S) (bitVec n T) = bitVec n (S ∪ T) := by
  simp only [bvUnion_def, length_bitVec, le_refl, ↓reduceIte]
  exact range_map_eq_bitVec _ _ fun k hk ↦ by
    simp only [getD_bitVec_nat S hk, getD_bitVec_nat T hk, Finset.mem_union, Bool.decide_or]
/-- Computing `bvUnion` is in polynomial time. -/
theorem computableInPolyTime_bvUnion :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ bvUnion p.1 p.2) :=
  (p_bv2_map (fun xs ys ↦ if xs.length ≤ ys.length then ys.length else xs.length)
    (fun a b ↦ a || b)
    (((p_le p_len1 p_len2).ite p_len2 p_len1).of_eq fun _ ↦ by simp only [decide_eq_true_eq])
    ((computableInPolyTime_fst encodeBool encodeBool).or
      (computableInPolyTime_snd encodeBool encodeBool))).of_eq fun _ ↦ rfl

/-- Bitwise intersection `xs ∩ ys`. -/
@[expose] def bvInter (xs ys : List Bool) : List Bool :=
  (List.range (if xs.length ≤ ys.length then xs.length else ys.length)).map
    fun i ↦ xs.getD i false && ys.getD i false
lemma bvInter_def (xs ys : List Bool) : bvInter xs ys =
    (List.range (if xs.length ≤ ys.length then xs.length else ys.length)).map
      fun i ↦ xs.getD i false && ys.getD i false := rfl
@[simp, grind =] lemma length_bvInter (xs ys : List Bool) :
    (bvInter xs ys).length = min xs.length ys.length := by simp [bvInter_def]; split_ifs <;> omega
/-- `bvInter (bitVec n S) (bitVec n T)` equals `bitVec n (S ∩ T)`. -/
@[simp, grind =] theorem bvInter_bitVec {n : ℕ} (S T : Finset (Fin n)) :
    bvInter (bitVec n S) (bitVec n T) = bitVec n (S ∩ T) := by
  simp only [bvInter_def, length_bitVec, le_refl, ↓reduceIte]
  exact range_map_eq_bitVec _ _ fun k hk ↦ by
    simp only [getD_bitVec_nat S hk, getD_bitVec_nat T hk, Finset.mem_inter, Bool.decide_and]
/-- Computing `bvInter` is in polynomial time. -/
theorem computableInPolyTime_bvInter :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ bvInter p.1 p.2) :=
  (p_bv2_map (fun xs ys ↦ if xs.length ≤ ys.length then xs.length else ys.length)
    (fun a b ↦ a && b)
    (((p_le p_len1 p_len2).ite p_len1 p_len2).of_eq fun _ ↦ by simp only [decide_eq_true_eq])
    ((computableInPolyTime_fst encodeBool encodeBool).and
      (computableInPolyTime_snd encodeBool encodeBool))).of_eq fun _ ↦ rfl

/-- Bitwise set difference `xs \ ys`. -/
@[expose] def bvSdiff (xs ys : List Bool) : List Bool :=
  (List.range xs.length).map fun i ↦ xs.getD i false && !(ys.getD i false)
lemma bvSdiff_def (xs ys : List Bool) : bvSdiff xs ys =
    (List.range xs.length).map fun i ↦ xs.getD i false && !(ys.getD i false) := rfl
@[simp, grind =] lemma length_bvSdiff (xs ys : List Bool) : (bvSdiff xs ys).length = xs.length := by
  simp [bvSdiff_def]
/-- `bvSdiff (bitVec n S) (bitVec n T)` equals `bitVec n (S \ T)`. -/
@[simp, grind =] theorem bvSdiff_bitVec {n : ℕ} (S T : Finset (Fin n)) :
    bvSdiff (bitVec n S) (bitVec n T) = bitVec n (S \ T) := by
  rw [bvSdiff_def, length_bitVec]
  exact range_map_eq_bitVec _ _ fun k hk ↦ by
    simp only [getD_bitVec_nat S hk, getD_bitVec_nat T hk, Finset.mem_sdiff, Bool.decide_and,
      decide_not]
/-- Computing `bvSdiff` is in polynomial time. -/
theorem computableInPolyTime_bvSdiff :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ bvSdiff p.1 p.2) :=
  (p_bv2_map (fun xs _ ↦ xs.length) (fun a b ↦ a && !b)
    (p_len (computableInPolyTime_fst idBV idBV))
    ((computableInPolyTime_fst encodeBool encodeBool).and
      (computableInPolyTime_snd encodeBool encodeBool).not)).of_eq fun _ ↦ rfl

/-- Bitwise complement `xsᶜ`. -/
@[expose] def bvCompl (xs : List Bool) : List Bool := xs.map Bool.not
lemma bvCompl_def (xs : List Bool) : bvCompl xs = xs.map Bool.not := rfl
@[simp, grind =] lemma length_bvCompl (xs : List Bool) : (bvCompl xs).length = xs.length := by
  simp [bvCompl_def]
/-- `bvCompl (bitVec n S)` equals `bitVec n Sᶜ`. -/
@[simp, grind =] theorem bvCompl_bitVec {n : ℕ} (S : Finset (Fin n)) :
    bvCompl (bitVec n S) = bitVec n Sᶜ := by
  rw [bvCompl_def, bitVec_def, List.map_map, bitVec_def]; congr 1; funext i; simp
/-- Computing `bvCompl` is in polynomial time. -/
theorem computableInPolyTime_bvCompl :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) bvCompl :=
  (computableInPolyTime_map Bool.not).of_eq fun _ ↦ rfl

/-- Bitwise element insertion `insert v S`. -/
@[expose] def bvInsert (xs : List Bool) (v : ℕ) : List Bool := xs.set v true
lemma bvInsert_def (xs : List Bool) (v : ℕ) : bvInsert xs v = xs.set v true := rfl
@[simp, grind =] lemma length_bvInsert (xs : List Bool) (v : ℕ) :
    (bvInsert xs v).length = xs.length := by simp [bvInsert_def]
/-- For `v : Fin n`, `bvInsert (bitVec n S) v.1` equals `bitVec n (insert v S)`. -/
@[simp, grind =] theorem bvInsert_bitVec {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    bvInsert (bitVec n S) v.1 = bitVec n (insert v S) := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_; have hkn : k < n := by simpa using hk
  simp only [bvInsert_def, List.getElem_set, bitVec_def, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk, Finset.mem_insert]
  split_ifs with hkv <;> simp [Fin.ext_iff, Ne.symm, hkv]
/-- Computing `bvInsert` is in polynomial time. -/
theorem computableInPolyTime_bvInsert :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ bvInsert p.1 p.2) :=
  (p_bvSet true).of_eq fun _ ↦ rfl

/-- Bitwise element erasure `S.erase v`. -/
@[expose] def bvErase (xs : List Bool) (v : ℕ) : List Bool := xs.set v false
lemma bvErase_def (xs : List Bool) (v : ℕ) : bvErase xs v = xs.set v false := rfl
@[simp, grind =] lemma length_bvErase (xs : List Bool) (v : ℕ) :
    (bvErase xs v).length = xs.length := by simp [bvErase_def]
/-- For `v : Fin n`, `bvErase (bitVec n S) v.1` equals `bitVec n (S.erase v)`. -/
@[simp, grind =] theorem bvErase_bitVec {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    bvErase (bitVec n S) v.1 = bitVec n (S.erase v) := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_; have hkn : k < n := by simpa using hk
  simp only [bvErase_def, List.getElem_set, bitVec_def, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk, Finset.mem_erase]
  split_ifs with hkv <;> simp [Fin.ext_iff, Ne.symm, hkv]
/-- Computing `bvErase` is in polynomial time. -/
theorem computableInPolyTime_bvErase :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ bvErase p.1 p.2) :=
  (p_bvSet false).of_eq fun _ ↦ rfl

/-- Bitvector population count `xs.count true`. -/
@[expose] def bvCard (xs : List Bool) : ℕ := xs.count true
lemma bvCard_def (xs : List Bool) : bvCard xs = xs.count true := rfl

private lemma length_filter_range_getD (xs : List Bool) :
    ((List.range xs.length).filter fun i ↦ xs.getD i false).length = xs.count true := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs b ih =>
    have hflt : (List.range xs.length).filter (fun i ↦ (xs ++ [b]).getD i false) =
        (List.range xs.length).filter (fun i ↦ xs.getD i false) := by
      refine List.filter_congr fun i hi ↦ ?_
      rw [List.mem_range] at hi; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, hflt,
      List.length_append, ih, List.count_append, List.count_cons, List.count_nil]
    cases b <;> simp [List.getD_eq_getElem?_getD]

/-- `bvCard (bitVec n S)` equals `S.card`. -/
@[simp, grind =] theorem bvCard_bitVec {n : ℕ} (S : Finset (Fin n)) :
    bvCard (bitVec n S) = S.card := by
  rw [bvCard_def, ← length_filter_range_getD, length_bitVec]
  have hbij : ((List.range n).filter fun i ↦ (bitVec n S).getD i false).toFinset =
      S.image Fin.val := by
    ext k; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, hb⟩; refine ⟨⟨k, hk⟩, ?_, rfl⟩
      rwa [getD_bitVec_nat S hk, decide_eq_true_eq] at hb
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, by rw [getD_bitVec_nat S v.2, decide_eq_true_eq]; exact hv⟩
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), hbij,
    Finset.card_image_of_injective S Fin.val_injective]

/-- Computing `bvCard` is in polynomial time. -/
theorem computableInPolyTime_bvCard :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit bvCard :=
  ((computableInPolyTime_length idBV).count_lt
    (p_getD (computableInPolyTime_fst idBV unaryUnit)
      (computableInPolyTime_snd idBV unaryUnit))).of_eq
    fun xs ↦ length_filter_range_getD xs

end BitvectorAlgebra

/-! ### 3. Unary Encoding Computability -/

section UnaryEncoding

/-- Encoding `encodeUnary : ℕ → List Bool` is computable in polynomial time from `unaryUnit`. -/
theorem computableInPolyTime_encodeUnary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeUnary :=
  (p_app (p_bvReplicate true) (computableInPolyTime_const unaryUnit idBV [false])).of_eq
    fun k ↦ (encodeUnary_def k).symm

end UnaryEncoding

end Papers.arxiv_2301_05461
