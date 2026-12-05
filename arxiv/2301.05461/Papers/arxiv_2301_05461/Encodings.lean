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

public import Papers.arxiv_2301_05461.ComplexityCarriers

/-!
# Hypergraph Horn Functions: Prefix-Free Binary Encodings and Decoders

Prefix-free binary encodings, explicit decoders, exact bit-length formulas, prefix and full
round-trip theorems, and injectivity proofs for the finite complexity carriers in *Hypergraph Horn
Functions* (`hypergraph_horn.tex`, Section 5), placed strictly
inside `Papers.arxiv_2301_05461`.

## Main declarations

- **Horn CNF and hypergraph codecs**: `encodeFinHornCNF`, `decodeFinHornCNFPrefix`,
  `decodeFinHornCNF`, `encodeFinHypergraph`, `decodeFinHypergraphPrefix`, `decodeFinHypergraph`,
  and `encodeOptionFinHypergraph` / `decodeOptionFinHypergraph`.
- **Query and pair codecs**: `encodeCoreQuery` / `decodeCoreQuery`,
  `encodeImplicateExtQuery` / `decodeImplicateExtQuery`, `encodePISQuery` / `decodePISQuery`, and
  `encodeHornCNFPair` / `decodeHornCNFPair`, together with length, round-trip, and injectivity
  theorems.

## Source correspondence

- `hypergraph_horn.tex` (Section 5: polynomial-size representations
  of Horn CNFs, hypergraphs, queries `Q_1`–`Q_4`, and Horn CNF pairs).
-/

public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Finset

/-! ### 1. Singleton Bitvector and Width-Delimited Clause/Edge Helpers -/

section InternalHelpers

private lemma bitVec_singleton_eq {n : ℕ} (v : Fin n) :
    bitVec n {v} = List.replicate v.1 false ++ true :: List.replicate (n - v.1 - 1) false := by
  refine List.ext_getElem (by simp; omega) fun k hk _ ↦ ?_
  have hkn : k < n := by simpa using hk
  have heq : (bitVec n {v})[k] = decide (k = v.1) := by
    simp [bitVec_def, Fin.ext_iff]
  rw [heq]
  by_cases hkv : k < v.1
  · rw [List.getElem_append_left (by simp [hkv])]; simp [hkv.ne]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    by_cases he : k = v.1
    · subst he; simp
    · have hgt : 0 < k - v.1 := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hgt.ne'
      simp [hd, he]

private lemma count_bitVec_singleton {n : ℕ} (v : Fin n) :
    (bitVec n {v}).count true = 1 := by
  rw [bitVec_singleton_eq, List.count_append, List.count_cons, List.count_replicate,
    List.count_replicate]
  simp

private lemma idxOf_replicate_false_cons_true (k : ℕ) (rest : List Bool) :
    (List.replicate k false ++ true :: rest).idxOf true = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by decide), ih]

private lemma idxOf_bitVec_singleton {n : ℕ} (v : Fin n) :
    (bitVec n {v}).idxOf true = v.1 := by
  rw [bitVec_singleton_eq]
  exact idxOf_replicate_false_cons_true v.1 _

/-- Flattens a list of Horn clauses over `Fin n` into `m * (2 * n)` body/head bits. -/
def encodeClausesFlat (n : ℕ) (cs : List (Finset (Fin n) × Fin n)) : List Bool :=
  cs.flatMap fun c ↦ bitVec n c.1 ++ bitVec n {c.2}

private lemma length_encodeClausesFlat (n : ℕ) (cs : List (Finset (Fin n) × Fin n)) :
    (encodeClausesFlat n cs).length = cs.length * (2 * n) := by
  induction cs with
  | nil => simp [encodeClausesFlat]
  | cons c cs ih =>
    simp only [encodeClausesFlat, List.flatMap_cons, List.length_append, length_bitVec,
      List.length_cons] at ih ⊢
    rw [ih]; ring

/-- Decodes a singleton-indicator bitvector of length `n` into a `Fin n` index. -/
def decodeHeadBit (n : ℕ) (bs : List Bool) : Option (Fin n) :=
  if bs.count true = 1 then
    if h : bs.idxOf true < n then some ⟨bs.idxOf true, h⟩ else none
  else none

private lemma decodeHeadBit_bitVec_singleton {n : ℕ} (v : Fin n) :
    decodeHeadBit n (bitVec n {v}) = some v := by
  have hcnt : (bitVec n {v}).count true = 1 := count_bitVec_singleton v
  have hidx : (bitVec n {v}).idxOf true = v.1 := idxOf_bitVec_singleton v
  simp [decodeHeadBit, hcnt, hidx]

/-- Decodes `m` Horn clauses of bit-width `2 * n`, returning remaining trailing bits. -/
def decodeClausesWidth (n : ℕ) :
    ℕ → List Bool → Option (List (Finset (Fin n) × Fin n) × List Bool)
  | 0, bs => some ([], bs)
  | m + 1, bs =>
    if 2 * n ≤ bs.length then
      (decodeHeadBit n ((bs.drop n).take n)).bind fun v ↦
        (decodeClausesWidth n m (bs.drop (2 * n))).map fun (cs, rest) ↦
          ((ofBitVec n (bs.take n), v) :: cs, rest)
    else none

private lemma decodeClausesWidth_encode_append (n : ℕ) (cs : List (Finset (Fin n) × Fin n))
    (rest : List Bool) :
    decodeClausesWidth n cs.length (encodeClausesFlat n cs ++ rest) = some (cs, rest) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    let chunk := bitVec n c.1 ++ bitVec n {c.2}
    have hchunk : chunk.length = 2 * n := by simp [chunk]; omega
    have hlen : 2 * n ≤ (chunk ++ encodeClausesFlat n cs ++ rest).length := by
      simp [hchunk]
    have htake : (chunk ++ encodeClausesFlat n cs ++ rest).take n = bitVec n c.1 := by
      simp only [List.append_assoc, chunk]
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdropn : ((chunk ++ encodeClausesFlat n cs ++ rest).drop n).take n = bitVec n {c.2} := by
      simp only [List.append_assoc, chunk]
      rw [List.drop_append_of_le_length (by simp),
        List.drop_of_length_le (by simp), List.nil_append,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdrop2 : (chunk ++ encodeClausesFlat n cs ++ rest).drop (2 * n) =
        encodeClausesFlat n cs ++ rest := by
      simp only [List.append_assoc]
      rw [List.drop_append_of_le_length hchunk.ge, List.drop_of_length_le hchunk.le,
        List.nil_append]
    change decodeClausesWidth n (cs.length + 1) (chunk ++ encodeClausesFlat n cs ++ rest) = _
    rw [decodeClausesWidth]
    simp only [hlen, ↓reduceIte]
    rw [htake, hdropn, hdrop2, decodeHeadBit_bitVec_singleton, Option.bind_some, ih]
    simp

/-- Decodes `m` hyperedge bitvectors of bit-width `n`, returning remaining trailing bits. -/
def decodeEdgesWidth (n : ℕ) :
    ℕ → List Bool → Option (List (Finset (Fin n)) × List Bool)
  | 0, bs => some ([], bs)
  | m + 1, bs =>
    if n ≤ bs.length then
      (decodeEdgesWidth n m (bs.drop n)).map fun (es, rest) ↦
        (ofBitVec n (bs.take n) :: es, rest)
    else none

private lemma decodeEdgesWidth_encode_append (n : ℕ) (es : List (Finset (Fin n)))
    (rest : List Bool) :
    decodeEdgesWidth n es.length (es.flatMap (bitVec n) ++ rest) = some (es, rest) := by
  induction es with
  | nil => rfl
  | cons E es ih =>
    have hlen : n ≤ (bitVec n E ++ es.flatMap (bitVec n) ++ rest).length := by simp
    have htake : (bitVec n E ++ es.flatMap (bitVec n) ++ rest).take n = bitVec n E := by
      rw [List.append_assoc, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp)]
    have hdrop : (bitVec n E ++ es.flatMap (bitVec n) ++ rest).drop n =
        es.flatMap (bitVec n) ++ rest := by
      rw [List.append_assoc, List.drop_append_of_le_length (by simp),
        List.drop_of_length_le (by simp), List.nil_append]
    change decodeEdgesWidth n (es.length + 1)
      (bitVec n E ++ es.flatMap (bitVec n) ++ rest) = _
    rw [decodeEdgesWidth]
    simp only [hlen, ↓reduceIte]
    rw [htake, hdrop, ih]
    simp

end InternalHelpers

/-! ### 2. Prefix-Free Encodings and Decoders for `FinHornCNF` and `FinHypergraph` -/

section HornAndHypergraphCodecs

/-- Canonical prefix-free encoding of `Φ : FinHornCNF` as unary `numVars`, unary `clauses.length`,
and fixed-width body/head bitvectors for each clause. -/
@[expose] def encodeFinHornCNF (Φ : FinHornCNF) : List Bool :=
  encodeUnary Φ.numVars ++ encodeUnary Φ.clauses.length ++
    Φ.clauses.flatMap fun c ↦ bitVec Φ.numVars c.1 ++ bitVec Φ.numVars {c.2}

lemma encodeFinHornCNF_def (Φ : FinHornCNF) :
    encodeFinHornCNF Φ =
      encodeUnary Φ.numVars ++ encodeUnary Φ.clauses.length ++
        Φ.clauses.flatMap fun c ↦ bitVec Φ.numVars c.1 ++ bitVec Φ.numVars {c.2} := rfl

/-- Exact length formula for `encodeFinHornCNF`. -/
@[simp, grind =]
theorem length_encodeFinHornCNF (Φ : FinHornCNF) :
    (encodeFinHornCNF Φ).length =
      Φ.numVars + Φ.clauses.length + 2 + Φ.clauses.length * (2 * Φ.numVars) := by
  have hf := length_encodeClausesFlat Φ.numVars Φ.clauses
  simp only [encodeFinHornCNF_def, List.length_append, length_encodeUnary]
  change Φ.numVars + 1 + (Φ.clauses.length + 1) + (encodeClausesFlat Φ.numVars Φ.clauses).length = _
  omega

/-- Prefix decoder recovering `(Φ, rest)` from `encodeFinHornCNF Φ ++ rest`. -/
def decodeFinHornCNFPrefix (bs : List Bool) : Option (FinHornCNF × List Bool) :=
  (decodeUnary bs).bind fun (n, r1) ↦
  (decodeUnary r1).bind fun (m, r2) ↦
  (decodeClausesWidth n m r2).map fun (cs, rest) ↦ (⟨n, cs⟩, rest)

/-- Prefix round-trip for `decodeFinHornCNFPrefix`. -/
@[simp, grind =]
theorem decodeFinHornCNFPrefix_encode_append (Φ : FinHornCNF) (rest : List Bool) :
    decodeFinHornCNFPrefix (encodeFinHornCNF Φ ++ rest) = some (Φ, rest) := by
  rw [decodeFinHornCNFPrefix, encodeFinHornCNF_def, List.append_assoc, List.append_assoc]
  simp only [decodeUnary_encodeUnary_append, Option.bind_some]
  change (decodeClausesWidth Φ.numVars Φ.clauses.length
    (encodeClausesFlat Φ.numVars Φ.clauses ++ rest)).map _ = _
  rw [decodeClausesWidth_encode_append]
  rfl

/-- Explicit left inverse of `encodeFinHornCNF`. -/
def decodeFinHornCNF (bs : List Bool) : Option FinHornCNF :=
  match decodeFinHornCNFPrefix bs with
  | some (Φ, []) => some Φ
  | _ => none

/-- Round-trip: `decodeFinHornCNF (encodeFinHornCNF Φ) = some Φ`. -/
@[simp, grind =]
theorem decodeFinHornCNF_encodeFinHornCNF (Φ : FinHornCNF) :
    decodeFinHornCNF (encodeFinHornCNF Φ) = some Φ := by
  dsimp only [decodeFinHornCNF]
  rw [show encodeFinHornCNF Φ = encodeFinHornCNF Φ ++ [] from (List.append_nil _).symm,
    decodeFinHornCNFPrefix_encode_append]

/-- Injectivity of `encodeFinHornCNF`. -/
theorem encodeFinHornCNF_injective : Function.Injective encodeFinHornCNF := fun _ _ h ↦ by
  have := congrArg decodeFinHornCNF h; simpa using this

/-- Canonical prefix-free encoding of `H : FinHypergraph`. -/
@[expose] def encodeFinHypergraph (H : FinHypergraph) : List Bool :=
  encodeUnary H.numVars ++ encodeUnary H.edges.length ++ H.edges.flatMap (bitVec H.numVars)

lemma encodeFinHypergraph_def (H : FinHypergraph) :
    encodeFinHypergraph H =
      encodeUnary H.numVars ++ encodeUnary H.edges.length ++ H.edges.flatMap (bitVec H.numVars) :=
  rfl

/-- Exact length formula for `encodeFinHypergraph`. -/
@[simp, grind =]
theorem length_encodeFinHypergraph (H : FinHypergraph) :
    (encodeFinHypergraph H).length =
      H.numVars + H.edges.length + 2 + H.edges.length * H.numVars := by
  have hlen : (H.edges.flatMap (bitVec H.numVars)).length = H.edges.length * H.numVars := by
    induction H.edges with
    | nil => simp
    | cons E es ih =>
      simp only [List.flatMap_cons, List.length_append, length_bitVec, List.length_cons] at ih ⊢
      rw [ih]; ring
  simp only [encodeFinHypergraph_def, List.length_append, length_encodeUnary, hlen]
  omega

/-- Prefix decoder recovering `(H, rest)` from `encodeFinHypergraph H ++ rest`. -/
def decodeFinHypergraphPrefix (bs : List Bool) : Option (FinHypergraph × List Bool) :=
  (decodeUnary bs).bind fun (n, r1) ↦
  (decodeUnary r1).bind fun (m, r2) ↦
  (decodeEdgesWidth n m r2).map fun (es, rest) ↦ (⟨n, es⟩, rest)

/-- Prefix round-trip for `decodeFinHypergraphPrefix`. -/
@[simp, grind =]
theorem decodeFinHypergraphPrefix_encode_append (H : FinHypergraph) (rest : List Bool) :
    decodeFinHypergraphPrefix (encodeFinHypergraph H ++ rest) = some (H, rest) := by
  rw [decodeFinHypergraphPrefix, encodeFinHypergraph_def, List.append_assoc, List.append_assoc]
  simp only [decodeUnary_encodeUnary_append, Option.bind_some, decodeEdgesWidth_encode_append]
  rfl

/-- Explicit left inverse of `encodeFinHypergraph`. -/
def decodeFinHypergraph (bs : List Bool) : Option FinHypergraph :=
  match decodeFinHypergraphPrefix bs with
  | some (H, []) => some H
  | _ => none

/-- Round-trip: `decodeFinHypergraph (encodeFinHypergraph H) = some H`. -/
@[simp, grind =]
theorem decodeFinHypergraph_encodeFinHypergraph (H : FinHypergraph) :
    decodeFinHypergraph (encodeFinHypergraph H) = some H := by
  dsimp only [decodeFinHypergraph]
  rw [show encodeFinHypergraph H = encodeFinHypergraph H ++ [] from (List.append_nil _).symm,
    decodeFinHypergraphPrefix_encode_append]

/-- Injectivity of `encodeFinHypergraph`. -/
theorem encodeFinHypergraph_injective : Function.Injective encodeFinHypergraph := fun _ _ h ↦ by
  have := congrArg decodeFinHypergraph h; simpa using this

/-- Canonical encoding of `Option FinHypergraph` (`false` for `none`, `true :: encode H`). -/
@[expose] def encodeOptionFinHypergraph : Option FinHypergraph → List Bool
  | none => [false]
  | some H => true :: encodeFinHypergraph H

lemma encodeOptionFinHypergraph_def (x : Option FinHypergraph) :
    encodeOptionFinHypergraph x =
      match x with
      | none => [false]
      | some H => true :: encodeFinHypergraph H := by cases x <;> rfl

@[simp, grind =]
lemma encodeOptionFinHypergraph_none : encodeOptionFinHypergraph none = [false] := rfl

@[simp, grind =]
lemma encodeOptionFinHypergraph_some (H : FinHypergraph) :
    encodeOptionFinHypergraph (some H) = true :: encodeFinHypergraph H := rfl

/-- Explicit left inverse of `encodeOptionFinHypergraph`. -/
def decodeOptionFinHypergraph : List Bool → Option (Option FinHypergraph)
  | [false] => some none
  | true :: rest => (decodeFinHypergraph rest).map some
  | _ => none

/-- Round-trip: `decodeOptionFinHypergraph (encodeOptionFinHypergraph x) = some x`. -/
@[simp, grind =]
theorem decodeOptionFinHypergraph_encodeOptionFinHypergraph (x : Option FinHypergraph) :
    decodeOptionFinHypergraph (encodeOptionFinHypergraph x) = some x := by
  cases x with
  | none => rfl
  | some H => simp [decodeOptionFinHypergraph]

/-- Injectivity of `encodeOptionFinHypergraph`. -/
theorem encodeOptionFinHypergraph_injective : Function.Injective encodeOptionFinHypergraph :=
  fun _ _ h ↦ by
    have := congrArg decodeOptionFinHypergraph h; simpa using this

end HornAndHypergraphCodecs

/-! ### 3. Prefix-Free Encodings and Decoders for Query and Pair Carriers -/

section QueryAndPairCodecs

/-- Canonical encoding of `CoreQuery`. -/
@[expose] def encodeCoreQuery (q : CoreQuery) : List Bool :=
  encodeFinHornCNF q.cnf ++ bitVec q.cnf.numVars q.subset

lemma encodeCoreQuery_def (q : CoreQuery) :
    encodeCoreQuery q = encodeFinHornCNF q.cnf ++ bitVec q.cnf.numVars q.subset := rfl

/-- Exact length formula for `encodeCoreQuery`. -/
@[simp, grind =]
theorem length_encodeCoreQuery (q : CoreQuery) :
    (encodeCoreQuery q).length = (encodeFinHornCNF q.cnf).length + q.cnf.numVars := by
  simp [encodeCoreQuery_def]

/-- Explicit left inverse of `encodeCoreQuery`. -/
def decodeCoreQuery (bs : List Bool) : Option CoreQuery :=
  (decodeFinHornCNFPrefix bs).bind fun (Φ, r) ↦
    if r.length = Φ.numVars then some ⟨Φ, ofBitVec Φ.numVars r⟩ else none

/-- Round-trip: `decodeCoreQuery (encodeCoreQuery q) = some q`. -/
@[simp, grind =]
theorem decodeCoreQuery_encodeCoreQuery (q : CoreQuery) :
    decodeCoreQuery (encodeCoreQuery q) = some q := by
  simp [decodeCoreQuery, encodeCoreQuery_def]

/-- Injectivity of `encodeCoreQuery`. -/
theorem encodeCoreQuery_injective : Function.Injective encodeCoreQuery := fun _ _ h ↦ by
  have := congrArg decodeCoreQuery h; simpa using this

/-- Canonical encoding of `ImplicateExtQuery`. -/
@[expose] def encodeImplicateExtQuery (q : ImplicateExtQuery) : List Bool :=
  encodeFinHornCNF q.cnf ++ bitVec q.cnf.numVars q.req ++ bitVec q.cnf.numVars q.forb

lemma encodeImplicateExtQuery_def (q : ImplicateExtQuery) :
    encodeImplicateExtQuery q =
      encodeFinHornCNF q.cnf ++ bitVec q.cnf.numVars q.req ++ bitVec q.cnf.numVars q.forb := rfl

/-- Exact length formula for `encodeImplicateExtQuery`. -/
@[simp, grind =]
theorem length_encodeImplicateExtQuery (q : ImplicateExtQuery) :
    (encodeImplicateExtQuery q).length = (encodeFinHornCNF q.cnf).length + 2 * q.cnf.numVars := by
  simp [encodeImplicateExtQuery_def]; omega

/-- Explicit left inverse of `encodeImplicateExtQuery`. -/
def decodeImplicateExtQuery (bs : List Bool) : Option ImplicateExtQuery :=
  (decodeFinHornCNFPrefix bs).bind fun (Φ, r) ↦
    if r.length = 2 * Φ.numVars then
      some ⟨Φ, ofBitVec Φ.numVars (r.take Φ.numVars), ofBitVec Φ.numVars (r.drop Φ.numVars)⟩
    else none

/-- Round-trip: `decodeImplicateExtQuery (encodeImplicateExtQuery q) = some q`. -/
@[simp, grind =]
theorem decodeImplicateExtQuery_encodeImplicateExtQuery (q : ImplicateExtQuery) :
    decodeImplicateExtQuery (encodeImplicateExtQuery q) = some q := by
  rw [decodeImplicateExtQuery, encodeImplicateExtQuery_def, List.append_assoc,
    decodeFinHornCNFPrefix_encode_append, Option.bind_some]
  have hlen : (bitVec q.cnf.numVars q.req ++ bitVec q.cnf.numVars q.forb).length =
      2 * q.cnf.numVars := by
    simp; omega
  have htake : (bitVec q.cnf.numVars q.req ++ bitVec q.cnf.numVars q.forb).take q.cnf.numVars =
      bitVec q.cnf.numVars q.req := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hdrop : (bitVec q.cnf.numVars q.req ++ bitVec q.cnf.numVars q.forb).drop q.cnf.numVars =
      bitVec q.cnf.numVars q.forb := by
    rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
  dsimp only
  simp only [hlen, ↓reduceIte]
  rw [htake, hdrop, ofBitVec_bitVec, ofBitVec_bitVec]

/-- Injectivity of `encodeImplicateExtQuery`. -/
theorem encodeImplicateExtQuery_injective : Function.Injective encodeImplicateExtQuery :=
  fun _ _ h ↦ by
    have := congrArg decodeImplicateExtQuery h; simpa using this

/-- Canonical encoding of `PISQuery`. -/
@[expose] def encodePISQuery (q : PISQuery) : List Bool :=
  encodeFinHypergraph q.hg ++ bitVec q.hg.numVars q.subset

lemma encodePISQuery_def (q : PISQuery) :
    encodePISQuery q = encodeFinHypergraph q.hg ++ bitVec q.hg.numVars q.subset := rfl

/-- Exact length formula for `encodePISQuery`. -/
@[simp, grind =]
theorem length_encodePISQuery (q : PISQuery) :
    (encodePISQuery q).length = (encodeFinHypergraph q.hg).length + q.hg.numVars := by
  simp [encodePISQuery_def]

/-- Explicit left inverse of `encodePISQuery`. -/
def decodePISQuery (bs : List Bool) : Option PISQuery :=
  (decodeFinHypergraphPrefix bs).bind fun (H, r) ↦
    if r.length = H.numVars then some ⟨H, ofBitVec H.numVars r⟩ else none

/-- Round-trip: `decodePISQuery (encodePISQuery q) = some q`. -/
@[simp, grind =]
theorem decodePISQuery_encodePISQuery (q : PISQuery) :
    decodePISQuery (encodePISQuery q) = some q := by
  simp [decodePISQuery, encodePISQuery_def]

/-- Injectivity of `encodePISQuery`. -/
theorem encodePISQuery_injective : Function.Injective encodePISQuery := fun _ _ h ↦ by
  have := congrArg decodePISQuery h; simpa using this

/-- Canonical prefix-free encoding of `HornCNFPair`. -/
@[expose] def encodeHornCNFPair (p : HornCNFPair) : List Bool :=
  encodeFinHornCNF p.fst ++ encodeUnary p.sndClauses.length ++
    p.sndClauses.flatMap fun c ↦ bitVec p.numVars c.1 ++ bitVec p.numVars {c.2}

lemma encodeHornCNFPair_def (p : HornCNFPair) :
    encodeHornCNFPair p = encodeFinHornCNF p.fst ++ encodeUnary p.sndClauses.length ++
      p.sndClauses.flatMap fun c ↦ bitVec p.numVars c.1 ++ bitVec p.numVars {c.2} := rfl

/-- Exact length formula for `encodeHornCNFPair`. -/
@[simp, grind =]
theorem length_encodeHornCNFPair (p : HornCNFPair) :
    (encodeHornCNFPair p).length =
      (encodeFinHornCNF p.fst).length + (p.sndClauses.length + 1) +
        p.sndClauses.length * (2 * p.numVars) := by
  have hf := length_encodeClausesFlat p.numVars p.sndClauses
  simp only [encodeHornCNFPair_def, List.length_append, length_encodeUnary]
  change (encodeFinHornCNF p.fst).length + (p.sndClauses.length + 1) +
    (encodeClausesFlat p.numVars p.sndClauses).length = _
  omega

/-- Explicit left inverse of `encodeHornCNFPair`. -/
def decodeHornCNFPair (bs : List Bool) : Option HornCNFPair :=
  (decodeFinHornCNFPrefix bs).bind fun (Φ, r1) ↦
  (decodeUnary r1).bind fun (m2, r2) ↦
  match decodeClausesWidth Φ.numVars m2 r2 with
  | some (cs2, []) => some ⟨Φ.numVars, Φ.clauses, cs2⟩
  | _ => none

/-- Round-trip: `decodeHornCNFPair (encodeHornCNFPair p) = some p`. -/
@[simp, grind =]
theorem decodeHornCNFPair_encodeHornCNFPair (p : HornCNFPair) :
    decodeHornCNFPair (encodeHornCNFPair p) = some p := by
  rw [decodeHornCNFPair, encodeHornCNFPair_def, List.append_assoc,
    decodeFinHornCNFPrefix_encode_append, Option.bind_some]
  simp only [HornCNFPair.fst_numVars, decodeUnary_encodeUnary_append, Option.bind_some]
  rw [← List.append_nil (List.flatMap _ p.sndClauses)]
  have hdw : decodeClausesWidth p.numVars p.sndClauses.length
      (List.flatMap (fun c : Finset (Fin p.numVars) × Fin p.numVars ↦
        bitVec p.numVars c.1 ++ bitVec p.numVars {c.2}) p.sndClauses ++ []) =
      some (p.sndClauses, []) :=
    decodeClausesWidth_encode_append p.numVars p.sndClauses []
  rw [hdw]
  rfl

/-- Injectivity of `encodeHornCNFPair`. -/
theorem encodeHornCNFPair_injective : Function.Injective encodeHornCNFPair := fun _ _ h ↦ by
  have := congrArg decodeHornCNFPair h; simpa using this

end QueryAndPairCodecs

end Papers.arxiv_2301_05461
