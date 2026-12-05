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

public import Papers.arxiv_2301_05461.Defs

/-!
# Hypergraph Horn Functions: Finite Complexity Carriers, Encodings, and Languages

Canonical list-represented finite carriers, bitvector and unary prefix encodings/decoders, and
formal decision languages for the computational complexity results in *Hypergraph Horn Functions*
(`hypergraph_horn.tex`, Section 5), placed strictly inside
`Papers.arxiv_2301_05461`.

## Main declarations

- **Finite carriers**: `FinHornCNF`, `FinHypergraph`, `CoreQuery`, `ImplicateExtQuery`,
  `PISQuery`, and `HornCNFPair` with extensionality theorems and `Finset` / size projections.
- **Bitvector and unary codecs**: `bitVec`, `ofBitVec`, `encodeUnary`, and `decodeUnary` with
  length, indexing, round-trip, and injectivity theorems.
- **Decision languages**: `hypergraphHornRecognitionLanguage`, `keyRealizationLanguage`,
  `implicateSetExtLanguage`, `implicateDualMajorantLanguage`, and `selfIDualLanguage`.

## Source correspondence

- `hypergraph_horn.tex` (Section 5: algorithmic and complexity
  problems `Q_1`, `Q_2`, `Q_3`, `Q_4`, key realization, and self implicate-duality).
-/

public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Finset

/-! ### 1. Canonical Finite Carriers (`FinHornCNF`, `FinHypergraph`, Queries) -/

section Carriers

/-- A finite list-represented Horn CNF formula over `Fin numVars`. -/
structure FinHornCNF where
  /-- Number of propositional variables. -/
  numVars : ℕ
  /-- List of Horn implication clauses `(B, v)`. -/
  clauses : List (Finset (Fin numVars) × Fin numVars)
  deriving DecidableEq

/-- Extensionality for `FinHornCNF`. -/
@[ext]
theorem FinHornCNF.ext {Φ₁ Φ₂ : FinHornCNF}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl

namespace FinHornCNF

/-- Converts the clause list of `Φ` to a `Finset`. -/
@[expose] def toFinset (Φ : FinHornCNF) : Finset (Finset (Fin Φ.numVars) × Fin Φ.numVars) :=
  Φ.clauses.toFinset

lemma toFinset_def (Φ : FinHornCNF) : Φ.toFinset = Φ.clauses.toFinset := rfl

@[simp, grind =]
lemma mem_toFinset_iff {Φ : FinHornCNF} {c : Finset (Fin Φ.numVars) × Fin Φ.numVars} :
    c ∈ Φ.toFinset ↔ c ∈ Φ.clauses :=
  List.mem_toFinset

/-- Syntactic literal-occurrence length `‖Φ‖` of a Horn CNF. -/
@[expose] def clauseLength (Φ : FinHornCNF) : ℕ :=
  (Φ.clauses.map fun c ↦ c.1.card + 1).sum

lemma clauseLength_def (Φ : FinHornCNF) :
    Φ.clauseLength = (Φ.clauses.map fun c ↦ c.1.card + 1).sum := rfl

/-- Executable test checking whether every clause in `Φ` is definite Horn (`c.2 ∉ c.1`). -/
@[expose] def isDefiniteBool (Φ : FinHornCNF) : Bool :=
  Φ.clauses.all fun c ↦ decide (c.2 ∉ c.1)

lemma isDefiniteBool_def (Φ : FinHornCNF) :
    Φ.isDefiniteBool = Φ.clauses.all fun c ↦ decide (c.2 ∉ c.1) := rfl

@[simp, grind =]
lemma isDefiniteBool_eq_true_iff {Φ : FinHornCNF} :
    Φ.isDefiniteBool = true ↔ IsDefiniteHornCNF Φ.toFinset := by
  simp [isDefiniteBool_def, isDefiniteHornCNF_iff]

end FinHornCNF

/-- A finite list-represented hypergraph over `Fin numVars`. -/
structure FinHypergraph where
  /-- Number of ground-set vertices. -/
  numVars : ℕ
  /-- List of hyperedges over `Fin numVars`. -/
  edges : List (Finset (Fin numVars))
  deriving DecidableEq

/-- Extensionality for `FinHypergraph`. -/
@[ext]
theorem FinHypergraph.ext {H₁ H₂ : FinHypergraph}
    (hn : H₁.numVars = H₂.numVars) (he : HEq H₁.edges H₂.edges) : H₁ = H₂ := by
  cases H₁; cases H₂; simp only at hn he; subst hn; cases he; rfl

namespace FinHypergraph

/-- Converts the edge list of `H` to a `Finset`. -/
@[expose] def toFinset (H : FinHypergraph) : Finset (Finset (Fin H.numVars)) :=
  H.edges.toFinset

lemma toFinset_def (H : FinHypergraph) : H.toFinset = H.edges.toFinset := rfl

@[simp, grind =]
lemma mem_toFinset_iff {H : FinHypergraph} {E : Finset (Fin H.numVars)} :
    E ∈ H.toFinset ↔ E ∈ H.edges :=
  List.mem_toFinset

/-- Sum of hyperedge cardinalities `‖H‖` of `H`. -/
@[expose] def edgeSize (H : FinHypergraph) : ℕ :=
  (H.edges.map Finset.card).sum

lemma edgeSize_def (H : FinHypergraph) : H.edgeSize = (H.edges.map Finset.card).sum := rfl

end FinHypergraph

/-- Input carrier `(Φ, S)` for computing the implicate core of `S` under `Φ`. -/
structure CoreQuery where
  /-- Input Horn CNF formula. -/
  cnf : FinHornCNF
  /-- Target variable subset. -/
  subset : Finset (Fin cnf.numVars)
  deriving DecidableEq

/-- Extensionality for `CoreQuery`. -/
@[ext]
theorem CoreQuery.ext {q₁ q₂ : CoreQuery}
    (hc : q₁.cnf = q₂.cnf) (hs : HEq q₁.subset q₂.subset) : q₁ = q₂ := by
  cases q₁; cases q₂; simp only at hc hs; subst hc; cases hs; rfl

/-- Input carrier `(Φ, X, Y)` for the Implicate Set Extension decision problem. -/
structure ImplicateExtQuery where
  /-- Input Horn CNF formula. -/
  cnf : FinHornCNF
  /-- Required vertices `X`. -/
  req : Finset (Fin cnf.numVars)
  /-- Forbidden vertices `Y`. -/
  forb : Finset (Fin cnf.numVars)
  deriving DecidableEq

/-- Extensionality for `ImplicateExtQuery`. -/
@[ext]
theorem ImplicateExtQuery.ext {q₁ q₂ : ImplicateExtQuery}
    (hc : q₁.cnf = q₂.cnf) (hr : HEq q₁.req q₂.req) (hf : HEq q₁.forb q₂.forb) :
    q₁ = q₂ := by
  cases q₁; cases q₂; simp only at hc hr hf; subst hc; cases hr; cases hf; rfl

/-- Input carrier `(K, S)` for computing the maximal potential implicate subset in `S`. -/
structure PISQuery where
  /-- Input hypergraph `K`. -/
  hg : FinHypergraph
  /-- Target variable subset. -/
  subset : Finset (Fin hg.numVars)
  deriving DecidableEq

/-- Extensionality for `PISQuery`. -/
@[ext]
theorem PISQuery.ext {q₁ q₂ : PISQuery}
    (hg : q₁.hg = q₂.hg) (hs : HEq q₁.subset q₂.subset) : q₁ = q₂ := by
  cases q₁; cases q₂; simp only at hg hs; subst hg; cases hs; rfl

/-- Pair of finite Horn CNFs sharing the same variable set `Fin numVars`. -/
structure HornCNFPair where
  /-- Common number of propositional variables. -/
  numVars : ℕ
  /-- Clause list of the first formula `Ψ`. -/
  fstClauses : List (Finset (Fin numVars) × Fin numVars)
  /-- Clause list of the second formula `Γ`. -/
  sndClauses : List (Finset (Fin numVars) × Fin numVars)
  deriving DecidableEq

/-- Extensionality for `HornCNFPair`. -/
@[ext]
theorem HornCNFPair.ext {p₁ p₂ : HornCNFPair}
    (hn : p₁.numVars = p₂.numVars)
    (h₁ : HEq p₁.fstClauses p₂.fstClauses)
    (h₂ : HEq p₁.sndClauses p₂.sndClauses) : p₁ = p₂ := by
  cases p₁; cases p₂; simp only at hn h₁ h₂; subst hn; cases h₁; cases h₂; rfl

namespace HornCNFPair

/-- First `FinHornCNF` component `Ψ` of a shared-variable pair. -/
@[expose] def fst (p : HornCNFPair) : FinHornCNF := ⟨p.numVars, p.fstClauses⟩

lemma fst_def (p : HornCNFPair) : p.fst = ⟨p.numVars, p.fstClauses⟩ := rfl

@[simp, grind =] lemma fst_numVars (p : HornCNFPair) : p.fst.numVars = p.numVars := rfl
@[simp, grind =] lemma fst_clauses (p : HornCNFPair) : p.fst.clauses = p.fstClauses := rfl

/-- Second `FinHornCNF` component `Γ` of a shared-variable pair. -/
@[expose] def snd (p : HornCNFPair) : FinHornCNF := ⟨p.numVars, p.sndClauses⟩

lemma snd_def (p : HornCNFPair) : p.snd = ⟨p.numVars, p.sndClauses⟩ := rfl

@[simp, grind =] lemma snd_numVars (p : HornCNFPair) : p.snd.numVars = p.numVars := rfl
@[simp, grind =] lemma snd_clauses (p : HornCNFPair) : p.snd.clauses = p.sndClauses := rfl

end HornCNFPair

end Carriers

/-! ### 2. Bitvector and Unary Prefix Encodings and Decoders -/

section Codecs

/-- Characteristic bitvector of `S : Finset (Fin n)` of length `n`. -/
@[expose] def bitVec (n : ℕ) (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun i ↦ decide (i ∈ S)

lemma bitVec_def (n : ℕ) (S : Finset (Fin n)) :
    bitVec n S = (List.finRange n).map fun i ↦ decide (i ∈ S) := rfl

@[simp, grind =]
lemma length_bitVec (n : ℕ) (S : Finset (Fin n)) : (bitVec n S).length = n := by
  simp [bitVec_def]

lemma getD_bitVec_fin {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (bitVec n S).getD i.1 false = decide (i ∈ S) := by
  simp [bitVec_def, List.getD_eq_getElem?_getD, i.2]

lemma getD_bitVec_eq {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    (bitVec n S).getD k false =
      if h : k < n then decide ((⟨k, h⟩ : Fin n) ∈ S) else false := by
  by_cases h : k < n
  · simp only [h, ↓reduceDIte]
    exact getD_bitVec_fin S ⟨k, h⟩
  · have hle : (bitVec n S).length ≤ k := by simp; omega
    simp only [h, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_eq_none hle,
      Option.getD_none]

/-- Recovers a `Finset (Fin n)` from the first `n` positions of a `List Bool`. -/
@[expose] def ofBitVec (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ bs.getD i.1 false = true

lemma ofBitVec_def (n : ℕ) (bs : List Bool) :
    ofBitVec n bs = Finset.univ.filter fun i ↦ bs.getD i.1 false = true := rfl

@[simp, grind =]
lemma mem_ofBitVec_iff {n : ℕ} {bs : List Bool} {i : Fin n} :
    i ∈ ofBitVec n bs ↔ bs.getD i.1 false = true := by
  simp [ofBitVec_def]

/-- Round-trip: `ofBitVec n (bitVec n S) = S`. -/
@[simp, grind =]
theorem ofBitVec_bitVec (n : ℕ) (S : Finset (Fin n)) : ofBitVec n (bitVec n S) = S := by
  ext i
  rw [mem_ofBitVec_iff, getD_bitVec_fin, decide_eq_true_eq]

/-- Inverse round-trip: `bitVec n (ofBitVec n bs) = bs` whenever `bs.length = n`. -/
@[simp, grind =]
theorem bitVec_ofBitVec_of_length {n : ℕ} {bs : List Bool} (hbs : bs.length = n) :
    bitVec n (ofBitVec n bs) = bs := by
  refine List.ext_getElem (by simp [hbs]) fun k hk _ ↦ ?_
  have hkn : k < n := by simpa using hk
  have hkb : k < bs.length := hbs ▸ hkn
  simp only [bitVec_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
    mem_ofBitVec_iff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb]
  cases bs[k] <;> simp

/-- `bitVec n` is injective on `Finset (Fin n)`. -/
theorem bitVec_injective (n : ℕ) : Function.Injective (bitVec n) := fun _ _ h ↦ by
  have := congrArg (ofBitVec n) h; simpa using this

@[simp]
lemma bitVec_inj {n : ℕ} {S₁ S₂ : Finset (Fin n)} : bitVec n S₁ = bitVec n S₂ ↔ S₁ = S₂ :=
  (bitVec_injective n).eq_iff

/-- Prefix-free unary encoding `1^k 0` of a natural number `k`. -/
@[expose] def encodeUnary (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

lemma encodeUnary_def (k : ℕ) : encodeUnary k = List.replicate k true ++ [false] := rfl

@[simp, grind =]
lemma length_encodeUnary (k : ℕ) : (encodeUnary k).length = k + 1 := by
  simp [encodeUnary_def]

lemma encodeUnary_ne_nil (k : ℕ) : encodeUnary k ≠ [] := fun h ↦ by
  have := congrArg List.length h; simp at this

/-- Recursive prefix decoder inverting `encodeUnary`. -/
@[expose] def decodeUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (decodeUnary rest).map fun p ↦ (p.1 + 1, p.2)

@[simp, grind =] lemma decodeUnary_nil : decodeUnary [] = none := rfl
@[simp, grind =] lemma decodeUnary_false_cons (rest : List Bool) :
    decodeUnary (false :: rest) = some (0, rest) := rfl
@[simp, grind =] lemma decodeUnary_true_cons (rest : List Bool) :
    decodeUnary (true :: rest) = (decodeUnary rest).map fun p ↦ (p.1 + 1, p.2) := rfl

/-- Prefix round-trip: `decodeUnary (encodeUnary k ++ rest) = some (k, rest)`. -/
@[simp, grind =]
theorem decodeUnary_encodeUnary_append (k : ℕ) (rest : List Bool) :
    decodeUnary (encodeUnary k ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show encodeUnary (k + 1) ++ rest = true :: (encodeUnary k ++ rest) by
      simp [encodeUnary_def, List.replicate_succ], decodeUnary_true_cons, ih]
    rfl

/-- Exact round-trip: `decodeUnary (encodeUnary k) = some (k, [])`. -/
@[simp, grind =]
theorem decodeUnary_encodeUnary (k : ℕ) :
    decodeUnary (encodeUnary k) = some (k, []) := by
  simpa using decodeUnary_encodeUnary_append k []

/-- `encodeUnary` is injective on `ℕ`. -/
theorem encodeUnary_injective : Function.Injective encodeUnary := fun _ _ h ↦ by
  have := congrArg decodeUnary h
  simpa using this

end Codecs

/-! ### 3. Decision Languages for Computational Problems -/

section Languages

/-- Decision language for definite Horn CNFs representing a hypergraph Horn function. -/
def hypergraphHornRecognitionLanguage : Set FinHornCNF :=
  {Φ | IsDefiniteHornCNF Φ.toFinset ∧ IsHypergraphHorn (evalHornCNF Φ.toFinset)}

lemma hypergraphHornRecognitionLanguage_def :
    hypergraphHornRecognitionLanguage =
      {Φ | IsDefiniteHornCNF Φ.toFinset ∧ IsHypergraphHorn (evalHornCNF Φ.toFinset)} := by
  unfold hypergraphHornRecognitionLanguage; rfl

@[simp, grind =]
lemma mem_hypergraphHornRecognitionLanguage_iff {Φ : FinHornCNF} :
    Φ ∈ hypergraphHornRecognitionLanguage ↔
      IsDefiniteHornCNF Φ.toFinset ∧ IsHypergraphHorn (evalHornCNF Φ.toFinset) := by
  rw [hypergraphHornRecognitionLanguage_def]; rfl

/-- Decision language for nonempty Sperner hypergraphs realizable as the key set of a
hypergraph Horn function. -/
def keyRealizationLanguage : Set FinHypergraph :=
  {K | IsAntichain (· ⊆ ·) (K.toFinset : Set (Finset (Fin K.numVars))) ∧
    K.toFinset.Nonempty ∧
    ∃ h : Finset (Fin K.numVars) → Bool, IsHypergraphHorn h ∧ minKeys h = K.toFinset}

lemma keyRealizationLanguage_def :
    keyRealizationLanguage =
      {K | IsAntichain (· ⊆ ·) (K.toFinset : Set (Finset (Fin K.numVars))) ∧
        K.toFinset.Nonempty ∧
        ∃ h : Finset (Fin K.numVars) → Bool, IsHypergraphHorn h ∧ minKeys h = K.toFinset} := by
  unfold keyRealizationLanguage; rfl

@[simp, grind =]
lemma mem_keyRealizationLanguage_iff {K : FinHypergraph} :
    K ∈ keyRealizationLanguage ↔
      IsAntichain (· ⊆ ·) (K.toFinset : Set (Finset (Fin K.numVars))) ∧
        K.toFinset.Nonempty ∧
        ∃ h : Finset (Fin K.numVars) → Bool, IsHypergraphHorn h ∧ minKeys h = K.toFinset := by
  rw [keyRealizationLanguage_def]; rfl

/-- Decision language for `Implicate Set Extension(Ψ, X, Y)`. -/
def implicateSetExtLanguage : Set ImplicateExtQuery :=
  {q | IsDefiniteHornCNF q.cnf.toFinset ∧ Disjoint q.req q.forb ∧
    ∃ I ∈ implicateSets (evalHornCNF q.cnf.toFinset), q.req ⊆ I ∧ Disjoint I q.forb}

lemma implicateSetExtLanguage_def :
    implicateSetExtLanguage =
      {q | IsDefiniteHornCNF q.cnf.toFinset ∧ Disjoint q.req q.forb ∧
        ∃ I ∈ implicateSets (evalHornCNF q.cnf.toFinset), q.req ⊆ I ∧ Disjoint I q.forb} := by
  unfold implicateSetExtLanguage; rfl

@[simp, grind =]
lemma mem_implicateSetExtLanguage_iff {q : ImplicateExtQuery} :
    q ∈ implicateSetExtLanguage ↔
      IsDefiniteHornCNF q.cnf.toFinset ∧ Disjoint q.req q.forb ∧
        ∃ I ∈ implicateSets (evalHornCNF q.cnf.toFinset), q.req ⊆ I ∧ Disjoint I q.forb := by
  rw [implicateSetExtLanguage_def]; rfl

/-- Decision language for pairs of definite Horn CNFs `(Ψ, Γ)` satisfying `Γ^i ≤ Ψ`. -/
def implicateDualMajorantLanguage : Set HornCNFPair :=
  {p | IsDefiniteHornCNF p.fst.toFinset ∧ IsDefiniteHornCNF p.snd.toFinset ∧
    implicateDual (evalHornCNF p.snd.toFinset) ≤ evalHornCNF p.fst.toFinset}

lemma implicateDualMajorantLanguage_def :
    implicateDualMajorantLanguage =
      {p | IsDefiniteHornCNF p.fst.toFinset ∧ IsDefiniteHornCNF p.snd.toFinset ∧
        implicateDual (evalHornCNF p.snd.toFinset) ≤ evalHornCNF p.fst.toFinset} := by
  unfold implicateDualMajorantLanguage; rfl

@[simp, grind =]
lemma mem_implicateDualMajorantLanguage_iff {p : HornCNFPair} :
    p ∈ implicateDualMajorantLanguage ↔
      IsDefiniteHornCNF p.fst.toFinset ∧ IsDefiniteHornCNF p.snd.toFinset ∧
        implicateDual (evalHornCNF p.snd.toFinset) ≤ evalHornCNF p.fst.toFinset := by
  rw [implicateDualMajorantLanguage_def]; rfl

/-- Decision language for definite Horn CNFs representing a self implicate-dual function. -/
def selfIDualLanguage : Set FinHornCNF :=
  {Φ | IsDefiniteHornCNF Φ.toFinset ∧
    implicateDual (evalHornCNF Φ.toFinset) = evalHornCNF Φ.toFinset}

lemma selfIDualLanguage_def :
    selfIDualLanguage =
      {Φ | IsDefiniteHornCNF Φ.toFinset ∧
        implicateDual (evalHornCNF Φ.toFinset) = evalHornCNF Φ.toFinset} := by
  unfold selfIDualLanguage; rfl

@[simp, grind =]
lemma mem_selfIDualLanguage_iff {Φ : FinHornCNF} :
    Φ ∈ selfIDualLanguage ↔
      IsDefiniteHornCNF Φ.toFinset ∧
        implicateDual (evalHornCNF Φ.toFinset) = evalHornCNF Φ.toFinset := by
  rw [selfIDualLanguage_def]; rfl

end Languages

end Papers.arxiv_2301_05461
