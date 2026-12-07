module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Four Sequences of Length
   28 and the Gregorian Calendar", arXiv:2311.13646 (v2), https://arxiv.org/abs/2311.13646.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_13646.Multiplicity
import Mathlib.Tactic.FinCases

/-!
# Cyclic Length-28 Sequences and Periodic Run-Length Decompositions of `M(d, D)`

Formalizes the main result of Wolfdieter Lang, *Four Sequences of Length 28 and the Gregorian
Calendar* (`arXiv:2311.13646v2`, Section 2, Figures 1–4, Equations (2.1)–(2.12), and Table 3):
every multiplicity sequence `M(d, D)` of length `400` (`1 ≤ d ≤ 31`, `D ∈ Fin 7`) is composed of
cyclic contiguous pieces of one of four length-28 sequences `S_1, S_{29}, S_{30}, S_{31}`.

## Main declarations

- `Papers.«arxiv-2311.13646».seq1`, `seq29`, `seq30`, `seq31`: the four length-28 cyclic
  sequences (Equations (2.1)–(2.4) and Figures 1–4).
- `Papers.«arxiv-2311.13646».cyclicRun`, `clockInterval`, and `decodeCyclic`: cyclic slice
  `S(i..j)` and jump-and-length decoding `(s_0) L_0 (j_1) L_1 ...`.
- `Papers.«arxiv-2311.13646».exampleA_encoded`, `exampleB_encoded`, `exampleC_encoded`,
  `exampleD_encoded` (and `example*_explicit`): Equations (2.5)–(2.12).
- `Papers.«arxiv-2311.13646».table3_col_1`, `table3_col_29`, `table3_col_30`, `table3_col_31`, and
  `every_multiplicitySeq_from_four_sequences`: complete decomposition of all 28 basic sequences
  and all `31 × 7 = 217` sequences `M(d, D)`.
- `Papers.«arxiv-2311.13646».erratum_table3_29_5_counterexample`,
  `erratum_table3_29_6_counterexample`, and `erratum_table3_30_6_counterexample`: concrete year-300
  counterexamples to three misprinted Table 3 encodings, paired with sharp repairs.

## Source correspondence

- Equations (2.1)–(2.4) and Figures 1–4 (`ArXivGregCalendarv2.tex`, lines 118–126 and 212–235):
  `seq1`, `seq29`, `seq30`, `seq31`, and `seq*_eq_take_28`.
- Section 2 A–D and Equations (2.5)–(2.12) (`ArXivGregCalendarv2.tex`, lines 130–189):
  `exampleA_*`, `exampleB_*`, `exampleC_*`, and `exampleD_*`.
- Table 3 (`ArXivGregCalendarv2.tex`, lines 291–321): `table3Encoding`, `table3_col_*`,
  `every_multiplicitySeq_from_four_sequences`, and `erratum_table3_*_counterexample`.
-/

namespace Papers.arxiv_2311_13646

@[expose] public section

/-- Cyclic sequence `S_1` of length `28` (Equation (2.1) and Figure 1). -/
def seq1 : List ℕ :=
  [1, 2, 2, 1, 2, 1, 2, 2, 1, 3, 1, 1, 3, 2, 1, 3, 1, 2, 2, 2, 2, 1, 1, 2, 2, 1, 3, 1]

/-- Cyclic sequence `S_{29}` of length `28` (Equation (2.2) and Figure 2). -/
def seq29 : List ℕ :=
  [1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 1, 3, 2, 1, 2, 1, 2, 2, 2, 2, 1, 1, 2, 2, 1, 2, 1]

/-- Cyclic sequence `S_{30}` of length `28` (Equation (2.3) and Figure 3). -/
def seq30 : List ℕ :=
  [3, 2, 1, 2, 1, 2, 2, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1]

/-- Cyclic sequence `S_{31}` of length `28` (Equation (2.4) and Figure 4). -/
def seq31 : List ℕ :=
  [1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 2, 1, 0, 1, 1, 1, 2, 1, 0, 1, 1, 2, 1, 1, 1, 1, 1, 2]

/-- Contiguous cyclic slice of length `len` starting at index `start` in cyclic list `S`. -/
def cyclicRun (S : List ℕ) (start len : ℕ) : List ℕ :=
  (List.range len).map fun k ↦ S[(start + k) % S.length]!

/-- Inclusive cyclic sub-sequence `S(i..j)` from index `i` through `j` (`i ≤ j`). -/
def clockInterval (S : List ℕ) (i j : ℕ) : List ℕ :=
  cyclicRun S i (j + 1 - i)

/-- Auxiliary state-machine decoder for jump-and-length tokens `(step, len)`:
on the initial piece `step` is the starting index from `0`; on subsequent pieces `step` is added
modulo `S.length` to the final index of the preceding piece. -/
def decodeCyclicAux (S : List ℕ) (first : Bool) (pos : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (step, len) :: rest =>
    let start := if first then step % S.length else (pos + step) % S.length
    let nextPos := if len = 0 then start else (start + len - 1) % S.length
    cyclicRun S start len ++ decodeCyclicAux S false nextPos rest

/-- Decode a jump-and-length specification `(s_0) L_0 (j_1) L_1 ...` on cyclic sequence `S`. -/
def decodeCyclic (S : List ℕ) (pieces : List (ℕ × ℕ)) : List ℕ :=
  decodeCyclicAux S true 0 pieces

/-- Base length-28 cyclic sequence associated with representative day `i ∈ {1, 29, 30, 31}`. -/
def baseSeq (i : ℕ) : List ℕ :=
  match i with
  | 29 => seq29
  | 30 => seq30
  | 31 => seq31
  | _ => seq1

/-- Jump-and-length encoding from Table 3 for `i ∈ {1, 29, 30, 31}` and `D : Fin 7` (with the
three century-boundary misprints at `(29, 5)`, `(29, 6)`, and `(30, 6)` repaired). -/
def table3Encoding (i : ℕ) (D : Fin 7) : List (ℕ × ℕ) :=
  match i, D.val with
  | 1, 0 => [(0, 101), (17, 99), (17, 101), (17, 99)]
  | 1, 1 => [(16, 100), (23, 6), (23, 94), (17, 100), (7, 4), (11, 96)]
  | 1, 2 => [(4, 100), (17, 101), (17, 102), (17, 97)]
  | 1, 3 => [(20, 100), (17, 100), (7, 4), (11, 97), (17, 99)]
  | 1, 4 => [(8, 101), (17, 102), (17, 97), (23, 6), (23, 94)]
  | 1, 5 => [(24, 100), (7, 4), (11, 97), (17, 99), (17, 100)]
  | 1, 6 => [(12, 103), (17, 97), (23, 6), (23, 94), (17, 100)]
  | 29, 0 => [(0, 101), (17, 99), (17, 101), (17, 99)]
  | 29, 1 => [(16, 102), (17, 98), (17, 100), (7, 4), (11, 96)]
  | 29, 2 => [(4, 100), (17, 101), (17, 102), (17, 97)]
  | 29, 3 => [(20, 100), (17, 100), (7, 4), (11, 97), (17, 99)]
  | 29, 4 => [(8, 101), (17, 102), (17, 99), (17, 98)]
  | 29, 5 => [(24, 100), (7, 4), (11, 97), (17, 99), (17, 100)]
  | 29, 6 => [(12, 103), (17, 99), (17, 98), (17, 100)]
  | 30, 0 => [(0, 103), (17, 97), (17, 100), (17, 100)]
  | 30, 1 => [(16, 101), (17, 99), (17, 101), (17, 99)]
  | 30, 2 => [(4, 100), (17, 100), (17, 100), (7, 5), (11, 95)]
  | 30, 3 => [(20, 100), (17, 101), (17, 102), (17, 97)]
  | 30, 4 => [(8, 100), (17, 100), (7, 5), (11, 96), (17, 99)]
  | 30, 5 => [(24, 101), (17, 102), (17, 97), (17, 100)]
  | 30, 6 => [(12, 100), (7, 5), (11, 96), (17, 99), (17, 100)]
  | 31, 0 => [(0, 102), (17, 99), (17, 99), (17, 100)]
  | 31, 1 => [(16, 101), (17, 101), (17, 98), (17, 100)]
  | 31, 2 => [(4, 101), (17, 99), (17, 101), (17, 99)]
  | 31, 3 => [(20, 102), (17, 98), (17, 102), (17, 98)]
  | 31, 4 => [(8, 100), (17, 101), (17, 100), (17, 99)]
  | 31, 5 => [(24, 100), (17, 102), (17, 99), (17, 99)]
  | 31, 6 => [(12, 101), (17, 100), (17, 101), (17, 98)]
  | _, _ => []

end

public section

/-- Each of the four sequences `S_1, S_{29}, S_{30}, S_{31}` has length `28`. -/
theorem four_sequences_length :
    seq1.length = 28 ∧ seq29.length = 28 ∧ seq30.length = 28 ∧ seq31.length = 28 := by
  decide

/-- `S_1` equals the first `28` entries of `M(1, 0)`. -/
theorem seq1_eq_take_28 : (multiplicitySeq 1 0).take 28 = seq1 := by
  decide

/-- `S_{29}` equals the first `28` entries of `M(29, 0)`. -/
theorem seq29_eq_take_28 : (multiplicitySeq 29 0).take 28 = seq29 := by
  decide

/-- `S_{30}` equals the first `28` entries of `M(30, 0)`. -/
theorem seq30_eq_take_28 : (multiplicitySeq 30 0).take 28 = seq30 := by
  decide

/-- `S_{31}` equals the first `28` entries of `M(31, 0)`. -/
theorem seq31_eq_take_28 : (multiplicitySeq 31 0).take 28 = seq31 := by
  decide

/-- Length of `cyclicRun S start len` is `len`. -/
@[simp] theorem cyclicRun_length (S : List ℕ) (start len : ℕ) :
    (cyclicRun S start len).length = len := by
  simp [cyclicRun]

private theorem decodeCyclicAux_length (S : List ℕ) (first : Bool) (pos : ℕ)
    (pieces : List (ℕ × ℕ)) :
    (decodeCyclicAux S first pos pieces).length = (pieces.map Prod.snd).sum := by
  induction pieces generalizing first pos with
  | nil => simp [decodeCyclicAux]
  | cons hd tl ih =>
    rcases hd with ⟨step, len⟩
    simp [decodeCyclicAux, ih]

/-- Total decoded length equals the sum of piece lengths. -/
theorem decodeCyclic_length (S : List ℕ) (pieces : List (ℕ × ℕ)) :
    (decodeCyclic S pieces).length = (pieces.map Prod.snd).sum :=
  decodeCyclicAux_length S true 0 pieces

private def decodeAtAux (S : List ℕ) (first : Bool) (pos : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (step, len) :: rest, i =>
    let start := if first then step % S.length else (pos + step) % S.length
    if i < len then
      S[(start + i) % S.length]!
    else
      let nextPos := if len = 0 then start else (start + len - 1) % S.length
      decodeAtAux S false nextPos rest (i - len)

private def decodeAt (S : List ℕ) (pieces : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  decodeAtAux S true 0 pieces i

private theorem decodeCyclicAux_getElem? (S : List ℕ) (first : Bool) (pos : ℕ)
    (pieces : List (ℕ × ℕ)) (i : ℕ) (hi : i < (decodeCyclicAux S first pos pieces).length) :
    (decodeCyclicAux S first pos pieces)[i]? = some (decodeAtAux S first pos pieces i) := by
  induction pieces generalizing first pos i with
  | nil => simp [decodeCyclicAux] at hi
  | cons hd tl ih =>
    rcases hd with ⟨step, len⟩
    simp only [decodeCyclicAux, List.length_append, cyclicRun_length] at hi ⊢
    rw [List.getElem?_append]
    simp only [cyclicRun_length]
    by_cases hlt : i < len
    · simp [hlt, cyclicRun, decodeAtAux]
    · simp only [hlt, ↓reduceIte, decodeAtAux]
      exact ih false _ (i - len) (by omega)

private theorem decodeCyclic_getElem? (S : List ℕ) (pieces : List (ℕ × ℕ)) {i : ℕ}
    (hi : i < (decodeCyclic S pieces).length) :
    (decodeCyclic S pieces)[i]? = some (decodeAt S pieces i) :=
  decodeCyclicAux_getElem? S true 0 pieces i hi

private def flattenAt : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | xs :: rest, i => if i < xs.length then xs[i]! else flattenAt rest (i - xs.length)

private theorem flatten_length (L : List (List ℕ)) :
    L.flatten.length = (L.map List.length).sum := by
  induction L with
  | nil => simp
  | cons xs rest ih => simp [ih]

private theorem flatten_getElem? (L : List (List ℕ)) (i : ℕ) (hi : i < L.flatten.length) :
    L.flatten[i]? = some (flattenAt L i) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons xs rest ih =>
    simp only [List.flatten_cons, List.length_append] at hi ⊢
    rw [List.getElem?_append]
    by_cases hlt : i < xs.length
    · simp [flattenAt, hlt]
    · simp only [hlt, ↓reduceIte, flattenAt]
      exact ih (i - xs.length) (by omega)

private theorem multiplicitySeq_eq_decodeCyclic_of_blocks (d : ℕ) (D : Fin 7) (S : List ℕ)
    (pieces : List (ℕ × ℕ)) (hlen : (pieces.map Prod.snd).sum = 400)
    (hblk : ∀ q : Fin 16, ∀ r : Fin 25,
      yearMultiplicity d D (q.val * 25 + r.val) = decodeAt S pieces (q.val * 25 + r.val)) :
    multiplicitySeq d D = decodeCyclic S pieces := by
  have hlen1 : (multiplicitySeq d D).length = 400 := multiplicitySeq_length d D
  have hlen2 : (decodeCyclic S pieces).length = 400 := by
    rw [decodeCyclic_length, hlen]
  refine List.ext_getElem? fun i ↦ ?_
  by_cases hi : i < 400
  · have hq : i / 25 < 16 := by omega
    have hr : i % 25 < 25 := Nat.mod_lt i (by decide)
    have hidx : (⟨i / 25, hq⟩ : Fin 16).val * 25 + (⟨i % 25, hr⟩ : Fin 25).val = i := by
      simp only
      omega
    have heq := hblk ⟨i / 25, hq⟩ ⟨i % 25, hr⟩
    rw [hidx] at heq
    rw [multiplicitySeq_getElem? hi, decodeCyclic_getElem? S pieces (by omega), heq]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem flatten_eq_decodeCyclic_of_blocks (L : List (List ℕ)) (S : List ℕ)
    (pieces : List (ℕ × ℕ)) (hlenL : (L.map List.length).sum = 400)
    (hlenP : (pieces.map Prod.snd).sum = 400)
    (hblk : ∀ q : Fin 16, ∀ r : Fin 25,
      flattenAt L (q.val * 25 + r.val) = decodeAt S pieces (q.val * 25 + r.val)) :
    decodeCyclic S pieces = L.flatten := by
  have hlen1 : (decodeCyclic S pieces).length = 400 := by rw [decodeCyclic_length, hlenP]
  have hlen2 : L.flatten.length = 400 := by rw [flatten_length, hlenL]
  refine List.ext_getElem? fun i ↦ ?_
  by_cases hi : i < 400
  · have hq : i / 25 < 16 := by omega
    have hr : i % 25 < 25 := Nat.mod_lt i (by decide)
    have hidx : (⟨i / 25, hq⟩ : Fin 16).val * 25 + (⟨i % 25, hr⟩ : Fin 25).val = i := by
      simp only
      omega
    have heq := hblk ⟨i / 25, hq⟩ ⟨i % 25, hr⟩
    rw [hidx] at heq
    rw [decodeCyclic_getElem? S pieces (by omega), flatten_getElem? L i (by omega), heq]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Section 2 A, Equation (2.5): encoded representation `(4)100(17)101(17)102(17)97` of `M(1, 2)`.
-/
theorem exampleA_encoded :
    multiplicitySeq 1 2 = decodeCyclic seq1 [(4, 100), (17, 101), (17, 102), (17, 97)] := by
  refine multiplicitySeq_eq_decodeCyclic_of_blocks 1 2 seq1
    [(4, 100), (17, 101), (17, 102), (17, 97)] (by decide) ?_
  decide

/-- Section 2 A, Equation (2.6): explicit slice decomposition of `M(1, 2)` into four cyclic
intervals of `S_1`. -/
theorem exampleA_explicit :
    multiplicitySeq 1 2 =
      clockInterval seq1 4 27 ++ seq1 ++ seq1 ++ clockInterval seq1 0 19 ++
      clockInterval seq1 8 27 ++ seq1 ++ seq1 ++ clockInterval seq1 0 24 ++
      clockInterval seq1 13 27 ++ seq1 ++ seq1 ++ seq1 ++ clockInterval seq1 0 2 ++
      clockInterval seq1 19 27 ++ seq1 ++ seq1 ++ seq1 ++ clockInterval seq1 0 3 := by
  let L : List (List ℕ) :=
    [clockInterval seq1 4 27, seq1, seq1, clockInterval seq1 0 19,
     clockInterval seq1 8 27, seq1, seq1, clockInterval seq1 0 24,
     clockInterval seq1 13 27, seq1, seq1, seq1, clockInterval seq1 0 2,
     clockInterval seq1 19 27, seq1, seq1, seq1, clockInterval seq1 0 3]
  have hflat : decodeCyclic seq1 [(4, 100), (17, 101), (17, 102), (17, 97)] = L.flatten := by
    refine flatten_eq_decodeCyclic_of_blocks L seq1
      [(4, 100), (17, 101), (17, 102), (17, 97)] (by decide) (by decide) ?_
    decide
  rw [exampleA_encoded, hflat]
  simp only [L, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

/-- Section 2 B, Equation (2.7): encoded representation `(16)102(17)98(17)100(7)4(11)96` of
`M(29, 1)`. -/
theorem exampleB_encoded :
    multiplicitySeq 29 1 =
      decodeCyclic seq29 [(16, 102), (17, 98), (17, 100), (7, 4), (11, 96)] := by
  refine multiplicitySeq_eq_decodeCyclic_of_blocks 29 1 seq29
    [(16, 102), (17, 98), (17, 100), (7, 4), (11, 96)] (by decide) ?_
  decide

/-- Section 2 B, Equation (2.8): explicit slice decomposition of `M(29, 1)` into five cyclic
intervals of `S_{29}`. -/
theorem exampleB_explicit :
    multiplicitySeq 29 1 =
      clockInterval seq29 16 27 ++ seq29 ++ seq29 ++ seq29 ++ clockInterval seq29 0 5 ++
      clockInterval seq29 22 27 ++ seq29 ++ seq29 ++ seq29 ++ clockInterval seq29 0 7 ++
      clockInterval seq29 24 27 ++ seq29 ++ seq29 ++ seq29 ++ clockInterval seq29 0 11 ++
      clockInterval seq29 18 21 ++
      clockInterval seq29 4 27 ++ seq29 ++ seq29 ++ clockInterval seq29 0 15 := by
  let L : List (List ℕ) :=
    [clockInterval seq29 16 27, seq29, seq29, seq29, clockInterval seq29 0 5,
     clockInterval seq29 22 27, seq29, seq29, seq29, clockInterval seq29 0 7,
     clockInterval seq29 24 27, seq29, seq29, seq29, clockInterval seq29 0 11,
     clockInterval seq29 18 21,
     clockInterval seq29 4 27, seq29, seq29, clockInterval seq29 0 15]
  have hflat : decodeCyclic seq29 [(16, 102), (17, 98), (17, 100), (7, 4), (11, 96)] =
      L.flatten := by
    refine flatten_eq_decodeCyclic_of_blocks L seq29
      [(16, 102), (17, 98), (17, 100), (7, 4), (11, 96)] (by decide) (by decide) ?_
    decide
  rw [exampleB_encoded, hflat]
  simp only [L, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

/-- Section 2 C, Equation (2.9): encoded representation `(8)100(17)100(7)5(11)96(17)99` of
`M(30, 4)`. -/
theorem exampleC_encoded :
    multiplicitySeq 30 4 =
      decodeCyclic seq30 [(8, 100), (17, 100), (7, 5), (11, 96), (17, 99)] := by
  refine multiplicitySeq_eq_decodeCyclic_of_blocks 30 4 seq30
    [(8, 100), (17, 100), (7, 5), (11, 96), (17, 99)] (by decide) ?_
  decide

/-- Section 2 C, Equation (2.10): explicit slice decomposition of `M(30, 4)` into five cyclic
intervals of `S_{30}`. -/
theorem exampleC_explicit :
    multiplicitySeq 30 4 =
      clockInterval seq30 8 27 ++ seq30 ++ seq30 ++ clockInterval seq30 0 23 ++
      clockInterval seq30 12 27 ++ seq30 ++ seq30 ++ seq30 ++
      clockInterval seq30 6 10 ++
      clockInterval seq30 21 27 ++ seq30 ++ seq30 ++ seq30 ++ clockInterval seq30 0 4 ++
      clockInterval seq30 21 27 ++ seq30 ++ seq30 ++ seq30 ++ clockInterval seq30 0 7 := by
  let L : List (List ℕ) :=
    [clockInterval seq30 8 27, seq30, seq30, clockInterval seq30 0 23,
     clockInterval seq30 12 27, seq30, seq30, seq30,
     clockInterval seq30 6 10,
     clockInterval seq30 21 27, seq30, seq30, seq30, clockInterval seq30 0 4,
     clockInterval seq30 21 27, seq30, seq30, seq30, clockInterval seq30 0 7]
  have hflat : decodeCyclic seq30 [(8, 100), (17, 100), (7, 5), (11, 96), (17, 99)] =
      L.flatten := by
    refine flatten_eq_decodeCyclic_of_blocks L seq30
      [(8, 100), (17, 100), (7, 5), (11, 96), (17, 99)] (by decide) (by decide) ?_
    decide
  rw [exampleC_encoded, hflat]
  simp only [L, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

/-- Section 2 D, Equation (2.11): encoded representation `(0)102(17)99(17)99(17)100` of
`M(31, 0)`. -/
theorem exampleD_encoded :
    multiplicitySeq 31 0 = decodeCyclic seq31 [(0, 102), (17, 99), (17, 99), (17, 100)] := by
  refine multiplicitySeq_eq_decodeCyclic_of_blocks 31 0 seq31
    [(0, 102), (17, 99), (17, 99), (17, 100)] (by decide) ?_
  decide

/-- Section 2 D, Equation (2.12): explicit slice decomposition of `M(31, 0)` into four cyclic
intervals of `S_{31}`. -/
theorem exampleD_explicit :
    multiplicitySeq 31 0 =
      seq31 ++ seq31 ++ seq31 ++ clockInterval seq31 0 17 ++
      clockInterval seq31 6 27 ++ seq31 ++ seq31 ++ clockInterval seq31 0 20 ++
      clockInterval seq31 9 27 ++ seq31 ++ seq31 ++ clockInterval seq31 0 23 ++
      clockInterval seq31 12 27 ++ seq31 ++ seq31 ++ seq31 := by
  let L : List (List ℕ) :=
    [seq31, seq31, seq31, clockInterval seq31 0 17,
     clockInterval seq31 6 27, seq31, seq31, clockInterval seq31 0 20,
     clockInterval seq31 9 27, seq31, seq31, clockInterval seq31 0 23,
     clockInterval seq31 12 27, seq31, seq31, seq31]
  have hflat : decodeCyclic seq31 [(0, 102), (17, 99), (17, 99), (17, 100)] = L.flatten := by
    refine flatten_eq_decodeCyclic_of_blocks L seq31
      [(0, 102), (17, 99), (17, 99), (17, 100)] (by decide) (by decide) ?_
    decide
  rw [exampleD_encoded, hflat]
  simp only [L, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

/-- Verification of Column 1 of Table 3: for every weekday `D : Fin 7`, `M(1, D)` decodes from
`S_1` via `table3Encoding 1 D`. -/
theorem table3_col_1 (D : Fin 7) :
    multiplicitySeq 1 D = decodeCyclic seq1 (table3Encoding 1 D) := by
  have hlen : ((table3Encoding 1 D).map Prod.snd).sum = 400 := by
    revert D
    decide
  refine multiplicitySeq_eq_decodeCyclic_of_blocks 1 D seq1 (table3Encoding 1 D) hlen ?_
  revert D
  decide

/-- Verification of Column 2 of Table 3: for every weekday `D : Fin 7`, `M(29, D)` decodes from
`S_{29}` via `table3Encoding 29 D`. -/
theorem table3_col_29 (D : Fin 7) :
    multiplicitySeq 29 D = decodeCyclic seq29 (table3Encoding 29 D) := by
  have hlen : ((table3Encoding 29 D).map Prod.snd).sum = 400 := by
    revert D
    decide
  refine multiplicitySeq_eq_decodeCyclic_of_blocks 29 D seq29 (table3Encoding 29 D) hlen ?_
  revert D
  decide

/-- Verification of Column 3 of Table 3: for every weekday `D : Fin 7`, `M(30, D)` decodes from
`S_{30}` via `table3Encoding 30 D`. -/
theorem table3_col_30 (D : Fin 7) :
    multiplicitySeq 30 D = decodeCyclic seq30 (table3Encoding 30 D) := by
  have hlen : ((table3Encoding 30 D).map Prod.snd).sum = 400 := by
    revert D
    decide
  refine multiplicitySeq_eq_decodeCyclic_of_blocks 30 D seq30 (table3Encoding 30 D) hlen ?_
  revert D
  decide

/-- Verification of Column 4 of Table 3: for every weekday `D : Fin 7`, `M(31, D)` decodes from
`S_{31}` via `table3Encoding 31 D`. -/
theorem table3_col_31 (D : Fin 7) :
    multiplicitySeq 31 D = decodeCyclic seq31 (table3Encoding 31 D) := by
  have hlen : ((table3Encoding 31 D).map Prod.snd).sum = 400 := by
    revert D
    decide
  refine multiplicitySeq_eq_decodeCyclic_of_blocks 31 D seq31 (table3Encoding 31 D) hlen ?_
  revert D
  decide

/-- Main theorem of the paper: for every day of the month `1 ≤ d ≤ 31` and every weekday
`D : Fin 7`, the 400-year multiplicity sequence `M(d, D)` is decoded from one of the four
length-28 cyclic sequences `S_1, S_{29}, S_{30}, S_{31}` (`baseSeq`). -/
theorem every_multiplicitySeq_from_four_sequences {d : ℕ} (hd1 : 1 ≤ d) (hd31 : d ≤ 31)
    (D : Fin 7) :
    ∃ (S : List ℕ) (pieces : List (ℕ × ℕ)),
      (S = seq1 ∨ S = seq29 ∨ S = seq30 ∨ S = seq31) ∧
      multiplicitySeq d D = decodeCyclic S pieces := by
  by_cases hd28 : d ≤ 28
  · refine ⟨seq1, table3Encoding 1 (toeplitzShift (modSevenRep d) D), Or.inl rfl, ?_⟩
    rw [multiplicitySeq_toeplitz hd1 hd28 D]
    exact table3_col_1 (toeplitzShift (modSevenRep d) D)
  · have hd_tail : d = 29 ∨ d = 30 ∨ d = 31 := by omega
    rcases hd_tail with rfl | rfl | rfl
    · exact ⟨seq29, table3Encoding 29 D, Or.inr (Or.inl rfl), table3_col_29 D⟩
    · exact ⟨seq30, table3Encoding 30 D, Or.inr (Or.inr (Or.inl rfl)), table3_col_30 D⟩
    · exact ⟨seq31, table3Encoding 31 D, Or.inr (Or.inr (Or.inr rfl)), table3_col_31 D⟩

/-- Counterexample to the printed Table 3 encoding `(24)100(7)4(11)97(17)100(16)99` for
`M(29, 5)`: at year `y = 300`, `M(29, 5)[300] = 1`, whereas the printed encoding decodes to `2`. -/
theorem erratum_table3_29_5_counterexample :
    (multiplicitySeq 29 5)[300]? = some 1 ∧
      (decodeCyclic seq29 [(24, 100), (7, 4), (11, 97), (17, 100), (16, 99)])[300]? = some 2 ∧
      multiplicitySeq 29 5 ≠
        decodeCyclic seq29 [(24, 100), (7, 4), (11, 97), (17, 100), (16, 99)] := by
  have h1 : (multiplicitySeq 29 5)[300]? = some (yearMultiplicity 29 5 300) :=
    multiplicitySeq_getElem? (by decide)
  have hy : yearMultiplicity 29 5 300 = 1 := by decide
  have hlen : (decodeCyclic seq29 [(24, 100), (7, 4), (11, 97), (17, 100), (16, 99)]).length =
      400 := by
    rw [decodeCyclic_length]
    decide
  have h2 : (decodeCyclic seq29 [(24, 100), (7, 4), (11, 97), (17, 100), (16, 99)])[300]? =
      some 2 := by
    rw [decodeCyclic_getElem? _ _ (by omega)]
    decide
  refine ⟨by rw [h1, hy], h2, fun h ↦ ?_⟩
  have hget := congrArg (fun xs : List ℕ ↦ xs[300]?) h
  rw [h1, hy, h2] at hget
  cases hget

/-- Counterexample to the printed Table 3 encoding `(12)103(17)99(17)103(18)95` for `M(29, 6)`:
at year `y = 300`, `M(29, 6)[300] = 2`, whereas the printed encoding decodes to `1`. -/
theorem erratum_table3_29_6_counterexample :
    (multiplicitySeq 29 6)[300]? = some 2 ∧
      (decodeCyclic seq29 [(12, 103), (17, 99), (17, 103), (18, 95)])[300]? = some 1 ∧
      multiplicitySeq 29 6 ≠
        decodeCyclic seq29 [(12, 103), (17, 99), (17, 103), (18, 95)] := by
  have h1 : (multiplicitySeq 29 6)[300]? = some (yearMultiplicity 29 6 300) :=
    multiplicitySeq_getElem? (by decide)
  have hy : yearMultiplicity 29 6 300 = 2 := by decide
  have hlen : (decodeCyclic seq29 [(12, 103), (17, 99), (17, 103), (18, 95)]).length = 400 := by
    rw [decodeCyclic_length]
    decide
  have h2 : (decodeCyclic seq29 [(12, 103), (17, 99), (17, 103), (18, 95)])[300]? = some 1 := by
    rw [decodeCyclic_getElem? _ _ (by omega)]
    decide
  refine ⟨by rw [h1, hy], h2, fun h ↦ ?_⟩
  have hget := congrArg (fun xs : List ℕ ↦ xs[300]?) h
  rw [h1, hy, h2] at hget
  cases hget

/-- Counterexample to the printed Table 3 encoding `(12)100(7)5(11)96(17)100(16)99` for
`M(30, 6)`: at year `y = 300`, `M(30, 6)[300] = 1`, whereas the printed encoding decodes to `2`. -/
theorem erratum_table3_30_6_counterexample :
    (multiplicitySeq 30 6)[300]? = some 1 ∧
      (decodeCyclic seq30 [(12, 100), (7, 5), (11, 96), (17, 100), (16, 99)])[300]? = some 2 ∧
      multiplicitySeq 30 6 ≠
        decodeCyclic seq30 [(12, 100), (7, 5), (11, 96), (17, 100), (16, 99)] := by
  have h1 : (multiplicitySeq 30 6)[300]? = some (yearMultiplicity 30 6 300) :=
    multiplicitySeq_getElem? (by decide)
  have hy : yearMultiplicity 30 6 300 = 1 := by decide
  have hlen : (decodeCyclic seq30 [(12, 100), (7, 5), (11, 96), (17, 100), (16, 99)]).length =
      400 := by
    rw [decodeCyclic_length]
    decide
  have h2 : (decodeCyclic seq30 [(12, 100), (7, 5), (11, 96), (17, 100), (16, 99)])[300]? =
      some 2 := by
    rw [decodeCyclic_getElem? _ _ (by omega)]
    decide
  refine ⟨by rw [h1, hy], h2, fun h ↦ ?_⟩
  have hget := congrArg (fun xs : List ℕ ↦ xs[300]?) h
  rw [h1, hy, h2] at hget
  cases hget

end

end Papers.arxiv_2311_13646
