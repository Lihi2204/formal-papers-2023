module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Brosse, Oscar Defrain, Kazuhiro
   Kurita, Vincent Limouzy, Takeaki Uno, Kunihiro Wasa, "On the hardness of inclusion-wise
   minimal separators enumeration", arXiv:2308.15444 (v1), https://arxiv.org/abs/2308.15444v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.OutputPolynomial.Basic
public import PaperLib.Computability.Complexity.PolynomialDelay
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Output-Polynomial Enumeration, Separator Verification, and Polynomial Cutoff Simulation

Formalizes the complexity-theoretic and combinatorial ingredients of `arXiv:2308.15444v1`:
1. The cubic upper bound $\binom{n}{1} + \binom{n}{2} + \binom{n}{3} \le n^3$ on families of
   non-empty vertex subsets of size $< 4$ and its contrapositive above $n^3$.
2. Polynomial-time decidability on `SimpleGraph.FinGraph` of vertex separation
   (`finGraphIsSepBool`), inclusion-wise minimal separators via single-vertex removal
   (`finGraphIsInclMinSepBool`), and size $\ge 4$ inclusion-wise minimal separators
   (`finGraphIsInclMinSepGeFourBool`), giving $\mathrm{NP}$ membership
   (`inNP_exists_finGraphIsInclMinSepGeFourBool`).
3. Stateful (`OutputPolyEnumerable`, `OutputPolyNMDEnumerable`) and unrestricted `Turing.FinTM2`
   (`OutputPolyNMDTimeEnumerable`, `Computability.OutputPolyTimeEnumerableOn`) output-polynomial
   time enumeration, embeddings from `Computability.PolyDelayEnumerable`, and polynomial cutoff
   decision theorems under standard Lean axioms.

## Main declarations

- **Combinatorial subset bounds**:
  - `Papers.arxiv_2308_15444.card_le_choose_one_add_two_add_three_of_card_lt_four`
  - `Papers.arxiv_2308_15444.choose_one_add_two_add_three_le_cube`
  - `Papers.arxiv_2308_15444.card_le_cube_of_forall_one_le_card_lt_four`
  - `Papers.arxiv_2308_15444.exists_four_le_card_of_cube_lt`
- **Polynomial-time separator and single-vertex-removal verification**:
  - `Papers.arxiv_2308_15444.bitSet`, `Papers.arxiv_2308_15444.bitCard`,
    `Papers.arxiv_2308_15444.ncard_bitSet_eq_bitCard`
  - `Papers.arxiv_2308_15444.finGraphIsSepBool`,
    `Papers.arxiv_2308_15444.finGraphIsSepBool_eq_true_iff`,
    `Papers.arxiv_2308_15444.computableInPolyTime_finGraphIsSepBool`
  - `Papers.arxiv_2308_15444.clearBit`, `Papers.arxiv_2308_15444.bitSet_clearBit`,
    `Papers.arxiv_2308_15444.finGraphIsInclMinSepBool`,
    `Papers.arxiv_2308_15444.finGraphIsInclMinSepBool_eq_true_iff`,
    `Papers.arxiv_2308_15444.computableInPolyTime_finGraphIsInclMinSepBool`,
    `Papers.arxiv_2308_15444.finGraphIsInclMinSepGeFourBool`,
    `Papers.arxiv_2308_15444.finGraphIsInclMinSepGeFourBool_eq_true_iff`,
    `Papers.arxiv_2308_15444.computableInPolyTime_finGraphIsInclMinSepGeFourBool`,
    `Papers.arxiv_2308_15444.inNP_exists_finGraphIsInclMinSepGeFourBool`
- **Output-polynomial enumeration and cutoff simulation**:
  - `Papers.arxiv_2308_15444.outEnumState`, `Papers.arxiv_2308_15444.outEnumEmitted`,
    `Papers.arxiv_2308_15444.OutputPolyEnumerable`,
    `Papers.arxiv_2308_15444.OutputPolyNMDEnumerable`,
    `Papers.arxiv_2308_15444.polyDelayEnumerable_imp_outputPolyEnumerable`,
    `Papers.arxiv_2308_15444.polyDelayEnumerable_imp_outputPolyNMDEnumerable`,
    `Papers.arxiv_2308_15444.exists_polyTime_decider_of_outputPolyNMDEnumerable`,
    `Papers.arxiv_2308_15444.exists_polyTime_decider_of_outputPolyEnumerable`
  - `Papers.arxiv_2308_15444.OutputPolyNMDTimeEnumerable`,
    `Papers.arxiv_2308_15444.exists_polyTime_decider_of_outputPolyNMDTimeEnumerable`,
    `Papers.arxiv_2308_15444.exists_polyTime_decider_of_outputPolyTimeEnumerableOn_connected`

## Source correspondence

- `content.tex`:
  - Section 2, lines 32–39 (output-polynomial enumeration) and lines 66–73 (polynomial-time
    testing of separators and inclusion-wise minimal separators via single-vertex removal,
    `finGraphIsInclMinSepBool`).
  - Section 3, Corollary (line 232, $\mathrm{NP}$ membership via `finGraphIsInclMinSepGeFourBool`)
    and Theorem (lines 239–257, polynomial-time cutoff simulation of $(n + m + d)^c$
    output-polynomial enumerators at $d = n^3$ in both stateful and unrestricted `Turing.FinTM2`
    models).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_15444

open Computability

/-! ### 1. Combinatorial Bound for Families of Non-Empty Subsets of Size `< 4` -/

/-- Any family `F : Finset (Finset V)` of subsets of a finite type `V` each having cardinality
`1 ≤ s.card` and `s.card < 4` has size at most `n.choose 1 + n.choose 2 + n.choose 3`, where
`n = Fintype.card V`. -/
theorem card_le_choose_one_add_two_add_three_of_card_lt_four {V : Type*} [Fintype V]
    (F : Finset (Finset V)) (hF : ∀ s ∈ F, 1 ≤ s.card ∧ s.card < 4) :
    F.card ≤
      (Fintype.card V).choose 1 + (Fintype.card V).choose 2 + (Fintype.card V).choose 3 := by
  classical
  let P1 : Finset (Finset V) := Finset.powersetCard 1 (Finset.univ : Finset V)
  let P2 : Finset (Finset V) := Finset.powersetCard 2 (Finset.univ : Finset V)
  let P3 : Finset (Finset V) := Finset.powersetCard 3 (Finset.univ : Finset V)
  have hsub : F ⊆ P1 ∪ P2 ∪ P3 := by
    intro s hs; have hcard := hF s hs
    simp only [P1, P2, P3, Finset.mem_union, Finset.mem_powersetCard_univ]; omega
  have hle1 : F.card ≤ (P1 ∪ P2 ∪ P3).card := Finset.card_le_card hsub
  have hle2 : (P1 ∪ P2 ∪ P3).card ≤ P1.card + P2.card + P3.card := by
    have ha := Finset.card_union_le (P1 ∪ P2) P3
    have hb := Finset.card_union_le P1 P2; omega
  have hcards : P1.card + P2.card + P3.card =
      (Fintype.card V).choose 1 + (Fintype.card V).choose 2 + (Fintype.card V).choose 3 := by
    simp [P1, P2, P3, Finset.card_powersetCard]
  omega

private lemma choose_two_le_sq (n : ℕ) : n.choose 2 ≤ n * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith

/-- For every natural number `n : ℕ`, `n.choose 1 + n.choose 2 + n.choose 3 ≤ n ^ 3`. -/
theorem choose_one_add_two_add_three_le_cube (n : ℕ) :
    n.choose 1 + n.choose 2 + n.choose 3 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : n.choose 2 ≤ n * n := choose_two_le_sq n
    rw [Nat.choose_succ_succ n 0, Nat.choose_succ_succ n 1, Nat.choose_succ_succ n 2]
    change (n.choose 0 + n.choose 1) + (n.choose 1 + n.choose 2) + (n.choose 2 + n.choose 3) ≤
      (n + 1) ^ 3
    rw [Nat.choose_zero_right, Nat.choose_one_right]
    have hpow : (n + 1) ^ 3 = n ^ 3 + 3 * (n * n) + 3 * n + 1 := by ring
    rw [hpow]; omega

/-- Any family `F : Finset (Finset V)` of non-empty subsets of size strictly less than `4` on a
finite type `V` has cardinality at most `(Fintype.card V) ^ 3`. -/
theorem card_le_cube_of_forall_one_le_card_lt_four {V : Type*} [Fintype V]
    (F : Finset (Finset V)) (hF : ∀ s ∈ F, 1 ≤ s.card ∧ s.card < 4) :
    F.card ≤ (Fintype.card V) ^ 3 :=
  (card_le_choose_one_add_two_add_three_of_card_lt_four F hF).trans
    (choose_one_add_two_add_three_le_cube (Fintype.card V))

/-- Contrapositive of the cubic bound: if a family `F : Finset (Finset V)` of non-empty subsets of
`V` has strictly more than `(Fintype.card V) ^ 3` members, then `F` contains at least one subset of
cardinality at least `4`. -/
theorem exists_four_le_card_of_cube_lt {V : Type*} [Fintype V]
    (F : Finset (Finset V)) (hgt : (Fintype.card V) ^ 3 < F.card)
    (hpos : ∀ s ∈ F, 1 ≤ s.card) :
    ∃ s ∈ F, 4 ≤ s.card := by
  by_contra! hlt
  have hle := card_le_cube_of_forall_one_le_card_lt_four F fun s hs ↦ ⟨hpos s hs, hlt s hs⟩
  omega

/-! ### 2. Bitstring Vertex Subsets and Polynomial-Time Separator Verification -/

/-- The vertex subset of `Fin n` decoded from a Boolean list `w : List Bool` by reading bit `u.1`
with default `false`. -/
def bitSet (n : ℕ) (w : List Bool) : Set (Fin n) :=
  {u : Fin n | w.getD u.1 false = true}

/-- Definitional expansion of `bitSet`. -/
lemma bitSet_def (n : ℕ) (w : List Bool) :
    bitSet n w = {u : Fin n | w.getD u.1 false = true} := rfl

/-- Membership characterization for `bitSet`. -/
@[simp, grind =]
lemma mem_bitSet_iff {n : ℕ} {w : List Bool} {u : Fin n} :
    u ∈ bitSet n w ↔ w.getD u.1 false = true := Iff.rfl

/-- Number of `true` bits among the first `n` indices of `w : List Bool`. -/
def bitCard (n : ℕ) (w : List Bool) : ℕ :=
  ((List.range n).filter (fun u ↦ w.getD u false)).length

/-- Definitional expansion of `bitCard`. -/
lemma bitCard_def (n : ℕ) (w : List Bool) :
    bitCard n w = ((List.range n).filter (fun u ↦ w.getD u false)).length := rfl

/-- The finite set of vertices in `Fin n` selected by `w : List Bool`. -/
def bitFinset (n : ℕ) (w : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ w.getD u.1 false = true

/-- Coercion of `bitFinset n w` to `Set (Fin n)` equals `bitSet n w`. -/
@[simp, grind =]
lemma coe_bitFinset (n : ℕ) (w : List Bool) :
    (bitFinset n w : Set (Fin n)) = bitSet n w := by
  ext u; simp [bitFinset, bitSet]

/-- The cardinality of `bitFinset n w` equals `bitCard n w`. -/
theorem card_bitFinset_eq_bitCard (n : ℕ) (w : List Bool) :
    (bitFinset n w).card = bitCard n w := by
  have hlen : ((List.finRange n).filter (fun u : Fin n ↦ w.getD u.1 false)).length =
      (bitFinset n w).card := by
    have hnodup : ((List.finRange n).filter (fun u : Fin n ↦ w.getD u.1 false)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnodup]; congr 1; ext u; simp [bitFinset]
  rw [← hlen, bitCard_def]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]; rfl

/-- The set cardinality `(bitSet n w).ncard` equals `bitCard n w`. -/
@[simp, grind =]
theorem ncard_bitSet_eq_bitCard (n : ℕ) (w : List Bool) :
    (bitSet n w).ncard = bitCard n w := by
  rw [← coe_bitFinset, Set.ncard_coe_finset, card_bitFinset_eq_bitCard]

/-- Two bitstrings `w₁, w₂` of length `n` with the same `bitFinset n` are equal. -/
lemma eq_of_bitFinset_eq {n : ℕ} {w₁ w₂ : List Bool}
    (h1 : w₁.length = n) (h2 : w₂.length = n) (heq : bitFinset n w₁ = bitFinset n w₂) :
    w₁ = w₂ := by
  refine List.ext_getElem (h1.trans h2.symm) fun i hi1 hi2 ↦ ?_
  have hi : i < n := h1 ▸ hi1
  have hmem : (⟨i, hi⟩ : Fin n) ∈ bitFinset n w₁ ↔ (⟨i, hi⟩ : Fin n) ∈ bitFinset n w₂ := by
    rw [heq]
  simp only [bitFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.getD_some] at hmem
  exact Bool.eq_iff_iff.mpr hmem

/-- Any family `S : Finset (List Bool)` of bitstrings of length `n` with `1 ≤ bitCard n w < 4` for
all `w ∈ S` has cardinality at most `n ^ 3`. -/
theorem card_le_cube_of_forall_length_eq_and_one_le_bitCard_lt_four (n : ℕ)
    (S : Finset (List Bool)) (hlen : ∀ w ∈ S, w.length = n)
    (hcard : ∀ w ∈ S, 1 ≤ bitCard n w ∧ bitCard n w < 4) :
    S.card ≤ n ^ 3 := by
  classical
  have hinj : Set.InjOn (bitFinset n) (S : Set (List Bool)) :=
    fun w₁ hw₁ w₂ hw₂ h ↦ eq_of_bitFinset_eq (hlen w₁ hw₁) (hlen w₂ hw₂) h
  rw [← Finset.card_image_of_injOn hinj]
  have hF : ∀ s ∈ S.image (bitFinset n), 1 ≤ s.card ∧ s.card < 4 := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
    rw [card_bitFinset_eq_bitCard]; exact hcard w hw
  simpa using card_le_cube_of_forall_one_le_card_lt_four (S.image (bitFinset n)) hF

/-- Clearing bit `u` in an `n`-bit string `w : List Bool` (normalizing length to `n`). -/
def clearBit (n : ℕ) (w : List Bool) (u : ℕ) : List Bool :=
  (List.range n).map fun v ↦ w.getD v false && decide (v ≠ u)

/-- Definitional expansion of `clearBit`. -/
lemma clearBit_def (n : ℕ) (w : List Bool) (u : ℕ) :
    clearBit n w u = (List.range n).map fun v ↦ w.getD v false && decide (v ≠ u) := rfl

private lemma getD_map_range (n : ℕ) (f : ℕ → Bool) (i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hi)]
  simp

/-- `bitSet n (clearBit n w u.1)` removes vertex `u` from `bitSet n w`. -/
@[simp, grind =]
theorem bitSet_clearBit (n : ℕ) (w : List Bool) (u : Fin n) :
    bitSet n (clearBit n w u.1) = bitSet n w \ {u} := by
  ext v
  simp only [bitSet, clearBit, Set.mem_ofPred_eq, getD_map_range n _ v.1 v.2,
    Bool.and_eq_true, decide_eq_true_eq, Set.mem_sdiff, Set.mem_singleton_iff, Fin.ext_iff]

/-- One breadth-first reachability expansion step in `G - bitSet G.1 w` starting from vertex index
`a : ℕ`, acting on a reachability bit-vector `r : List Bool`. -/
noncomputable def reachStep (p : ((SimpleGraph.FinGraph × List Bool × ℕ) × ℕ) × List Bool) :
    List Bool :=
  let G := p.1.1.1; let w := p.1.1.2.1; let a := p.1.1.2.2; let r := p.2
  (List.range G.1).map fun v ↦
    r.getD v false ||
      (decide (v = a) && !(w.getD v false)) ||
      (!(w.getD v false) &&
        (List.range G.1).any fun u ↦
          r.getD u false && !(w.getD u false) &&
            (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false)

/-- Reachability bit-vector from vertex `a : ℕ` in `G - bitSet G.1 w` after `G.1` expansion
steps. -/
noncomputable def reachVec (G : SimpleGraph.FinGraph) (w : List Bool) (a : ℕ) : List Bool :=
  iterUnary reachStep (fun _ ↦ []) (G, w, a) G.1

/-- Boolean vertex-separator test on `G : SimpleGraph.FinGraph` and subset bitstring `w`: checks
whether there exist vertices `a, b < G.1` outside `bitSet G.1 w` such that `b` is not reached from
`a` in `G - bitSet G.1 w`. -/
noncomputable def finGraphIsSepBool (G : SimpleGraph.FinGraph) (w : List Bool) : Bool :=
  (List.range G.1).any fun a ↦
    !(w.getD a false) &&
      (List.range G.1).any fun b ↦
        !(w.getD b false) && !((reachVec G w a).getD b false)

/-- Definitional expansion of `finGraphIsSepBool`. -/
lemma finGraphIsSepBool_def (G : SimpleGraph.FinGraph) (w : List Bool) :
    finGraphIsSepBool G w =
      (List.range G.1).any fun a ↦
        !(w.getD a false) &&
          (List.range G.1).any fun b ↦
            !(w.getD b false) && !((reachVec G w a).getD b false) := rfl

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry_eq_true_iff (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false = true ↔ G.2.Adj i j := by
  classical
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma walk_nil_or_snoc {V : Type*} {H : SimpleGraph V} {x y : V} (p : H.Walk x y) :
    (x = y ∧ p.length = 0) ∨
      ∃ (z : V) (q : H.Walk x z), H.Adj z y ∧ p.length = q.length + 1 := by
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons u w y h q ih =>
    rcases ih with ⟨rfl, hq0⟩ | ⟨z, q', hadj, hlen⟩
    · exact Or.inr ⟨u, .nil, h, by simp [hq0]⟩
    · exact Or.inr ⟨z, .cons h q', hadj, by simp [hlen]⟩

private lemma iterUnary_reachStep_getD_eq_true_iff (G : SimpleGraph.FinGraph) (w : List Bool)
    (a : Fin G.1) (ha : a ∉ bitSet G.1 w) (k : ℕ) (v : Fin G.1) :
    (iterUnary reachStep (fun _ ↦ []) (G, w, a.1) k).getD v.1 false = true ↔
      ∃ (hv : v ∉ bitSet G.1 w)
        (p : (G.2.induce (bitSet G.1 w)ᶜ).Walk ⟨a, ha⟩ ⟨v, hv⟩), p.length < k := by
  induction k generalizing v with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ]; dsimp only [reachStep]; rw [getD_map_range G.1 _ v.1 v.2]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      List.any_eq_true, List.mem_range]
    constructor
    · rintro ((hrk | ⟨hva, _⟩) | ⟨hvw, u_idx, hu_lt, ⟨hru, _⟩, hadj_bit⟩)
      · rcases (ih v).mp hrk with ⟨hv, p, hp⟩; exact ⟨hv, p, Nat.lt_succ_of_lt hp⟩
      · have hva' : v = a := Fin.ext hva; subst hva'; exact ⟨ha, .nil, Nat.zero_lt_succ k⟩
      · let u : Fin G.1 := ⟨u_idx, hu_lt⟩
        have hv : v ∉ bitSet G.1 w := by rw [mem_bitSet_iff, hvw]; decide
        rcases (ih u).mp hru with ⟨hu, p, hp⟩
        have hadj : G.2.Adj u v := (encodeFinGraph_getD_entry_eq_true_iff G u v).mp hadj_bit
        have hadj_ind : (G.2.induce (bitSet G.1 w)ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
        exact ⟨hv, p.concat hadj_ind,
          by simp only [SimpleGraph.Walk.length_concat]; exact Nat.succ_lt_succ hp⟩
    · rintro ⟨hv, p, hp⟩
      have hvw : w.getD v.1 false = false := Bool.eq_false_iff.mpr hv
      rcases walk_nil_or_snoc p with ⟨heq, _⟩ | ⟨⟨u, hu⟩, q, hadj, hlen⟩
      · have hva : v.1 = a.1 := congrArg Fin.val (Subtype.mk.inj heq).symm
        exact Or.inl (Or.inr ⟨hva, hvw⟩)
      · have hq_lt : q.length < k := by omega
        have hru := (ih u).mpr ⟨hu, q, hq_lt⟩
        have huw : w.getD u.1 false = false := Bool.eq_false_iff.mpr hu
        have hadj_bit := (encodeFinGraph_getD_entry_eq_true_iff G u v).mpr hadj
        exact Or.inr ⟨hvw, u.1, u.2, ⟨hru, huw⟩, hadj_bit⟩

private lemma reachVec_getD_eq_true_iff (G : SimpleGraph.FinGraph) (w : List Bool)
    (a b : Fin G.1) (ha : a ∉ bitSet G.1 w) (hb : b ∉ bitSet G.1 w) :
    (reachVec G w a.1).getD b.1 false = true ↔
      (G.2.induce (bitSet G.1 w)ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [reachVec, iterUnary_reachStep_getD_eq_true_iff G w a ha G.1 b]
  constructor
  · rintro ⟨_, p, _⟩; exact ⟨p⟩
  · intro hreach; classical
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    have hcard : p.support.length ≤ G.1 :=
      (hp.support_nodup.length_le_card).trans ((Fintype.card_subtype_le _).trans (by simp))
    rw [SimpleGraph.Walk.length_support] at hcard; exact ⟨hb, p, by omega⟩

/-- Correctness of `finGraphIsSepBool`: `finGraphIsSepBool G w = true` if and only if there exist
vertices `a, b : Fin G.1` such that `bitSet G.1 w` is an `a`–`b` vertex separator in `G.2`. -/
theorem finGraphIsSepBool_eq_true_iff (G : SimpleGraph.FinGraph) (w : List Bool) :
    finGraphIsSepBool G w = true ↔ ∃ a b : Fin G.1, G.2.IsVertexSep a b (bitSet G.1 w) := by
  simp only [finGraphIsSepBool, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨a_idx, ha_lt, ha_w, b_idx, hb_lt, hb_w, hnreach⟩
    let a : Fin G.1 := ⟨a_idx, ha_lt⟩; let b : Fin G.1 := ⟨b_idx, hb_lt⟩
    have ha : a ∉ bitSet G.1 w := by rw [mem_bitSet_iff]; dsimp only [a]; rw [ha_w]; decide
    have hb : b ∉ bitSet G.1 w := by rw [mem_bitSet_iff]; dsimp only [b]; rw [hb_w]; decide
    refine ⟨a, b, SimpleGraph.isVertexSep_iff_not_reachable_induce_compl.mpr ⟨ha, hb, ?_⟩⟩
    rw [← reachVec_getD_eq_true_iff G w a b ha hb, hnreach]; decide
  · rintro ⟨a, b, hsep⟩
    rcases SimpleGraph.isVertexSep_iff_not_reachable_induce_compl.mp hsep with ⟨ha, hb, hnreach⟩
    have hrv : (reachVec G w a.1).getD b.1 false = false := by
      rw [Bool.eq_false_iff, ne_eq, reachVec_getD_eq_true_iff G w a b ha hb]; exact hnreach
    exact ⟨a.1, a.2, Bool.eq_false_iff.mpr ha, b.1, b.2, Bool.eq_false_iff.mpr hb, hrv⟩

/-- Boolean verifier for whether `w : List Bool` encodes an `n`-bit subset of `G` that is a
separator of `G` and remains minimal under single-vertex removal. -/
noncomputable def finGraphIsInclMinSepBool (G : SimpleGraph.FinGraph) (w : List Bool) : Bool :=
  decide (w.length = G.1) &&
    finGraphIsSepBool G w &&
    (List.range G.1).all fun u ↦
      !(w.getD u false) || !(finGraphIsSepBool G (clearBit G.1 w u))

/-- Definitional expansion of `finGraphIsInclMinSepBool`. -/
lemma finGraphIsInclMinSepBool_def (G : SimpleGraph.FinGraph) (w : List Bool) :
    finGraphIsInclMinSepBool G w =
      (decide (w.length = G.1) &&
        finGraphIsSepBool G w &&
        (List.range G.1).all fun u ↦
          !(w.getD u false) || !(finGraphIsSepBool G (clearBit G.1 w u))) := rfl

/-- Exact logical characterization of `finGraphIsInclMinSepBool G w = true`. -/
theorem finGraphIsInclMinSepBool_eq_true_iff (G : SimpleGraph.FinGraph) (w : List Bool) :
    finGraphIsInclMinSepBool G w = true ↔
      w.length = G.1 ∧
        (∃ a b : Fin G.1, G.2.IsVertexSep a b (bitSet G.1 w)) ∧
        ∀ u ∈ bitSet G.1 w, ¬ ∃ a b : Fin G.1, G.2.IsVertexSep a b (bitSet G.1 w \ {u}) := by
  simp only [finGraphIsInclMinSepBool_def, Bool.and_eq_true, decide_eq_true_eq,
    finGraphIsSepBool_eq_true_iff, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hall u hu hsep
    rcases hall u.1 u.2 with hfalse | hnotsep
    · rw [mem_bitSet_iff, hfalse] at hu; cases hu
    · rw [← bitSet_clearBit G.1 w u, ← finGraphIsSepBool_eq_true_iff, hnotsep] at hsep; cases hsep
  · intro hmin u_idx hu_lt
    let u : Fin G.1 := ⟨u_idx, hu_lt⟩
    by_cases hu : w.getD u.1 false = true
    · right; rw [Bool.eq_false_iff, ne_eq, finGraphIsSepBool_eq_true_iff, bitSet_clearBit G.1 w u]
      exact hmin u hu
    · exact Or.inl (Bool.eq_false_iff.mpr hu)

/-- Boolean verifier for whether `w : List Bool` encodes an `n`-bit subset of `G` of size at least
`4` that is a separator of `G` and remains minimal under single-vertex removal. -/
noncomputable def finGraphIsInclMinSepGeFourBool (G : SimpleGraph.FinGraph) (w : List Bool) :
    Bool :=
  decide (w.length = G.1) &&
    decide (4 ≤ bitCard G.1 w) &&
    finGraphIsSepBool G w &&
    (List.range G.1).all fun u ↦
      !(w.getD u false) || !(finGraphIsSepBool G (clearBit G.1 w u))

/-- Definitional expansion of `finGraphIsInclMinSepGeFourBool`. -/
lemma finGraphIsInclMinSepGeFourBool_def (G : SimpleGraph.FinGraph) (w : List Bool) :
    finGraphIsInclMinSepGeFourBool G w =
      (decide (w.length = G.1) &&
        decide (4 ≤ bitCard G.1 w) &&
        finGraphIsSepBool G w &&
        (List.range G.1).all fun u ↦
          !(w.getD u false) || !(finGraphIsSepBool G (clearBit G.1 w u))) := rfl

/-- Exact logical characterization of `finGraphIsInclMinSepGeFourBool G w = true`. -/
theorem finGraphIsInclMinSepGeFourBool_eq_true_iff (G : SimpleGraph.FinGraph) (w : List Bool) :
    finGraphIsInclMinSepGeFourBool G w = true ↔
      w.length = G.1 ∧
        4 ≤ (bitSet G.1 w).ncard ∧
        (∃ a b : Fin G.1, G.2.IsVertexSep a b (bitSet G.1 w)) ∧
        ∀ u ∈ bitSet G.1 w, ¬ ∃ a b : Fin G.1, G.2.IsVertexSep a b (bitSet G.1 w \ {u}) := by
  simp only [finGraphIsInclMinSepGeFourBool_def, Bool.and_eq_true, decide_eq_true_eq,
    ncard_bitSet_eq_bitCard, finGraphIsSepBool_eq_true_iff, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hall u hu hsep
    rcases hall u.1 u.2 with hfalse | hnotsep
    · rw [mem_bitSet_iff, hfalse] at hu; cases hu
    · rw [← bitSet_clearBit G.1 w u, ← finGraphIsSepBool_eq_true_iff, hnotsep] at hsep; cases hsep
  · intro hmin u_idx hu_lt
    let u : Fin G.1 := ⟨u_idx, hu_lt⟩
    by_cases hu : w.getD u.1 false = true
    · right; rw [Bool.eq_false_iff, ne_eq, finGraphIsSepBool_eq_true_iff, bitSet_clearBit G.1 w u]
      exact hmin u hu
    · exact Or.inl (Bool.eq_false_iff.mpr hu)

/-! ### 3. Polynomial-Time Computability of `finGraphIsSepBool` and $\mathrm{NP}$ Membership -/

section PolyTimeHelpers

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
private lemma ppow [Finite αΓ] {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) (c : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x) ^ c) := by
  induction c with
  | zero => exact (pconst 1).of_eq fun _ ↦ by simp
  | succ c ih => exact (pmul ih hf).of_eq fun _ ↦ by rw [Nat.pow_succ]
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pcons {f : α → Bool} {g : α → List Bool}
    (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons

end PolyTimeHelpers

/-- Extracting the vertex count `G.1 : ℕ` (in unary) from `G : SimpleGraph.FinGraph` is computable
in polynomial time. -/
theorem computableInPolyTime_finGraphNumVertices :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Identity re-encoding of `SimpleGraph.encodeFinGraph` as a `List Bool`. -/
theorem computableInPolyTime_encodeFinGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Computing `bitCard n w` on `(n, w) : ℕ × List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_bitCard :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
      (fun p : ℕ × List Bool ↦ bitCard p.1 p.2) :=
  pfst.count_lt (pgetD (pfst.comp psnd) psnd)

/-- Computing `clearBit n w u` on `((n, w), u) : (ℕ × List Bool) × ℕ` is computable in polynomial
time. -/
theorem computableInPolyTime_clearBit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit)
      (id : List Bool → List Bool) (fun p : (ℕ × List Bool) × ℕ ↦ clearBit p.1.1 p.1.2 p.2) := by
  let enc0 := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
  have hn : ComputableInPolyTime enc0 unaryUnit (fun p : (ℕ × List Bool) × ℕ ↦ p.1.1) :=
    pfst.comp pfst
  have hbody :
      ComputableInPolyTime (encodeProdList enc0 unaryUnit) encodeBool
        (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦
          q.1.1.2.getD q.2 false && decide (q.2 ≠ q.1.2)) := by
    have hw : ComputableInPolyTime (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
        (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
    have hu : ComputableInPolyTime (encodeProdList enc0 unaryUnit) unaryUnit
        (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
    have hv : ComputableInPolyTime (encodeProdList enc0 unaryUnit) unaryUnit Prod.snd := psnd
    refine ((pgetD hw hv).and (peq hv hu).not).of_eq fun q ↦ ?_; simp
  exact hn.build_bool_list hbody

private theorem computableInPolyTime_reachStep :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList
          (encodeProdList SimpleGraph.encodeFinGraph
            (encodeProdList (id : List Bool → List Bool) unaryUnit))
          unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) reachStep := by
  let encGWa := encodeProdList SimpleGraph.encodeFinGraph
    (encodeProdList (id : List Bool → List Bool) unaryUnit)
  let encStep := encodeProdList (encodeProdList encGWa unaryUnit) (id : List Bool → List Bool)
  let encV := encodeProdList encStep unaryUnit
  let encU := encodeProdList encV unaryUnit
  have hG_step : ComputableInPolyTime encStep SimpleGraph.encodeFinGraph
      (fun p : ((SimpleGraph.FinGraph × List Bool × ℕ) × ℕ) × List Bool ↦ p.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hn_step : ComputableInPolyTime encStep unaryUnit (fun p ↦ p.1.1.1.1) :=
    hG_step.comp computableInPolyTime_finGraphNumVertices
  have hn_V : ComputableInPolyTime encV unaryUnit (fun q ↦ q.1.1.1.1.1) := pfst.comp hn_step
  have hw_V : ComputableInPolyTime encV (id : List Bool → List Bool) (fun q ↦ q.1.1.1.2.1) :=
    (((pfst.comp pfst).comp pfst).comp psnd).comp pfst
  have ha_V : ComputableInPolyTime encV unaryUnit (fun q ↦ q.1.1.1.2.2) :=
    (((pfst.comp pfst).comp pfst).comp psnd).comp psnd
  have hr_V : ComputableInPolyTime encV (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp psnd
  have hv_V : ComputableInPolyTime encV unaryUnit Prod.snd := psnd
  have hGbits_U : ComputableInPolyTime encU (id : List Bool → List Bool)
      (fun z ↦ SimpleGraph.encodeFinGraph z.1.1.1.1.1) :=
    (pfst.comp (pfst.comp hG_step)).comp computableInPolyTime_encodeFinGraph_bits
  have hn_U : ComputableInPolyTime encU unaryUnit (fun z ↦ z.1.1.1.1.1.1) := pfst.comp hn_V
  have hw_U : ComputableInPolyTime encU (id : List Bool → List Bool) (fun z ↦ z.1.1.1.1.2.1) :=
    pfst.comp hw_V
  have hr_U : ComputableInPolyTime encU (id : List Bool → List Bool) (fun z ↦ z.1.1.2) :=
    pfst.comp hr_V
  have hv_U : ComputableInPolyTime encU unaryUnit (fun z ↦ z.1.2) := pfst.comp hv_V
  have hu_U : ComputableInPolyTime encU unaryUnit Prod.snd := psnd
  have hinner := ((pgetD hr_U hu_U).and (pgetD hw_U hu_U).not).and
    (pgetD hGbits_U (padd (pmul hu_U hn_U) hv_U))
  have hany := hn_V.exists_lt hinner
  have hbit := ((pgetD hr_V hv_V).or ((peq hv_V ha_V).and (pgetD hw_V hv_V).not)).or
    ((pgetD hw_V hv_V).not.and hany)
  exact hn_step.build_bool_list hbit

private theorem computableInPolyTime_reachVec :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) unaryUnit))
      (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool × ℕ ↦ reachVec p.1 p.2.1 p.2.2) := by
  let encGWa := encodeProdList SimpleGraph.encodeFinGraph
    (encodeProdList (id : List Bool → List Bool) unaryUnit)
  have hbound : ComputableInPolyTime encGWa unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_finGraphNumVertices
  refine hbound.iterate_unary (pconst []) computableInPolyTime_reachStep Polynomial.X ?_
  intro ⟨G, w, a⟩ j _
  have hlen_le : (iterUnary reachStep (fun _ ↦ []) (G, w, a) j).length ≤ G.1 := by
    cases j with | zero => simp | succ k => simp [iterUnary_succ, reachStep]
  have hG_le : G.1 ≤ (encGWa (G, w, a)).length := by
    simp only [encGWa, length_encodeProdList, SimpleGraph.length_encodeFinGraph, id_eq,
      length_unaryUnit]
    have hsq : G.1 ≤ G.1 * G.1 := Nat.le_mul_self G.1
    omega
  simpa using hlen_le.trans hG_le

/-- `finGraphIsSepBool` is computable in polynomial time. -/
theorem computableInPolyTime_finGraphIsSepBool :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)) encodeBool
      (fun p : SimpleGraph.FinGraph × List Bool ↦ finGraphIsSepBool p.1 p.2) := by
  let encGW := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encA := encodeProdList encGW unaryUnit
  let encB := encodeProdList encA unaryUnit
  have hn_GW : ComputableInPolyTime encGW unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_finGraphNumVertices
  have hn_A : ComputableInPolyTime encA unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn_GW
  have hw_A : ComputableInPolyTime encA (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp psnd
  have ha_A : ComputableInPolyTime encA unaryUnit Prod.snd := psnd
  have hG_B : ComputableInPolyTime encB SimpleGraph.encodeFinGraph (fun z ↦ z.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hw_B : ComputableInPolyTime encB (id : List Bool → List Bool) (fun z ↦ z.1.1.2) :=
    pfst.comp hw_A
  have ha_B : ComputableInPolyTime encB unaryUnit (fun z ↦ z.1.2) := pfst.comp ha_A
  have hb_B : ComputableInPolyTime encB unaryUnit Prod.snd := psnd
  have hrv_B := (hG_B.prodMk (hw_B.prodMk ha_B)).comp computableInPolyTime_reachVec
  have hbodyB := (pgetD hw_B hb_B).not.and (pgetD hrv_B hb_B).not
  have hbodyA := (pgetD hw_A ha_A).not.and (hn_A.exists_lt hbodyB)
  exact hn_GW.exists_lt hbodyA

/-- `finGraphIsInclMinSepBool` is computable in polynomial time. -/
theorem computableInPolyTime_finGraphIsInclMinSepBool :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)) encodeBool
      (fun p : SimpleGraph.FinGraph × List Bool ↦ finGraphIsInclMinSepBool p.1 p.2) := by
  let encGW := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encU := encodeProdList encGW unaryUnit
  have hG : ComputableInPolyTime encGW SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hw : ComputableInPolyTime encGW (id : List Bool → List Bool) Prod.snd := psnd
  have hn : ComputableInPolyTime encGW unaryUnit (fun p ↦ p.1.1) :=
    hG.comp computableInPolyTime_finGraphNumVertices
  have hwlen := hw.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hlenEq := peq hwlen hn
  have hG_U : ComputableInPolyTime encU SimpleGraph.encodeFinGraph (fun q ↦ q.1.1) := pfst.comp hG
  have hn_U : ComputableInPolyTime encU unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn
  have hw_U : ComputableInPolyTime encU (id : List Bool → List Bool) (fun q ↦ q.1.2) := pfst.comp hw
  have hu_U : ComputableInPolyTime encU unaryUnit Prod.snd := psnd
  have hclr_U := ((hn_U.prodMk hw_U).prodMk hu_U).comp computableInPolyTime_clearBit
  have hsepClr_U := (hG_U.prodMk hclr_U).comp computableInPolyTime_finGraphIsSepBool
  have hall := hn.forall_lt ((pgetD hw_U hu_U).not.or hsepClr_U.not)
  exact (hlenEq.and computableInPolyTime_finGraphIsSepBool).and hall

/-- `finGraphIsInclMinSepGeFourBool` is computable in polynomial time. -/
theorem computableInPolyTime_finGraphIsInclMinSepGeFourBool :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)) encodeBool
      (fun p : SimpleGraph.FinGraph × List Bool ↦ finGraphIsInclMinSepGeFourBool p.1 p.2) := by
  let encGW := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  have hn : ComputableInPolyTime encGW unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_finGraphNumVertices
  have hw : ComputableInPolyTime encGW (id : List Bool → List Bool) Prod.snd := psnd
  have hge4 := ple (pconst 4) ((hn.prodMk hw).comp computableInPolyTime_bitCard)
  refine (computableInPolyTime_finGraphIsInclMinSepBool.and hge4).of_eq fun p ↦ ?_
  dsimp only [finGraphIsInclMinSepBool, finGraphIsInclMinSepGeFourBool]; ac_rfl

/-- The decision language of finite graphs admitting a certificate `w : List Bool` with
`finGraphIsInclMinSepGeFourBool G w = true` belongs to `Computability.InNP`. -/
theorem inNP_exists_finGraphIsInclMinSepGeFourBool :
    InNP SimpleGraph.encodeFinGraph
      {G : SimpleGraph.FinGraph |
        ∃ w : List Bool,
          w.length ≤ (SimpleGraph.encodeFinGraph G).length ∧
            finGraphIsInclMinSepGeFourBool G w = true} := by
  rw [inNP_iff]
  refine ⟨Polynomial.X, fun p ↦ finGraphIsInclMinSepGeFourBool p.1 p.2,
    computableInPolyTime_finGraphIsInclMinSepGeFourBool, fun G ↦ ?_⟩
  simp [Polynomial.eval_X]

/-- Unbounded-witness variant of `inNP_exists_finGraphIsInclMinSepGeFourBool`: since
`finGraphIsInclMinSepGeFourBool G w = true` enforces `w.length = G.1 ≤ G.1 * G.1`, the language
`{G | ∃ w, finGraphIsInclMinSepGeFourBool G w = true}` belongs to `Computability.InNP`. -/
theorem inNP_exists_finGraphIsInclMinSepGeFourBool' :
    InNP SimpleGraph.encodeFinGraph
      {G : SimpleGraph.FinGraph |
        ∃ w : List Bool, finGraphIsInclMinSepGeFourBool G w = true} := by
  have heq :
      {G : SimpleGraph.FinGraph |
        ∃ w : List Bool, finGraphIsInclMinSepGeFourBool G w = true} =
      {G : SimpleGraph.FinGraph |
        ∃ w : List Bool,
          w.length ≤ (SimpleGraph.encodeFinGraph G).length ∧
            finGraphIsInclMinSepGeFourBool G w = true} := by
    ext G; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_, hw⟩, fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩
    have hlen : w.length = G.1 := (finGraphIsInclMinSepGeFourBool_eq_true_iff G w).mp hw |>.1
    rw [hlen, SimpleGraph.length_encodeFinGraph]; exact Nat.le_mul_self G.1
  rw [heq]; exact inNP_exists_finGraphIsInclMinSepGeFourBool

/-! ### 4. Output-Polynomial Time Enumeration and Polynomial Cutoff Simulation -/

/-- Iterative state trace `st_k` of a general stateful enumerator `(start, next)` on input `x`,
where `next (x, st)` returns `(cont, emitFlag, emittedSol, nextSt)`. -/
def outEnumState {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × Bool × List Bool × List Bool) (x : α) : ℕ → List Bool
  | 0 => start x
  | k + 1 => (next (x, outEnumState start next x k)).2.2.2

/-- Definitional expansion of `outEnumState`. -/
lemma outEnumState_def {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × Bool × List Bool × List Bool) (x : α) (k : ℕ) :
    outEnumState start next x k =
      match k with | 0 => start x | m + 1 => (next (x, outEnumState start next x m)).2.2.2 := by
  cases k <;> rfl

/-- Initial state of `outEnumState` at step `0`. -/
@[simp, grind =]
lemma outEnumState_zero {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × Bool × List Bool × List Bool) (x : α) :
    outEnumState start next x 0 = start x := rfl

/-- Step recurrence of `outEnumState`. -/
@[simp, grind =]
lemma outEnumState_succ {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × Bool × List Bool × List Bool) (x : α) (k : ℕ) :
    outEnumState start next x (k + 1) = (next (x, outEnumState start next x k)).2.2.2 := rfl

/-- List of bitstring solutions emitted by `(start, next)` on input `x` during the first `T`
transitions (at those steps `k < T` where the emission flag `.2.1` is `true`). -/
def outEnumEmitted {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × Bool × List Bool × List Bool) (x : α) (T : ℕ) :
    List (List Bool) :=
  ((List.range T).filter fun k ↦ (next (x, outEnumState start next x k)).2.1).map fun k ↦
    (next (x, outEnumState start next x k)).2.2.1

/-- Definitional expansion of `outEnumEmitted`. -/
lemma outEnumEmitted_def {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × Bool × List Bool × List Bool) (x : α) (T : ℕ) :
    outEnumEmitted start next x T =
      ((List.range T).filter fun k ↦ (next (x, outEnumState start next x k)).2.1).map fun k ↦
        (next (x, outEnumState start next x k)).2.2.1 := rfl

/-- At `T = 0`, `outEnumEmitted` is empty. -/
@[simp, grind =]
lemma outEnumEmitted_zero {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × Bool × List Bool × List Bool) (x : α) :
    outEnumEmitted start next x 0 = [] := rfl

/-- Step recurrence of `outEnumEmitted` at `T + 1`. -/
lemma outEnumEmitted_succ {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × Bool × List Bool × List Bool) (x : α) (T : ℕ) :
    outEnumEmitted start next x (T + 1) =
      outEnumEmitted start next x T ++
        if (next (x, outEnumState start next x T)).2.1 then
          [(next (x, outEnumState start next x T)).2.2.1]
        else [] := by
  simp only [outEnumEmitted_def, List.range_succ, List.filter_append, List.map_append,
    List.filter_cons, List.filter_nil]
  split_ifs <;> simp

/-- Canonical finite-alphabet encoding of the 4-tuple transition output
`(cont, emitFlag, emittedSol, nextSt) : Bool × Bool × List Bool × List Bool`. -/
abbrev encodeOutNext :
    Bool × Bool × List Bool × List Bool → List (Bool ⊕ (Bool ⊕ (Bool ⊕ Bool))) :=
  encodeProdList encodeBool
    (encodeProdList encodeBool
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))

/-- A solution family `sols : α → Finset (List Bool)` is *enumerable in output-polynomial time*
relative to input encoding `ea : α → List αΓ` if there exist polynomial-time computable `start`
and `next`, a state-length polynomial `S`, a total-step polynomial `P`, and a stopping step count
`T : α → ℕ` such that on every input `x : α`:
1. `next` continues (`cont = true`) for all `k < T x` and halts (`cont = false`) at `T x`;
2. every intermediate state `outEnumState start next x k` (`k ≤ T x`) has length at most
   `S.eval ((ea x).length + (sols x).card)`;
3. the emitted solutions `(outEnumEmitted start next x (T x)).toFinset` equal `sols x`; and
4. the total number of transitions `T x` is at most `P.eval ((ea x).length + (sols x).card)`. -/
def OutputPolyEnumerable {α αΓ : Type} (ea : α → List αΓ) (sols : α → Finset (List Bool)) :
    Prop :=
  ∃ (start : α → List Bool)
    (next : α × List Bool → Bool × Bool × List Bool × List Bool)
    (S P : Polynomial ℕ) (T : α → ℕ),
    ComputableInPolyTime ea (id : List Bool → List Bool) start ∧
      ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
        encodeOutNext next ∧
      ∀ x : α,
        (∀ k < T x, (next (x, outEnumState start next x k)).1 = true) ∧
          (next (x, outEnumState start next x (T x))).1 = false ∧
          (∀ k ≤ T x,
            (outEnumState start next x k).length ≤ S.eval ((ea x).length + (sols x).card)) ∧
          (outEnumEmitted start next x (T x)).toFinset = sols x ∧
          T x ≤ P.eval ((ea x).length + (sols x).card)

/-- Definitional expansion of `OutputPolyEnumerable`. -/
lemma outputPolyEnumerable_def {α αΓ : Type} (ea : α → List αΓ)
    (sols : α → Finset (List Bool)) :
    OutputPolyEnumerable ea sols =
      (∃ (start : α → List Bool)
        (next : α × List Bool → Bool × Bool × List Bool × List Bool)
        (S P : Polynomial ℕ) (T : α → ℕ),
        ComputableInPolyTime ea (id : List Bool → List Bool) start ∧
          ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
            encodeOutNext next ∧
          ∀ x : α,
            (∀ k < T x, (next (x, outEnumState start next x k)).1 = true) ∧
              (next (x, outEnumState start next x (T x))).1 = false ∧
              (∀ k ≤ T x,
                (outEnumState start next x k).length ≤ S.eval ((ea x).length + (sols x).card)) ∧
              (outEnumEmitted start next x (T x)).toFinset = sols x ∧
              T x ≤ P.eval ((ea x).length + (sols x).card)) := rfl

/-- Equivalence characterization of `OutputPolyEnumerable`. -/
@[simp, grind =]
lemma outputPolyEnumerable_iff {α αΓ : Type} {ea : α → List αΓ}
    {sols : α → Finset (List Bool)} :
    OutputPolyEnumerable ea sols ↔
      ∃ (start : α → List Bool)
        (next : α × List Bool → Bool × Bool × List Bool × List Bool)
        (S P : Polynomial ℕ) (T : α → ℕ),
        ComputableInPolyTime ea (id : List Bool → List Bool) start ∧
          ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
            encodeOutNext next ∧
          ∀ x : α,
            (∀ k < T x, (next (x, outEnumState start next x k)).1 = true) ∧
              (next (x, outEnumState start next x (T x))).1 = false ∧
              (∀ k ≤ T x,
                (outEnumState start next x k).length ≤ S.eval ((ea x).length + (sols x).card)) ∧
              (outEnumEmitted start next x (T x)).toFinset = sols x ∧
              T x ≤ P.eval ((ea x).length + (sols x).card) :=
  Iff.rfl

/-- Graph output-polynomial enumerability with the $(n + m + d)^c$ step bound on connected graphs
`G : SimpleGraph.FinGraph` (`n = G.1`, `m = Nat.card G.2.edgeSet`, `d = (sols G).card`). -/
def OutputPolyNMDEnumerable (sols : SimpleGraph.FinGraph → Finset (List Bool)) : Prop :=
  ∃ (start : SimpleGraph.FinGraph → List Bool)
    (next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool)
    (S : Polynomial ℕ) (T : SimpleGraph.FinGraph → ℕ) (c : ℕ),
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool) start ∧
      ComputableInPolyTime
        (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
        encodeOutNext next ∧
      ∀ G : SimpleGraph.FinGraph, G.2.Connected →
        (∀ k < T G, (next (G, outEnumState start next G k)).1 = true) ∧
          (next (G, outEnumState start next G (T G))).1 = false ∧
          (∀ k ≤ T G,
            (outEnumState start next G k).length ≤
              S.eval ((SimpleGraph.encodeFinGraph G).length + (sols G).card)) ∧
          (outEnumEmitted start next G (T G)).toFinset = sols G ∧
          T G ≤ (G.1 + Nat.card G.2.edgeSet + (sols G).card) ^ c

/-- Definitional expansion of `OutputPolyNMDEnumerable`. -/
lemma outputPolyNMDEnumerable_def (sols : SimpleGraph.FinGraph → Finset (List Bool)) :
    OutputPolyNMDEnumerable sols =
      (∃ (start : SimpleGraph.FinGraph → List Bool)
        (next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool)
        (S : Polynomial ℕ) (T : SimpleGraph.FinGraph → ℕ) (c : ℕ),
        ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool) start ∧
          ComputableInPolyTime
            (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
            encodeOutNext next ∧
          ∀ G : SimpleGraph.FinGraph, G.2.Connected →
            (∀ k < T G, (next (G, outEnumState start next G k)).1 = true) ∧
              (next (G, outEnumState start next G (T G))).1 = false ∧
              (∀ k ≤ T G,
                (outEnumState start next G k).length ≤
                  S.eval ((SimpleGraph.encodeFinGraph G).length + (sols G).card)) ∧
              (outEnumEmitted start next G (T G)).toFinset = sols G ∧
              T G ≤ (G.1 + Nat.card G.2.edgeSet + (sols G).card) ^ c) := rfl

/-- Equivalence characterization of `OutputPolyNMDEnumerable`. -/
@[simp, grind =]
lemma outputPolyNMDEnumerable_iff {sols : SimpleGraph.FinGraph → Finset (List Bool)} :
    OutputPolyNMDEnumerable sols ↔
      ∃ (start : SimpleGraph.FinGraph → List Bool)
        (next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool)
        (S : Polynomial ℕ) (T : SimpleGraph.FinGraph → ℕ) (c : ℕ),
        ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool) start ∧
          ComputableInPolyTime
            (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
            encodeOutNext next ∧
          ∀ G : SimpleGraph.FinGraph, G.2.Connected →
            (∀ k < T G, (next (G, outEnumState start next G k)).1 = true) ∧
              (next (G, outEnumState start next G (T G))).1 = false ∧
              (∀ k ≤ T G,
                (outEnumState start next G k).length ≤
                  S.eval ((SimpleGraph.encodeFinGraph G).length + (sols G).card)) ∧
              (outEnumEmitted start next G (T G)).toFinset = sols G ∧
              T G ≤ (G.1 + Nat.card G.2.edgeSet + (sols G).card) ^ c :=
  Iff.rfl

private lemma outEnumState_lift {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × List Bool × List Bool) (x : α) (k : ℕ) :
    outEnumState start (fun p ↦ ((next p).1, (next p).1, (next p).2.1, (next p).2.2)) x k =
      enumState start next x k := by
  induction k with | zero => rfl | succ k ih => simp [outEnumState_succ, enumState_succ, ih]

/-- Every polynomial-delay enumerable solution family is output-polynomial time enumerable. -/
theorem polyDelayEnumerable_imp_outputPolyEnumerable {α αΓ : Type} {ea : α → List αΓ}
    {sols : α → Finset (List Bool)} (h : PolyDelayEnumerable ea sols) :
    OutputPolyEnumerable ea sols := by
  rcases polyDelayEnumerable_iff.mp h with ⟨start, next, S, K, hstart, hnext, hspec⟩
  let next' : α × List Bool → Bool × Bool × List Bool × List Bool :=
    fun p ↦ ((next p).1, (next p).1, (next p).2.1, (next p).2.2)
  have h1 := hnext.comp pfst
  have h2 := hnext.comp psnd
  have hnext' :
      ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeOutNext next' :=
    h1.prodMk (h1.prodMk h2)
  refine ⟨start, next', S, Polynomial.X, K, hstart, hnext', fun x ↦ ?_⟩
  rcases hspec x with ⟨hcont, hstop, hlen, hnodup, hfin⟩
  have hem : outEnumEmitted start next' x (K x) = enumOutputs start next x (K x) := by
    rw [outEnumEmitted_def, enumOutputs_def]
    have hflt : (List.range (K x)).filter (fun k ↦ (next' (x, outEnumState start next' x k)).2.1) =
        List.range (K x) :=
      List.filter_eq_self.mpr fun k hk ↦ by
        rw [outEnumState_lift]; exact hcont k (List.mem_range.mp hk)
    rw [hflt]; exact List.map_congr_left fun k _ ↦ by simp [next', outEnumState_lift]
  have hKcard : K x = (sols x).card := by
    rw [← hfin, List.toFinset_card_of_nodup hnodup, length_enumOutputs]
  refine ⟨fun k hk ↦ by simpa [next', outEnumState_lift] using hcont k hk,
    by simpa [next', outEnumState_lift] using hstop,
    fun k hk ↦ by
      dsimp only [next']; rw [outEnumState_lift]
      exact (hlen k hk).trans (Polynomial.monotone_eval_nat S (Nat.le_add_right _ _)),
    by rw [hem, hfin], ?_⟩
  simp only [Polynomial.eval_X, hKcard]; omega

/-- Every polynomial-delay enumerable graph solution family satisfies `OutputPolyNMDEnumerable`. -/
theorem polyDelayEnumerable_imp_outputPolyNMDEnumerable
    {sols : SimpleGraph.FinGraph → Finset (List Bool)}
    (h : PolyDelayEnumerable SimpleGraph.encodeFinGraph sols) :
    OutputPolyNMDEnumerable sols := by
  rcases polyDelayEnumerable_iff.mp h with ⟨start, next, S, K, hstart, hnext, hspec⟩
  let next' : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool :=
    fun p ↦ ((next p).1, (next p).1, (next p).2.1, (next p).2.2)
  have h1 := hnext.comp pfst
  have h2 := hnext.comp psnd
  have hnext' :
      ComputableInPolyTime
        (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
        encodeOutNext next' :=
    h1.prodMk (h1.prodMk h2)
  refine ⟨start, next', S, K, 1, hstart, hnext', fun G _ ↦ ?_⟩
  rcases hspec G with ⟨hcont, hstop, hlen, hnodup, hfin⟩
  have hem : outEnumEmitted start next' G (K G) = enumOutputs start next G (K G) := by
    rw [outEnumEmitted_def, enumOutputs_def]
    have hflt : (List.range (K G)).filter (fun k ↦ (next' (G, outEnumState start next' G k)).2.1) =
        List.range (K G) :=
      List.filter_eq_self.mpr fun k hk ↦ by
        rw [outEnumState_lift]; exact hcont k (List.mem_range.mp hk)
    rw [hflt]; exact List.map_congr_left fun k _ ↦ by simp [next', outEnumState_lift]
  have hKcard : K G = (sols G).card := by
    rw [← hfin, List.toFinset_card_of_nodup hnodup, length_enumOutputs]
  refine ⟨fun k hk ↦ by simpa [next', outEnumState_lift] using hcont k hk,
    by simpa [next', outEnumState_lift] using hstop,
    fun k hk ↦ by
      dsimp only [next']; rw [outEnumState_lift]
      exact (hlen k hk).trans (Polynomial.monotone_eval_nat S (Nat.le_add_right _ _)),
    by rw [hem, hfin], ?_⟩
  rw [pow_one, hKcard]; omega

/-! ### 5. General Polynomial-Time Bounded Cutoff Simulation -/

private def simInit (start : SimpleGraph.FinGraph → List Bool) (G : SimpleGraph.FinGraph) :
    List Bool :=
  false :: false :: start G

private noncomputable def simStep (S : Polynomial ℕ)
    (next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool)
    (p : (SimpleGraph.FinGraph × ℕ) × List Bool) : List Bool :=
  let G := p.1.1; let s := p.2
  let halted := s.headD false; let found := s.tail.headD false; let st := s.tail.tail
  if halted then
    true :: found :: st
  else
    let res := next (G, st)
    if res.1 then
      if decide (res.2.2.2.length ≤ S.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3)) then
        let newFound := found || (res.2.1 && decide (4 ≤ bitCard G.1 res.2.2.1))
        false :: newFound :: res.2.2.2
      else
        true :: true :: st
    else
      true :: found :: st

private def foundBefore (start : SimpleGraph.FinGraph → List Bool)
    (next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool)
    (G : SimpleGraph.FinGraph) (m : ℕ) : Bool :=
  (outEnumEmitted start next G m).any fun w ↦ decide (4 ≤ bitCard G.1 w)

private lemma foundBefore_succ (start : SimpleGraph.FinGraph → List Bool)
    (next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool)
    (G : SimpleGraph.FinGraph) (m : ℕ) :
    foundBefore start next G (m + 1) =
      (foundBefore start next G m ||
        ((next (G, outEnumState start next G m)).2.1 &&
          decide (4 ≤ bitCard G.1 (next (G, outEnumState start next G m)).2.2.1))) := by
  simp only [foundBefore, outEnumEmitted_succ, List.any_append]
  split_ifs with h <;> simp [h]

private lemma length_iterUnary_simStep_le (S : Polynomial ℕ)
    (start : SimpleGraph.FinGraph → List Bool)
    (next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool)
    (G : SimpleGraph.FinGraph) (j : ℕ) :
    (iterUnary (simStep S next) (simInit start) G j).length ≤
      2 + (start G).length + S.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3) := by
  have hst :
      ∀ k, ((iterUnary (simStep S next) (simInit start) G k).tail.tail).length ≤
          (start G).length + S.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3) ∧
        (iterUnary (simStep S next) (simInit start) G k).length =
          2 + ((iterUnary (simStep S next) (simInit start) G k).tail.tail).length := fun k ↦ by
    induction k with
    | zero => simp only [iterUnary_zero, simInit, List.tail_cons, List.length_cons]; omega
    | succ k ih =>
      rw [iterUnary_succ]; dsimp only [simStep]
      split_ifs with h1 h2 h3 <;> (try rw [decide_eq_true_eq] at h3) <;>
        simp only [List.tail_cons, List.length_cons] <;> omega
  have hk := hst j; omega

private lemma iterUnary_simStep_of_le (S : Polynomial ℕ)
    (start : SimpleGraph.FinGraph → List Bool)
    (next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool)
    (G : SimpleGraph.FinGraph) (K : ℕ)
    (hcont : ∀ j < K, (next (G, outEnumState start next G j)).1 = true)
    (hlen : ∀ j < K,
      (outEnumState start next G (j + 1)).length ≤
        S.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3)) :
    ∀ k ≤ K,
      iterUnary (simStep S next) (simInit start) G k =
        false :: foundBefore start next G k :: outEnumState start next G k := by
  intro k; induction k with
  | zero => intro _; rw [iterUnary_zero]; rfl
  | succ k ih =>
    intro hk1; rw [iterUnary_succ, ih (by omega)]
    have h1 : (next (G, outEnumState start next G k)).1 = true := hcont k (by omega)
    have h2 : (next (G, outEnumState start next G k)).2.2.2.length ≤
        S.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3) := hlen k (by omega)
    dsimp only [simStep, List.headD_cons, List.tail_cons]
    simp only [h1, decide_eq_true h2, Bool.false_eq_true, ↓reduceIte,
      foundBefore_succ, outEnumState_succ]

private lemma iterUnary_simStep_of_halt_true (S : Polynomial ℕ)
    (next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool)
    (init : SimpleGraph.FinGraph → List Bool) (G : SimpleGraph.FinGraph) (K : ℕ)
    (b : Bool) (st : List Bool)
    (hK : iterUnary (simStep S next) init G K = true :: b :: st) :
    ∀ d : ℕ, iterUnary (simStep S next) init G (K + d) = true :: b :: st := by
  intro d; induction d with
  | zero => simpa using hK
  | succ d ih => rw [← Nat.add_assoc, iterUnary_succ, ih]; rfl

private lemma iterUnary_simStep_of_gt (S : Polynomial ℕ)
    (start : SimpleGraph.FinGraph → List Bool)
    (next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool)
    (G : SimpleGraph.FinGraph) (T : ℕ)
    (hcont : ∀ k < T, (next (G, outEnumState start next G k)).1 = true)
    (hstop : (next (G, outEnumState start next G T)).1 = false)
    (hlen : ∀ j < T,
      (outEnumState start next G (j + 1)).length ≤
        S.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3)) :
    ∀ d : ℕ,
      iterUnary (simStep S next) (simInit start) G (T + 1 + d) =
        true :: foundBefore start next G T :: outEnumState start next G T := by
  intro d
  refine iterUnary_simStep_of_halt_true S next (simInit start) G (T + 1) _ _ ?_ d
  rw [iterUnary_succ, iterUnary_simStep_of_le S start next G T hcont hlen T le_rfl]
  dsimp only [simStep]; simp [hstop]

private theorem computableInPolyTime_simStep (S : Polynomial ℕ)
    {next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool}
    (hnext :
      ComputableInPolyTime
        (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
        encodeOutNext next) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) (simStep S next) := by
  let enc := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
    (id : List Bool → List Bool)
  have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun p ↦ p.1.1) := pfst.comp pfst
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) :=
    hG.comp computableInPolyTime_finGraphNumVertices
  have hGlen :
      ComputableInPolyTime enc unaryUnit (fun p ↦ (SimpleGraph.encodeFinGraph p.1.1).length) :=
    hG.comp (computableInPolyTime_length SimpleGraph.encodeFinGraph)
  have hs : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hhalted := hs.comp computableInPolyTime_list_headD
  have hfound := (hs.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_headD
  have hst := (hs.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_tail
  have hres := (hG.prodMk hst).comp hnext
  have hcont := hres.comp pfst
  have hemit := (hres.comp psnd).comp pfst
  have hsol := ((hres.comp psnd).comp psnd).comp pfst
  have hnextSt := ((hres.comp psnd).comp psnd).comp psnd
  have hnextStLen := hnextSt.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hPeval : ComputableInPolyTime unaryUnit unaryUnit (fun m ↦ S.eval m) :=
    (computableInPolyTime_evalPoly_unary unaryUnit S).of_eq fun m ↦ by simp
  have hLenLe := ple hnextStLen ((padd hGlen (ppow hn 3)).comp hPeval)
  have hsolCard := (hn.prodMk hsol).comp computableInPolyTime_bitCard
  have hnewFound := hfound.or (hemit.and (ple (pconst 4) hsolCard))
  have hfreeze := pcons (pconst true) (pcons hfound hst)
  have hoverflow := pcons (pconst true) (pcons (pconst true) hst)
  have hstepCont := pcons (pconst false) (pcons hnewFound hnextSt)
  exact ComputableInPolyTime.ite hhalted hfreeze
    (ComputableInPolyTime.ite hcont
      (ComputableInPolyTime.ite hLenLe hstepCont hoverflow)
      hfreeze)

private theorem exists_polyTime_decider_of_cutoff
    {sols : SimpleGraph.FinGraph → Finset (List Bool)}
    {P : SimpleGraph.FinGraph → Prop}
    {start : SimpleGraph.FinGraph → List Bool}
    {next : SimpleGraph.FinGraph × List Bool → Bool × Bool × List Bool × List Bool}
    (S : Polynomial ℕ) (T : SimpleGraph.FinGraph → ℕ) {B : SimpleGraph.FinGraph → ℕ}
    (hstart : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool) start)
    (hnext :
      ComputableInPolyTime
        (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
        encodeOutNext next)
    (hB : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit B)
    (hspec : ∀ G : SimpleGraph.FinGraph, P G →
      (∀ k < T G, (next (G, outEnumState start next G k)).1 = true) ∧
        (next (G, outEnumState start next G (T G))).1 = false ∧
        (∀ k ≤ T G,
          (outEnumState start next G k).length ≤
            S.eval ((SimpleGraph.encodeFinGraph G).length + (sols G).card)) ∧
        (outEnumEmitted start next G (T G)).toFinset = sols G ∧
        ((∀ w ∈ sols G, bitCard G.1 w < 4) → (sols G).card ≤ G.1 ^ 3 ∧ T G ≤ B G)) :
    ∃ dec : SimpleGraph.FinGraph → Bool,
      ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool dec ∧
        ∀ G : SimpleGraph.FinGraph, P G →
          (dec G = true ↔ ∃ w ∈ sols G, 4 ≤ bitCard G.1 w) := by
  rcases hstart.exists_output_length_poly with ⟨S₀, hS₀⟩
  have hinit := pcons (pconst false) (pcons (pconst false) hstart)
  have hbound := hB.comp computableInPolyTime_succ_unary
  have hiter :
      ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
        (fun G ↦ iterUnary (simStep S next) (simInit start) G (B G + 1)) := by
    refine hbound.iterate_unary hinit (computableInPolyTime_simStep S hnext)
      (Polynomial.C 2 + S₀ + S.comp (Polynomial.X + Polynomial.X ^ 3)) fun G j _ ↦ ?_
    have h1 := length_iterUnary_simStep_le S start next G j
    have h2 : (start G).length ≤ S₀.eval (SimpleGraph.encodeFinGraph G).length := by
      simpa using hS₀ G
    have hG_le : G.1 ≤ (SimpleGraph.encodeFinGraph G).length := by
      rw [SimpleGraph.length_encodeFinGraph]; exact Nat.le_mul_self G.1
    have hS_le : S.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3) ≤
        (S.comp (Polynomial.X + Polynomial.X ^ 3)).eval (SimpleGraph.encodeFinGraph G).length := by
      rw [Polynomial.eval_comp]
      apply Polynomial.monotone_eval_nat S
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
      have hcube_le := Nat.pow_le_pow_left hG_le 3; omega
    simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
  let dec : SimpleGraph.FinGraph → Bool := fun G ↦
    let s := iterUnary (simStep S next) (simInit start) G (B G + 1)
    !(s.headD false) || s.tail.headD false
  have hdec : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool dec :=
    (hiter.comp computableInPolyTime_list_headD).not.or
      ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_headD)
  refine ⟨dec, hdec, fun G hPG ↦ ?_⟩
  rcases hspec G hPG with ⟨hcont, hstop, hlen, hfin, hcut⟩
  constructor
  · intro hdecTrue; by_contra hno
    have hlt4 : ∀ w ∈ sols G, bitCard G.1 w < 4 :=
      fun w hw ↦ Nat.lt_of_not_le fun h ↦ hno ⟨w, hw, h⟩
    rcases hcut hlt4 with ⟨hcard, hTle⟩
    have hlenM : ∀ j < T G, (outEnumState start next G (j + 1)).length ≤
        S.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3) := fun j hj ↦
      (hlen (j + 1) (by omega)).trans (Polynomial.monotone_eval_nat S (Nat.add_le_add_left hcard _))
    obtain ⟨d, hd⟩ : ∃ d, B G + 1 = T G + 1 + d := ⟨B G - T G, by omega⟩
    have hstate : iterUnary (simStep S next) (simInit start) G (B G + 1) =
        true :: foundBefore start next G (T G) :: outEnumState start next G (T G) := by
      rw [hd]; exact iterUnary_simStep_of_gt S start next G (T G) hcont hstop hlenM d
    dsimp only [dec] at hdecTrue; rw [hstate] at hdecTrue
    simp only [List.headD_cons, Bool.not_true, List.tail_cons, Bool.false_or, foundBefore,
      List.any_eq_true, decide_eq_true_eq, ← List.mem_toFinset, hfin] at hdecTrue
    exact hno hdecTrue
  · intro hexSol; classical
    let M := S.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3)
    by_cases hov : ∃ k, k < T G ∧ k ≤ B G ∧ M < (outEnumState start next G (k + 1)).length
    · set k₀ := Nat.find hov
      have hk₀ : k₀ < T G ∧ k₀ ≤ B G ∧ M < (outEnumState start next G (k₀ + 1)).length :=
        Nat.find_spec hov
      have hlen_lt : ∀ j < k₀, (outEnumState start next G (j + 1)).length ≤ M := fun j hj ↦
        by_contra fun hgt ↦ Nat.find_min hov hj ⟨by omega, by omega, Nat.lt_of_not_le hgt⟩
      have hk₀_state := iterUnary_simStep_of_le S start next G k₀
        (fun j hj ↦ hcont j (by omega)) hlen_lt k₀ le_rfl
      have hhalt : iterUnary (simStep S next) (simInit start) G (k₀ + 1) =
          true :: true :: outEnumState start next G k₀ := by
        rw [iterUnary_succ, hk₀_state]
        have hc : (next (G, outEnumState start next G k₀)).1 = true := hcont k₀ hk₀.1
        have hng : decide ((next (G, outEnumState start next G k₀)).2.2.2.length ≤
            S.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3)) = false :=
          decide_eq_false (by change ¬ (outEnumState start next G (k₀ + 1)).length ≤ M; omega)
        dsimp only [simStep, List.headD_cons, List.tail_cons]
        simp only [hc, hng, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨d, hd⟩ : ∃ d, B G + 1 = (k₀ + 1) + d := ⟨B G - k₀, by omega⟩
      have hstate := iterUnary_simStep_of_halt_true S next (simInit start) G (k₀ + 1)
        true (outEnumState start next G k₀) hhalt d
      rw [← hd] at hstate; dsimp only [dec]; rw [hstate]; simp
    · rcases le_or_gt (T G) (B G) with hle | hgt
      · have hlenM : ∀ j < T G, (outEnumState start next G (j + 1)).length ≤ M := fun j hj ↦
          by_contra fun hgt' ↦ hov ⟨j, hj, by omega, Nat.lt_of_not_le hgt'⟩
        obtain ⟨d, hd⟩ : ∃ d, B G + 1 = T G + 1 + d := ⟨B G - T G, by omega⟩
        have hstate : iterUnary (simStep S next) (simInit start) G (B G + 1) =
            true :: foundBefore start next G (T G) :: outEnumState start next G (T G) := by
          rw [hd]; exact iterUnary_simStep_of_gt S start next G (T G) hcont hstop hlenM d
        dsimp only [dec]; rw [hstate]
        simp only [List.headD_cons, Bool.not_true, List.tail_cons, Bool.false_or, foundBefore,
          List.any_eq_true, decide_eq_true_eq, ← List.mem_toFinset, hfin]
        exact hexSol
      · have hlenM : ∀ j < B G + 1, (outEnumState start next G (j + 1)).length ≤ M :=
          fun j hj ↦ by_contra fun hgt' ↦ hov ⟨j, by omega, by omega, Nat.lt_of_not_le hgt'⟩
        have hstate := iterUnary_simStep_of_le S start next G (B G + 1)
          (fun j hj ↦ hcont j (by omega)) hlenM (B G + 1) le_rfl
        dsimp only [dec]; rw [hstate]; simp

private lemma natCard_edgeSet_le_length_encodeFinGraph (G : SimpleGraph.FinGraph) :
    Nat.card G.2.edgeSet ≤ (SimpleGraph.encodeFinGraph G).length := by
  classical
  have hle1 : Nat.card G.2.edgeSet ≤ Nat.card (Sym2 (Fin G.1)) :=
    Nat.card_le_card_of_injective (fun e : G.2.edgeSet ↦ (e : Sym2 (Fin G.1))) Subtype.coe_injective
  have hle2 : Nat.card (Sym2 (Fin G.1)) ≤ Nat.card (Fin G.1 × Fin G.1) :=
    Nat.card_le_card_of_surjective (fun p : Fin G.1 × Fin G.1 ↦ s(p.1, p.2))
      (fun s ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) s)
  have hprod : Nat.card (Fin G.1 × Fin G.1) = G.1 * G.1 := by simp
  rw [SimpleGraph.length_encodeFinGraph]; exact (hle1.trans hle2).trans hprod.le

/-- Polynomial-time $(n + m + n^3 + 1)^c$ cutoff simulation theorem: if
`sols : SimpleGraph.FinGraph → Finset (List Bool)` is enumerable in $(n + m + d)^c$
output-polynomial time (`OutputPolyNMDEnumerable sols`) and every connected graph `G` with no
solution of `bitCard G.1 w ≥ 4` has at most `G.1 ^ 3` solutions, then there exists a
polynomial-time computable Boolean decider `dec : SimpleGraph.FinGraph → Bool` such that on every
connected graph `G`, `dec G = true ↔ ∃ w ∈ sols G, 4 ≤ bitCard G.1 w`. -/
theorem exists_polyTime_decider_of_outputPolyNMDEnumerable
    {sols : SimpleGraph.FinGraph → Finset (List Bool)}
    (henum : OutputPolyNMDEnumerable sols)
    (hcube : ∀ G : SimpleGraph.FinGraph, G.2.Connected →
      (∀ w ∈ sols G, bitCard G.1 w < 4) → (sols G).card ≤ G.1 ^ 3) :
    ∃ dec : SimpleGraph.FinGraph → Bool,
      ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool dec ∧
        ∀ G : SimpleGraph.FinGraph, G.2.Connected →
          (dec G = true ↔ ∃ w ∈ sols G, 4 ≤ bitCard G.1 w) := by
  rcases outputPolyNMDEnumerable_iff.mp henum with ⟨start, next, S, T, c, hstart, hnext, hspec⟩
  let B : SimpleGraph.FinGraph → ℕ :=
    fun G ↦ (G.1 + (SimpleGraph.encodeFinGraph G).length + G.1 ^ 3 + 1) ^ c
  have hn := computableInPolyTime_finGraphNumVertices
  have hlen := computableInPolyTime_length SimpleGraph.encodeFinGraph
  have hB : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit B :=
    ppow (padd (padd (padd hn hlen) (ppow hn 3)) (pconst 1)) c
  refine exists_polyTime_decider_of_cutoff S T hstart hnext hB fun G hconn ↦ ?_
  rcases hspec G hconn with ⟨hcont, hstop, hstlen, hfin, hTle⟩
  refine ⟨hcont, hstop, hstlen, hfin, fun hlt4 ↦ ?_⟩
  have hcard : (sols G).card ≤ G.1 ^ 3 := hcube G hconn hlt4
  have hedge := natCard_edgeSet_le_length_encodeFinGraph G
  have hpow : (G.1 + Nat.card G.2.edgeSet + (sols G).card) ^ c ≤ B G :=
    Nat.pow_le_pow_left (show G.1 + Nat.card G.2.edgeSet + (sols G).card ≤
      G.1 + (SimpleGraph.encodeFinGraph G).length + G.1 ^ 3 + 1 by omega) c
  exact ⟨hcard, hTle.trans hpow⟩

/-- General `OutputPolyEnumerable` polynomial-time cutoff simulation theorem: if
`OutputPolyEnumerable SimpleGraph.encodeFinGraph sols` holds and every connected graph `G` with no
solution of `bitCard G.1 w ≥ 4` has at most `G.1 ^ 3` solutions, then there exists a
polynomial-time computable Boolean decider `dec : SimpleGraph.FinGraph → Bool` deciding on every
connected graph `G` whether `∃ w ∈ sols G, 4 ≤ bitCard G.1 w`. -/
theorem exists_polyTime_decider_of_outputPolyEnumerable
    {sols : SimpleGraph.FinGraph → Finset (List Bool)}
    (henum : OutputPolyEnumerable SimpleGraph.encodeFinGraph sols)
    (hcube : ∀ G : SimpleGraph.FinGraph, G.2.Connected →
      (∀ w ∈ sols G, bitCard G.1 w < 4) → (sols G).card ≤ G.1 ^ 3) :
    ∃ dec : SimpleGraph.FinGraph → Bool,
      ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool dec ∧
        ∀ G : SimpleGraph.FinGraph, G.2.Connected →
          (dec G = true ↔ ∃ w ∈ sols G, 4 ≤ bitCard G.1 w) := by
  rcases outputPolyEnumerable_iff.mp henum with ⟨start, next, S, P, T, hstart, hnext, hspec⟩
  let B : SimpleGraph.FinGraph → ℕ :=
    fun G ↦ P.eval ((SimpleGraph.encodeFinGraph G).length + G.1 ^ 3)
  have hn := computableInPolyTime_finGraphNumVertices
  have hlen := computableInPolyTime_length SimpleGraph.encodeFinGraph
  have hPeval : ComputableInPolyTime unaryUnit unaryUnit (fun m ↦ P.eval m) :=
    (computableInPolyTime_evalPoly_unary unaryUnit P).of_eq fun m ↦ by simp
  have hB : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit B :=
    (padd hlen (ppow hn 3)).comp hPeval
  refine exists_polyTime_decider_of_cutoff S T hstart hnext hB fun G hconn ↦ ?_
  rcases hspec G with ⟨hcont, hstop, hstlen, hfin, hTle⟩
  refine ⟨hcont, hstop, hstlen, hfin, fun hlt4 ↦ ?_⟩
  have hcard : (sols G).card ≤ G.1 ^ 3 := hcube G hconn hlt4
  have hmono : P.eval ((SimpleGraph.encodeFinGraph G).length + (sols G).card) ≤ B G :=
    P.monotone_eval_nat (Nat.add_le_add_left hcard _)
  exact ⟨hcard, hTle.trans hmono⟩

/-! ### 6. Unrestricted `Turing.FinTM2` Output-Polynomial Enumeration and Cutoff Theorems -/

/-- Unrestricted multi-stack Turing machine (`Turing.FinTM2`) $(n + m + d)^c$ output-polynomial
time enumerability on connected finite graphs `G : SimpleGraph.FinGraph`, where `n = G.1`,
`m = Nat.card G.2.edgeSet`, and `d = (sols G).card`. -/
def OutputPolyNMDTimeEnumerable (sols : SimpleGraph.FinGraph → Finset (List Bool)) : Prop :=
  ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool) (c : ℕ),
    ∀ G : SimpleGraph.FinGraph, G.2.Connected →
      ∃ L : List (List Bool), L.toFinset = sols G ∧
        Nonempty (Turing.TM2OutputsInTime tm ((SimpleGraph.encodeFinGraph G).map eIn.symm)
          (some ((encodeBitChunks L).map eOut.symm))
          ((G.1 + Nat.card G.2.edgeSet + (sols G).card) ^ c))

/-- Definitional expansion of `OutputPolyNMDTimeEnumerable`. -/
lemma outputPolyNMDTimeEnumerable_def (sols : SimpleGraph.FinGraph → Finset (List Bool)) :
    OutputPolyNMDTimeEnumerable sols =
      (∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool) (c : ℕ),
        ∀ G : SimpleGraph.FinGraph, G.2.Connected →
          ∃ L : List (List Bool), L.toFinset = sols G ∧
            Nonempty (Turing.TM2OutputsInTime tm ((SimpleGraph.encodeFinGraph G).map eIn.symm)
              (some ((encodeBitChunks L).map eOut.symm))
              ((G.1 + Nat.card G.2.edgeSet + (sols G).card) ^ c))) := rfl

/-- Equivalence characterization of `OutputPolyNMDTimeEnumerable`. -/
@[simp, grind =]
lemma outputPolyNMDTimeEnumerable_iff {sols : SimpleGraph.FinGraph → Finset (List Bool)} :
    OutputPolyNMDTimeEnumerable sols ↔
      ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool) (c : ℕ),
        ∀ G : SimpleGraph.FinGraph, G.2.Connected →
          ∃ L : List (List Bool), L.toFinset = sols G ∧
            Nonempty (Turing.TM2OutputsInTime tm ((SimpleGraph.encodeFinGraph G).map eIn.symm)
              (some ((encodeBitChunks L).map eOut.symm))
              ((G.1 + Nat.card G.2.edgeSet + (sols G).card) ^ c)) := Iff.rfl

private theorem computableInPolyTime_bitCard_ge_four :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)) encodeBool
      (fun p : SimpleGraph.FinGraph × List Bool ↦ decide (4 ≤ bitCard p.1.1 p.2)) :=
  ple (pconst 4)
    (((pfst.comp computableInPolyTime_finGraphNumVertices).prodMk psnd).comp
      computableInPolyTime_bitCard)

/-- Cutoff decision theorem for unrestricted `Turing.FinTM2` $(n + m + d)^c$ graph output-polynomial
enumerators: if `sols` satisfies `OutputPolyNMDTimeEnumerable` and every connected graph `G`
without a solution of `bitCard G.1 w ≥ 4` has at most `G.1 ^ 3` solutions, then deciding
`∃ w ∈ sols G, 4 ≤ bitCard G.1 w` on connected graphs is computable in polynomial time. -/
theorem exists_polyTime_decider_of_outputPolyNMDTimeEnumerable
    {sols : SimpleGraph.FinGraph → Finset (List Bool)}
    (henum : OutputPolyNMDTimeEnumerable sols)
    (hcube : ∀ G : SimpleGraph.FinGraph, G.2.Connected →
      (∀ w ∈ sols G, bitCard G.1 w < 4) → (sols G).card ≤ G.1 ^ 3) :
    ∃ dec : SimpleGraph.FinGraph → Bool,
      ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool dec ∧
        ∀ G : SimpleGraph.FinGraph, G.2.Connected →
          (dec G = true ↔ ∃ w ∈ sols G, 4 ≤ bitCard G.1 w) := by
  rcases outputPolyNMDTimeEnumerable_iff.mp henum with ⟨tm, eIn, eOut, c, hspec⟩
  let B : SimpleGraph.FinGraph → ℕ :=
    fun G ↦ (G.1 + (SimpleGraph.encodeFinGraph G).length + G.1 ^ 3 + 1) ^ c
  have hn := computableInPolyTime_finGraphNumVertices
  have hB : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit B :=
    ppow (padd (padd (padd hn (computableInPolyTime_length SimpleGraph.encodeFinGraph))
      (ppow hn 3)) (pconst 1)) c
  simpa using
    exists_polyTime_decider_of_finTM2_cutoff tm eIn eOut computableInPolyTime_bitCard_ge_four hB
      (dom := {G | G.2.Connected}) (sols := sols) fun G hconn ↦ by
        rcases hspec G hconn with ⟨L, hL, hout⟩
        refine ⟨L, (G.1 + Nat.card G.2.edgeSet + (sols G).card) ^ c, hL, hout, fun hall ↦ ?_⟩
        have hcard : (sols G).card ≤ G.1 ^ 3 :=
          hcube G hconn fun w hw ↦ by simpa using hall w hw
        have hedge := natCard_edgeSet_le_length_encodeFinGraph G
        exact Nat.pow_le_pow_left (by omega) c

/-- Cutoff decision theorem for `Computability.OutputPolyTimeEnumerableOn` over connected finite
graphs: if `OutputPolyTimeEnumerableOn SimpleGraph.encodeFinGraph {G | G.2.Connected} sols` holds
and every connected graph `G` without a solution of `bitCard G.1 w ≥ 4` has at most `G.1 ^ 3`
solutions, then deciding `∃ w ∈ sols G, 4 ≤ bitCard G.1 w` on connected graphs is computable in
polynomial time. -/
theorem exists_polyTime_decider_of_outputPolyTimeEnumerableOn_connected
    {sols : SimpleGraph.FinGraph → Finset (List Bool)}
    (henum : OutputPolyTimeEnumerableOn SimpleGraph.encodeFinGraph {G | G.2.Connected} sols)
    (hcube : ∀ G : SimpleGraph.FinGraph, G.2.Connected →
      (∀ w ∈ sols G, bitCard G.1 w < 4) → (sols G).card ≤ G.1 ^ 3) :
    ∃ dec : SimpleGraph.FinGraph → Bool,
      ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool dec ∧
        ∀ G : SimpleGraph.FinGraph, G.2.Connected →
          (dec G = true ↔ ∃ w ∈ sols G, 4 ≤ bitCard G.1 w) := by
  have hD : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1 ^ 3) :=
    ppow computableInPolyTime_finGraphNumVertices 3
  simpa using
    exists_polyTime_decider_of_outputPolyTimeEnumerableOn henum computableInPolyTime_bitCard_ge_four
      hD fun G hconn hall ↦ hcube G hconn fun w hw ↦ by simpa using hall w hw

end Papers.arxiv_2308_15444
