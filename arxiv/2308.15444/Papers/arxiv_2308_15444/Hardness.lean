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

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.MaxKCover.Basic
public import Papers.arxiv_2308_15444.OutputPoly
public import Papers.arxiv_2308_15444.Preliminaries
public import Papers.arxiv_2308_15444.ReductionGraph
public import Papers.arxiv_2308_15444.ReductionFinGraph

/-!
# $\mathrm{NP}$-Completeness and Enumeration Hardness of Inclusion-wise Minimal Separators

This module formalizes the complexity-theoretic main results of Section 3 of Brosse, Defrain,
Kurita, Limouzy, Uno, and Wasa, *On the hardness of inclusion-wise minimal separators enumeration*
(`arXiv:2308.15444v1`), under standard Lean axioms:

1. **Decision language, connectedness alignment, and $\mathrm{NP}$ membership**: the decision
   language `hasInclMinSepAtLeastFourLanguage` on `SimpleGraph.FinGraph`, proof that every graph
   in `hasInclMinSepAtLeastFourLanguage` is connected
   (`connected_of_mem_hasInclMinSepAtLeastFourLanguage`), equivalence with the polynomial-time
   single-vertex-removal verifiers `finGraphIsInclMinSepBool` and
   `finGraphIsInclMinSepGeFourBool`, `hasInclMinSepAtLeastFourLanguage_inNP`, and the reduction
   correctness lemmas `reductionFinGraph_mem_hasInclMinSepAtLeastFourLanguage_iff` and
   `threeSATToInclMinSepFinGraph_mem_iff`.
2. **$\mathrm{NP}$-completeness (Corollary 3.3)**:
   `polyTimeManyOneReducible_threeSAT_hasInclMinSepAtLeastFour`,
   `hasInclMinSepAtLeastFourLanguage_isNPHard`, `hasInclMinSepAtLeastFourLanguage_isNPComplete`,
   the canonical collapse equivalence `inP_hasInclMinSepAtLeastFourLanguage_iff_pEqNP`, and
   non-vacuity witnesses (`satWitness_mem_hasInclMinSepAtLeastFourLanguage`,
   `unsatWitness_not_mem_hasInclMinSepAtLeastFourLanguage`).
3. **Enumeration hardness (Theorem 3.4)**: the canonical bitstring solution family
   `inclMinSepBitstrings`, its cubic upper bound
   `card_inclMinSepBitstrings_le_cube_of_forall_lt_four` on connected graphs without solutions of
   size $\ge 4$, the input+output versus input+cardinality equivalence
   `outputPolyTimeEnumerableOn_inclMinSepBitstrings_of_outputSize`, and impossibility of
   output-polynomial time (unrestricted `Turing.FinTM2`, output-polynomial-state stateful, and
   polynomial-delay) enumeration unless `Computability.PEqNP`.

## Main declarations

All declarations below belong to `namespace Papers.arxiv_2308_15444`:

- **Decision language & $\mathrm{NP}$ membership**:
  - `hasInclMinSepAtLeastFourLanguage`, `connected_of_mem_hasInclMinSepAtLeastFourLanguage`,
    `hasInclMinSepAtLeastFourLanguage_eq_connected`
  - `finsetBitList`, `finGraphIsInclMinSepBool_eq_true_iff_isInclMinimalSeparator`,
    `finGraphIsInclMinSepGeFourBool_eq_true_iff_isInclMinimalSeparator`,
    `mem_hasInclMinSepAtLeastFourLanguage_iff_exists_bool_list`,
    `hasInclMinSepAtLeastFourLanguage_inNP`, `threeSATToInclMinSepFinGraph_mem_iff`
- **$\mathrm{NP}$-completeness**:
  - `polyTimeManyOneReducible_threeSAT_hasInclMinSepAtLeastFour`,
    `hasInclMinSepAtLeastFourLanguage_isNPHard`, `hasInclMinSepAtLeastFourLanguage_isNPComplete`,
    `inP_hasInclMinSepAtLeastFourLanguage_iff_pEqNP`,
    `inP_hasInclMinSepAtLeastFourLanguage_iff_eq`,
    `exists_mem_and_not_mem_hasInclMinSepAtLeastFourLanguage`
- **Enumeration hardness**:
  - `inclMinSepBitstrings`, `card_inclMinSepBitstrings_le_cube_of_forall_lt_four`,
    `outputPolyTimeEnumerableOn_inclMinSepBitstrings_of_outputSize`
  - `no_output_poly_nmd_time_enum_inclMinimalSeparators_unless_p_eq_np`,
    `no_output_poly_time_enum_connected_inclMinimalSeparators_unless_p_eq_np`,
    `no_output_poly_time_enum_inclMinimalSeparators_unless_p_eq_np`,
    `no_output_size_poly_time_enum_connected_inclMinimalSeparators_unless_p_eq_np`,
    `no_output_size_poly_time_enum_inclMinimalSeparators_unless_p_eq_np`
  - `no_output_poly_nmd_enum_inclMinimalSeparators_unless_p_eq_np`,
    `no_output_poly_enum_inclMinimalSeparators_unless_p_eq_np`,
    `no_poly_delay_enum_inclMinimalSeparators_unless_p_eq_np`

## Source correspondence

- Section 2 (`content.tex`, lines 37, 67–73): equivalence of input+output and input+cardinality
  polynomial enumeration (`outputPolyTimeEnumerableOn_inclMinSepBitstrings_of_outputSize`) and
  correctness of single-vertex-removal recognition (`finGraphIsInclMinSepBool`).
- Section 3 (`content.tex`, lines 229–234): Corollary 3.3, $\mathrm{NP}$-completeness of deciding
  whether a graph has an inclusion-wise minimal separator of size at least $4$
  (`hasInclMinSepAtLeastFourLanguage_isNPComplete`,
  `inP_hasInclMinSepAtLeastFourLanguage_iff_pEqNP`).
- Section 3 (`content.tex`, lines 239–257): Theorem 3.4, non-existence of an output-polynomial
  time (or polynomial-delay) algorithm for **Inclusion-wise Minimal Separators Enumeration** unless
  $\mathrm{P} = \mathrm{NP}$.

## Formalization Notes

None.
-/

public section

namespace Computability

/-- $\mathrm{P} = \mathrm{NP}$ (via 3-SAT). -/
abbrev PEqNP : Prop :=
  {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
    {S : Set ThreeSATInstance | InNP encodeThreeSAT S}

end Computability

namespace Papers.arxiv_2308_15444

open SimpleGraph Computability

private theorem pEqNP_iff_inP_threeSATLanguage :
    Computability.PEqNP ↔ InP encodeThreeSAT threeSATLanguage :=
  inP_threeSATLanguage_iff_eq.symm

private theorem pEqNP_iff_inP_of_inNP_of_threeSAT_reducible
    {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} {L : Set β}
    (hNP : InNP eb L)
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage L) :
    Computability.PEqNP ↔ InP eb L := by
  rw [pEqNP_iff_inP_threeSATLanguage]
  exact ⟨fun hP ↦ InP.of_manyOneReducible (polyTimeManyOneReducible_of_inNP_threeSAT hNP) hP,
    fun hP ↦ InP.of_manyOneReducible hred hP⟩

/-! ### 1. Decision Language, Connectedness Alignment, and $\mathrm{NP}$ Membership -/

section DecisionLanguageAndNP

/-- The canonical decision language of finite graphs `G : SimpleGraph.FinGraph` that possess an
inclusion-wise minimal separator of size at least `4`. -/
def hasInclMinSepAtLeastFourLanguage : Set SimpleGraph.FinGraph :=
  {G | ∃ S : Set (Fin G.1), IsInclMinimalSeparator G.2 S ∧ 4 ≤ S.ncard}

/-- Definitional expansion of `hasInclMinSepAtLeastFourLanguage`. -/
lemma hasInclMinSepAtLeastFourLanguage_def :
    hasInclMinSepAtLeastFourLanguage =
      {G : SimpleGraph.FinGraph |
        ∃ S : Set (Fin G.1), IsInclMinimalSeparator G.2 S ∧ 4 ≤ S.ncard} := by rfl

/-- Membership characterization for `hasInclMinSepAtLeastFourLanguage`. -/
@[simp, grind =]
theorem mem_hasInclMinSepAtLeastFourLanguage_iff {G : SimpleGraph.FinGraph} :
    G ∈ hasInclMinSepAtLeastFourLanguage ↔
      ∃ S : Set (Fin G.1), IsInclMinimalSeparator G.2 S ∧ 4 ≤ S.ncard := Iff.rfl

/-- Every finite graph having an inclusion-wise minimal separator of size at least `4` is
connected: such a separator `S` is nonempty, so `∅` is a proper subset of `S` and hence not a
separator, forcing `G.2.Preconnected` and `G.1 > 0`. -/
theorem connected_of_mem_hasInclMinSepAtLeastFourLanguage {G : SimpleGraph.FinGraph}
    (h : G ∈ hasInclMinSepAtLeastFourLanguage) : G.2.Connected := by
  obtain ⟨S, hS, hcard⟩ := mem_hasInclMinSepAtLeastFourLanguage_iff.mp h
  have hne : S.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    simp [h0] at hcard
  have hssub : (∅ : Set (Fin G.1)) ⊂ S :=
    ⟨Set.empty_subset S, fun hsub ↦ by
      obtain ⟨x, hx⟩ := hne
      exact Set.notMem_empty x (hsub hx)⟩
  have hnotsep : ¬ IsSeparator G.2 ∅ := hS.not_isSeparator_of_ssubset hssub
  obtain ⟨v₀, _⟩ := hne
  refine G.2.connected_iff.mpr ⟨fun u v ↦ ?_, ⟨v₀⟩⟩
  by_contra hnr
  exact hnotsep (isSeparator_iff.mpr
    ⟨u, v, Set.notMem_empty u, Set.notMem_empty v, fun p ↦ (hnr ⟨p⟩).elim⟩)

/-- Membership in `hasInclMinSepAtLeastFourLanguage` coincides with requiring connectedness
explicitly. -/
theorem hasInclMinSepAtLeastFourLanguage_eq_connected :
    hasInclMinSepAtLeastFourLanguage =
      {G : SimpleGraph.FinGraph |
        G.2.Connected ∧ ∃ S : Set (Fin G.1), IsInclMinimalSeparator G.2 S ∧ 4 ≤ S.ncard} := by
  ext G
  exact ⟨fun h ↦ ⟨connected_of_mem_hasInclMinSepAtLeastFourLanguage h,
      mem_hasInclMinSepAtLeastFourLanguage_iff.mp h⟩,
    fun h ↦ mem_hasInclMinSepAtLeastFourLanguage_iff.mpr h.2⟩

/-- Encodes a finite vertex subset `S : Finset (Fin n)` as a `List Bool` of length `n`. -/
def finsetBitList {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun u ↦ decide (u ∈ S)

/-- Definitional expansion of `finsetBitList`. -/
lemma finsetBitList_def {n : ℕ} (S : Finset (Fin n)) :
    finsetBitList S = (List.finRange n).map fun u ↦ decide (u ∈ S) := by rfl

/-- The length of `finsetBitList S` is `n`. -/
@[simp]
lemma length_finsetBitList {n : ℕ} (S : Finset (Fin n)) :
    (finsetBitList S).length = n := by
  simp [finsetBitList]

/-- Reading bit `u.1` of `finsetBitList S` recovers `decide (u ∈ S)`. -/
lemma getD_finsetBitList {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    (finsetBitList S).getD u.1 false = decide (u ∈ S) := by
  simp [finsetBitList, List.getD_eq_getElem?_getD, u.2]

/-- Decoding `finsetBitList S` via `bitSet` recovers `(S : Set (Fin n))`. -/
@[simp, grind =]
theorem bitSet_finsetBitList {n : ℕ} (S : Finset (Fin n)) :
    bitSet n (finsetBitList S) = (S : Set (Fin n)) := by
  ext u
  rw [mem_bitSet_iff, getD_finsetBitList, decide_eq_true_eq, Finset.mem_coe]

/-- Decoding `finsetBitList S` via `bitFinset` recovers `S`. -/
@[simp, grind =]
theorem bitFinset_finsetBitList {n : ℕ} (S : Finset (Fin n)) :
    bitFinset n (finsetBitList S) = S := by
  rw [← Finset.coe_inj, coe_bitFinset, bitSet_finsetBitList]

/-- `finsetBitList` is injective on `Finset (Fin n)`. -/
theorem finsetBitList_injective (n : ℕ) : Function.Injective (@finsetBitList n) := fun _ _ h ↦ by
  simpa using congrArg (bitFinset n) h

/-- `finsetBitList` is left-inverse to `bitFinset n` on bitstrings of length `n`. -/
theorem finsetBitList_bitFinset {n : ℕ} {w : List Bool} (hw : w.length = n) :
    finsetBitList (bitFinset n w) = w :=
  eq_of_bitFinset_eq (length_finsetBitList _) hw (bitFinset_finsetBitList _)

/-- Equivalence between the polynomial-time Boolean verifier `finGraphIsInclMinSepBool G w`
and `IsInclMinimalSeparator G.2 (bitSet G.1 w)` for `n`-bit strings. -/
theorem finGraphIsInclMinSepBool_eq_true_iff_isInclMinimalSeparator
    (G : SimpleGraph.FinGraph) (w : List Bool) :
    finGraphIsInclMinSepBool G w = true ↔
      w.length = G.1 ∧ IsInclMinimalSeparator G.2 (bitSet G.1 w) := by
  rw [finGraphIsInclMinSepBool_eq_true_iff, isInclMinimalSeparator_iff_forall_sdiff_singleton]
  simp only [isSeparator_iff]

/-- Equivalence between the polynomial-time Boolean verifier `finGraphIsInclMinSepGeFourBool G w`
and `IsInclMinimalSeparator G.2 (bitSet G.1 w)` of cardinality at least `4`. -/
theorem finGraphIsInclMinSepGeFourBool_eq_true_iff_isInclMinimalSeparator
    (G : SimpleGraph.FinGraph) (w : List Bool) :
    finGraphIsInclMinSepGeFourBool G w = true ↔
      w.length = G.1 ∧ IsInclMinimalSeparator G.2 (bitSet G.1 w) ∧ 4 ≤ (bitSet G.1 w).ncard := by
  rw [finGraphIsInclMinSepGeFourBool_eq_true_iff,
    isInclMinimalSeparator_iff_forall_sdiff_singleton]
  simp only [isSeparator_iff]
  tauto

/-- A finite graph `G` belongs to `hasInclMinSepAtLeastFourLanguage` if and only if there exists a
certificate bitstring `w : List Bool` accepted by `finGraphIsInclMinSepGeFourBool G`. -/
theorem mem_hasInclMinSepAtLeastFourLanguage_iff_exists_bool_list (G : SimpleGraph.FinGraph) :
    G ∈ hasInclMinSepAtLeastFourLanguage ↔
      ∃ w : List Bool, finGraphIsInclMinSepGeFourBool G w = true := by
  simp only [mem_hasInclMinSepAtLeastFourLanguage_iff,
    finGraphIsInclMinSepGeFourBool_eq_true_iff_isInclMinimalSeparator]
  refine ⟨fun ⟨S, hS, hcard⟩ ↦ ?_, fun ⟨w, _, hS, hcard⟩ ↦ ⟨bitSet G.1 w, hS, hcard⟩⟩
  let F : Finset (Fin G.1) := (Set.toFinite S).toFinset
  have hF : (F : Set (Fin G.1)) = S := Set.Finite.coe_toFinset _
  refine ⟨finsetBitList F, length_finsetBitList F, ?_, ?_⟩
  · rwa [bitSet_finsetBitList, hF]
  · rwa [bitSet_finsetBitList, hF]

/-- Deciding whether a finite graph has an inclusion-wise minimal separator of size at least `4`
belongs to `Computability.InNP`. -/
theorem hasInclMinSepAtLeastFourLanguage_inNP :
    InNP SimpleGraph.encodeFinGraph hasInclMinSepAtLeastFourLanguage := by
  have heq :
      hasInclMinSepAtLeastFourLanguage =
        {G : SimpleGraph.FinGraph |
          ∃ w : List Bool, finGraphIsInclMinSepGeFourBool G w = true} :=
    Set.ext mem_hasInclMinSepAtLeastFourLanguage_iff_exists_bool_list
  rw [heq]
  exact inNP_exists_finGraphIsInclMinSepGeFourBool'

/-- For any 3-SAT instance `Φ` with at least two clauses (`2 ≤ Φ.clauses.length`),
`reductionFinGraph Φ ∈ hasInclMinSepAtLeastFourLanguage` if and only if `Φ` is satisfiable. -/
theorem reductionFinGraph_mem_hasInclMinSepAtLeastFourLanguage_iff {Φ : ThreeSATInstance}
    (hm : 2 ≤ Φ.clauses.length) :
    reductionFinGraph Φ ∈ hasInclMinSepAtLeastFourLanguage ↔ Φ.IsSatisfiable :=
  mem_hasInclMinSepAtLeastFourLanguage_iff.trans
    (reductionFinGraph_exists_isInclMinimalSeparator_iff hm)

/-- Exact soundness and completeness of `threeSATToInclMinSepFinGraph`:
`threeSATToInclMinSepFinGraph Φ ∈ hasInclMinSepAtLeastFourLanguage` if and only if
`Φ ∈ threeSATLanguage`. -/
theorem threeSATToInclMinSepFinGraph_mem_iff (Φ : ThreeSATInstance) :
    threeSATToInclMinSepFinGraph Φ ∈ hasInclMinSepAtLeastFourLanguage ↔
      Φ ∈ threeSATLanguage :=
  mem_hasInclMinSepAtLeastFourLanguage_iff.trans
    ((threeSATToInclMinSepFinGraph_exists_isInclMinimalSeparator_iff Φ).trans
      mem_threeSATLanguage_iff.symm)

end DecisionLanguageAndNP

/-! ### 2. $\mathrm{NP}$-Completeness of Inclusion-wise Minimal Separator of Size at Least 4 -/

section NPCompleteness

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`hasInclMinSepAtLeastFourLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_hasInclMinSepAtLeastFour :
    PolyTimeManyOneReducible encodeThreeSAT SimpleGraph.encodeFinGraph
      threeSATLanguage hasInclMinSepAtLeastFourLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToInclMinSepFinGraph, computableInPolyTime_threeSATToInclMinSepFinGraph,
      fun Φ ↦ (threeSATToInclMinSepFinGraph_mem_iff Φ).symm⟩

/-- Deciding whether a finite graph has an inclusion-wise minimal separator of size at least `4`
is unconditionally $\mathrm{NP}$-hard. -/
theorem hasInclMinSepAtLeastFourLanguage_isNPHard :
    IsNPHard SimpleGraph.encodeFinGraph hasInclMinSepAtLeastFourLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_hasInclMinSepAtLeastFour

/-- Deciding whether a finite graph has an inclusion-wise minimal separator of size at least `4`
is unconditionally $\mathrm{NP}$-complete. -/
theorem hasInclMinSepAtLeastFourLanguage_isNPComplete :
    IsNPComplete SimpleGraph.encodeFinGraph hasInclMinSepAtLeastFourLanguage :=
  IsNPComplete.of_threeSAT_reducible hasInclMinSepAtLeastFourLanguage_inNP
    polyTimeManyOneReducible_threeSAT_hasInclMinSepAtLeastFour

/-- Canonical $\mathrm{P} = \mathrm{NP}$ collapse criterion for `hasInclMinSepAtLeastFourLanguage`:
the decision problem belongs to `InP SimpleGraph.encodeFinGraph` if and only if
`Computability.PEqNP` holds. -/
theorem inP_hasInclMinSepAtLeastFourLanguage_iff_pEqNP :
    InP SimpleGraph.encodeFinGraph hasInclMinSepAtLeastFourLanguage ↔ Computability.PEqNP :=
  (pEqNP_iff_inP_of_inNP_of_threeSAT_reducible hasInclMinSepAtLeastFourLanguage_inNP
    polyTimeManyOneReducible_threeSAT_hasInclMinSepAtLeastFour).symm

/-- Encoded $\mathrm{P} = \mathrm{NP}$ collapse criterion for `hasInclMinSepAtLeastFourLanguage`:
`hasInclMinSepAtLeastFourLanguage` belongs to `InP SimpleGraph.encodeFinGraph` if and only if
`InP SimpleGraph.encodeFinGraph` and `InNP SimpleGraph.encodeFinGraph` coincide on all decision
languages over `SimpleGraph.FinGraph`. -/
theorem inP_hasInclMinSepAtLeastFourLanguage_iff_eq :
    InP SimpleGraph.encodeFinGraph hasInclMinSepAtLeastFourLanguage ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  hasInclMinSepAtLeastFourLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance witness in `hasInclMinSepAtLeastFourLanguage`. -/
theorem satWitness_mem_hasInclMinSepAtLeastFourLanguage :
    threeSATToInclMinSepFinGraph satWitnessThreeSAT ∈ hasInclMinSepAtLeastFourLanguage :=
  (threeSATToInclMinSepFinGraph_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete no-instance witness outside `hasInclMinSepAtLeastFourLanguage`. -/
theorem unsatWitness_not_mem_hasInclMinSepAtLeastFourLanguage :
    threeSATToInclMinSepFinGraph unsatWitnessThreeSAT ∉ hasInclMinSepAtLeastFourLanguage :=
  fun h ↦ unsatWitnessThreeSAT_not_mem
    ((threeSATToInclMinSepFinGraph_mem_iff unsatWitnessThreeSAT).mp h)

/-- Non-vacuity: `hasInclMinSepAtLeastFourLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_hasInclMinSepAtLeastFourLanguage :
    ∃ G₁ G₂ : SimpleGraph.FinGraph,
      G₁ ∈ hasInclMinSepAtLeastFourLanguage ∧ G₂ ∉ hasInclMinSepAtLeastFourLanguage :=
  ⟨threeSATToInclMinSepFinGraph satWitnessThreeSAT,
    threeSATToInclMinSepFinGraph unsatWitnessThreeSAT,
    satWitness_mem_hasInclMinSepAtLeastFourLanguage,
    unsatWitness_not_mem_hasInclMinSepAtLeastFourLanguage⟩

end NPCompleteness

/-! ### 3. Hardness of Output-Polynomial Time Enumeration of Inclusion-wise Minimal Separators -/

section EnumerationHardness

/-- The canonical bitstring solution family for **Inclusion-wise Minimal Separators Enumeration**,
mapping each `G : SimpleGraph.FinGraph` to the finite set of `G.1`-bit characteristic strings of
all inclusion-wise minimal separators of `G.2`. -/
noncomputable def inclMinSepBitstrings (G : SimpleGraph.FinGraph) : Finset (List Bool) :=
  (inclMinimalSeparatorsFinset G.2).map ⟨finsetBitList, finsetBitList_injective G.1⟩

/-- Definitional expansion of `inclMinSepBitstrings`. -/
lemma inclMinSepBitstrings_def (G : SimpleGraph.FinGraph) :
    inclMinSepBitstrings G =
      (inclMinimalSeparatorsFinset G.2).map ⟨finsetBitList, finsetBitList_injective G.1⟩ := by
  rfl

/-- A bitstring `w : List Bool` belongs to `inclMinSepBitstrings G` if and only if `w` has length
`G.1` and `bitSet G.1 w` is an inclusion-wise minimal separator of `G.2`. -/
@[simp, grind =]
theorem mem_inclMinSepBitstrings_iff {G : SimpleGraph.FinGraph} {w : List Bool} :
    w ∈ inclMinSepBitstrings G ↔ w.length = G.1 ∧ IsInclMinimalSeparator G.2 (bitSet G.1 w) := by
  simp only [inclMinSepBitstrings, Finset.mem_map, Function.Embedding.coeFn_mk,
    mem_inclMinimalSeparatorsFinset_iff]
  refine ⟨?_, fun ⟨hlen, hsep⟩ ↦ ⟨bitFinset G.1 w, ?_, finsetBitList_bitFinset hlen⟩⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨length_finsetBitList S, by rwa [bitSet_finsetBitList]⟩
  · rwa [coe_bitFinset]

/-- The cardinality of `inclMinSepBitstrings G` equals the number of inclusion-wise minimal
separators of `G.2`. -/
@[simp]
theorem card_inclMinSepBitstrings (G : SimpleGraph.FinGraph) :
    (inclMinSepBitstrings G).card = (inclMinimalSeparatorsFinset G.2).card :=
  Finset.card_map _

/-- A finite graph `G` belongs to `hasInclMinSepAtLeastFourLanguage` if and only if
`inclMinSepBitstrings G` contains a bitstring `w` with `4 ≤ bitCard G.1 w`. -/
theorem mem_hasInclMinSepAtLeastFourLanguage_iff_exists_inclMinSepBitstrings
    (G : SimpleGraph.FinGraph) :
    G ∈ hasInclMinSepAtLeastFourLanguage ↔
      ∃ w ∈ inclMinSepBitstrings G, 4 ≤ bitCard G.1 w := by
  simp only [mem_hasInclMinSepAtLeastFourLanguage_iff, mem_inclMinSepBitstrings_iff,
    ← ncard_bitSet_eq_bitCard]
  refine ⟨fun ⟨S, hS, hcard⟩ ↦ ?_, fun ⟨w, ⟨_, hS⟩, hcard⟩ ↦ ⟨bitSet G.1 w, hS, hcard⟩⟩
  let F : Finset (Fin G.1) := (Set.toFinite S).toFinset
  have hF : (F : Set (Fin G.1)) = S := Set.Finite.coe_toFinset _
  refine ⟨finsetBitList F, ⟨length_finsetBitList F, ?_⟩, ?_⟩
  · rwa [bitSet_finsetBitList, hF]
  · rwa [bitSet_finsetBitList, hF]

/-- Any connected finite graph `G` whose inclusion-wise minimal separators all have size strictly
less than `4` has at most `G.1 ^ 3` inclusion-wise minimal separators. -/
theorem card_inclMinSepBitstrings_le_cube_of_forall_lt_four (G : SimpleGraph.FinGraph)
    (hconn : G.2.Connected) (hlt4 : ∀ w ∈ inclMinSepBitstrings G, bitCard G.1 w < 4) :
    (inclMinSepBitstrings G).card ≤ G.1 ^ 3 := by
  refine card_le_cube_of_forall_length_eq_and_one_le_bitCard_lt_four G.1
    (inclMinSepBitstrings G) (fun w hw ↦ (mem_inclMinSepBitstrings_iff.mp hw).1)
    (fun w hw ↦ ⟨?_, hlt4 w hw⟩)
  have hsep := (mem_inclMinSepBitstrings_iff.mp hw).2.isSeparator
  have hne := hsep.nonempty_of_connected hconn
  rw [← ncard_bitSet_eq_bitCard]
  exact hne.ncard_pos

/-- Since every solution bitstring in `inclMinSepBitstrings G` has length
`G.1 ≤ G.1 * G.1 = (SimpleGraph.encodeFinGraph G).length`, duplicate-free enumeration in time
polynomial in input size plus output size yields enumeration in time polynomial in input size plus
number of solutions. -/
theorem outputPolyTimeEnumerableOn_inclMinSepBitstrings_of_outputSize
    (h : OutputSizePolyTimeEnumerableOn SimpleGraph.encodeFinGraph
      {G | G.2.Connected} inclMinSepBitstrings) :
    OutputPolyTimeEnumerableOn SimpleGraph.encodeFinGraph
      {G | G.2.Connected} inclMinSepBitstrings := by
  refine outputPolyTimeEnumerableOn_of_outputSizePolyTimeEnumerableOn h ⟨Polynomial.X, ?_⟩
  intro G _ w hw
  rw [(mem_inclMinSepBitstrings_iff.mp hw).1, Polynomial.eval_X,
    SimpleGraph.length_encodeFinGraph]
  exact Nat.le_mul_self G.1

private theorem inP_threeSATLanguage_of_connected_decider
    (h : ∃ dec : SimpleGraph.FinGraph → Bool,
      ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool dec ∧
        ∀ G : SimpleGraph.FinGraph, G.2.Connected →
          (dec G = true ↔ ∃ w ∈ inclMinSepBitstrings G, 4 ≤ bitCard G.1 w)) :
    InP encodeThreeSAT threeSATLanguage := by
  obtain ⟨dec, hdec, hspec⟩ := h
  refine InP.of_manyOneReducible
    (L₂ := {G : SimpleGraph.FinGraph | dec G = true})
    (polyTimeManyOneReducible_iff.mpr
      ⟨threeSATToInclMinSepFinGraph, computableInPolyTime_threeSATToInclMinSepFinGraph,
        fun Φ ↦ ?_⟩)
    (inP_iff.mpr ⟨dec, fun _ ↦ Iff.rfl, hdec⟩)
  change Φ ∈ threeSATLanguage ↔ dec (threeSATToInclMinSepFinGraph Φ) = true
  rw [hspec (threeSATToInclMinSepFinGraph Φ) (threeSATToInclMinSepFinGraph_connected Φ),
    ← mem_hasInclMinSepAtLeastFourLanguage_iff_exists_inclMinSepBitstrings,
    threeSATToInclMinSepFinGraph_mem_iff]

/-- If `inclMinSepBitstrings` is enumerable by an unrestricted `Turing.FinTM2` in $(n + m + d)^c$
output-polynomial time (`OutputPolyNMDTimeEnumerable inclMinSepBitstrings`), then
`threeSATLanguage` is decidable in polynomial time. -/
theorem inP_threeSATLanguage_of_outputPolyNMDTimeEnumerable
    (h : OutputPolyNMDTimeEnumerable inclMinSepBitstrings) :
    InP encodeThreeSAT threeSATLanguage :=
  inP_threeSATLanguage_of_connected_decider
    (exists_polyTime_decider_of_outputPolyNMDTimeEnumerable h
      card_inclMinSepBitstrings_le_cube_of_forall_lt_four)

/-- If `inclMinSepBitstrings` satisfies `OutputPolyNMDTimeEnumerable`, then `Computability.PEqNP`
holds. -/
theorem pEqNP_of_outputPolyNMDTimeEnumerable
    (h : OutputPolyNMDTimeEnumerable inclMinSepBitstrings) :
    Computability.PEqNP :=
  pEqNP_iff_inP_threeSATLanguage.mpr (inP_threeSATLanguage_of_outputPolyNMDTimeEnumerable h)

/-- There is no unrestricted `Turing.FinTM2` $(n + m + d)^c$ output-polynomial time algorithm for
**Inclusion-wise Minimal Separators Enumeration** on connected graphs unless
`Computability.PEqNP`. -/
theorem no_output_poly_nmd_time_enum_inclMinimalSeparators_unless_p_eq_np
    (hPneNP : ¬ Computability.PEqNP) :
    ¬ OutputPolyNMDTimeEnumerable inclMinSepBitstrings :=
  fun h ↦ hPneNP (pEqNP_of_outputPolyNMDTimeEnumerable h)

/-- If `inclMinSepBitstrings` is enumerable by a `Turing.FinTM2` in output-polynomial time on
connected graphs, then `threeSATLanguage` is decidable in polynomial time. -/
theorem inP_threeSATLanguage_of_outputPolyTimeEnumerableOn_connected
    (h : OutputPolyTimeEnumerableOn SimpleGraph.encodeFinGraph
      {G | G.2.Connected} inclMinSepBitstrings) :
    InP encodeThreeSAT threeSATLanguage :=
  inP_threeSATLanguage_of_connected_decider
    (exists_polyTime_decider_of_outputPolyTimeEnumerableOn_connected h
      card_inclMinSepBitstrings_le_cube_of_forall_lt_four)

/-- If `inclMinSepBitstrings` is output-polynomial time enumerable by a `Turing.FinTM2` on
connected graphs, then `Computability.PEqNP` holds. -/
theorem pEqNP_of_outputPolyTimeEnumerableOn_connected
    (h : OutputPolyTimeEnumerableOn SimpleGraph.encodeFinGraph
      {G | G.2.Connected} inclMinSepBitstrings) :
    Computability.PEqNP :=
  pEqNP_iff_inP_threeSATLanguage.mpr
    (inP_threeSATLanguage_of_outputPolyTimeEnumerableOn_connected h)

/-- There is no unrestricted `Turing.FinTM2` output-polynomial time algorithm for **Inclusion-wise
Minimal Separators Enumeration** on connected graphs unless `Computability.PEqNP`. -/
theorem no_output_poly_time_enum_connected_inclMinimalSeparators_unless_p_eq_np
    (hPneNP : ¬ Computability.PEqNP) :
    ¬ OutputPolyTimeEnumerableOn SimpleGraph.encodeFinGraph
      {G | G.2.Connected} inclMinSepBitstrings :=
  fun h ↦ hPneNP (pEqNP_of_outputPolyTimeEnumerableOn_connected h)

/-- There is no unrestricted `Turing.FinTM2` total output-polynomial time algorithm for
**Inclusion-wise Minimal Separators Enumeration** unless `Computability.PEqNP`. -/
theorem no_output_poly_time_enum_inclMinimalSeparators_unless_p_eq_np
    (hPneNP : ¬ Computability.PEqNP) :
    ¬ OutputPolyTimeEnumerable SimpleGraph.encodeFinGraph inclMinSepBitstrings :=
  fun h ↦ no_output_poly_time_enum_connected_inclMinimalSeparators_unless_p_eq_np hPneNP
    (h.on {G | G.2.Connected})

/-- There is no duplicate-free output-size-polynomial time `Turing.FinTM2` algorithm for
**Inclusion-wise Minimal Separators Enumeration** on connected graphs unless
`Computability.PEqNP`. -/
theorem no_output_size_poly_time_enum_connected_inclMinimalSeparators_unless_p_eq_np
    (hPneNP : ¬ Computability.PEqNP) :
    ¬ OutputSizePolyTimeEnumerableOn SimpleGraph.encodeFinGraph
      {G | G.2.Connected} inclMinSepBitstrings :=
  fun h ↦ no_output_poly_time_enum_connected_inclMinimalSeparators_unless_p_eq_np hPneNP
    (outputPolyTimeEnumerableOn_inclMinSepBitstrings_of_outputSize h)

/-- There is no duplicate-free total output-size-polynomial time `Turing.FinTM2` algorithm for
**Inclusion-wise Minimal Separators Enumeration** unless `Computability.PEqNP`. -/
theorem no_output_size_poly_time_enum_inclMinimalSeparators_unless_p_eq_np
    (hPneNP : ¬ Computability.PEqNP) :
    ¬ OutputSizePolyTimeEnumerable SimpleGraph.encodeFinGraph inclMinSepBitstrings :=
  fun h ↦ no_output_size_poly_time_enum_connected_inclMinimalSeparators_unless_p_eq_np hPneNP
    (h.on {G | G.2.Connected})

/-- If `inclMinSepBitstrings` is enumerable in stateful $(n + m + d)^c$ output-polynomial time
(`OutputPolyNMDEnumerable inclMinSepBitstrings`), then `threeSATLanguage` is decidable in
polynomial time. -/
theorem inP_threeSATLanguage_of_outputPolyNMDEnumerable
    (h : OutputPolyNMDEnumerable inclMinSepBitstrings) :
    InP encodeThreeSAT threeSATLanguage :=
  inP_threeSATLanguage_of_connected_decider
    (exists_polyTime_decider_of_outputPolyNMDEnumerable h
      card_inclMinSepBitstrings_le_cube_of_forall_lt_four)

/-- If `inclMinSepBitstrings` is enumerable in stateful $(n + m + d)^c$ output-polynomial time,
then `Computability.PEqNP` holds. -/
theorem pEqNP_of_outputPolyNMDEnumerable
    (h : OutputPolyNMDEnumerable inclMinSepBitstrings) :
    Computability.PEqNP :=
  pEqNP_iff_inP_threeSATLanguage.mpr (inP_threeSATLanguage_of_outputPolyNMDEnumerable h)

/-- There is no stateful $(n + m + d)^c$ output-polynomial time algorithm for **Inclusion-wise
Minimal Separators Enumeration** unless `Computability.PEqNP`. -/
theorem no_output_poly_nmd_enum_inclMinimalSeparators_unless_p_eq_np
    (hPneNP : ¬ Computability.PEqNP) :
    ¬ OutputPolyNMDEnumerable inclMinSepBitstrings :=
  fun h ↦ hPneNP (pEqNP_of_outputPolyNMDEnumerable h)

/-- If `inclMinSepBitstrings` is enumerable in general stateful output-polynomial time
(`OutputPolyEnumerable SimpleGraph.encodeFinGraph inclMinSepBitstrings`), then `threeSATLanguage`
is decidable in polynomial time. -/
theorem inP_threeSATLanguage_of_outputPolyEnumerable
    (h : OutputPolyEnumerable SimpleGraph.encodeFinGraph inclMinSepBitstrings) :
    InP encodeThreeSAT threeSATLanguage :=
  inP_threeSATLanguage_of_connected_decider
    (exists_polyTime_decider_of_outputPolyEnumerable h
      card_inclMinSepBitstrings_le_cube_of_forall_lt_four)

/-- If `inclMinSepBitstrings` is enumerable in general stateful output-polynomial time, then
`Computability.PEqNP` holds. -/
theorem pEqNP_of_outputPolyEnumerable
    (h : OutputPolyEnumerable SimpleGraph.encodeFinGraph inclMinSepBitstrings) :
    Computability.PEqNP :=
  pEqNP_iff_inP_threeSATLanguage.mpr (inP_threeSATLanguage_of_outputPolyEnumerable h)

/-- There is no general stateful output-polynomial time algorithm for **Inclusion-wise Minimal
Separators Enumeration** unless `Computability.PEqNP`. -/
theorem no_output_poly_enum_inclMinimalSeparators_unless_p_eq_np
    (hPneNP : ¬ Computability.PEqNP) :
    ¬ OutputPolyEnumerable SimpleGraph.encodeFinGraph inclMinSepBitstrings :=
  fun h ↦ hPneNP (pEqNP_of_outputPolyEnumerable h)

/-- Corollary: there is no polynomial-delay enumeration algorithm for **Inclusion-wise Minimal
Separators Enumeration** unless `Computability.PEqNP`. -/
theorem no_poly_delay_enum_inclMinimalSeparators_unless_p_eq_np
    (hPneNP : ¬ Computability.PEqNP) :
    ¬ PolyDelayEnumerable SimpleGraph.encodeFinGraph inclMinSepBitstrings :=
  fun h ↦ no_output_poly_nmd_enum_inclMinimalSeparators_unless_p_eq_np hPneNP
    (polyDelayEnumerable_imp_outputPolyNMDEnumerable h)

end EnumerationHardness

end Papers.arxiv_2308_15444
