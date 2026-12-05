module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulle G. F. Borges, Rafael C. S. Schouery,
   Flávio K. Miyazawa, "Mathematical Models and Exact Algorithms for the Colored Bin Packing
   Problem", arXiv:2305.15291, https://arxiv.org/abs/2305.15291. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for the Colored Bin Packing Problem (CBPP)

Core definitions, color-discrepancy characterization, constructive interleaving algorithm
(`alternate`), and benchmark witness from Section 2 (`sec-preliminaries`) of
Yulle G. F. Borges, Rafael C. S. Schouery, and Flávio K. Miyazawa,
*"Mathematical Models and Exact Algorithms for the Colored Bin Packing Problem"*
(`arXiv:2305.15291`, 2023).

## Main declarations

- `Papers.arxiv_2305_15291.CBPPInstance`: valid CBPP instance with capacity `L > 0`,
  `Q ≥ 2` colors, `m` item types with positive integer lengths `l_u > 0`, demands `d_u > 0`,
  colors `c_u ∈ Fin Q`, and uniqueness of `(length, color)` pairs.
- `Papers.arxiv_2305_15291.CBPPInstance.CopyItem`, `CBPPInstance.itemType`,
  `CBPPInstance.IsColorAlternating`, `CBPPInstance.AdmitsColorAlternatingPerm`,
  `CBPPInstance.IsPackingPattern`, `Papers.arxiv_2305_15291.CBPPPartitionSolution`,
  `Papers.arxiv_2305_15291.CBPPPatternSolution`: copy set `I'`, color-alternating sequences,
  packing patterns, partition solutions, and pattern solutions.
- `Papers.arxiv_2305_15291.CBPPInstance.colorPart`, `CBPPInstance.colorDiscrepancy`,
  `CBPPInstance.discrepancy`, `CBPPInstance.criticalColor`: color partition, discrepancy `δ`,
  and critical color `q^*`.
- `Papers.arxiv_2305_15291.CBPPInstance.necessary_colorAlternating`,
  `CBPPInstance.delta_le_one_of_card_le`, `CBPPInstance.alternate`,
  `CBPPInstance.sufficient_colorAlternating`, `CBPPInstance.colorAlternating_iff_tfae`,
  `CBPPInstance.isFeasibleBin_iff_tfae`, `CBPPInstance.exists_isPackingPattern_of_finset_iff`:
  Lemmas `lemma:necessary`, `lemma:delta`, `lemma:sufficient`, and Theorem `theo:definition`
  under standard Lean axioms.
- `Papers.arxiv_2305_15291.example1`: illustrative CBPP instance from Figure `example1`.

## Source correspondence

Compiled `tex/preliminaries.tex`:
- Lines 3–91: CBPP instance, expanded copy set `I'`, packing patterns, and partition solutions;
  Figure `example1` (lines 7–53) and Figure `fig:sol1` (lines 57–89).
- Lines 93–102: Theorem characterizing color-alternating permutations.
- Lines 106–112: `necessary_colorAlternating`.
- Lines 114–126: `delta_le_one_of_card_le`.
- Lines 128–187: `alternate` and `sufficient_colorAlternating`.

## Formalization Notes

See `README.md#formalization-notes` (Item 2: non-decreasing vs. non-increasing color frequency
ordering in the proof of Lemma `lemma:sufficient`, `tex/preliminaries.tex:133`) and
`Papers/arxiv_2305_15291/Errata.lean`.
-/

public section

namespace Papers.arxiv_2305_15291

open Finset

/-- A valid instance of the Colored Bin Packing Problem (CBPP): integer capacity `L > 0`,
number of colors `Q ≥ 2`, `m` item types with integer length `l u > 0`, demand `d u > 0`,
color `c u : Fin Q`, and uniqueness of `(length, color)` pairs across item types. -/
@[ext]
structure CBPPInstance where
  /-- Bin capacity `L`. -/
  L : ℕ
  /-- Positivity of bin capacity. -/
  L_pos : 0 < L
  /-- Number of colors `Q`. -/
  Q : ℕ
  /-- At least two colors. -/
  Q_ge_two : 2 ≤ Q
  /-- Number of distinct item types `m`. -/
  m : ℕ
  /-- Item lengths `l_u`. -/
  len : Fin m → ℕ
  /-- Positivity of item lengths. -/
  len_pos : ∀ u, 0 < len u
  /-- Item demands `d_u`. -/
  demand : Fin m → ℕ
  /-- Positivity of item demands. -/
  demand_pos : ∀ u, 0 < demand u
  /-- Item colors `c_u ∈ [Q]`. -/
  color : Fin m → Fin Q
  /-- Distinct item types have distinct `(length, color)` pairs. -/
  unique_len_color : Function.Injective fun u ↦ (len u, color u)

namespace CBPPInstance

/-- `Q` is strictly positive for any CBPP instance. -/
theorem Q_pos (I : CBPPInstance) : 0 < I.Q :=
  lt_of_lt_of_le (by omega) I.Q_ge_two

instance instNeZeroQ (I : CBPPInstance) : NeZero I.Q :=
  ⟨I.Q_pos.ne'⟩

/-- Expanded copy set `I'`, consisting of `I.demand u` copies `(u, copyIdx)` of each `u`. -/
abbrev CopyItem (I : CBPPInstance) : Type :=
  Σ u : Fin I.m, Fin (I.demand u)

/-- Underlying item type `u ∈ Fin I.m` of a copy item in `I'`. -/
def itemType {I : CBPPInstance} (x : I.CopyItem) : Fin I.m := x.1

theorem itemType_def {I : CBPPInstance} (x : I.CopyItem) : I.itemType x = x.1 := by
  rfl

@[simp]
theorem itemType_mk (I : CBPPInstance) (u : Fin I.m) (k : Fin (I.demand u)) :
    I.itemType ⟨u, k⟩ = u := by
  rfl

/-- Length `l_x` of a copy item in `I'`. -/
def copyLen {I : CBPPInstance} (x : I.CopyItem) : ℕ := I.len x.1

@[simp]
theorem copyLen_def (I : CBPPInstance) (x : I.CopyItem) :
    I.copyLen x = I.len x.1 := by
  rfl

/-- Color `c_x` of a copy item in `I'`. -/
def copyColor {I : CBPPInstance} (x : I.CopyItem) : Fin I.Q := I.color x.1

@[simp]
theorem copyColor_def (I : CBPPInstance) (x : I.CopyItem) :
    I.copyColor x = I.color x.1 := by
  rfl

theorem copyLen_pos {I : CBPPInstance} (x : I.CopyItem) : 0 < I.copyLen x := by
  rw [copyLen_def]
  exact I.len_pos x.1

/-- Total copy demand `∑ u, d_u`, equal to the cardinality of `I.CopyItem`. -/
theorem card_copyItem (I : CBPPInstance) :
    Fintype.card I.CopyItem = ∑ u : Fin I.m, I.demand u := by
  simp [CopyItem]

/-- A sequence of copy items is color-alternating if adjacent entries have distinct colors. -/
def IsColorAlternating (I : CBPPInstance) (seq : List I.CopyItem) : Prop :=
  seq.IsChain fun x y ↦ I.copyColor x ≠ I.copyColor y

theorem isColorAlternating_def (I : CBPPInstance) (seq : List I.CopyItem) :
    I.IsColorAlternating seq ↔ seq.IsChain fun x y ↦ I.copyColor x ≠ I.copyColor y := by
  rfl

@[simp]
theorem isColorAlternating_nil (I : CBPPInstance) : I.IsColorAlternating [] := by
  rw [isColorAlternating_def]
  simp

@[simp]
theorem isColorAlternating_singleton (I : CBPPInstance) (x : I.CopyItem) :
    I.IsColorAlternating [x] := by
  rw [isColorAlternating_def]
  simp

theorem isColorAlternating_cons_cons (I : CBPPInstance) (x y : I.CopyItem)
    (rest : List I.CopyItem) :
    I.IsColorAlternating (x :: y :: rest) ↔
      I.copyColor x ≠ I.copyColor y ∧ I.IsColorAlternating (y :: rest) := by
  rw [isColorAlternating_def, isColorAlternating_def, List.isChain_cons_cons]

/-- A finite subset `S ⊆ I'` admits a color-alternating permutation if some ordering `seq` of
the elements of `S` (as a duplicate-free list matching membership in `S`, equivalently a
permutation of `S.toList`) is color-alternating. -/
def AdmitsColorAlternatingPerm (I : CBPPInstance) (S : Finset I.CopyItem) : Prop :=
  ∃ seq : List I.CopyItem, seq.Nodup ∧ (∀ x, x ∈ seq ↔ x ∈ S) ∧ I.IsColorAlternating seq

theorem admitsColorAlternatingPerm_def (I : CBPPInstance) (S : Finset I.CopyItem) :
    I.AdmitsColorAlternatingPerm S ↔
      ∃ seq : List I.CopyItem, seq.Nodup ∧ (∀ x, x ∈ seq ↔ x ∈ S) ∧
        I.IsColorAlternating seq := by
  rfl

theorem admitsColorAlternatingPerm_iff_perm (I : CBPPInstance) (S : Finset I.CopyItem) :
    I.AdmitsColorAlternatingPerm S ↔
      ∃ seq : List I.CopyItem, List.Perm seq S.toList ∧ I.IsColorAlternating seq := by
  constructor
  · rintro ⟨seq, hnd, hmem, halt⟩
    refine ⟨seq, (List.perm_ext_iff_of_nodup hnd S.nodup_toList).2 fun x ↦ ?_, halt⟩
    simpa [Finset.mem_toList] using hmem x
  · rintro ⟨seq, hperm, halt⟩
    refine ⟨seq, hperm.nodup_iff.2 S.nodup_toList, fun x ↦ ?_, halt⟩
    simpa [Finset.mem_toList] using hperm.mem_iff (a := x)

/-- A packing pattern is an ordered subsequence `P` of distinct items of `I'` whose total
length is at most `L` and whose colors alternate along consecutive items. -/
def IsPackingPattern (I : CBPPInstance) (P : List I.CopyItem) : Prop :=
  P.Nodup ∧ (P.map I.copyLen).sum ≤ I.L ∧ I.IsColorAlternating P

theorem isPackingPattern_def (I : CBPPInstance) (P : List I.CopyItem) :
    I.IsPackingPattern P ↔
      P.Nodup ∧ (P.map I.copyLen).sum ≤ I.L ∧ I.IsColorAlternating P := by
  rfl

/-- Total length of items in a finite bin subset `B ⊆ I'`. -/
def binLength (I : CBPPInstance) (B : Finset I.CopyItem) : ℕ :=
  ∑ x ∈ B, I.copyLen x

theorem binLength_def (I : CBPPInstance) (B : Finset I.CopyItem) :
    I.binLength B = ∑ x ∈ B, I.copyLen x := by
  rfl

/-- A feasible bin in a CBPP partition has total length at most `L` and admits a
color-alternating permutation. -/
def IsFeasibleBin (I : CBPPInstance) (B : Finset I.CopyItem) : Prop :=
  I.binLength B ≤ I.L ∧ I.AdmitsColorAlternatingPerm B

theorem isFeasibleBin_def (I : CBPPInstance) (B : Finset I.CopyItem) :
    I.IsFeasibleBin B ↔ I.binLength B ≤ I.L ∧ I.AdmitsColorAlternatingPerm B := by
  rfl

end CBPPInstance

/-- A feasible CBPP solution is a `Finpartition` of `Finset.univ : Finset I.CopyItem` in which
every part `B` has length at most `L` and admits a color-alternating permutation. -/
@[ext]
structure CBPPPartitionSolution (I : CBPPInstance) where
  /-- Partition of all copy items into nonempty bins. -/
  partition : Finpartition (Finset.univ : Finset I.CopyItem)
  /-- Every bin has total length at most `L`. -/
  length_le : ∀ B ∈ partition.parts, I.binLength B ≤ I.L
  /-- Every bin admits a color-alternating permutation. -/
  alternating : ∀ B ∈ partition.parts, I.AdmitsColorAlternatingPerm B

/-- Number of bins used by a CBPP partition solution. -/
def CBPPPartitionSolution.numBins {I : CBPPInstance} (sol : CBPPPartitionSolution I) : ℕ :=
  sol.partition.parts.card

theorem CBPPPartitionSolution.numBins_def {I : CBPPInstance} (sol : CBPPPartitionSolution I) :
    sol.numBins = sol.partition.parts.card := by
  rfl

/-- A CBPP solution given as a list of nonempty packing patterns partitioning `I'`. -/
@[ext]
structure CBPPPatternSolution (I : CBPPInstance) where
  /-- List of packing patterns. -/
  patterns : List (List I.CopyItem)
  /-- Each pattern is a valid CBPP packing pattern. -/
  valid : ∀ P ∈ patterns, I.IsPackingPattern P
  /-- Together the patterns contain each copy item of `I'` exactly once. -/
  covers_once : ∀ x : I.CopyItem, (patterns.flatten.count x) = 1
  /-- Empty patterns are excluded when comparing bin counts. -/
  nonempty_patterns : ∀ P ∈ patterns, P ≠ []

namespace CBPPInstance

/-- Every CBPP partition solution yields a packing-pattern solution with the same number of bins. -/
theorem CBPPPartitionSolution.exists_patternSolution {I : CBPPInstance}
    (sol : CBPPPartitionSolution I) :
    ∃ pat : CBPPPatternSolution I, pat.patterns.length = sol.numBins := by
  classical
  have hpart : ∀ B ∈ sol.partition.parts, ∃ seq : List I.CopyItem,
      seq.Nodup ∧ (∀ x, x ∈ seq ↔ x ∈ B) ∧ I.IsColorAlternating seq ∧ seq ≠ [] := by
    intro B hB
    obtain ⟨seq, hnd, hmem, halt⟩ := sol.alternating B hB
    have hne_B : B.Nonempty := sol.partition.nonempty_of_mem_parts hB
    have hne_seq : seq ≠ [] := by
      intro hnil
      obtain ⟨x, hx⟩ := hne_B
      have : x ∈ seq := (hmem x).2 hx
      simp [hnil] at this
    exact ⟨seq, hnd, hmem, halt, hne_seq⟩
  choose f hf_nd hf_mem hf_alt hf_ne using fun B : {B // B ∈ sol.partition.parts} ↦
    hpart B.1 B.2
  let partsList := sol.partition.parts.attach.toList
  let pats : List (List I.CopyItem) := partsList.map f
  have hnodup_flat : pats.flatten.Nodup := by
    refine List.nodup_flatten.2 ⟨?_, ?_⟩
    · intro P hP
      rw [List.mem_map] at hP
      obtain ⟨B, _, rfl⟩ := hP
      exact hf_nd B
    · refine List.Pairwise.map _ ?_ sol.partition.parts.attach.nodup_toList
      intro B₁ B₂ hne x hx₁ hx₂
      have hxB₁ : x ∈ B₁.1 := (hf_mem B₁ x).1 hx₁
      have hxB₂ : x ∈ B₂.1 := (hf_mem B₂ x).1 hx₂
      have heq : B₁.1 = B₂.1 := sol.partition.eq_of_mem_parts B₁.2 B₂.2 hxB₁ hxB₂
      exact hne (Subtype.ext heq)
  refine ⟨⟨pats, ?_, ?_, ?_⟩, ?_⟩
  · intro P hP
    rw [List.mem_map] at hP
    obtain ⟨B, _, rfl⟩ := hP
    refine ⟨hf_nd B, ?_, hf_alt B⟩
    have hsum : ((f B).map I.copyLen).sum = ∑ x ∈ B.1, I.copyLen x := by
      rw [← List.sum_toFinset _ (hf_nd B)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x
      simpa using hf_mem B x
    rw [hsum]
    exact sol.length_le B.1 B.2
  · intro x
    refine List.count_eq_one_of_mem hnodup_flat ?_
    obtain ⟨B, hB, hxB⟩ := sol.partition.exists_mem (Finset.mem_univ x)
    refine List.mem_flatten.2
      ⟨f ⟨B, hB⟩, List.mem_map.2 ⟨⟨B, hB⟩, ?_, rfl⟩, (hf_mem ⟨B, hB⟩ x).2 hxB⟩
    simp [partsList]
  · intro P hP
    rw [List.mem_map] at hP
    obtain ⟨B, _, rfl⟩ := hP
    exact hf_ne B
  · simp [pats, partsList, CBPPPartitionSolution.numBins_def]

/-- Every packing-pattern solution yields a CBPP partition solution with the same number of
bins. -/
theorem CBPPPatternSolution.exists_partitionSolution {I : CBPPInstance}
    (pat : CBPPPatternSolution I) :
    ∃ sol : CBPPPartitionSolution I, sol.numBins = pat.patterns.length := by
  classical
  have hpat_nd : ∀ P ∈ pat.patterns, P.Nodup := fun P hP ↦ (pat.valid P hP).1
  have hflat_nd : pat.patterns.flatten.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro x
    rw [pat.covers_once x]
  have hdisj : pat.patterns.Pairwise List.Disjoint :=
    (List.nodup_flatten.1 hflat_nd).2
  have hpw_ne : pat.patterns.Pairwise (· ≠ ·) := by
    refine List.pairwise_iff_get.2 fun i j hij heq ↦ ?_
    have hi : pat.patterns[i] ∈ pat.patterns := List.getElem_mem _
    have hne : pat.patterns[i] ≠ [] := pat.nonempty_patterns _ hi
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have hdisj_ij : List.Disjoint pat.patterns[i] pat.patterns[j] :=
      List.pairwise_iff_get.1 hdisj i j hij
    have hxj : x ∈ pat.patterns[j] := by
      change x ∈ pat.patterns.get j
      rw [← heq]
      exact hx
    exact hdisj_ij hx hxj
  have hpat_nd_list : pat.patterns.Nodup := List.nodup_iff_pairwise_ne.2 hpw_ne
  let mkFin : List I.CopyItem → Finset I.CopyItem := List.toFinset
  have hmk_inj : Set.InjOn mkFin {P | P ∈ pat.patterns} := by
    intro P₁ hP₁ P₂ hP₂ heq
    have hne1 : P₁ ≠ [] := pat.nonempty_patterns P₁ hP₁
    obtain ⟨x, hx1⟩ := List.exists_mem_of_ne_nil P₁ hne1
    have hx2 : x ∈ P₂ := by
      have hx2' : x ∈ mkFin P₂ := by
        rw [← heq]
        exact List.mem_toFinset.2 hx1
      exact List.mem_toFinset.1 hx2'
    by_contra hneP
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hP₁
    obtain ⟨j, hj, hP₂eq⟩ := List.mem_iff_getElem.1 hP₂
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (List.pairwise_iff_get.1 hdisj ⟨i, hi⟩ ⟨j, hj⟩ hij) hx1
        (by simpa [← hP₂eq] using hx2)
    · exact hneP hP₂eq
    · exact (List.pairwise_iff_get.1 hdisj ⟨j, hj⟩ ⟨i, hi⟩ hji)
        (by simpa [← hP₂eq] using hx2) hx1
  let parts : Finset (Finset I.CopyItem) := (pat.patterns.map mkFin).toFinset
  have hparts_card : parts.card = pat.patterns.length := by
    have hnodup_map : (pat.patterns.map mkFin).Nodup :=
      List.Nodup.map_on hmk_inj hpat_nd_list
    change (pat.patterns.map mkFin).toFinset.card = pat.patterns.length
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  have hmem_parts : ∀ B, B ∈ parts ↔ ∃ P ∈ pat.patterns, mkFin P = B := by
    intro B
    simp [parts]
  have hex_unique : ∀ x ∈ (Finset.univ : Finset I.CopyItem), ∃! B ∈ parts, x ∈ B := by
    intro x _
    have hxflat : x ∈ pat.patterns.flatten := by
      rw [← List.count_pos_iff, pat.covers_once x]
      omega
    obtain ⟨P, hP, hxP⟩ := List.mem_flatten.1 hxflat
    refine ⟨mkFin P, ⟨(hmem_parts _).2 ⟨P, hP, rfl⟩, List.mem_toFinset.2 hxP⟩, ?_⟩
    rintro B ⟨hB, hxB⟩
    obtain ⟨Q, hQ, rfl⟩ := (hmem_parts B).1 hB
    have hxQ : x ∈ Q := List.mem_toFinset.1 hxB
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hP
    obtain ⟨j, hj, hQeq⟩ := List.mem_iff_getElem.1 hQ
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd (by simpa [← hQeq] using hxQ)
        ((List.pairwise_iff_get.1 hdisj ⟨i, hi⟩ ⟨j, hj⟩ hij) hxP)
    · exact congrArg mkFin hQeq.symm
    · exact absurd hxP
        ((List.pairwise_iff_get.1 hdisj ⟨j, hj⟩ ⟨i, hi⟩ hji) (by simpa [← hQeq] using hxQ))
  have hnot_empty : ∅ ∉ parts := by
    intro hempty
    obtain ⟨P, hP, hPempty⟩ := (hmem_parts ∅).1 hempty
    apply pat.nonempty_patterns P hP
    rw [← List.toFinset_eq_empty_iff]
    exact hPempty
  let Ppart : Finpartition (Finset.univ : Finset I.CopyItem) :=
    Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _) hex_unique hnot_empty
  refine ⟨⟨Ppart, ?_, ?_⟩, ?_⟩
  · intro B hB
    obtain ⟨P, hP, rfl⟩ := (hmem_parts B).1 hB
    have hsum : I.binLength (mkFin P) = (P.map I.copyLen).sum := by
      rw [CBPPInstance.binLength_def]
      exact List.sum_toFinset I.copyLen (hpat_nd P hP)
    rw [hsum]
    exact (pat.valid P hP).2.1
  · intro B hB
    obtain ⟨P, hP, rfl⟩ := (hmem_parts B).1 hB
    exact ⟨P, hpat_nd P hP, fun x ↦ by simp [mkFin], (pat.valid P hP).2.2⟩
  · simpa [CBPPPartitionSolution.numBins_def, Ppart] using hparts_card

/-! ### Color partition, discrepancy, and `theo:definition` -/

/-- The subset `S_q` of items in `S` having color `q : Fin I.Q`. -/
def colorPart (I : CBPPInstance) (S : Finset I.CopyItem) (q : Fin I.Q) : Finset I.CopyItem :=
  S.filter fun u ↦ I.copyColor u = q

theorem colorPart_def (I : CBPPInstance) (S : Finset I.CopyItem) (q : Fin I.Q) :
    I.colorPart S q = S.filter fun u ↦ I.copyColor u = q := by
  rfl

@[simp]
theorem mem_colorPart_iff {I : CBPPInstance} {S : Finset I.CopyItem} {q : Fin I.Q}
    {u : I.CopyItem} :
    u ∈ I.colorPart S q ↔ u ∈ S ∧ I.copyColor u = q := by
  simp [colorPart_def]

theorem colorPart_subset (I : CBPPInstance) (S : Finset I.CopyItem) (q : Fin I.Q) :
    I.colorPart S q ⊆ S :=
  Finset.filter_subset _ _

theorem sum_card_colorPart (I : CBPPInstance) (S : Finset I.CopyItem) :
    ∑ q : Fin I.Q, (I.colorPart S q).card = S.card := by
  classical
  have hpart : (Finset.univ.biUnion (fun q : Fin I.Q ↦ I.colorPart S q)) = S := by
    ext u
    simp
  have hdisj : ((Finset.univ : Finset (Fin I.Q)) : Set (Fin I.Q)).PairwiseDisjoint
      (I.colorPart S) := by
    intro q₁ _ q₂ _ hne
    change Disjoint (I.colorPart S q₁) (I.colorPart S q₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [mem_colorPart_iff] at hu₁ hu₂
    exact hne (hu₁.2.symm.trans hu₂.2)
  rw [← Finset.card_biUnion (fun q₁ hq₁ q₂ hq₂ hne ↦ hdisj hq₁ hq₂ hne), hpart]

/-- Color sign indicator `s_{q, u}`: `+1` if `copyColor u = q` and `-1` otherwise. -/
def colorSign (I : CBPPInstance) (q : Fin I.Q) (u : I.CopyItem) : ℤ :=
  if I.copyColor u = q then 1 else -1

@[simp]
theorem colorSign_def (I : CBPPInstance) (q : Fin I.Q) (u : I.CopyItem) :
    I.colorSign q u = if I.copyColor u = q then 1 else -1 := by
  rfl

/-- Color discrepancy `δ^S_q = ∑_{u ∈ S} s_{q, u}` for color `q`. -/
def colorDiscrepancy (I : CBPPInstance) (S : Finset I.CopyItem) (q : Fin I.Q) : ℤ :=
  ∑ u ∈ S, I.colorSign q u

theorem colorDiscrepancy_def (I : CBPPInstance) (S : Finset I.CopyItem) (q : Fin I.Q) :
    I.colorDiscrepancy S q = ∑ u ∈ S, I.colorSign q u := by
  rfl

/-- Key identity: `δ^S_q = 2 |S_q| - |S|`, equivalently `|S_q| - (|S| - |S_q|)`. -/
theorem colorDiscrepancy_eq (I : CBPPInstance) (S : Finset I.CopyItem) (q : Fin I.Q) :
    I.colorDiscrepancy S q = 2 * ((I.colorPart S q).card : ℤ) - (S.card : ℤ) := by
  classical
  have hsplit : S.card = (I.colorPart S q).card + (S.filter fun u ↦ I.copyColor u ≠ q).card := by
    simpa [colorPart_def] using (Finset.card_filter_add_card_filter_not (s := S)
      (p := fun u ↦ I.copyColor u = q)).symm
  have hsum :
      I.colorDiscrepancy S q =
        (∑ u ∈ S.filter (fun u ↦ I.copyColor u = q), I.colorSign q u) +
          (∑ u ∈ S.filter (fun u ↦ I.copyColor u ≠ q), I.colorSign q u) := by
    rw [colorDiscrepancy_def, Finset.sum_filter_add_sum_filter_not]
  rw [hsum]
  have hpos : ∑ u ∈ S.filter (fun u ↦ I.copyColor u = q), I.colorSign q u =
      ((I.colorPart S q).card : ℤ) := by
    have h1 : ∀ u ∈ S.filter (fun u ↦ I.copyColor u = q), I.colorSign q u = (1 : ℤ) := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      rw [colorSign_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu.2 h)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, colorPart_def]
    ring
  have hneg : ∑ u ∈ S.filter (fun u ↦ I.copyColor u ≠ q), I.colorSign q u =
      -((S.filter fun u ↦ I.copyColor u ≠ q).card : ℤ) := by
    have h2 : ∀ u ∈ S.filter (fun u ↦ I.copyColor u ≠ q), I.colorSign q u = (-1 : ℤ) := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      rw [colorSign_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu.2)]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hpos, hneg]
  omega

/-- Overall color discrepancy `δ^S = max_{q ∈ [Q]} δ^S_q`. -/
def discrepancy (I : CBPPInstance) (S : Finset I.CopyItem) : ℤ :=
  Finset.univ.sup' ⟨⟨0, I.Q_pos⟩, Finset.mem_univ _⟩ (fun q ↦ I.colorDiscrepancy S q)

theorem discrepancy_def (I : CBPPInstance) (S : Finset I.CopyItem) :
    I.discrepancy S =
      Finset.univ.sup' ⟨⟨0, I.Q_pos⟩, Finset.mem_univ _⟩ (fun q ↦ I.colorDiscrepancy S q) := by
  rfl

theorem colorDiscrepancy_le_discrepancy (I : CBPPInstance) (S : Finset I.CopyItem)
    (q : Fin I.Q) : I.colorDiscrepancy S q ≤ I.discrepancy S :=
  Finset.le_sup' (fun q ↦ I.colorDiscrepancy S q) (Finset.mem_univ q)

/-- Critical color `q^*_S = argmax_{q ∈ [Q]} δ^S_q`, chosen deterministically as a color attaining
the maximum color discrepancy (and hence also maximizing `|S_q|`). -/
noncomputable def criticalColor (I : CBPPInstance) (S : Finset I.CopyItem) : Fin I.Q :=
  (Finset.exists_max_image Finset.univ (fun q ↦ I.colorDiscrepancy S q)
    ⟨⟨0, I.Q_pos⟩, Finset.mem_univ _⟩).choose

theorem colorDiscrepancy_criticalColor (I : CBPPInstance) (S : Finset I.CopyItem) :
    I.colorDiscrepancy S (I.criticalColor S) = I.discrepancy S := by
  have hspec := (Finset.exists_max_image Finset.univ (fun q ↦ I.colorDiscrepancy S q)
    ⟨⟨0, I.Q_pos⟩, Finset.mem_univ _⟩).choose_spec
  refine le_antisymm (I.colorDiscrepancy_le_discrepancy S _) ?_
  rw [discrepancy_def]
  exact Finset.sup'_le _ _ fun q _ ↦ hspec.2 q (Finset.mem_univ q)

theorem card_colorPart_le_criticalColor (I : CBPPInstance) (S : Finset I.CopyItem)
    (q : Fin I.Q) :
    (I.colorPart S q).card ≤ (I.colorPart S (I.criticalColor S)).card := by
  have hle : I.colorDiscrepancy S q ≤ I.colorDiscrepancy S (I.criticalColor S) := by
    rw [I.colorDiscrepancy_criticalColor]
    exact I.colorDiscrepancy_le_discrepancy S q
  rw [I.colorDiscrepancy_eq, I.colorDiscrepancy_eq] at hle
  omega

theorem discrepancy_eq_two_mul_criticalColor_sub (I : CBPPInstance) (S : Finset I.CopyItem) :
    I.discrepancy S =
      2 * ((I.colorPart S (I.criticalColor S)).card : ℤ) - (S.card : ℤ) := by
  rw [← I.colorDiscrepancy_criticalColor, I.colorDiscrepancy_eq]

/-- Helper for pigeonhole bound: in any color-alternating list `seq`, every color `q` occurs
at most `⌈seq.length / 2⌉ = (seq.length + 1) / 2` times. -/
private theorem two_mul_countP_le_succ_length_of_isChain {α : Type*} {Q : ℕ} (c : α → Fin Q)
    (q : Fin Q) : ∀ {seq : List α}, (seq.IsChain fun x y ↦ c x ≠ c y) →
    2 * (seq.countP fun u ↦ decide (c u = q)) ≤ seq.length + 1
  | [], _ => by simp
  | [a], _ => by
    simp only [List.countP_cons, List.countP_nil, List.length_cons, List.length_nil]
    split_ifs <;> omega
  | a :: b :: t, halt => by
    have hne_ab : c a ≠ c b := (List.isChain_cons_cons.1 halt).1
    have ht_chain : (b :: t).IsChain fun x y ↦ c x ≠ c y := (List.isChain_cons_cons.1 halt).2
    by_cases hca : c a = q
    · have hcb : c b ≠ q := fun h ↦ hne_ab (hca.trans h.symm)
      have iht := two_mul_countP_le_succ_length_of_isChain c q ht_chain.tail
      rw [List.countP_cons, List.countP_cons, decide_eq_true hca, decide_eq_false hcb,
        List.length_cons, List.length_cons]
      simp only [List.tail_cons] at iht
      simp only [ite_true, Bool.false_eq_true, ite_false]
      omega
    · have iht' := two_mul_countP_le_succ_length_of_isChain c q ht_chain
      rw [List.countP_cons, decide_eq_false hca, List.length_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- If `S` admits a color-alternating permutation, then
`|S_{q^*}| ≤ ⌈|S| / 2⌉` (written in `ℕ` as `(I.colorPart S (I.criticalColor S)).card ≤
(S.card + 1) / 2`). -/
theorem necessary_colorAlternating (I : CBPPInstance) (S : Finset I.CopyItem)
    (h : I.AdmitsColorAlternatingPerm S) :
    (I.colorPart S (I.criticalColor S)).card ≤ (S.card + 1) / 2 := by
  obtain ⟨seq, hnd, hmem, halt⟩ := h
  have hlen : seq.length = S.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simpa using hmem x
  have hcount :
      (seq.countP fun u ↦ decide (I.copyColor u = I.criticalColor S)) =
        (I.colorPart S (I.criticalColor S)).card := by
    rw [List.countP_eq_length_filter]
    have hnd_filt : (seq.filter fun u ↦ decide (I.copyColor u = I.criticalColor S)).Nodup :=
      hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd_filt]
    congr 1
    ext x
    simp [mem_colorPart_iff, hmem x]
  have hbound := two_mul_countP_le_succ_length_of_isChain I.copyColor (I.criticalColor S) halt
  rw [hcount, hlen] at hbound
  omega

/-- If `|S_{q^*}| ≤ ⌈|S| / 2⌉`, then `δ^S ≤ 1`. -/
theorem delta_le_one_of_card_le (I : CBPPInstance) (S : Finset I.CopyItem)
    (h : (I.colorPart S (I.criticalColor S)).card ≤ (S.card + 1) / 2) :
    I.discrepancy S ≤ 1 := by
  rw [I.discrepancy_eq_two_mul_criticalColor_sub]
  omega

/-- Round-robin interleaving helper for `Alternate(S, Q)`: distributes a list of non-critical
items into `k` buckets `Fin k → List α` starting from bucket `j`. -/
def distributeBuckets {α : Type*} (k : ℕ) (hk : 0 < k) :
    List α → ℕ → (Fin k → List α) → (Fin k → List α)
  | [], _, buckets => buckets
  | u :: rest, j, buckets =>
      let idx : Fin k := ⟨j % k, Nat.mod_lt _ hk⟩
      let buckets' : Fin k → List α := fun r ↦ if r = idx then buckets r ++ [u] else buckets r
      distributeBuckets k hk rest ((j + 1) % k) buckets'

theorem distributeBuckets_def {α : Type*} (k : ℕ) (hk : 0 < k) :
    (distributeBuckets k hk : List α → ℕ → (Fin k → List α) → (Fin k → List α)) =
      fun xs j buckets ↦ match xs with
        | [] => buckets
        | u :: rest =>
            let idx : Fin k := ⟨j % k, Nat.mod_lt _ hk⟩
            let buckets' : Fin k → List α :=
              fun r ↦ if r = idx then buckets r ++ [u] else buckets r
            distributeBuckets k hk rest ((j + 1) % k) buckets' := by
  ext xs j buckets
  cases xs <;> rfl

/-- Comparator on colors for `Alternate(S, Q)` sorting non-critical colors by non-increasing
cardinality in `S` (tie-broken by color index). -/
def colorCardOrder (I : CBPPInstance) (S : Finset I.CopyItem) (a b : Fin I.Q) : Prop :=
  (I.colorPart S b).card < (I.colorPart S a).card ∨
    ((I.colorPart S b).card = (I.colorPart S a).card ∧ a ≤ b)

theorem isTotal_colorCardOrder (I : CBPPInstance) (S : Finset I.CopyItem) :
    Std.Total (I.colorCardOrder S) := by
  refine ⟨fun a b ↦ ?_⟩
  rcases lt_trichotomy ((I.colorPart S b).card) ((I.colorPart S a).card) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a b with hab | hba
    · exact Or.inl (Or.inr ⟨h, hab⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
  · exact Or.inr (Or.inl h)

theorem isTrans_colorCardOrder (I : CBPPInstance) (S : Finset I.CopyItem) :
    IsTrans (Fin I.Q) (I.colorCardOrder S) := by
  refine ⟨fun a b c hab hbc ↦ ?_⟩
  rcases hab with h1 | ⟨h1e, h1l⟩ <;> rcases hbc with h2 | ⟨h2e, h2l⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (h2e ▸ h1)
  · exact Or.inl (h1e ▸ h2)
  · exact Or.inr ⟨h2e.trans h1e, le_trans h1l h2l⟩

theorem isAntisymm_colorCardOrder (I : CBPPInstance) (S : Finset I.CopyItem) :
    Std.Antisymm (I.colorCardOrder S) := by
  refine ⟨fun a b hab hba ↦ ?_⟩
  rcases hab with h1 | ⟨_, h1l⟩ <;> rcases hba with h2 | ⟨_, h2l⟩
  · omega
  · omega
  · omega
  · exact le_antisymm h1l h2l

/-- Explicit `Alternate(S, Q)` sequence construction: when `|S_{q^*}| > 0`, places the
`k = |S_{q^*}|` items of `S_{q^*}` one per bucket, orders the remaining items by non-increasing
color cardinality, cycles them round-robin across the `k` buckets, and concatenates the `k`
buckets in order. Returns `[]` when `S` is empty. -/
noncomputable def alternate (I : CBPPInstance) (S : Finset I.CopyItem) : List I.CopyItem := by
  classical
  let qStar := I.criticalColor S
  let sqStar := (I.colorPart S qStar).toList
  if hne : sqStar = [] then
    exact []
  else
    let k := sqStar.length
    have hk : 0 < k := List.length_pos_iff.2 hne
    let initBuckets : Fin k → List I.CopyItem := fun i ↦ [sqStar[i]]
    let _ : Std.Total (I.colorCardOrder S) := I.isTotal_colorCardOrder S
    let _ : IsTrans (Fin I.Q) (I.colorCardOrder S) := I.isTrans_colorCardOrder S
    let _ : Std.Antisymm (I.colorCardOrder S) := I.isAntisymm_colorCardOrder S
    let otherColors : List (Fin I.Q) :=
      (Finset.univ.erase qStar).sort (I.colorCardOrder S)
    let remaining : List I.CopyItem :=
      otherColors.flatMap fun q ↦ (I.colorPart S q).toList
    let finalBuckets := distributeBuckets k hk remaining 0 initBuckets
    exact (List.finRange k).flatMap finalBuckets

/-- Explicit specification of `distributeBuckets k hk xs j init r`: the bucket `r` receives `init r`
followed by every element `xs[idx]` whose index satisfies `(j + idx) % k = r.1`. -/
private lemma distributeBuckets_eq {α : Type*} (k : ℕ) (hk : 0 < k) :
    ∀ (xs : List α) (j : ℕ) (buckets : Fin k → List α) (r : Fin k),
      distributeBuckets k hk xs j buckets r =
        buckets r ++ ((List.finRange xs.length).filter
          fun idx ↦ (j + idx.1) % k = r.1).map (fun idx ↦ xs[idx])
  | [], _, _, _ => by simp [distributeBuckets]
  | u :: rest, j, buckets, r => by
      simp only [distributeBuckets]
      rw [distributeBuckets_eq k hk rest ((j + 1) % k)]
      have hsucc : ∀ idx : ℕ, ((j + 1) % k + idx) % k = (j + (idx + 1)) % k := by
        intro idx
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        ring_nf
      have hfilt :
          ((List.finRange (u :: rest).length).filter
            fun idx : Fin (u :: rest).length ↦ (j + idx.1) % k = r.1).map
              (fun idx ↦ (u :: rest)[idx]) =
            (if r = ⟨j % k, Nat.mod_lt _ hk⟩ then [u] else []) ++
              ((List.finRange rest.length).filter
                fun idx : Fin rest.length ↦ ((j + 1) % k + idx.1) % k = r.1).map
                  (fun idx ↦ rest[idx]) := by
        have hmap_fr :
            ((List.finRange (u :: rest).length).filter
              fun idx : Fin (u :: rest).length ↦ (j + idx.1) % k = r.1).map
                (fun idx ↦ (u :: rest)[idx]) =
            (((0 : Fin (rest.length + 1)) :: (List.finRange rest.length).map Fin.succ).filter
              fun idx : Fin (rest.length + 1) ↦ (j + idx.1) % k = r.1).map
                (fun idx ↦ (u :: rest)[idx.1]) := by
          simp only [List.length_cons]
          rw [List.finRange_succ]
          rfl
        rw [hmap_fr, List.filter_cons]
        simp only [Fin.val_zero, add_zero]
        have hif : decide (j % k = r.1) = decide (r = ⟨j % k, Nat.mod_lt _ hk⟩) := by
          by_cases h : r = ⟨j % k, Nat.mod_lt _ hk⟩
          · subst h; simp
          · have hneq : j % k ≠ r.1 := fun h1 ↦ h (Fin.ext h1.symm)
            simp [h, hneq]
        rw [hif]
        have htail :
            ((List.finRange rest.length).map Fin.succ).filter
              (fun idx : Fin (rest.length + 1) ↦ (j + idx.1) % k = r.1) =
              ((List.finRange rest.length).filter
                (fun idx : Fin rest.length ↦ ((j + 1) % k + idx.1) % k = r.1)).map Fin.succ := by
          rw [List.filter_map]
          congr 1
          refine List.filter_congr fun idx _ ↦ ?_
          simp only [Function.comp_apply, Fin.val_succ, hsucc idx.1]
        by_cases h : r = ⟨j % k, Nat.mod_lt _ hk⟩
        · subst h
          simp only [↓reduceIte, decide_true, List.map_cons, Fin.val_zero,
            List.getElem_cons_zero, htail, List.map_map, List.singleton_append]
          rfl
        · have hdec : decide (r = ⟨j % k, Nat.mod_lt _ hk⟩) = false := decide_eq_false h
          rw [hdec]
          simp only [h, ↓reduceIte, Bool.false_eq_true, List.nil_append, htail, List.map_map]
          rfl
      have hfilt' :
          (if r = ⟨j % k, Nat.mod_lt _ hk⟩ then buckets r ++ [u] else buckets r) ++
            ((List.finRange rest.length).filter
              fun idx : Fin rest.length ↦ ((j + 1) % k + idx.1) % k = r.1).map
                (fun idx ↦ rest[idx]) =
          buckets r ++
            ((if r = ⟨j % k, Nat.mod_lt _ hk⟩ then [u] else []) ++
              ((List.finRange rest.length).filter
                fun idx : Fin rest.length ↦ ((j + 1) % k + idx.1) % k = r.1).map
                  (fun idx ↦ rest[idx])) := by
        by_cases h : r = ⟨j % k, Nat.mod_lt _ hk⟩
        · simp [h, List.append_assoc]
        · simp [h]
      exact hfilt'.trans (congrArg (buckets r ++ ·) hfilt.symm)

private lemma perm_flatMap_distributeBuckets {α : Type*} (k : ℕ) (hk : 0 < k) :
    ∀ (xs : List α) (j : ℕ) (buckets : Fin k → List α),
      ((List.finRange k).flatMap (distributeBuckets k hk xs j buckets)).Perm
        (xs ++ (List.finRange k).flatMap buckets)
  | [], _, _ => by simp [distributeBuckets]
  | u :: rest, j, buckets => by
      simp only [distributeBuckets]
      have ih := perm_flatMap_distributeBuckets k hk rest ((j + 1) % k)
        (fun r ↦ if r = ⟨j % k, Nat.mod_lt _ hk⟩ then buckets r ++ [u] else buckets r)
      refine ih.trans ?_
      rw [List.cons_append]
      let idx : Fin k := ⟨j % k, Nat.mod_lt _ hk⟩
      have hperm :
          ((List.finRange k).flatMap fun r ↦
            if r = idx then buckets r ++ [u] else buckets r).Perm
            (u :: (List.finRange k).flatMap buckets) := by
        have hsplit : ∀ (l : List (Fin k)),
            idx ∈ l → l.Nodup →
              (l.flatMap fun r ↦ if r = idx then buckets r ++ [u] else buckets r).Perm
                (u :: l.flatMap buckets) := by
          intro l hmem hnd
          induction l with
          | nil => simp at hmem
          | cons a t ihl =>
            rw [List.flatMap_cons, List.flatMap_cons]
            rw [List.nodup_cons] at hnd
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · have hnot : ∀ b ∈ t,
                  (if b = idx then buckets b ++ [u] else buckets b) = buckets b := by
                intro b hb
                have hba : b ≠ idx := fun heq ↦ hnd.1 (heq ▸ hb)
                exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hba
              have heq_a : (if idx = idx then buckets idx ++ [u] else buckets idx) =
                  buckets idx ++ [u] :=
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h
              rw [heq_a, List.flatMap_congr hnot]
              change ((buckets idx ++ [u]) ++ t.flatMap buckets).Perm
                (u :: (buckets idx ++ t.flatMap buckets))
              rw [List.append_assoc, List.singleton_append]
              exact List.perm_middle
            · have hne : a ≠ idx := fun heq ↦ hnd.1 (heq ▸ hmem)
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
              exact ((ihl hmem hnd.2).append_left (buckets a)).trans List.perm_middle
        exact hsplit (List.finRange k) (List.mem_finRange idx) (List.nodup_finRange k)
      exact (hperm.append_left rest).trans List.perm_middle

private lemma flatMap_buckets_eq_of_isChain {α : Type*} {r : α → α → Prop} {k : ℕ}
    (buckets : Fin k → List α)
    (hb : ∀ i : Fin k, (buckets i).IsChain r)
    (hstep : ∀ (i j : Fin k), i.1 + 1 = j.1 →
      ∀ v ∈ (buckets i).getLast?, ∀ u ∈ (buckets j).head?, r v u)
    (hne : ∀ i : Fin k, buckets i ≠ []) :
    ((List.finRange k).flatMap buckets).IsChain r := by
  have haux : ∀ (l : List (Fin k)), l.IsChain (fun a b ↦ a.1 + 1 = b.1) →
      (l.flatMap buckets).IsChain r := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons]
      cases t with
      | nil => simpa using hb a
      | cons b t' =>
        have hstep_ab : a.1 + 1 = b.1 := (List.isChain_cons_cons.1 hl).1
        have ht_chain : (b :: t').IsChain (fun x y ↦ x.1 + 1 = y.1) :=
          (List.isChain_cons_cons.1 hl).2
        have iht := ih ht_chain
        refine List.IsChain.append (hb a) iht ?_
        intro x hx y hy
        have hx_last : x ∈ (buckets a).getLast? := by simpa using hx
        have hy_head : y ∈ (buckets b).head? := by
          rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (hne b)] at hy
          exact hy
        exact hstep a b hstep_ab x hx_last y hy_head
  refine haux (List.finRange k) ?_
  rw [List.isChain_iff_getElem]
  intro i hi
  simp [List.getElem_finRange]

private lemma colorPart_filter_eq {I : CBPPInstance} {S : Finset I.CopyItem}
    (q : Fin I.Q) {x : I.CopyItem} (hx : x ∈ (I.colorPart S q).toList) :
    I.copyColor x = q := by
  rw [Finset.mem_toList, mem_colorPart_iff] at hx
  exact hx.2

private lemma isChain_bucket_of_alternate {I : CBPPInstance} {S : Finset I.CopyItem}
    (qStar : Fin I.Q) (sqStar : List I.CopyItem)
    (hsq_mem : ∀ x ∈ sqStar, x ∈ I.colorPart S qStar)
    (hk : 0 < sqStar.length)
    (remaining : List I.CopyItem)
    (hrem_no_qStar : ∀ x ∈ remaining, I.copyColor x ≠ qStar)
    (hrem_span : ∀ (i j : ℕ) (hi : i < remaining.length) (hj : j < remaining.length),
      i < j → I.copyColor remaining[i] = I.copyColor remaining[j] →
        j - i < sqStar.length)
    (r : Fin sqStar.length) :
    (distributeBuckets sqStar.length hk remaining 0 (fun i ↦ [sqStar[i]]) r).IsChain
      (fun x y ↦ I.copyColor x ≠ I.copyColor y) := by
  rw [distributeBuckets_eq]
  let filt := (List.finRange remaining.length).filter
    fun idx : Fin remaining.length ↦ (0 + idx.1) % sqStar.length = r.1
  let tailList := filt.map fun idx ↦ remaining[idx]
  have htail_chain : tailList.IsChain (fun x y ↦ I.copyColor x ≠ I.copyColor y) := by
    rw [List.isChain_iff_getElem]
    intro p hp heq
    have hlt2 : p + 1 < filt.length := by simpa [tailList] using hp
    have hlt1 : p < filt.length := Nat.lt_of_succ_lt hlt2
    have hidx_sort : filt.Pairwise (· < ·) :=
      (List.pairwise_iff_getElem.2 fun a b _ hb hab ↦ by simpa using hab).filter _
    have hp_lt : filt[p] < filt[p + 1] :=
      (List.pairwise_iff_getElem.1 hidx_sort) p (p + 1) hlt1 hlt2 (Nat.lt_succ_self p)
    have hp_mod : filt[p].1 % sqStar.length = r.1 := by
      have hm := (List.mem_filter.1 (List.getElem_mem hlt1)).2
      simpa using hm
    have hp1_mod : filt[p + 1].1 % sqStar.length = r.1 := by
      have hm := (List.mem_filter.1 (List.getElem_mem hlt2)).2
      simpa using hm
    have hdvd : sqStar.length ∣ (filt[p + 1].1 - filt[p].1) := by
      have hmod : filt[p + 1].1 % sqStar.length = filt[p].1 % sqStar.length :=
        hp1_mod.trans hp_mod.symm
      rw [Nat.dvd_iff_mod_eq_zero]
      exact Nat.sub_mod_eq_zero_of_mod_eq hmod
    have hpos : 0 < filt[p + 1].1 - filt[p].1 := Nat.sub_pos_of_lt hp_lt
    have hk_le : sqStar.length ≤ filt[p + 1].1 - filt[p].1 := Nat.le_of_dvd hpos hdvd
    have hcol : I.copyColor remaining[filt[p].1] = I.copyColor remaining[filt[p + 1].1] := by
      simpa [tailList] using heq
    have hspan := hrem_span filt[p].1 filt[p + 1].1 filt[p].2 filt[p + 1].2 hp_lt hcol
    omega
  refine List.IsChain.append (List.isChain_singleton _) htail_chain ?_
  intro x hx y hy heq
  simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
  subst hx
  have hmem_y : y ∈ tailList := List.mem_of_mem_head? hy
  obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hmem_y
  have hcol_x : I.copyColor sqStar[r] = qStar :=
    (mem_colorPart_iff.1 (hsq_mem sqStar[r] (List.getElem_mem _))).2
  have hcol_y : I.copyColor remaining[idx] ≠ qStar := hrem_no_qStar _ (List.getElem_mem _)
  exact hcol_y (heq.symm.trans hcol_x)

/-- If `δ^S ≤ 1`, then `I.alternate S` yields a color-alternating permutation of `S`. -/
theorem sufficient_colorAlternating (I : CBPPInstance) (S : Finset I.CopyItem)
    (h : I.discrepancy S ≤ 1) :
    I.AdmitsColorAlternatingPerm S := by
  classical
  by_cases hSempty : S = ∅
  · subst hSempty
    refine ⟨[], List.nodup_nil, ?_, I.isColorAlternating_nil⟩
    simp
  have hSnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hSempty
  let qStar := I.criticalColor S
  let sqStar := (I.colorPart S qStar).toList
  have hsq_pos : 0 < sqStar.length := by
    rw [List.length_pos_iff, ne_eq, ← List.length_eq_zero_iff]
    intro h0
    have hcard0 : (I.colorPart S qStar).card = 0 := by
      simpa [sqStar] using h0
    have hall : ∀ q : Fin I.Q, (I.colorPart S q).card = 0 := fun q ↦ by
      have := I.card_colorPart_le_criticalColor S q
      change (I.colorPart S q).card ≤ (I.colorPart S qStar).card at this
      omega
    have hsum := I.sum_card_colorPart S
    simp only [hall, Finset.sum_const_zero] at hsum
    have := hSnonempty.card_pos
    omega
  have hne : sqStar ≠ [] := List.length_pos_iff.1 hsq_pos
  let k := sqStar.length
  let _ : Std.Total (I.colorCardOrder S) := I.isTotal_colorCardOrder S
  let _ : IsTrans (Fin I.Q) (I.colorCardOrder S) := I.isTrans_colorCardOrder S
  let _ : Std.Antisymm (I.colorCardOrder S) := I.isAntisymm_colorCardOrder S
  let otherColors : List (Fin I.Q) :=
    (Finset.univ.erase qStar).sort (I.colorCardOrder S)
  let remaining : List I.CopyItem :=
    otherColors.flatMap fun q ↦ (I.colorPart S q).toList
  let finalBuckets := distributeBuckets k hsq_pos remaining 0 (fun i ↦ [sqStar[i]])
  have halt_eq : I.alternate S = (List.finRange k).flatMap finalBuckets := by
    unfold alternate
    dsimp only
    split_ifs with hc
    · exact absurd hc hne
    · rfl
  have hinit_perm :
      ((List.finRange k).flatMap fun i ↦ [sqStar[i]]).Perm sqStar := by
    have hmap_eq : ((List.finRange k).flatMap fun i : Fin k ↦ [sqStar[i]]) =
        (List.finRange k).map fun i : Fin k ↦ sqStar[i] := by
      clear * -
      induction (List.finRange k) with
      | nil => simp
      | cons a t ih =>
        rw [List.flatMap_cons, List.map_cons, ih, List.singleton_append]
    rw [hmap_eq]
    simp [k]
  have hS_perm : (remaining ++ sqStar).Perm S.toList := by
    have hcard_disj : (sqStar ++ remaining).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.nodup_toList _, ?_, ?_⟩
      · refine List.nodup_flatMap.2 ⟨fun q _ ↦ Finset.nodup_toList _, ?_⟩
        refine List.Pairwise.imp ?_ (Finset.sort_nodup (Finset.univ.erase qStar)
          (I.colorCardOrder S))
        intro q₁ q₂ hne x hx₁ hx₂
        rw [Finset.mem_toList, mem_colorPart_iff] at hx₁ hx₂
        exact hne (hx₁.2.symm.trans hx₂.2)
      · intro x hx₁ y hy₂ rfl
        rw [Finset.mem_toList, mem_colorPart_iff] at hx₁
        rw [List.mem_flatMap] at hy₂
        obtain ⟨q, hq, hxq⟩ := hy₂
        rw [Finset.mem_sort, Finset.mem_erase] at hq
        rw [Finset.mem_toList, mem_colorPart_iff] at hxq
        exact hq.1 (hxq.2.symm.trans hx₁.2)
    have hrem_nd : remaining.Nodup := (List.nodup_append.1 hcard_disj).2.1
    have hnd_both : (remaining ++ sqStar).Nodup := by
      rw [List.nodup_append]
      exact ⟨hrem_nd, Finset.nodup_toList _, fun a ha b hb hab ↦
        (List.nodup_append.1 hcard_disj).2.2 b hb a ha hab.symm⟩
    refine (List.perm_ext_iff_of_nodup hnd_both S.nodup_toList).2 fun x ↦ ?_
    rw [List.mem_append, Finset.mem_toList, List.mem_flatMap, Finset.mem_toList,
      mem_colorPart_iff]
    constructor
    · rintro (⟨q, _, hxq⟩ | ⟨hxS, _⟩)
      · exact (mem_colorPart_iff.1 (Finset.mem_toList.1 hxq)).1
      · exact hxS
    · intro hxS
      by_cases hc : I.copyColor x = qStar
      · exact Or.inr ⟨hxS, hc⟩
      · refine Or.inl ⟨I.copyColor x, ?_, Finset.mem_toList.2 (mem_colorPart_iff.2 ⟨hxS, rfl⟩)⟩
        rw [Finset.mem_sort, Finset.mem_erase]
        exact ⟨hc, Finset.mem_univ _⟩
  have hperm : (I.alternate S).Perm S.toList := by
    rw [halt_eq]
    exact (perm_flatMap_distributeBuckets k hsq_pos remaining 0 _).trans
      ((List.Perm.append_left remaining hinit_perm).trans hS_perm)
  refine (I.admitsColorAlternatingPerm_iff_perm S).2 ⟨I.alternate S, hperm, ?_⟩
  rw [halt_eq, isColorAlternating_def]
  have hrem_no_qStar : ∀ x ∈ remaining, I.copyColor x ≠ qStar := by
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨q, hq, hxq⟩ := hx
    rw [Finset.mem_sort, Finset.mem_erase] at hq
    rw [Finset.mem_toList, mem_colorPart_iff] at hxq
    exact hxq.2 ▸ hq.1
  have hrem_span :
      ∀ (i j : ℕ) (hi : i < remaining.length) (hj : j < remaining.length),
        i < j → I.copyColor remaining[i] = I.copyColor remaining[j] → j - i < k := by
    intro i j hi hj hij hcol
    have hc_other : ∀ {q : Fin I.Q}, q ∈ otherColors →
        (I.colorPart S q).toList.length ≤ k := by
      intro q _
      simpa [k, sqStar, Finset.length_toList] using I.card_colorPart_le_criticalColor S q
    have hsorted : otherColors.Nodup :=
      Finset.sort_nodup (Finset.univ.erase qStar) (I.colorCardOrder S)
    have hblock : ∀ (l : List (Fin I.Q)), l.Nodup →
        (∀ q ∈ l, (I.colorPart S q).toList.length ≤ k) →
        (∀ q ∈ l, ∀ x ∈ (I.colorPart S q).toList, I.copyColor x = q) →
        ∀ (i j : ℕ) (hi : i < (l.flatMap fun q ↦ (I.colorPart S q).toList).length)
          (hj : j < (l.flatMap fun q ↦ (I.colorPart S q).toList).length),
          i < j →
          I.copyColor (l.flatMap fun q ↦ (I.colorPart S q).toList)[i] =
            I.copyColor (l.flatMap fun q ↦ (I.colorPart S q).toList)[j] →
          j - i < k := by
      intro l hnd hlen hcol_eq i j hi hj hij hcij
      induction l generalizing i j with
      | nil => simp at hi
      | cons q rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.flatMap_cons] at hi hj hcij ⊢
        set blk := (I.colorPart S q).toList
        set tail := rest.flatMap fun q' ↦ (I.colorPart S q').toList
        have hlen_blk : blk.length ≤ k := hlen q List.mem_cons_self
        have hblk_col : ∀ u ∈ blk, I.copyColor u = q := fun u hu ↦ hcol_eq q List.mem_cons_self u hu
        have htail_col : ∀ u ∈ tail, I.copyColor u ≠ q := by
          intro u hu hequ
          rw [List.mem_flatMap] at hu
          obtain ⟨q', hq', huq'⟩ := hu
          have hq'eq : I.copyColor u = q' := hcol_eq q' (List.mem_cons_of_mem q hq') u huq'
          exact hnd.1 (hequ ▸ hq'eq ▸ hq')
        by_cases hj_blk : j < blk.length
        · have hi_blk : i < blk.length := lt_trans hij hj_blk
          omega
        · have hj_ge : blk.length ≤ j := le_of_not_gt hj_blk
          have hj_tail : j - blk.length < tail.length := by
            rw [List.length_append] at hj; omega
          by_cases hi_blk : i < blk.length
          · rw [List.getElem_append_left hi_blk, List.getElem_append_right hj_ge] at hcij
            have hcol_i : I.copyColor blk[i] = q := hblk_col blk[i] (List.getElem_mem hi_blk)
            have hmem_j : tail[j - blk.length] ∈ tail := List.getElem_mem hj_tail
            exact absurd (hcol_i ▸ hcij.symm) (htail_col _ hmem_j)
          · have hi_ge : blk.length ≤ i := le_of_not_gt hi_blk
            rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge] at hcij
            have hi' : i - blk.length < tail.length := by
              rw [List.length_append] at hi; omega
            have hij' : i - blk.length < j - blk.length := by omega
            have hsub := ih hnd.2 (fun q' hq' ↦ hlen q' (List.mem_cons_of_mem q hq'))
              (fun q' hq' ↦ hcol_eq q' (List.mem_cons_of_mem q hq'))
              (i - blk.length) (j - blk.length) hi' hj_tail hij' hcij
            omega
    exact hblock otherColors hsorted (fun q hq ↦ hc_other hq)
      (fun q _ x hx ↦ colorPart_filter_eq q hx) i j hi hj hij hcol
  have hb_chain : ∀ r : Fin k,
      (finalBuckets r).IsChain (fun x y ↦ I.copyColor x ≠ I.copyColor y) :=
    isChain_bucket_of_alternate qStar sqStar
      (fun x hx ↦ Finset.mem_toList.1 hx) hsq_pos remaining hrem_no_qStar hrem_span
  have hne_buckets : ∀ r : Fin k, finalBuckets r ≠ [] := by
    intro r
    change distributeBuckets k hsq_pos remaining 0 (fun i ↦ [sqStar[i]]) r ≠ []
    rw [distributeBuckets_eq]
    exact List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
  have hrem_ge : k - 1 ≤ remaining.length := by
    have hdisj_card : remaining.length + k = S.card := by
      have hlen_p := hS_perm.length_eq
      rw [List.length_append, Finset.length_toList] at hlen_p
      simpa [k, sqStar, Finset.length_toList] using hlen_p
    have hk_eq : k = (I.colorPart S qStar).card := by simp [k, sqStar]
    have hdisc := I.discrepancy_eq_two_mul_criticalColor_sub S
    have h2 : 2 * ((I.colorPart S qStar).card : ℤ) - (S.card : ℤ) ≤ 1 := by
      rw [← hdisc]
      exact h
    omega
  refine flatMap_buckets_eq_of_isChain finalBuckets hb_chain ?_ hne_buckets
  intro a b hab v hv u hu
  change u ∈ (distributeBuckets k hsq_pos remaining 0 (fun i ↦ [sqStar[i]]) b).head? at hu
  rw [distributeBuckets_eq] at hu
  simp only [List.head?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.head?_cons,
    Option.mem_some_iff] at hu
  subst hu
  have hcol_u : I.copyColor sqStar[b] = qStar :=
    (mem_colorPart_iff.1 (Finset.mem_toList.1 (List.getElem_mem _))).2
  change v ∈ (distributeBuckets k hsq_pos remaining 0 (fun i ↦ [sqStar[i]]) a).getLast? at hv
  rw [distributeBuckets_eq] at hv
  have ha_lt_rem : a.1 < remaining.length := by
    have hb_lt : b.1 < k := b.2
    omega
  set filtA := (List.finRange remaining.length).filter
    fun idx : Fin remaining.length ↦ (0 + idx.1) % k = a.1
  have hfiltA_ne : filtA ≠ [] := by
    intro hnil
    have hmem : (⟨a.1, ha_lt_rem⟩ : Fin remaining.length) ∈ filtA :=
      List.mem_filter.2 ⟨List.mem_finRange _, by simp [Nat.mod_eq_of_lt a.2]⟩
    rw [hnil] at hmem
    simp at hmem
  have htailA_ne : (filtA.map fun idx ↦ remaining[idx]) ≠ [] := by
    simp [hfiltA_ne]
  rw [List.getLast?_append_of_ne_nil _ htailA_ne] at hv
  have hv_mem : v ∈ filtA.map fun idx ↦ remaining[idx] := List.mem_of_mem_getLast? hv
  obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hv_mem
  have hcol_v : I.copyColor remaining[idx] ≠ qStar :=
    hrem_no_qStar _ (List.getElem_mem _)
  exact fun heq ↦ hcol_v (heq.trans hcol_u)

/-- Equivalence of admitting a color-alternating permutation, `|S_{q^*}| ≤ ⌈|S|/2⌉`, and
`δ^S ≤ 1`, for any subset `S ⊆ I'`. -/
theorem colorAlternating_iff_tfae (I : CBPPInstance) (S : Finset I.CopyItem) :
    List.TFAE
      [ I.AdmitsColorAlternatingPerm S
      , (I.colorPart S (I.criticalColor S)).card ≤ (S.card + 1) / 2
      , I.discrepancy S ≤ 1 ] := by
  tfae_have 1 → 2 := I.necessary_colorAlternating S
  tfae_have 2 → 3 := I.delta_le_one_of_card_le S
  tfae_have 3 → 1 := I.sufficient_colorAlternating S
  tfae_finish

/-- A bin `B ⊆ I'` with total length at most `L` is CBPP-feasible iff `|B_{q^*}| ≤ ⌈|B|/2⌉`
iff `δ^B ≤ 1`. -/
theorem isFeasibleBin_iff_tfae (I : CBPPInstance) (B : Finset I.CopyItem)
    (hlen : I.binLength B ≤ I.L) :
    List.TFAE
      [ I.IsFeasibleBin B
      , (I.colorPart B (I.criticalColor B)).card ≤ (B.card + 1) / 2
      , I.discrepancy B ≤ 1 ] := by
  have h1 : I.IsFeasibleBin B ↔ I.AdmitsColorAlternatingPerm B := by
    simp [isFeasibleBin_def, hlen]
  have htfae := I.colorAlternating_iff_tfae B
  tfae_have 1 → 2 := fun hB ↦ (htfae.out 1 2).1 (h1.1 hB)
  tfae_have 2 → 3 := fun hB ↦ (htfae.out 2 3).1 hB
  tfae_have 3 → 1 := fun hB ↦ h1.2 ((htfae.out 3 1).1 hB)
  tfae_finish

/-- A subset `S ⊆ I'` with `∑_{u ∈ S} l_u ≤ L` has a permutation forming a valid packing pattern
iff `δ^S ≤ 1`. -/
theorem exists_isPackingPattern_of_finset_iff (I : CBPPInstance) (S : Finset I.CopyItem)
    (hlen : I.binLength S ≤ I.L) :
    (∃ P : List I.CopyItem, P.Perm S.toList ∧ I.IsPackingPattern P) ↔
      I.discrepancy S ≤ 1 := by
  have hperm_iff : (∃ P : List I.CopyItem, P.Perm S.toList ∧ I.IsPackingPattern P) ↔
      I.AdmitsColorAlternatingPerm S := by
    rw [admitsColorAlternatingPerm_iff_perm]
    constructor
    · rintro ⟨P, hP, hpat⟩
      exact ⟨P, hP, hpat.2.2⟩
    · rintro ⟨P, hP, halt⟩
      refine ⟨P, hP, hP.nodup_iff.2 S.nodup_toList, ?_, halt⟩
      have hmap : (P.map I.copyLen).sum = I.binLength S := by
        rw [binLength_def, ← List.sum_toFinset _ (hP.nodup_iff.2 S.nodup_toList)]
        congr 1
        ext x
        simpa [Finset.mem_toList] using hP.mem_iff (a := x)
      rw [hmap]
      exact hlen
  exact hperm_iff.trans ((I.colorAlternating_iff_tfae S).out 1 3)

end CBPPInstance

/-! ### Benchmark example (`example1`) -/

/-- The illustrative CBPP instance with capacity `L = 8`, `Q = 3` colors, `m = 4` item types
with lengths `[4, 3, 3, 2]`, demands `[2, 1, 1, 1]`, and colors `[0, 1, 2, 2]`. -/
@[expose]
def example1 : CBPPInstance where
  L := 8
  L_pos := by decide
  Q := 3
  Q_ge_two := by decide
  m := 4
  len := ![4, 3, 3, 2]
  len_pos := by intro u; fin_cases u <;> decide
  demand := ![2, 1, 1, 1]
  demand_pos := by intro u; fin_cases u <;> decide
  color := ![0, 1, 2, 2]
  unique_len_color := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

@[simp]
theorem example1_L : example1.L = 8 := rfl

@[simp]
theorem example1_Q : example1.Q = 3 := rfl

@[simp]
theorem example1_m : example1.m = 4 := rfl

@[simp]
theorem example1_len (u : Fin 4) : example1.len u = ![4, 3, 3, 2] u := rfl

@[simp]
theorem example1_demand (u : Fin 4) : example1.demand u = ![2, 1, 1, 1] u := rfl

@[simp]
theorem example1_color (u : Fin 4) : example1.color u = ![0, 1, 2, 2] u := rfl

end Papers.arxiv_2305_15291
