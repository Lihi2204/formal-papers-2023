module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah E. Burson, Hayan Nam, Simone
   Sisneros-Thiry, "On integer partitions corresponding to numerical semigroups",
   arXiv:2302.08391, https://arxiv.org/abs/2302.08391. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.BetaSet
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

/-!
# Numerical Sets, Keith–Nath Bijection, and Semigroup Partition Statistics

This module establishes the foundational definitions and basic lemmas connecting numerical sets,
numerical semigroups (`AddSubmonoid.IsNumericalSemigroup`), and integer partitions (`Nat.Partition`)
via the Keith–Nath bijection.

## Main declarations

- `Papers.arxiv_2302_08391.IsNumericalSet`, `Papers.arxiv_2302_08391.NumericalSet`:
  cofinite subsets of `ℕ` containing `0`.
- `Papers.arxiv_2302_08391.numSet`, `Papers.arxiv_2302_08391.keithNathEquiv`:
  the numerical set `S_p` associated to a partition `p` via its first-column hook `β`-set, and
  the canonical bijection between `(Σ n : ℕ, n.Partition)` and `NumericalSet`.
- `Papers.arxiv_2302_08391.IsNumSemigroupPartition`, `Papers.arxiv_2302_08391.numSemigroup`:
  partitions corresponding to numerical semigroups and the induced `AddSubmonoid ℕ`.
- `Papers.arxiv_2302_08391.genus`, `Papers.arxiv_2302_08391.mult`,
  `Papers.arxiv_2302_08391.frob`, `Papers.arxiv_2302_08391.frobInt`:
  the genus, multiplicity, and Frobenius number of `S_p`, proved equal to the number of parts,
  `parts.count 1 + 1`, and the largest hook length of `p` (for positive size).
- `Papers.arxiv_2302_08391.one_mem_parts_of_isNumSemigroupPartition`,
  `Papers.arxiv_2302_08391.isNumSemigroupPartition_of_frob_lt_two_mul_mult`,
  `Papers.arxiv_2302_08391.rowLen_sub_succ_lt_mult`:
  basic structural properties of numerical semigroup partitions.
- `Papers.arxiv_2302_08391.PGSet`, `Papers.arxiv_2302_08391.PG`,
  `Papers.arxiv_2302_08391.PFSet`, `Papers.arxiv_2302_08391.PF`,
  `Papers.arxiv_2302_08391.PMSet`, `Papers.arxiv_2302_08391.PM`,
  `Papers.arxiv_2302_08391.partCount`, `Papers.arxiv_2302_08391.noOnesSet`,
  `Papers.arxiv_2302_08391.pBar`, `Papers.arxiv_2302_08391.boxedSet`,
  `Papers.arxiv_2302_08391.bCount`, `Papers.arxiv_2302_08391.setA`,
  `Papers.arxiv_2302_08391.aCount`, `Papers.arxiv_2302_08391.setABar`,
  `Papers.arxiv_2302_08391.aBarCount`, `Papers.arxiv_2302_08391.partGeLargestCount`,
  `Papers.arxiv_2302_08391.PMDistSet`, `Papers.arxiv_2302_08391.PMDist`:
  counting functions and auxiliary partition sets used across the paper.

## Source correspondence

- `main.tex` (`sec:Preliminaries`, `sec:relationship`):
  numerical sets, numerical semigroups, Keith–Nath bijection, invariants `g`, `f`, `m`,
  counting sets and functions, and preliminary observations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_08391

/-! ### Numerical sets and the Keith–Nath bijection -/

/-- A subset `S : Set ℕ` is a **numerical set** if `0 ∈ S` and its complement is finite. -/
def IsNumericalSet (S : Set ℕ) : Prop := 0 ∈ S ∧ Sᶜ.Finite

/-- Definitional characterization of `IsNumericalSet`. -/
theorem isNumericalSet_def (S : Set ℕ) : IsNumericalSet S ↔ 0 ∈ S ∧ Sᶜ.Finite := Iff.rfl

/-- The subtype of numerical sets in `ℕ`. -/
abbrev NumericalSet : Type := {S : Set ℕ // IsNumericalSet S}

/-- Every numerical semigroup gives a numerical set. -/
theorem addSubmonoid_isNumericalSet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : IsNumericalSet (S : Set ℕ) :=
  ⟨S.zero_mem, (AddSubmonoid.isNumericalSemigroup_def S).mp hS⟩

/-- The numerical set `S_p` associated to an integer partition `p` under the Keith–Nath
bijection: its gap set is `p.betaSet`, the set of first-column hook lengths of `p`. -/
def numSet {n : ℕ} (p : n.Partition) : Set ℕ :=
  ((p.betaSet : Set ℕ))ᶜ

/-- Definitional formula for `numSet`. -/
theorem numSet_def {n : ℕ} (p : n.Partition) : numSet p = ((p.betaSet : Set ℕ))ᶜ := rfl

/-- An integer belongs to `numSet p` if and only if it is not in `p.betaSet`. -/
@[simp, grind =]
theorem mem_numSet_iff {n : ℕ} {p : n.Partition} {k : ℕ} :
    k ∈ numSet p ↔ k ∉ p.betaSet := Iff.rfl

/-- Zero always belongs to `numSet p`. -/
theorem zero_mem_numSet {n : ℕ} (p : n.Partition) : 0 ∈ numSet p := by
  simp only [mem_numSet_iff, Nat.Partition.betaSet_def]
  exact YoungDiagram.zero_notMem_betaSet (YoungDiagram.ofPartition p)

/-- The set `numSet p` is a numerical set. -/
theorem isNumericalSet_numSet {n : ℕ} (p : n.Partition) : IsNumericalSet (numSet p) :=
  ⟨zero_mem_numSet p, by simp [numSet_def]⟩

private theorem shapePartition_heq {μ ν : YoungDiagram} (h : μ = ν) :
    HEq (TauCeti.shapePartition μ) (TauCeti.shapePartition ν) := by
  subst h; rfl

private theorem shapePartition_ofPartition_heq {n : ℕ} (p : n.Partition) :
    HEq (TauCeti.shapePartition (YoungDiagram.ofPartition p)) p := by
  have hcard : (YoungDiagram.ofPartition p).card = n := YoungDiagram.card_ofPartition p
  have heq : Equiv.cast (congrArg Nat.Partition hcard)
      (TauCeti.shapePartition (YoungDiagram.ofPartition p)) = p := by
    apply Nat.Partition.ext
    rw [TauCeti.parts_equivCast hcard]
    simp
  exact (cast_heq (congrArg Nat.Partition hcard)
    (TauCeti.shapePartition (YoungDiagram.ofPartition p))).symm.trans (heq_of_eq heq)

/-- The **Keith–Nath bijection** between all integer partitions `Σ n : ℕ, n.Partition` and
numerical sets `NumericalSet`, mapping `⟨n, p⟩` to `numSet p`. -/
noncomputable def keithNathEquiv : (Σ n : ℕ, n.Partition) ≃ NumericalSet where
  toFun p := ⟨numSet p.2, isNumericalSet_numSet p.2⟩
  invFun S :=
    let B := S.2.2.toFinset
    ⟨(YoungDiagram.ofBetaSet B).card, TauCeti.shapePartition (YoungDiagram.ofBetaSet B)⟩
  left_inv x := by
    rcases x with ⟨n, p⟩
    have hB : (isNumericalSet_numSet p).2.toFinset = p.betaSet := by
      ext y
      simp [numSet_def]
    have hYD : YoungDiagram.ofBetaSet (isNumericalSet_numSet p).2.toFinset =
        YoungDiagram.ofPartition p := by
      rw [hB, Nat.Partition.betaSet_def, YoungDiagram.ofBetaSet_betaSet]
    have hcard : (YoungDiagram.ofBetaSet (isNumericalSet_numSet p).2.toFinset).card = n := by
      rw [hYD, YoungDiagram.card_ofPartition]
    refine Sigma.ext hcard ?_
    have h1 : HEq
        (TauCeti.shapePartition (YoungDiagram.ofBetaSet (isNumericalSet_numSet p).2.toFinset))
        (TauCeti.shapePartition (YoungDiagram.ofPartition p)) := shapePartition_heq hYD
    exact h1.trans (shapePartition_ofPartition_heq p)
  right_inv S := by
    rcases S with ⟨S, hS0, hSfin⟩
    refine Subtype.ext ?_
    have hpos : ∀ x ∈ hSfin.toFinset, 0 < x := by
      intro x hx
      rw [Set.Finite.mem_toFinset, Set.mem_compl_iff] at hx
      exact Nat.pos_of_ne_zero fun h0 ↦ hx (h0 ▸ hS0)
    ext x
    simp only [numSet_def, Set.mem_compl_iff, Finset.mem_coe, Nat.Partition.betaSet_def,
      TauCeti.ofPartition_shapePartition, YoungDiagram.betaSet_ofBetaSet hpos,
      Set.Finite.mem_toFinset, not_not]

/-- Forward evaluation of `keithNathEquiv`. -/
@[simp]
theorem keithNathEquiv_apply (p : Σ n : ℕ, n.Partition) :
    (keithNathEquiv p : Set ℕ) = numSet p.2 := rfl

/-! ### Partitions corresponding to numerical semigroups -/

/-- A partition `p` corresponds to a numerical semigroup if `numSet p` is closed under addition. -/
def IsNumSemigroupPartition {n : ℕ} (p : n.Partition) : Prop :=
  ∀ x ∈ numSet p, ∀ y ∈ numSet p, x + y ∈ numSet p

/-- Definitional characterization of `IsNumSemigroupPartition`. -/
theorem isNumSemigroupPartition_def {n : ℕ} (p : n.Partition) :
    IsNumSemigroupPartition p ↔ ∀ x ∈ numSet p, ∀ y ∈ numSet p, x + y ∈ numSet p := Iff.rfl

/-- Characterization of `IsNumSemigroupPartition` directly via `p.betaSet`. -/
theorem isNumSemigroupPartition_iff_betaSet {n : ℕ} (p : n.Partition) :
    IsNumSemigroupPartition p ↔ ∀ x ∉ p.betaSet, ∀ y ∉ p.betaSet, x + y ∉ p.betaSet := by
  simp [isNumSemigroupPartition_def]

/-- The additive submonoid `AddSubmonoid ℕ` determined by a numerical semigroup partition. -/
def numSemigroup {n : ℕ} (p : n.Partition) (h : IsNumSemigroupPartition p) :
    AddSubmonoid ℕ where
  carrier := numSet p
  zero_mem' := zero_mem_numSet p
  add_mem' hx hy := h _ hx _ hy

/-- The carrier of `numSemigroup p h` is `numSet p`. -/
@[simp]
theorem coe_numSemigroup {n : ℕ} (p : n.Partition) (h : IsNumSemigroupPartition p) :
    ((numSemigroup p h : AddSubmonoid ℕ) : Set ℕ) = numSet p := rfl

/-- `numSemigroup p h` satisfies `AddSubmonoid.IsNumericalSemigroup`. -/
theorem isNumericalSemigroup_numSemigroup {n : ℕ} (p : n.Partition)
    (h : IsNumSemigroupPartition p) : (numSemigroup p h).IsNumericalSemigroup :=
  (AddSubmonoid.isNumericalSemigroup_def _).mpr (isNumericalSet_numSet p).2

/-- A partition corresponds to a numerical semigroup if and only if `numSet p` is the underlying
set of an `AddSubmonoid ℕ` satisfying `AddSubmonoid.IsNumericalSemigroup`. -/
theorem isNumSemigroupPartition_iff_exists_addSubmonoid {n : ℕ} (p : n.Partition) :
    IsNumSemigroupPartition p ↔
      ∃ S : AddSubmonoid ℕ, S.IsNumericalSemigroup ∧ (S : Set ℕ) = numSet p := by
  refine ⟨fun h ↦ ⟨numSemigroup p h, isNumericalSemigroup_numSemigroup p h, rfl⟩, ?_⟩
  rintro ⟨S, _, hS⟩ x hx y hy
  rw [← hS] at hx hy ⊢
  exact S.add_mem hx hy

/-- Every `AddSubmonoid ℕ` that is a numerical semigroup arises from a unique partition under
`keithNathEquiv`. -/
theorem existsUnique_partition_of_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ∃! p : Σ n : ℕ, n.Partition, IsNumSemigroupPartition p.2 ∧ (S : Set ℕ) = numSet p.2 := by
  refine ⟨keithNathEquiv.symm ⟨S, addSubmonoid_isNumericalSet hS⟩, ?_, ?_⟩
  · have heq : numSet (keithNathEquiv.symm ⟨S, addSubmonoid_isNumericalSet hS⟩).2 =
        (S : Set ℕ) :=
      congrArg (fun s : NumericalSet ↦ (s : Set ℕ))
        (keithNathEquiv.apply_symm_apply ⟨S, addSubmonoid_isNumericalSet hS⟩)
    refine ⟨fun x hx y hy ↦ ?_, heq.symm⟩
    rw [heq] at hx hy ⊢
    exact S.add_mem hx hy
  · rintro q ⟨_, hq⟩
    apply keithNathEquiv.injective
    rw [keithNathEquiv.apply_symm_apply]
    exact Subtype.ext hq.symm

/-! ### Invariants of `S_p`: genus, multiplicity, and Frobenius number -/

/-- The genus `g_p` of the numerical set `S_p`, equal to the number of parts of `p`. -/
def genus {n : ℕ} (p : n.Partition) : ℕ := p.parts.card

/-- Definitional formula for `genus`. -/
theorem genus_def {n : ℕ} (p : n.Partition) : genus p = p.parts.card := rfl

/-- The genus `genus p` equals the cardinality of the gap set `p.betaSet`. -/
@[simp]
theorem genus_eq_card_betaSet {n : ℕ} (p : n.Partition) :
    genus p = p.betaSet.card := by
  rw [genus_def, Nat.Partition.card_betaSet]

/-- For a numerical semigroup partition, `genus p` equals `(numSemigroup p h).numericalGenus`. -/
theorem genus_eq_numericalGenus {n : ℕ} (p : n.Partition) (h : IsNumSemigroupPartition p) :
    genus p = (numSemigroup p h).numericalGenus := by
  have hgaps : (numSemigroup p h).numericalGaps = (p.betaSet : Set ℕ) := by
    ext x
    rw [AddSubmonoid.mem_numericalGaps]
    change x ∉ (numSemigroup p h : Set ℕ) ↔ x ∈ p.betaSet
    rw [coe_numSemigroup, mem_numSet_iff, not_not]
  rw [AddSubmonoid.numericalGenus_def, hgaps, Set.ncard_coe_finset, genus_eq_card_betaSet]

/-- The multiplicity `m_p` of `S_p`, equal to `p.parts.count 1 + 1`. -/
def mult {n : ℕ} (p : n.Partition) : ℕ := p.parts.count 1 + 1

/-- Definitional formula for `mult`. -/
theorem mult_def {n : ℕ} (p : n.Partition) : mult p = p.parts.count 1 + 1 := rfl

/-- The multiplicity of `S_p` is always positive. -/
theorem mult_pos {n : ℕ} (p : n.Partition) : 0 < mult p := Nat.succ_pos _

/-- The number of parts of size `1` is `mult p - 1`. -/
theorem count_one_eq_mult_sub_one {n : ℕ} (p : n.Partition) :
    p.parts.count 1 = mult p - 1 := by
  rw [mult_def, Nat.add_sub_cancel]

/-- The Frobenius number `f_p` of `S_p` as a natural number (specifically the largest hook length
`(YoungDiagram.ofPartition p).hookLength (0, 0)` when `0 < n`, and `0` when `n = 0`). -/
def frob {n : ℕ} (p : n.Partition) : ℕ :=
  if n = 0 then 0 else (YoungDiagram.ofPartition p).hookLength (0, 0)

/-- The integer-valued Frobenius number `f_p` of `S_p`, taking `-1` for the empty partition
(corresponding to `S = ℕ`) and `(p.frob : ℤ)` for `n > 0`. -/
def frobInt {n : ℕ} (p : n.Partition) : ℤ :=
  if n = 0 then -1 else ((YoungDiagram.ofPartition p).hookLength (0, 0) : ℤ)

/-- For `0 < n`, `frob p` is `(YoungDiagram.ofPartition p).hookLength (0, 0)`. -/
@[simp]
theorem frob_of_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    frob p = (YoungDiagram.ofPartition p).hookLength (0, 0) := by
  unfold frob
  split_ifs with h
  · exact absurd h hn.ne'
  · rfl

/-- For `n = 0`, `frob p = 0`. -/
@[simp]
theorem frob_zero (p : Nat.Partition 0) : frob p = 0 := rfl

/-- For `0 < n`, `frobInt p = (frob p : ℤ)`. -/
@[simp]
theorem frobInt_of_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    frobInt p = (frob p : ℤ) := by
  simp [frobInt, frob, hn.ne']

/-- For `n = 0`, `frobInt p = -1`. -/
@[simp]
theorem frobInt_zero (p : Nat.Partition 0) : frobInt p = -1 := rfl

private theorem rowLen_ofPartition_eq_one_iff {n i : ℕ} (p : n.Partition)
    (hi : i < p.parts.card) :
    (YoungDiagram.ofPartition p).rowLen i = 1 ↔ p.parts.card - p.parts.count 1 ≤ i := by
  set μ := YoungDiagram.ofPartition p
  have hcol : μ.colLen 0 = p.parts.card := YoungDiagram.colLen_zero_ofPartition p
  have hcol1 : μ.colLen 1 = p.parts.card - p.parts.count 1 := by
    rw [YoungDiagram.colLen_ofPartition]
    have hsplit : p.parts.card =
        (p.parts.filter (1 < ·)).card + (p.parts.filter (¬ 1 < ·)).card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hones : p.parts.filter (¬ 1 < ·) = Multiset.replicate (p.parts.count 1) 1 := by
      ext k
      by_cases hk : k = 1
      · subst hk; simp
      · have hzero : k ≠ 1 → k ∉ p.parts ∨ 1 < k := by
          intro hne
          by_cases hm : k ∈ p.parts
          · exact Or.inr (Nat.lt_of_le_of_ne (p.parts_pos hm) (Ne.symm hne))
          · exact Or.inl hm
        rcases hzero hk with hm | hlt
        · simp [hm, Multiset.mem_replicate, hk]
        · simp [hlt.not_ge, Multiset.mem_replicate, hk]
    rw [hones, Multiset.card_replicate] at hsplit
    omega
  rw [← hcol] at hi
  have hpos : 0 < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr hi)
  have hlt2 : μ.rowLen i = 1 ↔ ¬ (i, 1) ∈ μ := by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    omega
  rw [hlt2, YoungDiagram.mem_iff_lt_colLen, hcol1, not_lt]

/-- Every positive integer `k < mult p` belongs to `p.betaSet` (and hence is a gap of `S_p`). -/
theorem mem_betaSet_of_lt_mult {n : ℕ} (p : n.Partition) {k : ℕ} (hk0 : 0 < k)
    (hk : k < mult p) : k ∈ p.betaSet := by
  set μ := YoungDiagram.ofPartition p
  have hcnt : p.parts.count 1 ≤ p.parts.card := Multiset.count_le_card 1 p.parts
  have hk_le : k ≤ p.parts.count 1 := by rw [mult_def] at hk; omega
  let i := p.parts.card - k
  have hi_ge : p.parts.card - p.parts.count 1 ≤ i := by omega
  have hi_lt : i < p.parts.card := by omega
  have hi_col : i < μ.colLen 0 := by rwa [YoungDiagram.colLen_zero_ofPartition]
  have hrow1 : μ.rowLen i = 1 := (rowLen_ofPartition_eq_one_iff p hi_lt).mpr hi_ge
  have hhook : μ.firstColHook i = k := by
    rw [YoungDiagram.firstColHook_eq_rowLen_add hi_col, YoungDiagram.colLen_zero_ofPartition, hrow1]
    omega
  rw [Nat.Partition.betaSet_def, ← hhook]
  exact YoungDiagram.firstColHook_mem_betaSet hi_col

/-- The multiplicity `mult p` belongs to `numSet p`. -/
theorem mult_mem_numSet {n : ℕ} (p : n.Partition) : mult p ∈ numSet p := by
  rw [mem_numSet_iff, Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff]
  rintro ⟨i, hi, heq⟩
  have hi_lt : i < p.parts.card := by rwa [← YoungDiagram.colLen_zero_ofPartition]
  rw [YoungDiagram.firstColHook_eq_rowLen_add hi, YoungDiagram.colLen_zero_ofPartition] at heq
  by_cases hle : p.parts.card - p.parts.count 1 ≤ i
  · have hrow1 := (rowLen_ofPartition_eq_one_iff p hi_lt).mpr hle
    rw [hrow1, mult_def] at heq
    omega
  · have hnot : ¬ (YoungDiagram.ofPartition p).rowLen i = 1 :=
      mt (rowLen_ofPartition_eq_one_iff p hi_lt).mp hle
    have hpos : 0 < (YoungDiagram.ofPartition p).rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    rw [mult_def] at heq
    omega

/-- `mult p` is the smallest positive integer in `numSet p`. -/
theorem mult_le_of_mem_numSet {n : ℕ} (p : n.Partition) {k : ℕ} (hk0 : 0 < k)
    (hk : k ∈ numSet p) : mult p ≤ k := by
  by_contra! hlt
  exact hk (mem_betaSet_of_lt_mult p hk0 hlt)

/-- For a numerical semigroup partition, `mult p = (numSemigroup p h).numericalMultiplicity`. -/
theorem mult_eq_numericalMultiplicity {n : ℕ} (p : n.Partition)
    (h : IsNumSemigroupPartition p) :
    mult p = (numSemigroup p h).numericalMultiplicity := by
  have hns := isNumericalSemigroup_numSemigroup p h
  apply le_antisymm
  · exact mult_le_of_mem_numSet p (AddSubmonoid.numericalMultiplicity_pos hns)
      (AddSubmonoid.numericalMultiplicity_mem hns)
  · exact AddSubmonoid.numericalMultiplicity_le (mult_mem_numSet p) (mult_pos p)

/-- Every element of `p.betaSet` is at most `frob p`. -/
theorem le_frob_of_mem_betaSet {n : ℕ} (p : n.Partition) {h : ℕ} (hh : h ∈ p.betaSet) :
    h ≤ frob p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hh
  · rw [frob_of_pos hn]
    rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff] at hh
    rcases hh with ⟨i, hi, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact le_rfl
    · exact (YoungDiagram.firstColHook_lt_firstColHook hi0 hi).le

/-- When `0 < n`, `frob p ∈ p.betaSet` (and hence `frob p ∉ numSet p`). -/
theorem frob_mem_betaSet {n : ℕ} (hn : 0 < n) (p : n.Partition) : frob p ∈ p.betaSet := by
  rw [frob_of_pos hn, Nat.Partition.betaSet_def]
  have hcol : 0 < (YoungDiagram.ofPartition p).colLen 0 := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    by_contra! h0
    have hparts0 : p.parts = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp h0)
    have hsum := p.parts_sum
    rw [hparts0, Multiset.sum_zero] at hsum
    omega
  exact YoungDiagram.firstColHook_mem_betaSet hcol

/-- When `0 < n`, `frob p` is positive. -/
theorem frob_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) : 0 < frob p := by
  rw [frob_of_pos hn]
  exact (YoungDiagram.ofPartition p).hookLength_pos (0, 0)

/-- When `0 < n`, `frob p` is at most `n`. -/
theorem frob_le {n : ℕ} (hn : 0 < n) (p : n.Partition) : frob p ≤ n := by
  rw [frob_of_pos hn]
  have hmem : (0, 0) ∈ YoungDiagram.ofPartition p := by
    rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.colLen_zero_ofPartition]
    by_contra! h0
    have hparts0 : p.parts = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp h0)
    have hsum := p.parts_sum
    rw [hparts0, Multiset.sum_zero] at hsum
    omega
  simpa using YoungDiagram.hookLength_le_card hmem

/-- Every natural number strictly greater than `frobInt p` belongs to `numSet p`. -/
theorem mem_numSet_of_frobInt_lt {n : ℕ} (p : n.Partition) {k : ℕ} (hk : frobInt p < k) :
    k ∈ numSet p := by
  rw [mem_numSet_iff]
  intro hmem
  have hle := le_frob_of_mem_betaSet p hmem
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hmem
  · rw [frobInt_of_pos hn] at hk
    omega

/-- Every natural number strictly greater than `frob p` belongs to `numSet p`. -/
theorem mem_numSet_of_frob_lt {n : ℕ} (p : n.Partition) {k : ℕ} (hk : frob p < k) :
    k ∈ numSet p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact mem_numSet_of_frobInt_lt p (by simp; omega)
  · exact mem_numSet_of_frobInt_lt p (by rw [frobInt_of_pos hn]; omega)

/-- For a numerical semigroup partition, `frobInt p = (numSemigroup p h).numericalFrobenius`. -/
theorem frobInt_eq_numericalFrobenius {n : ℕ} (p : n.Partition)
    (h : IsNumSemigroupPartition p) :
    frobInt p = (numSemigroup p h).numericalFrobenius := by
  have hns := isNumericalSemigroup_numSemigroup p h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [frobInt_zero]
    symm
    rw [AddSubmonoid.numericalFrobenius_eq_neg_one_iff hns, SetLike.ext'_iff]
    ext k
    simp [numSet_def]
  · rw [frobInt_of_pos hn]
    symm
    rw [AddSubmonoid.numericalFrobenius_eq_natCast_iff]
    refine ⟨?_, fun k hk ↦ mem_numSet_of_frob_lt p hk⟩
    change frob p ∉ numSet p
    rw [mem_numSet_iff, not_not]
    exact frob_mem_betaSet hn p

/-- For `0 < n`, `frob p = p.largestPart + p.parts.card - 1`. -/
theorem frob_eq_largestPart_add_card_sub_one {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    frob p = p.largestPart + p.parts.card - 1 := by
  have hrow : 0 < (YoungDiagram.ofPartition p).rowLen 0 := by
    rw [← Nat.Partition.largestPart_eq_rowLen_zero]
    exact Nat.Partition.largestPart_pos hn p
  have hcol : 0 < p.parts.card := by
    by_contra! h0
    have hparts0 : p.parts = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp h0)
    have hsum := p.parts_sum
    rw [hparts0, Multiset.sum_zero] at hsum
    omega
  rw [frob_of_pos hn, YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
    YoungDiagram.legLength_def, Nat.Partition.largestPart_eq_rowLen_zero,
    YoungDiagram.colLen_zero_ofPartition]
  dsimp only
  omega

/-- Formula for `frob p` in terms of row 0 and column 0 of `YoungDiagram.ofPartition p`. -/
theorem frob_eq_rowLen_zero_add_card_sub_one {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    frob p = (YoungDiagram.ofPartition p).rowLen 0 + p.parts.card - 1 := by
  rw [frob_eq_largestPart_add_card_sub_one hn, Nat.Partition.largestPart_eq_rowLen_zero]

/-! ### Preliminary facts from Section 2.2 -/

/-- A numerical semigroup partition of positive size `n > 0` has at least one part of size `1`. -/
theorem one_mem_parts_of_isNumSemigroupPartition {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (h : IsNumSemigroupPartition p) : 1 ∈ p.parts := by
  by_contra h1
  have hm : mult p = 1 := by
    rw [mult_def, Multiset.count_eq_zero.mpr h1]
  have h1mem : 1 ∈ numSet p := hm ▸ mult_mem_numSet p
  have hall : ∀ k : ℕ, k ∈ numSet p := by
    intro k
    induction k with
    | zero => exact zero_mem_numSet p
    | succ k ih => exact h _ ih _ h1mem
  have hf := frob_mem_betaSet hn p
  exact absurd (hall (frob p)) (by simp [hf])

/-- If `p` has `frob p < 2 * mult p`, then `p` corresponds to a numerical semigroup. -/
theorem isNumSemigroupPartition_of_frob_lt_two_mul_mult {n : ℕ} {p : n.Partition}
    (hf : frob p < 2 * mult p) : IsNumSemigroupPartition p := by
  intro x hx y hy
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simpa using hy
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simpa using hx
  have hmx : mult p ≤ x := mult_le_of_mem_numSet p hx0 hx
  have hmy : mult p ≤ y := mult_le_of_mem_numSet p hy0 hy
  exact mem_numSet_of_frob_lt p (by omega)

/-- For any numerical semigroup partition `p` and any row index `i`, the difference between
consecutive row lengths `p_i - p_{i+1}` is strictly less than `mult p`. -/
theorem rowLen_sub_succ_lt_mult {n : ℕ} {p : n.Partition} (h : IsNumSemigroupPartition p)
    (i : ℕ) :
    (YoungDiagram.ofPartition p).rowLen i - (YoungDiagram.ofPartition p).rowLen (i + 1) <
      mult p := by
  set μ := YoungDiagram.ofPartition p
  have hcol : μ.colLen 0 = p.parts.card := YoungDiagram.colLen_zero_ofPartition p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [μ, mult_pos]
  by_cases hi1 : i + 1 < p.parts.card
  · have hi0 : i < μ.colLen 0 := by omega
    have hi1' : i + 1 < μ.colLen 0 := by omega
    have hlt : μ.firstColHook (i + 1) < μ.firstColHook i :=
      YoungDiagram.firstColHook_lt_firstColHook (Nat.lt_succ_self i) hi1'
    have hdiff : μ.firstColHook i - μ.firstColHook (i + 1) =
        μ.rowLen i - μ.rowLen (i + 1) + 1 := by
      rw [YoungDiagram.firstColHook_eq_rowLen_add hi0, YoungDiagram.firstColHook_eq_rowLen_add hi1',
        hcol]
      have hanti : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
      omega
    by_contra! hge
    have hmpos : 0 < mult p := mult_pos p
    have hblock : ∀ r, r < mult p → μ.firstColHook (i + 1) + 1 + r ∈ numSet p := by
      intro r hr
      rw [mem_numSet_iff, Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff]
      rintro ⟨j, hj, heq⟩
      change j < μ.colLen 0 at hj
      change μ.firstColHook j = μ.firstColHook (i + 1) + 1 + r at heq
      rcases lt_trichotomy j (i + 1) with hj_lt | rfl | hj_gt
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj_lt) with rfl | hji
        · omega
        · have := YoungDiagram.firstColHook_lt_firstColHook hji hi0
          omega
      · omega
      · have := YoungDiagram.firstColHook_lt_firstColHook hj_gt hj
        omega
    have htail : ∀ t, μ.firstColHook (i + 1) + 1 ≤ t → t ∈ numSet p := by
      intro t ht
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        by_cases hsmall : t < μ.firstColHook (i + 1) + 1 + mult p
        · have := hblock (t - (μ.firstColHook (i + 1) + 1)) (by omega)
          rwa [Nat.add_sub_cancel' ht] at this
        · have hprev := ih (t - mult p) (by omega) (by omega)
          have hadd := h _ hprev _ (mult_mem_numSet p)
          rwa [Nat.sub_add_cancel (by omega)] at hadd
    have hfi : μ.firstColHook i ∈ numSet p := htail _ (by omega)
    have hfb : μ.firstColHook i ∈ p.betaSet := by
      rw [Nat.Partition.betaSet_def]
      exact YoungDiagram.firstColHook_mem_betaSet hi0
    exact hfi hfb
  · have hrow1 : μ.rowLen (i + 1) = 0 :=
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    rw [hrow1, Nat.sub_zero]
    rcases Nat.lt_or_ge i p.parts.card with hi0 | hi0
    · have h1mem : 1 ∈ p.parts := one_mem_parts_of_isNumSemigroupPartition hn h
      have h1le : 1 ≤ p.parts.count 1 := Multiset.count_pos.mpr h1mem
      have hrow_eq1 : μ.rowLen i = 1 :=
        (rowLen_ofPartition_eq_one_iff p hi0).mpr (by omega)
      rw [hrow_eq1]
      have hm_ge2 : 2 ≤ mult p := by rw [mult_def]; omega
      omega
    · have hrow0 : μ.rowLen i = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
      rw [hrow0]
      exact mult_pos p

/-! ### Counting sets and functions -/

/-- The finite set `PG(n, g)` of partitions of `n` corresponding to numerical semigroups with
genus `g`. -/
noncomputable def PGSet (n g : ℕ) : Finset n.Partition :=
  by classical exact Finset.univ.filter fun p ↦ IsNumSemigroupPartition p ∧ genus p = g

/-- The number `PG(n, g)` of partitions of `n` corresponding to numerical semigroups with
genus `g`. -/
noncomputable def PG (n g : ℕ) : ℕ := (PGSet n g).card

/-- Membership characterization for `PGSet`. -/
@[simp]
theorem mem_PGSet {n g : ℕ} {p : n.Partition} :
    p ∈ PGSet n g ↔ IsNumSemigroupPartition p ∧ genus p = g := by
  classical
  simp [PGSet]

/-- Definitional formula for `PG`. -/
theorem PG_def (n g : ℕ) : PG n g = (PGSet n g).card := rfl

/-- The finite set `PF(n, f)` of partitions of `n` corresponding to numerical semigroups with
Frobenius number `f`. -/
noncomputable def PFSet (n f : ℕ) : Finset n.Partition :=
  by classical exact Finset.univ.filter fun p ↦ IsNumSemigroupPartition p ∧ frobInt p = (f : ℤ)

/-- The number `PF(n, f)` of partitions of `n` corresponding to numerical semigroups with
Frobenius number `f`. -/
noncomputable def PF (n f : ℕ) : ℕ := (PFSet n f).card

/-- Membership characterization for `PFSet`. -/
@[simp]
theorem mem_PFSet {n f : ℕ} {p : n.Partition} :
    p ∈ PFSet n f ↔ IsNumSemigroupPartition p ∧ frobInt p = (f : ℤ) := by
  classical
  simp [PFSet]

/-- For `0 < n`, membership in `PFSet n f` simplifies to `frob p = f`. -/
theorem mem_PFSet_of_pos {n f : ℕ} (hn : 0 < n) {p : n.Partition} :
    p ∈ PFSet n f ↔ IsNumSemigroupPartition p ∧ frob p = f := by
  rw [mem_PFSet, frobInt_of_pos hn, Int.natCast_inj]

/-- Definitional formula for `PF`. -/
theorem PF_def (n f : ℕ) : PF n f = (PFSet n f).card := rfl

/-- The finite set `PM(n, m)` of partitions of `n` corresponding to numerical semigroups with
multiplicity `m`. -/
noncomputable def PMSet (n m : ℕ) : Finset n.Partition :=
  by classical exact Finset.univ.filter fun p ↦ IsNumSemigroupPartition p ∧ mult p = m

/-- The number `PM(n, m)` of partitions of `n` corresponding to numerical semigroups with
multiplicity `m`. -/
noncomputable def PM (n m : ℕ) : ℕ := (PMSet n m).card

/-- Membership characterization for `PMSet`. -/
@[simp]
theorem mem_PMSet {n m : ℕ} {p : n.Partition} :
    p ∈ PMSet n m ↔ IsNumSemigroupPartition p ∧ mult p = m := by
  classical
  simp [PMSet]

/-- Definitional formula for `PM`. -/
theorem PM_def (n m : ℕ) : PM n m = (PMSet n m).card := rfl

/-- The partition function `p(n)`, counting all partitions of `n`. -/
noncomputable def partCount (n : ℕ) : ℕ := Fintype.card n.Partition

/-- Definitional formula for `partCount`. -/
theorem partCount_def (n : ℕ) : partCount n = Fintype.card n.Partition := rfl

/-- The finite set of partitions of `n` with no parts of size `1`. -/
noncomputable def noOnesSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ 1 ∉ p.parts

/-- The number `p̄(n)` of partitions of `n` with no parts of size `1`. -/
noncomputable def pBar (n : ℕ) : ℕ := (noOnesSet n).card

/-- Membership characterization for `noOnesSet`. -/
@[simp]
theorem mem_noOnesSet {n : ℕ} {p : n.Partition} : p ∈ noOnesSet n ↔ 1 ∉ p.parts := by
  simp [noOnesSet]

/-- Definitional formula for `pBar`. -/
theorem pBar_def (n : ℕ) : pBar n = (noOnesSet n).card := rfl

/-- The set `B(n)` of partitions of `n + 2` into at most `n` parts, each no larger than `n`. -/
noncomputable def boxedSet (n : ℕ) : Finset (n + 2).Partition :=
  Finset.univ.filter fun p ↦ p.parts.card ≤ n ∧ ∀ x ∈ p.parts, x ≤ n

/-- The number `b(n)` of partitions of `n + 2` into at most `n` parts, each no larger than `n`. -/
noncomputable def bCount (n : ℕ) : ℕ := (boxedSet n).card

/-- Membership characterization for `boxedSet`. -/
@[simp]
theorem mem_boxedSet {n : ℕ} {p : (n + 2).Partition} :
    p ∈ boxedSet n ↔ p.parts.card ≤ n ∧ ∀ x ∈ p.parts, x ≤ n := by
  simp [boxedSet]

/-- Definitional formula for `bCount`. -/
theorem bCount_def (n : ℕ) : bCount n = (boxedSet n).card := rfl

/-- The set `A(n)` of partitions of `n` with at least two parts and no parts of size `1`. -/
noncomputable def setA (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ 2 ≤ p.parts.card ∧ 1 ∉ p.parts

/-- The number `a(n)` of partitions of `n` with at least two parts and no parts of size `1`. -/
noncomputable def aCount (n : ℕ) : ℕ := (setA n).card

/-- Membership characterization for `setA`. -/
@[simp]
theorem mem_setA {n : ℕ} {p : n.Partition} :
    p ∈ setA n ↔ 2 ≤ p.parts.card ∧ 1 ∉ p.parts := by
  simp [setA]

/-- Definitional formula for `aCount`. -/
theorem aCount_def (n : ℕ) : aCount n = (setA n).card := rfl

/-- The set `Ā(n)` of partitions of `n` with at least two parts, no parts of size `1`, and
repeated largest part (`p_1 = p_2`). -/
noncomputable def setABar (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    2 ≤ p.parts.card ∧ 1 ∉ p.parts ∧ 2 ≤ p.parts.count p.largestPart

/-- The number `ā(n)` of partitions in `Ā(n)`. -/
noncomputable def aBarCount (n : ℕ) : ℕ := (setABar n).card

/-- Membership characterization for `setABar`. -/
@[simp]
theorem mem_setABar {n : ℕ} {p : n.Partition} :
    p ∈ setABar n ↔ 2 ≤ p.parts.card ∧ 1 ∉ p.parts ∧ 2 ≤ p.parts.count p.largestPart := by
  simp [setABar]

/-- Definitional formula for `aBarCount`. -/
theorem aBarCount_def (n : ℕ) : aBarCount n = (setABar n).card := rfl

/-- The number `p(j, i)` of partitions of `j` with largest part at least `i`. -/
noncomputable def partGeLargestCount (j i : ℕ) : ℕ :=
  (Finset.univ.filter fun π : j.Partition ↦ i ≤ π.largestPart).card

/-- Definitional formula for `partGeLargestCount`. -/
theorem partGeLargestCount_def (j i : ℕ) :
    partGeLargestCount j i = (Finset.univ.filter fun π : j.Partition ↦ i ≤ π.largestPart).card :=
  rfl

/-- The set of partitions in `PMSet n m` whose first two parts are distinct (`p_1 > p_2`). -/
noncomputable def PMDistSet (n m : ℕ) : Finset n.Partition :=
  (PMSet n m).filter fun p ↦
    2 ≤ p.parts.card ∧
      (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0

/-- The number of partitions in `PMDistSet n m`. -/
noncomputable def PMDist (n m : ℕ) : ℕ := (PMDistSet n m).card

/-- Membership characterization for `PMDistSet`. -/
@[simp]
theorem mem_PMDistSet {n m : ℕ} {p : n.Partition} :
    p ∈ PMDistSet n m ↔
      p ∈ PMSet n m ∧ 2 ≤ p.parts.card ∧
        (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0 := by
  simp [PMDistSet]

/-- Definitional formula for `PMDist`. -/
theorem PMDist_def (n m : ℕ) : PMDist n m = (PMDistSet n m).card := rfl

end Papers.arxiv_2302_08391
