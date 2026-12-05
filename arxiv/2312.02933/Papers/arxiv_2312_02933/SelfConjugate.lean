module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

/-!
# Self-Conjugate Partitions, Hook Multisets, and Sylvester's Bijection

This module develops the foundational definitions and bijections for self-conjugate Young diagrams
and integer partitions in Amdeberhan–Andrews–Ono–Singh, *Hook lengths in self-conjugate
partitions* (`arXiv:2312.02933`):

1. **Self-conjugate Young diagrams and hook-length multisets**:
   `IsSelfConjugateDiagram`, `diagramHookLengths` ($\mathcal{H}(\mu)$), and
   `diagramHookLengthsMul` ($\mathcal{H}_t(\mu)$).
2. **Self-conjugate partitions and enumerative statistics**:
   `IsSelfConjugate`, `selfConjugates`, `sc` ($sc(n)$), `qStar` ($q^\star(n)$),
   `hookLengths`, `hookLengthsMul`, `aStar` ($a_t^\star(n)$), and `asc` ($asc_t(n)$).
3. **Graded diagram-to-partition equivalences and Sylvester's hook-folding bijection**:
   `selfConjCardEquivPartition`, `selfConjCoreCardEquivPartition`,
   `selfConjugateDiagramEquivFinset`, `oddDistinctsEquivFinset`,
   `selfConjugatesEquivOddDistincts`, and `sc_eq_qStar` ($sc(n) = q^\star(n)$).

## Main declarations

- `Papers.arxiv_2312_02933.IsSelfConjugateDiagram`,
  `Papers.arxiv_2312_02933.diagramHookLengths`,
  `Papers.arxiv_2312_02933.diagramHookLengthsMul`: self-conjugate Young diagrams and their full
  and $t$-divisible hook-length multisets.
- `Papers.arxiv_2312_02933.IsSelfConjugate`, `Papers.arxiv_2312_02933.selfConjugates`,
  `Papers.arxiv_2312_02933.sc`, `Papers.arxiv_2312_02933.qStar`,
  `Papers.arxiv_2312_02933.hookLengths`, `Papers.arxiv_2312_02933.hookLengthsMul`,
  `Papers.arxiv_2312_02933.aStar`, `Papers.arxiv_2312_02933.asc`: self-conjugate integer
  partitions and enumerative statistics $sc(n)$, $q^\star(n)$, $a_t^\star(n)$, and $asc_t(n)$.
- `Papers.arxiv_2312_02933.selfConjCardEquivPartition`,
  `Papers.arxiv_2312_02933.selfConjCoreCardEquivPartition`,
  `Papers.arxiv_2312_02933.selfConjugateDiagramEquivFinset`,
  `Papers.arxiv_2312_02933.oddDistinctsEquivFinset`,
  `Papers.arxiv_2312_02933.selfConjugatesEquivOddDistincts`,
  `Papers.arxiv_2312_02933.sc_eq_qStar`: graded diagram-to-partition bridges and Sylvester's
  hook-folding bijection.

## Source correspondence

Source file: `Self-ConjugatePartitions_revision.tex`
(`arXiv:2312.02933`):

- Section 1 (definitions of $\mathcal{SC}$, $\mathcal{H}(\lambda)$, $a_t^\star(n)$, $sc(n)$,
  $q^\star(n)$): `IsSelfConjugateDiagram`, `diagramHookLengths`, `IsSelfConjugate`,
  `selfConjugates`, `hookLengths`, `sc`, `qStar`, `aStar`.
- Section 2 (definitions of $\mathcal{H}_t(\lambda)$, $t$-cores, and $asc_t(n)$):
  `diagramHookLengthsMul`, `hookLengthsMul`, `asc`.
- Equation `\label{scn}` (equality $sc(n) = q^\star(n)$): `selfConjugatesEquivOddDistincts`,
  `sc_eq_qStar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02933

open scoped BigOperators Finset

/-! ### Self-conjugate Young diagrams and hook-length multisets -/

/-- A Young diagram `μ` is **self-conjugate** if `μ.transpose = μ`. -/
def IsSelfConjugateDiagram (μ : YoungDiagram) : Prop :=
  μ.transpose = μ

/-- Definitional characterization of `IsSelfConjugateDiagram`. -/
theorem isSelfConjugateDiagram_def (μ : YoungDiagram) :
    IsSelfConjugateDiagram μ ↔ μ.transpose = μ :=
  Iff.rfl

@[simp, grind =]
theorem isSelfConjugateDiagram_iff {μ : YoungDiagram} :
    IsSelfConjugateDiagram μ ↔ μ.transpose = μ :=
  Iff.rfl

/-- `IsSelfConjugateDiagram` is decidable, since `μ.transpose = μ` holds if and only if
`μ.transpose.cells = μ.cells`. -/
instance instDecidablePredIsSelfConjugateDiagram : DecidablePred IsSelfConjugateDiagram := fun μ ↦
  decidable_of_iff (μ.transpose.cells = μ.cells)
    (by rw [isSelfConjugateDiagram_iff, YoungDiagram.ext_iff])

/-- The empty Young diagram `⊥` is self-conjugate. -/
theorem isSelfConjugateDiagram_bot : IsSelfConjugateDiagram (⊥ : YoungDiagram) := by
  ext c
  simp

/-- A Young diagram's transpose is self-conjugate if and only if the diagram itself is
self-conjugate. -/
@[grind =]
theorem isSelfConjugateDiagram_transpose_iff {μ : YoungDiagram} :
    IsSelfConjugateDiagram μ.transpose ↔ IsSelfConjugateDiagram μ := by
  rw [isSelfConjugateDiagram_iff, isSelfConjugateDiagram_iff, YoungDiagram.transpose_transpose,
    eq_comm]

/-- A self-conjugate Young diagram equals its own transpose. -/
theorem IsSelfConjugateDiagram.transpose_eq {μ : YoungDiagram} (h : IsSelfConjugateDiagram μ) :
    μ.transpose = μ :=
  h

/-- A Young diagram is self-conjugate if and only if its bottom and top Frobenius sets coincide. -/
theorem isSelfConjugateDiagram_iff_frobeniusBot_eq_frobeniusTop {μ : YoungDiagram} :
    IsSelfConjugateDiagram μ ↔ μ.frobeniusBot = μ.frobeniusTop := by
  constructor
  · intro h
    rw [← YoungDiagram.frobeniusTop_transpose, h.transpose_eq]
  · intro h
    exact YoungDiagram.eq_of_frobeniusTop_eq_and_frobeniusBot_eq
      (by rw [YoungDiagram.frobeniusTop_transpose, h])
      (by rw [YoungDiagram.frobeniusBot_transpose, h])

/-- Every staircase Young diagram `δ_r = (r, r - 1, ..., 1)` is self-conjugate. -/
theorem isSelfConjugateDiagram_staircase (r : ℕ) :
    IsSelfConjugateDiagram (YoungDiagram.staircase r) := by
  rw [isSelfConjugateDiagram_iff]
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  simp only [Prod.swap_prod_mk, YoungDiagram.staircase_def,
    YoungDiagram.rowLen_shiftedStaircase, zero_add]
  split_ifs <;> omega

/-- The **multiset of hook lengths** $\mathcal{H}(\mu)$ of a Young diagram `μ`, obtained by mapping
`μ.hookLength` over the cells of `μ`. -/
def diagramHookLengths (μ : YoungDiagram) : Multiset ℕ :=
  μ.cells.val.map μ.hookLength

/-- Definitional formula for `diagramHookLengths`. -/
theorem diagramHookLengths_def (μ : YoungDiagram) :
    diagramHookLengths μ = μ.cells.val.map μ.hookLength :=
  rfl

@[simp, grind =]
theorem diagramHookLengths_bot : diagramHookLengths (⊥ : YoungDiagram) = 0 := by
  simp [diagramHookLengths_def]

@[simp]
theorem card_diagramHookLengths (μ : YoungDiagram) : (diagramHookLengths μ).card = μ.card := by
  rw [diagramHookLengths_def, Multiset.card_map, Finset.card_val, YoungDiagram.card]

@[simp, grind =]
theorem mem_diagramHookLengths {μ : YoungDiagram} {t : ℕ} :
    t ∈ diagramHookLengths μ ↔ ∃ c ∈ μ, μ.hookLength c = t := by
  simp [diagramHookLengths_def]

/-- The multiplicity of `t` in `diagramHookLengths μ` equals `μ.hookCount t`. -/
@[simp, grind =]
theorem count_diagramHookLengths_eq_hookCount (μ : YoungDiagram) (t : ℕ) :
    (diagramHookLengths μ).count t = μ.hookCount t := by
  rw [diagramHookLengths_def, Multiset.count_map, YoungDiagram.hookCount_def,
    YoungDiagram.hookCells_def, ← Finset.card_val, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun c _ ↦ eq_comm

/-- Transposing a Young diagram preserves its multiset of hook lengths. -/
@[simp, grind =]
theorem diagramHookLengths_transpose (μ : YoungDiagram) :
    diagramHookLengths μ.transpose = diagramHookLengths μ := by
  ext t
  rw [count_diagramHookLengths_eq_hookCount, count_diagramHookLengths_eq_hookCount,
    YoungDiagram.hookCount_transpose]

/-- The **multiset of $t$-divisible hook lengths** $\mathcal{H}_t(\mu)$ of a Young diagram `μ`:
all hook lengths of `μ` divisible by `t`. -/
def diagramHookLengthsMul (μ : YoungDiagram) (t : ℕ) : Multiset ℕ :=
  (diagramHookLengths μ).filter (t ∣ ·)

/-- Definitional formula for `diagramHookLengthsMul`. -/
theorem diagramHookLengthsMul_def (μ : YoungDiagram) (t : ℕ) :
    diagramHookLengthsMul μ t = (diagramHookLengths μ).filter (t ∣ ·) :=
  rfl

@[simp, grind =]
theorem diagramHookLengthsMul_bot (t : ℕ) : diagramHookLengthsMul (⊥ : YoungDiagram) t = 0 := by
  simp [diagramHookLengthsMul_def]

/-- Transposing a Young diagram preserves its multiset of $t$-divisible hook lengths. -/
@[simp, grind =]
theorem diagramHookLengthsMul_transpose (μ : YoungDiagram) (t : ℕ) :
    diagramHookLengthsMul μ.transpose t = diagramHookLengthsMul μ t := by
  rw [diagramHookLengthsMul_def, diagramHookLengthsMul_def, diagramHookLengths_transpose]

/-- When `t ∣ k`, the multiplicity of `k` in `diagramHookLengthsMul μ t` equals `μ.hookCount k`. -/
theorem count_diagramHookLengthsMul_of_dvd {μ : YoungDiagram} {t k : ℕ} (h : t ∣ k) :
    (diagramHookLengthsMul μ t).count k = μ.hookCount k := by
  rw [diagramHookLengthsMul_def, Multiset.count_filter_of_pos h,
    count_diagramHookLengths_eq_hookCount]

/-- When `¬ t ∣ k`, the multiplicity of `k` in `diagramHookLengthsMul μ t` is `0`. -/
theorem count_diagramHookLengthsMul_of_not_dvd {μ : YoungDiagram} {t k : ℕ} (h : ¬ t ∣ k) :
    (diagramHookLengthsMul μ t).count k = 0 := by
  rw [diagramHookLengthsMul_def, Multiset.count_filter_of_neg h]

/-- The multiset of $t$-divisible hook lengths `diagramHookLengthsMul μ t` is empty if and only if
`μ` is a $t$-core. -/
theorem diagramHookLengthsMul_eq_zero_iff_isCore {μ : YoungDiagram} {t : ℕ} :
    diagramHookLengthsMul μ t = 0 ↔ μ.IsCore t := by
  rw [diagramHookLengthsMul_def, Multiset.eq_zero_iff_forall_notMem, YoungDiagram.isCore_iff]
  constructor
  · intro h c hc hdvd
    exact h (μ.hookLength c)
      (Multiset.mem_filter.mpr ⟨mem_diagramHookLengths.mpr ⟨c, hc, rfl⟩, hdvd⟩)
  · intro h k hk
    obtain ⟨hmem, hdvd⟩ := Multiset.mem_filter.mp hk
    obtain ⟨c, hc, rfl⟩ := mem_diagramHookLengths.mp hmem
    exact h c hc hdvd

/-! ### Self-conjugate partitions and enumerative statistics -/

/-- An integer partition `p ⊢ n` is **self-conjugate** if `p.conjugate = p`. -/
def IsSelfConjugate {n : ℕ} (p : n.Partition) : Prop :=
  p.conjugate = p

/-- Definitional characterization of `IsSelfConjugate`. -/
theorem isSelfConjugate_def {n : ℕ} (p : n.Partition) :
    IsSelfConjugate p ↔ p.conjugate = p :=
  Iff.rfl

@[simp, grind =]
theorem isSelfConjugate_iff {n : ℕ} {p : n.Partition} :
    IsSelfConjugate p ↔ p.conjugate = p :=
  Iff.rfl

/-- `IsSelfConjugate` is decidable on `n.Partition`. -/
instance instDecidablePredIsSelfConjugate {n : ℕ} : DecidablePred (IsSelfConjugate (n := n)) :=
  fun p ↦ inferInstanceAs (Decidable (p.conjugate = p))

/-- A self-conjugate partition equals its own conjugate. -/
theorem IsSelfConjugate.conjugate_eq {n : ℕ} {p : n.Partition} (h : IsSelfConjugate p) :
    p.conjugate = p :=
  h

/-- A partition `p ⊢ n` is self-conjugate if and only if its Young diagram `ofPartition p` is
self-conjugate. -/
theorem isSelfConjugate_iff_ofPartition {n : ℕ} {p : n.Partition} :
    IsSelfConjugate p ↔ IsSelfConjugateDiagram (YoungDiagram.ofPartition p) := by
  rw [isSelfConjugate_iff, isSelfConjugateDiagram_iff, ← YoungDiagram.ofPartition_conjugate]
  exact ⟨fun h ↦ congrArg YoungDiagram.ofPartition h, fun h ↦ YoungDiagram.ofPartition_injective h⟩

/-- The conjugate of `p ⊢ n` is self-conjugate if and only if `p` is self-conjugate. -/
@[grind =]
theorem isSelfConjugate_conjugate_iff {n : ℕ} {p : n.Partition} :
    IsSelfConjugate p.conjugate ↔ IsSelfConjugate p := by
  rw [isSelfConjugate_iff, isSelfConjugate_iff, Nat.Partition.conjugate_conjugate, eq_comm]

/-- Every partition of `0` is self-conjugate. -/
theorem isSelfConjugate_of_zero (p : (0 : ℕ).Partition) : IsSelfConjugate p :=
  Subsingleton.elim _ _

/-- The finite set of all self-conjugate partitions of `n`. -/
def selfConjugates (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter IsSelfConjugate

/-- Definitional formula for `selfConjugates`. -/
theorem selfConjugates_def (n : ℕ) :
    selfConjugates n = Finset.univ.filter IsSelfConjugate :=
  rfl

@[simp, grind =]
theorem mem_selfConjugates {n : ℕ} {p : n.Partition} :
    p ∈ selfConjugates n ↔ IsSelfConjugate p := by
  simp [selfConjugates_def]

@[simp]
theorem selfConjugates_zero : selfConjugates 0 = {default} := by
  ext p
  simp only [mem_selfConjugates, Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim p default, fun _ ↦ isSelfConjugate_of_zero p⟩

/-- The number `sc(n)` of self-conjugate partitions of `n`. -/
def sc (n : ℕ) : ℕ :=
  (selfConjugates n).card

/-- Definitional formula for `sc`. -/
theorem sc_def (n : ℕ) : sc n = (selfConjugates n).card :=
  rfl

@[simp, grind =]
theorem sc_zero : sc 0 = 1 := by
  rw [sc_def, selfConjugates_zero, Finset.card_singleton]

/-- The number `q^\star(n)` of partitions of `n` into distinct odd parts. -/
def qStar (n : ℕ) : ℕ :=
  (Nat.Partition.oddDistincts n).card

/-- Definitional formula for `qStar`. -/
theorem qStar_def (n : ℕ) : qStar n = (Nat.Partition.oddDistincts n).card :=
  rfl

@[simp, grind =]
theorem qStar_zero : qStar 0 = 1 := by
  have h : Nat.Partition.oddDistincts 0 = {default} := by
    ext p
    simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
      Nat.Partition.distincts, Subsingleton.elim p default]
  rw [qStar_def, h, Finset.card_singleton]

/-- The **multiset of hook lengths** $\mathcal{H}(p)$ of an integer partition `p ⊢ n`. -/
def hookLengths {n : ℕ} (p : n.Partition) : Multiset ℕ :=
  diagramHookLengths (YoungDiagram.ofPartition p)

/-- Definitional formula for `hookLengths`. -/
theorem hookLengths_def {n : ℕ} (p : n.Partition) :
    hookLengths p = diagramHookLengths (YoungDiagram.ofPartition p) :=
  rfl

@[simp, grind =]
theorem count_hookLengths_eq_hookCount {n : ℕ} (p : n.Partition) (t : ℕ) :
    (hookLengths p).count t = p.hookCount t := by
  rw [hookLengths_def, Nat.Partition.hookCount_def, count_diagramHookLengths_eq_hookCount]

@[simp, grind =]
theorem hookLengths_conjugate {n : ℕ} (p : n.Partition) :
    hookLengths p.conjugate = hookLengths p := by
  rw [hookLengths_def, hookLengths_def, YoungDiagram.ofPartition_conjugate,
    diagramHookLengths_transpose]

@[simp, grind =]
theorem hookLengths_of_zero (p : (0 : ℕ).Partition) : hookLengths p = 0 := by
  ext t
  simp

@[simp]
theorem card_hookLengths {n : ℕ} (p : n.Partition) : (hookLengths p).card = n := by
  rw [hookLengths_def, card_diagramHookLengths, YoungDiagram.card_ofPartition]

/-- The **multiset of $t$-divisible hook lengths** $\mathcal{H}_t(p)$ of an integer partition
`p ⊢ n`. -/
def hookLengthsMul {n : ℕ} (p : n.Partition) (t : ℕ) : Multiset ℕ :=
  diagramHookLengthsMul (YoungDiagram.ofPartition p) t

/-- Definitional formula for `hookLengthsMul`. -/
theorem hookLengthsMul_def {n : ℕ} (p : n.Partition) (t : ℕ) :
    hookLengthsMul p t = diagramHookLengthsMul (YoungDiagram.ofPartition p) t :=
  rfl

@[simp, grind =]
theorem hookLengthsMul_conjugate {n : ℕ} (p : n.Partition) (t : ℕ) :
    hookLengthsMul p.conjugate t = hookLengthsMul p t := by
  rw [hookLengthsMul_def, hookLengthsMul_def, YoungDiagram.ofPartition_conjugate,
    diagramHookLengthsMul_transpose]

/-- When `t ∣ k`, the multiplicity of `k` in `hookLengthsMul p t` equals `p.hookCount k`. -/
theorem count_hookLengthsMul_of_dvd {n : ℕ} {p : n.Partition} {t k : ℕ} (h : t ∣ k) :
    (hookLengthsMul p t).count k = p.hookCount k := by
  rw [hookLengthsMul_def, Nat.Partition.hookCount_def, count_diagramHookLengthsMul_of_dvd h]

/-- When `¬ t ∣ k`, the multiplicity of `k` in `hookLengthsMul p t` is `0`. -/
theorem count_hookLengthsMul_of_not_dvd {n : ℕ} {p : n.Partition} {t k : ℕ} (h : ¬ t ∣ k) :
    (hookLengthsMul p t).count k = 0 := by
  rw [hookLengthsMul_def, count_diagramHookLengthsMul_of_not_dvd h]

/-- The multiset `hookLengthsMul p t` is empty if and only if `p` is a $t$-core. -/
theorem hookLengthsMul_eq_zero_iff_isCore {n : ℕ} {p : n.Partition} {t : ℕ} :
    hookLengthsMul p t = 0 ↔ p.IsCore t := by
  rw [hookLengthsMul_def, Nat.Partition.isCore_iff, diagramHookLengthsMul_eq_zero_iff_isCore]

/-- The total number $a_t^\star(n) = \sum_{\lambda \in \mathcal{SC}, \lambda \vdash n} n_t(\lambda)$
of size-`t` hooks across all self-conjugate partitions of `n`. -/
def aStar (t n : ℕ) : ℕ :=
  ∑ p ∈ selfConjugates n, p.hookCount t

/-- Definitional formula for `aStar`. -/
theorem aStar_def (t n : ℕ) : aStar t n = ∑ p ∈ selfConjugates n, p.hookCount t :=
  rfl

@[simp, grind =]
theorem aStar_zero_left (n : ℕ) : aStar 0 n = 0 := by
  simp [aStar_def]

@[simp, grind =]
theorem aStar_zero_right (t : ℕ) : aStar t 0 = 0 := by
  simp [aStar_def]

/-- The number $asc_t(n)$ of self-conjugate $t$-core partitions of `n`. -/
def asc (t n : ℕ) : ℕ :=
  ((selfConjugates n).filter (Nat.Partition.IsCore t)).card

/-- Definitional formula for `asc`. -/
theorem asc_def (t n : ℕ) : asc t n = ((selfConjugates n).filter (Nat.Partition.IsCore t)).card :=
  rfl

@[simp, grind =]
theorem asc_zero (t : ℕ) : asc t 0 = 1 := by
  rw [asc_def, selfConjugates_zero, Finset.filter_singleton,
    ite_eq_left (Nat.Partition.isCore_of_zero t default), Finset.card_singleton]

@[simp, grind =]
theorem asc_zero_left (n : ℕ) : asc 0 n = sc n := by
  rw [asc_def, sc_def, Finset.filter_true_of_mem fun p _ ↦ Nat.Partition.isCore_zero p]

/-- For `n > 0`, there are no self-conjugate `1`-core partitions of `n`. -/
theorem asc_one_of_pos {n : ℕ} (hn : 0 < n) : asc 1 n = 0 := by
  rw [asc_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hbot : YoungDiagram.ofPartition p = ⊥ :=
    YoungDiagram.isCore_one_iff.mp (Nat.Partition.isCore_iff.mp (Finset.mem_filter.mp hp).2)
  have hcard := YoungDiagram.card_ofPartition p
  rw [hbot] at hcard
  simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty] at hcard
  omega

/-! ### Graded diagram-to-partition bridges and Sylvester's hook-folding bijection -/

/-- Graded bijection between self-conjugate Young diagrams of size `n` and self-conjugate
partitions of `n`. -/
def selfConjCardEquivPartition (n : ℕ) :
    {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.card = n} ≃
      {p : n.Partition // p ∈ selfConjugates n} where
  toFun μ :=
    ⟨μ.1.toPartition μ.2.2,
      mem_selfConjugates.mpr
        (isSelfConjugate_iff_ofPartition.mpr
          (by rw [YoungDiagram.ofPartition_toPartition]; exact μ.2.1))⟩
  invFun p :=
    ⟨YoungDiagram.ofPartition p.1,
      isSelfConjugate_iff_ofPartition.mp (mem_selfConjugates.mp p.2),
      YoungDiagram.card_ofPartition p.1⟩
  left_inv μ := Subtype.ext (YoungDiagram.ofPartition_toPartition μ.2.2)
  right_inv _ := Subtype.ext YoungDiagram.toPartition_ofPartition

@[simp]
theorem selfConjCardEquivPartition_apply (n : ℕ)
    (μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.card = n}) :
    (selfConjCardEquivPartition n μ : n.Partition) = μ.1.toPartition μ.2.2 :=
  rfl

@[simp]
theorem selfConjCardEquivPartition_symm_apply (n : ℕ)
    (p : {p : n.Partition // p ∈ selfConjugates n}) :
    ((selfConjCardEquivPartition n).symm p : YoungDiagram) = YoungDiagram.ofPartition p.1 :=
  rfl

/-- Graded bijection between self-conjugate $t$-core Young diagrams of size `n` and self-conjugate
$t$-core partitions of `n`. -/
def selfConjCoreCardEquivPartition (t n : ℕ) :
    {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.IsCore t ∧ μ.card = n} ≃
      {p : n.Partition // p ∈ (selfConjugates n).filter (Nat.Partition.IsCore t)} where
  toFun μ :=
    ⟨μ.1.toPartition μ.2.2.2,
      Finset.mem_filter.mpr
        ⟨mem_selfConjugates.mpr
          (isSelfConjugate_iff_ofPartition.mpr
            (by rw [YoungDiagram.ofPartition_toPartition]; exact μ.2.1)),
          by rw [Nat.Partition.isCore_iff, YoungDiagram.ofPartition_toPartition]; exact μ.2.2.1⟩⟩
  invFun p :=
    ⟨YoungDiagram.ofPartition p.1,
      isSelfConjugate_iff_ofPartition.mp
        (mem_selfConjugates.mp (Finset.mem_filter.mp p.2).1),
      Nat.Partition.isCore_iff.mp (Finset.mem_filter.mp p.2).2,
      YoungDiagram.card_ofPartition p.1⟩
  left_inv μ := Subtype.ext (YoungDiagram.ofPartition_toPartition μ.2.2.2)
  right_inv _ := Subtype.ext YoungDiagram.toPartition_ofPartition

@[simp]
theorem selfConjCoreCardEquivPartition_apply (t n : ℕ)
    (μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.IsCore t ∧ μ.card = n}) :
    (selfConjCoreCardEquivPartition t n μ : n.Partition) = μ.1.toPartition μ.2.2.2 :=
  rfl

@[simp]
theorem selfConjCoreCardEquivPartition_symm_apply (t n : ℕ)
    (p : {p : n.Partition // p ∈ (selfConjugates n).filter (Nat.Partition.IsCore t)}) :
    ((selfConjCoreCardEquivPartition t n).symm p : YoungDiagram) =
      YoungDiagram.ofPartition p.1 :=
  rfl

/-- **Frobenius bijection for self-conjugate Young diagrams**: self-conjugate Young diagrams
correspond bijectively to finite subsets `A : Finset ℕ` via `μ ↦ μ.frobeniusTop`, with inverse
`A ↦ YoungDiagram.equivFrobeniusSets.symm ⟨(A, A), rfl⟩`. -/
def selfConjugateDiagramEquivFinset :
    {μ : YoungDiagram // IsSelfConjugateDiagram μ} ≃ Finset ℕ where
  toFun μ := μ.1.frobeniusTop
  invFun A :=
    ⟨YoungDiagram.equivFrobeniusSets.symm ⟨(A, A), rfl⟩, by
      rw [YoungDiagram.equivFrobeniusSets_symm_apply, isSelfConjugateDiagram_iff,
        YoungDiagram.ofFrobeniusSets_transpose]⟩
  left_inv μ := Subtype.ext (by
    dsimp only
    have hbot : μ.1.frobeniusBot = μ.1.frobeniusTop :=
      isSelfConjugateDiagram_iff_frobeniusBot_eq_frobeniusTop.mp μ.2
    rw [YoungDiagram.equivFrobeniusSets_symm_apply]
    exact YoungDiagram.eq_of_frobeniusTop_eq_and_frobeniusBot_eq
      (YoungDiagram.frobeniusTop_ofFrobeniusSets _ _ _)
      ((YoungDiagram.frobeniusBot_ofFrobeniusSets _ _ _).trans hbot.symm))
  right_inv A := by
    dsimp only
    rw [YoungDiagram.equivFrobeniusSets_symm_apply, YoungDiagram.frobeniusTop_ofFrobeniusSets]

@[simp]
theorem selfConjugateDiagramEquivFinset_apply
    (μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ}) :
    selfConjugateDiagramEquivFinset μ = μ.1.frobeniusTop :=
  rfl

@[simp]
theorem selfConjugateDiagramEquivFinset_symm_apply (A : Finset ℕ) :
    (selfConjugateDiagramEquivFinset.symm A : YoungDiagram) =
      YoungDiagram.ofFrobeniusSets A A rfl :=
  rfl

/-- Cell-count formula for the self-conjugate Young diagram reconstructed from `A : Finset ℕ`:
each entry `a ∈ A` contributes a diagonal hook of odd length `2 * a + 1`. -/
theorem card_selfConjugateDiagramEquivFinset_symm (A : Finset ℕ) :
    (selfConjugateDiagramEquivFinset.symm A).1.card = ∑ a ∈ A, (2 * a + 1) := by
  rw [selfConjugateDiagramEquivFinset_symm_apply, YoungDiagram.card_ofFrobeniusSets,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- Every self-conjugate Young diagram has size equal to the sum of `2 * a + 1` over its top
Frobenius set `selfConjugateDiagramEquivFinset μ`. -/
theorem card_eq_sum_two_mul_add_one_selfConjugateDiagramEquivFinset
    (μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ}) :
    μ.1.card = ∑ a ∈ selfConjugateDiagramEquivFinset μ, (2 * a + 1) := by
  have h := card_selfConjugateDiagramEquivFinset_symm (selfConjugateDiagramEquivFinset μ)
  rwa [Equiv.symm_apply_apply] at h

/-- Size formula for a self-conjugate Young diagram in terms of its top Frobenius set. -/
theorem IsSelfConjugateDiagram.card_eq_sum_frobeniusTop {μ : YoungDiagram}
    (hμ : IsSelfConjugateDiagram μ) :
    μ.card = ∑ a ∈ μ.frobeniusTop, (2 * a + 1) :=
  card_eq_sum_two_mul_add_one_selfConjugateDiagramEquivFinset ⟨μ, hμ⟩

/-- Graded Frobenius bijection between self-conjugate Young diagrams of size `n` and finite sets
`A : Finset ℕ` with `∑ a ∈ A, (2 * a + 1) = n`. -/
def selfConjCardEquivFinset (n : ℕ) :
    {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.card = n} ≃
      {A : Finset ℕ // ∑ a ∈ A, (2 * a + 1) = n} where
  toFun μ :=
    ⟨selfConjugateDiagramEquivFinset ⟨μ.1, μ.2.1⟩, by
      rw [← card_eq_sum_two_mul_add_one_selfConjugateDiagramEquivFinset ⟨μ.1, μ.2.1⟩, μ.2.2]⟩
  invFun A :=
    ⟨(selfConjugateDiagramEquivFinset.symm A.1).1,
      (selfConjugateDiagramEquivFinset.symm A.1).2,
      (card_selfConjugateDiagramEquivFinset_symm A.1).trans A.2⟩
  left_inv μ := Subtype.ext (by
    dsimp only
    exact congrArg Subtype.val (selfConjugateDiagramEquivFinset.symm_apply_apply ⟨μ.1, μ.2.1⟩))
  right_inv A := Subtype.ext (by
    dsimp only
    exact selfConjugateDiagramEquivFinset.apply_symm_apply A.1)

@[simp]
theorem selfConjCardEquivFinset_apply (n : ℕ)
    (μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.card = n}) :
    (selfConjCardEquivFinset n μ : Finset ℕ) = μ.1.frobeniusTop :=
  rfl

@[simp]
theorem selfConjCardEquivFinset_symm_apply (n : ℕ)
    (A : {A : Finset ℕ // ∑ a ∈ A, (2 * a + 1) = n}) :
    ((selfConjCardEquivFinset n).symm A : YoungDiagram) =
      YoungDiagram.ofFrobeniusSets A.1 A.1 rfl :=
  rfl

/-- Bijection between partitions of `n` into distinct odd parts and finite sets `A : Finset ℕ`
satisfying `∑ a ∈ A, (2 * a + 1) = n`. -/
def oddDistinctsEquivFinset (n : ℕ) :
    {p : n.Partition // p ∈ Nat.Partition.oddDistincts n} ≃
      {A : Finset ℕ // ∑ a ∈ A, (2 * a + 1) = n} where
  toFun p :=
    ⟨p.1.parts.toFinset.image (· / 2), by
      have hp : (∀ k ∈ p.1.parts, ¬ Even k) ∧ p.1.parts.Nodup := by
        simpa [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
          Nat.Partition.distincts] using p.2
      obtain ⟨hodd, hnodup⟩ := hp
      rw [Finset.sum_image]
      · have hcongr : ∑ k ∈ p.1.parts.toFinset, (2 * (k / 2) + 1) = ∑ k ∈ p.1.parts.toFinset, k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk' : ¬ Even k := hodd k (Multiset.mem_toFinset.mp hk)
            rw [Nat.not_even_iff_odd] at hk'
            obtain ⟨m, rfl⟩ := hk'
            omega
        rw [hcongr]
        change p.1.parts.toFinset.sum id = n
        rw [← Finset.sum_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
          p.1.parts_sum]
      · intro x hx y hy hxy
        have hx' := Nat.not_even_iff_odd.mp (hodd x (Multiset.mem_toFinset.mp hx))
        have hy' := Nat.not_even_iff_odd.mp (hodd y (Multiset.mem_toFinset.mp hy))
        obtain ⟨a, rfl⟩ := hx'
        obtain ⟨b, rfl⟩ := hy'
        dsimp at hxy
        omega⟩
  invFun A :=
    ⟨{ parts := (A.1.image (2 * · + 1)).val
       parts_pos := fun {k} hk ↦ by
         obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hk)
         omega
       parts_sum := by
         rw [Finset.sum_val, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
         simpa only [id_eq] using A.2 },
      by
        simp only [Nat.Partition.oddDistincts, Finset.mem_inter, Nat.Partition.odds,
          Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨fun k hk ↦ ?_, (A.1.image (2 * · + 1)).nodup⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hk)
        exact Nat.not_even_iff_odd.mpr ⟨a, rfl⟩⟩
  left_inv p := by
    dsimp only
    have hp : (∀ k ∈ p.1.parts, ¬ Even k) ∧ p.1.parts.Nodup := by
      simpa [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
        Nat.Partition.distincts] using p.2
    obtain ⟨hodd, hnodup⟩ := hp
    refine Subtype.ext (Nat.Partition.ext ?_)
    have hfin : (p.1.parts.toFinset.image (· / 2)).image (2 * · + 1) = p.1.parts.toFinset := by
      ext k
      simp only [Finset.mem_image, Multiset.mem_toFinset]
      constructor
      · rintro ⟨a, ⟨m, hm, rfl⟩, rfl⟩
        obtain ⟨b, rfl⟩ := Nat.not_even_iff_odd.mp (hodd m hm)
        have heq : 2 * ((2 * b + 1) / 2) + 1 = 2 * b + 1 := by omega
        rwa [heq]
      · intro hk
        obtain ⟨b, rfl⟩ := Nat.not_even_iff_odd.mp (hodd k hk)
        exact ⟨b, ⟨2 * b + 1, hk, by omega⟩, rfl⟩
    change ((p.1.parts.toFinset.image (· / 2)).image (2 * · + 1)).val = p.1.parts
    rw [hfin, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  right_inv A := by
    dsimp only
    refine Subtype.ext ?_
    ext a
    simp only [Finset.mem_image, Multiset.mem_toFinset, Finset.mem_val]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      have heq : (2 * b + 1) / 2 = b := by omega
      rwa [heq]
    · intro ha
      exact ⟨2 * a + 1, ⟨a, ha, rfl⟩, by omega⟩

@[simp]
theorem oddDistinctsEquivFinset_apply (n : ℕ)
    (p : {p : n.Partition // p ∈ Nat.Partition.oddDistincts n}) :
    (oddDistinctsEquivFinset n p : Finset ℕ) = p.1.parts.toFinset.image (· / 2) :=
  rfl

@[simp]
theorem oddDistinctsEquivFinset_symm_apply_parts (n : ℕ)
    (A : {A : Finset ℕ // ∑ a ∈ A, (2 * a + 1) = n}) :
    ((oddDistinctsEquivFinset n).symm A : n.Partition).parts = (A.1.image (2 * · + 1)).val :=
  rfl

/-- **Sylvester's hook-folding bijection**: for every `n : ℕ`, self-conjugate partitions of `n`
correspond bijectively to partitions of `n` into distinct odd parts by folding each diagonal hook
of length `2 * a + 1` into an odd part. -/
def selfConjugatesEquivOddDistincts (n : ℕ) :
    {p : n.Partition // p ∈ selfConjugates n} ≃
      {p : n.Partition // p ∈ Nat.Partition.oddDistincts n} :=
  ((selfConjCardEquivPartition n).symm.trans
    (selfConjCardEquivFinset n)).trans (oddDistinctsEquivFinset n).symm

@[simp]
theorem selfConjugatesEquivOddDistincts_apply_parts (n : ℕ)
    (p : {p : n.Partition // p ∈ selfConjugates n}) :
    (selfConjugatesEquivOddDistincts n p : n.Partition).parts =
      ((YoungDiagram.ofPartition p.1).frobeniusTop.image (2 * · + 1)).val :=
  rfl

@[simp]
theorem ofPartition_selfConjugatesEquivOddDistincts_symm (n : ℕ)
    (p : {p : n.Partition // p ∈ Nat.Partition.oddDistincts n}) :
    YoungDiagram.ofPartition ((selfConjugatesEquivOddDistincts n).symm p : n.Partition) =
      YoungDiagram.ofFrobeniusSets (p.1.parts.toFinset.image (· / 2))
        (p.1.parts.toFinset.image (· / 2)) rfl := by
  simp [selfConjugatesEquivOddDistincts]

/-- **Sylvester's theorem**: for every `n : ℕ`, the number `sc(n)` of self-conjugate partitions of
`n` equals the number `q^\star(n)` of partitions of `n` into distinct odd parts. -/
theorem sc_eq_qStar (n : ℕ) : sc n = qStar n := by
  rw [sc_def, qStar_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (selfConjugatesEquivOddDistincts n)

end Papers.arxiv_2312_02933

end
