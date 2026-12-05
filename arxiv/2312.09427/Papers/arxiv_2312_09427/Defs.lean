module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Jiang, "The doubly asymmetric simple
   exclusion process, the colored Boolean process, and the restricted random growth model",
   arXiv:2312.09427 (arXiv:2312.09427v1), https://arxiv.org/abs/2312.09427v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Young.RowLens
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Basic

import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# State Spaces, Projections, Cardinalities, and Transition Matrices for DASEP, CBP, and RRG
Formalizes the finite state spaces, Young diagram projections, permutation fibers, multinomial
cardinalities, cyclic bonds, Young diagram covering relations, and parametric $\mathbb{Q}$-algebra
transition matrices for $\mathrm{DASEP}(n,p,q)$, $\mathrm{CBP}(n,p,q)$, and
$\mathrm{RRG}(n,p,q)$ from `dasep.tex` (`arXiv:2312.09427v1`,
Sections 1–3).
## Main declarations (in `Papers.arxiv_2312_09427`)
* State spaces: `BinaryWord`, `DASEPState`, `RectDiagram`, `CBPState`,
  `RectDiagram.equivAntitoneTuple`, `trivialRectDiagram`, `BinaryWord.toDASEPState`, `partMult`.
* Projections and fibers: `dasepToWord`, `dasepToPartition`, `dasepToCBP`,
  `surjective_dasepToCBP`, `cbpToRRG`, `surjective_cbpToRRG`, `partPermSet`, `alignedPermSet`.
* Cardinalities: `card_binaryWord`, `card_alignedPermSet`, `card_partPermSet`,
  `card_partPermSet_eq_choose_mul_card_alignedPermSet`, `example_1_3_card`.
* Cyclic bonds & covers: `cycNext`, `swapAdj`, `cycShift`, `partCoverUp`, `partCoverDown`.
* Transition matrices: `dasepOffDiag`, `dasepMatrix`, `cbpOffDiag`, `cbpMatrix`, `rrgOffDiag`,
  `rrgMatrix`, `sum_dasepMatrix_row`, `dasepMatrix_cycShift`,
  `dasepMatrix_eq_piecewise_of_three_le`, `sum_cbpMatrix_row`,
  `cbpMatrix_eq_piecewise_of_three_le`, `sum_rrgMatrix_row`.
## Source correspondence
`dasep.tex` (`arXiv:2312.09427v1`, Sections 1–3):
* Section 1, Definition 1.1 & Remark 1.2: `DASEPState`, `dasepOffDiag`,
  `dasepMatrix`, `sum_dasepMatrix_row`, `dasepMatrix_eq_piecewise_of_three_le`, `cycNext`,
  `cycShift`, `dasepMatrix_cycShift`.
* Section 1, fiber cardinalities & Example 1.3: `BinaryWord`, `partPermSet`, `alignedPermSet`,
  `card_binaryWord`, `card_alignedPermSet`, `card_partPermSet`, `example_1_3_card`.
* Section 2, Definition 2.1: `CBPState`, `cbpOffDiag`,
  `cbpMatrix`, `sum_cbpMatrix_row`, `cbpMatrix_eq_piecewise_of_three_le`, `dasepToCBP`,
  `surjective_dasepToCBP`.
* Section 3, covering relations & Definition 3.2: `RectDiagram`,
  `partCoverUp`, `partCoverDown`, `rrgOffDiag`, `rrgMatrix`, `sum_rrgMatrix_row`,
  `rrgMatrix_apply_of_partCoverUp`, `rrgMatrix_apply_of_partCoverDown`, `cbpToRRG`,
  `surjective_cbpToRRG`.
## Formalization Notes
In Section 1 (Definition 1.1) and Section 2 (Definition 2.1), the interior adjacent-swap clause
and the wrap-around $(1, n)$-swap clause overlap when $n = 2$ (where $q = 1 < n$ is admissible).
Summing uniformly over all $n$ cyclic bonds `r : Fin n` in `dasepOffDiag` and `cbpOffDiag` agrees
with the piecewise bullet formulas for all $n \ge 3$ (`dasepMatrix_eq_piecewise_of_three_le`,
`cbpMatrix_eq_piecewise_of_three_le`) while preserving cyclic symmetry and strong lumpability at
$n = 2$.
-/

@[expose] public section
open scoped BigOperators Matrix
open Finset

namespace Papers.arxiv_2312_09427

/-! ### 1. State spaces, rectangular Young diagrams, and part multiplicities -/

/-- Binary occupancy words $w \in S_n(1^q 0^{n-q})$ of length $n$ with $q$ ones. -/
abbrev BinaryWord (n q : ℕ) : Type :=
  { w : Fin n → ℕ // (∀ i, w i ≤ 1) ∧ (Finset.univ.filter fun i ↦ 0 < w i).card = q }

/-- Configurations $\mu \in \Gamma_n^{p,q}$ of $\mathrm{DASEP}(n, p, q)$: site tuples
$\mu : \mathrm{Fin}\,n \to \mathbb{N}$ bounded by $p$ with exactly $q$ occupied sites. -/
abbrev DASEPState (n p q : ℕ) : Type :=
  { μ : Fin n → ℕ // (∀ i, μ i ≤ p) ∧ (Finset.univ.filter fun i ↦ 0 < μ i).card = q }

/-- Rectangular Young diagrams $\lambda \in \chi^{p,q}$ with $\ell(\lambda) = q$ and
$\lambda_1 \le p$. -/
abbrev RectDiagram (p q : ℕ) : Type :=
  { lam : YoungDiagram // lam.colLen 0 = q ∧ lam.rowLen 0 ≤ p }

/-- Configurations $(w, \lambda) \in \Omega_n^{p,q}$ of $\mathrm{CBP}(n, p, q)$. -/
abbrev CBPState (n p q : ℕ) : Type := BinaryWord n q × RectDiagram p q

/-- Decidable equality on `RectDiagram p q` from `YoungDiagram.cells`. -/
instance instDecidableEqRectDiagram (p q : ℕ) : DecidableEq (RectDiagram p q) :=
  fun a b ↦ decidable_of_iff (a.1.cells = b.1.cells) (by rw [Subtype.ext_iff, YoungDiagram.ext_iff])

/-- Equivalence between `DASEPState n p q` and bounded functions `Fin n → Fin (p + 1)` with `q`
nonzero entries. -/
def DASEPState.equivFin (n p q : ℕ) :
    DASEPState n p q ≃
      { f : Fin n → Fin (p + 1) // (Finset.univ.filter fun i ↦ 0 < (f i : ℕ)).card = q } where
  toFun μ := ⟨fun i ↦ ⟨μ.1 i, Nat.lt_succ_of_le (μ.2.1 i)⟩, μ.2.2⟩
  invFun f := ⟨fun i ↦ (f.1 i : ℕ), ⟨fun i ↦ Nat.le_of_lt_succ (f.1 i).isLt, f.2⟩⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ Fin.ext rfl)

/-- Finite state-space instance for `DASEPState n p q` (and `BinaryWord n q` at $p = 1$). -/
instance instFintypeDASEPState (n p q : ℕ) : Fintype (DASEPState n p q) :=
  Fintype.ofEquiv _ (DASEPState.equivFin n p q).symm
lemma RectDiagram.one_le_rowLen {p q : ℕ} (lam : RectDiagram p q) (r : Fin q) :
    1 ≤ lam.1.rowLen r := by
  have hlt : (r : ℕ) < lam.1.colLen 0 := by rw [lam.2.1]; exact r.isLt
  exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
lemma RectDiagram.rowLen_le {p q : ℕ} (lam : RectDiagram p q) (r : ℕ) :
    lam.1.rowLen r ≤ p := (lam.1.rowLen_anti 0 r (Nat.zero_le r)).trans lam.2.2
lemma RectDiagram.rowLen_eq_zero_of_le {p q : ℕ} (lam : RectDiagram p q) {r : ℕ} (hr : q ≤ r) :
    lam.1.rowLen r = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.2.1.le.trans hr)

/-- Equivalence between `RectDiagram p q` ($\chi^{p,q}$) and weakly decreasing $q$-tuples in
$[1, p]$. -/
def RectDiagram.equivAntitoneTuple (p q : ℕ) :
    RectDiagram p q ≃ { f : Fin q → ℕ // Antitone f ∧ ∀ r, 1 ≤ f r ∧ f r ≤ p } where
  toFun lam := ⟨fun r ↦ lam.1.rowLen r,
    ⟨fun _ _ hij ↦ lam.1.rowLen_anti _ _ hij,
     fun r ↦ ⟨RectDiagram.one_le_rowLen lam r, RectDiagram.rowLen_le lam r⟩⟩⟩
  invFun f := ⟨YoungDiagram.ofRowLensFin f.1 f.2.1, by
    refine ⟨?_, ?_⟩
    · rw [YoungDiagram.colLen_ofRowLensFin]
      have hflt : (univ.filter fun i : Fin q ↦ 0 < f.1 i) = univ :=
        filter_true_of_mem fun i _ ↦ (f.2.2 i).1
      rw [hflt, card_univ, Fintype.card_fin]
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f.1 f.2.1 (Nat.zero_le 0)]
        exact Nat.zero_le p
      · exact (YoungDiagram.rowLen_ofRowLensFin f.1 f.2.1 ⟨0, hq⟩).trans_le (f.2.2 ⟨0, hq⟩).2⟩
  left_inv lam := Subtype.ext (YoungDiagram.ofRowLensFin_rowLen lam.1 lam.2.1.le)
  right_inv f := Subtype.ext (funext fun r ↦ YoungDiagram.rowLen_ofRowLensFin f.1 f.2.1 r)
@[simp, grind =]
lemma RectDiagram.equivAntitoneTuple_apply (p q : ℕ) (lam : RectDiagram p q) (r : Fin q) :
    (RectDiagram.equivAntitoneTuple p q lam).1 r = lam.1.rowLen r := rfl
@[simp, grind =]
lemma RectDiagram.equivAntitoneTuple_symm_apply (p q : ℕ)
    (f : { f : Fin q → ℕ // Antitone f ∧ ∀ r, 1 ≤ f r ∧ f r ≤ p }) :
    ((RectDiagram.equivAntitoneTuple p q).symm f).1 = YoungDiagram.ofRowLensFin f.1 f.2.1 := rfl

/-- Finite state-space instance for `RectDiagram p q` via `Fin q → Fin (p + 1)`. -/
instance instFintypeRectDiagram (p q : ℕ) : Fintype (RectDiagram p q) := by
  let e : { f : Fin q → ℕ // Antitone f ∧ ∀ r, 1 ≤ f r ∧ f r ≤ p } ≃
      { g : Fin q → Fin (p + 1) // Antitone (fun r ↦ (g r : ℕ)) ∧ ∀ r, 1 ≤ (g r : ℕ) } :=
    ⟨fun f ↦ ⟨fun r ↦ ⟨f.1 r, Nat.lt_succ_of_le (f.2.2 r).2⟩, ⟨f.2.1, fun r ↦ (f.2.2 r).1⟩⟩,
     fun g ↦ ⟨fun r ↦ (g.1 r : ℕ), ⟨g.2.1, fun r ↦ ⟨g.2.2 r, Nat.le_of_lt_succ (g.1 r).isLt⟩⟩⟩,
     fun _ ↦ rfl, fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)⟩
  exact Fintype.ofEquiv _ ((RectDiagram.equivAntitoneTuple p q).trans e).symm

/-- Canonical binary word $1^q 0^{n-q}$ of length $n$ with ones in the first $q$ positions. -/
def trivialBinaryWord (n q : ℕ) (hq : q ≤ n) : BinaryWord n q :=
  ⟨fun i ↦ if (i : ℕ) < q then 1 else 0,
    ⟨fun i ↦ by dsimp only; split_ifs <;> omega, by
      rw [← card_range q]
      refine Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ)) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and] at hi
        rw [mem_range]; by_contra hge; simp [hge] at hi
      · have halt : a < q := mem_range.mp ha
        exact ⟨⟨a, halt.trans_le hq⟩, by simp [halt], rfl⟩⟩⟩

/-- Canonical rectangular Young diagram $1^q \in \chi^{p,q}$ having $q$ rows of length $1$. -/
def trivialRectDiagram (p q : ℕ) (hp : 1 ≤ p) : RectDiagram p q :=
  (RectDiagram.equivAntitoneTuple p q).symm ⟨fun _ ↦ 1, antitone_const, fun _ ↦ ⟨le_rfl, hp⟩⟩
lemma trivialRectDiagram_def (p q : ℕ) (hp : 1 ≤ p) : trivialRectDiagram p q hp =
    (RectDiagram.equivAntitoneTuple p q).symm
      ⟨fun _ ↦ 1, antitone_const, fun _ ↦ ⟨le_rfl, hp⟩⟩ := rfl
@[simp, grind =] lemma rowLen_trivialRectDiagram {p q : ℕ} (hp : 1 ≤ p) (r : Fin q) :
    (trivialRectDiagram p q hp).1.rowLen r = 1 := by simp [trivialRectDiagram]
@[simp, grind =] lemma card_trivialRectDiagram {p q : ℕ} (hp : 1 ≤ p) :
    (trivialRectDiagram p q hp).1.card = q := by simp [trivialRectDiagram]

/-- Embed $w \in S_n(1^q 0^{n-q})$ into $\Gamma_n^{p,q}$ as a species-$1$ configuration. -/
def BinaryWord.toDASEPState {n p q : ℕ} (hp : 1 ≤ p) (w : BinaryWord n q) : DASEPState n p q :=
  ⟨w.1, ⟨fun i ↦ (w.2.1 i).trans hp, w.2.2⟩⟩
lemma BinaryWord.toDASEPState_def {n p q : ℕ} (hp : 1 ≤ p) (w : BinaryWord n q) :
    (w.toDASEPState hp).1 = w.1 := rfl
@[simp, grind =] lemma BinaryWord.toDASEPState_val {n p q : ℕ} (hp : 1 ≤ p) (w : BinaryWord n q)
    (i : Fin n) : (w.toDASEPState hp).1 i = w.1 i := rfl

/-- Embedding binary words into `DASEPState n p q` is injective. -/
theorem BinaryWord.toDASEPState_injective {n p q : ℕ} (hp : 1 ≤ p) :
    Function.Injective (BinaryWord.toDASEPState (n := n) (q := q) hp) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : DASEPState n p q ↦ x.1) h)

theorem nonempty_binaryWord {n q : ℕ} (hq : q ≤ n) : Nonempty (BinaryWord n q) :=
  ⟨trivialBinaryWord n q hq⟩

theorem nonempty_rectDiagram {p q : ℕ} (hp : 1 ≤ p) : Nonempty (RectDiagram p q) :=
  ⟨trivialRectDiagram p q hp⟩

theorem nonempty_dasepState {n p q : ℕ} (hp : 1 ≤ p) (hq : q ≤ n) :
    Nonempty (DASEPState n p q) := ⟨(trivialBinaryWord n q hq).toDASEPState hp⟩

theorem nonempty_cbpState {n p q : ℕ} (hp : 1 ≤ p) (hq : q ≤ n) : Nonempty (CBPState n p q) :=
  ⟨(trivialBinaryWord n q hq, trivialRectDiagram p q hp)⟩

instance instNonemptyRectDiagram {p q : ℕ} [NeZero p] : Nonempty (RectDiagram p q) :=
  nonempty_rectDiagram (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p))

instance instNonemptyDASEPState {n p q : ℕ} [NeZero p] [Fact (q ≤ n)] :
    Nonempty (DASEPState n p q) :=
  nonempty_dasepState (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)) Fact.out

/-- Multiplicity $m_i(\lambda)$ of parts equal to $i$ in a Young diagram $\lambda$. -/
def partMult (lam : YoungDiagram) (i : ℕ) : ℕ := lam.rowLens.count i
lemma partMult_def (lam : YoungDiagram) (i : ℕ) : partMult lam i = lam.rowLens.count i := rfl
@[simp, grind =]
lemma partMult_zero (lam : YoungDiagram) : partMult lam 0 = 0 :=
  List.count_eq_zero_of_not_mem fun h0 ↦ (lam.pos_of_mem_rowLens 0 h0).false

/-- Two Young diagrams are equal iff they have the same multiplicities of all positive parts. -/
theorem eq_of_partMult_eq {μ ν : YoungDiagram} (h : ∀ i, 0 < i → partMult μ i = partMult ν i) :
    μ = ν := by
  have hperm : μ.rowLens.Perm ν.rowLens := by
    rw [List.perm_iff_count]; intro a; rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact (partMult_zero μ).trans (partMult_zero ν).symm
    · exact h a ha
  exact YoungDiagram.equivListRowLens.injective
    (Subtype.ext (hperm.eq_of_sortedGE μ.rowLens_sorted ν.rowLens_sorted))

theorem RectDiagram.eq_of_partMult_eq {p q : ℕ} {μ ν : RectDiagram p q}
    (h : ∀ i, 0 < i → partMult μ.1 i = partMult ν.1 i) : μ = ν :=
  Subtype.ext (Papers.arxiv_2312_09427.eq_of_partMult_eq h)

/-- For $\lambda \in \chi^{p,q}$, $m_i(\lambda)$ counts row indices $r \in \mathrm{Fin}\,q$ with
$\lambda_r = i$. -/
theorem partMult_eq_card_filter {p q : ℕ} (lam : RectDiagram p q) (i : ℕ) :
    partMult lam.1 i = (univ.filter fun r : Fin q ↦ lam.1.rowLen r = i).card := by
  rw [partMult_def, ← Multiset.coe_count, Multiset.count_eq_card_filter_eq,
    YoungDiagram.card_filter_coe_rowLens, lam.2.1]
  refine (Finset.card_bij (fun (r : Fin q) _ ↦ (r : ℕ)) (fun r hr ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ?_)).symm
  · rw [mem_filter] at hr; exact mem_filter.mpr ⟨mem_range.mpr r.isLt, hr.2.symm⟩
  · rw [mem_filter, mem_range] at ha
    exact ⟨⟨a, ha.1⟩, mem_filter.mpr ⟨mem_univ _, ha.2.symm⟩, rfl⟩
lemma partMult_eq_zero_of_lt {p q : ℕ} (lam : RectDiagram p q) {i : ℕ} (hi : p < i) :
    partMult lam.1 i = 0 := by
  rw [partMult_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
  exact fun r _ hEq ↦ absurd (hEq ▸ RectDiagram.rowLen_le lam r) (not_le_of_gt hi)

/-- For $\lambda \in \chi^{p,q}$, $\sum_{i=1}^p m_i(\lambda) = q$. -/
theorem sum_partMult_Icc {p q : ℕ} (lam : RectDiagram p q) :
    ∑ i ∈ Icc 1 p, partMult lam.1 i = q := by
  simp_rw [partMult_eq_card_filter]
  have hmaps : ∀ r ∈ (univ : Finset (Fin q)), lam.1.rowLen r ∈ Icc 1 p :=
    fun r _ ↦ mem_Icc.mpr ⟨RectDiagram.one_le_rowLen lam r, RectDiagram.rowLen_le lam r⟩
  rw [← card_eq_sum_card_fiberwise hmaps, card_univ, Fintype.card_fin]

/-- For $\lambda \in \chi^{p,q}$, $\sum_{i=1}^p i\,m_i(\lambda) = |\lambda|$. -/
theorem sum_mul_partMult_Icc {p q : ℕ} (lam : RectDiagram p q) :
    ∑ i ∈ Icc 1 p, i * partMult lam.1 i = lam.1.card := by
  have hmaps : ∀ r ∈ (univ : Finset (Fin q)), lam.1.rowLen r ∈ Icc 1 p :=
    fun r _ ↦ mem_Icc.mpr ⟨RectDiagram.one_le_rowLen lam r, RectDiagram.rowLen_le lam r⟩
  have hterm : ∀ i ∈ Icc 1 p, i * partMult lam.1 i =
      ∑ r ∈ univ.filter (fun r : Fin q ↦ lam.1.rowLen r = i), lam.1.rowLen r := fun i _ ↦ by
    rw [partMult_eq_card_filter, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun r hr ↦ ((mem_filter.mp hr).2).symm
  rw [sum_congr rfl hterm, sum_fiberwise_of_maps_to hmaps,
    Fin.sum_univ_eq_sum_range (fun r ↦ lam.1.rowLen r) q,
    ← YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.2.1.le]
@[simp, grind =]
theorem partMult_trivialRectDiagram {p q : ℕ} (hp : 1 ≤ p) (i : ℕ) :
    partMult (trivialRectDiagram p q hp).1 i = if i = 1 then q else 0 := by
  rw [partMult_eq_card_filter]; by_cases hi : i = 1 <;> simp [hi, Ne.symm]

/-! ### 2. Projections to CBP and RRG and permutation fibers -/

/-- Projection from $\mu \in \Gamma_n^{p,q}$ to its binary word $w \in S_n(1^q 0^{n-q})$. -/
def dasepToWord {n p q : ℕ} (μ : DASEPState n p q) : BinaryWord n q :=
  ⟨fun i ↦ if 0 < μ.1 i then 1 else 0,
    ⟨fun i ↦ by dsimp only; split_ifs <;> omega, by
      have hflt : (univ.filter fun i : Fin n ↦ 0 < (if 0 < μ.1 i then 1 else 0)) =
          univ.filter (fun i : Fin n ↦ 0 < μ.1 i) := by
        ext i; by_cases h : 0 < μ.1 i <;> simp [h]
      rw [hflt, μ.2.2]⟩⟩
lemma dasepToWord_def {n p q : ℕ} (μ : DASEPState n p q) :
    (dasepToWord μ).1 = fun i ↦ if 0 < μ.1 i then 1 else 0 := rfl
@[simp, grind =] lemma dasepToWord_val {n p q : ℕ} (μ : DASEPState n p q) (i : Fin n) :
    (dasepToWord μ).1 i = if 0 < μ.1 i then 1 else 0 := rfl
@[grind =]
lemma dasepToWord_pos_iff {n p q : ℕ} (μ : DASEPState n p q) (i : Fin n) :
    0 < (dasepToWord μ).1 i ↔ 0 < μ.1 i := by by_cases h : 0 < μ.1 i <;> simp [h]
@[grind =]
lemma dasepToWord_eq_zero_iff {n p q : ℕ} (μ : DASEPState n p q) (i : Fin n) :
    (dasepToWord μ).1 i = 0 ↔ μ.1 i = 0 := by
  by_cases h : μ.1 i = 0 <;> simp [dasepToWord_val, h, Nat.pos_iff_ne_zero]
@[simp, grind =]
lemma dasepToWord_toDASEPState {n p q : ℕ} (hp : 1 ≤ p) (w : BinaryWord n q) :
    dasepToWord (w.toDASEPState hp) = w := by
  ext i; have hw := w.2.1 i; rw [dasepToWord_val, BinaryWord.toDASEPState_val]; split_ifs <;> omega

/-- Multiset of positive site values of a DASEP state $\mu \in \Gamma_n^{p,q}$. -/
def posPartsMultiset {n p q : ℕ} (μ : DASEPState n p q) : Multiset ℕ :=
  ((univ.filter fun k : Fin n ↦ 0 < μ.1 k).val).map μ.1
private lemma mem_posPartsMultiset_imp {n p q : ℕ} (μ : DASEPState n p q) {x : ℕ}
    (hx : x ∈ posPartsMultiset μ) : 0 < x ∧ x ≤ p := by
  rcases Multiset.mem_map.mp hx with ⟨k, hk, rfl⟩
  exact ⟨(mem_filter.mp (Finset.mem_def.mpr hk)).2, μ.2.1 k⟩
private lemma card_posPartsMultiset {n p q : ℕ} (μ : DASEPState n p q) :
    Multiset.card (posPartsMultiset μ) = q := by
  rw [posPartsMultiset, Multiset.card_map, ← Finset.card_def, μ.2.2]

/-- Projection from $\mu \in \Gamma_n^{p,q}$ to the Young diagram $\lambda \in \chi^{p,q}$ of
sorted positive parts of $\mu$. -/
def dasepToPartition {n p q : ℕ} (μ : DASEPState n p q) : RectDiagram p q :=
  ⟨YoungDiagram.ofRowLens ((posPartsMultiset μ).sort (· ≥ ·))
      (Multiset.pairwise_sort (posPartsMultiset μ) (· ≥ ·)).sortedGE,
    by
      have hpos : ∀ x ∈ (posPartsMultiset μ).sort (· ≥ ·), 0 < x := fun x hx ↦
        (mem_posPartsMultiset_imp μ ((Multiset.mem_sort (· ≥ ·)).mp hx)).1
      have hcol : (YoungDiagram.ofRowLens ((posPartsMultiset μ).sort (· ≥ ·))
          (Multiset.pairwise_sort (posPartsMultiset μ) (· ≥ ·)).sortedGE).colLen 0 = q := by
        rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens hpos,
          Multiset.length_sort, card_posPartsMultiset]
      refine ⟨hcol, ?_⟩
      rcases Nat.eq_zero_or_pos ((posPartsMultiset μ).sort (· ≥ ·)).length with h0 | hlt
      · have hq0 : q = 0 := by
          rw [← card_posPartsMultiset μ, ← Multiset.length_sort (r := (· ≥ ·)), h0]
        rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans hq0).le]; exact Nat.zero_le p
      · have hle : ((posPartsMultiset μ).sort (· ≥ ·))[0] ≤ p :=
          (mem_posPartsMultiset_imp μ
            ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt))).2
        exact (YoungDiagram.rowLen_ofRowLens ⟨0, hlt⟩).trans_le hle⟩
private lemma rowLens_dasepToPartition {n p q : ℕ} (μ : DASEPState n p q) :
    (dasepToPartition μ).1.rowLens = (posPartsMultiset μ).sort (· ≥ ·) :=
  YoungDiagram.rowLens_ofRowLens_eq_self
    (hw := (Multiset.pairwise_sort (posPartsMultiset μ) (· ≥ ·)).sortedGE) fun _ hx ↦
      (mem_posPartsMultiset_imp μ ((Multiset.mem_sort (· ≥ ·)).mp hx)).1

/-- For $0 < i$, $m_i(\text{dasepToPartition}\,\mu) = |\{k \mid \mu_k = i\}|$. -/
theorem partMult_dasepToPartition {n p q : ℕ} (μ : DASEPState n p q) {i : ℕ} (hi : 0 < i) :
    partMult (dasepToPartition μ).1 i = (univ.filter fun k : Fin n ↦ μ.1 k = i).card := by
  rw [partMult_def, rowLens_dasepToPartition, ← Multiset.coe_count, Multiset.sort_eq,
    posPartsMultiset, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
    ← Finset.filter_val, ← Finset.card_def]
  congr 1; ext k; simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨_, hEq⟩ ↦ hEq.symm, fun hk ↦ ⟨hk ▸ hi, hk.symm⟩⟩

/-- The total cell count $|\lambda|$ of `dasepToPartition μ` equals $\sum_k \mu_k$. -/
theorem card_dasepToPartition {n p q : ℕ} (μ : DASEPState n p q) :
    (dasepToPartition μ).1.card = ∑ k : Fin n, μ.1 k := by
  rw [← YoungDiagram.sum_rowLens_eq_card, rowLens_dasepToPartition, ← Multiset.sum_coe,
    Multiset.sort_eq, posPartsMultiset, ← Finset.sum_eq_multiset_sum]
  refine sum_subset (subset_univ _) fun k _ hk ↦ ?_
  rw [mem_filter] at hk; have : ¬ 0 < μ.1 k := fun hp ↦ hk ⟨mem_univ k, hp⟩; omega
@[simp, grind =]
theorem dasepToPartition_toDASEPState {n p q : ℕ} (hp : 1 ≤ p) (w : BinaryWord n q) :
    dasepToPartition (w.toDASEPState hp) = trivialRectDiagram p q hp := by
  refine RectDiagram.eq_of_partMult_eq fun i hi ↦ ?_
  rw [partMult_dasepToPartition _ hi, partMult_trivialRectDiagram]
  by_cases hi1 : i = 1
  · subst hi1; simp only [↓reduceIte]
    have hflt : (univ.filter fun k : Fin n ↦ (w.toDASEPState hp).1 k = 1) =
        univ.filter (fun k : Fin n ↦ 0 < w.1 k) := by
      ext k; have hwk := w.2.1 k; rw [mem_filter, mem_filter]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨mem_univ _, by rw [BinaryWord.toDASEPState_val] at h; omega⟩,
        fun ⟨_, h⟩ ↦ ⟨mem_univ _, by rw [BinaryWord.toDASEPState_val]; omega⟩⟩
    rw [hflt]; exact w.2.2
  · simp only [hi1, ↓reduceIte, card_eq_zero, filter_eq_empty_iff]
    intro k _ hk; have hwk := w.2.1 k; simp only [BinaryWord.toDASEPState_val] at hk; omega

/-- Lumping projection $f : \Gamma_n^{p,q} \to \Omega_n^{p,q}$ from $\mathrm{DASEP}(n, p, q)$ to
$\mathrm{CBP}(n, p, q)$. -/
def dasepToCBP {n p q : ℕ} (μ : DASEPState n p q) : CBPState n p q :=
  (dasepToWord μ, dasepToPartition μ)
lemma dasepToCBP_def {n p q : ℕ} (μ : DASEPState n p q) :
    dasepToCBP μ = (dasepToWord μ, dasepToPartition μ) := rfl
@[simp, grind =] lemma dasepToCBP_fst {n p q : ℕ} (μ : DASEPState n p q) :
    (dasepToCBP μ).1 = dasepToWord μ := rfl
@[simp, grind =] lemma dasepToCBP_snd {n p q : ℕ} (μ : DASEPState n p q) :
    (dasepToCBP μ).2 = dasepToPartition μ := rfl
@[simp, grind =] lemma dasepToCBP_toDASEPState {n p q : ℕ} (hp : 1 ≤ p) (w : BinaryWord n q) :
    dasepToCBP (w.toDASEPState hp) = (w, trivialRectDiagram p q hp) := by simp [dasepToCBP]

/-- The projection `dasepToCBP` from `DASEPState n p q` onto `CBPState n p q` is surjective. -/
theorem surjective_dasepToCBP {n p q : ℕ} :
    Function.Surjective (dasepToCBP (n := n) (p := p) (q := q)) := by
  rintro ⟨w, lam⟩
  let S : Finset (Fin n) := univ.filter fun k ↦ 0 < w.1 k
  have hS : S.card = q := w.2.2
  let e : S ≃o Fin q := (S.orderIsoOfFin hS).symm
  let μfn : Fin n → ℕ := fun k ↦ if hk : k ∈ S then lam.1.rowLen (e ⟨k, hk⟩) else 0
  have hbd : ∀ k, μfn k ≤ p := fun k ↦ by
    dsimp [μfn]; split_ifs with hk; exacts [RectDiagram.rowLen_le lam _, Nat.zero_le p]
  have hpos_eq : (univ.filter fun k : Fin n ↦ 0 < μfn k) = S := by
    ext k; simp only [mem_filter, mem_univ, true_and, μfn]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceDIte, iff_true]; exact RectDiagram.one_le_rowLen lam (e ⟨k, hk⟩)
    · simp [hk]
  let μ : DASEPState n p q := ⟨μfn, ⟨hbd, by rw [hpos_eq, hS]⟩⟩
  refine ⟨μ, Prod.ext ?_ ?_⟩
  · ext k; have hwk := w.2.1 k
    by_cases hk : k ∈ S
    · have hwpos : 0 < w.1 k := (mem_filter.mp hk).2
      have hpos : 0 < μ.1 k := (mem_filter.mp (hpos_eq.symm ▸ hk : k ∈ univ.filter _)).2
      simp only [dasepToCBP_fst, dasepToWord_val, hpos, ↓reduceIte]; omega
    · have hwn0 : ¬ 0 < w.1 k := fun hp ↦ hk (mem_filter.mpr ⟨mem_univ k, hp⟩)
      have hn0 : ¬ 0 < μ.1 k := fun hp ↦ hk (hpos_eq ▸ mem_filter.mpr ⟨mem_univ k, hp⟩)
      simp only [dasepToCBP_fst, dasepToWord_val, hn0, ↓reduceIte]; omega
  · refine RectDiagram.eq_of_partMult_eq fun i hi ↦ ?_
    rw [dasepToCBP_snd, partMult_dasepToPartition μ hi, partMult_eq_card_filter]
    refine (Finset.card_bij (fun (r : Fin q) _ ↦ (e.symm r).1) (fun r hr ↦ ?_)
      (fun _ _ _ _ hEq ↦ e.symm.injective (Subtype.ext hEq)) (fun k hk ↦ ?_)).symm
    · rw [mem_filter] at hr ⊢; refine ⟨mem_univ _, ?_⟩
      have hkS : (e.symm r).1 ∈ S := (e.symm r).2
      change μfn (e.symm r).1 = i; simp only [μfn, hkS, ↓reduceDIte]
      have hsub : (⟨(e.symm r).1, hkS⟩ : S) = e.symm r := Subtype.ext rfl
      rw [hsub, e.apply_symm_apply]; exact hr.2
    · rw [mem_filter] at hk; have hk_eq : μfn k = i := hk.2
      have hkS : k ∈ S := by by_contra hnk; simp only [μfn, hnk, ↓reduceDIte] at hk_eq; omega
      simp only [μfn, hkS, ↓reduceDIte] at hk_eq
      exact ⟨e ⟨k, hkS⟩, mem_filter.mpr ⟨mem_univ _, hk_eq⟩, by simp⟩

/-- Lumping projection $g : \Omega_n^{p,q} \to \chi^{p,q}$ from $\mathrm{CBP}(n, p, q)$ to
$\mathrm{RRG}(n, p, q)$. -/
def cbpToRRG {n p q : ℕ} (x : CBPState n p q) : RectDiagram p q := x.2
lemma cbpToRRG_def {n p q : ℕ} (x : CBPState n p q) : cbpToRRG x = x.2 := rfl
@[simp, grind =] lemma cbpToRRG_apply {n p q : ℕ} (x : CBPState n p q) : cbpToRRG x = x.2 := rfl

/-- When $q \le n$, `cbpToRRG` from `CBPState n p q` onto `RectDiagram p q` is surjective. -/
theorem surjective_cbpToRRG {n p q : ℕ} (hq : q ≤ n) :
    Function.Surjective (cbpToRRG (n := n) (p := p) (q := q)) :=
  fun lam ↦ ⟨(trivialBinaryWord n q hq, lam), rfl⟩

/-- Permutation fiber $S_n(\lambda) \subseteq \Gamma_n^{p,q}$ of states with diagram $\lambda$. -/
def partPermSet (n p q : ℕ) (lam : RectDiagram p q) : Finset (DASEPState n p q) :=
  univ.filter fun μ ↦ dasepToPartition μ = lam
lemma partPermSet_def (n p q : ℕ) (lam : RectDiagram p q) :
    partPermSet n p q lam = univ.filter fun μ ↦ dasepToPartition μ = lam := rfl
@[simp, grind =] lemma mem_partPermSet_iff {n p q : ℕ} {lam : RectDiagram p q}
    {μ : DASEPState n p q} : μ ∈ partPermSet n p q lam ↔ dasepToPartition μ = lam := by
  simp [partPermSet]
lemma mem_partPermSet_iff_card_filter {n p q : ℕ} {lam : RectDiagram p q}
    {μ : DASEPState n p q} :
    μ ∈ partPermSet n p q lam ↔
      ∀ i, 0 < i → (univ.filter fun k : Fin n ↦ μ.1 k = i).card = partMult lam.1 i := by
  rw [mem_partPermSet_iff]
  refine ⟨fun h i hi ↦ h ▸ (partMult_dasepToPartition μ hi).symm, fun h ↦
    RectDiagram.eq_of_partMult_eq fun i hi ↦ (partMult_dasepToPartition μ hi).trans (h i hi)⟩

/-- Aligned permutation fiber $S_n^w(\lambda) \subseteq S_n(\lambda)$ of states with diagram
$\lambda$ and occupancy word $w$. -/
def alignedPermSet (n p q : ℕ) (w : BinaryWord n q) (lam : RectDiagram p q) :
    Finset (DASEPState n p q) :=
  univ.filter fun μ ↦ dasepToWord μ = w ∧ dasepToPartition μ = lam
lemma alignedPermSet_def (n p q : ℕ) (w : BinaryWord n q) (lam : RectDiagram p q) :
    alignedPermSet n p q w lam =
      univ.filter fun μ ↦ dasepToWord μ = w ∧ dasepToPartition μ = lam := rfl
@[simp, grind =] lemma mem_alignedPermSet_iff {n p q : ℕ} {w : BinaryWord n q}
    {lam : RectDiagram p q} {μ : DASEPState n p q} :
    μ ∈ alignedPermSet n p q w lam ↔ dasepToWord μ = w ∧ dasepToPartition μ = lam := by
  simp [alignedPermSet]
lemma mem_alignedPermSet_iff_dasepToCBP {n p q : ℕ} {w : BinaryWord n q}
    {lam : RectDiagram p q} {μ : DASEPState n p q} :
    μ ∈ alignedPermSet n p q w lam ↔ dasepToCBP μ = (w, lam) := by
  rw [mem_alignedPermSet_iff, dasepToCBP_def, Prod.mk.injEq]
lemma mem_alignedPermSet_iff_ne_zero {n p q : ℕ} {w : BinaryWord n q} {lam : RectDiagram p q}
    {μ : DASEPState n p q} :
    μ ∈ alignedPermSet n p q w lam ↔
      μ ∈ partPermSet n p q lam ∧ ∀ i : Fin n, (μ.1 i ≠ 0 ↔ w.1 i ≠ 0) := by
  rw [mem_alignedPermSet_iff, mem_partPermSet_iff, and_comm]
  refine and_congr_right fun _ ↦ ⟨fun hw i ↦ by rw [← hw, ne_eq, ne_eq, dasepToWord_eq_zero_iff],
    fun h ↦ ?_⟩
  ext i; have hwi := w.2.1 i; have hi := h i; simp only [dasepToWord_val]; split_ifs <;> omega
@[simp, grind =]
theorem alignedPermSet_toDASEPState {n p q : ℕ} (hp : 1 ≤ p) (w : BinaryWord n q) :
    alignedPermSet n p q w (trivialRectDiagram p q hp) = {w.toDASEPState hp} := by
  ext μ; rw [mem_alignedPermSet_iff, mem_singleton]
  refine ⟨fun ⟨hw, hpart⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have h1 : (univ.filter fun k : Fin n ↦ μ.1 k = 1).card = q := by
    have hpm := partMult_dasepToPartition μ Nat.one_pos
    rw [hpart, partMult_trivialRectDiagram hp 1] at hpm; simpa using hpm.symm
  have hsub : (univ.filter fun k : Fin n ↦ μ.1 k = 1) ⊆ univ.filter fun k : Fin n ↦ 0 < μ.1 k :=
    fun k hk ↦ mem_filter.mpr ⟨mem_univ k, by have := (mem_filter.mp hk).2; omega⟩
  have heq : (univ.filter fun k : Fin n ↦ μ.1 k = 1) = univ.filter fun k : Fin n ↦ 0 < μ.1 k :=
    eq_of_subset_of_card_le hsub (by rw [h1, μ.2.2])
  ext k; have hwk := congr_fun (congr_arg Subtype.val hw) k; simp only [dasepToWord_val] at hwk
  by_cases hpos : 0 < μ.1 k
  · have hk1 : μ.1 k = 1 := (mem_filter.mp (heq ▸ mem_filter.mpr ⟨mem_univ k, hpos⟩ :
      k ∈ univ.filter (fun j : Fin n ↦ μ.1 j = 1))).2
    simp only [hpos, ↓reduceIte] at hwk; simp [hk1, ← hwk]
  · simp only [hpos, ↓reduceIte] at hwk; have hk0 := Nat.eq_zero_of_not_pos hpos; simp [hk0, ← hwk]

/-! ### 3. Multinomial cardinalities and concrete benchmark example -/

/-- Equivalence between `BinaryWord n q` and $q$-element subsets of `Fin n`. -/
def BinaryWord.equivPowersetCard (n q : ℕ) :
    BinaryWord n q ≃ powersetCard q (univ : Finset (Fin n)) where
  toFun w := ⟨univ.filter fun i ↦ 0 < w.1 i, mem_powersetCard.mpr ⟨subset_univ _, w.2.2⟩⟩
  invFun S := ⟨fun i ↦ if i ∈ S.1 then 1 else 0,
    ⟨fun i ↦ by dsimp only; split_ifs <;> omega, by
      have hflt : (univ.filter fun i : Fin n ↦ 0 < (if i ∈ S.1 then 1 else 0)) = S.1 := by
        ext i; by_cases hi : i ∈ S.1 <;> simp [hi]
      rw [hflt, (mem_powersetCard.mp S.2).2]⟩⟩
  left_inv w := by
    ext i; have hwi := w.2.1 i; dsimp only; split_ifs with h
    · have : 0 < w.1 i := (mem_filter.mp h).2; omega
    · have : ¬ 0 < w.1 i := fun hp ↦ h (mem_filter.mpr ⟨mem_univ i, hp⟩); omega
  right_inv S := by ext i; by_cases hi : i ∈ S.1 <;> simp [hi]

/-- The number of binary words in $S_n(1^q 0^{n-q})$ equals $\binom{n}{q}$. -/
theorem card_binaryWord (n q : ℕ) : Fintype.card (BinaryWord n q) = Nat.choose n q := by
  rw [Fintype.card_congr (BinaryWord.equivPowersetCard n q), Fintype.card_coe,
    card_powersetCard, card_univ, Fintype.card_fin]

/-- $|S_n^w(\lambda)| = \binom{q}{m_1(\lambda), \dots, m_p(\lambda)}$. -/
theorem card_alignedPermSet {n p q : ℕ} (w : BinaryWord n q) (lam : RectDiagram p q) :
    (alignedPermSet n p q w lam).card = Nat.multinomial (Icc 1 p) (partMult lam.1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · have hIcc : (Icc 1 0 : Finset ℕ) = ∅ := by ext x; simp
      rw [hIcc, Nat.multinomial_empty]
      have hlam : lam = ⟨⊥, by simp⟩ := Subtype.ext (YoungDiagram.rowLen_injective (funext fun r ↦
        by rw [RectDiagram.rowLen_eq_zero_of_le lam (Nat.zero_le r), YoungDiagram.rowLen_bot]))
      have hw : w = ⟨fun _ ↦ 0, ⟨fun _ ↦ Nat.zero_le 1, by simp⟩⟩ := by
        ext i; have hempty : (univ.filter fun j : Fin n ↦ 0 < w.1 j) = ∅ := card_eq_zero.mp w.2.2
        have hni : i ∉ univ.filter (fun j : Fin n ↦ 0 < w.1 j) := by rw [hempty]; simp
        simp only [mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hni; exact hni
      let μ₀ : DASEPState n 0 0 := ⟨fun _ ↦ 0, ⟨fun _ ↦ le_rfl, by simp⟩⟩
      have hset : alignedPermSet n 0 0 w lam = {μ₀} := by
        ext μ; simp only [mem_alignedPermSet_iff, mem_singleton]
        refine ⟨fun _ ↦ Subtype.ext (funext fun i ↦ Nat.le_zero.mp (μ.2.1 i)), fun h ↦ ?_⟩
        subst h; subst hlam; subst hw
        refine ⟨by ext i; simp [μ₀], RectDiagram.eq_of_partMult_eq fun i hi ↦ ?_⟩
        rw [partMult_dasepToPartition μ₀ hi, partMult_eq_card_filter]; simp [μ₀, Ne.symm hi.ne']
      rw [hset, card_singleton]
    · exact absurd (RectDiagram.one_le_rowLen lam ⟨0, hq⟩)
        (not_le_of_gt (Nat.lt_of_le_of_lt (RectDiagram.rowLen_le lam 0) Nat.one_pos))
  · let S : Finset (Fin n) := univ.filter fun k ↦ 0 < w.1 k
    let eS : Fin q ≃o S := S.orderIsoOfFin w.2.2
    let wt : Fin p → ℕ := fun l ↦ partMult lam.1 (l.1 + 1)
    let embIcc : Fin p ↪ ℕ := ⟨fun l ↦ l.1 + 1, fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)⟩
    have hmapIcc : univ.map embIcc = Icc 1 p := by
      ext x; simp only [mem_map, mem_univ, true_and, mem_Icc]
      exact ⟨fun ⟨l, hl⟩ ↦ by change l.1 + 1 = x at hl; have := l.isLt; omega,
        fun ⟨h1, h2⟩ ↦ ⟨⟨x - 1, by omega⟩, by change (x - 1) + 1 = x; omega⟩⟩
    have hsum : ∑ l : Fin p, wt l = q := by rw [← sum_partMult_Icc lam, ← hmapIcc, sum_map]; rfl
    let eFiber : { μ : DASEPState n p q // μ ∈ alignedPermSet n p q w lam } ≃
        { c : Fin q → Fin p //
          ∀ l : Fin p, (univ.filter fun r : Fin q ↦ c r = l).card = wt l } :=
      { toFun := fun ⟨μ, hμ⟩ ↦ by
          obtain ⟨hwμ, hlamμ⟩ := mem_alignedPermSet_iff.mp hμ
          have hpos : ∀ r : Fin q, 0 < μ.1 (eS r).1 := fun r ↦
            (hwμ ▸ dasepToWord_pos_iff μ (eS r).1).mp (mem_filter.mp (eS r).2).2
          refine ⟨fun r ↦ ⟨μ.1 (eS r).1 - 1, by have := μ.2.1 (eS r).1; have := hpos r; omega⟩,
            fun l ↦ ?_⟩
          have hpart := partMult_dasepToPartition μ (Nat.succ_pos l.1); rw [hlamμ] at hpart
          rw [show wt l = partMult lam.1 (l.1 + 1) from rfl, hpart]
          refine Finset.card_bij (fun (r : Fin q) _ ↦ (eS r).1) (fun r hr ↦ ?_)
            (fun _ _ _ _ hEq ↦ eS.injective (Subtype.ext hEq)) (fun k hk ↦ ?_)
          · rw [mem_filter] at hr ⊢; have hval : μ.1 (eS r).1 - 1 = l.1 := congrArg Fin.val hr.2
            exact ⟨mem_univ _, by have := hpos r; omega⟩
          · rw [mem_filter] at hk; have hkpos : 0 < μ.1 k := by omega
            have hkS : k ∈ S := mem_filter.mpr ⟨mem_univ k, by rwa [← hwμ, dasepToWord_pos_iff]⟩
            refine ⟨eS.symm ⟨k, hkS⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
            ext; simp only [OrderIso.apply_symm_apply, hk.2]; omega
        invFun := fun ⟨c, hc⟩ ↦ by
          let μfn : Fin n → ℕ := fun k ↦ if hk : k ∈ S then (c (eS.symm ⟨k, hk⟩)).1 + 1 else 0
          have hbd : ∀ k, μfn k ≤ p := fun k ↦ by
            dsimp [μfn]; split_ifs with hk
            exacts [Nat.succ_le_of_lt (c _).isLt, Nat.zero_le p]
          have hfltS : (univ.filter fun k : Fin n ↦ 0 < μfn k) = S := by
            ext k; by_cases hk : k ∈ S <;> simp [μfn, hk]
          let μ : DASEPState n p q := ⟨μfn, ⟨hbd, by rw [hfltS, w.2.2]⟩⟩
          refine ⟨μ, mem_alignedPermSet_iff.mpr ⟨?_, ?_⟩⟩
          · ext k; have hwk := w.2.1 k; by_cases hk : k ∈ S
            · have hwpos : 0 < w.1 k := (mem_filter.mp hk).2
              simp only [dasepToWord_val, μ, μfn, hk, ↓reduceDIte, Nat.succ_pos, ↓reduceIte]; omega
            · have hwn0 : ¬ 0 < w.1 k := fun hp' ↦ hk (mem_filter.mpr ⟨mem_univ k, hp'⟩)
              simp only [dasepToWord_val, μ, μfn, hk, ↓reduceDIte, lt_self_iff_false, ↓reduceIte]
              omega
          · refine mem_partPermSet_iff.mp (mem_partPermSet_iff_card_filter.mpr fun i hi ↦ ?_)
            by_cases hip : i ≤ p
            · let l : Fin p := ⟨i - 1, by omega⟩
              have hl : l.1 + 1 = i := by change (i - 1) + 1 = i; omega
              rw [← show (univ.filter fun r : Fin q ↦ c r = l).card = partMult lam.1 i from
                by simpa [wt, hl] using hc l]
              refine (Finset.card_bij (fun (r : Fin q) _ ↦ (eS r).1) (fun r hr ↦ ?_)
                (fun _ _ _ _ hEq ↦ eS.injective (Subtype.ext hEq)) (fun k hk ↦ ?_)).symm
              · rw [mem_filter] at hr ⊢; refine ⟨mem_univ _, ?_⟩
                change μfn (eS r).1 = i; have hkS : (eS r).1 ∈ S := (eS r).2
                simp only [μfn, hkS, ↓reduceDIte]
                have hsub : (⟨(eS r).1, hkS⟩ : S) = eS r := Subtype.ext rfl
                rw [hsub, eS.symm_apply_apply, hr.2, hl]
              · rw [mem_filter] at hk; have hk_eq : μfn k = i := hk.2
                have hkS : k ∈ S := by
                  by_contra hnk; simp only [μfn, hnk, ↓reduceDIte] at hk_eq; omega
                simp only [μfn, hkS, ↓reduceDIte] at hk_eq
                refine ⟨eS.symm ⟨k, hkS⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
                ext; change (c (eS.symm ⟨k, hkS⟩)).1 = i - 1; omega
            · rw [partMult_eq_zero_of_lt lam (Nat.lt_of_not_le hip), card_eq_zero,
                filter_eq_empty_iff]
              intro k _ hk; have := μ.2.1 k; omega
        left_inv := fun ⟨μ, hμ⟩ ↦ by
          obtain ⟨hwμ, _⟩ := mem_alignedPermSet_iff.mp hμ
          ext k; by_cases hk : k ∈ S
          · have hpos : 0 < μ.1 k :=
              (hwμ ▸ dasepToWord_pos_iff μ k).mp (mem_filter.mp hk).2
            dsimp only; simp only [hk, ↓reduceDIte, OrderIso.apply_symm_apply]; omega
          · have hn0 : ¬ 0 < μ.1 k := fun hp' ↦ hk <|
              mem_filter.mpr ⟨mem_univ k, (hwμ ▸ dasepToWord_pos_iff μ k).mpr hp'⟩
            dsimp only; simp only [hk, ↓reduceDIte]; omega
        right_inv := fun ⟨c, _⟩ ↦ by ext r; simp [(eS r).2] }
    have hcard : (alignedPermSet n p q w lam).card =
        Fintype.card (PaperLib.OrderedTuplePartition q p wt) := by
      rw [← Fintype.card_coe, Fintype.card_congr eFiber,
        Fintype.card_congr (PaperLib.OrderedTuplePartition.equivColorWord q p wt).symm]
    rw [hcard, PaperLib.OrderedTuplePartition.card_orderedTuplePartition hsum, ← hmapIcc]
    simp only [Nat.multinomial, sum_map, prod_map]; rfl

/-- $|S_n(\lambda)| = \binom{n}{q} |S_n^w(\lambda)|$. -/
theorem card_partPermSet_eq_choose_mul_card_alignedPermSet {n p q : ℕ} (w : BinaryWord n q)
    (lam : RectDiagram p q) :
    (partPermSet n p q lam).card = Nat.choose n q * (alignedPermSet n p q w lam).card := by
  have hmaps : ∀ μ ∈ partPermSet n p q lam, dasepToWord μ ∈ (univ : Finset (BinaryWord n q)) :=
    fun _ _ ↦ mem_univ _
  have hfib : ∀ w' ∈ (univ : Finset (BinaryWord n q)),
      ((partPermSet n p q lam).filter fun μ ↦ dasepToWord μ = w').card =
        (alignedPermSet n p q w lam).card := by
    intro w' _
    have hEq : ((partPermSet n p q lam).filter fun μ ↦ dasepToWord μ = w') =
        alignedPermSet n p q w' lam := by ext μ; simp [and_comm]
    rw [hEq, card_alignedPermSet w' lam, card_alignedPermSet w lam]
  rw [card_eq_sum_card_fiberwise hmaps, sum_congr rfl hfib, sum_const, card_univ,
    card_binaryWord n q, smul_eq_mul]

/-- For $q \le n$ and $\lambda \in \chi^{p,q}$,
$|S_n(\lambda)| = \binom{n}{n - q,\, m_1(\lambda), \dots, m_p(\lambda)}$. -/
theorem card_partPermSet {n p q : ℕ} (hq : q ≤ n) (lam : RectDiagram p q) :
    (partPermSet n p q lam).card =
      Nat.multinomial (range (p + 1)) (fun i ↦ if i = 0 then n - q else partMult lam.1 i) := by
  let w := trivialBinaryWord n q hq
  rw [card_partPermSet_eq_choose_mul_card_alignedPermSet w lam, card_alignedPermSet w lam]
  have hrange : range (p + 1) = insert 0 (Icc 1 p) := by
    ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Icc 1 p := by simp
  let f : ℕ → ℕ := fun i ↦ if i = 0 then n - q else partMult lam.1 i
  have hf_sum : ∑ i ∈ Icc 1 p, f i = q := by
    rw [sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := (mem_Icc.mp hi).1; omega, sum_partMult_Icc lam]
  have hf_mult : Nat.multinomial (Icc 1 p) f = Nat.multinomial (Icc 1 p) (partMult lam.1) :=
    Nat.multinomial_congr fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := (mem_Icc.mp hi).1; omega
  rw [hrange, Nat.multinomial_insert h0 f, hf_sum, hf_mult]
  simp only [f, ↓reduceIte]; rw [Nat.sub_add_cancel hq, Nat.choose_symm hq]

/-- Rectangular diagram $\lambda = (2, 1) \in \chi^{2,2}$. -/
def rectDiagram21 : RectDiagram 2 2 :=
  (RectDiagram.equivAntitoneTuple 2 2).symm
    ⟨![2, 1], Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩

/-- Binary word $w = 011 \in S_3(1^2 0^1)$. -/
def binaryWord011 : BinaryWord 3 2 := ⟨![0, 1, 1], by decide⟩

/-- For $\lambda = (2, 1)$, $|\lambda| = 3$, $|S_3^{011}((2, 1))| = 2$, and $|S_4((2, 1))| = 12$. -/
theorem example_1_3_card :
    rectDiagram21.1.card = 3 ∧
      (alignedPermSet 3 2 2 binaryWord011 rectDiagram21).card = 2 ∧
      (partPermSet 4 2 2 rectDiagram21).card = 12 := by
  have hm1 : partMult rectDiagram21.1 1 = 1 := by
    rw [partMult_eq_card_filter]
    have hflt : (univ.filter fun r : Fin 2 ↦ rectDiagram21.1.rowLen r = 1) = {1} := by
      ext r; fin_cases r <;> simp [rectDiagram21]
    rw [hflt, card_singleton]
  have hm2 : partMult rectDiagram21.1 2 = 1 := by
    rw [partMult_eq_card_filter]
    have hflt : (univ.filter fun r : Fin 2 ↦ rectDiagram21.1.rowLen r = 2) = {0} := by
      ext r; fin_cases r <;> simp [rectDiagram21]
    rw [hflt, card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · simp [rectDiagram21]
  · rw [card_alignedPermSet]
    have hIcc : (Icc 1 2 : Finset ℕ) = insert 1 {2} := by decide
    rw [hIcc, Nat.multinomial_insert (by decide), Nat.multinomial_singleton,
      sum_singleton, hm1, hm2]; decide
  · rw [card_partPermSet (by decide : 2 ≤ 4)]
    have hrng : (range 3 : Finset ℕ) = insert 0 (insert 1 {2}) := by decide
    rw [hrng, Nat.multinomial_insert (by decide), Nat.multinomial_insert (by decide),
      Nat.multinomial_singleton, sum_insert (by decide), sum_singleton]
    have h10 : (1 : ℕ) ≠ 0 := by decide
    have h20 : (2 : ℕ) ≠ 0 := by decide
    simp only [↓reduceIte, h10, h20, hm1, hm2]; decide

/-! ### 4. Cyclic bonds and Young diagram covering relations -/

/-- Cyclic successor `(r + 1) mod n` on `Fin n`. -/
def cycNext {n : ℕ} (r : Fin n) : Fin n := ⟨(r.1 + 1) % n, Nat.mod_lt _ r.pos⟩
lemma cycNext_def {n : ℕ} (r : Fin n) : cycNext r = ⟨(r.1 + 1) % n, Nat.mod_lt _ r.pos⟩ := rfl
@[simp, grind =] lemma val_cycNext {n : ℕ} (r : Fin n) : (cycNext r : ℕ) = (r.1 + 1) % n := rfl

/-- Cyclic predecessor `(r + n - 1) mod n` on `Fin n`. -/
def cycPrev {n : ℕ} (r : Fin n) : Fin n := ⟨(r.1 + (n - 1)) % n, Nat.mod_lt _ r.pos⟩
@[simp, grind =]
lemma cycNext_cycPrev {n : ℕ} (r : Fin n) : cycNext (cycPrev r) = r := by
  ext; have hr := r.isLt; have hn := r.pos; change ((r.1 + (n - 1)) % n + 1) % n = r.1
  rw [Nat.mod_add_mod, show r.1 + (n - 1) + 1 = r.1 + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hr]
@[simp, grind =]
lemma cycPrev_cycNext {n : ℕ} (r : Fin n) : cycPrev (cycNext r) = r := by
  ext; have hr := r.isLt; have hn := r.pos; change ((r.1 + 1) % n + (n - 1)) % n = r.1
  rw [Nat.mod_add_mod, show r.1 + 1 + (n - 1) = r.1 + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hr]
theorem cycNext_injective (n : ℕ) : Function.Injective (cycNext (n := n)) :=
  fun _ _ h ↦ by simpa using congrArg cycPrev h

/-- The cyclic successor map `cycNext` as a permutation of `Fin n`. -/
def cycPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := cycNext; invFun := cycPrev; left_inv := cycPrev_cycNext; right_inv := cycNext_cycPrev
@[simp, grind =]
lemma cycPerm_apply {n : ℕ} (r : Fin n) : cycPerm n r = cycNext r := rfl
@[simp, grind =]
lemma cycPerm_symm_apply {n : ℕ} (r : Fin n) : (cycPerm n).symm r = cycPrev r := rfl
theorem cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (r : Fin n) : cycNext r ≠ r := by
  intro h; have hval := congrArg Fin.val h; rw [val_cycNext] at hval
  rcases Nat.lt_or_ge (r.1 + 1) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hle : r.1 + 1 = n := by have := r.isLt; omega
    rw [hle, Nat.mod_self] at hval; omega

/-- Swap of sites `r` and `cycNext r` in `Fin n`. -/
def swapAdj {n : ℕ} (r : Fin n) : Equiv.Perm (Fin n) := Equiv.swap r (cycNext r)

/-- Apply a site permutation `σ : Equiv.Perm (Fin n)` to a `DASEPState n p q`. -/
def permDASEP {n p q : ℕ} (σ : Equiv.Perm (Fin n)) (μ : DASEPState n p q) : DASEPState n p q :=
  ⟨fun i ↦ μ.1 (σ.symm i),
    ⟨fun i ↦ μ.2.1 (σ.symm i), by
      have hmap : (univ.filter fun i : Fin n ↦ 0 < μ.1 (σ.symm i)).map σ.symm.toEmbedding =
          univ.filter fun i : Fin n ↦ 0 < μ.1 i := by
        ext j; simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, hi, hEq⟩ ↦ hEq ▸ hi, fun hj ↦ ⟨σ j, by simpa using hj, by simp⟩⟩
      rw [← card_map σ.symm.toEmbedding, hmap, μ.2.2]⟩⟩
@[simp, grind =]
lemma permDASEP_val {n p q : ℕ} (σ : Equiv.Perm (Fin n)) (μ : DASEPState n p q) (i : Fin n) :
    (permDASEP σ μ).1 i = μ.1 (σ.symm i) := rfl
@[simp, grind =]
lemma permDASEP_mul {n p q : ℕ} (σ τ : Equiv.Perm (Fin n)) (μ : DASEPState n p q) :
    permDASEP (σ * τ) μ = permDASEP σ (permDASEP τ μ) := rfl
@[simp, grind =]
lemma permDASEP_one {n p q : ℕ} (μ : DASEPState n p q) : permDASEP 1 μ = μ := rfl
lemma permDASEP_injective {n p q : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permDASEP (n := n) (p := p) (q := q) σ) := fun μ₁ μ₂ h ↦ by
  simpa [← permDASEP_mul] using congrArg (permDASEP σ⁻¹) h

/-- Swap adjacent cyclic bond `(r, cycNext r)` on a `DASEPState n p q`. -/
def swapBondDASEP {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q) : DASEPState n p q :=
  permDASEP (swapAdj r) μ
@[simp, grind =]
lemma swapBondDASEP_val {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q) (i : Fin n) :
    (swapBondDASEP r μ).1 i = μ.1 (swapAdj r i) := by
  change μ.1 ((Equiv.swap r (cycNext r)).symm i) = μ.1 (swapAdj r i); rw [Equiv.symm_swap]; rfl

/-- Cyclic shift of a `DASEPState n p q`: `(cycShift μ)_i = μ_{i + 1 mod n}`. -/
def cycShift {n p q : ℕ} (μ : DASEPState n p q) : DASEPState n p q :=
  permDASEP (cycPerm n).symm μ
lemma cycShift_def {n p q : ℕ} (μ : DASEPState n p q) :
    (cycShift μ).1 = fun i ↦ μ.1 (cycNext i) := rfl
@[simp, grind =]
lemma cycShift_val {n p q : ℕ} (μ : DASEPState n p q) (i : Fin n) :
    (cycShift μ).1 i = μ.1 (cycNext i) := rfl
lemma cycShift_bijective (n p q : ℕ) :
    Function.Bijective (cycShift (n := n) (p := p) (q := q)) :=
  ⟨permDASEP_injective _, fun μ ↦ ⟨permDASEP (cycPerm n) μ, by
    change permDASEP (cycPerm n)⁻¹ (permDASEP (cycPerm n) μ) = μ
    rw [← permDASEP_mul, inv_mul_cancel, permDASEP_one]⟩⟩

/-- Cyclic shift of a `BinaryWord n q`: `(cycShiftWord w)_i = w_{i + 1 mod n}`. -/
def cycShiftWord {n q : ℕ} (w : BinaryWord n q) : BinaryWord n q := cycShift w
@[simp, grind =]
lemma cycShiftWord_val {n q : ℕ} (w : BinaryWord n q) (i : Fin n) :
    (cycShiftWord w).1 i = w.1 (cycNext i) := rfl

/-- Swap adjacent cyclic bond `(r, cycNext r)` on a `BinaryWord n q`. -/
def swapBondWord {n q : ℕ} (r : Fin n) (w : BinaryWord n q) : BinaryWord n q :=
  swapBondDASEP r w
@[simp, grind =]
lemma swapBondWord_val {n q : ℕ} (r : Fin n) (w : BinaryWord n q) (i : Fin n) :
    (swapBondWord r w).1 i = w.1 (swapAdj r i) := swapBondDASEP_val r w i

/-- Upgrade species at site `r` from `μ r` to `μ r + 1` (assuming `1 ≤ μ r ≤ p - 1`). -/
def upgradeSiteDASEP {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q) (hpos : 0 < μ.1 r)
    (hle : μ.1 r ≤ p - 1) : DASEPState n p q :=
  ⟨Function.update μ.1 r (μ.1 r + 1),
    ⟨fun i ↦ by
       by_cases hi : i = r
       · subst hi; simp only [Function.update_self]; omega
       · simp only [Function.update_of_ne hi]; exact μ.2.1 i,
     by
       have hflt : (univ.filter fun i : Fin n ↦ 0 < Function.update μ.1 r (μ.1 r + 1) i) =
           univ.filter fun i : Fin n ↦ 0 < μ.1 i := by
         ext i; by_cases hi : i = r <;> simp [hi, hpos, Function.update_of_ne]
       rw [hflt, μ.2.2]⟩⟩
@[simp, grind =]
lemma upgradeSiteDASEP_val {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q) (hpos : 0 < μ.1 r)
    (hle : μ.1 r ≤ p - 1) (i : Fin n) :
    (upgradeSiteDASEP r μ hpos hle).1 i = if i = r then μ.1 r + 1 else μ.1 i := by
  by_cases hi : i = r <;> simp [upgradeSiteDASEP, Function.update_of_ne, hi]

/-- Downgrade species at site `r` from `μ r` to `μ r - 1` (assuming `2 ≤ μ r`). -/
def downgradeSiteDASEP {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q) (hge : 2 ≤ μ.1 r) :
    DASEPState n p q :=
  ⟨Function.update μ.1 r (μ.1 r - 1),
    ⟨fun i ↦ by
      by_cases hi : i = r
      · subst hi; simp only [Function.update_self]; have := μ.2.1 i; omega
      · simp only [Function.update_of_ne hi]; exact μ.2.1 i,
     by
       have hflt : (univ.filter fun i : Fin n ↦ 0 < Function.update μ.1 r (μ.1 r - 1) i) =
           univ.filter fun i : Fin n ↦ 0 < μ.1 i := by
         ext i; by_cases hi : i = r
         · subst hi; simp only [mem_filter, mem_univ, true_and, Function.update_self]; omega
         · simp [Function.update_of_ne hi]
       rw [hflt, μ.2.2]⟩⟩
@[simp, grind =]
lemma downgradeSiteDASEP_val {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q) (hge : 2 ≤ μ.1 r)
    (i : Fin n) :
    (downgradeSiteDASEP r μ hge).1 i = if i = r then μ.1 r - 1 else μ.1 i := by
  by_cases hi : i = r <;> simp [downgradeSiteDASEP, Function.update_of_ne, hi]

/-- Upward covering relation $\nu \lessdot_i \lambda$ on `RectDiagram p q`. -/
def partCoverUp {p q : ℕ} (ν lam : RectDiagram p q) (i : ℕ) : Prop :=
  ∃! j : Fin q, ν.1.rowLen j = i ∧ lam.1.rowLen j = i + 1 ∧
    ∀ k : Fin q, k ≠ j → lam.1.rowLen k = ν.1.rowLen k
lemma partCoverUp_def {p q : ℕ} (ν lam : RectDiagram p q) (i : ℕ) :
    partCoverUp ν lam i =
      ∃! j : Fin q, ν.1.rowLen j = i ∧ lam.1.rowLen j = i + 1 ∧
        ∀ k : Fin q, k ≠ j → lam.1.rowLen k = ν.1.rowLen k := rfl
lemma partCoverUp_iff {p q : ℕ} (ν lam : RectDiagram p q) (i : ℕ) :
    partCoverUp ν lam i ↔
      ∃! j : Fin q, ν.1.rowLen j = i ∧ lam.1.rowLen j = i + 1 ∧
        ∀ k : Fin q, k ≠ j → lam.1.rowLen k = ν.1.rowLen k := Iff.rfl

instance instDecidablePartCoverUp {p q : ℕ} (ν lam : RectDiagram p q) (i : ℕ) :
    Decidable (partCoverUp ν lam i) :=
  inferInstanceAs (Decidable (∃ j : Fin q, (ν.1.rowLen j = i ∧ lam.1.rowLen j = i + 1 ∧
    ∀ k : Fin q, k ≠ j → lam.1.rowLen k = ν.1.rowLen k) ∧
    ∀ y : Fin q, (ν.1.rowLen y = i ∧ lam.1.rowLen y = i + 1 ∧
      ∀ k : Fin q, k ≠ y → lam.1.rowLen k = ν.1.rowLen k) → y = j))

/-- Downward covering relation $\nu \gtrdot_i \lambda$ on `RectDiagram p q`. -/
def partCoverDown {p q : ℕ} (ν lam : RectDiagram p q) (i : ℕ) : Prop :=
  ∃! j : Fin q, ν.1.rowLen j = i ∧ lam.1.rowLen j + 1 = i ∧
    ∀ k : Fin q, k ≠ j → lam.1.rowLen k = ν.1.rowLen k
lemma partCoverDown_def {p q : ℕ} (ν lam : RectDiagram p q) (i : ℕ) :
    partCoverDown ν lam i =
      ∃! j : Fin q, ν.1.rowLen j = i ∧ lam.1.rowLen j + 1 = i ∧
        ∀ k : Fin q, k ≠ j → lam.1.rowLen k = ν.1.rowLen k := rfl
lemma partCoverDown_iff {p q : ℕ} (ν lam : RectDiagram p q) (i : ℕ) :
    partCoverDown ν lam i ↔
      ∃! j : Fin q, ν.1.rowLen j = i ∧ lam.1.rowLen j + 1 = i ∧
        ∀ k : Fin q, k ≠ j → lam.1.rowLen k = ν.1.rowLen k := Iff.rfl

instance instDecidablePartCoverDown {p q : ℕ} (ν lam : RectDiagram p q) (i : ℕ) :
    Decidable (partCoverDown ν lam i) :=
  inferInstanceAs (Decidable (∃ j : Fin q, (ν.1.rowLen j = i ∧ lam.1.rowLen j + 1 = i ∧
    ∀ k : Fin q, k ≠ j → lam.1.rowLen k = ν.1.rowLen k) ∧
    ∀ y : Fin q, (ν.1.rowLen y = i ∧ lam.1.rowLen y + 1 = i ∧
      ∀ k : Fin q, k ≠ y → lam.1.rowLen k = ν.1.rowLen k) → y = j))

/-- Duality $\nu \gtrdot_i \lambda \iff 1 \le i \wedge \lambda \lessdot_{i - 1} \nu$. -/
theorem partCoverDown_iff_partCoverUp {p q : ℕ} (ν lam : RectDiagram p q) (i : ℕ) :
    partCoverDown ν lam i ↔ 1 ≤ i ∧ partCoverUp lam ν (i - 1) := by
  constructor
  · rintro ⟨j, ⟨hjν, hjlam, hother⟩, huniq⟩; have hi : 1 ≤ i := by omega
    refine ⟨hi, j, ⟨by omega, by omega, fun k hkj ↦ (hother k hkj).symm⟩, ?_⟩
    rintro y ⟨hy1, hy2, hyother⟩
    exact huniq y ⟨by omega, by omega, fun k hky ↦ (hyother k hky).symm⟩
  · rintro ⟨hi, j, ⟨hjlam, hjν, hother⟩, huniq⟩
    refine ⟨j, ⟨by omega, by omega, fun k hkj ↦ (hother k hkj).symm⟩, ?_⟩
    rintro y ⟨hy1, hy2, hyother⟩
    exact huniq y ⟨by omega, by omega, fun k hky ↦ (hyother k hky).symm⟩

/-- Multiplicity and cardinality shifts under $\nu \lessdot_i \lambda$. -/
theorem partMult_of_partCoverUp {p q : ℕ} {ν lam : RectDiagram p q} {i : ℕ}
    (h : partCoverUp ν lam i) :
    1 ≤ i ∧ i ≤ p - 1 ∧ lam.1.card = ν.1.card + 1 ∧
      partMult lam.1 i + 1 = partMult ν.1 i ∧
      partMult lam.1 (i + 1) = partMult ν.1 (i + 1) + 1 ∧
      (∀ k, k ≠ i → k ≠ i + 1 → partMult lam.1 k = partMult ν.1 k) := by
  obtain ⟨j, ⟨hjν, hjlam, hother⟩, _⟩ := h
  have hj1 := RectDiagram.one_le_rowLen ν j; have hjp := RectDiagram.rowLen_le lam j
  have hcard : lam.1.card = ν.1.card + 1 := by
    rw [YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.2.1.le,
      YoungDiagram.card_eq_sum_range_rowLen ν.1 ν.2.1.le,
      ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ lam.1.rowLen r) q,
      ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ν.1.rowLen r) q,
      ← add_sum_erase univ (fun r : Fin q ↦ lam.1.rowLen r) (mem_univ j),
      ← add_sum_erase univ (fun r : Fin q ↦ ν.1.rowLen r) (mem_univ j)]
    rw [sum_congr rfl fun r hr ↦ hother r (ne_of_mem_erase hr), hjlam, hjν]; omega
  have hm_i : partMult lam.1 i + 1 = partMult ν.1 i := by
    rw [partMult_eq_card_filter, partMult_eq_card_filter]
    have hflt : (univ.filter fun r : Fin q ↦ lam.1.rowLen r = i) =
        (univ.filter fun r : Fin q ↦ ν.1.rowLen r = i).erase j := by
      ext r; simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases hrj : r = j
      · subst hrj; simp [hjlam]
      · simp [hrj, hother r hrj]
    have hj_mem : j ∈ univ.filter fun r : Fin q ↦ ν.1.rowLen r = i :=
      mem_filter.mpr ⟨mem_univ j, hjν⟩
    rw [hflt, card_erase_of_mem hj_mem]
    have := card_pos.mpr ⟨j, hj_mem⟩; omega
  have hm_succ : partMult lam.1 (i + 1) = partMult ν.1 (i + 1) + 1 := by
    rw [partMult_eq_card_filter, partMult_eq_card_filter]
    have hflt : (univ.filter fun r : Fin q ↦ lam.1.rowLen r = i + 1) =
        insert j (univ.filter fun r : Fin q ↦ ν.1.rowLen r = i + 1) := by
      ext r; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hrj : r = j
      · subst hrj; simp [hjlam]
      · simp [hrj, hother r hrj]
    rw [hflt, card_insert_of_notMem (by simp [hjν])]
  have hm_other : ∀ k, k ≠ i → k ≠ i + 1 → partMult lam.1 k = partMult ν.1 k := by
    intro k hki hki1; rw [partMult_eq_card_filter, partMult_eq_card_filter]; congr 1; ext r
    simp only [mem_filter, mem_univ, true_and]
    by_cases hrj : r = j
    · subst hrj; simp [hjlam, hjν, Ne.symm hki, Ne.symm hki1]
    · simp [hother r hrj]
  exact ⟨by omega, by omega, hcard, hm_i, hm_succ, hm_other⟩

/-- Multiplicity and cardinality shifts under $\nu \gtrdot_i \lambda$. -/
theorem partMult_of_partCoverDown {p q : ℕ} {ν lam : RectDiagram p q} {i : ℕ}
    (h : partCoverDown ν lam i) :
    2 ≤ i ∧ i ≤ p ∧ ν.1.card = lam.1.card + 1 ∧
      partMult lam.1 i + 1 = partMult ν.1 i ∧
      partMult lam.1 (i - 1) = partMult ν.1 (i - 1) + 1 ∧
      (∀ k, k ≠ i → k ≠ i - 1 → partMult lam.1 k = partMult ν.1 k) := by
  obtain ⟨hi1, hup⟩ := (partCoverDown_iff_partCoverUp ν lam i).mp h
  obtain ⟨_, _, hcard, hm_prev, hm_i, hm_other⟩ := partMult_of_partCoverUp hup
  have hsub : i - 1 + 1 = i := by omega
  rw [hsub] at hm_i hm_other
  exact ⟨by omega, by omega, hcard, by omega, by omega, fun k hki hkprev ↦
    (hm_other k hkprev hki).symm⟩

theorem partCoverUp_unique_label {p q : ℕ} {ν lam : RectDiagram p q} {i₁ i₂ : ℕ}
    (h₁ : partCoverUp ν lam i₁) (h₂ : partCoverUp ν lam i₂) : i₁ = i₂ := by
  obtain ⟨j₁, ⟨hj₁ν, hj₁lam, hother₁⟩, _⟩ := h₁
  obtain ⟨j₂, ⟨hj₂ν, hj₂lam, _⟩, _⟩ := h₂
  by_cases hjj : j₁ = j₂
  · subst hjj; omega
  · have := hother₁ j₂ (Ne.symm hjj); omega

theorem partCoverDown_unique_label {p q : ℕ} {ν lam : RectDiagram p q} {i₁ i₂ : ℕ}
    (h₁ : partCoverDown ν lam i₁) (h₂ : partCoverDown ν lam i₂) : i₁ = i₂ := by
  obtain ⟨h1, hup1⟩ := (partCoverDown_iff_partCoverUp ν lam i₁).mp h₁
  obtain ⟨h2, hup2⟩ := (partCoverDown_iff_partCoverUp ν lam i₂).mp h₂
  have := partCoverUp_unique_label hup1 hup2; omega
private lemma not_partCoverUp_self {p q : ℕ} (lam : RectDiagram p q) (i : ℕ) :
    ¬ partCoverUp lam lam i := fun h ↦ by have := (partMult_of_partCoverUp h).2.2.1; omega
private lemma not_partCoverDown_self {p q : ℕ} (lam : RectDiagram p q) (i : ℕ) :
    ¬ partCoverDown lam lam i := fun h ↦ by have := (partMult_of_partCoverDown h).2.2.1; omega
private lemma not_partCoverUp_and_partCoverDown {p q : ℕ} {ν lam : RectDiagram p q} {i₁ i₂ : ℕ}
    (h₁ : partCoverUp ν lam i₁) (h₂ : partCoverDown ν lam i₂) : False := by
  have := (partMult_of_partCoverUp h₁).2.2.1; have := (partMult_of_partCoverDown h₂).2.2.1; omega

/-! ### 5. Parametric transition matrices over commutative $\mathbb{Q}$-algebras -/

section TransitionMatrices

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Normalization factor $\frac{1}{3n} \in R$. -/
noncomputable def stepScale (n : ℕ) : R := algebraMap ℚ R ((3 * n : ℚ)⁻¹)
lemma stepScale_def (n : ℕ) : stepScale R n = algebraMap ℚ R ((3 * n : ℚ)⁻¹) := rfl

/-- Raw off-diagonal transition weight from $\mu$ to $\nu$ in $\mathrm{DASEP}(n, p, q)$. -/
noncomputable def dasepOffDiag (u t : R) (n p q : ℕ) (μ ν : DASEPState n p q) : R :=
  stepScale R n *
    ((∑ r : Fin n,
        if ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
          if μ.1 (cycNext r) < μ.1 r then t else 1
        else 0) +
      (∑ r : Fin n,
        if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1), ν = upgradeSiteDASEP r μ hpos hle then
          u
        else 0) +
      (∑ r : Fin n,
        if ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge then 1 else 0))

/-- Transition matrix $P(\mu, \nu)$ of $\mathrm{DASEP}(n, p, q)$ over $R$. -/
noncomputable def dasepMatrix (u t : R) (n p q : ℕ) :
    Matrix (DASEPState n p q) (DASEPState n p q) R :=
  fun μ ν ↦
    if μ = ν then 1 - ∑ ν' ∈ univ.erase μ, dasepOffDiag R u t n p q μ ν'
    else dasepOffDiag R u t n p q μ ν
lemma dasepMatrix_def (u t : R) (n p q : ℕ) : dasepMatrix R u t n p q = fun μ ν ↦
    if μ = ν then 1 - ∑ ν' ∈ univ.erase μ, dasepOffDiag R u t n p q μ ν'
    else dasepOffDiag R u t n p q μ ν := rfl
lemma dasepMatrix_apply_ne {u t : R} {n p q : ℕ} {μ ν : DASEPState n p q} (h : μ ≠ ν) :
    dasepMatrix R u t n p q μ ν = dasepOffDiag R u t n p q μ ν := by simp [dasepMatrix, h]
lemma dasepMatrix_apply_self (u t : R) (n p q : ℕ) (μ : DASEPState n p q) :
    dasepMatrix R u t n p q μ μ = 1 - ∑ ν' ∈ univ.erase μ, dasepOffDiag R u t n p q μ ν' := by
  simp [dasepMatrix]

/-- Every row of `dasepMatrix` sums to $1$ in $R$. -/
theorem sum_dasepMatrix_row (u t : R) (n p q : ℕ) (μ : DASEPState n p q) :
    ∑ ν : DASEPState n p q, dasepMatrix R u t n p q μ ν = 1 := by
  rw [← add_sum_erase univ (fun ν ↦ dasepMatrix R u t n p q μ ν) (mem_univ μ),
    dasepMatrix_apply_self]
  rw [sum_congr rfl fun ν hν ↦ dasepMatrix_apply_ne R (ne_of_mem_erase hν).symm]; ring
private lemma dasepOffDiag_self (u t : R) (n p q : ℕ) (μ : DASEPState n p q) :
    dasepOffDiag R u t n p q μ μ = 0 := by
  unfold dasepOffDiag
  have h1 : ∀ r : Fin n, (if μ = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
      if μ.1 (cycNext r) < μ.1 r then t else 1 else 0) = 0 := fun r ↦
    ite_eq_right_iff.mpr fun h ↦ False.elim <| by
      have hr := congrArg (fun x : DASEPState n p q ↦ x.1 r) h.1
      rw [swapBondDASEP_val, swapAdj, Equiv.swap_apply_left] at hr; exact h.2 hr
  have h2 : ∀ r : Fin n, (if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
      μ = upgradeSiteDASEP r μ hpos hle then u else 0) = 0 := fun r ↦
    ite_eq_right_iff.mpr fun ⟨hpos, hle, heq⟩ ↦ False.elim <| by
      have hr := congrArg (fun x : DASEPState n p q ↦ x.1 r) heq
      simp only [upgradeSiteDASEP_val, ↓reduceIte] at hr; omega
  have h3 : ∀ r : Fin n, (if ∃ (hge : 2 ≤ μ.1 r),
      μ = downgradeSiteDASEP r μ hge then (1 : R) else 0) = 0 := fun r ↦
    ite_eq_right_iff.mpr fun ⟨hge, heq⟩ ↦ False.elim <| by
      have hr := congrArg (fun x : DASEPState n p q ↦ x.1 r) heq
      simp only [downgradeSiteDASEP_val, ↓reduceIte] at hr; omega
  simp [h1, h2, h3]
private lemma dasepOffDiag_perm {u t : R} {n p q : ℕ} (σ : Equiv.Perm (Fin n))
    (hcyc : ∀ r : Fin n, σ (cycNext r) = cycNext (σ r)) (μ ν : DASEPState n p q) :
    dasepOffDiag R u t n p q (permDASEP σ μ) (permDASEP σ ν) =
      dasepOffDiag R u t n p q μ ν := by
  unfold dasepOffDiag; congr 1
  have hσ_symm : ∀ r : Fin n, σ.symm (cycNext r) = cycNext (σ.symm r) := fun r ↦
    σ.injective (by rw [σ.apply_symm_apply, hcyc, σ.apply_symm_apply])
  have hswap_conj : ∀ r : Fin n,
      permDASEP σ (swapBondDASEP r μ) = swapBondDASEP (σ r) (permDASEP σ μ) := fun r ↦ by
    ext i; rw [permDASEP_val, swapBondDASEP_val, swapBondDASEP_val, permDASEP_val]
    rw [swapAdj, swapAdj, ← hcyc r]
    by_cases hi1 : σ.symm i = r
    · have hi1' : i = σ r := (Equiv.symm_apply_eq σ).mp hi1
      rw [hi1, hi1', Equiv.swap_apply_left, Equiv.swap_apply_left, σ.symm_apply_apply]
    · by_cases hi2 : σ.symm i = cycNext r
      · have hi2' : i = σ (cycNext r) := (Equiv.symm_apply_eq σ).mp hi2
        rw [hi2, hi2', Equiv.swap_apply_right, Equiv.swap_apply_right, σ.symm_apply_apply]
      · have hi1' : i ≠ σ r := fun h ↦ hi1 ((Equiv.symm_apply_eq σ).mpr h)
        have hi2' : i ≠ σ (cycNext r) := fun h ↦ hi2 ((Equiv.symm_apply_eq σ).mpr h)
        rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2, Equiv.swap_apply_of_ne_of_ne hi1' hi2']
  have hS1 : (∑ r : Fin n, if permDASEP σ ν = swapBondDASEP r (permDASEP σ μ) ∧
        (permDASEP σ μ).1 r ≠ (permDASEP σ μ).1 (cycNext r) then
        if (permDASEP σ μ).1 (cycNext r) < (permDASEP σ μ).1 r then t else 1 else 0) =
      ∑ r : Fin n, if ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
        if μ.1 (cycNext r) < μ.1 r then t else 1 else 0 := by
    refine (Fintype.sum_equiv σ _ _ fun r ↦ ?_).symm
    have h1 : (permDASEP σ μ).1 (σ r) = μ.1 r := by rw [permDASEP_val, σ.symm_apply_apply]
    have h2 : (permDASEP σ μ).1 (cycNext (σ r)) = μ.1 (cycNext r) := by
      rw [permDASEP_val, hσ_symm (σ r), σ.symm_apply_apply]
    have hsw : (permDASEP σ ν = swapBondDASEP (σ r) (permDASEP σ μ)) ↔
        (ν = swapBondDASEP r μ) := by rw [← hswap_conj r, (permDASEP_injective σ).eq_iff]
    exact if_congr (and_congr hsw (by rw [h1, h2])) (by rw [h1, h2]) rfl |>.symm
  have hS2 : (∑ r : Fin n, if ∃ (hpos : 0 < (permDASEP σ μ).1 r)
        (hle : (permDASEP σ μ).1 r ≤ p - 1),
        permDASEP σ ν = upgradeSiteDASEP r (permDASEP σ μ) hpos hle then u else 0) =
      ∑ r : Fin n, if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
        ν = upgradeSiteDASEP r μ hpos hle then u else 0 := by
    refine (Fintype.sum_equiv σ _ _ fun r ↦ ?_).symm
    have hup : ∀ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
        permDASEP σ (upgradeSiteDASEP r μ hpos hle) =
          upgradeSiteDASEP (σ r) (permDASEP σ μ) (by simpa using hpos) (by simpa using hle) :=
      fun hpos hle ↦ by
        ext i; rw [permDASEP_val, upgradeSiteDASEP_val, upgradeSiteDASEP_val, permDASEP_val]
        simp only [Equiv.symm_apply_apply]
        by_cases hi : i = σ r
        · subst hi; simp
        · have hsi : σ.symm i ≠ r := fun h ↦ hi ((Equiv.symm_apply_eq σ).mp h); simp [hi, hsi]
    have hiff : (∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1), ν = upgradeSiteDASEP r μ hpos hle) ↔
        ∃ (hpos : 0 < (permDASEP σ μ).1 (σ r)) (hle : (permDASEP σ μ).1 (σ r) ≤ p - 1),
          permDASEP σ ν = upgradeSiteDASEP (σ r) (permDASEP σ μ) hpos hle := by
      refine ⟨fun ⟨hpos, hle, hEq⟩ ↦ ⟨by simpa using hpos, by simpa using hle,
        (congrArg (permDASEP σ) hEq).trans (hup hpos hle)⟩, fun ⟨hpos, hle, hEq⟩ ↦ ?_⟩
      have hpos' : 0 < μ.1 r := by simpa using hpos
      have hle' : μ.1 r ≤ p - 1 := by simpa using hle
      exact ⟨hpos', hle', permDASEP_injective σ (hEq.trans (hup hpos' hle').symm)⟩
    exact if_congr hiff rfl rfl
  have hS3 : (∑ r : Fin n, if ∃ (hge : 2 ≤ (permDASEP σ μ).1 r),
        permDASEP σ ν = downgradeSiteDASEP r (permDASEP σ μ) hge then (1 : R) else 0) =
      ∑ r : Fin n, if ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge then (1 : R) else 0 := by
    refine (Fintype.sum_equiv σ _ _ fun r ↦ ?_).symm
    have hdn : ∀ (hge : 2 ≤ μ.1 r), permDASEP σ (downgradeSiteDASEP r μ hge) =
        downgradeSiteDASEP (σ r) (permDASEP σ μ) (by simpa using hge) := fun hge ↦ by
      ext i; rw [permDASEP_val, downgradeSiteDASEP_val, downgradeSiteDASEP_val, permDASEP_val]
      simp only [Equiv.symm_apply_apply]
      by_cases hi : i = σ r
      · subst hi; simp
      · have hsi : σ.symm i ≠ r := fun h ↦ hi ((Equiv.symm_apply_eq σ).mp h); simp [hi, hsi]
    have hiff : (∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge) ↔
        ∃ (hge : 2 ≤ (permDASEP σ μ).1 (σ r)),
          permDASEP σ ν = downgradeSiteDASEP (σ r) (permDASEP σ μ) hge := by
      refine ⟨fun ⟨hge, hEq⟩ ↦ ⟨by simpa using hge,
        (congrArg (permDASEP σ) hEq).trans (hdn hge)⟩, fun ⟨hge, hEq⟩ ↦ ?_⟩
      have hge' : 2 ≤ μ.1 r := by simpa using hge
      exact ⟨hge', permDASEP_injective σ (hEq.trans (hdn hge').symm)⟩
    exact if_congr hiff rfl rfl
  rw [hS1, hS2, hS3]

/-- Cyclic symmetry of `dasepMatrix` (Remark 1.2). -/
theorem dasepMatrix_cycShift (u t : R) (n p q : ℕ) (μ ν : DASEPState n p q) :
    dasepMatrix R u t n p q (cycShift μ) (cycShift ν) = dasepMatrix R u t n p q μ ν := by
  have hcyc : ∀ r : Fin n, (cycPerm n).symm (cycNext r) = cycNext ((cycPerm n).symm r) :=
    fun r ↦ by rw [cycPerm_symm_apply, cycPerm_symm_apply, cycNext_cycPrev, cycPrev_cycNext]
  have hbij := cycShift_bijective n p q
  have hperm : ∀ x y : DASEPState n p q,
      dasepOffDiag R u t n p q (cycShift x) (cycShift y) = dasepOffDiag R u t n p q x y :=
    fun x y ↦ dasepOffDiag_perm R (cycPerm n).symm hcyc x y
  by_cases hμν : μ = ν
  · subst hμν; simp only [dasepMatrix_apply_self]; congr 1
    rw [Finset.sum_erase _ (dasepOffDiag_self R u t n p q (cycShift μ)),
      Finset.sum_erase _ (dasepOffDiag_self R u t n p q μ)]
    exact (Fintype.sum_bijective cycShift hbij _ _ fun y ↦ (hperm μ y).symm).symm
  · have hne : cycShift μ ≠ cycShift ν := fun h ↦ hμν (hbij.injective h)
    rw [dasepMatrix_apply_ne R hne, dasepMatrix_apply_ne R hμν, hperm μ ν]
private lemma cycNext_cycNext_ne_self {n : ℕ} (hn : 3 ≤ n) (r : Fin n) :
    cycNext (cycNext r) ≠ r := by
  intro h; have hval := congrArg Fin.val h
  rw [val_cycNext, val_cycNext, Nat.mod_add_mod] at hval; have := r.isLt
  rcases Nat.lt_or_ge (r.1 + 2) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have : r.1 + 2 = n ∨ r.1 + 2 = n + 1 := by omega
    rcases this with h0 | h1
    · rw [h0, Nat.mod_self] at hval; omega
    · rw [h1, show n + 1 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        at hval; omega
private lemma swapBondDASEP_inj_of_three_le {n p q : ℕ} (hn : 3 ≤ n) {μ : DASEPState n p q}
    {r₁ r₂ : Fin n} (h₁ : μ.1 r₁ ≠ μ.1 (cycNext r₁))
    (hEq : swapBondDASEP r₁ μ = swapBondDASEP r₂ μ) : r₁ = r₂ := by
  have hin : ∀ i : Fin n, (i = r₁ ∨ i = cycNext r₁) → i = r₂ ∨ i = cycNext r₂ := fun i hi ↦ by
    by_contra hno; push Not at hno
    have hval := congrArg (fun x : DASEPState n p q ↦ x.1 i) hEq
    rw [swapBondDASEP_val, swapBondDASEP_val, swapAdj, swapAdj,
      Equiv.swap_apply_of_ne_of_ne hno.1 hno.2] at hval
    rcases hi with rfl | rfl
    · rw [Equiv.swap_apply_left] at hval; exact h₁ hval.symm
    · rw [Equiv.swap_apply_right] at hval; exact h₁ hval
  rcases hin r₁ (Or.inl rfl) with rfl | h1
  · rfl
  · rcases hin (cycNext r₁) (Or.inr rfl) with h2 | h2
    · exact absurd (by rw [← h1, h2]) (cycNext_cycNext_ne_self hn r₂).symm
    · exact absurd (cycNext_injective n h2 ▸ h1) (cycNext_ne_self (by omega) r₂).symm
private lemma upgradeSiteDASEP_inj {n p q : ℕ} {μ : DASEPState n p q} {r₁ r₂ : Fin n}
    {hpos₁ : 0 < μ.1 r₁} {hle₁ : μ.1 r₁ ≤ p - 1}
    {hpos₂ : 0 < μ.1 r₂} {hle₂ : μ.1 r₂ ≤ p - 1}
    (hEq : upgradeSiteDASEP r₁ μ hpos₁ hle₁ = upgradeSiteDASEP r₂ μ hpos₂ hle₂) : r₁ = r₂ := by
  by_contra hne; have hval := congrArg (fun x : DASEPState n p q ↦ x.1 r₁) hEq
  simp only [upgradeSiteDASEP_val, ↓reduceIte, hne] at hval; omega
private lemma downgradeSiteDASEP_inj {n p q : ℕ} {μ : DASEPState n p q} {r₁ r₂ : Fin n}
    {hge₁ : 2 ≤ μ.1 r₁} {hge₂ : 2 ≤ μ.1 r₂}
    (hEq : downgradeSiteDASEP r₁ μ hge₁ = downgradeSiteDASEP r₂ μ hge₂) : r₁ = r₂ := by
  by_contra hne; have hval := congrArg (fun x : DASEPState n p q ↦ x.1 r₁) hEq
  simp only [downgradeSiteDASEP_val, ↓reduceIte, hne] at hval; omega
private lemma sum_swapBondDASEP {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q) :
    ∑ i : Fin n, (swapBondDASEP r μ).1 i = ∑ i : Fin n, μ.1 i := by
  simp_rw [swapBondDASEP_val]; exact Fintype.sum_equiv (swapAdj r) _ _ (fun _ ↦ rfl)
private lemma sum_upgradeSiteDASEP {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q)
    (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1) :
    ∑ i : Fin n, (upgradeSiteDASEP r μ hpos hle).1 i = (∑ i : Fin n, μ.1 i) + 1 := by
  rw [← add_sum_erase univ (fun i ↦ (upgradeSiteDASEP r μ hpos hle).1 i) (mem_univ r),
    ← add_sum_erase univ (fun i ↦ μ.1 i) (mem_univ r)]
  simp only [upgradeSiteDASEP_val, ↓reduceIte]
  have hc : ∑ i ∈ univ.erase r, (if i = r then μ.1 r + 1 else μ.1 i) =
      ∑ i ∈ univ.erase r, μ.1 i :=
    sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_mem_erase hi)
  rw [hc]; omega
private lemma sum_downgradeSiteDASEP {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q)
    (hge : 2 ≤ μ.1 r) :
    ∑ i : Fin n, (downgradeSiteDASEP r μ hge).1 i + 1 = ∑ i : Fin n, μ.1 i := by
  rw [← add_sum_erase univ (fun i ↦ (downgradeSiteDASEP r μ hge).1 i) (mem_univ r),
    ← add_sum_erase univ (fun i ↦ μ.1 i) (mem_univ r)]
  simp only [downgradeSiteDASEP_val, ↓reduceIte]
  have hc : ∑ i ∈ univ.erase r, (if i = r then μ.1 r - 1 else μ.1 i) =
      ∑ i ∈ univ.erase r, μ.1 i :=
    sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_mem_erase hi)
  rw [hc]; omega
private lemma dasepOffDiag_swapBond {u t : R} {n p q : ℕ} (hn : 3 ≤ n) (μ : DASEPState n p q)
    (r₀ : Fin n) (hne₀ : μ.1 r₀ ≠ μ.1 (cycNext r₀)) :
    dasepOffDiag R u t n p q μ (swapBondDASEP r₀ μ) =
      stepScale R n * (if μ.1 (cycNext r₀) < μ.1 r₀ then t else 1) := by
  unfold dasepOffDiag
  have h1 : (∑ r : Fin n, if swapBondDASEP r₀ μ = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
      if μ.1 (cycNext r) < μ.1 r then t else 1 else 0) =
      if μ.1 (cycNext r₀) < μ.1 r₀ then t else 1 := by
    rw [sum_eq_single r₀]
    · simp [hne₀]
    · intro r _ hrr₀; exact ite_eq_right_iff.mpr fun hr ↦
        absurd (swapBondDASEP_inj_of_three_le hn hne₀ hr.1) hrr₀.symm
    · simp
  have h2 : (∑ r : Fin n, if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
      swapBondDASEP r₀ μ = upgradeSiteDASEP r μ hpos hle then u else 0) = 0 :=
    sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun ⟨hpos, hle, hEq⟩ ↦ False.elim <| by
      have := congrArg (fun x : DASEPState n p q ↦ ∑ i, x.1 i) hEq
      rw [sum_swapBondDASEP, sum_upgradeSiteDASEP] at this; omega
  have h3 : (∑ r : Fin n, if ∃ (hge : 2 ≤ μ.1 r),
      swapBondDASEP r₀ μ = downgradeSiteDASEP r μ hge then (1 : R) else 0) = 0 :=
    sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun ⟨hge, hEq⟩ ↦ False.elim <| by
      have := congrArg (fun x : DASEPState n p q ↦ ∑ i, x.1 i) hEq
      rw [sum_swapBondDASEP] at this; have := sum_downgradeSiteDASEP r μ hge; omega
  rw [h1, h2, h3, add_zero, add_zero]

/-- Exact equivalence between `dasepMatrix` and the 4 piecewise off-diagonal clauses of
Definition 1.1 when `3 ≤ n`. -/
theorem dasepMatrix_eq_piecewise_of_three_le (u t : R) {n p q : ℕ} (hn : 3 ≤ n)
    (μ ν : DASEPState n p q) (hμν : μ ≠ ν) :
    dasepMatrix R u t n p q μ ν =
      if ∃ r : Fin n, r.1 + 1 < n ∧ ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
        if ∃ r : Fin n, r.1 + 1 < n ∧ ν = swapBondDASEP r μ ∧ μ.1 (cycNext r) < μ.1 r then
          stepScale R n * t
        else stepScale R n
      else if ∃ r : Fin n, r.1 + 1 = n ∧ ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
        if ∃ r : Fin n, r.1 + 1 = n ∧ ν = swapBondDASEP r μ ∧ μ.1 (cycNext r) < μ.1 r then
          stepScale R n * t
        else stepScale R n
      else if ∃ r : Fin n, ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
          ν = upgradeSiteDASEP r μ hpos hle then
        stepScale R n * u
      else if ∃ r : Fin n, ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge then
        stepScale R n
      else 0 := by
  rw [dasepMatrix_apply_ne R hμν]
  by_cases h1 : ∃ r : Fin n, r.1 + 1 < n ∧ ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r)
  · rcases h1 with ⟨r₀, hr₀_lt, rfl, hne₀⟩
    have hlt_iff : (∃ r : Fin n, r.1 + 1 < n ∧ swapBondDASEP r₀ μ = swapBondDASEP r μ ∧
        μ.1 (cycNext r) < μ.1 r) ↔ μ.1 (cycNext r₀) < μ.1 r₀ :=
      ⟨fun ⟨r, _, hEq, hlt⟩ ↦ by obtain rfl := swapBondDASEP_inj_of_three_le hn hne₀ hEq; exact hlt,
       fun h ↦ ⟨r₀, hr₀_lt, rfl, h⟩⟩
    rw [ite_eq_left_iff.mpr (fun hn1 ↦ absurd ⟨r₀, hr₀_lt, rfl, hne₀⟩ hn1),
      dasepOffDiag_swapBond R hn μ r₀ hne₀]
    by_cases hlt : μ.1 (cycNext r₀) < μ.1 r₀ <;> simp [hlt, hlt_iff]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    by_cases h2 : ∃ r : Fin n, r.1 + 1 = n ∧ ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r)
    · rcases h2 with ⟨r₀, hr₀_eq, rfl, hne₀⟩
      have hlt_iff : (∃ r : Fin n, r.1 + 1 = n ∧ swapBondDASEP r₀ μ = swapBondDASEP r μ ∧
          μ.1 (cycNext r) < μ.1 r) ↔ μ.1 (cycNext r₀) < μ.1 r₀ :=
        ⟨fun ⟨r, _, hEq, hlt⟩ ↦ by
          obtain rfl := swapBondDASEP_inj_of_three_le hn hne₀ hEq; exact hlt,
         fun h ↦ ⟨r₀, hr₀_eq, rfl, h⟩⟩
      rw [ite_eq_left_iff.mpr (fun hn2 ↦ absurd ⟨r₀, hr₀_eq, rfl, hne₀⟩ hn2),
        dasepOffDiag_swapBond R hn μ r₀ hne₀]
      by_cases hlt : μ.1 (cycNext r₀) < μ.1 r₀ <;> simp [hlt, hlt_iff]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]; unfold dasepOffDiag
      have hsum1 : (∑ r : Fin n, if ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
          if μ.1 (cycNext r) < μ.1 r then t else 1 else 0) = 0 :=
        sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun ⟨hEq, hne⟩ ↦ False.elim <| by
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt r.isLt) with hlt | heq
          exacts [h1 ⟨r, hlt, hEq, hne⟩, h2 ⟨r, heq, hEq, hne⟩]
      by_cases h3 : ∃ r : Fin n, ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
          ν = upgradeSiteDASEP r μ hpos hle
      · rcases h3 with ⟨r₀, hpos₀, hle₀, rfl⟩
        have hsum2 : (∑ r : Fin n, if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
            upgradeSiteDASEP r₀ μ hpos₀ hle₀ = upgradeSiteDASEP r μ hpos hle then u else 0) =
            u := by
          rw [sum_eq_single r₀]
          · exact ite_eq_left_iff.mpr fun hn' ↦ absurd ⟨hpos₀, hle₀, rfl⟩ hn'
          · intro r _ hrr₀; exact ite_eq_right_iff.mpr fun ⟨_, _, hEq⟩ ↦
              absurd (upgradeSiteDASEP_inj hEq) hrr₀.symm
          · simp
        have hsum3 : (∑ r : Fin n, if ∃ (hge : 2 ≤ μ.1 r),
            upgradeSiteDASEP r₀ μ hpos₀ hle₀ = downgradeSiteDASEP r μ hge then (1 : R) else 0) =
            0 :=
          sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun ⟨hge, hEq⟩ ↦ False.elim <| by
            have := congrArg (fun x : DASEPState n p q ↦ ∑ i, x.1 i) hEq
            rw [sum_upgradeSiteDASEP] at this; have := sum_downgradeSiteDASEP r μ hge; omega
        rw [ite_eq_left_iff.mpr (fun hn3 ↦ absurd ⟨r₀, hpos₀, hle₀, rfl⟩ hn3),
          hsum1, hsum2, hsum3, zero_add, add_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3]
        have hsum2 : (∑ r : Fin n, if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
            ν = upgradeSiteDASEP r μ hpos hle then u else 0) = 0 :=
          sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun ⟨hpos, hle, hEq⟩ ↦
            False.elim (h3 ⟨r, hpos, hle, hEq⟩)
        by_cases h4 : ∃ r : Fin n, ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge
        · rcases h4 with ⟨r₀, hge₀, rfl⟩
          have hsum3 : (∑ r : Fin n, if ∃ (hge : 2 ≤ μ.1 r),
              downgradeSiteDASEP r₀ μ hge₀ = downgradeSiteDASEP r μ hge then (1 : R) else 0) =
              1 := by
            rw [sum_eq_single r₀]
            · exact ite_eq_left_iff.mpr fun hn' ↦ absurd ⟨hge₀, rfl⟩ hn'
            · intro r _ hrr₀; exact ite_eq_right_iff.mpr fun ⟨_, hEq⟩ ↦
                absurd (downgradeSiteDASEP_inj hEq) hrr₀.symm
            · simp
          rw [ite_eq_left_iff.mpr (fun hn4 ↦ absurd ⟨r₀, hge₀, rfl⟩ hn4),
            hsum1, hsum2, hsum3, zero_add, zero_add, mul_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4]
          have hsum3 : (∑ r : Fin n, if ∃ (hge : 2 ≤ μ.1 r),
              ν = downgradeSiteDASEP r μ hge then (1 : R) else 0) = 0 :=
            sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun ⟨hge, hEq⟩ ↦
              False.elim (h4 ⟨r, hge, hEq⟩)
          rw [hsum1, hsum2, hsum3, add_zero, add_zero, mul_zero]

/-- Off-diagonal transition weight from `ν` to `lam` in `RRG(n, p, q)`. -/
noncomputable def rrgOffDiag (u : R) (n p q : ℕ) (ν lam : RectDiagram p q) : R :=
  stepScale R n *
    ((∑ i ∈ Icc 1 p, if partCoverUp ν lam i then (partMult ν.1 i : R) * u else 0) +
      (∑ i ∈ Icc 1 p, if partCoverDown ν lam i then (partMult ν.1 i : R) else 0))

/-- Transition matrix $d^{(n)}_{\nu, \lambda}$ of $\mathrm{RRG}(n, p, q)$ over $R$. -/
noncomputable def rrgMatrix (u : R) (n p q : ℕ) : Matrix (RectDiagram p q) (RectDiagram p q) R :=
  fun ν lam ↦
    if ν = lam then 1 - ∑ lam' ∈ univ.erase ν, rrgOffDiag R u n p q ν lam'
    else rrgOffDiag R u n p q ν lam
lemma rrgMatrix_def (u : R) (n p q : ℕ) : rrgMatrix R u n p q = fun ν lam ↦
    if ν = lam then 1 - ∑ lam' ∈ univ.erase ν, rrgOffDiag R u n p q ν lam'
    else rrgOffDiag R u n p q ν lam := rfl
lemma rrgMatrix_apply_ne {u : R} {n p q : ℕ} {ν lam : RectDiagram p q} (h : ν ≠ lam) :
    rrgMatrix R u n p q ν lam = rrgOffDiag R u n p q ν lam := by simp [rrgMatrix, h]
lemma rrgMatrix_apply_self (u : R) (n p q : ℕ) (ν : RectDiagram p q) :
    rrgMatrix R u n p q ν ν = 1 - ∑ lam' ∈ univ.erase ν, rrgOffDiag R u n p q ν lam' := by
  simp [rrgMatrix]

/-- Every row of `rrgMatrix` sums to $1$ in $R$. -/
theorem sum_rrgMatrix_row (u : R) (n p q : ℕ) (ν : RectDiagram p q) :
    ∑ lam : RectDiagram p q, rrgMatrix R u n p q ν lam = 1 := by
  rw [← add_sum_erase univ (fun lam ↦ rrgMatrix R u n p q ν lam) (mem_univ ν),
    rrgMatrix_apply_self]
  rw [sum_congr rfl fun lam hlam ↦ rrgMatrix_apply_ne R (ne_of_mem_erase hlam).symm]; ring

theorem rrgMatrix_apply_of_partCoverUp {u : R} {n p q : ℕ} {ν lam : RectDiagram p q} {i : ℕ}
    (h : partCoverUp ν lam i) :
    rrgMatrix R u n p q ν lam = stepScale R n * ((partMult ν.1 i : R) * u) := by
  have hne : ν ≠ lam := fun hEq ↦ not_partCoverUp_self ν i (hEq ▸ h)
  rw [rrgMatrix_apply_ne R hne, rrgOffDiag]
  obtain ⟨hi1, hip, _, _, _, _⟩ := partMult_of_partCoverUp h
  have hup : (∑ k ∈ Icc 1 p, if partCoverUp ν lam k then (partMult ν.1 k : R) * u else 0) =
      (partMult ν.1 i : R) * u := by
    rw [sum_eq_single i]
    · exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
    · intro k _ hki; exact ite_eq_right_iff.mpr fun hk ↦ absurd (partCoverUp_unique_label hk h) hki
    · intro hni; exact absurd (mem_Icc.mpr ⟨hi1, by omega⟩) hni
  have hdn : (∑ k ∈ Icc 1 p, if partCoverDown ν lam k then (partMult ν.1 k : R) else 0) = 0 :=
    sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hk ↦
      False.elim (not_partCoverUp_and_partCoverDown h hk)
  rw [hup, hdn, add_zero]

theorem rrgMatrix_apply_of_partCoverDown {u : R} {n p q : ℕ} {ν lam : RectDiagram p q} {i : ℕ}
    (h : partCoverDown ν lam i) :
    rrgMatrix R u n p q ν lam = stepScale R n * (partMult ν.1 i : R) := by
  have hne : ν ≠ lam := fun hEq ↦ not_partCoverDown_self ν i (hEq ▸ h)
  rw [rrgMatrix_apply_ne R hne, rrgOffDiag]
  obtain ⟨hi2, hip, _, _, _, _⟩ := partMult_of_partCoverDown h
  have hup : (∑ k ∈ Icc 1 p, if partCoverUp ν lam k then (partMult ν.1 k : R) * u else 0) = 0 :=
    sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hk ↦
      False.elim (not_partCoverUp_and_partCoverDown hk h)
  have hdn : (∑ k ∈ Icc 1 p, if partCoverDown ν lam k then (partMult ν.1 k : R) else 0) =
      (partMult ν.1 i : R) := by
    rw [sum_eq_single i]
    · exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
    · intro k _ hki
      exact ite_eq_right_iff.mpr fun hk ↦ absurd (partCoverDown_unique_label hk h) hki
    · intro hni; exact absurd (mem_Icc.mpr ⟨by omega, hip⟩) hni
  rw [hup, hdn, zero_add]

theorem rrgMatrix_apply_of_not_cover {u : R} {n p q : ℕ} {ν lam : RectDiagram p q} (hne : ν ≠ lam)
    (hup : ∀ i, ¬ partCoverUp ν lam i) (hdn : ∀ i, ¬ partCoverDown ν lam i) :
    rrgMatrix R u n p q ν lam = 0 := by
  rw [rrgMatrix_apply_ne R hne, rrgOffDiag]
  have h1 : (∑ i ∈ Icc 1 p, if partCoverUp ν lam i then (partMult ν.1 i : R) * u else 0) = 0 :=
    sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hup i h)
  have h2 : (∑ i ∈ Icc 1 p, if partCoverDown ν lam i then (partMult ν.1 i : R) else 0) = 0 :=
    sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hdn i h)
  rw [h1, h2, add_zero, mul_zero]

/-- Raw off-diagonal transition weight from `(w, ν)` to `(w', lam)` in `CBP(n, p, q)`. -/
noncomputable def cbpOffDiag (u t : R) (n p q : ℕ) (x y : CBPState n p q) : R :=
  if x.1 = y.1 then rrgOffDiag R u n p q x.2 y.2
  else if x.2 = y.2 then
    stepScale R n *
      ∑ r : Fin n,
        if y.1 = swapBondWord r x.1 ∧ x.1.1 r ≠ x.1.1 (cycNext r) then
          if x.1.1 (cycNext r) < x.1.1 r then t else 1
        else 0
  else 0

/-- Transition matrix $Q((w, \nu), (w', \lambda))$ of $\mathrm{CBP}(n, p, q)$ over $R$. -/
noncomputable def cbpMatrix (u t : R) (n p q : ℕ) :
    Matrix (CBPState n p q) (CBPState n p q) R :=
  fun x y ↦
    if x = y then 1 - ∑ y' ∈ univ.erase x, cbpOffDiag R u t n p q x y'
    else cbpOffDiag R u t n p q x y
lemma cbpMatrix_def (u t : R) (n p q : ℕ) : cbpMatrix R u t n p q = fun x y ↦
    if x = y then 1 - ∑ y' ∈ univ.erase x, cbpOffDiag R u t n p q x y'
    else cbpOffDiag R u t n p q x y := rfl
lemma cbpMatrix_apply_ne {u t : R} {n p q : ℕ} {x y : CBPState n p q} (h : x ≠ y) :
    cbpMatrix R u t n p q x y = cbpOffDiag R u t n p q x y := by simp [cbpMatrix, h]
lemma cbpMatrix_apply_self (u t : R) (n p q : ℕ) (x : CBPState n p q) :
    cbpMatrix R u t n p q x x = 1 - ∑ y' ∈ univ.erase x, cbpOffDiag R u t n p q x y' := by
  simp [cbpMatrix]

/-- Every row of `cbpMatrix` sums to $1$ in $R$. -/
theorem sum_cbpMatrix_row (u t : R) (n p q : ℕ) (x : CBPState n p q) :
    ∑ y : CBPState n p q, cbpMatrix R u t n p q x y = 1 := by
  rw [← add_sum_erase univ (fun y ↦ cbpMatrix R u t n p q x y) (mem_univ x),
    cbpMatrix_apply_self]
  rw [sum_congr rfl fun y hy ↦ cbpMatrix_apply_ne R (ne_of_mem_erase hy).symm]; ring

/-- Exact equivalence between `cbpMatrix` and the 4 piecewise off-diagonal clauses of
Definition 2.1 when `3 ≤ n`. -/
theorem cbpMatrix_eq_piecewise_of_three_le (u t : R) {n p q : ℕ} (hn : 3 ≤ n)
    {w w' : BinaryWord n q} {ν lam : RectDiagram p q} (hne : (w, ν) ≠ (w', lam)) :
    cbpMatrix R u t n p q (w, ν) (w', lam) =
      if w = w' then
        if ∃ i ∈ Icc 1 p, partCoverUp ν lam i then
          ∑ i ∈ Icc 1 p, if partCoverUp ν lam i then stepScale R n * ((partMult ν.1 i : R) * u)
            else 0
        else if ∃ i ∈ Icc 1 p, partCoverDown ν lam i then
          ∑ i ∈ Icc 1 p, if partCoverDown ν lam i then stepScale R n * (partMult ν.1 i : R) else 0
        else 0
      else if ν = lam then
        if ∃ r : Fin n, w' = swapBondWord r w ∧ w.1 r = 0 ∧ w.1 (cycNext r) = 1 then
          stepScale R n
        else if ∃ r : Fin n, w' = swapBondWord r w ∧ w.1 r = 1 ∧ w.1 (cycNext r) = 0 then
          stepScale R n * t
        else 0
      else 0 := by
  rw [cbpMatrix_apply_ne R hne, cbpOffDiag]
  by_cases hw : w = w'
  · subst hw; have hνlam : ν ≠ lam := fun h ↦ hne (Prod.ext rfl h)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    by_cases hup : ∃ i ∈ Icc 1 p, partCoverUp ν lam i
    · rcases hup with ⟨i₀, hi₀, hup₀⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨i₀, hi₀, hup₀⟩ h)]
      have hrrg := rrgMatrix_apply_of_partCoverUp R (u := u) (n := n) hup₀
      rw [rrgMatrix_apply_ne R hνlam] at hrrg
      rw [hrrg, sum_eq_single i₀]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hup₀ h]
      · intro k _ hki
        rw [ite_eq_right_iff.mpr fun hk ↦ absurd (partCoverUp_unique_label hk hup₀) hki]
      · intro hni; exact absurd hi₀ hni
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hup)]
      by_cases hdn : ∃ i ∈ Icc 1 p, partCoverDown ν lam i
      · rcases hdn with ⟨i₀, hi₀, hdn₀⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨i₀, hi₀, hdn₀⟩ h)]
        have hrrg := rrgMatrix_apply_of_partCoverDown R (u := u) (n := n) hdn₀
        rw [rrgMatrix_apply_ne R hνlam] at hrrg
        rw [hrrg, sum_eq_single i₀]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdn₀ h]
        · intro k _ hki
          rw [ite_eq_right_iff.mpr fun hk ↦ absurd (partCoverDown_unique_label hk hdn₀) hki]
        · intro hni; exact absurd hi₀ hni
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdn)]
        have hrrg := rrgMatrix_apply_of_not_cover R (u := u) (n := n) hνlam
          (fun i hi ↦ hup ⟨i, mem_Icc.mpr
            ⟨(partMult_of_partCoverUp hi).1, by have := (partMult_of_partCoverUp hi).2.1; omega⟩,
            hi⟩)
          (fun i hi ↦ hdn ⟨i, mem_Icc.mpr
            ⟨by have := (partMult_of_partCoverDown hi).1; omega,
             (partMult_of_partCoverDown hi).2.1⟩, hi⟩)
        rwa [rrgMatrix_apply_ne R hνlam] at hrrg
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw), ite_eq_right_iff.mpr (fun h ↦ absurd h hw)]
    by_cases hν : ν = lam
    · subst hν
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      by_cases h01 : ∃ r : Fin n, w' = swapBondWord r w ∧ w.1 r = 0 ∧ w.1 (cycNext r) = 1
      · rcases h01 with ⟨r₀, rfl, h0, h1⟩; have hne₀ : w.1 r₀ ≠ w.1 (cycNext r₀) := by omega
        have hinj : ∀ r : Fin n,
            (swapBondWord r₀ w = swapBondWord r w ∧ w.1 r ≠ w.1 (cycNext r)) → r = r₀ :=
          fun r ⟨hEq, _⟩ ↦ (swapBondDASEP_inj_of_three_le hn hne₀ hEq).symm
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨r₀, rfl, h0, h1⟩ h), sum_eq_single r₀]
        · have hnot : ¬ (w.1 (cycNext r₀) < w.1 r₀) := by omega
          simp [hne₀, hnot]
        · exact fun r _ hrr₀ ↦ ite_eq_right_iff.mpr fun hr ↦ absurd (hinj r hr) hrr₀
        · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01)]
        by_cases h10 : ∃ r : Fin n, w' = swapBondWord r w ∧ w.1 r = 1 ∧ w.1 (cycNext r) = 0
        · rcases h10 with ⟨r₀, rfl, h1, h0⟩; have hne₀ : w.1 r₀ ≠ w.1 (cycNext r₀) := by omega
          have hinj : ∀ r : Fin n,
              (swapBondWord r₀ w = swapBondWord r w ∧ w.1 r ≠ w.1 (cycNext r)) → r = r₀ :=
            fun r ⟨hEq, _⟩ ↦ (swapBondDASEP_inj_of_three_le hn hne₀ hEq).symm
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨r₀, rfl, h1, h0⟩ h), sum_eq_single r₀]
          · have hlt : w.1 (cycNext r₀) < w.1 r₀ := by omega
            simp [hne₀, hlt]
          · exact fun r _ hrr₀ ↦ ite_eq_right_iff.mpr fun hr ↦ absurd (hinj r hr) hrr₀
          · simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10)]
          have hsum0 : (∑ r : Fin n, if w' = swapBondWord r w ∧ w.1 r ≠ w.1 (cycNext r) then
              if w.1 (cycNext r) < w.1 r then t else 1 else 0) = 0 :=
            sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun ⟨hEq, hne'⟩ ↦ False.elim <| by
              have hr := w.2.1 r; have hcr := w.2.1 (cycNext r)
              rcases (by omega : (w.1 r = 0 ∧ w.1 (cycNext r) = 1) ∨
                (w.1 r = 1 ∧ w.1 (cycNext r) = 0)) with ⟨h0, h1⟩ | ⟨h1, h0⟩
              exacts [h01 ⟨r, hEq, h0, h1⟩, h10 ⟨r, hEq, h1, h0⟩]
          rw [hsum0, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hν),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hν)]

end TransitionMatrices

end Papers.arxiv_2312_09427
